import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.Slope
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Annihilation
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Matrix
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {ι Λ k κ : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [Field k] [Field κ] {X Q S T : F.Lev} {ρ : MatRep F.G ι Λ} {f : Λ →+* k} {c : Conds B F ι k}
  {γ : F.G → ℤ_[p]}

attribute [local irreducible] xi

theorem deep_trans {U} (a : S.DeepLE T) (b : T.DeepLE U) : S.DeepLE U :=
  ⟨a.le.trans b.le, fun w x y => (em _).elim (a.deep w · y) (b.deep w x)⟩

theorem gen_eval {χ} (h : χ ∈ Gen X Q S (.X : Λ⟦X⟧)) (e : Λ⟦X⟧ →+* Λ) [IsLocalHom e] (u : Λ) (d : u ∣ e .X) : charMap e χ ∈ Gen X Q S u :=
  gen_map e (mem_max (R := Λ) PowerSeries.constantCoeff_X) d h

theorem gen_const {χ} (h : χ ∈ Gen X Q S (.X : Λ⟦X⟧)) (g) : PowerSeries.constantCoeff (χ g).1 = 1 := by
  rw [← coe_charMap_apply, Submonoid.mem_bot.1 (gen_zero (gen_eval h PowerSeries.constantCoeff 0 (by simp)))]; rfl

theorem span_twist {r : MatRep F.G ι k} (h : Submodule.span k (Set.range r) = ⊤) (j : k →+* κ) (χ) :
    Submodule.span κ (Set.range ((r.map j).twist χ)) = ⊤ := by
  let := j.toAlgebra
  have : Submodule.span k (Set.range r) ≤ ((Submodule.span κ (Set.range ((r.map j).twist χ))).restrictScalars k).comap
      (Algebra.linearMap k κ).mapMatrix := Submodule.span_le.2 <| Set.range_subset_iff.2 fun g =>
    ((Submodule.span κ (Set.range ((r.map j).twist χ))).smul_mem_iff (χ g).ne_zero).1 (Submodule.subset_span ⟨g, rfl⟩)
  refine (Submodule.eq_top_iff_forall_basis_mem (stdBasis κ ι ι)).2 fun ⟨a, b⟩ => ?_
  simpa [stdBasis_eq_single] using this (h.ge (Submodule.mem_top (x := single a b 1)))

variable (f ρ) in
theorem euler_ne (m : γ ∈ Tm X Q S) {g} (ne : γ g ≠ 0) : PowerSeries.map f (1 - (ρ.map PowerSeries.C).twist (pw .X γ) g).det ≠ 0 := by
  rw [RingHom.map_det, map_sub, map_one, MatRep.twist_apply, powerCharacter_apply m, power_X]
  convert det_ne_zero ((ρ g).map f) ((congrArg f (const_onePow _)).trans f.map_one) (onePow_ne_one f ne) using 3
  ext i j : 1; simp

variable (X Q f ρ c T) in
def XiNonzeroOnTameLine : Prop := ∃ γ ∈ Tm X Q T, xi (PowerSeries.map f) ((ρ.map PowerSeries.C).twist (pw .X γ)) T (c.map PowerSeries.C) ≠ 0

theorem XiNonzeroOnTameLine.out (h : XiNonzeroOnTameLine X Q T ρ f c) : ∃ γ : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p], Tame X.set Q.set γ ∧
    xi (PowerSeries.map f) ((ρ.base (PowerSeries Λ)).twist ((onePow Λ).comp (γ.comp T.toCl).toMonoidHom)) T (c.map PowerSeries.C) ≠ 0 := by
  obtain ⟨γ, m, ne⟩ := h
  obtain ⟨l, rfl⟩ := exists_cl m.1
  refine ⟨l, ⟨m.2.1, m.2.2⟩, ?_⟩
  rwa [show pw .X (fun g => (l (T.toCl g)).toAdd) = (onePow Λ).comp (l.comp T.toCl).toMonoidHom from
    MonoidHom.ext fun g => by rw [powerCharacter_apply m, power_X]; rfl] at ne

variable [B.Over F.G]

theorem XiNonzeroOnTameLine.vis (h : XiNonzeroOnTameLine X Q S ρ f c) (ok : Ok f ρ S c) (ne : Tm X Q S ≠ ⊥) (v : IsVisibleExtension X.set Q.set S T) : XiNonzeroOnTameLine X Q T ρ f c := by
  induction v with
  | refl => exact h
  | @tail T T' v s h =>
    have le := (deepLE_of_isVisibleExtension v).le
    have o := fun {γ} (m : γ ∈ Tm X Q T) => (ok.mono le).series.twist (power_mem_aux m (dvd_refl .X))
    obtain ⟨γ, m, a, b⟩ := exists_generic _ (fun γ m δ m' h => ((o m).line m' (dvd_zero _) (by rwa [powerCharacter_zero, twist_one])).mono
      fun n h => by rwa [← twist_mul, ← powerCharacter_add (nsmul_mem m' n) m] at h) h (T'.primes \ T.primes) Gal.frob fun v hv => by
        by_contra! H
        exact ne_bot_of_le_ne_bot ne (tm_le_tm_of_le le) (tameKer_top.1 ((s.2 v hv).2 (mem_tameKer.2 H)))
    obtain ⟨u, hu⟩ := xi_level (B := B) (o m).rep (o m).ne s.1.le
    refine ⟨γ, tm_le_tm_of_le s.1.le m, ?_⟩
    rw [hu _ _ _ (o m).cyc, map_mul, eul, map_prod]
    exact mul_ne_zero (mul_ne_zero (u.isUnit.map _).ne_zero (Finset.prod_ne_zero_iff.2 fun v hv => euler_ne ρ f m (b v hv))) a

theorem exists_discreteValuationRing_powerSeries_hom (D : Type) [CommRing D] [IsDomain D] : ∃ (κ O : Type) (_ : Field κ) (_ : CommRing O) (_ : IsDomain O) (_ : ValuationRing O)
    (a : D →+* κ) (b : D⟦X⟧ →+* O) (π : O →+* κ) (s : κ →+* O),
      Function.Injective a ∧ (∀ P, π (b P) = a P.constantCoeff) ∧ (∀ y, b (.C y) = s (a y)) ∧ b .X ≠ 0 :=
  ⟨FractionRing D, (FractionRing D)⟦X⟧, inferInstance, inferInstance, inferInstance, inferInstance, algebraMap _ _,
    PowerSeries.map (algebraMap _ _), PowerSeries.constantCoeff, PowerSeries.C, IsFractionRing.injective _ _, fun _ => rfl, by simp, by simp⟩

theorem exists_nonvanishing_of_tameHom (ok : Ok f ρ S c) (le : X ⊔ Q ≤ S) (irr : Submodule.span k (Set.range (ρ.map f)) = ⊤) (reg : IsReg B f ρ)
    (aux : ∀ w ∈ tames X, localInv (ρ.map f).lin w = ⊥) (hc : ∀ v, IsCond f (cpt ρ v) (c v)) (m : γ ∈ Tm X Q S) {z : F.G} (hz : ρ z = 1)
    (hε : eps p z = 1) (z0 : γ z ≠ 0) (loc : ∀ w ∈ S, w ∉ X → ¬ C.Lev.Zero (K := F.K) γ w.D) : ∃ T, S.DeepLE T ∧ XiNonzeroOnTameLine X Q T ρ f c := by
  have o := ok.series.twist (power_mem_aux m (dvd_refl .X))
  obtain ⟨T, d, χ, mχ, ne⟩ : ∃ T, S.DeepLE T ∧ ∃ χ ∈ Gen X Q T (.X : Λ⟦X⟧⟦X⟧), xi (PowerSeries.map (PowerSeries.map f))
      ((((ρ.map PowerSeries.C).twist (pw .X γ)).map PowerSeries.C).twist χ) T ((c.map PowerSeries.C).map PowerSeries.C) ≠ 0 := by
    obtain ⟨κ, O, _, _, _, _, a, b, π, s, inj, hπ, hs, b0⟩ := exists_discreteValuationRing_powerSeries_hom k⟦X⟧
    let := (b.comp (PowerSeries.map (PowerSeries.map f))).toAlgebra
    let := π.toAlgebra
    let := ((a.comp (PowerSeries.map f)).comp PowerSeries.constantCoeff).toAlgebra
    have : IsScalarTower Λ⟦X⟧⟦X⟧ O κ := .of_algebraMap_eq fun P => (hπ (P.map (PowerSeries.map f))).symm
    have aκ : ∀ P : Λ⟦X⟧⟦X⟧, algebraMap _ κ P = a (P.constantCoeff.map f) := fun _ => rfl
    have aO : ∀ P : Λ⟦X⟧⟦X⟧, algebraMap _ O P = b (P.map (PowerSeries.map f)) := fun _ => rfl
    have o₂ : Ok (algebraMap Λ⟦X⟧⟦X⟧ O) _ _ _ := o.series.map b
    generalize hr : ((ρ.map PowerSeries.C).twist (pw .X γ)).map PowerSeries.C = r at o₂ ⊢
    obtain ⟨ψ, hψ⟩ : ∃ ψ : F.G →* κˣ, ∀ g, ψ g = a ((onePow Λ (.ofAdd (γ g))).1.map f) :=
      ⟨charMap (a.comp (PowerSeries.map f)) (pw .X γ), fun g => by rw [← power_X, ← powerCharacter_apply m]; rfl⟩
    have eq : r.base κ = ((ρ.map f).map (a.comp PowerSeries.C)).twist ψ := by ext; simp [← hr, aκ, hψ, powerCharacter_apply m, power_X]
    have atX : ∀ w ∈ X, ∀ g : F.G, ↑g ∈ w.D → r.base κ g = (ρ g).map ((a.comp PowerSeries.C).comp f) := fun w hw g hg => by
      rw [eq]; ext; simp [hψ, m.2.1 w hw g hg]
    have det : ∀ g, γ g ≠ 0 → (1 - r.base κ g).det ≠ 0 := fun g ne => by
      have := (map_ne_zero_iff a inj).2 (euler_ne ρ f m ne)
      rw [← RingHom.comp_apply, RingHom.map_det, map_sub, map_one] at this
      convert this using 3; ext; simp [← hr, aκ]
    have cc : (((c.map PowerSeries.C).map PowerSeries.C).map b).map (algebraMap O κ) = c.map (a.comp PowerSeries.C) := by
      ext; exact (hπ _).trans (congrArg a (PowerSeries.constantCoeff_C _))
    have bal := balanced_saturation_pPlaces reg hc (PowerSeries.C.comp PowerSeries.C) (a.comp PowerSeries.C) (by simp [aκ]) (o₂.rep.base κ)
      fun v s => atX _ (X.isLevel.pPlaces_subset (B.place_mem _)) _ (loc_mem_D v s)
    rw [← cc] at bal
    refine (o₂.exists_twist le bal (fun g e => ?_) (mem_max (R := Λ⟦X⟧) PowerSeries.constantCoeff_X) (by simpa [aO]) (fun T χ h g => ?_) (θ := fun n => .C (.X ^ n))
      (fun i j e => ?_) (by simp [aκ, map_eq_zero_iff a inj]) (eq ▸ span_twist irr _ ψ) (l := ψ z) ?_ hε (fun e => ?_) (fun w hw => ?_) m
      (fun e => z0 (congrFun e z)) det).imp fun T ⟨d, χ, mχ, ne⟩ => ⟨d, χ, mχ, fun e => ne ((map_xi b _ _).symm.trans (by rw [e, map_zero]))⟩
    · rw [← map_one s.mapMatrix, ← e]; ext; simp [← hr, aκ, aO, hs]
    · rw [aκ, gen_const (Λ := Λ⟦X⟧) h, map_one, map_one]
    · simp only [aκ] at e
      simpa [PowerSeries.coeff_X_pow] using congrArg (PowerSeries.coeff i) (inj e).symm
    · rw [eq]; simp [hz]
    · refine onePow_ne_one f (a := 2 • γ z) (by simpa) (inj ?_)
      rw [ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val, map_pow, map_pow, ← hψ, map_one]; exact congrArg Units.val e
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    by_cases wX : w ∈ X
    · generalize a.comp PowerSeries.C = j at atX
      let := j.toAlgebra
      refine funext fun i => (Module.forall_dual_apply_eq_zero_iff k _).1 fun l =>
        congrFun (show l ∘ x = 0 from (aux w ⟨wX, hw.2⟩).le fun g hg => funext fun i => ?_) i
      have lj : ∀ a b, l (j a * b) = a * l b := l.map_smul
      have := congrArg l (congrFun (hx g hg) i)
      rw [MatRep.lin_apply, atX w wX g hg] at this
      simpa [mulVec, dotProduct, lj] using this
    · obtain ⟨g, hg, ne⟩ := not_forall₂.1 (loc w hw.1 wX)
      exact eq_zero_of_mulVec_eq_zero (det g ne) (by rw [sub_mulVec, one_mulVec, sub_eq_zero]; exact (hx g hg).symm)
  obtain ⟨n, e, l, eX, ne⟩ := ((o.mono d.le).eventually mχ ne).exists
  rw [← twist_mul] at ne
  exact ⟨T, d, (ok.mono d.le).series.exists_line (mul_mem (gen_eval (Λ := Λ⟦X⟧) mχ e .X (by simp [eX, PowerSeries.X_dvd_iff]))
    (power_mem_aux (tm_le_tm_of_le d.le m) dvd_rfl)) ne⟩

end ArtinAllFields.EF.MC.Annihilation
