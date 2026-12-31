import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Rigidity
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.StrictCohomology
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Blocks
namespace ArtinSoluble.R.Nine.Point
open Polynomial IsLocalRing Lines Matrix System

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {W T : Set (Place p)} {Λ κ ν : Type} [CommRing Λ] [Field κ] [Algebra Λ κ]
  [Fintype ν] [DecidableEq ν] {ρ : MatRep D.GK ν Λ} {E : ImagQuad p} (P : Point D Λ κ D.pR W)
  [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ]

theorem xi_dvd (hE : D.K ≤ E.E) (hρ : ρ.IsRep Λ D.pR) (hT : IsLevel D.K T) (k : P.S ⊆ T) {R I : Type} [CommRing R] [IsLocalRing R]
    [Algebra Λ R] [Fintype I] (F : Iwasawa Λ (Cl D.K.toSubgroup T) →ₐ[Λ] R) (π : R →+* κ) (hl : IsLocalHom π) (s : κ →ₐ[Λ] R)
    (hπ : ∀ r, π (F r) = P.f (lower D.K.toSubgroup Λ k r)) (v : I → Place p) (hv : ∀ i, v i ∈ T) (hvp : ∀ i, v i ∉ pPlaces p)
    (c : I → D.GK) (hc : ∀ i, c i • v i = v i ∧ ∃ a, F (Iwasawa.of Λ (toCl _ T (c i))) = s a)
    (hreg : ∀ z ∈ T, z ∉ ⋃ i, (v i).prime D.K → ∃ g : D.GK, g • z = z ∧ P.a (toCl _ P.S g) ≠ 1)
    (hsel : ∀ h ∈ (spec ρ P.f).selmerCocyclesTrivialOn P.A T ((T \ E.P) \ ⋃ i, (v i).prime D.K),
      (∀ i, ∃ x, h (c i) = spec ρ P.f (c i) *ᵥ x - x) → ∃ x, ∀ g, h g = spec ρ P.f g *ᵥ x - x)
    (M : I → Matrix ν ν R) (hM : ∀ i, M i ∈ Ideal.span {m | ∃ g : D.GK, g • v i = v i ∧ spec ρ F g - 1 = m}) :
    F (xi ρ E T) ∣ ∏ i, (M i).det := by
  have := System.zpFinite hT
  let B := Iwasawa Λ (Cl D.K.toSubgroup T)
  let _ : Algebra B R := F.toRingHom.toAlgebra
  let _ : Algebra R κ := π.toAlgebra
  let _ : Algebra B κ := (π.comp F.toRingHom).toAlgebra
  let _ : Algebra B P.A := (lower D.K.toSubgroup Λ k).toRingHom.toAlgebra
  have : IsScalarTower B R κ := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B P.A κ := .of_algebraMap_eq hπ
  have : IsLocalHom (algebraMap R κ) := hl
  have : IsLocalHom (algebraMap B P.A) := ⟨(Iwasawa.isLocalHom_push (p := p) _).1⟩
  have hb := IsBalanced.xi hE hT
  have hu := isRep_twistBy (hρ.mono (P.le.trans k)) hT
  have e : (spec ρ F).base κ = spec ρ P.f := by
    ext g i j
    change π (F _) = P.f _
    rw [hπ, MatRep.twistBy_apply, MatRep.twistBy_apply, map_mul, lower_toCl, AlgHom.commutes]
  have hI : (spec ρ F).selmerDetIdeal B T (T \ E.P) = Ideal.span {F (xi ρ E T)} := by
    refine (hu.selmerDetIdeal_base R hb).trans ?_
    rw [← hu.span_selDet hb, Ideal.map_span, Set.image_singleton]; rfl
  rw [← Ideal.mem_span_singleton, ← hI]
  refine prod_det_mem_symbolIdeal (κ := κ) (Z₁ := (T \ E.P) \ ⋃ i, (v i).prime D.K) (𝒞 := Set.range c)
    (fun (g : D.GK) z hz => hb.stable g g.2 z hz) Set.diff_subset ?_ ?_ ?_ ?_ v (fun i => ⟨hv i, fun h => hvp i (E.P_subset h)⟩) ?_ M hM
  · obtain ⟨z, hz⟩ := E.nonempty_Pbar
    refine ⟨z, hb.lower hz, fun h => ?_⟩
    obtain ⟨i, g, -, rfl⟩ := Set.mem_iUnion.mp h
    exact hvp i (Place.smul_mem_pPlaces.mp (E.Pbar_subset_pPlaces hz))
  · intro z hz
    obtain ⟨g, hg, h⟩ := hreg z hz.1.1 hz.2
    have h1 := (P.det_ne_zero h (ρ g)).isUnit
    rw [← spec_eq, ← e] at h1
    refine ⟨g, hg, IsUnit.sub_iff.mp ((isUnit_iff_isUnit_det _).mpr (isUnit_of_map_unit π _ ?_))⟩
    rw [π.map_det, map_sub, map_one]; exact h1
  · rintro _ ⟨i, rfl⟩
    obtain ⟨h, a, ha⟩ := hc i
    refine ⟨⟨v i, ⟨hv i, fun h => hvp i (E.P_subset h)⟩, h⟩, ?_⟩
    obtain ⟨N, hN⟩ : ∃ N, spec ρ F (c i) - 1 = s.mapMatrix N :=
      ⟨a • (ρ (c i)).map (algebraMap Λ κ) - 1, by rw [map_sub, map_one, spec_apply, ha]; congr 1; ext; simp⟩
    obtain ⟨S, hS⟩ := exists_mul_mul_self (toLinAlgEquiv' N)
    obtain ⟨S, rfl⟩ := toLinAlgEquiv'.surjective S
    rw [← map_mul, ← map_mul] at hS
    exact ⟨s.mapMatrix S, by rw [hN, ← map_mul, ← map_mul, toLinAlgEquiv'.injective hS]⟩
  · rw [e]
    exact fun h hh ht hC => hsel h ⟨⟨hh.mul, hh.cont.extend (IsCont.jacobson_le _), hh.unr⟩, ht⟩ fun i => hC _ ⟨i, rfl⟩
  · intro z hz
    by_cases h : z ∈ ⋃ i, (v i).prime D.K
    · obtain ⟨i, g, hg, e⟩ := Set.mem_iUnion.mp h
      exact .inr ⟨i, ⟨g, hg⟩, e⟩
    · exact .inl ⟨hz, h⟩

variable (p Λ κ) in
theorem exists_ring : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : Algebra Λ R) (π : R →+* κ) (s : κ →ₐ[Λ] R) (u y : R),
    IsLocalHom π ∧ (∀ (Q : κ[X]) (n k : ℕ), y ^ n ∣ Q.eval₂ s.toRingHom y * u ^ k → X ^ n ∣ Q) ∧
    ∀ (G ι : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [Finite ι] (τ φ : Option ι → G)
      (f : Iwasawa Λ G →ₐ[Λ] κ) (a : κ), IsFreeFamily p (Sum.elim τ φ) → ∃ F : Iwasawa Λ G →ₐ[Λ] R, (∀ r, π (F r) = f r) ∧
      F (.of Λ (τ none)) = s (f (.of Λ (τ none))) ∧ (1 + s a * y) * F (.of Λ (φ none)) = s (f (.of Λ (φ none))) ∧
      ∀ i, F (.of Λ (τ (some i))) = s (f (.of Λ (τ (some i)))) * (1 + u) ∧ F (.of Λ (φ (some i))) = s (f (.of Λ (φ (some i)))) := by
  let s : κ →ₐ[Λ] PowerSeries (PowerSeries κ) := ⟨PowerSeries.C.comp PowerSeries.C, fun r => by simp [PowerSeries.algebraMap_apply]⟩
  have hs : ∀ a, s a = PowerSeries.C (PowerSeries.C a) := fun _ => rfl
  refine ⟨PowerSeries (PowerSeries κ), inferInstance, inferInstance, inferInstance,
    PowerSeries.constantCoeff.comp PowerSeries.constantCoeff, s, PowerSeries.C PowerSeries.X, PowerSeries.X,
    ⟨fun a h => PowerSeries.isUnit_iff_constantCoeff.mpr (PowerSeries.isUnit_iff_constantCoeff.mpr h)⟩, fun Q n k h => ?_, ?_⟩
  · have e : ∀ Q : κ[X], Q.eval₂ s.toRingHom PowerSeries.X = PowerSeries.map PowerSeries.C (Q : PowerSeries κ) := fun Q => by
      induction Q using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, eval₂_add, hp, hq, Polynomial.coe_add]
      | monomial n a => simp [← C_mul_X_pow_eq_monomial, hs]
    rw [e, ← map_pow, PowerSeries.X_pow_dvd_iff] at h
    refine X_pow_dvd_iff.mpr fun d hd => ?_
    have := h d hd
    rw [PowerSeries.coeff_mul_C] at this
    simpa [PowerSeries.X_ne_zero] using this
  · intro G ι _ _ _ _ τ φ f a hfree
    obtain ⟨b, hb⟩ := (PowerSeries.isUnit_iff_constantCoeff (φ := 1 + s a * PowerSeries.X).mpr (by simp)).exists_right_inv
    obtain ⟨f₁, a₁, b₁⟩ := deform hfree f (Sum.elim (·.elim 1 fun _ => 1 + .X) 1) (by rintro ((_ | _) | _) <;> simp)
    obtain ⟨F, a₂, b₂⟩ := deform hfree f₁ (Sum.elim 1 (·.elim b 1)) (by
      rintro (_ | _ | _) <;> simp
      simpa using congrArg PowerSeries.constantCoeff hb)
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr] at b₁ b₂
    refine ⟨F, by simp [a₁, a₂], by simp [b₁, b₂, hs], ?_, by simp [b₁, b₂, hs]⟩
    rw [b₂.2, mul_left_comm, Option.elim_none, hb]; simp [b₁, hs]

set_option maxHeartbeats 500000 in
theorem pow_dvd_charpoly (hE : D.K ≤ E.E) (hρ : ρ.IsRep Λ D.pR) (hs : Spans κ ρ) {g : D.GK} (hg : eps p g = 1) (hΓ : D.toΓ g ≠ 1)
    {ℓ : ν → κ} (hℓ : IsLineMat 1 (spec ρ P.f g) ℓ 0 0) {w : Place p} {τ φ : D.GK} (hw : Marked.IsDeep ⟨w, τ, φ⟩ D.K)
    (hwS : w ∈ D.pR) (hW : W ⊆ w.prime D.K) {δ e : Λ} {α : κ} {Φ : Matrix ν ν Λ} (hΦ : ρ φ = e • Φ)
    (hδ : algebraMap Λ κ δ * P.χ τ = 1) (hα : α * algebraMap Λ κ e * P.χ φ = 1) {H : Λ[X]} {d : ℕ} (hd : H.natDegree ≤ d)
    (hZ4 : ∀ T, D.IsGoodModulus T → IsFreeFamily p ![cl D.K T τ, cl D.K T φ] → xi ρ E T ∈ Ideal.span
      {algebraMap Λ _ δ * Iwasawa.of Λ (toCl _ T τ) - 1, aeval (algebraMap Λ _ e * Iwasawa.of Λ (toCl _ T φ)) H})
    {n : ℕ} (hn : (X - C α) ^ n ∣ (H.reflect d).map (algebraMap Λ κ)) (N : Matrix ν ν κ) :
    (X - C α) ^ n ∣ (Φ.map (algebraMap Λ κ) + N * (ρ τ - δ • 1).map (algebraMap Λ κ)).charpoly := by
  have hwp : w ∉ pPlaces p := hw.moving.not_mem_pPlaces
  obtain ⟨m, Q, hQ, hl, hkill⟩ := (MatRep.seesPairs_coset (odd D) (P.isRep hρ) (P.deepCoset hg) (P.sah_spec hρ hs)
    (P.sah_tate_spec hρ hs) hℓ).exists_kill_unramified (odd D) (.xi hE P.good.toIsLevel) (P.isRep hρ) hw
    (fun x hx => (D.mem_Kω.mp (D.K1_le_Kω (D.K1_fixed x (hw.moving.toAbsoluteGalois_eq_one_of_mem_inertia hx)))).1)
    ⟨P.le hwS, fun h => hwp (E.P_subset h)⟩ (fun v hv => P.localInv_spec _ hv.1.1 fun h => hv.2 (hW h))
    (fun v hv => P.localInv_tate _ hv.1 fun h => hv.2 ⟨hv.1, fun h' => by
      obtain ⟨x, -, rfl⟩ := hW h
      exact hwp (Place.smul_mem_pPlaces.mp (E.P_subset h'))⟩)
  have hT := P.good_lines hΓ hQ hl.new.deep
  obtain ⟨Q₁, hQ₁, hg₁, -, ho, hr⟩ := exists_aux P.a P.eps_z P.a_z hT.toIsLevel Set.subset_union_left
  have hU := goodModulus_union hT hQ₁ hg₁
  have k : P.S ⊆ P.S ∪ primes D.K Q ∪ Q₁ := fun _ h => .inl (.inl h)
  have := System.zpFinite hU.toIsLevel
  let v : Option (Fin m) → Place p := (·.elim w fun i => (Q i).w)
  let t : Option (Fin m) → D.GK := (·.elim τ fun i => ⟨(Q i).τ, (hl.new.deep i).isTau.1.2⟩)
  let f : Option (Fin m) → D.GK := (·.elim φ fun i => ⟨(Q i).φ, (hl.new.deep i).isFrob.mem⟩)
  have hdeep : ∀ o, Marked.IsDeep ⟨v o, t o, f o⟩ D.K := by rintro (_ | i); exacts [hw, hl.new.deep i]
  have ht : ∀ o, t o • v o = v o := fun o => Place.mem_D.mp (Place.I_le_D _ (hdeep o).isTau.1.1)
  have hf : ∀ o, f o • v o = v o := fun o => Place.mem_D.mp (hdeep o).isFrob.mem_D
  have hv : ∀ o, v o ∈ P.S ∪ primes D.K Q := by
    rintro (_ | i); exacts [.inl (P.le hwS), .inr (Set.mem_iUnion.mpr ⟨i, Place.mem_prime_self _ _⟩)]
  have hUv : ⋃ o, (v o).prime D.K = w.prime D.K ∪ primes D.K Q := Set.iUnion_option _
  have hfree := isFree_of_onto ho hdeep hv (by
    rintro (_ | i) (_ | j) h hh e
    · rfl
    · exact (hl.new.not_mem j ((show h • w = (Q j).w from e) ▸ P.good.stable h hh _ (P.le hwS))).elim
    · exact (hl.new.not_mem i ((P.good.stable.smul_mem_iff hh).mp ((show h • (Q i).w = w from e) ▸ P.le hwS))).elim
    · rw [hl.new.inj i j h hh e]) hU.stable
  obtain ⟨R, _, _, _, π, s, u, y, hπ, hdiv, hdef⟩ := exists_ring p Λ κ
  obtain ⟨F, hF, Fτ, Fφ, FQ⟩ := hdef _ _ _ _ (P.f.comp (lower D.K.toSubgroup Λ k)) (algebraMap Λ κ e * P.χ φ) hfree
  simp only [cl_coe, AlgHom.comp_apply, lower_toCl k, ← χ_apply] at Fτ Fφ FQ
  have Fδ : algebraMap Λ R δ * F (.of Λ (toCl _ _ τ)) = 1 := by
    rw [← map_one s, ← hδ, map_mul, s.commutes]; exact congrArg _ Fτ
  have Fα : (y + s α) * (algebraMap Λ R e * F (.of Λ (toCl _ _ φ))) = 1 := by
    have h := congrArg s hα
    simp only [map_mul, s.commutes, map_one, show f none = φ from rfl] at h Fφ
    linear_combination s α * algebraMap Λ R e * Fφ + (1 - y * algebraMap Λ R e * F (.of Λ (toCl _ _ φ))) * h
  have lowerb : y ^ n ∣ F (xi ρ E _) := by
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp (hZ4 _ hU (by
      intro i
      obtain ⟨x, h1, h2⟩ := hfree (![.inl none, .inr none] i)
      refine ⟨x, by fin_cases i <;> exact h1, fun j hj => ?_⟩
      fin_cases i <;> fin_cases j
      exacts [(hj rfl).elim, h2 (.inr none) Sum.inr_ne_inl, h2 (.inl none) Sum.inl_ne_inr, (hj rfl).elim]))
    rw [← hab]
    simp only [map_add, map_mul, map_sub, map_one, AlgHom.commutes, ← aeval_algHom_apply, Fδ, sub_self, mul_zero, zero_add]
    rw [aeval_def, ← eval₂_reflect_of_mul _ Fα hd]
    refine .mul_left (.mul_right ?_ _) _
    simpa [eval₂_map, eval₂_pow] using eval₂_dvd (s : κ →+* R) (y + s α) hn
  generalize hΨ : Φ.map (algebraMap Λ κ) + N * (ρ τ - δ • 1).map (algebraMap Λ κ) = Ψ
  have upper := P.xi_dvd hE hρ hU.toIsLevel k F π hπ s hF v (fun o => .inl (hv o)) (fun o => (hdeep o).moving.not_mem_pPlaces)
    (·.elim τ fun i => f (some i)) (by rintro (_ | i); exacts [⟨ht none, _, Fτ⟩, ⟨hf (some i), _, (FQ i).2⟩])
    (by
      rw [hUv]
      rintro z ((hz | hz) | hz) hn
      · exact P.reg z hz fun h => hn (.inl (hW h))
      · exact (hn (.inr hz)).elim
      · have hφ := D.isFrob_someFrob D.K le_rfl z
        exact ⟨_, Place.mem_D.mp hφ.mem_D, hr z hz _ hφ⟩)
    (by
      rw [hUv]
      rintro h ⟨hh, htr⟩ hc
      refine hkill h ⟨⟨hh.mul, hh.cont, ?_⟩, fun z hz => htr z ⟨⟨k hz.1.1, hz.1.2⟩, ?_⟩⟩ ?_ fun i => ?_
      · rintro x ⟨z, hz, hx⟩
        by_cases h1 : z ∈ Q₁
        · obtain ⟨a, ha⟩ := htr z ⟨⟨.inr h1, fun h => hz (hT.pPlaces_subset (E.P_subset h))⟩,
            fun h => hz (h.imp_left (prime_subset P.good.stable (P.le hwS) ·))⟩
          rw [ha x (Place.mem_D.mp (z.I_le_D hx)), MatRep.lin_apply, (P.isRep hρ).unr x ⟨z, fun h => hz (.inl h), hx⟩,
            one_mulVec, sub_self]
        · exact hh.unr x ⟨z, fun h => h.elim hz h1, hx⟩
      · rintro (h | h)
        · exact hz.2 h
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
          exact Set.disjoint_left.mp (disjoint_prime P.good.stable (hl.new.not_mem i)) hz.1.1 hi
      · simp only [inK_coe]; exact hc none
      · obtain ⟨x, hx⟩ : ∃ x, h (inK D.K (Q i).φ) = spec ρ P.f (inK D.K (Q i).φ) *ᵥ x - x := by
          rw [inK_of_mem (hl.new.deep i).isFrob.mem]; exact hc (some i)
        rw [hx, dotProduct_sub, dotProduct_mulVec, (hl.line i).vecMul_φ]; simp)
    (·.elim ((y + s α) • 1 - s.mapMatrix Ψ) fun _ => u • 1)
    (by
      rintro (_ | i)
      · have e1 : (-(y + s α)) • (spec ρ F φ - 1) = (y + s α) • 1 - s.mapMatrix (Φ.map (algebraMap Λ κ)) := by
          rw [neg_smul, smul_sub, neg_sub, spec_apply, hΦ]; congr 1; ext i j
          simp; linear_combination algebraMap Λ R (Φ i j) * Fα
        have e2 : algebraMap Λ R δ • (spec ρ F τ - 1) = s.mapMatrix ((ρ τ - δ • 1).map (algebraMap Λ κ)) := by
          rw [smul_sub, spec_apply, smul_smul, Fδ]; ext i j
          by_cases h : i = j <;> simp [h, -algebraMap_smul]
        rw [Option.elim_none, ← hΨ, map_add, map_mul, ← sub_sub, ← e1, ← e2]
        exact sub_mem (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨φ, hf none, rfl⟩))
          (Ideal.mul_mem_left _ _ (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨τ, ht none, rfl⟩)))
      · refine Ideal.subset_span ⟨t (some i), ht _, ?_⟩
        have hI := (hl.new.deep i).isTau.1.1
        have h1 : toCl _ P.S (t (some i)) = 1 := (cl_coe _).symm.trans (cl_eq_one_of_mem_I (hl.new.not_mem i) hI)
        rw [spec_apply, (FQ i).1, hρ.unr _ ⟨_, fun h => hl.new.not_mem i (P.le h), hI⟩, χ_apply, h1]
        simp [add_smul])
  rw [X_sub_C_pow_dvd_iff]
  refine hdiv _ n (Fintype.card ν * m) ((lowerb.trans upper).trans (dvd_of_eq ?_))
  rw [eval₂_comp, ← eval_map, ← charpoly_map, eval_charpoly, Fintype.prod_option]
  simp [pow_mul, smul_one_eq_diagonal]

end ArtinSoluble.R.Nine.Point
