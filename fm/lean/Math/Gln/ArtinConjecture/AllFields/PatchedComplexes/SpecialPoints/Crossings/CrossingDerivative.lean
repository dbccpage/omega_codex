import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.Crossings.TaylorIntegrals
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.Crossings.KummerCharacters
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.Crossings.SecondOrder
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.S1.X
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.CyclicPatchedModules Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
  {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {Y : σ.Λ}

theorem q_der_natCast (d : Derivation ℤ σ.Λ σ.Λ) {k : Type} [CommRing k] (q : σ.Λ →+* k) (hp : (p : k) = 0) {x : σ.Λ}
    (h : (p : σ.Λ) ∣ x) : q (d x) = 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul, map_mul, map_natCast, hp, zero_mul]

theorem collision_der (lt : i < j.succ) (a : S.U₀) (h : v.1.H) (g : F.G) (hg : S.art (S.incl v.1 h) = S.toCl g) :
    (p : σ.Λ) ∣ σ.eis.der a (σ.π (σ.u i (S.incl v.1 h) - σ.u j.succ (S.incl v.1 h)))
      - (S.kummerClass a.1 g).val * σ.π (σ.δ.chr (S.emb j.succ (S.incl v.1 h))) := by
  have e1 := σ.der_eq a i (S.incl v.1 h) g hg
  have e2 := σ.der_eq a j.succ (S.incl v.1 h) g hg
  rw [if_neg (not_le.2 lt), add_zero] at e1
  rw [if_pos le_rfl] at e2
  convert dvd_sub e1 e2 using 1
  simp only [Spot.u, sub_sub_sub_cancel_right, map_sub]
  ring

theorem isFibreTaylorCondition_of_crossing (H : IsReal Pa Th) (sp : σ.IsReflectionTransition v i ρ) (deep : v.1.place.IsDeep F.G)
    (free : ∀ x : v.1.H, IsOfFinOrder x → x = 1) (cr : σ.Crossing v i 𝔤 Y) :
    ∃ (_ : 𝔤.IsPrime) (_ : PComplete p 𝔤.ResidueField),
      IsFibreTaylorCondition S (mapCoeff _ ((algebraMap σ.Λ 𝔤.ResidueField).comp σ.π) (specialPointMeasure σ)) := by
  classical
  obtain ⟨s, hs, g, e, hcoord, a₁, b₁, hD⟩ := cr.coord
  obtain ⟨pr, hc4⟩ := hcoord
  obtain ⟨reg, hτ, hind⟩ := hc4
  have inG : ∀ x, algebraMap σ.Λ (Localization.AtPrime 𝔤) x ∈ maximalIdeal _ → x ∈ 𝔤 := fun x hx =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔤 x).1 hx
  have hp : (p : σ.Λ) ∈ 𝔤 := inG _ (hτ 0)
  have hL : σ.eis.L ∈ 𝔤 := inG _ (hτ 1)
  have hY : Y ∈ 𝔤 := inG _ (hτ 2)
  have hg : g ∈ 𝔤 := inG _ (hτ 3)
  have hmem := fun x (hx : x ∈ ({σ.eis.L, σ.eis.L', Y} : Set σ.Λ)) => cr.mem (Ideal.subset_span hx)
  have hL' : σ.eis.L' ∈ 𝔤 := cr.le (hmem _ (by simp))
  let q := algebraMap σ.Λ 𝔤.ResidueField
  have qz : ∀ {x : σ.Λ}, x ∈ 𝔤 → q x = 0 := fun hx => Ideal.algebraMap_residueField_eq_zero.2 hx
  have qm : ∀ {x : σ.Λ}, q x = 0 → x ∈ 𝔤 := fun hx => Ideal.algebraMap_residueField_eq_zero.1 hx
  have kp : (p : 𝔤.ResidueField) = 0 := (map_natCast q p).symm.trans (qz hp)
  have qd : ∀ {x : σ.Λ}, (p : σ.Λ) ∣ x → q x = 0 := fun h => qz (Ideal.mem_of_dvd 𝔤 h hp)
  have := PComplete.of_isNilpotent (p := p) (A := 𝔤.ResidueField) ⟨1, by rw [pow_one]; exact kp⟩
  have : PComplete p σ.B := .of_mem (maximalIdeal σ.B) (by simpa using σ.eis_le Fld.Lev.p_mem_eis)
  set μ := mapCoeff S.LevelClassGroup ((algebraMap σ.Λ 𝔤.ResidueField).comp σ.π) (specialPointMeasure σ) with hμ
  have ev : ∀ f, S.IsFn f → q (σ.π (S.int (specialPointMeasure σ) f)) = S.int μ f := fun f hf => Fld.Lev.map_int (specialPointMeasure σ) hf ((algebraMap σ.Λ 𝔤.ResidueField).comp σ.π)
  have L1 : σ.eis.L = σ.π (S.int (specialPointMeasure σ) 1) := by rw [σ.L_eq, Fld.Lev.int_one]
  have L2 : σ.eis.L' = σ.π (S.int (specialPointMeasure σ) F.dε) := σ.L'_eq
  have one : S.int μ 1 = 0 := by rw [← ev 1 isFn_one, ← L1]; exact qz hL
  have dz : S.int μ F.dε = 0 := by rw [← ev _ isFn_dε, ← L2]; exact qz hL'
  let κ : S.U₀ → F.G → ℤ_[p] := fun a => fv (S.kummerClass a.1)
  have full : S.Full := σ.large.toFull
  have null : ∀ a : S.U₀, Null S (S.kummerClass a.1) := fun a =>
    ⟨⟨(BaseChange₃.isKummer_kummerClass_of_hypU (BaseChange₃.hypU_of_full full) a.2.1).1.1, (BaseChange₃.isKummer_kummerClass_of_hypU (BaseChange₃.hypU_of_full full) a.2.1).1.2⟩, a.2.2⟩
  have fκ : ∀ a, S.IsFn (κ a) := fun a => isFn_val (null a).1
  have d1 : ∀ (a : S.U₀) f, S.IsFn f → q (σ.eis.der a (σ.π (S.int (specialPointMeasure σ) f))) = S.int μ (f * κ a) := fun a f hf => by
    rw [← ev _ (hf.mul (fκ a)), ← sub_eq_zero, ← map_sub]
    exact qd (CyclicPatchedModules.der_int H a hf)
  have d2 : ∀ (a b : S.U₀) f, S.IsFn f →
      q (σ.eis.der b (σ.eis.der a (σ.π (S.int (specialPointMeasure σ) f)))) = S.int μ (f * (κ a * κ b)) := fun a b f hf => by
    rw [← mul_assoc, ← d1 b _ (hf.mul (fκ a)), ← sub_eq_zero, ← map_sub, ← map_sub]
    exact q_der_natCast _ q kp (CyclicPatchedModules.der_int H a hf)
  have dLk : ∀ a, q (σ.eis.der a σ.eis.L) = S.int μ (κ a) := fun a => by rw [L1, d1 a 1 isFn_one, one_mul]
  obtain ⟨a₀, ha₀⟩ := cr.dL
  have ne₀ : q (σ.eis.der a₀ σ.eis.L) ≠ 0 := fun h => ha₀ (qm h)
  refine ⟨pr, inferInstance, one, dz, ?_, fun hm => ?_⟩
  · obtain ⟨η, hη, eη⟩ := BaseChange₃.exists_lift full (null a₀).1 fun w hw _ g hgD o => (null a₀).2 g (by
      rw [← cl_coe (K := F.G) (S := S.set)]
      have := ((ArtinSoluble.Cl.map (L := w.D ⊓ F.G) (T := Set.univ) (K := F.G) (S := S.set) inf_le_right (Set.subset_univ _))).toMonoidHom.isOfFinOrder o
      rw [← Cl.map_cl (K := F.G) (S := S.set) inf_le_right (T := Set.univ) (Set.subset_univ _) (Subgroup.mem_inf.2 ⟨hgD, g.2⟩)]
      exact this)
    refine ⟨η, hη, fun h0 => ne₀ ?_⟩
    rw [dLk]
    have := (isFn_of_mem hη).p_dvd_int_sub μ (fκ a₀) fun g => by
      rw [toZMod_padicLift]; exact congrFun eη g
    rw [kp, zero_dvd_iff, h0, zero_sub, neg_eq_zero] at this
    exact this
  · obtain ⟨h0, hh, f1, f2⟩ := second_order kp one isFn_dε hm
    obtain ⟨A, B, eAB⟩ := Ideal.mem_span_pair.1 e
    let Lf : S.U₀ → 𝔤.ResidueField := fun a => q (σ.eis.der a σ.eis.L)
    let Yf : S.U₀ → 𝔤.ResidueField := fun a => q (σ.eis.der a Y)
    let Gf : S.U₀ → 𝔤.ResidueField := fun a => q (σ.eis.der a g)
    let hf : S.U₀ → 𝔤.ResidueField := fun a => hh (S.kummerClass a.1)
    have l' : ∀ a, q (σ.eis.der a σ.eis.L') = h0 * Lf a := fun a => by
      simp only [Lf]; rw [L2, d1 a _ isFn_dε, dLk]; exact f1 _ (null a)
    have l'' : ∀ a b, q (σ.eis.der b (σ.eis.der a σ.eis.L')) =
        h0 * q (σ.eis.der b (σ.eis.der a σ.eis.L)) + hf a * Lf b + hf b * Lf a := fun a b => by
      simp only [Lf, hf]; rw [dLk, dLk, L1, L2, d2 a b _ isFn_dε, d2 a b 1 isFn_one, one_mul]; exact f2 _ _ (null a) (null b)
    have z := qz hL; have z' := qz hL'; have zy := qz hY; have zg := qz hg
    have first : ∀ a, q s * (h0 * Lf a) = q B * Lf a := fun a => by
      have := congrArg (fun x => q (σ.eis.der a x)) eAB
      simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_natCast, map_mul, mul_zero, map_natCast,
        z, z', zy, zg, kp, zero_mul, add_zero, zero_add, sub_zero, l'] at this
      linear_combination -this
    have hB : q s * h0 = q B := mul_right_cancel₀ ne₀ (by linear_combination first a₀)
    have second : ∀ a b, Yf a * Gf b + Yf b * Gf a =
        (q (σ.eis.der a s) * h0 + q s * hf a - q (σ.eis.der a B)) * Lf b +
        (q (σ.eis.der b s) * h0 + q s * hf b - q (σ.eis.der b B)) * Lf a := fun a b => by
      have := congrArg (fun x => q (σ.eis.der b (σ.eis.der a x))) eAB
      simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_natCast, map_mul, mul_zero, map_natCast,
        z, z', zy, zg, kp, zero_mul, add_zero, zero_add, l', l''] at this
      simp only [Lf, Yf, Gf] at this ⊢
      linear_combination this + q (σ.eis.der b (σ.eis.der a σ.eis.L)) * hB
    have h2 : (2 : 𝔤.ResidueField) ≠ 0 := fun h => by
      have odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by have := σ.eis.odd; rwa [σ.p_eq] at this)
      obtain ⟨m, rfl⟩ := odd
      simp [h] at kp
    obtain ⟨cY, hcY⟩ := eq_mul_of_symm h2 second (a := a₁) (b := b₁) (fun h => hD (qm (by
      simpa [Eis.dL, Lf, Gf] using h)))
    let r := σ.eis.der a₀ σ.eis.L * Y - σ.eis.der a₀ Y * σ.eis.L
    have rC : r ∈ (σ.coll v i).map σ.π :=
      sub_mem (Ideal.mul_mem_left _ _ (hmem _ (by simp))) (Ideal.mul_mem_left _ _ (hmem _ (by simp)))
    have rd : ∀ x, σ.eis.der x r ∈ 𝔤 := fun x => qm (by
      simp only [r, map_sub, Derivation.leibniz, smul_eq_mul, map_add, map_mul, z, zy, zero_mul, add_zero]
      have e1 := hcY x; have e0 := hcY a₀
      simp only [Lf, Yf] at e1 e0
      rw [e1, e0]; ring)
    let δk : v.1.H →* σ.Bˣ := (σ.δ.chr.comp (S.emb j.succ).toMonoidHom).comp (S.incl v.1).toMonoidHom
    let δi : v.1.H →* σ.Bˣ := (σ.δ.chr.comp (S.emb i).toMonoidHom).comp (S.incl v.1).toMonoidHom
    let rho : v.1.H →* σ.Λ := (σ.π.toMonoidHom.comp (Units.coeHom σ.B)).comp (δi / δk)
    have term : ∀ h, σ.π (δk h) * (rho h - 1) = σ.π (σ.u i (S.incl v.1 h) - σ.u j.succ (S.incl v.1 h)) := fun h => by
      have : ((δk h : σ.Bˣ) : σ.B) * ((δi h / δk h : σ.Bˣ) : σ.B) = δi h := by rw [← Units.val_mul, mul_div_cancel]
      rw [show rho h = σ.π ((δi h / δk h : σ.Bˣ) : σ.B) from rfl, mul_sub, ← map_mul, this, mul_one, ← map_sub]
      simp [Spot.u, δi, δk]
    have hr : r ∈ Ideal.span (Set.range fun h => σ.π (δk h) * (rho h - 1)) := by
      refine (show (σ.coll v i).map σ.π ≤ _ from ?_) rC
      rw [Spot.coll, Ideal.map_le_iff_le_comap]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨h, rfl⟩
      exact Ideal.subset_span ⟨h, term h⟩
    have hρ : ∀ h, rho h - 1 ∈ 𝔤 := fun h => by
      have u : IsUnit (σ.π (δk h)) := (δk h).isUnit.map σ.π
      refine (Ideal.unit_mul_mem_iff_mem 𝔤 u).1 ?_
      rw [term]; exact cr.le (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨h, rfl⟩))
    have m := second_order_of_der (p := p) 𝔤 σ.eis.der rho (fun h => σ.π (δk h)) hρ (fun χ => by
      obtain ⟨a, ha⟩ := exists_unit v full free sp.l1 χ
      refine ⟨a, fun h => qm ?_⟩
      obtain ⟨g, hg, eg⟩ := ha h
      rw [term, ← eg]
      exact qd (collision_der sp.lt a h g hg)) hr rd
    obtain ⟨w, hw, t, ht, ewt⟩ := Submodule.mem_sup.1 m
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht
    have key := hind ![-t, -algebraMap _ _ (σ.eis.der a₀ Y), algebraMap _ _ (σ.eis.der a₀ σ.eis.L), 0] (by
      convert hw using 1
      simp [r, Fin.sum_univ_four] at ewt ⊢
      linear_combination -ewt) 2
    exact ne₀ (qz (inG _ (by simpa using key)))

end ArtinAllFields.CyclicPatchedModules.S1.X
