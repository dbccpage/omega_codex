import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.CocycleApproximation.KernelSubgroup
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting

set_option autoImplicit false
open scoped Matrix Pointwise NumberField

noncomputable section
namespace ArtinGaloisProofs.CorestrictionAverage
open DworkFamily.St (Fld AbsGaloisRat Gal Qb Zb DecompositionGroupAt)
open ArtinGalois.Data (PlaceOfAlgebraicClosure ccOf DecompositionGroupAt₂ IsSamePlace LieOverSamePlace)

lemma emb (ψ ψ' : Qb →+* ℂ) : ∃ τ : AbsGaloisRat, ∀ z, ψ' z = ψ (τ z) := by
  let _ : Algebra Qb ℂ := ψ.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [RingHom.algebraMap_toAlgebra, eq_ratCast, eq_ratCast, map_ratCast])
  let f : Qb →ₐ[ℚ] ℂ := ψ'.toRatAlgHom
  refine ⟨f.restrictNormal' Qb, fun z => ?_⟩
  have := f.restrictNormal_commutes Qb z
  exact this.symm

lemma cc_spec (φ : Qb →+* ℂ) : ∀ z, φ (ccOf φ z) = star (φ z) := by
  obtain ⟨τ, hτ⟩ := emb φ ((starRingEnd ℂ).comp φ)
  exact Classical.epsilon_spec (p := fun c : AbsGaloisRat => ∀ z, φ (c z) = star (φ z)) ⟨τ, fun z => (hτ z).symm⟩

lemma cc_uniq (φ : Qb →+* ℂ) {c : AbsGaloisRat} (hc : ∀ z, φ (c z) = star (φ z)) : c = ccOf φ := by
  ext z; exact φ.injective ((hc z).trans (cc_spec φ z).symm)

def act (s : AbsGaloisRat) : PlaceOfAlgebraicClosure → PlaceOfAlgebraicClosure
  | .inl P => .inl (s⁻¹ • P)
  | .inr φ => .inr (φ.comp (s : Qb →+* Qb))

def dp : PlaceOfAlgebraicClosure → Subgroup AbsGaloisRat
  | .inl P => DecompositionGroupAt P
  | .inr φ => Subgroup.zpowers (ccOf φ)

lemma decompositionGroup_eq_inf_gal (F : Fld) (v : PlaceOfAlgebraicClosure) : DecompositionGroupAt₂ F v = dp v ⊓ Gal F := by cases v <;> rfl

lemma dp_act (s : AbsGaloisRat) (v : PlaceOfAlgebraicClosure) (x : AbsGaloisRat) : x ∈ dp (act s v) ↔ s * x * s⁻¹ ∈ dp v := by
  cases v with
  | inl P =>
    simp only [dp, act, DworkFamily.St.DecompositionGroupAt, MulAction.mem_stabilizer_iff]
    constructor
    · intro h; rw [mul_smul, mul_smul, h, smul_inv_smul]
    · intro h; rw [mul_smul, mul_smul] at h; exact ((smul_eq_iff_eq_inv_smul s).1 h)
  | inr φ =>
    have hc : ccOf (φ.comp (s : Qb →+* Qb)) = s⁻¹ * ccOf φ * s := (cc_uniq _ (fun z => by
      simp [AlgEquiv.mul_apply, cc_spec])).symm
    simp only [dp, act, hc, Subgroup.mem_zpowers_iff]
    have e : ∀ k : ℤ, (s⁻¹ * ccOf φ * s) ^ k = s⁻¹ * ccOf φ ^ k * s := fun k => by
      simpa using conj_zpow (a := s⁻¹) (b := ccOf φ) (i := k)
    simp only [e]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [← hk]; group⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; group⟩

lemma act_max (s : AbsGaloisRat) (v : PlaceOfAlgebraicClosure) (h : ∀ P, v = .inl P → P.IsMaximal) : ∀ P, act s v = .inl P → P.IsMaximal := by
  intro P hP
  cases v with
  | inl Q =>
    simp only [act, Sum.inl.injEq] at hP
    subst hP
    have := h Q rfl
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isMaximal_of_equiv _
  | inr φ => simp [act] at hP

lemma smul_prime (s : AbsGaloisRat) (P : Ideal Zb) [P.IsPrime] : (s • P).IsPrime := by
  rw [Ideal.pointwise_smul_eq_comap]; infer_instance

lemma under_smul (F : Fld) {g : AbsGaloisRat} (hg : g ∈ Gal F) (P : Ideal Zb) :
    (g • P).under (𝓞 F) = P.under (𝓞 F) := by
  ext a
  simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (algebraMap (𝓞 F) Zb a) = algebraMap (𝓞 F) Zb a := by
    apply NumberField.RingOfIntegers.ext
    change g⁻¹ (((a : F) : Qb)) = ((a : F) : Qb)
    exact mem_Gal.1 ((Gal F).inv_mem hg) _ (a : F).2
  rw [this]

lemma samePlace_refl (K : Fld) (w : PlaceOfAlgebraicClosure) : IsSamePlace K w w := by
  cases w with
  | inl P => exact (rfl : LieOverSamePlace K P P)
  | inr φ => exact Or.inl fun _ _ => rfl

lemma samePlace_symm (K : Fld) {w w' : PlaceOfAlgebraicClosure} (h : IsSamePlace K w w') : IsSamePlace K w' w := by
  cases w with
  | inl P => cases w' with
    | inl P' => exact (h : LieOverSamePlace K P P').symm
    | inr _ => exact h.elim
  | inr φ => cases w' with
    | inl _ => exact h.elim
    | inr φ' =>
      rcases h with h | h
      · exact Or.inl fun x hx => (h x hx).symm
      · exact Or.inr fun x hx => by rw [h x hx, star_star]

lemma exists_subset_representatives_pairwise_unrelated {α : Type} (R : α → α → Prop) (hr : ∀ a, R a a) (hs : ∀ a b, R a b → R b a) (S : Finset α) :
    ∃ T ⊆ S, (∀ a ∈ S, ∃ b ∈ T, R a b) ∧ ∀ a ∈ T, ∀ b ∈ T, R a b → a = b := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by simp, by simp⟩
  | insert a S _ ih =>
    obtain ⟨T, hT, h1, h2⟩ := ih
    by_cases ha : ∃ b ∈ T, R a b
    · refine ⟨T, hT.trans (Finset.subset_insert _ _), fun x hx => ?_, h2⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ha
      · exact h1 x hx
    · push Not at ha
      refine ⟨insert a T, Finset.insert_subset_insert _ hT, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨x, Finset.mem_insert_self _ _, hr x⟩
        · obtain ⟨b, hb, e⟩ := h1 x hx; exact ⟨b, Finset.mem_insert_of_mem hb, e⟩
      · rcases Finset.mem_insert.1 hx with ex | hx'
        · rcases Finset.mem_insert.1 hy with ey | hy'
          · rw [ex, ey]
          · subst ex; exact absurd hxy (ha y hy')
        · rcases Finset.mem_insert.1 hy with ey | hy'
          · subst ey; exact absurd (hs _ _ hxy) (ha x hx')
          · exact h2 x hx' y hy' hxy

lemma same_act (K F : Fld) (hKF : Gal K ≤ Gal F) (Z : Finset PlaceOfAlgebraicClosure)
    (hZd : ∀ v ∈ Z, ∀ v' ∈ Z, IsSamePlace F v v' → v = v')
    (hZm : ∀ v ∈ Z, ∀ P, v = .inl P → P.IsMaximal)
    {v v' : PlaceOfAlgebraicClosure} (hv : v ∈ Z) (hv' : v' ∈ Z) {s s' : AbsGaloisRat} (hs : s ∈ Gal F) (hs' : s' ∈ Gal F)
    (h : IsSamePlace K (act s v) (act s' v')) : v = v' ∧ ∃ τ ∈ Gal K, ∃ d ∈ dp v ⊓ Gal F, s' = d * s * τ := by
  cases v with
  | inl P =>
    cases v' with
    | inr _ => exact h.elim
    | inl P' =>
      have := (hZm _ hv P rfl).isPrime
      have := (hZm _ hv' P' rfl).isPrime
      have : (s⁻¹ • P).IsPrime := smul_prime _ _
      have : (s'⁻¹ • P').IsPrime := smul_prime _ _
      obtain ⟨τ, hτ, e⟩ := CharactersWithLocalConditions.trans_primes K (s⁻¹ • P) (s'⁻¹ • P') h
      have hτ' : τ ∈ Gal K := hτ
      have eP : P' = (s' * τ * s⁻¹) • P := by rw [mul_smul, mul_smul, ← e, smul_inv_smul]
      have hg : s' * τ * s⁻¹ ∈ Gal F := (Gal F).mul_mem ((Gal F).mul_mem hs' (hKF hτ')) ((Gal F).inv_mem hs)
      have hsame : IsSamePlace F (.inl P) (.inl P') := by
        show LieOverSamePlace F P P'
        rw [eP]; exact (under_smul F hg P).symm
      have hvv := hZd _ hv _ hv' hsame
      refine ⟨hvv, τ⁻¹, (Gal K).inv_mem hτ', s' * τ * s⁻¹, ⟨?_, hg⟩, by group⟩
      simp only [Sum.inl.injEq] at hvv
      subst hvv
      exact MulAction.mem_stabilizer_iff.2 eP.symm
  | inr φ =>
    cases v' with
    | inl _ => exact h.elim
    | inr φ' =>
      have hφ : ∀ {a b : AbsGaloisRat}, (∀ z, φ (a z) = φ (b z)) → a = b := fun hab =>
        AlgEquiv.ext fun z => φ.injective (hab z)
      have inv_ap : ∀ (g : AbsGaloisRat) (y : Qb), g (g⁻¹ y) = y := fun g y => by
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      rcases h with h | h
      · obtain ⟨τ, hτ⟩ := emb (φ.comp (s : Qb →+* Qb)) (φ'.comp (s' : Qb →+* Qb))
        simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe] at h hτ
        have hτK : τ ∈ Gal K := mem_Gal.2 fun x hx => s.injective (φ.injective ((hτ x).symm.trans (h x hx).symm))
        have hg : s * τ * s'⁻¹ ∈ Gal F := (Gal F).mul_mem ((Gal F).mul_mem hs (hKF hτK)) ((Gal F).inv_mem hs')
        have hsame : IsSamePlace F (.inr φ) (.inr φ') := Or.inl fun y hy => by
          have e1 := hτ (s'⁻¹ y)
          rw [inv_ap] at e1
          have e2 := mem_Gal.1 hg y hy
          simp only [AlgEquiv.mul_apply] at e2
          rw [e1, e2]
        have hvv := hZd _ hv _ hv' hsame
        refine ⟨hvv, τ, hτK, 1, ⟨(dp _).one_mem, (Gal F).one_mem⟩, ?_⟩
        simp only [Sum.inr.injEq] at hvv
        subst hvv
        rw [one_mul]
        exact hφ fun z => by rw [hτ z, AlgEquiv.mul_apply]
      · obtain ⟨τ, hτ⟩ := emb (φ.comp (s : Qb →+* Qb)) (φ'.comp ((ccOf φ' * s' : AbsGaloisRat) : Qb →+* Qb))
        simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, AlgEquiv.mul_apply, cc_spec] at h hτ
        have hτK : τ ∈ Gal K := mem_Gal.2 fun x hx => s.injective (φ.injective ((hτ x).symm.trans (h x hx).symm))
        have hg : s * τ * s'⁻¹ ∈ Gal F := (Gal F).mul_mem ((Gal F).mul_mem hs (hKF hτK)) ((Gal F).inv_mem hs')
        have hsame : IsSamePlace F (.inr φ) (.inr φ') := Or.inr fun y hy => by
          have e1 := hτ (s'⁻¹ y)
          rw [inv_ap] at e1
          have e2 := mem_Gal.1 hg y hy
          simp only [AlgEquiv.mul_apply] at e2
          rw [e1, e2]
        have hvv := hZd _ hv _ hv' hsame
        simp only [Sum.inr.injEq] at hvv
        subst hvv
        have ec : ccOf φ * s' = s * τ := hφ fun z => by
          rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, cc_spec, hτ z]
        have ec' : ccOf φ = s * τ * s'⁻¹ := by rw [← ec]; group
        have hd : (ccOf φ)⁻¹ = s' * τ⁻¹ * s⁻¹ := by rw [ec']; group
        refine ⟨rfl, τ, hτK, (ccOf φ)⁻¹, ⟨(dp (.inr φ)).inv_mem (Subgroup.mem_zpowers _), ?_⟩, ?_⟩
        · rw [hd]
          exact (Gal F).mul_mem ((Gal F).mul_mem hs' ((Gal F).inv_mem (hKF hτK))) ((Gal F).inv_mem hs)
        · rw [ec']; group

end ArtinGaloisProofs.CorestrictionAverage
