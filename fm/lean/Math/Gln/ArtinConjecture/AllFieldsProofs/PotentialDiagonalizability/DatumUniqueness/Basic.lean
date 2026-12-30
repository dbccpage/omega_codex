import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.SamePeriodMatrix
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.Functoriality
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Attached.CoefficientExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DatumUniqueness
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem isAttachedWithin_congr {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ}
    {o : OE E →ₐ[ℤ_[p]] OE E'} {𝒦 M : PadicCoeffField p} {ϖ : OE E} {δ δ' : Dat lam o} (hA : δ'.A0 = δ.A0)
    (hg : δ'.γ = δ.γ) {ρ : LRep p n} (a : IsAttachedWithin 𝒦 M ϖ δ ρ) : IsAttachedWithin 𝒦 M ϖ δ' ρ := by
  intro κ m
  obtain ⟨δ₁, H, ρ₁, e1, e2, e3, e4, e5⟩ := a κ m
  exact ⟨δ₁, H, ρ₁, e1.trans hA.symm, by rw [hg]; exact e2, e3, e4, e5⟩

def swapγ {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A} (δ δ' : Dat lam o) (U : GL (Fin n) (BdRPlusWithCoefficients p A))
    (hU : Del lam o * (δ.γ⁻¹ * δ'.γ).val = U.val * Del lam o) : Dat lam o where
  P := δ.P
  Q := δ.Q
  c := δ.c
  PQ := δ.PQ
  A0 := δ.A0
  phi := δ.phi
  sm := δ.sm
  γ := δ'.γ
  M := δ.M * U
  lat := by
    have e : δ'.γ.val = δ.γ.val * (δ.γ⁻¹ * δ'.γ).val := by
      rw [← Units.val_mul, mul_inv_cancel_left]
    rw [e, ← Matrix.mul_assoc, δ.lat, Matrix.mul_assoc, hU, ← Matrix.mul_assoc, Units.val_mul]

theorem datOf_two {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A} {𝒜 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)}
    (hX : ∃! X, IsFrobeniusGaugeMatrix 𝒜 X) {δ δ' : Dat lam o} (d : IsDatOf 𝒜 δ) (d' : IsDatOf 𝒜 δ') :
    δ'.A0 = δ.A0 ∧ ∃ U : GL (Fin n) (BdRPlusWithCoefficients p A), Del lam o * (δ.γ⁻¹ * δ'.γ).val = U.val * Del lam o := by
  obtain ⟨X, H, x1, a2, a3⟩ := d
  obtain ⟨X', H', x1', b2, b3⟩ := d'
  obtain rfl := hX.unique x1 x1'
  refine ⟨Units.ext (b2.trans a2.symm), H⁻¹ * H', ?_⟩
  set W := 𝒜.map (coeffAinfToBdRPlus p A) * X.val.map (iota p A) with hW
  have e : W * δ'.γ.val = W * δ.γ.val * (δ.γ⁻¹ * δ'.γ).val := by
    rw [Matrix.mul_assoc W, ← Units.val_mul, mul_inv_cancel_left]
  symm
  calc (H⁻¹ * H').val * Del lam o = H⁻¹.val * (W * δ'.γ.val) := by
        rw [Units.val_mul, Matrix.mul_assoc, b3]
    _ = H⁻¹.val * (H.val * Del lam o * (δ.γ⁻¹ * δ'.γ).val) := by rw [e, a3]
    _ = Del lam o * (δ.γ⁻¹ * δ'.γ).val := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mul]

theorem pt_dwork (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (X : DistinguishedElementData B.𝒦 E) {N : ℕ}
    (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (hP : ∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u ∧ (h i)⁻¹.val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u)
    {A : Type} [CommRing A] [Algebra ℤ_[p] A] (c : Coef p A) (o : OE E →ₐ[ℤ_[p]] A) :
    ∃! Y, IsFrobeniusGaugeMatrix ((X.mat st h).map (toR o)) Y := by
  obtain ⟨S, s1, -, -, s2⟩ := (PadicHodge.coeffAinfFacts_holds p).nice E inferInstance
  have m : X.mat st h ∈ PadicHodge.Mv.entM n S.toSubring :=
    PadicHodge.Mv.tup_mem_submonoid _ (fun i a b => (s1 _).2
      (PadicHodge.nice_Sfr PadicHodge.fl1 (PadicHodge.coeffAinfFacts_holds p) inferInstance inferInstance X.u1 (hP i a b).1))
      fun i => PadicHodge.Mv.Dm_mem_entM_of_mem _ ((s1 _).2 (X.nice _)) _
  obtain ⟨k, ℬ, e⟩ : X.mat st h ∈ PadicHodge.Mv.dvM n ((1 : OE E) ⊗ₜ[ℤ_[p]] xi p) :=
    PadicHodge.Mv.tup_mem_submonoid _ (fun i => PadicHodge.Mv.mem_divisibility_set_of_isUnit _ _ (h i).isUnit)
      fun i => PadicHodge.Mv.Dm_mem_dvM_of_dvd _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ _)).trans X.prod.dvd) _
  rw [Algebra.TensorProduct.tmul_pow, one_pow] at e
  have e' : (X.mat st h).map (toR o) * ℬ.map (toR o) = iR p A (xi p) ^ k • (1 : Matrix (Fin n) (Fin n) _) := by
    rw [← Matrix.map_mul, e, PadicHodge.map_smul_one, Matrix.map_one _ (map_zero _) (map_one _), PadicHodge.O.tensorAinfMap_tmul,
      map_one, ← map_pow]
    rfl
  exact ((PadicHodge.dwork PadicHodge.fl1 PadicHodge.ai PadicHodge.max) A c n k ((X.mat st h).map (toR o)) (ℬ.map (toR o))
    (fun i j => s2 _ (m i j) A o) e').1

theorem inc_comp {E E' E'' : PadicCoeffField p} (h : E ≤ E') (h' : E' ≤ E'') : (inc h').comp (inc h) = inc (h.trans h') :=
  AlgHom.ext fun _ => rfl

theorem map_map_inclusion_trans {E E' E'' : PadicCoeffField p} (h : E ≤ E') (h' : E' ≤ E'') (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) :
    (𝒜.map (toR (inc h))).map (mx (inc h')).R = 𝒜.map (toR (inc (h.trans h'))) := by
  ext i j
  simp only [Matrix.map_apply, PadicHodge.toR, RingHom.comp_apply, PadicHodge.mx_R_mx_R_eq_comp, inc_comp]

theorem main (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (X : DistinguishedElementData B.𝒦 E) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (hP : X.ExactPositionPoint st h) (ρ ρ' : LRep p n) :
    IsAttachedToBreuilKisinPoint B.M ϖ X st h ρ → IsAttachedToBreuilKisinPoint B.M ϖ X st h ρ' → ConnectsWithin B.M ρ ρ' := by
  rintro ⟨E₁, fd₁, h₁, δ₁, H₁, d₁, r₁, a₁⟩ ⟨E₂, fd₂, h₂, δ₂, H₂, d₂, r₂, a₂⟩
  let E'' : PadicCoeffField p := E₁ ⊔ E₂
  have : FiniteDimensional ℚ_[p] E'' := IntermediateField.finiteDimensional_sup E₁ E₂
  have k₁ : E₁ ≤ E'' := le_sup_left
  have k₂ : E₂ ≤ E'' := le_sup_right
  have c₁ : Coef p (OE E₁) := (PadicHodge.nat.fin E₁ fd₁).1
  have c₂ : Coef p (OE E₂) := (PadicHodge.nat.fin E₂ fd₂).1
  have c'' : Coef p (OE E'') := (PadicHodge.nat.fin E'' inferInstance).1
  obtain ⟨δ₁', o₁, -⟩ := ((PadicHodge.bas p).L _ E n _ _ δ₁ c₁).map _ (inc k₁) (inc (h₁.trans k₁)) c''
    (inc_comp h₁ k₁)
  obtain ⟨δ₂', o₂, -⟩ := ((PadicHodge.bas p).L _ E n _ _ δ₂ c₂).map _ (inc k₂) (inc (h₁.trans k₁)) c''
    (inc_comp h₂ k₂)
  have d₁' := PadicHodge.Mv.datOf_map PadicHodge.ai PadicHodge.nat c₁ c'' (inc k₁) (inc_comp h₁ k₁) d₁ o₁
  have d₂' := PadicHodge.Mv.datOf_map PadicHodge.ai PadicHodge.nat c₂ c'' (inc k₂) (inc_comp h₂ k₂) d₂ o₂
  rw [map_map_inclusion_trans] at d₁' d₂'
  have R₁ := ((ratMap B ϖ δ₁).2.2 (inc k₁) δ₁' (inc_comp h₁ k₁) o₁).1 H₁ r₁
  have R₂ := ((ratMap B ϖ δ₂).2.2 (inc k₂) δ₂' (inc_comp h₂ k₂) o₂).1 H₂ r₂
  have A₁ := attached_of_coeff_extension B ϖ hE h₁ k₁ (lamOfK n st) δ₁ δ₁' o₁ ρ a₁
  have A₂ := attached_of_coeff_extension B ϖ hE h₂ k₂ (lamOfK n st) δ₂ δ₂' o₂ ρ' a₂
  obtain ⟨hA0, U, hU⟩ := datOf_two (pt_dwork B X st h hP.1 c'' (inc (h₁.trans k₁))) d₁' d₂'
  have Rs : Rational B.𝒦 B.M ϖ (swapγ δ₁' δ₂' U hU) (H₁ ⊓ H₂) :=
    { geM := le_inf R₁.geM R₂.geM
      le := inf_le_left.trans R₁.le
      fixA0 := R₁.fixA0
      fixγ := fun g hg => R₂.fixγ g (Subgroup.mem_inf.1 hg).2
      res := fun g hg => R₁.res g (Subgroup.mem_inf.1 hg).1 }
  exact sameP B ϖ hE (h₁.trans k₁) (lamOfK n st) δ₁' (swapγ δ₁' δ₂' U hU) H₁ (H₁ ⊓ H₂) R₁ Rs rfl ρ ρ' A₁
    (isAttachedWithin_congr (δ := δ₂') (δ' := swapγ δ₁' δ₂' U hU) hA0.symm rfl A₂)

end ArtinAllFieldsProofs.DatumUniqueness
