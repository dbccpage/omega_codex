import Gln.AnabelianGeometry.TeichmullerForms.Prym.ConjugateBases
import Gln.AnabelianGeometry.TeichmullerForms.Prym.FixedTorsion
import Gln.AnabelianGeometry.TeichmullerForms.Prym.TateMatrix
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.ConjugateTorus

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Rigidity Moduli Siegel Matrix

variable {ι : Type} [Fintype ι] (F : Type) [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] (p : ℕ) {G : Type}
  [Group G] (Λ : Subgroup G) [MulSemiringAction G F] [SMulCommClass G ℂ F]

def IsPrymNull [Fact p.Prime] [DecidableEq ι] (ϑ : (ι × Fin 8 ⊕ ι × Fin 8 → ℚ_[p]) → ℂ) : Prop :=
  ∃ (τ : Matrix ι ι ℂ) (u : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ_[p]) (ν : ℤ_[p]ˣ) (κ : ℂ), IsPrymPeriod F p Λ τ ∧
    (∀ y z, pairing (u *ᵥ y) (u *ᵥ z) = ν * pairing y z) ∧ κ ≠ 0 ∧ ϑ = κ • e8Theta τ u

variable {F p Λ} [Fact p.Prime] [DecidableEq ι] {g : ℕ} {ϑ : (ι × Fin 8 ⊕ ι × Fin 8 → ℚ_[p]) → ℂ}

theorem IsPrymNull.conj [Fintype G] {C C' : GaloisCurve ℂ g G} (h : IsPrymNull C.F p Λ ϑ) (σ : ℂ ≃+* ℂ)
    (hσ : C.MapsTo (σ : ℂ →+* ℂ) C') : IsPrymNull C'.F p Λ (σ ∘ ϑ) := by
  obtain ⟨τ, w, ν, κ, ⟨k, x, u, h⟩, hw, hκ, rfl⟩ := h
  obtain ⟨ε, hε, hG, htop⟩ := hσ
  have onto : Function.Surjective ε := fun f =>
    IntermediateField.adjoin_le_subfield ℂ _ (K := ε.fieldRange)
      (Set.range_subset_iff.2 (σ.surjective.forall.2 fun c => ⟨_, hε c⟩)) (by simp)
      (htop.ge (IntermediateField.mem_top (x := f)))
  obtain ⟨τ', hτ', Φ, w', ν', κ', hΦ, -, hw', -, hκ', H⟩ := exists_conjugateTorus p σ h.mem
  obtain ⟨φ, hφ⟩ := h.exists_abelMap
  obtain ⟨u', -, h', -⟩ := h.exists_conj (ε := .ofBijective ε ⟨ε.injective, onto⟩) (NeZero.pos _) hφ hε hG hτ' hΦ
  refine ⟨τ', w' * w, ν' * ν, σ κ * κ', ⟨k, _, u', h'⟩, fun y z => ?_, by simp [hκ, hκ'], ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hw', hw, Units.val_mul, mul_assoc]
  · rw [mul_smul, ← H]
    exact funext fun y => map_mul σ _ _

theorem IsSemilinear.mapDomain_sub_mem {σ : ℂ ≃+* ℂ} {ε : F ≃+* F} (hε : IsSemilinear σ ε) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ f : F, (∀ v : Place ℂ F, (n : ℤ) ∣ v.ord f) → ∃ a, ε f = f * a ^ n) {D : Divisor ℂ F}
    (hD : n • D ∈ principalDivisors ℂ F) : D.mapDomain hε.points - D ∈ principalDivisors ℂ F := by
  obtain ⟨f, hf, hD⟩ := hD
  have ord (v : Place ℂ F) : v.ord f = n * D v := by simpa using DFunLike.congr_fun hD v
  obtain ⟨a, ha⟩ := h f fun v => ⟨_, ord v⟩
  have a₀ : a ≠ 0 := by rintro rfl; simp [hn, hf] at ha
  refine ⟨a, a₀, Finsupp.ext (hε.points.surjective.forall.2 fun v => ?_)⟩
  have := hε.ord_points v f
  rw [ha, Place.ord_mul _ hf (pow_ne_zero _ a₀), Place.ord_pow, ord, ord, ← mul_add] at this
  rw [principalDivisor_apply, Finsupp.sub_apply, Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply,
    ← mul_left_cancel₀ (mod_cast hn) this, add_sub_cancel_left]

theorem IsPrymNull.exists_conj_eq_smul {P : ProfiniteGrp.{0}} (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (X : ProCurve K g P) {N : OpenNormalSubgroup P}
    {Λ : Subgroup (Deck N)} (η : K →+* ℂ) {C : GaloisCurve ℂ g (Deck N)} (hC : (X.level N).MapsTo η C)
    (h : IsPrymNull C.F p Λ ϑ) (σ : ℂ ≃+* ℂ) (σ₀ : K ≃+* K) (hσ : ∀ c, σ (η c) = η (σ₀ c))
    (hμ : ∀ (ζ : ℂ) (r : ℕ), ζ ^ p ^ r = 1 → σ ζ = ζ) (hX : X.Induces X (.refl P) σ₀) :
    ∃ κ : ℂ, σ ∘ ϑ = κ • ϑ := by
  obtain ⟨τ, w, ν, κ, ⟨k, x, u, h⟩, -, hκ, rfl⟩ := h
  obtain ⟨ε, hε, hG, hfix⟩ := exists_equiv_fixing_torsion hg hP X η hC σ σ₀ hσ hμ hX
  replace hε : IsSemilinear σ ε := hε
  obtain ⟨τ', hτ', Φ, w', ν', κ', hΦ, hw', -, -, -, H⟩ := exists_conjugateTorus p σ h.mem
  obtain ⟨φ, hφ⟩ := h.exists_abelMap
  obtain ⟨u', φ', h', hφ', hv⟩ := h.exists_conj (NeZero.pos _) hφ hε hG hτ' hΦ
  obtain ⟨γ, hγ, rfl, rfl⟩ := TateMatrix.exists_symplectic h h' hφ hφ' hw' fun r D hD => by
    obtain ⟨f, hf, hf'⟩ := hε.mapDomain_sub_mem (NeZero.ne _) (fun f hf => hfix r f (mod_cast hf)) hD
    have := hφ'.sum_principalDivisor_mem hτ' hf
    rw [← Finsupp.linearCombination_apply, hf', map_sub, ← QuotientAddGroup.eq_iff_sub_mem] at this
    rw [← this, Finsupp.linearCombination_mapDomain]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul,
      map_sum, map_zsmul, Function.comp_apply, hv]
  obtain ⟨r, -, hr⟩ := e8Theta_moebius (p := p) h.mem hγ
  refine ⟨σ κ * κ' * r / κ, funext fun y => ?_⟩
  have := congrFun (H w) y
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul] at this ⊢
  rw [this, hr]
  field_simp

end MainClauses.AnabelianReciprocity.Forms.Prym
