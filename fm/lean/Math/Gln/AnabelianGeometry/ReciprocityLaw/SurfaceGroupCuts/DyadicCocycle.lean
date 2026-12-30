import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.DyadicDefs
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.DyadicHodgeTate

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Dyadic
open Filter Topology Forms.Rigidity.MochizukiProPIsomorphism
open Forms.Rigidity (IsFunctionField genus)

theorem IsInvariantCharacter.exists_coboundary {p : ℕ} [Fact p.Prime] {F Ω A : Type} [Field F] [Field Ω]
    [Algebra (PadicAlgCl p) F] [Algebra (PadicAlgCl p) Ω] [Algebra F Ω] [IsScalarTower (PadicAlgCl p) F Ω]
    [IsFunctionField (PadicAlgCl p) F] [IsAlgClosure F Ω] [NormedCommRing A] [CompleteSpace A]
    [IsUltrametricDist A] [NormOneClass A] [NormedAlgebra ℂ_[p] A] [Algebra Ω A] [Algebra (PadicAlgCl p) A]
    [IsScalarTower (PadicAlgCl p) ℂ_[p] A] [IsScalarTower (PadicAlgCl p) Ω A] [MulSemiringAction Gal(Ω/F) A]
    [SMulDistribClass Gal(Ω/F) Ω A] [IsIsometricSMul Gal(Ω/F) A] [SMulCommClass Gal(Ω/F) ℂ_[p] A]
    {M : Subgroup Gal(Ω/F)} {β : Gal(Ω/F) → ℤ_[p]} (hβ : IsInvariantCharacter p M β) {t r : F}
    (h : IsCompletion (PadicAlgCl p) (algebraMap F Ω t) A) (pencil : IsCanonicalPencil (PadicAlgCl p) t r) :
    ∃ x : A, ∀ γ ∈ M, γ • x - x = algebraMap ℚ_[p] ℂ_[p] (β γ) • 1 := by
  have := Algebra.charZero_of_charZero (PadicAlgCl p) F
  have := IsAlgClosure.isAlgClosed F (K := Ω)
  obtain ⟨R⟩ := Forms.Rigidity.MochizukiProPIsomorphism.RootSystem.nonempty p (PadicAlgCl p)
  obtain ⟨L, _, _, _, _, _, _, _, _, _, -, hM⟩ := exists_level (PadicAlgCl p) M hβ.isOpen
  have := IsGalois.tower_top_of_isGalois F L Ω
  let : Algebra L A := ((algebraMap Ω A).comp (algebraMap L Ω)).toAlgebra
  have : IsScalarTower L Ω A := .of_algebraMap_eq' rfl
  let ρ : Gal(Ω/L) →* Gal(Ω/F) := .mk' (·.restrictScalars F) fun _ _ => rfl
  let := MulSemiringAction.compHom A ρ
  have : SMulDistribClass Gal(Ω/L) Ω A := ⟨fun γ => smul_distrib_smul (ρ γ)⟩
  have : IsIsometricSMul Gal(Ω/L) A := ⟨fun γ => isometry_smul A (ρ γ)⟩
  have : SMulCommClass Gal(Ω/L) ℂ_[p] A := ⟨fun γ => smul_comm (ρ γ)⟩
  have mem γ : ρ γ ∈ M := (hM _).2 ⟨γ, rfl⟩
  replace pencil : IsCanonicalPencil (PadicAlgCl p) (algebraMap F L t) (algebraMap F L r) :=
    pencil.map _ <| ramificationIndex_eq_one_of_fixed (Ω := Ω) fun w γ hγ => by
      obtain ⟨δ, rfl⟩ := (hM γ).1 (hβ.unramified γ ⟨w, hγ⟩).1
      exact δ.commutes
  have := IsParameter.of_transcendental pencil.transcendental
  rw [IsScalarTower.algebraMap_apply F L Ω] at h
  have character : IsUnramifiedCharacter (PadicAlgCl p) (β ∘ ρ) :=
    ⟨hβ.continuous.comp (Forms.Rigidity.continuous_of_isOpen_stabilizer ρ (stabilizer_isOpen_of_isIntegral (K := L))),
      fun γ δ => hβ.map_mul _ (mem γ) _ (mem δ), fun w γ hγ => (hβ.unramified (ρ γ) ⟨w, hγ⟩).2⟩
  obtain ⟨f, hf⟩ := character.exists_represents R
  obtain ⟨w, -, image⟩ := exists_hasHodgeTateImage (C := ℂ_[p]) h UniformSpace.Completion.denseRange_coe pencil hf
  have zero := image.eq_zero h fun s => (hβ.invariant s).mono fun σ ⟨ε, const, fix, conj⟩ =>
    ⟨ε, const, fix, fun γ γ' => conj _ (mem γ) _ (mem γ')⟩
  obtain ⟨x, hx⟩ := image.exists_eq
  simp only [zero, smul_zero, sub_zero] at hx
  refine ⟨x, fun γ hγ => ?_⟩
  obtain ⟨δ, rfl⟩ := (hM γ).1 hγ
  exact hx δ

theorem essentialCocyclesExist [Forms.Rigidity.RiemannExistence] : EssentialCocyclesExist := by
  classical
  intro p _ F Ω _ _ _ _ _ _ _ _ ι _ ⟨i₀⟩ S hg hS
  have := Fintype.ofFinite ι
  have := Algebra.charZero_of_charZero (PadicAlgCl p) F
  have := IsAlgClosure.isAlgClosed F (K := Ω)
  have hC : DenseRange (algebraMap (PadicAlgCl p) ℂ_[p]) := UniformSpace.Completion.denseRange_coe
  obtain ⟨R⟩ := Forms.Rigidity.MochizukiProPIsomorphism.RootSystem.nonempty p (PadicAlgCl p)
  obtain ⟨t, r, pencil⟩ := exists_isCanonicalPencil hg
  have := IsParameter.of_transcendental pencil.transcendental
  obtain ⟨A, _, _, _, _, _, _, _, _, _, h⟩ := exists_completion (algebraMap F Ω t) hC
  obtain ⟨_, _, _, _⟩ := h.exists_action hC Gal(Ω/F) (·.commutes t)
  let : Algebra F A := ((algebraMap Ω A).comp (algebraMap F Ω)).toAlgebra
  have : IsScalarTower F Ω A := .of_algebraMap_eq' rfl
  choose β w hβ kill image ne using fun i => exists_hodgeTateImage_ne_zero h hC pencil R (hS i)
  have multiple i : ∃ v y : A, (∀ γ : Gal(Ω/F), γ • v = v) ∧
      ∀ γ, γ • y - y = β i γ • v - padic ℂ_[p] (R.kummer (algebraMap F Ω t) γ) • ∏ j, w j := by
    obtain ⟨x, hx⟩ := (image i).exists_eq
    have fixed (γ : Gal(Ω/F)) : γ • ∏ j ∈ {i}ᶜ, w j = ∏ j ∈ {i}ᶜ, w j := by
      simp only [Finset.smul_prod', (image _).smul_eq]
    refine ⟨_, x * ∏ j ∈ {i}ᶜ, w j, fixed, fun γ => ?_⟩
    rw [smul_mul', fixed, ← sub_mul, hx, Fintype.prod_eq_mul_prod_compl i, sub_mul, smul_one_mul, smul_mul_assoc]
  choose v y hv hy using multiple
  refine ⟨{
    A
    z γ := β i₀ γ • v i₀
    continuous := (hβ i₀).continuous.smul continuous_const
    cocycle γ δ := by rw [(hβ i₀).map_mul, add_smul, smul_comm γ, hv, add_comm]
    tate M β hβ := hβ.exists_coboundary h pencil
    ax x ε hε := ?_
    coboundary i := ⟨y i - y i₀, fun γ hγ => ?_⟩
    far := ?_ }⟩
  · have := NormOneClass.nontrivial (G := A)
    obtain ⟨K, hK, ax⟩ := h.ax (G := Gal(Ω/F)) (norm_prime_lt_one p _ ℂ_[p]) (·.commutes t)
    obtain ⟨δ, hδ, lt⟩ := exists_pos_mul_lt hε K
    obtain ⟨a, fixed, near⟩ := ax {γ | γ • x = x} x δ hδ (by simp +contextual [hδ.le])
    refine ⟨_, near.trans lt.le, ?_⟩
    simp only [conj_algebraMap, (algebraMap Ω A).injective.eq_iff]
    exact ⟨stabilizer_isOpen_of_isIntegral (K := F) a, fixed⟩
  · have := hy i γ
    rw [hγ.elim (kill i γ) fun ⟨w, hw⟩ => (hβ i).unramified w γ hw, zero_smul] at this
    rw [smul_sub]
    linear_combination this - hy i₀ γ
  · by_contra! near
    obtain ⟨K, -, tate⟩ := h.tate ℂ_[p] R
    refine prod_ne_zero_of_mem_span h hC (fun i => (image i).mem_span) ne (eq_zero_of_norm_le_mul K fun δ hδ => ?_)
    obtain ⟨x, hx⟩ := near δ hδ
    refine tate _ (-(x + y i₀)) δ hδ (fun γ => by simp only [Finset.smul_prod', (image _).smul_eq]) fun γ => ?_
    refine le_of_eq_of_le ((congrArg _ ?_).trans (norm_neg _)) (hx γ)
    rw [smul_neg, smul_add]
    linear_combination -hy i₀ γ

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Dyadic
