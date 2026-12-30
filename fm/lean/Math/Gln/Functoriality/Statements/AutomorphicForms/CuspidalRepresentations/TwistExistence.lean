import Gln.Functoriality.Statements.Statements.Cuspidality.RepresentationsAndFamilies
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.ConstantFunctions
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace TransferCuspidality.R.HeckeTwistExistence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK IsAdelicModelComparison)
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem finiteUnder_mul_character {H : Type} [Group H] {S : Set H} (c : H → ℂ) (hc : ∀ g k, c (g * k) = c g * c k) {φ : H → ℂ}
    (h : IsRightTranslationFinite S φ) : IsRightTranslationFinite S (mulFn c φ) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k φ) '' S)) := h
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => rt k φ) '' S)).map (mulFn c))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have e : rt k (mulFn c φ) = c k • mulFn c (rt k φ) := funext fun g => by
    show c (g * k) * φ (g * k) = c k * (c g * φ (g * k))
    rw [hc]; ring
  show rt k (mulFn c φ) ∈ _
  rw [e]
  exact Submodule.smul_mem _ _ ⟨_, Submodule.subset_span ⟨k, hk, rfl⟩, rfl⟩
theorem fin_tw (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (η : Hecke K) (φ : Fa K n) :
    φ ∈ AutomorphicRepComparison.fin π ↔ (fun g => (η.χ (adelicDet g) : ℂ) * φ g) ∈ AutomorphicRepComparison.fin (π.tw η) := by
  set c : GK K n → ℂ := fun g => (η.χ (adelicDet g) : ℂ) with hcd
  have c0 : ∀ g, c g ≠ 0 := fun g => Units.ne_zero _
  have ck : ∀ g k, c (g * k) = c g * c k := fun g k => by simp only [hcd, AutomorphicRepresentationsGL.adelicDet_mul, map_mul, Units.val_mul]
  have ck' : ∀ g k, (c (g * k))⁻¹ = (c g)⁻¹ * (c k)⁻¹ := fun g k => by rw [ck, mul_inv]
  have v : (π.tw η).1 = π.1.map (mulFn c) := π.tw_val η
  have inv : ∀ φ : Fa K n, mulFn (fun g => (c g)⁻¹) (mulFn c φ) = φ := fun φ => funext fun g => by
    show (c g)⁻¹ * (c g * φ g) = φ g
    rw [inv_mul_cancel_left₀ (c0 g)]
  rw [AutomorphicRepComparison.FiniteVectorStability.mem_fin, AutomorphicRepComparison.FiniteVectorStability.mem_fin]
  show _ ↔ mulFn c φ ∈ _
  constructor
  · intro hf
    exact ⟨by rw [v]; exact ⟨φ, hf.1, rfl⟩, finiteUnder_mul_character c ck hf.2⟩
  · rintro ⟨h1, h2⟩
    rw [v] at h1
    obtain ⟨ψ, hψ, e⟩ := h1
    have e' : ψ = φ := by rw [← inv ψ, e, inv]
    have := finiteUnder_mul_character (fun g => (c g)⁻¹) ck' h2
    rw [inv] at this
    exact ⟨e' ▸ hψ, this⟩
theorem det_map_diagonal {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : GL (Fin n) A) :
    GeneralLinearGroup.det (GeneralLinearGroup.map f (RamanujanSelberg.blockScalarDiagonal (n := 1) 1 (GeneralLinearGroup.det g))) =
      GeneralLinearGroup.det (GeneralLinearGroup.map f g) := by
  refine Units.ext ?_
  rw [AutomorphicRepComparison.Ea.det_map, AutomorphicRepComparison.Ea.det_map]
  congr 1
  simp [RamanujanSelberg.blockScalarDiagonal]
theorem det_e {e : RamanujanSelberg.G K n ≃ₜ* GK K n} {e₁ : RamanujanSelberg.G K 1 ≃ₜ* GK K 1} (he : IsAdelicModelComparison e) (he₁ : IsAdelicModelComparison e₁) (g : RamanujanSelberg.G K n) :
    adelicDet (e₁ (RamanujanSelberg.blockScalarDiagonal 1 (GeneralLinearGroup.det g))) = adelicDet (e g) := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
  · show GeneralLinearGroup.det ((e₁ _).1.1 w) = GeneralLinearGroup.det ((e g).1.1 w)
    rw [(he g).1 w, (he₁ _).1 w, det_map_diagonal]
  · show GeneralLinearGroup.det ((e₁ _).1.2 w) = GeneralLinearGroup.det ((e g).1.2 w)
    rw [(he g).2.1 w, (he₁ _).2.1 w, det_map_diagonal]
  · show GeneralLinearGroup.det ((e₁ _).2) = GeneralLinearGroup.det ((e g).2)
    rw [(he g).2.2, (he₁ _).2.2]
    exact det_map_diagonal _ g
theorem mem_pullback_iff (e : RamanujanSelberg.G K n ≃ₜ* GK K n) (U : Submodule ℂ (Fa K n)) (φ : AutomorphicRepresentation.AdelicFunction K n) :
    φ ∈ AutomorphicRepComparison.pl e U ↔ (fun x => φ (e.symm x)) ∈ U := by
  constructor
  · rintro ⟨ψ, h, rfl⟩
    have : (fun x => LinearMap.funLeft ℂ ℂ e ψ (e.symm x)) = ψ := funext fun x => by
      simp [LinearMap.funLeft_apply]
    rw [this]; exact h
  · intro h
    exact ⟨_, h, funext fun g => by simp [LinearMap.funLeft_apply]⟩
theorem tw_unitary {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {σ : AutomorphicRepresentationsGL.Cusp K (Fin 1)} {η : Hecke K} (h : σ.IsChar η) (hπ : π.Unitary)
    (hσ : σ.Unitary) : (π.tw η).Unitary := by
  obtain ⟨s, s0, hs⟩ := hπ
  obtain ⟨s', s1, hs'⟩ := hσ
  refine ⟨_, ?_, π.cen_tw η (s' := s') hs fun t => ?_⟩
  · simp [s0, s1]
  · have m : (fun g => (η.χ (adelicDet g) : ℂ)) ∈ σ.1 := by
      rw [show σ.1 = _ from h]; exact Submodule.subset_span rfl
    have := hs' _ m t 1
    simpa [AutomorphicRepresentationsGL.adelicDet_adelicScalar_fin_one, AutomorphicRepresentationsGL.adelicDet_one] using this
end TransferCuspidality.R.HeckeTwistExistence
namespace TransferCuspidality.R
open HeckeTwistExistence in
theorem twist_exists_unitary_cuspidal : TWb := by
  intro F _ _ n π χ hπ hχ
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F n
  obtain ⟨e₁, he₁⟩ := RamanujanSelberg.exists_adelicModelComparison F 1
  have hn : 0 < n := hπ.1.1
  obtain ⟨π₀, o⟩ := AutomorphicRepComparison.dnR F n e he π hπ.1
  obtain ⟨σ, o₁⟩ := AutomorphicRepComparison.dnR F 1 e₁ he₁ χ hχ.1
  obtain ⟨η, hη, -⟩ := AutomorphicRepresentationsGL.gl1.2 F σ
  obtain ⟨π', o'⟩ := AutomorphicRepComparison.upR F n e he hn (π₀.tw η)
  have u := ((AutomorphicRepComparison.ofR F n e he hn π π₀ o).2.2.1).1 hπ.2
  have u₁ := ((AutomorphicRepComparison.ofR F 1 e₁ he₁ one_pos χ σ o₁).2.2.1).1 hχ.2
  have f' := AutomorphicRepComparison.ofR F n e he hn π' _ o'
  refine ⟨π', ⟨f'.1, f'.2.2.1.2 (tw_unitary hη u u₁)⟩, hχ, fun c hc c0 φ => ?_⟩
  rw [o₁.2, AutomorphicRepComparison.ConstantFunctions.fin_of_char AutomorphicRepComparison.u1 σ η hη, AutomorphicRepComparison.ConstantFunctions.pl_span_singleton] at hc
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hc
  have a0 : a ≠ 0 := by rintro rfl; exact c0 (zero_smul _ _)
  rw [o.2, o'.2, mem_pullback_iff, mem_pullback_iff, fin_tw π₀ η, ← Submodule.smul_mem_iff _ a0]
  refine Iff.of_eq (congrArg (· ∈ AutomorphicRepComparison.fin (π₀.tw η)) (funext fun x => ?_))
  simp only [Pi.smul_apply, smul_eq_mul, det_e he he₁, e.apply_symm_apply, mul_assoc]
end TransferCuspidality.R
end
