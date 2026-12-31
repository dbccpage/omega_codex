import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticInduction.PermutedPlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticInductionTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem infinite_proj_embedding_self (x : EE F) : pinf (infiniteInclusion x) = x := (InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply x

theorem det_place_embedding_real (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (i : F →+* ℂ) (t : GL (Fin 1) ℝ) :
    ((GeneralLinearGroup.det (jA A i t : G F 1) : (Ad F)ˣ) : Ad F) = 1 + infiniteInclusion (A.s i ((dt t : ℝˣ).val - 1)) := by
  simp [jA, UniformInfinitePlaces.infinitePlaceEmbedding₃, jE, emb, Matrix.det_unique, dt]

theorem finite_component_det_place_embedding_real (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (i : F →+* ℂ) (t : GL (Fin 1) ℝ) (v : Pl F) :
    pv v ((GeneralLinearGroup.det (jA A i t : G F 1) : (Ad F)ˣ) : Ad F) = 1 := by
  rw [det_place_embedding_real, map_add, map_one]
  have : pv v (infiniteInclusion (A.s i ((dt t : ℝˣ).val - 1))) = 0 := rfl
  rw [this, add_zero]

theorem tr_law (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (ρ : (F →+* ℂ) ≃ (F →+* ℂ)) (h : ∀ τ y, cT τ (A.E.symm y) = y (ρ τ)) (s : (F →+* ℂ) → ℝ)
    (χ : (Ad F)ˣ →* ℂ) (hA : AtT s χ) (τ₁ : F →+* ℂ) (t : GL (Fin 1) ℝ) :
    χ (GeneralLinearGroup.det (jA A (ρ τ₁) t : G F 1)) = ArchimedeanWhittaker.ch ((0, I * (s τ₁ : ℂ)) : CharacterEntry) (dt t) := by
  rw [hA _ (finite_component_det_place_embedding_real A _ t)]
  have g : ∀ τ, grA τ ((GeneralLinearGroup.det (jA A (ρ τ₁) t : G F 1) : (Ad F)ˣ) : Ad F) = 1 + Pi.single (M := fun _ => ℝ) (ρ τ₁) ((dt t : ℝˣ).val - 1) (ρ τ) := by
    intro τ
    rw [det_place_embedding_real, map_add, map_one]
    show 1 + cT τ (pinf (infiniteInclusion (A.s (ρ τ₁) _))) = _
    rw [infinite_proj_embedding_self]
    show 1 + cT τ (A.E.symm (Pi.single (ρ τ₁) _)) = _
    rw [h]
  simp_rw [g]
  rw [Finset.sum_eq_single τ₁]
  · simp [ArchimedeanWhittaker.ch, md, dd, mul_assoc]
  · intro τ _ hne
    rw [Pi.single_eq_of_ne (fun c => hne (ρ.injective c))]; simp
  · intro hh; exact absurd (Finset.mem_univ _) hh
end

theorem ev_of {k : Type} [Field k] [NumberField k] {P : Pl k → Prop} (S : Finset (Pl k)) (h : ∀ v ∉ S, P v) : ∀ᶠ v in cofinite, P v := by
  refine S.finite_toSet.subset fun v hv => ?_
  by_contra hn
  exact hv (h v hn)

theorem one_mem {K : Type} [Field K] [NumberField K] (Y : RealIsobaricSum K) (S' : Finset (Pl K)) (c : Pl K → ℂ) (hU : Y.Unitary)
    (hY : ∀ w ∉ S', Y.HasIsobaricSatakeParameters w {c w}) : ∃ θ' : Form K, θ'.n = 1 ∧ ∀ w ∉ S', Sat w θ'.φ {c w} := by
  have : Infinite (Pl K) := (GeneralLinearForms.Proofs₂.PlaceNormsFirst.main K).2.1
  obtain ⟨w₀, hw₀⟩ := Infinite.exists_notMem_finset S'
  obtain ⟨b, hb1, hb2⟩ := hY w₀ hw₀
  have hc : ∑ i, (Y.f i).n = 1 := by
    have := congrArg Multiset.card hb2
    rw [Multiset.card_singleton, Multiset.card_sum] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => by rw [Multiset.card_map, (hb1 i).1]
  have hr : Y.r ≤ 1 := by
    have : ∑ _i : Fin Y.r, 1 ≤ ∑ i, (Y.f i).n := Finset.sum_le_sum fun i _ => (Y.f i).pos
    simpa [hc] using this
  have hr0 : Y.r ≠ 0 := by
    intro h0
    have : IsEmpty (Fin Y.r) := by rw [h0]; infer_instance
    simp at hc
  let i₀ : Fin Y.r := ⟨0, by omega⟩
  have hu : ∀ i : Fin Y.r, i = i₀ := fun i => Fin.ext (by have := i.2; show i.val = 0; omega)
  have hs : ∀ {M : Type} [AddCommMonoid M] (g : Fin Y.r → M), ∑ i, g i = g i₀ := fun g =>
    Fintype.sum_eq_single i₀ fun i hi => absurd (hu i) hi
  refine ⟨Y.f i₀, by rw [← hc, hs], fun w hw => ?_⟩
  obtain ⟨b, hb1, hb2⟩ := hY w hw
  rw [hs, hU i₀] at hb2
  simp only [neg_zero, Real.rpow_zero, ofReal_one, mul_one, Multiset.map_id'] at hb2
  rw [hb2]; exact hb1 i₀

end GeneralLinearForms.Proofs₂.QuadraticInductionTheorem
