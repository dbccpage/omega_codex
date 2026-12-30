import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Conjugates
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Reduction
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.PartSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties
open Matrix ProP.Count Filter Topology

variable {g a l : ℕ} [Fact l.Prime] {Ω : Mat g ℂ} {A : Mat a ℂ} {S : Set ℂ} {σ σ' : ℂ ≃+* ℂ}

theorem isTateMatrix_tate (l : ℕ) [Fact l.Prime] (h : IsPeriodMatrix Ω) (k : IsConjugate σ Ω Ω) :
    IsTateMatrix σ Ω Ω (tate l Ω σ) := by
  have H := exists_isTateMatrix l h h k
  rw [tate, dite_eq_left H]
  exact H.choose_spec

theorem tate_eq (hl : l ≠ 2) (h : IsPeriodMatrix Ω) {γ} (k : IsTateMatrix (l := l) σ Ω Ω γ) :
    tate l Ω σ = γ := by
  have H : ∃ γ, IsTateMatrix (l := l) σ Ω Ω γ := ⟨γ, k⟩
  rw [tate, dite_eq_left H]
  exact isTateMatrix_unique hl h h H.choose_spec k

theorem tate_mul (hl : l ≠ 2) (h : IsPeriodMatrix Ω) (k : IsConjugate σ Ω Ω) (k' : IsConjugate σ' Ω Ω) :
    tate l Ω (σ * σ') = tate l Ω σ * tate l Ω σ' :=
  tate_eq hl h (isTateMatrix_mul (isTateMatrix_tate l h k) (isTateMatrix_tate l h k'))

theorem tate_mul_hom (hl : l ≠ 2) (hA : IsPeriodMatrix A) (h : IsPeriodMatrix Ω) (kA : IsConjugate σ A A)
    (k : IsConjugate σ Ω Ω) {φ} (hφ : IsHom A Ω φ) :
    tate l Ω σ * φ.map (Int.cast : ℤ → ℤ_[l]) = φ.map (Int.cast : ℤ → ℤ_[l]) * tate l A σ :=
  (isConjugateHom_self hA h kA k hφ).tate hl h h (isTateMatrix_tate l hA kA) (isTateMatrix_tate l h k)

theorem mem_algebraicOver_of_isAlgebraic (h : IsVarietyOver S Ω) {z : ℂ}
    (hz : IsAlgebraic (moduliField Ω) z) : z ∈ algebraicOver S := by
  let L := algebraicClosure (IntermediateField.adjoin ℚ S) ℂ
  have le : moduliField Ω ≤ L.restrictScalars ℚ := IntermediateField.adjoin_le_iff.2 <| by
    rintro x (hx | ⟨β, β', rfl⟩) <;> refine mem_algebraicClosure_iff.2 ?_
    · exact .of_pow (n := 32) (by norm_num) (hx.out ▸ isAlgebraic_one)
    · exact h.2 β β'
  let f : moduliField Ω →+* L := (IntermediateField.inclusion le).toRingHom
  exact (hz.ringHom_of_comp_eq f (RingHom.id ℂ) f.injective rfl).restrictScalars _

theorem eventually_tate (hl : l ≠ 2) (h : IsVarietyOver S Ω) (n : ℕ) :
    ∀ᶠ σ in fixing (algebraicOver S),
      IsConjugate σ Ω Ω ∧ (tate l Ω σ).map (PadicInt.toZModPow n) = 1 := by
  obtain ⟨T, hT, H⟩ := exists_finset_tate hl h.1 n
  have : ∀ᶠ σ in fixing (algebraicOver S), ∀ z ∈ T, σ z = z := T.eventually_all.2 fun z hz =>
    mem_iInf_of_mem z (mem_iInf_of_mem (mem_algebraicOver_of_isAlgebraic h (hT z hz)) fun _ => id)
  exact this.mono fun σ k => ⟨(H σ k).1, (H σ k).2 _ (isTateMatrix_tate l h.1 (H σ k).1)⟩

theorem eventually_isConjugate (h : IsVarietyOver S Ω) :
    ∀ᶠ σ in fixing (algebraicOver S), IsConjugate σ Ω Ω :=
  (eventually_tate (l := 3) (by norm_num) h 0).mono fun _ => And.left

theorem tendsto_tate (hl : l ≠ 2) (h : IsVarietyOver S Ω) :
    Tendsto (tate l Ω) (fixing (algebraicOver S)) (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt l hε
  refine (eventually_tate hl h n).mono fun σ k => lt_of_le_of_lt ?_ hn
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.sub_mem_ker_iff]
  exact congrFun₂ (k.2.trans (PadicInt.toZModPow (p := l) n).mapMatrix.map_one.symm) i j

theorem tateFacts : TateFacts := fun l _ _ _ _ hl h =>
  ⟨⟨_, eventually_isConjugate h, fun _ k => ⟨fun _ => ⟨fun hγ => (tate_eq hl h.1 hγ).symm,
    fun hγ => hγ ▸ isTateMatrix_tate l h.1 k⟩, fun _ => tate_mul hl h.1 k⟩⟩, tendsto_tate hl h,
    fun _ _ _ hA hφ => ((eventually_isConjugate hA).and (eventually_isConjugate h)).mono fun _ k =>
      tate_mul_hom hl hA.1 h.1 k.1 k.2 hφ⟩

theorem torsionIsAlgebraic : Reduction.TorsionIsAlgebraic := fun _ _ n _ _ hp h =>
  let ⟨T, hT, H⟩ := exists_finset_tate hp h n
  ⟨T, hT, fun σ γ k => (H σ k).2 γ⟩

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties
