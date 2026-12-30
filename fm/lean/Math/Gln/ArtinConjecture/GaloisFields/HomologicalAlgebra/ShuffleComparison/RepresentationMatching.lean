import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShuffleComparison.GaussianBilinearity
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelCocycleComparison
open ArtinGalois.Z ArtinSoluble ArtinGalois.FundamentalChainEigenclass

def RepMatch : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ) eq P
  (hM : Match X e Φ 𝒱 k X.U eq), X.Std → X.IsPol P →
  ∀ (U : X.Φ → Matrix (Fin N) (Fin N) ℂ) (g : GL (Fin N) K) (s t : X.δ),
    (∏ σ, P σ (if h : σ ∈ X.Φ then U ⟨σ, h⟩ else g.val.map σ) (s σ) (t σ)) =
    𝒱.tens (fun τ => if h : τ ∈ Φ then (U ⟨e τ, (hM.2.1 τ).mpr h⟩).det ^ (k τ + 𝒱.shift - N).toNat •
        𝒱.ρ (U ⟨e τ, (hM.2.1 τ).mpr h⟩)
      else e τ g.val.det ^ (-k τ) • 𝒱.rep (g⁻¹.map (e τ))) (eq t) (eq s)

theorem Φ_nonempty {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) : ∃ σ, σ ∈ X.Φ := by
  obtain ⟨σ₀⟩ : Nonempty (K →+* ℂ) := inferInstance
  by_cases h : σ₀ ∈ X.Φ
  · exact ⟨σ₀, h⟩
  · exact ⟨_, (X.typ σ₀).not.mp h |> not_not.mp⟩


theorem jι_symm_apply {K : Type} [Field K] {N : ℕ} (Φ' : Finset (K →+* ℂ)) {E : Type} (e : E ≃ (K →+* ℂ)) (Φ : Finset E)
    (h : ∀ σ, e σ ∈ Φ' ↔ σ ∈ Φ) (τ : Φ) (a b : Fin N) :
    (jι (N := N) Φ' e Φ h).symm (τ, a, b) = (⟨e τ.1, (h τ.1).mpr τ.2⟩, a, b) := by
  simp [jι]

theorem cond_iff {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {E : Type} [Fintype E] [DecidableEq E]
    (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (h : ∀ σ, e σ ∈ X.Φ ↔ σ ∈ Φ) (l : X.ι → ℂ) (m : Matrix (Fin N) (Fin N) K) :
    (∀ i : Φ × Fin N × Fin N, l ((jι X.Φ e Φ h).symm i) = e i.1 (m i.2.1 i.2.2)) ↔
      (∀ i : X.ι, l i = i.1.1 (m i.2.1 i.2.2)) := by
  constructor
  · intro H i
    have := H (jι X.Φ e Φ h i)
    rw [Equiv.symm_apply_apply] at this
    rw [this]
    obtain ⟨h1, h2⟩ := jι_apply (N := N) X.Φ e Φ h i
    rw [h1, h2]
  · intro H i
    rw [H]
    obtain ⟨τ, a, b⟩ := i
    rw [jι_symm_apply]

theorem cond_unique {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (l : X.ι → ℂ)
    (m₁ m₂ : Matrix (Fin N) (Fin N) K) (h₁ : ∀ i : X.ι, l i = i.1.1 (m₁ i.2.1 i.2.2))
    (h₂ : ∀ i : X.ι, l i = i.1.1 (m₂ i.2.1 i.2.2)) : m₁ = m₂ := by
  obtain ⟨σ, hσ⟩ := Φ_nonempty X
  ext a b
  apply σ.injective
  have := (h₁ (⟨σ, hσ⟩, a, b)).symm.trans (h₂ (⟨σ, hσ⟩, a, b))
  exact this

theorem finsum_prop_eq {M : Type} [AddCommMonoid M] (p : Prop) (f : p → M) :
    ∑ᶠ (h : p), f h = if h : p then f h else 0 := finsum_eq_dif f

theorem bilin_swap {δ D : Type} [Fintype δ] [Fintype D] (eq : δ ≃ D) (T : Matrix D D ℂ) (M : Matrix δ δ ℂ)
    (hM : ∀ s t, M s t = T (eq t) (eq s)) (c : ℂ) (v v' : δ → ℂ) :
    ∑ i, ∑ j, v (eq.symm i) * (c * T i j) * v' (eq.symm j) = c * (v' ⬝ᵥ M *ᵥ v) := by
  calc ∑ i, ∑ j, v (eq.symm i) * (c * T i j) * v' (eq.symm j)
      = ∑ t, ∑ j, v t * (c * T (eq t) j) * v' (eq.symm j) := Fintype.sum_equiv eq.symm _ _ (fun i => by simp)
    _ = ∑ t, ∑ s, v t * (c * T (eq t) (eq s)) * v' s :=
        sum_congr rfl fun t _ => Fintype.sum_equiv eq.symm _ _ (fun j => by simp)
    _ = ∑ s, ∑ t, v t * (c * T (eq t) (eq s)) * v' s := Finset.sum_comm
    _ = c * (v' ⬝ᵥ M *ᵥ v) := by
        simp only [dotProduct, mulVec, hM, Finset.mul_sum]
        refine sum_congr rfl fun s _ => ?_
        exact sum_congr rfl fun t _ => by ring

theorem finsum_cond_single {α M : Type} [AddCommMonoid M] (p : α → Prop) (F : α → M) (a₀ : α) (h₀ : p a₀)
    (h : ∀ a, p a → a = a₀) : (∑ᶠ (a : α) (_ : p a), F a) = F a₀ := by
  rw [finsum_eq_single _ a₀ (fun a ha => by rw [finsum_prop_eq, dif_neg (fun hp => ha (h a hp))])]
  rw [finsum_prop_eq, dif_pos h₀]

theorem fracMatch_of_repMatch (hr : RepMatch) : FracMatch := by
  unfold FracMatch
  intro K _ _ N X E _ _ e Φ 𝒱 k eq P φ hM hS hP h0 a a' v' v l u
  have hX := hM.2.1
  unfold ArtinSoluble.L.Op.symbol Setup.frac
  by_cases hex : ∃ k₀ : Matrix (Fin N) (Fin N) K, ∀ i : X.ι, l i = i.1.1 (k₀ i.2.1 i.2.2)
  · obtain ⟨k₀, hk₀⟩ := hex
    have huniq : ∀ m : Matrix (Fin N) (Fin N) K, (∀ i : X.ι, l i = i.1.1 (m i.2.1 i.2.2)) → m = k₀ :=
      fun m hm => cond_unique X l m k₀ hm hk₀
    rw [finsum_cond_single (fun m : Matrix (Fin N) (Fin N) K => ∀ i : X.ι, l i = i.1.1 (m i.2.1 i.2.2)) _ k₀ hk₀ huniq]
    by_cases hdet : k₀.det = 0
    · have hφ : φ (a⁻¹.val * k₀.map (algebraMap K (FiniteAdeles₈ K)) * a'.val) = 0 := by
        apply h0
        have hd : (k₀.map (algebraMap K (FiniteAdeles₈ K))).det = algebraMap K (FiniteAdeles₈ K) k₀.det := (RingHom.map_det _ _).symm
        rw [Matrix.det_mul, Matrix.det_mul, hd, hdet, map_zero, mul_zero, zero_mul]
      have hL : ∀ g : GL (Fin N) K, ¬ ∀ i : Φ × Fin N × Fin N, l ((jι X.Φ e Φ hX).symm i) = e i.1 (g.val i.2.1 i.2.2) := by
        intro g hg
        have := huniq g.val ((cond_iff X e Φ hX l g.val).mp hg)
        have hu : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
        rw [this, hdet] at hu
        exact not_isUnit_zero hu
      simp only [finsum_prop_eq, dif_neg (hL _), finsum_zero, mul_zero, zero_mul, sum_const_zero]
      rw [hφ, zero_mul]
    · set g₀ := Matrix.GeneralLinearGroup.mkOfDetNeZero k₀ hdet
      have hg₀ : ∀ i : Φ × Fin N × Fin N, l ((jι X.Φ e Φ hX).symm i) = e i.1 (g₀.val i.2.1 i.2.2) :=
        (cond_iff X e Φ hX l k₀).mpr hk₀
      have huG : ∀ g : GL (Fin N) K, (∀ i : Φ × Fin N × Fin N, l ((jι X.Φ e Φ hX).symm i) = e i.1 (g.val i.2.1 i.2.2)) → g = g₀ := by
        intro g hg
        apply Units.ext
        exact huniq g.val ((cond_iff X e Φ hX l g.val).mp hg)
      simp only [finsum_cond_single (fun g : GL (Fin N) K => ∀ i : Φ × Fin N × Fin N, l ((jι X.Φ e Φ hX).symm i) = e i.1 (g.val i.2.1 i.2.2)) _ g₀ hg₀ huG]
      refine bilin_swap eq _ _ (fun s t => ?_) _ v v'
      exact hr K N X E e Φ 𝒱 k eq P hM hS hP (fun σ' => Matrix.of fun i j => u (σ', j, i)) g₀ s t
  · have hL : ∀ g : GL (Fin N) K, ¬ ∀ i : Φ × Fin N × Fin N, l ((jι X.Φ e Φ hX).symm i) = e i.1 (g.val i.2.1 i.2.2) :=
      fun g hg => hex ⟨g.val, (cond_iff X e Φ hX l g.val).mp hg⟩
    have hR : ∀ m : Matrix (Fin N) (Fin N) K, ¬ ∀ i : X.ι, l i = i.1.1 (m i.2.1 i.2.2) := fun m hm => hex ⟨m, hm⟩
    simp only [finsum_prop_eq, dif_neg (hL _), dif_neg (hR _), finsum_zero]
    simp

theorem comp_of_rest (h1 : RepMatch) (h2 : GaussConv) (h3 : CompHom) : ArtinGalois.FundamentalChainEigenclass.Comp :=
  comparison_of_fracMatch_gaussConv_compHom (fracMatch_of_repMatch h1) h2 h3

end ArtinGaloisProofs.LabelCocycleComparison
