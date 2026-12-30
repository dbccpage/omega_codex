import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormLeibniz.PrimitiveValue
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizReindex
open ArtinGalois.ThetaKernelLeibniz

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma smul_cone' {r : ℝ} (hr : 0 < r) {y : X.H} (hy : y ∈ X.cone) : r • y ∈ X.cone := fun σ => by
  have e : hm ((r • y) σ) = (r : ℂ) • hm (y σ) := by
    ext a b; simp only [hm, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.smul_apply]; push_cast; ring
  rw [e]
  exact (hy σ).smul (Complex.zero_lt_real.2 hr)

variable (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N) (x : X.H)
  (Ω : FiniteAdelicGeneralLinear₂ K N → X.H × X.H → (X.H × X.H) [⋀^Fin (Fintype.card X.ι + X.q)]→L[ℝ] (X.δ → ℂ))

lemma β_smooth (hΩs : ∀ a', ContDiffOn ℝ ∞ (Ω a') (X.cone ×ˢ X.cone)) (hx : x ∈ X.cone) {n : ℕ}
    (h : Fintype.card X.ι + X.q = n + (X.q + 1)) (v : Fin (X.q + 1) → X.H) (k : X.δ) (a' : FiniteAdelicGeneralLinear₂ K N) :
    ContDiffOn ℝ ∞ (fun y => βL X h v k (Ω a' (x, y))) X.cone := by
  have hL : ContDiff ℝ ∞ (fun f => βL X h v k f) := ContinuousLinearMap.contDiff _
  exact hL.comp_contDiffOn ((hΩs a').comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨hx, hy⟩))

lemma β_hasFDeriv (hΩs : ∀ a', ContDiffOn ℝ ∞ (Ω a') (X.cone ×ˢ X.cone)) (hx : x ∈ X.cone) {n : ℕ}
    (h : Fintype.card X.ι + X.q = n + (X.q + 1)) (v : Fin (X.q + 1) → X.H) (k : X.δ) (a' : FiniteAdelicGeneralLinear₂ K N)
    {y : X.H} (hy : y ∈ X.cone) :
    DifferentiableAt ℝ (Ω a') (x, y) ∧ ∀ yv w, fderiv ℝ (fun y => βL X h v k (Ω a' (x, y))) y yv w =
      βL X h v k (fderiv ℝ (Ω a') (x, y) (0, yv)) w := by
  have ho : IsOpen (X.cone ×ˢ X.cone) := (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).prod (ArtinGaloisProofs.StabilizerFiniteness.cone_open X)
  have hm : (x, y) ∈ X.cone ×ˢ X.cone := ⟨hx, hy⟩
  have hc : ContDiffAt ℝ ∞ (Ω a') (x, y) := (hΩs a').contDiffAt (ho.mem_nhds hm)
  have hd : DifferentiableAt ℝ (Ω a') (x, y) := hc.differentiableAt (by simp)
  refine ⟨hd, fun yv w => ?_⟩
  rw [(fderiv_right_form (Ω a') (βL X h v k) x y hd).fderiv]; rfl

variable (hΩw : ∀ a', ∀ p ∈ X.cone ×ˢ X.cone, ∀ W, ((cN X : ℕ) : ℂ) • omW X φ η a a' p W =
      Ω a' p (fun k => W ((eι X).symm (finSumFinEquiv.symm k))))

include hΩw in
lemma β_inv (hx : x ∈ X.cone) {n : ℕ} (h : Fintype.card X.ι + X.q = n + (X.q + 1)) (v : Fin (X.q + 1) → X.H)
    (k : X.δ) (hI : ∀ a', ∀ p ∈ X.cone ×ˢ X.cone, ∀ W : X.ι ⊕ Fin X.q → X.H × X.H,
      (∀ g : GL (Fin N) K, omW X φ η a (iK K N g * a') (p.1, X.act g p.2) (fun s => ((W s).1, X.act g (W s).2)) =
        omW X φ η a a' p W) ∧ ∀ u ∈ X.U, omW X φ η a (a' * u) p W = omW X φ η a a' p W) :
    (∀ g, ∀ y ∈ X.cone, ∀ a' w, βL X h v k (Ω (iK K N g * a') (x, X.act g y)) (fun i => X.act g (w i)) =
      βL X h v k (Ω a' (x, y)) w) ∧
    (∀ u ∈ X.U, ∀ y ∈ X.cone, ∀ a', βL X h v k (Ω (a' * u) (x, y)) = βL X h v k (Ω a' (x, y))) := by
  refine ⟨fun g y hy a' w => ?_, fun u hu y hy a' => ?_⟩
  · rw [β_val X φ η a x Ω hΩw hx h v k _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hy), β_val X φ η a x Ω hΩw hx h v k _ hy, Wof_act_right]
    have := (hI a' (x, y) ⟨hx, hy⟩ (Wof X h v w)).1 g
    simp only at this
    rw [this]
  · ext w
    rw [β_val X φ η a x Ω hΩw hx h v k _ hy, β_val X φ η a x Ω hΩw hx h v k _ hy,
      (hI a' (x, y) ⟨hx, hy⟩ (Wof X h v w)).2 u hu]

include hΩw in
lemma β_supp (hη : X.Closed false η) (hx : x ∈ X.cone) {n : ℕ} (h : Fintype.card X.ι + X.q = n + (X.q + 1))
    (v : Fin (X.q + 1) → X.H) (k : X.δ) :
    ∃ (C : Set X.H) (A : Finset (FiniteAdelicGeneralLinear₂ K N)), IsCompact C ∧ C ⊆ X.cone ∧ ∀ y ∈ X.cone, ∀ a',
      βL X h v k (Ω a' (x, y)) ≠ 0 →
      ∃ g, ∃ r : ℝ, 0 < r ∧ ∃ x₀ ∈ C, ∃ a₀ ∈ A, ∃ u ∈ X.U, y = r • X.act g x₀ ∧ a' = iK K N g * a₀ * u := by
  obtain ⟨C, A, hC, hCc, hs⟩ := hη.cpt
  refine ⟨C, A, hC, hCc, fun y hy a' hne => hs y hy a' fun hz => hne ?_⟩
  ext w
  rw [β_val X φ η a x Ω hΩw hx h v k _ hy]
  have : omW X φ η a a' (x, y) (Wof X h v w) = 0 := by
    unfold omW; simp [hz]
  simp [this]

end ArtinGaloisProofs.OmegaLeibnizReindex
