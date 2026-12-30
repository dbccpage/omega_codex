import Gln.AnabelianGeometry.TeichmullerForms.Siegel.ConjugateTorus.Embedding
import Gln.AbelianVarieties.ThetaFunctions.Chow.Products

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.ConjugateTorus
open Matrix Prym Filter Topology

variable {n J : Type} [Fintype n] {σ : ℂ ≃+* ℂ} {τ τ' : Matrix n n ℂ} {m : ℕ} {f f' : J → (n → ℂ) → ℂ}
  {z z' w w' : n → ℂ}

def Carries (σ : ℂ ≃+* ℂ) (f f' : J → (n → ℂ) → ℂ) (z z' : n → ℂ) : Prop :=
  ∃ κ : ℂ, ∀ j, σ (f j z) = κ * f' j z'

theorem exists_factor_of_mk_eq (hf : IsThetaEmbedding τ m f) (h : (z : Torus τ) = w) :
    ∃ r : ℂ, ∀ j, f j z = r * f j w := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.eq_iff_sub_mem.1 h
  obtain rfl := sub_eq_iff_eq_add'.1 hy.symm
  exact ⟨_, fun j => (hf.isThetaFunction j).automorphy w y⟩

theorem Carries.symm (h : Carries σ f f' z z') (hf : IsThetaEmbedding τ m f) : Carries σ.symm f' f z' z := by
  obtain ⟨κ, h⟩ := h
  obtain ⟨j, hj⟩ := hf.free z
  have h0 : κ ≠ 0 := left_ne_zero_of_mul (h j ▸ (map_ne_zero σ).2 hj)
  exact ⟨σ.symm κ⁻¹, fun j => σ.injective (by simp [h, h0])⟩

theorem Carries.congr_right (h : Carries σ f f' z z') (hf' : IsThetaEmbedding τ' m f')
    (k : (z' : Torus τ') = w') : Carries σ f f' z w' :=
  let ⟨κ, h⟩ := h
  let ⟨r, k⟩ := exists_factor_of_mk_eq hf' k
  ⟨κ * r, fun j => by rw [h, k, mul_assoc]⟩

theorem Carries.mk_eq (h : Carries σ f f' z z') (k : Carries σ f f' w w') (hf : IsThetaEmbedding τ m f)
    (hf' : IsThetaEmbedding τ' m f') (H : (z : Torus τ) = w) : (z' : Torus τ') = w' := by
  obtain ⟨r, h⟩ := (h.symm hf).congr_right hf H
  obtain ⟨κ, k⟩ := k
  exact hf'.injective _ _ (σ r * κ) fun j => by rw [mul_assoc, ← k, ← map_mul, ← h, σ.apply_symm_apply]

variable [Fintype J]

theorem isClosed_conjugate_mem {X E K : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype K] (σ : ℂ ≃+* ℂ) {F : K → X → J → ℂ} {F' : K → E → J → ℂ}
    (hc : ∀ k j, Continuous fun x => F k x j) (h0 : ∀ k x, ∃ j, F k x j ≠ 0) (h : AnalyticThetaSeries.K.Cones Set.univ F') :
    IsClosed {x | ∃ x', ∀ k, ∃ κ : ℂ, ∀ j, σ (F k x j) = κ * F' k x' j} := by
  obtain ⟨S, hS⟩ := h.chow
  have H (x) := hS (fun k j => σ (F k x j)) fun k => by simpa [funext_iff] using h0 k x
  simp only [Set.mem_univ, true_and, funext_iff, Pi.smul_apply, smul_eq_mul] at H
  simp only [← H, AnalyticThetaSeries.K.VanishesOnMultiples, Set.ofPred_forall]
  refine isClosed_iInter fun c => isClosed_biInter fun P _ => ?_
  convert isClosed_eq ((P.map (σ.symm : ℂ →+* ℂ)).continuous_eval.comp
    (continuous_pi fun i => (continuous_const (y := σ.symm (c i.1))).mul (hc i.1 i.2)))
    (continuous_const (y := (0 : ℂ))) using 3 with x
  rw [← map_eq_zero (σ.symm : ℂ →+* ℂ), MvPolynomial.eval₂_comp_left]
  simp [Function.comp_def, MvPolynomial.eval_map]

def graph : Fin 3 → (n → ℂ) × (n → ℂ) →L[ℂ] n → ℂ := ![.fst .., .snd .., .fst .. + .snd ..]

variable [DecidableEq n]

theorem cones_graph (hτ : τ ∈ upperHalfSpace n) (hf : IsThetaEmbedding τ m f) :
    AnalyticThetaSeries.K.Cones Set.univ fun k x j => f j (graph k x) := by
  have hd (k x) : HasFDerivAt (fun x j => f j (graph k x))
      (.pi fun j => (fderiv ℂ (f j) (graph k x)).comp (graph k)) x :=
    hasFDerivAt_pi.2 fun j => ((hf.isThetaFunction j).differentiable _).hasFDerivAt.comp x (graph k).hasFDerivAt
  obtain ⟨K, hK, H⟩ := exists_isCompact hτ
  choose r hr hr' using H
  refine ⟨isOpen_univ, isPreconnected_univ, fun k => AnalyticThetaSeries.K.analytic_of_differentiableOn isOpen_univ fun x _ =>
    (hd k x).differentiableAt.differentiableWithinAt, fun x _ k => Function.ne_iff.2 (hf.free _),
    ⟨K ×ˢ K, hK.prod hK, Set.subset_univ _, fun x _ => ⟨(r x.1, r x.2), ⟨hr _, hr _⟩, fun k => ?_⟩⟩,
    fun x _ v h => ?_⟩
  · refine (exists_factor_of_mk_eq hf ?_).imp fun _ => funext
    fin_cases k <;> simp [graph, ← hr']
  · have hv (k : Fin 3) : graph k v = 0 := (h k).elim fun c hc =>
      hf.immersive (graph k x) _ c (by rw [(hd k x).fderiv] at hc; exact congrFun hc)
    exact Prod.ext (hv 0) (hv 1)

theorem exists_carries_add (hτ : τ ∈ upperHalfSpace n) (hτ' : τ' ∈ upperHalfSpace n) (hf : IsThetaEmbedding τ m f)
    (hf' : IsThetaEmbedding τ' m f')
    (h : ∀ N, 0 < N → ∃ φ : (n ⊕ n → ℤ) →+ n → ℂ, ∀ y, Carries σ f f' (torsion τ N y) (φ y)) (z w : n → ℂ) :
    ∃ z' w', Carries σ f f' z z' ∧ Carries σ f f' w w' ∧ Carries σ f f' (z + w) (z' + w') := by
  obtain ⟨a, ha⟩ := exists_tendsto_torsion hτ z
  obtain ⟨b, hb⟩ := exists_tendsto_torsion hτ w
  have hc := isClosed_conjugate_mem σ (F := fun k x j => f j (graph k x))
    (fun k j => (hf.isThetaFunction j).differentiable.continuous.comp (graph k).continuous)
    (fun _ _ => hf.free _) (cones_graph hτ' hf')
  obtain ⟨x, hx⟩ := hc.mem_of_tendsto (ha.prodMk_nhds hb) <| (eventually_gt_atTop 0).mono fun N hN => by
    obtain ⟨φ, H⟩ := h N hN
    have := H (a N + b N)
    rw [map_add, map_add] at this
    exact ⟨(φ (a N), φ (b N)), fun | 0 => H _ | 1 => H _ | 2 => this⟩
  exact ⟨x.1, x.2, hx 0, hx 1, hx 2⟩

theorem exists_addEquiv (hτ : τ ∈ upperHalfSpace n) (hτ' : τ' ∈ upperHalfSpace n) (hf : IsThetaEmbedding τ m f)
    (hf' : IsThetaEmbedding τ' m f')
    (h : ∀ N, 0 < N → ∃ φ : (n ⊕ n → ℤ) →+ n → ℂ, ∀ y, Carries σ f f' (torsion τ N y) (φ y))
    (h' : ∀ N, 0 < N → ∃ φ : (n ⊕ n → ℤ) →+ n → ℂ, ∀ y, Carries σ.symm f' f (torsion τ' N y) (φ y)) :
    ∃ Φ : Torus τ ≃+ Torus τ', ∀ z z' : n → ℂ, Φ z = z' ↔ Carries σ f f' z z' := by
  have H := exists_carries_add hτ hτ' hf hf' h
  choose φ _ hφ _ using fun z => H z 0
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Torus τ → Torus τ', ∀ {z z' : n → ℂ}, Carries σ f f' z z' → Φ z = z' :=
    ⟨fun x => φ x.out, fun k => (hφ _).mk_eq k hf hf' (QuotientAddGroup.out_eq' _)⟩
  refine ⟨.ofBijective (AddMonoidHom.mk' Φ ?_) ⟨?_, ?_⟩, fun z z' =>
    ⟨fun k => (hφ z).congr_right hf' ((hΦ (hφ z)).symm.trans k), hΦ⟩⟩
  · refine QuotientAddGroup.mk_surjective.forall₂.2 fun z w => ?_
    obtain ⟨z', w', h₁, h₂, h₃⟩ := H z w
    rw [hΦ h₁, hΦ h₂]
    exact hΦ h₃
  · rintro ⟨z⟩ ⟨w⟩ k
    exact ((hφ z).symm hf).mk_eq ((hφ w).symm hf) hf' hf ((hΦ (hφ z)).symm.trans (k.trans (hΦ (hφ w))))
  · rintro ⟨z'⟩
    obtain ⟨z, -, k, -⟩ := exists_carries_add hτ' hτ hf' hf h' z' 0
    exact ⟨z, hΦ (k.symm hf')⟩

end MainClauses.AnabelianReciprocity.Forms.Siegel.ConjugateTorus
