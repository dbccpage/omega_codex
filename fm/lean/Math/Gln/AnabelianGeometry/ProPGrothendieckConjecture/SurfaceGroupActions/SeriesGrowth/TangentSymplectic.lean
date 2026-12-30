import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open MvPolynomial
section
variable {k C : Type} [Field k] [Field C] [Algebra k C] {h : ℕ}

def symplecticBilin₂ (C : Type) [Field C] (h : ℕ) : (Ix h → C) →ₗ[C] (Ix h → C) →ₗ[C] C :=
  LinearMap.mk₂ C sy
    (fun a b c => by simp only [sy, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring)
    (fun t a b => by simp only [sy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)
    (fun a b c => by simp only [sy, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring)
    (fun t a b => by simp only [sy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)

theorem symplecticBilin_apply (a b : Ix h → C) : symplecticBilin₂ C h a b = sy a b := rfl

theorem symplecticBilin_injective : Function.Injective (symplecticBilin₂ C h) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro a ha
  funext i
  rcases i with i | i
  · have := LinearMap.congr_fun ha (Pi.single (.inr i) 1)
    simpa [symplecticBilin_apply, sy, Pi.single_apply] using this
  · have := LinearMap.congr_fun ha (Pi.single (.inl i) 1)
    simpa [symplecticBilin_apply, sy, Pi.single_apply] using this

theorem tan_span (y y' x : Ix h → C) (H : ∀ w, sy y w = 0 → sy y' w = 0 → sy x w = 0) :
    ∃ a b : C, x = a • y + b • y' := by
  have h1 : symplecticBilin₂ C h x ∈ Submodule.span C (Set.range ![symplecticBilin₂ C h y, symplecticBilin₂ C h y']) := by
    apply mem_span_of_iInf_ker_le_ker
    intro w hw
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hw ⊢
    exact H w (hw 0) (hw 1)
  rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at h1
  obtain ⟨a, b, hab⟩ := h1
  exact ⟨a, b, symplecticBilin_injective (by rw [← hab]; simp)⟩

theorem derivation_symplectic (δ : Derivation k C C) (a b : Ix h → C) :
    δ (sy a b) = sy (fun i => δ (a i)) b + sy a (fun i => δ (b i)) := by
  simp only [sy, map_sum, map_sub, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem tan_chain {σ : Type} [Fintype σ] (δ : Derivation k C C) (z : σ → C) (f : MvPolynomial σ k) :
    δ (aeval z f) = ∑ j, aeval z (pderiv j f) * δ (z j) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, add_mul, Finset.sum_add_distrib, pderiv_X, Finset.mul_sum]
    congr 1
    · simp [Pi.single_apply, apply_ite]
    · exact Finset.sum_congr rfl fun j _ => by ring

theorem tan_mk {σ : Type} (δ : Derivation k C C) (z : σ → C) (V : σ → MvPolynomial σ k) (t : C)
    (H : ∀ j, δ (z j) = t * aeval z (V j)) (f : MvPolynomial σ k) :
    δ (aeval z f) = t * aeval z (mkDerivation k V f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, mul_add]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, mkDerivation_X, H]
    ring

theorem derivation_coord_eq_mul_aeval (c : AffineCurveWithVectorField k h) (z : Fin (c.m + 1) → C) (ho : c.LiesOnAffineCurve z) (hs : c.IsSmoothCurvePoint z) (δ : Derivation k C C) (j) :
    δ (z j) = δ (z 0) * aeval z (c.V j) :=
  hs.2.2 (fun j => δ (z j)) (fun f hf => by rw [← tan_chain, ho f hf, map_zero]) j

theorem derivation_jet_eq_smul_jet_succ (c : AffineCurveWithVectorField k h) (z : Fin (c.m + 1) → C) (ho : c.LiesOnAffineCurve z) (hs : c.IsSmoothCurvePoint z) (δ : Derivation k C C) (e : ℕ) :
    (fun i => δ (c.jt z e i)) = δ (z 0) • c.jt z (e + 1) := by
  funext i
  simp only [AffineCurveWithVectorField.jt, Function.iterate_succ_apply', Pi.smul_apply, smul_eq_mul]
  exact tan_mk δ z c.V _ (derivation_coord_eq_mul_aeval c z ho hs δ) _

theorem symplectic_jet_derivation_eq_neg (c : AffineCurveWithVectorField k h) (z : Fin (c.m + 1) → C) (ho : c.LiesOnAffineCurve z) (hs : c.IsSmoothCurvePoint z) (δ : Derivation k C C) (e : ℕ)
    (α : Ix h → C) (H : sy (c.jt z e) α = 0) :
    sy (c.jt z e) (fun i => δ (α i)) = - (δ (z 0) * sy (c.jt z (e + 1)) α) := by
  have := derivation_symplectic δ (c.jt z e) α
  rw [H, map_zero, derivation_jet_eq_smul_jet_succ c z ho hs, ← symplecticBilin_apply (δ (z 0) • _), map_smul, LinearMap.smul_apply, symplecticBilin_apply, smul_eq_mul] at this
  linear_combination -this

theorem tan_adj {σ : Type} (δ : Derivation k C C) (z : σ → C) (H : ∀ j, δ (z j) = 0) (x : C)
    (hx : x ∈ IntermediateField.adjoin k (Set.range z)) : δ x = 0 := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact H j
  | algebraMap x => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx => simp [Derivation.leibniz_inv, hx]
  | mul x y _ _ hx hy => simp [hx, hy]

theorem jets_independent_of_wronskian (c : AffineCurveWithVectorField k h) (z : Fin (c.m + 1) → C) (hw : c.JetsLinearIndependent z) (a b d : C)
    (H : a • c.jt z 0 + b • c.jt z 1 + d • c.jt z 2 = 0) : a = 0 ∧ b = 0 ∧ d = 0 := by
  have := Fintype.linearIndependent_iff.1 hw ![a, b, d] (by simpa [Fin.sum_univ_three] using H)
  exact ⟨this 0, this 1, this 2⟩

theorem tan_dim (y y' : Ix h → C) (hy : y ≠ 0) (H : ∀ w, sy y w = 0 → sy y' w = 0 → AreParallel w y) : 2 * h ≤ 3 := by
  let φ : (Ix h → C) →ₗ[C] C × C := (symplecticBilin₂ C h y).prod (symplecticBilin₂ C h y')
  have h1 : LinearMap.ker φ ≤ Submodule.span C {y} := by
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have := H w (congrArg Prod.fst hw) (congrArg Prod.snd hw)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
    have hj' : y j ≠ 0 := hj
    refine Submodule.mem_span_singleton.2 ⟨w j / y j, funext fun i => ?_⟩
    have := this i j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this
  have h2 := Submodule.finrank_mono h1
  rw [finrank_span_singleton hy] at h2
  have h3 := LinearMap.finrank_range_add_finrank_ker φ
  have h4 := Submodule.finrank_le (LinearMap.range φ)
  simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h3 h4
  omega
end

theorem tan_of : TDX → GenericTangentDeterminesPoint := by
  intro T k C _ _ _ _ h s c z u β α ho hs hw ht hu hβ hα
  have hT := T k C c.m s z u ht hu
  have hα' : c.IsTangentHyperplane z α := (hβ α).2 ⟨u, hα⟩
  have A : ∀ w, sy (c.jt z 0) w = 0 → sy (c.jt z 1) w = 0 →
      ∃ δ : Derivation k C C, δ (z 0) = 0 ∧ (fun i => δ (α i)) = w := by
    intro w h0 h1
    obtain ⟨a, ha⟩ := (hβ w).1 ⟨ho, h0, h1⟩
    obtain ⟨δ, hδ, hδu⟩ := hT 0 a
    refine ⟨δ, hδ, funext fun i => ?_⟩
    have hb : ∀ l, δ (β l i : C) = 0 := fun l =>
      tan_adj δ z (fun j => by rw [derivation_coord_eq_mul_aeval c z ho hs, hδ, zero_mul]) _ (β l i).2
    rw [hα, ha, map_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [hb, hδu, mul_comm]
  obtain ⟨δ₀, hδ₀, -⟩ := hT 1 0
  have B : sy (c.jt z 2) α ≠ 0 := by
    intro hB
    obtain ⟨a, b, hab⟩ := tan_span (c.jt z 0) (c.jt z 1) (c.jt z 2) fun w h0 h1 => by
      obtain ⟨δ, hδ, rfl⟩ := A w h0 h1
      rw [symplectic_jet_derivation_eq_neg c z ho hs δ 2 α hB, hδ, zero_mul, neg_zero]
    have := (jets_independent_of_wronskian c z hw a b (-1) (by rw [← hab]; simp)).2.2
    simp at this
  have K : ∀ x : Ix h → C, (∀ δ : Derivation k C C, sy x (fun i => δ (α i)) = 0) → ∃ t : C, x = t • c.jt z 0 := by
    intro x hx
    obtain ⟨a, b, hab⟩ := tan_span (c.jt z 0) (c.jt z 1) x fun w h0 h1 => by
      obtain ⟨δ, -, rfl⟩ := A w h0 h1
      exact hx δ
    have h1 := hx δ₀
    rw [hab, ← symplecticBilin_apply, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      symplecticBilin_apply, symplecticBilin_apply, symplectic_jet_derivation_eq_neg c z ho hs δ₀ 0 α hα'.2.1, symplectic_jet_derivation_eq_neg c z ho hs δ₀ 1 α hα'.2.2, hδ₀] at h1
    have h2 : sy (c.jt z (0 + 1)) α = 0 := hα'.2.2
    have h3 : b * sy (c.jt z 2) α = 0 := by
      rw [h2] at h1
      simp only [smul_eq_mul] at h1
      linear_combination -h1
    have hb : b = 0 := (mul_eq_zero.1 h3).resolve_right B
    exact ⟨a, by rw [hab, hb, zero_smul, add_zero]⟩
  refine ⟨fun hP => ?_, fun n hn hs0 => ?_, fun c' z' hs' ht' => ?_⟩
  · have h1 := tan_dim (c.jt z 0) (c.jt z 1) hs.2.1 fun w h0 h1 => by
      obtain ⟨δ, hδ, rfl⟩ := A w h0 h1
      intro i j
      have hy : ∀ i, δ (c.jt z 0 i) = 0 := fun i => by
        simpa [hδ] using congrFun (derivation_jet_eq_smul_jet_succ c z ho hs δ 0) i
      have := congrArg δ (hP i j)
      simp only [Derivation.leibniz, hy, smul_eq_mul] at this
      linear_combination this
    have h2 := LinearIndependent.fintype_card_le_finrank hw
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h2
    omega
  · obtain ⟨t, ht⟩ := K (fun i => algebraMap k C (n i)) fun δ => by
      have := derivation_symplectic δ (fun i => algebraMap k C (n i)) α
      rw [hs0, map_zero] at this
      simpa [sy] using this.symm
    have h0 := (jets_independent_of_wronskian c z hw (δ₀ t) t 0 (funext fun i => by
      have h1 := congrArg δ₀ (congrFun ht i)
      have h2 := congrFun (derivation_jet_eq_smul_jet_succ c z ho hs δ₀ 0) i
      simp only [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, Derivation.map_algebraMap, hδ₀, one_mul, zero_add] at h1 h2
      rw [h2] at h1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination -h1)).2.1
    apply hn
    funext i
    have := congrFun ht i
    simpa [h0] using this
  · obtain ⟨t, ht⟩ := K (c'.jt z' 0) fun δ => by
      have h2 : sy (c'.jt z' (0 + 1)) α = 0 := ht'.2.2
      rw [symplectic_jet_derivation_eq_neg c' z' ht'.1 hs' δ 0 α ht'.2.1, h2, mul_zero, neg_zero]
    intro i j
    rw [ht]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
end ProPGrothendieck.SeriesGrowthTranscendence
