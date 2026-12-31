import Gln.ArtinConjecture.GaloisFields.Topology.LabelledChains.VertexAction
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StokesLabels
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinSoluble

theorem comb_zero {S T A : Type} [AddCommGroup A] (s : Finset S) (w : S → ℤ) {M : ℕ} (face : S → Fin M → T)
    (F : T → A) (hz : ∀ a : A, a ≠ 0 →
      ∑ σ ∈ s, w σ * ∑ k : Fin M, (-1) ^ k.val * (if F (face σ k) = a then (1 : ℤ) else 0) = 0) :
    ∑ σ ∈ s, w σ • ∑ k : Fin M, ((-1 : ℤ) ^ k.val) • F (face σ k) = 0 := by
  let V : Finset A := (s ×ˢ (Finset.univ : Finset (Fin M))).image fun p => F (face p.1 p.2)
  have hrep : ∀ σ ∈ s, ∀ k, F (face σ k) = ∑ a ∈ V, (if F (face σ k) = a then (1 : ℤ) else 0) • a := by
    intro σ hσ k
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq, if_pos]
    exact Finset.mem_image.2 ⟨(σ, k), Finset.mem_product.2 ⟨hσ, Finset.mem_univ _⟩, rfl⟩
  have h1 : ∑ σ ∈ s, w σ • ∑ k : Fin M, ((-1 : ℤ) ^ k.val) • F (face σ k) =
      ∑ σ ∈ s, ∑ k : Fin M, ∑ a ∈ V, (w σ * ((-1) ^ k.val * (if F (face σ k) = a then (1 : ℤ) else 0))) • a := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [hrep σ hσ k]
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, smul_smul, mul_assoc]
  have h2 : ∑ σ ∈ s, ∑ k : Fin M, ∑ a ∈ V, (w σ * ((-1) ^ k.val * (if F (face σ k) = a then (1 : ℤ) else 0))) • a =
      ∑ a ∈ V, (∑ σ ∈ s, w σ * ∑ k : Fin M, (-1) ^ k.val * (if F (face σ k) = a then (1 : ℤ) else 0)) • a := by
    rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum, Finset.sum_smul]
  rw [h1, h2]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : a = 0
  · rw [ha, smul_zero]
  · rw [hz a ha, zero_smul]

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def val {A : Type} [AddCommGroup A] (X : Setup K N) (L : X.Z → GL (Fin N) K) (h : FiniteAdelicGeneralLinear₂ K N)
    (cc : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A) {m : ℕ} (τ : Fin m → X.Z) : A :=
  cc (List.ofFn fun i => L (τ i)) ((X.tag τ).out * h)

theorem not_spans_nil (hN : 0 < N) : ¬ ArtinSoluble.L.Op.Spans ([] : List (GL (Fin N) K)) := by
  intro hs
  have h0 := hs (fun _ => 1) (by simp)
  have h1 := congrFun h0 ⟨0, hN⟩
  simp at h1

theorem val_tr {A : Type} [AddCommGroup A] (X : Setup K N) (L : X.Z → GL (Fin N) K) (h : FiniteAdelicGeneralLinear₂ K N)
    (W : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hW : ∀ u, u ∈ W ↔ h * u * h⁻¹ ∈ X.U) (cc : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A)
    (hns : ∀ t, ¬ ArtinSoluble.L.Op.Spans t → cc t = 0)
    (hinv : ∀ γ t a, ∀ u ∈ W, cc (t.map (γ * ·)) (iK K N γ * a * u) = cc t a)
    (hL : IsLabelling₂ X L) {m : ℕ} (φ : Fin m → X.Z) (hc : ∀ i, (φ i).1 ∈ X.cone) (g : GL (Fin N) K) :
    val X L h cc (fun i => X.vertexAction₂ g (φ i)) = val X L h cc φ := by
  unfold val
  cases m with
  | zero =>
    simp only [List.ofFn_zero]
    rw [hns [] (not_spans_nil X.pos)]
    rfl
  | succ m =>
    have hl : (List.ofFn fun i => L (X.vertexAction₂ g (φ i))) = (List.ofFn fun i => L (φ i)).map (g * ·) := by
      rw [List.map_ofFn]; congr 1; funext i; exact hL.1 g (φ i) (hc i)
    have ht : X.tag (fun i => X.vertexAction₂ g (φ i)) = iK K N g • X.tag φ := by
      simp [Setup.tag, Setup.vertexAction₂]
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (iK K N g * (X.tag φ).out)
    have hq : iK K N g • X.tag φ = (QuotientGroup.mk (iK K N g * (X.tag φ).out) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
      conv_lhs => rw [← QuotientGroup.out_eq' (X.tag φ)]
      rfl
    rw [hl, ht, hq, hu]
    have hu' : h⁻¹ * (u : FiniteAdelicGeneralLinear₂ K N) * h ∈ W := by
      rw [hW]; convert u.2 using 1; group
    rw [show iK K N g * (X.tag φ).out * (u : FiniteAdelicGeneralLinear₂ K N) * h = iK K N g * ((X.tag φ).out * h) * (h⁻¹ * u * h) by group]
    exact hinv g _ _ _ hu'

end ArtinGaloisProofs.StokesLabels
