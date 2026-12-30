import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

section
variable {X n d : Type} [TopologicalSpace X]

theorem aeval_continuousMap_apply₂ (c : n → C(X, ℂ)) (p : MvPolynomial n ℂ) (x : X) :
    (MvPolynomial.aeval c p : C(X, ℂ)) x = MvPolynomial.eval (fun i => c i x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem exists_continuousMap_inv_of_ne_zero (f : C(X, ℂ)) (h : ∀ x, f x ≠ 0) : ∃ g : C(X, ℂ), ∀ x, g x * f x = 1 :=
  ⟨⟨fun x => (f x)⁻¹, f.continuous.inv₀ h⟩, fun x => inv_mul_cancel₀ (h x)⟩

theorem nice_of_isEmbedding_of_isOpen_range [Finite n] (e : X → n → ℂ) (he : Topology.IsEmbedding e)
    (ho : IsOpen (Set.range e)) : Nice X := by
  haveI := Fintype.ofFinite n
  have hoe : Topology.IsOpenEmbedding e := ⟨he, ho⟩
  intro x U hU
  have h1 : e '' U ∈ nhds (e x) := hoe.image_mem_nhds.2 hU
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨e ⁻¹' Metric.ball (e x) r, ?_, Metric.isOpen_ball.preimage he.continuous,
    Metric.mem_ball_self hr, ?_⟩
  · intro y hy
    obtain ⟨z, hz, hzy⟩ := hb hy
    rwa [← he.injective hzy]
  · have hs : Metric.ball (e x) r ⊆ Set.range e := hb.trans (Set.image_subset_range _ _)
    have hc : ContractibleSpace (Metric.ball (e x) r) :=
      (convex_ball (e x) r).contractibleSpace ⟨_, Metric.mem_ball_self hr⟩
    have := (he.homeomorphOfSubsetRange hs).contractibleSpace
    infer_instance

theorem Emb_of_isEmbedding_of_mem (c : n → C(X, ℂ)) (A : Set C(X, ℂ))
    (he : Topology.IsEmbedding (fun x i => c i x)) (hc : ∀ i, c i ∈ A) : Emb A := by
  unfold Emb
  refine Topology.IsEmbedding.of_comp (g := fun (w : A → ℂ) (i : n) => w ⟨c i, hc i⟩)
    (continuous_pi fun f => f.1.continuous) (continuous_pi fun i => continuous_apply _) he

end

theorem pV0 : V0 := by
  intro X n d _ _ _ c D O he hr hO
  classical
  haveI := Fintype.ofFinite d
  have hc : ∀ i, c i ∈ O := fun i => hO ▸ Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  have hD : ∀ x j, MvPolynomial.eval (fun i => c i x) (D j) ≠ 0 := fun x => by
    have : (fun i => c i x) ∈ Set.range (fun x i => c i x) := ⟨x, rfl⟩
    rw [hr] at this
    exact this
  let a : MvPolynomial n ℂ →ₐ[ℂ] O := MvPolynomial.aeval fun i => ⟨c i, hc i⟩
  have ha : ∀ p x, (a p).1 x = MvPolynomial.eval (fun i => c i x) p := fun p x => by
    rw [← aeval_continuousMap_apply₂]
    have : O.val.comp a = MvPolynomial.aeval c := by
      ext1 i
      simp [a]
    rw [← this]
    rfl
  have hu : ∀ j, IsUnit (a (D j)) := fun j => by
    obtain ⟨g, hg⟩ := exists_continuousMap_inv_of_ne_zero (a (D j)).1 (fun x => by rw [ha]; exact hD x j)
    have hgO : g ∈ O := hO ▸ Algebra.subset_adjoin (Or.inr ⟨j, fun x => by rw [← ha]; exact hg x⟩)
    refine IsUnit.of_mul_eq_one_right ⟨g, hgO⟩ ?_
    ext x
    exact hg x
  have huP : IsUnit (a (∏ j, D j)) := by
    rw [map_prod]
    exact IsUnit.prod_univ_iff.2 hu
  have hs : ∀ f, f ∈ O → ∃ (k : ℕ) (p : MvPolynomial n ℂ),
      f * (a (∏ j, D j)).1 ^ k = (a p).1 := by
    intro f hf
    rw [hO] at hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with ⟨i, rfl⟩ | ⟨j, hj⟩
      · exact ⟨0, MvPolynomial.X i, by simp [a]⟩
      · refine ⟨1, ∏ k ∈ Finset.univ.erase j, D k, ?_⟩
        ext x
        rw [pow_one, ContinuousMap.mul_apply, ha, ha,
          ← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ j), map_mul, ← mul_assoc, hj,
          one_mul]
    | algebraMap r => exact ⟨0, MvPolynomial.C r, by simp [a]⟩
    | add f g _ _ h1 h2 =>
      obtain ⟨k, p, h1⟩ := h1
      obtain ⟨l, q, h2⟩ := h2
      refine ⟨k + l, p * (∏ j, D j) ^ l + q * (∏ j, D j) ^ k, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow]
      push_cast
      rw [← h1, ← h2]
      ring
    | mul f g _ _ h1 h2 =>
      obtain ⟨k, p, h1⟩ := h1
      obtain ⟨l, q, h2⟩ := h2
      refine ⟨k + l, p * q, ?_⟩
      rw [map_mul]
      push_cast
      rw [← h1, ← h2]
      ring
  have hs' : ∀ f : O, ∃ (k : ℕ) (p : MvPolynomial n ℂ), f * (a (∏ j, D j)) ^ k = a p := by
    intro f
    obtain ⟨k, p, h⟩ := hs f.1 f.2
    exact ⟨k, p, Subtype.ext h⟩
  refine ⟨?_, Emb_of_isEmbedding_of_mem c _ he hc, ?_, nice_of_isEmbedding_of_isOpen_range _ he ?_⟩
  · letI : Algebra (MvPolynomial n ℂ) O := a.toRingHom.toAlgebra
    haveI : IsScalarTower ℂ (MvPolynomial n ℂ) O :=
      IsScalarTower.of_algebraMap_eq fun r => (a.commutes r).symm
    haveI : IsLocalization.Away (∏ j, D j) O := by
      refine IsLocalization.Away.mk _ huP hs' ?_
      intro p q hpq
      refine ⟨1, MvPolynomial.funext fun v => ?_⟩
      rw [pow_one, map_mul, map_mul]
      by_cases hv : ∀ j, MvPolynomial.eval v (D j) ≠ 0
      · have : v ∈ Set.range (fun x i => c i x) := by rw [hr]; exact hv
        obtain ⟨x, rfl⟩ := this
        have h : a p = a q := hpq
        rw [← ha p, ← ha q, h]
      · push Not at hv
        obtain ⟨j, hj⟩ := hv
        rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ j) hj, zero_mul, zero_mul]
    haveI : Algebra.Smooth (MvPolynomial n ℂ) O :=
      Algebra.Smooth.of_isLocalization_Away (∏ j, D j)
    haveI : Algebra.Smooth ℂ (MvPolynomial n ℂ) := ⟨inferInstance, inferInstance⟩
    exact Algebra.Smooth.comp ℂ (MvPolynomial n ℂ) O
  · intro φ
    have hφ : ∀ p, φ (a p) = MvPolynomial.eval (fun i => φ ⟨c i, hc i⟩) p := fun p => by
      have : φ.comp a = MvPolynomial.aeval (fun i => φ ⟨c i, hc i⟩) := by
        ext1 i
        simp [a]
      exact (DFunLike.congr_fun this p).trans (by simp)
    have hv : (fun i => φ ⟨c i, hc i⟩) ∈ Set.range (fun x i => c i x) := by
      rw [hr]
      intro j
      rw [← hφ]
      exact ((hu j).map φ).ne_zero
    obtain ⟨x, hx⟩ := hv
    have hx' : ∀ p, φ (a p) = (a p).1 x := fun p => by rw [hφ, ha, ← hx]
    refine ⟨x, fun f => ?_⟩
    obtain ⟨k, p, h⟩ := hs' f
    have h1 := congrArg φ h
    have h2 := congrArg (fun g : O => g.1 x) h
    have h0 : φ (a (∏ j, D j)) ^ k ≠ 0 := pow_ne_zero _ (huP.map φ).ne_zero
    apply mul_right_cancel₀ h0
    rw [map_mul, map_pow] at h1
    rw [h1, hx', hx', ← h2]
    rfl
  · rw [hr, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_ne_fun (MvPolynomial.continuous_eval (D j)) continuous_const

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
