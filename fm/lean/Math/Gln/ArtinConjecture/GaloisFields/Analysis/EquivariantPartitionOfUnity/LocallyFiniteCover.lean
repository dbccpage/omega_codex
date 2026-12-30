import Gln.ArtinConjecture.GaloisFields.Analysis.EquivariantPartitionOfUnity.RadialRetraction
set_option autoImplicit false
open NumberField Matrix Topology Metric
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.EquivariantPartitionOfUnity
open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem avoid (a : FiniteAdelicGeneralLinear₂ K N) {B : Set X.H} (hB : IsCompact B) (hBc : B ⊆ X.cone) {y : X.H} (hy : y ∈ X.cone)
    (hny : ∀ g ∈ Gam X a, ∀ b ∈ B, X.act g b ≠ y) : ∃ W ∈ 𝓝 y, ∀ g ∈ Gam X a, ∀ b ∈ B, X.act g b ∉ W := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) y hy
  have hD : closedBall y (ε / 2) ⊆ X.cone := (closedBall_subset_ball (by linarith)).trans hball
  have hF := ArtinGaloisProofs.StabilizerFiniteness.stab_finite X (hB.union (isCompact_closedBall y (ε / 2))) (Set.union_subset hBc hD) a
  set F := {g | a⁻¹ * iK K N g * a ∈ X.U ∧ ∃ x ∈ B ∪ closedBall y (ε / 2), X.act g x ∈ B ∪ closedBall y (ε / 2)}
  have hT : IsClosed (⋃ g ∈ F, X.act g '' B) :=
    hF.isClosed_biUnion fun g _ => (hB.image (ArtinGaloisProofs.StabilizerFiniteness.act_cont X g)).isClosed
  have hyT : y ∉ ⋃ g ∈ F, X.act g '' B := by
    simp only [Set.mem_iUnion, Set.mem_image, not_exists, not_and]
    exact fun g hg b hb => hny g hg.1 b hb
  refine ⟨ball y (ε / 2) ∩ (⋃ g ∈ F, X.act g '' B)ᶜ,
    Filter.inter_mem (ball_mem_nhds y (by linarith)) (hT.isOpen_compl.mem_nhds hyT), fun g hg b hb hW => ?_⟩
  refine hW.2 (Set.mem_biUnion (x := g) ⟨hg, b, Or.inl hb, Or.inr (ball_subset_closedBall hW.1)⟩ ⟨b, hb, rfl⟩)

def x0 : X.H := fun _ a b => if a = b then 1 else 0

theorem x0_cone : x0 X ∈ X.cone := fun σ => by
  have e : hm (x0 X σ) = 1 := by
    ext a b
    by_cases h : a = b
    · subst h; simp [hm, x0]
    · simp [hm, x0, h, Ne.symm h]
  rw [e]; exact Matrix.PosDef.one

theorem cover : ∃ (c : ℕ → X.H) (r : ℕ → ℝ), (∀ n, 0 < r n) ∧ (∀ n, closedBall (c n) (3 * r n) ⊆ X.cone) ∧
    X.cone ⊆ ⋃ n, ball (c n) (r n) := by
  have h : ∀ x ∈ X.cone, ∃ ε > 0, ball x ε ⊆ X.cone := fun x hx => Metric.isOpen_iff.1 (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) x hx
  choose! ε hε hb using h
  obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => ball x (ε x / 4)) (s := X.cone) fun x hx => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by linarith [hε x hx]))
  have hne : t.Nonempty := by
    obtain ⟨x, hx⟩ := Set.mem_iUnion₂.1 (hcov (x0_cone X))
    exact ⟨x, hx.1⟩
  obtain ⟨e, rfl⟩ := htc.exists_eq_range hne
  refine ⟨fun n => e n, fun n => ε (e n) / 4, fun n => by linarith [hε _ (hts ⟨n, rfl⟩)], fun n => ?_, fun x hx => ?_⟩
  · have := hε _ (hts ⟨n, rfl⟩)
    exact (closedBall_subset_ball (by linarith)).trans (hb _ (hts ⟨n, rfl⟩))
  · obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Set.mem_iUnion₂.1 (hcov hx)
    exact Set.mem_iUnion.2 ⟨n, hn⟩


section pieces
variable (a : FiniteAdelicGeneralLinear₂ K N) (c : ℕ → X.H) (r : ℕ → ℝ)

def ClosedBallTranslates (j : ℕ) : Set X.H := {y | ∃ g ∈ Gam X a, ∃ b ∈ closedBall (c j) (r j), X.act g b = y}

def O (k : ℕ) : Set X.H := ball (c k) (3 * r k) ∩ {y | ∀ j < k, y ∉ ClosedBallTranslates X a c r j}

variable {c r} (hr : ∀ n, 0 < r n) (hcl : ∀ n, closedBall (c n) (3 * r n) ⊆ X.cone)
  (hcov : X.cone ⊆ ⋃ n, ball (c n) (r n))
include hr hcl

theorem closedBall_subset_cone (j : ℕ) : closedBall (c j) (r j) ⊆ X.cone :=
  (closedBall_subset_closedBall (by linarith [hr j])).trans (hcl j)

theorem O_cone (k : ℕ) : O X a c r k ⊆ X.cone := fun _ hy => hcl k (ball_subset_closedBall hy.1)

theorem O_open (k : ℕ) : IsOpen (O X a c r k) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  have hyc := O_cone X a hr hcl k hy
  have hW : ∀ j ∈ Finset.range k, ∃ W ∈ 𝓝 y, ∀ g ∈ Gam X a, ∀ b ∈ closedBall (c j) (r j), X.act g b ∉ W :=
    fun j hj => avoid X a (isCompact_closedBall _ _) (closedBall_subset_cone X hr hcl j) hyc fun g hg b hb e =>
      hy.2 j (Finset.mem_range.1 hj) ⟨g, hg, b, hb, e⟩
  choose! W hWn hWd using hW
  refine Filter.mem_of_superset (Filter.inter_mem (isOpen_ball.mem_nhds hy.1)
    ((Finset.range k).iInter_mem_sets.2 hWn)) fun z hz => ⟨hz.1, fun j hj => ?_⟩
  rintro ⟨g, hg, b, hb, rfl⟩
  exact hWd j (Finset.mem_range.2 hj) g hg b hb (Set.mem_iInter₂.1 hz.2 j (Finset.mem_range.2 hj))

include hcov in
theorem O_covers {y : X.H} (hy : y ∈ X.cone) : ∃ k, ∃ g ∈ Gam X a, X.act g⁻¹ y ∈ O X a c r k := by
  have hex : ∃ k, ∃ g ∈ Gam X a, ∃ z ∈ ball (c k) (2 * r k), X.act g z = y := by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hcov hy)
    exact ⟨m, 1, one_mem X a, y, ball_subset_ball (by linarith [hr m]) hm, ArtinGaloisProofs.StabilizerFiniteness.act_one X y⟩
  obtain ⟨g, hg, z, hz, rfl⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, g, hg, ?_⟩
  rw [← ArtinGaloisProofs.StabilizerFiniteness.act_mul, inv_mul_cancel, ArtinGaloisProofs.StabilizerFiniteness.act_one]
  refine ⟨ball_subset_ball (by linarith [hr (Nat.find hex)]) hz, fun j hj => ?_⟩
  rintro ⟨h, hh, b, hb, rfl⟩
  refine Nat.find_min hex hj ⟨g * h, mul_mem X hg hh, b, closedBall_subset_ball (by linarith [hr j]) hb, ?_⟩
  rw [ArtinGaloisProofs.StabilizerFiniteness.act_mul]

include hcov in
theorem O_locfin {y : X.H} (hy : y ∈ X.cone) : ∃ W ∈ 𝓝 y,
    {p : GL (Fin N) K × ℕ | p.1 ∈ Gam X a ∧ ∃ z ∈ W, X.act p.1⁻¹ z ∈ O X a c r p.2}.Finite := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hcov hy)
  let C : ℕ → Set X.H := fun k => closedBall (c m) (r m) ∪ closedBall (c k) (3 * r k)
  have hF : ∀ k, {g | a⁻¹ * iK K N g * a ∈ X.U ∧ ∃ x ∈ C k, X.act g x ∈ C k}.Finite := fun k =>
    ArtinGaloisProofs.StabilizerFiniteness.stab_finite X ((isCompact_closedBall _ _).union (isCompact_closedBall _ _))
      (Set.union_subset (closedBall_subset_cone X hr hcl m) (hcl k)) a
  let G : Set (GL (Fin N) K) := ⋃ k ∈ Finset.range (m + 1), {g | a⁻¹ * iK K N g * a ∈ X.U ∧ ∃ x ∈ C k, X.act g x ∈ C k}
  have hG : G.Finite := (Finset.range (m + 1)).finite_toSet.biUnion fun k _ => hF k
  refine ⟨ball (c m) (r m), isOpen_ball.mem_nhds hm,
    ((hG.preimage inv_injective.injOn).prod (Finset.range (m + 1)).finite_toSet).subset ?_⟩
  rintro ⟨g, k⟩ ⟨hg, z, hz, hO⟩
  have hk : k ≤ m := by
    by_contra h
    exact hO.2 m (by omega) ⟨g⁻¹, inv_mem X hg, z, ball_subset_closedBall hz, rfl⟩
  refine ⟨Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (by omega), inv_mem X hg, z, Or.inl (ball_subset_closedBall hz),
    Or.inr (ball_subset_closedBall hO.1)⟩, Finset.mem_range.2 (by omega)⟩

end pieces

end ArtinGaloisProofs.EquivariantPartitionOfUnity
