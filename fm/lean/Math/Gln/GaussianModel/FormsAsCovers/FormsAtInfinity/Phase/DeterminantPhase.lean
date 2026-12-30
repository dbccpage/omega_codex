import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.ReductionToFinitePlaces
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.HodgeIndexJoint
import Gln.GaussianModel.FormsAsCovers.Boundary.Leaf.GraphNeighbourhood
import Gln.GaussianModel.FormsAsCovers.Boundary.Leaf.PlanarPlaces

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.𝔸 FormsAsCovers.Graph Set Filter Topology NumberField Patch
open Grand.Limit hiding Tame
open FormsAsCovers.Tube (view)

variable {n k : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

def Labels (K : Complexify n k) (K' : Complexify (base n) 1) (r : ℝ) (p : Pair n) (Q : ℂ → ℂ → Prop) : Prop :=
  ∀ (b : BlurredBall n n) (b' : BlurredBall (base n) (base n)) x q, (view p.chain 1).IsSmoothedChain b → Represents K b.toBallForms x → offset x ≤ r →
    (view p.det 1).IsSmoothedChain b' → Represents K' b'.toBallForms q → Q (detAt x) (q.1 0 0)

variable [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rank : 2 ≤ frank n) {K : Complexify n (frank n)} {K' : Complexify (base n) 1}
  (rot : K.rot = GraphBandOrders.acting n i) (rot' : K'.rot = GraphBandOrders.acting (base n) i)
include hi two rot'

theorem base_points (c : Chain (base n)) (fixed : c.IsFixed) (pos : 0 < c.z) (pos' : 0 < c.mirror.z) :
    ∃ (b : BlurredBall (base n) (base n)) (x : Point 1), (view c 1).IsSmoothedChain b ∧ Represents K' b.toBallForms x := by
  obtain ⟨b, -, h, -⟩ := (exists_base_points hi two).choose_spec c fixed pos pos'
  exact (Boundary.Leaf.isComplex_view (n := base n) hi rot' fixed
    ⟨fun _ b _ => b.q.rank_le_width.trans (b.rank_le.trans two.le), fun _ _ => (Matrix.rank_le_width _).trans two.le⟩ (one_mem _)).exists_point h

include rank rot

theorem almost_modulus : ∃ r > 0, ∀ (P : Type) [PairPlaces n P], (∀ p : P, (pair p).chain.IsPlanar) →
    ∀ᶠ p in almost P, Labels K K' r (pair p) fun w w' => ‖w'‖ = ‖w‖ := by
  refine (almost_determinant rank K K' (base_points hi two rot')).imp fun _ => .imp_right fun H P _ planar =>
    (H P fun p => Boundary.Leaf.isComplex_view hi rot (pair p).fixed (planar p) (one_mem _)).mono fun p H b b' x q hb r near hb' r' => ?_
  have e := r.length hb
  have e' := r'.length hb'
  rw [Tube.view_z, view_one_mirror_z, ← Chain.fieldMirror_z] at e e'
  rw [z_eq_of_fieldAnomaly (pair p).first, z_eq_of_fieldAnomaly (pair p).second, ← e, ← H b x q hb r near ⟨b', hb', r'⟩] at e'
  generalize detAt x = w at e'
  simpa [detAt, detSigma, ← Complex.sq_norm, dotProduct, mul_comm] using e'

theorem almost_labels {r₀ : ℝ} (pr₀ : 0 < r₀) : ∃ r > 0, ∀ (P : Type) [PairPlaces n P],
    (∀ p : P, (pair p).chain.IsPlanar ∧ Labels K K' r₀ (pair p) fun w w' => ‖w'‖ = ‖w‖) → ∀ δ₀ : Circle, HasPhase P K K' δ₀ →
      ∀ᶠ p in almost P, Labels K K' r (pair p) fun w w' => w ^ 4 = δ₀ * w' ^ 4 := by
  have : NeZero (frank n) := ⟨by omega⟩
  have := HasField.neZero n
  obtain ⟨ρ, L, M, pol⟩ := exists_polarises (frank n) 2
  obtain ⟨r, pr, main⟩ := almost_phase_of_finite rank rot rot'
  obtain ⟨δ, pδ, sheet⟩ := exists_sheet K pol M.le_succ (lt_min pr pr₀)
  refine ⟨δ / 40, by positivity, fun P _ good δ₀ phase => ?_⟩
  have complex (p : P) := Boundary.Leaf.isComplex_view hi rot (pair p).fixed (good p).1 (one_mem _)
  have points := base_points hi two rot'
  let : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : units P, fib A = pole :=
    have ⟨u, m, e⟩ := (hasUnits_views P).1.exists_z; ⟨⟨u, m⟩, funext fun p => (e p).symm.trans Tube.view_z⟩
  obtain ⟨s, sub, cover⟩ := (isCompact_lattice (ι := Fin n) (q := 1)).elim_nhds_subcover (fun a => (· - a) ⁻¹' lattice (Fin n) (M + 1 : ℕ))
    fun a _ => ((isOpen_lattice (NeZero.ne _)).preimage (by fun_prop)).mem_nhds (by simp)
  suffices ∀ y : Fin n → s, ∀ᶠ p in almost P, ∀ x : Point (frank n) × Point 1, OnLeaf K (view (pair p).chain 1) (M + 1) (y ·) x.1 →
      offset x.1 ≤ δ / 40 → OnBase K' p x.2 → detAt x.1 ^ 4 = δ₀ * x.2.1 0 0 ^ 4 by
    filter_upwards [eventually_all.2 this] with p H b b' x q hb r near hb' r'
    have (i : Fin n) : ∃ a : s, b.fin (Pi.single i 1) - a.1 ∈ lattice (Fin n) (M + 1 : ℕ) := by simpa using cover (fin_single_mem b i)
    choose y cells using this
    exact H y (x, q) ⟨b, hb, r, cells⟩ near ⟨b', hb', r'⟩
  have all {α : Type} [Nonempty α] {Q : P → α → Prop} (h : ∀ x : P → α, ∀ᶠ p in almost P, Q p (x p)) : ∀ᶠ p in almost P, ∀ x, Q p x :=
    (h fun p => Classical.epsilon (¬Q p ·)).mono fun p h x => by_contra fun no => Classical.epsilon_spec (p := (¬Q p ·)) ⟨x, no⟩ h
  refine fun y => all fun x => ?_
  obtain ⟨Z, rfl, on, given⟩ := sheet (A := A) (hasUnits_views P).1 complex (by simp [hA]) (fun i => sub _ (y i).2) fun p => (x p).1
  have (p : P) (m : p ∈ Z.S) : ∃ q, OnBase K' p q ∧ (OnBase K' p (x p).2 → q = (x p).2) := by
    by_cases h : OnBase K' p (x p).2
    · exact ⟨_, h, fun _ => rfl⟩
    obtain ⟨⟨b, hb, -⟩, -⟩ := on p m
    have z' : 0 < (view (pair p).chain 1).mirror.z := hb.mirror_z ▸ div_pos hb.z_pos (Real.sqrt_pos.2 hb.det_pos)
    rw [view_one_mirror_z, ← Chain.fieldMirror_z, ← z_eq_of_fieldAnomaly (pair p).second, Chain.fieldMirror_z] at z'
    obtain ⟨b, q, k⟩ := points _ (pair p).det_fixed (by simpa [z_eq_of_fieldAnomaly (pair p).first] using hb.z_pos) z'
    exact ⟨q, ⟨b, k⟩, fun k => (h k).elim⟩
  choose! q hq same using this
  filter_upwards [main hA Z q (fun p m => ⟨(on p m).imp_right (·.trans (min_le_left ..)), hq p m⟩) (fun p m =>
    have ⟨⟨b, hb, r, _⟩, l⟩ := on p m
    have ⟨b', hb', r'⟩ := hq p m
    (good p).2 b b' _ _ hb r (l.trans (min_le_right ..)) hb' r') δ₀ phase] with p H a l b
  obtain ⟨m, e⟩ := given p a (by linarith)
  rw [← same p m b, ← e]
  exact H m (by rw [e]; linarith)

open GaussianFoundations in
theorem phase_joined {L : Lin} [World L] [Arith L] [NeZero n] (J : Joined L n) {m} (uses : ∀ s ∈ J.𝓖.sights, s.UsesOnly m) :
    ∃ r > 0, ∃ S ⊆ planar n, ∃ (P : Type) (_ : PairPlaces n P), Realises P J.numbers S ∧ Hodge P ∧ ∀ δ₀ : Circle, HasPhase P K K' δ₀ →
      ∀ᶠ p in almost P, Labels K K' r (pair p) fun w w' => w ^ 4 = δ₀ * w' ^ 4 := by
  obtain ⟨-, P₀, _, h₀⟩ := J.equation_planar rank uses
  obtain ⟨r₀, pr₀, modulus⟩ := almost_modulus hi two rank rot rot'
  obtain ⟨r, pr, main⟩ := almost_labels hi two rank rot rot' pr₀
  obtain ⟨S, mem⟩ : ∃ S : Set (Pair n), ∀ p, p ∈ S ↔ p ∈ planar n ∧ Labels K K' r₀ p fun w w' => ‖w'‖ = ‖w‖ :=
    ⟨{p ∈ planar n | Labels K K' r₀ p fun w w' => ‖w'‖ = ‖w‖}, fun _ => Iff.rfl⟩
  have full : ∀ᶠ p in almost P₀, pair p ∈ S := by
    filter_upwards [modulus P₀ fun p => (h₀.mem p).2] with p l using (mem _).2 ⟨h₀.mem p, l⟩
  obtain ⟨P, I, h⟩ := J.sized.exists_places (h₀.lives full)
  refine ⟨r, pr, S, fun p m => ((mem p).1 m).1, P, I, h, hodge_joined h, main P fun p => ?_⟩
  obtain ⟨a, b⟩ := (mem _).1 (h.mem p)
  exact ⟨a.2, b⟩

end FormsAsCovers.Infinity.Phase
