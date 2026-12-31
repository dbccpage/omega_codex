import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.GenericFibreConstancy
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.RealScalars
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.PhaseOnLeaf

namespace FormsAsCovers.Infinity.Phase
open GaussianFoundations Grand FormsAsCovers.Graph NumberField Filter
open Patch (Complexify)
open FormsAsCovers.Boundary.Leaf (IsWeak)
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {P : Type} [PairPlaces n P] {F : RamanujanBound.Cusp.GA (frank n) (Fld n) → P → P}

theorem IsAction.dilates (h : IsAction F) : IsScalarDilation fun t => F (realScalarAdelic n t) where
  chain t p := by rw [h.pair_eq, ← resGL_realScalarAdelic]; rfl
  det t p := by rw [h.pair_eq, ← detGL_realScalarAdelic]; rfl
  inv t := by rw [realScalarAdelic_neg]; exact h.inv _
  scales t := by simpa only [resGL_realScalarAdelic, absDet_stretch] using h.scales (realScalarAdelic n t)

variable [NeZero n] {J : Joined L n}

theorem IsScalarDilation.grows {F : ℝ → P → P} (f : IsScalarDilation F) {S} (r : Realises P J.numbers S) : Grows F := by
  obtain ⟨Q, q, big, C, le⟩ := exists_big r
  refine ⟨Q, q, big, C, fun t pos => ⟨le (f.chain t) fun φ => ?_, ?_⟩⟩
  · rw [← stretch_neg]; exact chebNorm_stretch φ (by simp [pos.le]; positivity) (by simp [pos.le]; linarith)
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  refine le (f.chain _) fun φ => ?_
  rw [← stretch_neg]; exact chebNorm_stretch φ (by simp [pos.le]; linarith) (by simp [pos.le]; positivity)

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rank : 2 ≤ frank n)
  {K : Complexify n (frank n)} {K' : Complexify (base n) 1} (rot : K.rot = GraphBandOrders.acting n i) (rot' : K'.rot = GraphBandOrders.acting (base n) i)
include hi two rot rot'

theorem hasPhase_joined (cov : J.IsCovariant) {S} (lives : LivesOn J.numbers (Pair.val '' S)) (maps : ∀ g, Set.MapsTo (carry g) S S) :
    ∃ (P : Type) (_ : PairPlaces n P), Realises P J.numbers S ∧ (∃ F : _ → P → P, IsAction F) ∧ ∃ δ₀ : Circle, HasPhase P K K' δ₀ := by
  obtain ⟨P, I, r, keeps⟩ := exists_keepsWeak J.sized lives
  obtain ⟨F, act⟩ := exists_isAction cov r keeps maps
  exact ⟨P, I, r, ⟨F, act⟩, exists_hasPhase hi two rot rot' (hodge_joined r) act.dilates (act.dilates.grows r)⟩

include rank

theorem livesOn_inPhasePairs (cov : J.IsCovariant) {m} (uses : ∀ s ∈ J.𝓖.sights, s.UsesOnly m) :
    ∃ δ₀ : Circle, ∃ ε₀ > 0, ∀ ε ∈ Set.Icc 0 ε₀, LivesOn J.numbers (Pair.val '' inPhasePairs K K' ε δ₀) := by
  obtain ⟨ε₀, pε, lives, -⟩ := Pole.exists_places hi two J rank uses
  obtain ⟨P, _, r, ⟨F, act⟩, δ₀, phase⟩ := hasPhase_joined hi two rot rot' cov lives fun _ => Pole.mapsTo_good _ _ _
  obtain ⟨κ, pκ, all⟩ := almost_inPhase hi two rot rot' rank pε
  refine ⟨δ₀, _, lt_min pε pκ, fun ε ⟨pos, le⟩ => r.lives ((all P F act r.mem δ₀ phase).mono fun p h => ?_)⟩
  have mono {κ} (l : ε ≤ κ) (w : IsWeak (pair p).chain ε) : IsWeak (pair p).chain κ := w.imp fun b => .imp_right fun w s ξ e =>
    (w s ξ e).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos l 2) (b.q'_nonneg.dotProduct_mulVec_nonneg ξ))
  exact ⟨⟨(r.mem p).1, (r.mem p).2 ∘ mono (le_min_iff.1 le).1⟩, h ∘ mono (le_min_iff.1 le).2⟩

theorem exists_places (cov : J.IsCovariant) {m} (uses : ∀ s ∈ J.𝓖.sights, s.UsesOnly m) : ∃ δ₀ : Circle, ∃ ε > 0,
    LivesOn J.numbers (Pair.val '' inPhasePairs K K' ε δ₀) ∧
      ∃ (P : Type) (_ : PairPlaces n P), Realises P J.numbers (inPhasePairs K K' ε δ₀) ∧ ∃ F : _ → P → P, IsAction F := by
  obtain ⟨δ₀, ε, pos, h⟩ := livesOn_inPhasePairs hi two rank rot rot' cov uses
  replace h := h ε ⟨pos.le, le_rfl⟩
  obtain ⟨P, I, r, keeps⟩ := exists_keepsWeak J.sized h
  exact ⟨δ₀, ε, pos, h, P, I, r, exists_isAction cov r keeps (mapsTo_inPhasePairs hi two rot rot')⟩

variable (L) in
theorem exists_joined_inPhasePairs : ∃ (J : Joined L n) (δ₀ : Circle), ∃ ε > 0, ∃ (P : Type) (_ : PairPlaces n P), Realises P J.numbers (inPhasePairs K K' ε δ₀) := by
  obtain ⟨𝓖, uses, -⟩ := Setting.exists_usesOnly (L := L) rank (Classical.arbitrary _) (S := ∅) (by simp) Set.countable_empty
  obtain ⟨J, rfl, -, cov⟩ := exists_covariant 𝓖 (Classical.arbitrary _) rank
  obtain ⟨δ₀, ε, pos, -, P, I, r, -⟩ := exists_places hi two rank rot rot' cov uses
  exact ⟨J, δ₀, ε, pos, P, I, r⟩

end FormsAsCovers.Infinity.Phase
