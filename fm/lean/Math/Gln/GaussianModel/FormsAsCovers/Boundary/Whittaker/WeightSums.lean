import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.Defs
import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.PluckerCoordinates
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Algebra.ProperAction.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Whittaker
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp Grand.Cusp.Bessel
open scoped Pointwise
variable {E V : Type} [Field E] [NumberField E] [NormedAddCommGroup V] {n m : ℕ} {C : Set (GA n E)} {k l : Fin n} {w : GA n E → V}

def per (m : ℕ) (w : GA n E → V) (g : GA n E) : V := ∑' γ : pinned n E m, w (global γ * g)

theorem summable_global (c : HasCompactSupport w) (g) : Summable fun γ => w (global γ * g) :=
  summable_of_hasFiniteSupport ((finite_moves isCompact_singleton c).subset fun _ h => ⟨g, rfl, subset_tsupport _ h⟩)

theorem per_global {γ} (p : γ ∈ pinned n E m) (g) : per m w (global γ * g) = per m w g :=
  .trans (by simp [per, mul_assoc]) ((Equiv.mulRight (⟨γ, p⟩ : pinned n E m)).tsum_eq _)

theorem continuous_per (c : Continuous w) (s : HasCompactSupport w) : Continuous (per m w) := continuous_iff_continuousAt.2 fun g => by
  obtain ⟨K, l, o⟩ := exists_compact_mem_nhds g
  have f := (finite_moves l s).preimage (pinned n E m).subtype_injective.injOn
  refine (continuous_finsetSum f.toFinset fun γ _ => c.comp' (continuous_const_mul (global γ.1))).continuousAt.congr ?_
  filter_upwards [o] with x p
  exact (tsum_eq_sum' fun γ ne => f.mem_toFinset.2 ⟨x, p, subset_tsupport _ ne⟩).symm

theorem per_step [CompleteSpace V] (e : l.1 + 1 = k) (c : HasCompactSupport w) (g) : per k w g = ∑' ξ, per l w (global (rep e ξ) * g) := by
  refine ((cosets E e).tsum_eq _).symm.trans (((cosets E e).summable_iff.2 ((summable_global c g).subtype _)).tsum_prod.trans ?_)
  simp [per, cosets, mul_assoc]

theorem per_mul {θ w : GA n E → ℂ} (h : ∀ γ ∈ pinned n E m, ∀ g, θ (global γ * g) = θ g) (g) : per m (θ * w) g = θ g * per m w g :=
  .trans (tsum_congr fun γ => congrArg (· * _) (h γ γ.2 g)) tsum_mul_left

theorem unipotentSum_eq (w : GA n E → ℂ) : unipotentSum w = per 0 w := funext fun g => by
  have := (Equiv.ofBijective (fun y => (⟨upper y, upper_mem_pinned y⟩ : pinned n E 0))
    ⟨fun _ _ h => upper_injective (Subtype.mk.inj h), fun γ => (exists_upper γ.2).imp fun _ h => Subtype.ext h⟩).tsum_eq fun γ => w (global γ.1 * g)
  simpa only [Equiv.ofBijective_apply, unipotentSum, per] using this

theorem _root_.FormsAsCovers.Boundary.IsWhittaker.mul {a} {θ w : GA n E → ℂ} (h : IsWhittaker a w) (c : Continuous θ) (i : ∀ y g, θ (upper y * g) = θ g) :
    IsWhittaker a (θ * w) := ⟨c.mul h.1, h.2.mul_left, fun y g => by
  have := per_mul (θ := θ) (w := w) (m := 0) fun γ p g => by obtain ⟨y, rfl⟩ := exists_upper p; rw [global_upper, i]
  rw [unipotentSum_eq, this, this, ← unipotentSum_eq, h.left, i, mul_left_comm]⟩

theorem exists_cutoff (m : ℕ) (c : IsCompact C) : ∃ (θ : GA n E → ℂ) (C' : Set (GA n E)), IsCompact C' ∧ Continuous θ ∧
    (∀ γ ∈ pinned n _ m, ∀ g, θ (γ * g) = θ g) ∧ (∀ g ∈ C, θ g = 1) ∧ (∀ g, ‖θ g‖ ≤ 1) ∧ ∀ g, θ g ≠ 0 → ∃ γ ∈ pinned n _ m, ∃ c ∈ C', g = γ * c := by
  have : IsClosed (pinned n (Adele E) m : Set (GA n E)) := by
    show IsClosed {γ : GA n E | ∀ i : Fin n, m ≤ i → ∀ j ≤ i, γ i j = _}
    simp only [Set.ofPred_forall]
    exact isClosed_biInter (s := {i : Fin n | m ≤ i}) fun i _ => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const
  generalize pinned n (Adele E) m = H at this
  obtain ⟨K, k, s⟩ := exists_compact_superset c.inv
  obtain ⟨θ, one, zero, -, b⟩ := exists_continuous_one_zero_of_isCompact (c.inv.image (QuotientGroup.continuous_mk (N := H)))
    (QuotientGroup.isOpenMap_coe _ (isOpen_interior (s := K))).isClosed_compl (Set.disjoint_compl_right_iff_subset.2 (Set.image_mono s))
  refine ⟨fun g => θ (g⁻¹ : GA n E), _, k.inv, Complex.continuous_ofReal.comp (θ.2.comp (QuotientGroup.continuous_mk.comp continuous_inv)),
    fun γ p g => by simp only [_root_.mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (inv_mem p)],
    fun g p => congrArg Complex.ofReal (one ⟨_, Set.inv_mem_inv.2 p, rfl⟩), fun g => by simpa [abs_of_nonneg (b _).1] using (b _).2, fun g ne => ?_⟩
  obtain ⟨x, p, e⟩ := not_not.1 fun h => ne (congrArg Complex.ofReal (zero h))
  exact ⟨_, QuotientGroup.eq.1 e.symm, _, Set.inv_mem_inv.2 (interior_subset p), by simp⟩

theorem exists_weight {a} {W : GA n E → ℂ} (cw : Continuous W) (left : ∀ y g, W (upper y * g) = adeleClassCharacter a (simple y) * W g) (c : IsCompact C) :
    ∃ w, IsWhittaker a w ∧ ∀ γ ∈ pinned n _ 0, ∀ c ∈ C, per 0 w (γ * c) = W (γ * c) := by
  obtain ⟨θ, C', c', ct, inv, one, -, s⟩ := exists_cutoff 0 c
  obtain ⟨K, k, t⟩ := Series.exists_tile_subset n E
  obtain ⟨β, e, -, cb, b⟩ := exists_continuous_one_zero_of_isCompact ((k.image continuous_upper).mul c') isClosed_empty (Set.disjoint_empty _)
  let w := (fun g => θ g * W g / (max (per 0 β g) 1 : ℝ)) * fun g => (β g : ℂ)
  have p (g) : per 0 w g = θ g * W g := by
    rw [per_mul fun γ p g => by
      rw [per_global p, inv _ (map_mem_pinned _ p)]
      obtain ⟨y, rfl⟩ := exists_upper p
      rw [global_upper, left, simple_rat, addChar_algebraMap_eq_one, one_mul]]
    by_cases z : θ g = 0
    · simp [z]
    have : 1 ≤ per 0 β g := by
      obtain ⟨_, p, c, m, rfl⟩ := s g z
      obtain ⟨y, rfl⟩ := exists_upper p
      obtain ⟨δ, d, -⟩ := existsUnique_cell_left y
      exact (e ⟨_, ⟨_, t d, rfl⟩, c, m, by simp [upper_unipotentMul, global_upper, mul_assoc]⟩).ge.trans
        (((summable_global cb _).subtype _).le_tsum (⟨upper δ, upper_mem_pinned δ⟩ : pinned n E 0) fun _ _ => (b _).1)
    rw [max_eq_left this, show per 0 (fun g => (β g : ℂ)) g = per 0 β g from (Complex.ofReal_tsum _).symm,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (by positivity))]
  refine ⟨w, ⟨?_, (cb.comp_left Complex.ofReal_zero).mul_left, fun y g => ?_⟩, fun γ q c m => by rw [p, inv γ q, one c m, one_mul]⟩
  · exact ((ct.mul cw).div (Complex.continuous_ofReal.comp ((continuous_per β.2 cb).max continuous_const))
      fun _ => Complex.ofReal_ne_zero.2 (by positivity)).mul (Complex.continuous_ofReal.comp β.2)
  · rw [unipotentSum_eq, p, p, left, inv _ (upper_mem_pinned y), mul_left_comm]

end FormsAsCovers.Boundary.Whittaker
