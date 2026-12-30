import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.LowerBlock

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.SymmetricFunctions (Uni sup)
open GeneralLinearForms.GodementJacquet (muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.LocalBijection hiding lower

namespace BaireCategoryBalls
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {m m₁ m₂ : ℕ}

theorem exists_steady {g : GLv v m} {V} (h : V ∈ 𝓝 g) : ∃ S : GLv v m → Prop, Steady S ∧ S g ∧ ∀ g', S g' → ∃ u, Uni u ∧ u * g' ∈ V := by
  obtain ⟨ε, ε0, a⟩ := Level.exists_subset ((continuous_const_mul g).continuousAt.preimage_mem_nhds (x := 1) (by rwa [mul_one]))
  obtain ⟨e, b⟩ := Level.exists_lt (v := v) ε0
  refine ⟨fun g' => ∃ u, Uni u ∧ g⁻¹ * (u * g') ∈ e.grp m, ⟨fun u g' c => propext ⟨fun ⟨w, d, d'⟩ => ⟨w * u, uni_mul d c, by rwa [mul_assoc]⟩,
    fun ⟨w, d, d'⟩ => ⟨w * u⁻¹, uni_mul d (uni_inv c), by simpa [mul_assoc]⟩⟩, e, fun k c g' => propext (exists_congr fun w => and_congr_right' ?_)⟩,
    ⟨1, uni_one, by simp [Level.one_mem]⟩, fun g' ⟨u, c, d⟩ => ⟨u, c, by simpa using a e b d⟩⟩
  rw [← mul_assoc w, ← mul_assoc g⁻¹]; exact (e.sub m).mul_mem_cancel_right c
variable (L : Place v)
def Null (φ : GLv v (m₁ + m₂) → ℂ) : Prop := ∀ᶠ r in atTop, ∀ g, Small g → overBall L r φ g = 0
def Good (S : GLv v (m₁ + m₂) → Prop) : Prop := Steady S ∧ ∀ φ ∈ compacts L _, (∀ g, φ g ≠ 0 → S g) → Null L φ
variable {L} {S T : GLv v (m₁ + m₂) → Prop} {φ : GLv v (m₁ + m₂) → ℂ}
theorem Good.or (h : Good L S) (h' : Good L T) : Good L fun g => S g ∨ T g := ⟨h.1.comp₂ h'.1 Or, fun φ a b => by
  have a₁ := mul_mem (h.1.comp fun p => if p then 1 else 0) a
  have a₂ := mul_mem (h.1.comp fun p => if p then 0 else 1) a
  filter_upwards [h.2 _ a₁ (by simp +contextual), h'.2 _ a₂ fun g c => (b g (right_ne_zero_of_mul c)).resolve_left fun d => by simp [d] at c] with r c c' g d
  rw [← add_zero 0]
  refine Eq.trans ?_ ((integral_add (integrableOn a₁ g) (integrableOn a₂ g)).trans (congrArg₂ _ (c g d) (c' g d)))
  exact congrArg _ (funext fun x => by split_ifs <;> simp)⟩
theorem Good.right (h : Good L S) (x) : Good L fun g => S (g * lower x) := ⟨h.1.right _, fun φ a b => by
  filter_upwards [h.2 _ (compacts_right a (lower (-x))) fun g c => by simpa [lower_neg] using b _ c, eventually_ge_atTop ‖-x‖] with r c d g e
  rw [← overBall_right d, c g e]⟩
theorem null_of (h : φ ∈ compacts L _) (h' : ∀ g, φ g ≠ 0 → ∃ S, Good L S ∧ S g) : Null L φ := by
  obtain ⟨C, a, b, c⟩ := exists_compact h
  obtain ⟨S, d, e⟩ : ∃ S, Good L S ∧ ∀ g ∈ C, S g := by
    refine a.induction_on ⟨fun _ => False, ⟨steady_det.comp fun _ => False, fun φ _ a => .of_forall fun r g _ => ?_⟩, by simp⟩ (fun s t a => .imp fun S => .imp_right fun b g c => b g (a c))
      (fun s t ⟨S, a, b⟩ ⟨T, a', b'⟩ => ⟨_, a.or a', fun g => .imp (b g) (b' g)⟩) fun g a => ?_
    · simp [overBall, show φ = 0 from funext (by simpa using a)]
    · obtain ⟨S, c, d⟩ := h' g (b g a)
      exact ⟨{g | S g = True}, mem_nhdsWithin_of_mem_nhds (((locallyConstant c.1.2).isOpen_fiber _).mem_nhds (eq_true d)), S, c, fun _ => of_eq_true⟩
  exact d.2 φ h fun g a => have ⟨u, i, j⟩ := c g a; d.1.1 u g i ▸ e _ j
theorem good_large {g : GLv v (m₁ + m₂)} (h : ¬Small g) : ∃ S, Good L S ∧ S g := by
  obtain ⟨S, a, b, c⟩ := exists_steady ((isOpen_ne_fun continuous_corner.matrix_det continuous_const).mem_nhds h)
  refine ⟨S, ⟨a, fun φ _ d => .of_forall fun r g e => setIntegral_eq_zero_of_forall_eq_zero fun x _ => by_contra fun i => ?_⟩, b⟩
  obtain ⟨u, j, k⟩ := c _ (d _ i)
  exact k (by rw [det_corner_uni j, corner_lower]; exact e)
theorem exists_radius {g : GLv v (m₁ + m₂)} (h : Small g) : ∃ r : ℕ, ∀ φ ∈ compacts L _, overBall L (r + 1) φ g = 0 := by
  obtain ⟨y, hy⟩ := NormedField.exists_lt_norm (kv v) ‖L.δ.val‖
  obtain ⟨t, ht⟩ : ∃ t, L.ψ t ≠ 1 := by_contra fun a => hy.not_ge ((L.self.ker y).1 fun x _ => by_contra fun b => a ⟨_, b⟩)
  obtain ⟨u, x, a, b, rfl⟩ := s_stabiliser v m₁ m₂ g t h
  refine ⟨⌈‖x‖⌉₊, fun φ c => by_contra fun d => ht (mul_right_cancel₀ d ?_)⟩
  rw [← (overBall_mem c _).1.1 u g a, ← b, overBall_lower ((Nat.le_ceil _).trans (by simp)), one_mul]
theorem baire {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {C Z : Set G} (h : IsCompact C) (h' : C ∈ 𝓝 1) (hZ : IsClosed Z) (h0 : Z.Nonempty)
    (f : ℕ → Set G) (hf : ∀ r, IsClosed (f r)) (hf' : ∀ z ∈ Z, ∃ r, z ∈ f r) : ∃ r, ∃ z ∈ Z, ∃ V ∈ 𝓝 z, ∀ y ∈ V, y ∈ Z → y ∈ f r := by
  have := h.locallyCompactSpace_of_mem_nhds_of_group h'
  have := hZ.locallyCompactSpace
  have := h0.to_subtype
  obtain ⟨r, z, hz⟩ := nonempty_interior_of_iUnion_of_closed (fun r => (hf r).preimage (continuous_subtype_val (p := (· ∈ Z)))) (Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 (hf' _ z.2))
  obtain ⟨V, a, b⟩ := (mem_nhds_subtype ..).1 (mem_interior_iff_mem_nhds.1 hz)
  exact ⟨r, z, z.2, V, a, fun y c d => b (a := ⟨y, d⟩) c⟩
theorem good (g : GLv v (m₁ + m₂)) : ∃ S, Good L S ∧ S g := by_contra fun hg => by
  obtain ⟨e, -⟩ := Level.exists_lt (v := v) one_pos
  obtain ⟨r, z, hz, V, a, b⟩ := baire (Z := {g | ∃ S, Good L S ∧ S g}ᶜ) (e.isCompact _) ((e.isOpen _).mem_nhds Level.one_mem)
    (IsOpen.isClosed_compl <| isOpen_iff_mem_nhds.2 fun g ⟨S, b, c⟩ => mem_of_superset (((locallyConstant b.1.2).isOpen_fiber _).mem_nhds (eq_true c)) fun _ d => ⟨S, b, of_eq_true d⟩) ⟨g, hg⟩
    (fun r => ⋂ φ ∈ compacts L _, {z | overBall L (r + 1) φ z = 0}) (fun r => isClosed_biInter fun φ a => (const_of (overBall_mem a _)).isClosed_fiber _)
    fun z a => (exists_radius (by_contra fun b => a (good_large b))).imp fun _ => Set.mem_iInter₂.2
  obtain ⟨S, c, d, e⟩ := exists_steady a
  refine hz ⟨S, ⟨c, fun φ i j => ?_⟩, d⟩
  have i' := overBall_mem i (r + 1)
  have n : Null L (overBall L (r + 1) φ) := null_of i' fun g k => by_contra fun l => k (setIntegral_eq_zero_of_forall_eq_zero fun x hx => by_contra fun o => k (by
    obtain ⟨u, p, q⟩ := e _ (j _ o)
    have : _ = _ := Set.mem_iInter₂.1 (b _ q fun ⟨T, s, t⟩ => l ⟨_, s.right x, (s.1.1 u _ p).mp t⟩) φ i
    rwa [i'.1.1 u _ p, overBall_lower hx, mul_eq_zero_iff_left (psi_ne _)] at this))
  filter_upwards [n, eventually_ge_atTop (r + 1 : ℝ)] with r' k l g o
  exact (mul_eq_zero.1 ((overBall_overBall i l g).symm.trans (k g o))).resolve_left (vol_ne (by positivity))
end BaireCategoryBalls

theorem s_baire {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_baire L := fun _ _ _ h => BaireCategoryBalls.null_of h fun g _ => BaireCategoryBalls.good g

end GeneralLinearForms.Deligne
