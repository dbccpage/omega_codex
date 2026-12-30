import Gln.GaussianModel.FormsAsCovers.FibrePowers.JointVariety.Pair
import Gln.GaussianModel.FormsAsCovers.FibrePowers.JointVariety.Numbers
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.Main

noncomputable section
namespace FormsAsCovers.Powers.Joint
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.Count Filter Topology FarHeightComposite
open Grand.𝔸
open Shtuka (Base)
open Grand.Variety (late)
open RamanujanBound.Cusp (GA)
open FormsAsCovers.Graph (base Joined)
open FormsAsCovers.Graph.JointVariety (factors compositum joined exponents)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n]

def act (g : GA (frank n) (Fld n)) : Graph.Joint n →+ Graph.Joint n := (DistribSMul.toAddMonoidHom _ (resGL n g)).prodMap (DistribSMul.toAddMonoidHom _ (detGL n g))

@[simp] theorem act_apply (g) (ψ : Graph.Joint n) : act g ψ = (resGL n g • ψ.1, detGL n g • ψ.2) := rfl
theorem act_one : act (n := n) 1 = .id _ := AddMonoidHom.ext (by simp)
theorem act_mul (g h : GA (frank n) (Fld n)) : act (g * h) = (act g).comp (act h) := AddMonoidHom.ext (by simp [mul_smul])

variable [NeZero n] {𝓖 𝓖' : Setting L n}

theorem maps_id (le : 𝓖.sights ⊆ 𝓖'.sights) : 𝓖'.factor.Maps 𝓖.factor (.id _) id where
  negligible {Z} z δ p := Eventually.mono (z δ p) fun i h => by
    dsimp only
    rw [show sysMap (.id _) (Z i) = Z i from (Z i).sys_source]
    exact ⟨h.1, (Finset.sum_le_sum_of_subset_of_nonneg (heights_mono le) fun h _ _ => h.tilt_nonneg _ zero_le_one).trans h.2⟩
  agrees {ψ a} h := forall_heights.2 fun s m => by
    have := (h _ (mem_heights (le m))).trans ((s.agree_of_gap (ψ := fun _ => ψ) (𝓖'.agrees (le m) ψ) (𝓖.agrees m ψ)).comp (f := id) Nat.hyperfilter_le_atTop)
    simpa only [← InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.emb_id] using! this

theorem tendsto_gap {ψ : Exponent n} {a} {s : FarHeightComposite L n} (h : 𝓖.isUnits.Agrees ψ a) (m : s ∈ 𝓖.sights) : Tendsto (fun i => s.gap (matrixClass (a i)) ψ) late (𝓝 0) :=
  squeeze_zero (fun _ => by rw [← s.disc_map]; exact disc_nonneg ..) (fun i => by simp only [← s.disc_map]; exact disc_triangle ..)
    (add_zero (0 : ℝ) ▸ ((s.height.agree_matrixSizes (fun _ => trivial) fun _ => trivial).1 (h _ (mem_heights m))).add (Tendsto.mono_left (𝓖.agrees m ψ) Nat.hyperfilter_le_atTop))

theorem maps_act (g : linearGL n) (le : ∀ s ∈ 𝓖.sights, s.act g ∈ 𝓖'.sights) : 𝓖'.factor.Maps 𝓖.factor (Sht.act _ g.1) (g.1 • ·) where
  negligible {Z} z δ p := by
    obtain ⟨ε, e, small⟩ := exists_pos_mul_lt p (heights 𝓖.sights).card
    refine Eventually.mono (z ε e) fun i h => ⟨over_sysMap (fun _ => Lower.act_const g.1) h.1,
      (Finset.sum_le_card_nsmul _ _ ε (forall_heights.2 fun s m => ?_)).trans (by simpa using small.le)⟩
    exact (Lower.tilt_sysMap ..).trans_le ((Count.Sizes.le_tilt _ (mem_heights (le s m)) _ zero_le_one).trans h.2)
  agrees {ψ a} h := forall_heights.2 fun s m => by
    have near : Tendsto (fun i => s.gap (InvertibleMatrixClass.emb (Sht.act _ g.1) (matrixClass (a i))) (g.1 • ψ : Exponent n)) late (𝓝 0) :=
      (Sight.agrees_comp.1 (show (s.act g).Agrees late (fun i => matrixClass (a i)) ψ from tendsto_gap h (le s m)) :)
    simpa only [InvertibleMatrixClass.emb_matrixClass] using s.agree_of_gap (ψ := fun _ => (g.1 • ψ : Exponent n)) near (Tendsto.mono_left (𝓖.agrees m (g.1 • ψ)) Nat.hyperfilter_le_atTop)

theorem exists_maps (𝓖 : Setting L n) (g : linearGL n) : ∃ 𝓖' : Setting L n, 𝓖'.factor.Maps 𝓖.factor (.id _) id ∧ 𝓖'.factor.Maps 𝓖.factor (Sht.act _ g.1) (g.1 • ·) := by
  classical
  obtain ⟨𝓖', le, -⟩ := Graph.exists_setting (𝓖.sights ∪ 𝓖.sights.image (·.act g)) Set.countable_empty
  exact ⟨𝓖', maps_id (Finset.subset_union_left.trans le), maps_act g fun s m => le (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))⟩

variable (𝓖) (𝓗 : Setting L (base n)) {B : Base} (x : B.Point L n) (y : B.Point L (base n))

theorem left_const {ι : Type} [Finite ι] (C : (Const L).Sub ι) : left x y (Sht.const _ _ C) = right x y (Sht.const _ _ C) :=
  field_ext (by rw [incl_left, incl_right, x.emb_const, y.emb_const])

def small : Compositum (factors 𝓖 𝓗) (ground x y).flow where
  emb | true => left x y | false => right x y
  const := by rintro (_ | _) _ _ _ ⟨C, -, rfl⟩; exacts [⟨C, trivial, rfl⟩, ⟨C, trivial, (left_const x y C).symm⟩]
  flow := by
    rintro (_ | _) _ _ t _ X
    · exact field_ext ((incl_right ..).trans ((y.emb_flow X t).trans ((incl_flow ..).trans (congrArg _ (incl_right x y X))).symm))
    · exact field_ext ((incl_left ..).trans ((x.emb_flow X t).trans ((incl_flow ..).trans (congrArg _ (incl_left x y X))).symm))

variable [Subsingleton (NumberField.InfinitePlace (Fld n))]

open Graph.JointVariety in
theorem exists_small : ∃ (R : _) (𝓢 : (small 𝓖 𝓗 x y).smallness.Stable late ((small 𝓖 𝓗 x y).ruler R)), 𝓢.D = (2 * frank n : ℕ) := by
  obtain ⟨e, a, b, pos⟩ := exists_cube 𝓖
  obtain ⟨f, edges, pos'⟩ := exists_square 𝓗 rfl
  have h := shares_anomaly 𝓖 𝓗 (σ := (small 𝓖 𝓗 x y).emb true) (τ := (small 𝓖 𝓗 x y).emb false) (fun _ z => (same_legs x y z).imp
    (fun e => field_ext ((incl_left ..).trans (e.trans (incl_right ..).symm))) fun e => field_ext ((incl_left ..).trans (e.trans (incl_right ..).symm))) (two n)
  have share (j) : ∃ i a b, 𝓖.isUnits.Agrees (e i) a ∧ 𝓗.isUnits.Agrees (f j) b ∧ ∀ k, left x y (a k).1.graph = right x y (b k).1.graph := by
    obtain k | k := edges j
    exacts [(Set.mem_range.1 a).imp fun i l => by rw [k, l]; exact h.1, (Set.mem_range.1 b).imp fun i l => by rw [k, l]; exact h.2]
  obtain ⟨R, big⟩ := exists_rulers_of_shared (small 𝓖 𝓗 x y) pos pos' share
  obtain ⟨𝓢⟩ := ((small 𝓖 𝓗 x y).isRuler R).nonempty_stable
  obtain ⟨m, eq⟩ := Compositum.exists_nat _ 𝓢
  refine ⟨R, 𝓢, (eq.trans_le (Nat.cast_le.2 (le_of_vol_pos (big 𝓢 eq)))).antisymm (Shtuka.le_dim (𝓕 := Graph.JointVariety.factors 𝓖 𝓗) (Bool.rec 𝓗.isSharp 𝓖.isSharp) 𝓢 true ?_)⟩
  rintro _ ⟨C, -, rfl⟩
  exact ⟨_, ⟨C, trivial, rfl⟩, left_const x y C⟩

variable {𝓖 𝓗 x y} (h : IsDet x y) {R : ∀ j, (Graph.JointVariety.factors 𝓖 𝓗 j).Ruler} (𝓢 : (compositum 𝓖 𝓗 x y).smallness.Stable late ((compositum 𝓖 𝓗 x y).ruler R))
  (e : 𝓢.D = (2 * frank n : ℕ)) (degree : ∃ c > (0 : ℝ), ((Compositum.numbers _ 𝓢 e).comap (.single _ true)).num = c • 𝓖.numbers.num)
include h

theorem IsDet.exists_smul (g : GA (frank n) (Fld n)) :
    ∃ c : ℝ, ∀ z, (joined 𝓖 𝓗 x y 𝓢 e degree).numbers.num (Chow.map (act g) z) = c * (joined 𝓖 𝓗 x y 𝓢 e degree).numbers.num z := by
  obtain ⟨𝓖', a, a'⟩ := exists_maps 𝓖 ⟨_, restrictScalarsGL_mem n g⟩
  obtain ⟨𝓗', b, b'⟩ := exists_maps 𝓗 ⟨_, detGL_mem g⟩
  obtain ⟨_, 𝓢₀, e₀⟩ := exists_small 𝓖' 𝓗' x y
  obtain ⟨σ, all⟩ := h.exists_act g
  have key {σ} (f : Graph.Joint n →+ Graph.Joint n) (m : Compositum.Maps σ (small 𝓖' 𝓗' x y) (compositum 𝓖 𝓗 x y)
      (((exponents 𝓖 𝓗).toAddMonoidHom.comp f).comp (exponents 𝓖' 𝓗').symm.toAddMonoidHom)) : ∃ c : ℝ, ∀ z,
        (joined 𝓖 𝓗 x y 𝓢 e degree).numbers.num (Chow.map f z) = c * (Compositum.numbers _ 𝓢₀ e₀).num (Chow.map (exponents 𝓖' 𝓗').toAddMonoidHom z) := by
    refine (Compositum.exists_num_map 𝓢₀ 𝓢 m e₀ e (Nat.mul_pos two_pos (fieldRank_pos n))).imp fun c eq z => Eq.trans ?_ (LinearMap.congr_fun eq _)
    change (Compositum.numbers _ 𝓢 e).num ((Chow.map _).comp (Chow.map f) z) = (Compositum.numbers _ 𝓢 e).num ((Chow.map _).comp (Chow.map _) z)
    rw [← Chow.map_comp, ← Chow.map_comp]
    congr 3; exact AddMonoidHom.ext fun _ => by simp
  obtain ⟨c, first⟩ := key (σ := (field x y).incl) (.id _) ⟨by rintro _ _ _ ⟨C, -, rfl⟩; exact ⟨C, trivial, ((incl_right ..).trans (y.emb_const C)).symm⟩,
    fun _ _ => incl_flow .., fun
      | true => ⟨true, _, _, a, incl_left x y, fun ψ => funext fun j => by cases j <;> exact neg_neg _⟩
      | false => ⟨false, _, _, b, incl_right x y, fun ψ => funext fun j => by cases j <;> exact neg_neg _⟩⟩
  have neg {m} [HasField m] (g : GL (Fin m) 𝔸) (ψ : Exponent m) : -(g • -ψ) = g • ψ := by simp
  obtain ⟨c', second⟩ := key (σ := σ) (act g) ⟨by
    rintro _ _ _ ⟨C, -, rfl⟩; exact ⟨C, trivial, ((all.2.1 _).trans ((congrArg (y.emb ·) (Sht.act_const ..)).trans (y.emb_const C))).symm⟩,
    fun _ _ => all.2.2 .., fun
      | true => ⟨true, _, _, a', all.1, fun ψ => funext fun j => by cases j; exacts [(neg _ 0).trans (smul_zero _), neg _ ψ]⟩
      | false => ⟨false, _, _, b', all.2.1, fun ψ => funext fun j => by cases j; exacts [neg _ ψ, (neg _ 0).trans (smul_zero _)]⟩⟩
  simp only [Chow.map_id, AlgHom.id_apply] at first
  have : c ≠ 0 := left_ne_zero_of_mul (first _ ▸ (joined 𝓖 𝓗 x y 𝓢 e degree).big.ne')
  exact ⟨c' / c, fun z => by rw [second, first]; field_simp⟩

omit h in
def _root_.FormsAsCovers.Graph.Joined.IsCovariant (J : Joined L n) : Prop := ∀ g z, J.numbers.num (Chow.map (act g) z) = absDet (resGL n g) ^ frank n * J.numbers.num z

theorem IsDet.isCovariant (two : 2 ≤ frank n) : (joined 𝓖 𝓗 x y 𝓢 e degree).IsCovariant := fun g => by
  obtain ⟨c, eq⟩ := h.exists_smul 𝓢 e degree g
  generalize joined 𝓖 𝓗 x y 𝓢 e degree = J at eq ⊢
  obtain ⟨b, pos, res⟩ := J.restrict
  replace res z : J.numbers.num (Chow.map (-.inl ..) z) = b * J.𝓖.numbers.num z := LinearMap.congr_fun res z
  obtain ⟨z, ne⟩ : ∃ z, J.𝓖.numbers.num z ≠ 0 := ⟨_, (div_ne_zero_iff.1 (ne_zero_of_eq_one J.𝓖.vol_cube)).1⟩
  have := eq (Chow.map (-.inl ..) z)
  rw [← AlgHom.comp_apply, ← Chow.map_comp, show (act g).comp (-.inl ..) = (-AddMonoidHom.inl ..).comp (DistribSMul.toAddMonoidHom _ (resGL n g)) from AddMonoidHom.ext (by simp),
    Chow.map_comp, AlgHom.comp_apply, res, res, J.𝓖.num_map two (restrictScalarsGL_mem n g), mul_left_comm] at this
  rwa [mul_right_cancel₀ (mul_ne_zero pos.ne' ne) this]

omit h in
variable (𝓖 𝓗) in
theorem _root_.FormsAsCovers.Graph.exists_covariant (two : 2 ≤ frank n) : ∃ J : Joined L n, J.𝓖 = 𝓖 ∧ J.𝓗 = 𝓗 ∧ J.IsCovariant :=
  have ⟨_, x, y, h⟩ := exists_isDet L n
  have ⟨_, 𝓢, e, degree⟩ := Graph.JointVariety.exists_stable 𝓖 𝓗 x y
  ⟨joined 𝓖 𝓗 x y 𝓢 e degree, rfl, rfl, h.isCovariant 𝓢 e degree two⟩

end FormsAsCovers.Powers.Joint
