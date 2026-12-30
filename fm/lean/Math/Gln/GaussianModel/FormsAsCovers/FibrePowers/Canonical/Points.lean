import Gln.GaussianModel.FormsAsCovers.FibrePowers.Canonical.Determinant
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Canonical.GenericLowerBound
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Canonical.Uniqueness
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Points.IndependentCopies

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Powers.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Topology
open Grand.Far Grand.𝔸 Matrix Points Shtuka Joint
open GaussianFoundations.Integers (constants)
open RamanujanBound.Cusp (GA global)
open FormsAsCovers.Graph (base)

variable {L Ω Ω' : Lin} [World L] [Arith L] [Tensor Ω] [Tensor Ω'] [Complete Ω] [Complete Ω'] {n m : ℕ} [HasField n] [HasField m] {ι : Type} [Finite ι] {B : Base} {ε : ℝ}

theorem rk_le_of_value_le {j : SitedFieldEmbedding (Const L) Ω} {j' : SitedFieldEmbedding (Const L) Ω'} {T : FarModel Ω n} {S : FarModel Ω m} {T' : FarModel Ω' n} {S' : FarModel Ω' m}
    (a : IsGeneric (matrices L) j T) (b : IsGeneric (matrices L) j S) (a' : IsGeneric (matrices L) j' T') (b' : IsGeneric (matrices L) j' S')
    (le : ∀ t : JointTest L n m, t.value j (joint T S) ≤ t.value j' (joint T' S')) (X : Lin.Sub _ ι) (Y) : rk (a.emb X ⊓ b.emb Y) ≤ rk (a'.emb X ⊓ b'.emb Y) :=
  le_of_forall_pos_le_add fun ε p => by
    obtain ⟨e, x⟩ := Sht.exists_gap_lt X (ε := ε / 4) (by positivity)
    obtain ⟨e', y⟩ := Sht.exists_gap_lt Y (ε := ε / 4) (by positivity)
    have first := le_of_abs_le (abs_rk_inf_sub_le e e' j T S (a.emb X) (b.emb Y))
    have second := neg_le_of_abs_le (abs_rk_inf_sub_le e e' j' T' S' (a'.emb X) (b'.emb Y))
    simp only [IsGeneric.gap_emb] at first second
    linarith [le (meetFormula e e').domain, a e.kernel, a' e.kernel, b e'.kernel, b' e'.kernel]

theorem rk_emb_inf (x : B.Point L n) (y : B.Point L m) (X : Lin.Sub _ ι) (Y) : rk (x.emb X ⊓ y.emb Y) = rk (x.generic.emb X ⊓ y.generic.emb Y) := by
  rw [← ((Kbar L).incl.upow B.𝒰).toEmb.rk_eq]; simp only [Hom.map_inf, Base.Point.incl_emb]

variable [NeZero n] {x : B.Point L n}

theorem IsExact.eventually_le (h : IsExact x) (s : Stretches x) (X : (Sht (matrices L) n).Sub ι) (p : 0 < ε) :
    ∀ᶠ ω in s.𝒲, ∀ Y, rk (x.emb X ⊓ (rankOne L n B).emb Y) ≤ rk ((ulim B.𝒰 fun i => val X (s.pt ω i)) ⊓ (rankOne L n B).emb Y) + ε := by
  have d : 0 < ε / 7 := by positivity
  obtain ⟨e, a⟩ := Sht.exists_gap_lt X d
  obtain ⟨U, far, all⟩ := exists_genericJoint_le (matrices L) e d
  filter_upwards [s.lattice, eventually_curry_iff.1 (s.generic.eventually ((((hasValues_val X).tendsto e).eventually_le_const a).and <|
    ((tendsto_count _ e.kernel).eventually_le_const (lt_add_of_pos_right _ d)).and <| (eventually_isLinear _).and ((Far.tendsto_lattice _).eventually_mem far)))]
    with ω ⟨j, α, S, fit, eq⟩ near Y
  obtain ⟨e', b⟩ := Sht.exists_gap_lt Y d
  let y := (rankOne L n B).generic
  have old := le_of_abs_le (abs_rk_inf_sub_le e e' x.generic.const x.generic.model y.model (x.generic.emb X) (y.emb Y))
  rw [x.generic.isGeneric e.kernel, show e'.kernel.value x.generic.const y.model = _ from y.isGeneric _, IsGeneric.gap_emb,
    show e'.gap x.generic.const y.model (y.emb Y) = _ from y.isGeneric.gap_emb Y e', h.pair] at old
  rw [rk_emb_inf, Base.Point.emb_eq, ← ultralimit_inf]
  refine ge_of_tendsto ((tendsto_rk_ultralimit ..).add_const ε) ?_
  filter_upwards [near, (tendsto_distant.1 (tendsto_standard (n := n) (B := B))).1.eventually (all e'), y.tendsto.eventually
    ((((hasValues_val Y).tendsto e').eventually_le_const b).and ((tendsto_count _ e'.kernel).eventually_le_const (lt_add_of_pos_right _ d)))]
    with i ⟨gap, count, lin, mem⟩ low ⟨gap', count'⟩
  obtain ⟨A, res, det⟩ : ∃ A, resGL n A = (s.pt ω i).g ∧ detGL n A = standard n B i := by
    obtain ⟨A, res, det⟩ := exists_stretch (h := (standard n B j)⁻¹ * standard n B i) fit (h.lattice j ▸ restrictScalarsGL_mem ..) (mul_mem (inv_mem (shrink_mem _)) (shrink_mem _))
    exact ⟨Canonical.lattice n B j * A, by rw [eq, map_mul, res, h.lattice], by rw [map_mul, det, detGL_lattice, mul_inv_cancel_left]⟩
  have least := leastJoint_le (matrices L) (meetFormula e e').domain A ((linearAt_of_mem (restrictScalarsGL_mem n A)).le (res ▸ lin.2))
  rw [res, det] at least
  have new := neg_le_of_abs_le (abs_rk_inf_sub_le e e' (constants L).incl ((s.pt ω i).model (matrices L)) ((y.pt i).model (matrices L))
    ((Kbar L).incl (val X (s.pt ω i))) ((Kbar L).incl (val Y (y.pt i))))
  change _ ≤ jointCount _ _ (s.pt ω i) (y.pt i) at least
  rw [← (Kbar L).incl.toEmb.rk_eq (val X _ ⊓ _)]
  simp only [Hom.map_inf]
  simp only [FarPoint.count, jointCount] at count count' least
  linarith [low A (res ▸ mem) det]

structure IsCanonical (p : Dense L n) : Prop where
  uniform : IsUniform p.emb
  keeps (g) : Keeps p.emb (Sht.act _ (resGL n g)) (Sht.act _ (detGL n g))
  above {B : Base} (x : B.Point L n) : p.Above x

variable (L n) in
theorem exists_isCanonical : ∃ p : Dense L n, IsCanonical p := by
  obtain ⟨B, x, h⟩ := exists_isExact L n
  obtain ⟨s⟩ := nonempty_stretches x
  obtain ⟨p, same, spec⟩ := s.exists_dense
  let y := rankOne L n B
  have values {ι : Type} [Finite ι] (X : Lin.Sub _ ι) : ∃ Z : ℕ → _, ulim p.𝒲 Z = p.emb X ∧ ∀ ε > 0, ∀ᶠ ω in p.𝒲, ∀ Y, rk (x.emb X ⊓ y.emb Y) ≤ rk (Z ω ⊓ Y) + ε := by
    obtain ⟨Z, _, eq⟩ := exists_ultralimit_eq (p.emb X)
    have lim := (spec X).1
    rw [← eq, ultrapower_ultralimit, ← dist_eq_zero] at lim
    refine ⟨Z, eq, fun ε pos => ?_⟩
    filter_upwards [same ▸ h.eventually_le s X (half_pos pos), (lim ▸ tendsto_dist_ultralimit p.𝒲 _ _).eventually_le_const (half_pos pos)] with ω le near Y
    rw [← y.emb.toEmb.rk_eq (Z ω ⊓ Y)]
    simp only [Hom.map_inf]
    have := neg_le_of_abs_le ((abs_rk_sub_le _ _).trans (dist_inf_inf (y.emb (Z ω)) (y.emb Y) (ulim B.𝒰 fun i => val X (s.pt ω i)) (y.emb Y)))
    linarith [le Y, dist_self (y.emb Y)]
  have eq {ι : Type} [Finite ι] (X : Lin.Sub _ ι) (Y) : rk (p.emb X ⊓ udiag p.𝒲 _ Y) = rk (x.emb X ⊓ y.emb Y) :=
    ((spec X).2 Y).antisymm <| le_of_forall_pos_le_add fun ε pos => by
      obtain ⟨Z, eq, le⟩ := values X
      rw [← eq, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf]
      exact ge_of_tendsto ((tendsto_rk_ultralimit ..).add_const ε) ((le ε pos).mono fun _ h => h Y)
  have gen : IsGeneric (matrices L) x.generic.const y.generic.model := y.generic.isGeneric
  refine ⟨p, fun ι _ X => by simpa only [IsValue, eq] using values X, fun g ι _ X Y => ?_, fun {B'} x' Y => ?_⟩
  · rw [eq, eq, rk_emb_inf, rk_emb_inf, IsGeneric.emb_act _ (restrictScalarsGL_mem ..), IsGeneric.emb_act _ (detGL_mem _)]
    exact (rk_le_of_value_le _ (gen.act (detGL_mem g)) _ gen (fun t => ((h.pair.act g t).trans (h.pair t).symm).le) X Y).antisymm
      (rk_le_of_value_le _ gen _ (gen.act (detGL_mem g)) (fun t => ((h.pair.act g t).trans (h.pair t).symm).ge) X Y)
  · obtain ⟨c, mem, le⟩ := exists_twist x'
    refine ⟨_, base_rankOne (Sht.act _ c Y), by simp, fun X => ?_⟩
    rw [eq, rk_emb_inf, rk_emb_inf, IsGeneric.emb_act _ mem]
    exact rk_le_of_value_le _ gen x'.generic.isGeneric ((rankOne L n B').generic.isGeneric.act mem) (fun t => (h.pair t).trans_le (le t)) X Y

end FormsAsCovers.Powers.Canonical
