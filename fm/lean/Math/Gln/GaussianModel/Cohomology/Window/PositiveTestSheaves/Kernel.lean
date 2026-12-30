import Gln.GaussianModel.Cohomology.Window.PositiveTestSheaves.Composition
import Gln.GaussianModel.Cohomology.Window.PositiveTestSheaves.Images
import Gln.GaussianModel.Cohomology.Window.Resolution
import Gln.GaussianModel.Cohomology.Window.SplitMatrix
import Gln.GaussianModel.Cohomology.Window.Point
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Product

noncomputable section
namespace GaussianCohomology.Window.Setting
open RamanujanBound RamanujanBound.Variety Function TensorProduct Filter ClassSpace
open scoped GaussianCohomology.Window.Scalars
variable {k E : Type} [Field k] [Ring E] [Algebra k E] {Z : Variety k} [Z.Projective] [Z.IsSmooth] {d : Test E} {u : FormMatrixWithCoefficients Z E} {β : Bases Z} {g h : Z.G}

def whole (s : Setting k d) (u : FormMatrixWithCoefficients Z E) : ClassSpace (Z.prod s.Y) s.S := ∑ j, s.W.weight j • ClassSpace.twist ((Z.snd s.Y).deg (s.W.twist j)) ((u.prod (s.W.kernel j)).rep s.V).cl

variable (d u) in
def against : ClassSpace Z k →+ Fun k d := .mk' (fun c s => push (Z.snd s.Y) (cap (Pairing.unit k s.S).symm (Z.fst s.Y) c (s.whole u))) fun _ _ => by ext; simp

theorem against_apply (c s) : against d u c s = push (Z.snd s.Y) (cap (Pairing.unit k s.S).symm (Z.fst s.Y) c (s.whole u)) := rfl

omit [Z.IsSmooth] in
theorem fine_of_good (u : FormMatrixWithCoefficients Z E) {S : Type} [Ring S] [Algebra k S] [Norm S] [Neumann S] (V : WindowAlgebraModule k S E) [Module.Finite S V] [Module.Projective S V]
    (G : (u.rep V).Good g) : (u.rep V).Fine g := .of_good G inferInstance inferInstance

omit [Z.IsSmooth] in
theorem value_part (hh : Z.Polarises h) (hg : Z.Generated h) (f : ∀ n : ℕ, d.Flat k (u.part β (g + n • h))) (s : Setting k d)
    (G : ∀ (n : ℕ) (U : WindowAlgebraModule k s.S E), d.Regular U → (u.rep U).Good (g + n • h)) : value k d (u.part β g) s = push (Z.snd s.Y) (ClassSpace.twist ((Z.fst s.Y).deg g) (s.whole u)) := by
  rw [whole, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨β', h', y, a, b, f'⟩ := (s.W.isKernel j).ray
  have good (m n : ℕ) : ((u.prod (s.W.kernel j)).rep s.V).Good (g + m • h, y + n • h') :=
    FormMatrixWithCoefficients.good_prod (β := β) (β' := β') hh hg a b (fun l => by rw [add_assoc, ← add_smul]; exact (f _).pure) (fun l => by rw [add_assoc, ← add_smul]; exact G _)
      (fun l => by rw [add_assoc, ← add_smul]; exact f' _) (Test.regular_prod.2 ⟨s.left, s.right⟩)
  have sheaf : ((u.prod (s.W.kernel j)).rep s.V).IsSheaf := ⟨(h, h'), (g, y), (hh.prod a).ample, fun n =>
    fine_of_good _ s.V ((congrArg _ (by product_degrees)).mp (good n n))⟩
  rw [map_zsmul, map_zsmul, twist_twist, add_comm, ← twist_twist, push_twist,
    (u.slice_snd (s.W.kernel j) s.V β g).cl (y := y) sheaf a fun n => (congrArg _ (by product_degrees)).mp (good 0 n), deg_fst]

theorem against_line (hh : Z.Polarises h) (hg : Z.Generated h) (f : ∀ n : ℕ, u.Fine d β (g + n • h)) : against d u (ClassSpace.twist g 1) = value k d (u.part β g) := funext fun s => by
  rw [value_part hh hg (fun n => (f n).resolved.flat) s fun n _ r => (f n).good r, against_apply, twist_cap, one_cap, Pairing.symm_right, Pairing.unit_left, ClassSpace.map_id]

theorem whole_times {m n : Type} [Fintype m] [Fintype n] {κ : LineBundleSumMap Z m n} (p : κ.Split) (K : u.IsKernel d) (s : Setting k d) :
    s.whole (u.times κ) = cap (Pairing.unit k s.S).symm (Z.fst s.Y) (ord k (κ.image Z.O)) (s.whole u) := by
  rw [whole, whole, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨e, b⟩ := u.exists_onRep_prod κ (s.W.kernel j) s.V
  rw [map_zsmul, cap_twist, cap_ord _ _ p.bundle, Pairing.symm_right, Pairing.unit_left, ClassSpace.map_id,
    times_cl (p.bundle.pull _) ((K.prod (s.W.isKernel j)).isSheaf (Test.regular_prod.2 ⟨s.left, s.right⟩)), (p.like ..).cl, (Rep.like_of_bijective e b).cl]

omit [Z.IsSmooth] in
theorem mem_of_twists {M : Z.Rep k} (s : M.IsSheaf) (hg : Z.Generated h) (A : AddSubgroup (ClassSpace Z k)) (e : ∀ᶠ n : ℕ in atTop, ClassSpace.twist (n • h) M.cl ∈ A) : M.cl ∈ A := by
  obtain ⟨r, S, rfl⟩ := hg.exists_fin
  obtain ⟨N, e⟩ := eventually_atTop.1 e
  induction N with
  | zero => simpa only [zero_smul, twist_zero] using e 0 le_rfl
  | succ N ih =>
    refine ih fun n l => ?_
    obtain rfl | l := l.eq_or_lt; swap; exact e n l
    have q := additive_cl.koszul (s.twist (N • S.deg)) (f := S.form) S.irr_le
    simp only [← twist_cl, twist_twist, System.form_deg, Finset.sum_const, ← add_smul] at q
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), Finset.card_empty, pow_zero, one_smul, zero_add] at q
    rw [eq_neg_of_add_eq_zero_left q]
    exact neg_mem (sum_mem fun T m => zsmul_mem (e _ (by have := Finset.card_pos.2 (Finset.nonempty_of_ne_empty (Finset.ne_of_mem_erase m)); omega)) _)

theorem against_mem (K : u.IsKernel d) (N : Z.Mod) [Module.Finite Z.A N] (c : ℤ) : c • against d u (ord k N) ∈ realised k d := by
  have ⟨β, h, hh, hg, f⟩ := K
  obtain ⟨r, cd⟩ := Z.exists_H_eq_zero
  let A : AddSubgroup (ClassSpace Z k) :=
    { carrier := {x | against d u x ∈ realised k d ∧ -against d u x ∈ realised k d}
      zero_mem' := by simp [zero_mem]
      add_mem' a b := by rw [Set.mem_ofPred, map_add, neg_add]; exact ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
      neg_mem' a := by rw [Set.mem_ofPred, map_neg, neg_neg]; exact a.symm }
  have line (x) (m : x ∈ Submodule.span ℤ (.range fun n : ℕ => ClassSpace.twist (-(n • h)) (1 : ClassSpace Z k))) : ∀ᶠ n : ℕ in atTop, ClassSpace.twist (n • h) x ∈ A := by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨m, rfl⟩ := m
      filter_upwards [f (-(m • h)), FormMatrixWithCoefficients.eventually_ray (P := u.Fine d β) (f (-(m • h)))] with n a b
      rw [twist_twist, add_comm]
      exact ⟨against_line hh hg b ▸ value_mem a.resolved.flat, against_line hh hg b ▸ neg_value_mem a.resolved⟩
    | zero => simp [zero_mem]
    | add _ _ _ _ a b => filter_upwards [a, b] with n a b; rw [map_add]; exact add_mem a b
    | smul c _ _ a => filter_upwards [a] with n a; rw [map_zsmul]; exact zsmul_mem a c
  have key (p : ℕ) : ∀ᶠ n : ℕ in atTop, against d u (ClassSpace.twist (n • h) ((-1) ^ p • ord k N)) ∈ realised k d := by
    obtain ⟨C, _, -, -, m⟩ := exists_cplx k hh hg N p
    filter_upwards [line _ m, eventually_forall_ge_atTop.2 ((Set.finite_Iic (r + 2)).eventually_all.2 fun j _ => f (0 + C.deg j))] with n a b
    have F (l : ℕ) (j) (q : j ≤ r + 2) : u.Fine d β (n • h + l • h + (0 + C.deg j)) := by rw [add_comm, ← add_smul]; exact b _ (by omega) j q
    have e : against d u (ClassSpace.twist (n • h) (ord k ((C.d 0 0).image Z.O))) = value k d ((u.times (C.d 0 0)).part β (n • h)) := funext fun s => by
      rw [value_part hh hg (fun l => FormMatrixWithCoefficients.flat_times C cd (F l)) s fun l _ => FormMatrixWithCoefficients.good_times C cd (F l), against_apply, twist_cap, whole_times (C.split 0 0) K]
    have := add_mem a.1 (value_mem (FormMatrixWithCoefficients.flat_times (u := u) (β := β) (g := n • h) C cd (by simpa only [zero_smul, add_zero] using F 0)))
    rwa [← e, ← map_add, ← map_add, sub_add_cancel] at this
  rw [← map_zsmul]
  exact (zsmul_mem (mem_of_twists (Rep.isSheaf_times k (M := N) .of_finite) hg A (((key 0).and (key 1)).mono fun n e =>
    ⟨by have := e.1; rwa [pow_zero, one_smul] at this, by have := e.2; rwa [pow_one, neg_smul, one_smul, map_neg, map_neg] at this⟩)) c).1

theorem ordinary_mem (W : Window Z E) (N : Z.Mod) [Module.Finite Z.A N] :
    (fun s => push (Z.snd s.Y) (cap (Pairing.unit k s.S).symm (Z.fst s.Y) (ord k N) ((W.prod s.W).clMod s.V)) : Fun k W.test) ∈ realised k W.test := by
  refine (congrArg (· ∈ realised k W.test) (funext fun s => ?_)).mp
    (sum_mem (t := .univ) fun i _ => against_mem (W.isKernel i) (N.twist (W.twist i)) (W.weight i))
  have e : (W.prod s.W).clMod s.V = ∑ i, W.weight i • ClassSpace.twist ((Z.fst s.Y).deg (W.twist i)) (s.whole (W.kernel i)) := by
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [whole, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, twist_twist, smul_smul, show (Z.fst s.Y).deg (W.twist i) + (Z.snd s.Y).deg (s.W.twist j) = (W.twist i, s.W.twist j) by product_degrees]
  rw [e, map_sum, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, map_zsmul, cap_twist, Pi.smul_apply, against_apply, ← twist_ord, twist_cap]

end GaussianCohomology.Window.Setting
