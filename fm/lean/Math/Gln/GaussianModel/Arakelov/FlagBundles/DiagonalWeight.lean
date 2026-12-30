import Gln.GaussianModel.Arakelov.FlagBundles.ChernRoots
import Gln.GaussianModel.Arakelov.CycleClasses.SubvarietyClass
import Gln.GaussianModel.Cohomology.Variety.Main
import Gln.GaussianModel.Cohomology.Variety.Components

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Flag
open RamanujanBound RamanujanBound.Variety Function GaussianCohomology GaussianVarieties GaussianFoundations.Laurent Filter Topology
open CategoryTheory hiding Over Free
open CartesianMonoidalCategory (fst snd lift)
open scoped MonoidalCategory
open Weil (Obj obj)
open ClassSpace (ord chi)
open SubvarietyCycleClass (supported Lead)
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] (γ : Germs F R) {V W : Obj} {X : Factor} (m : ℕ)

theorem isAdditive_comp {B C : Type*} [AddCommGroup B] [AddCommGroup C] {l : W.var.Mod → B} (h : IsAdditive .univ l) (θ : B →+ C) : IsAdditive .univ (θ ∘ l) :=
  ⟨fun n => by simp [h.null n], fun f g o i e s => by simp [h.exact f g o i e s]⟩

theorem adams_mem (M : W.var.Mod) [Module.Finite W.var.A M] : adams^[m] (ord R) M ∈ supported R (W.var.supp M) := by
  suffices ∀ (N : W.var.Mod) [Module.Finite W.var.A N], Disjoint (W.var.supp M)ᶜ (W.var.supp N) → (supported R (W.var.supp M)).mkQ (adams^[m] (ord R) N) = 0 by
    simpa using this M disjoint_compl_left
  induction m with
  | zero => exact fun N _ d => (Submodule.Quotient.mk_eq_zero _).2 (SubvarietyCycleClass.ord_mem ⟨.of_finite, Set.disjoint_compl_left_iff_subset.1 d⟩)
  | succ m ih =>
    have a := isAdditive_adams (ClassSpace.isAdditive_ord (X := W.var) R) m
    let θ := (supported R (W.var.supp M)).mkQ.toAddMonoidHom
    rw [iterate_succ_apply']
    exact fun N _ d => (ext_bundle (isAdditive_comp (adams_spec a).1 θ) (adams_spec (isAdditive_comp a θ)).1
      (fun V b => by simp [(adams_spec a).2 V b, (adams_spec (isAdditive_comp a θ)).2 V b, square, -nsmul_eq_mul]) N).trans (adams_eq_zero (isAdditive_comp a θ) ih N d)

theorem along_adams (f : V ⟶ W) (M : W.var.Mod) [Module.Finite W.var.A M] : along f (adams^[m] (ord R) M) = Variety.altSum (adams^[m] (ord R)) (f.map.tor M) := by
  have a {W : Obj} := isAdditive_adams (ClassSpace.isAdditive_ord (X := W.var) R) m
  refine ext_bundle (L := (Variety.altSum _ <| f.map.tor ·)) (isAdditive_comp a (along f).toAddMonoidHom) ⟨fun {V} n => altSum_eq_zero fun i => a.null <| (Mod.null_iff _).2 <|
    Set.subset_eq_empty (RightExact.supp_tor _ V i) (by simp [n.supp_eq]), fun u v o i e s => RightExact.altSum_tor_add ⟨i, e, s⟩ a
      (f.map.finOn_tor (o.left ⟨u, v, i, e, s⟩) (projDimLE _)) (f.map.finOn_tor (o.right ⟨u, v, i, e, s⟩) (projDimLE _))⟩ (fun N b => ?_) M
  exact (along_bundle f m b).trans (altSum_eq_first (H := f.map.tor N) fun i => a.null ((Mod.null_iff _).2 (Set.univ_disjoint.1 (RightExact.acyclic_of_flatOn b.2 (Set.mapsTo_univ ..) i)))).symm

variable (R) in
def weight (x : W.var.Point) : ℝ := chi (adams^[m] (ord R) x.sheaf) / chi (ord R x.sheaf)

variable (R) in
def defect (t : ℝ) (M : W.var.Mod) : ℝ := chi (adams^[m] (ord R) M) - t * chi (ord R M)

theorem isAdditive_defect (t) : IsAdditive .univ (defect (W := W) R m t) :=
  have b := ClassSpace.isAdditive_ord (X := W.var) R; have a := isAdditive_adams b m
  ⟨fun n => by simp [defect, a.null n, b.null n], fun f g o i e s => by simp only [defect, a.exact f g o i e s, b.exact f g o i e s, map_add]; ring⟩

theorem defect_eq_zero {t} {M : W.var.Mod} (o : M.IsCoherentSupportedIn {x | IsMax x ∧ weight R m x = t}) : defect R m t M = 0 := by
  have a := isAdditive_defect (W := W) (R := R) m t
  refine a.mem ⟨o.1, le_top⟩ ⊥ fun x i g => ?_
  obtain ⟨max, rfl⟩ := o.2 i
  refine (sub_eq_zero.1 (a.twist_sub_mem (H := ⊥) (r := 0) (fun _ o => a.null ((Mod.null_iff _).2 (Set.subset_eq_empty o.2 (by simp [pointsOfDimLT]))))
    ⟨.of_finite, fun y l => by simpa [pointsOfDimLT, Point.dim_eq_zero] using max.mono (supp_quot_ring.le l)⟩ g)).trans (sub_eq_zero.2 (div_mul_cancel₀ _ ?_).symm)
  rw [ClassSpace.chi_ord .of_finite, Point.euler_sheaf max]; exact mod_cast (Point.degree_pos max).ne'

theorem weight_eq {c : W.var.Point} (min : IsMin c) {t} (h : ∀ x ≥ c, IsMax x → weight R m x = t) : t = (2 ^ m) ^ c.dim := by
  have flat : W.var.FlatOn .univ c.sheaf := flatOn_of_points fun y _ => (em (c ≤ y)).elim (fun l => (isoOn_mkQ.2 (Set.disjoint_singleton_left.2
    (notMem_supp_sub.2 fun _ => (Point.mem_isMin_iff min l).1))).flatOn_iff.1 flatOn_of_flat) fun l => flatOn_of_disjoint (Set.disjoint_singleton_left.2 (l <| supp_quot_ring.le ·))
  have b : W.var.Bundle c.sheaf := ⟨inferInstance, flat⟩
  have idem : IsIdempotentElem (ord R c.sheaf) := (ClassSpace.ord_mul_bundle .of_finite b).trans <| (eq_of_iso (ClassSpace.isAdditive_ord R) (Mod.quotTensor ..)).trans <| .symm <|
    ClassSpace.ord_of_isoOn (Mod.toQuot ..) (.of_bijective ⟨LinearMap.ker_eq_bot.1 ((Submodule.ker_mkQ _).trans (bot_unique (Submodule.smul_le.2 fun a m v _ => c.over.2 a m v))), Submodule.mkQ_surjective _⟩)
  obtain ⟨g, a⟩ := exists_ample (X := W.var)
  obtain ⟨P, d, pos, e⟩ := (Coherent.of_finite (X := W.var) (M := c.sheaf)).exists_polynomial_pos a (fun _ l => Point.dim_anti (supp_quot_ring.le l)) ⟨c, supp_quot_ring.ge (le_refl c), rfl⟩ 0
  let Q := (P.map (algebraMap ℚ ℝ)).comp (.C (2 ^ m) * .X) - t • P.map (algebraMap ℚ ℝ)
  have val (n : ℕ) : defect R m t ((W.var.O.twist (n • g)).tensor c.sheaf) = Q.eval (n : ℝ) := by
    have χ (n : ℕ) : chi (ClassSpace.twist (n • g) (ord R c.sheaf)) = (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) := by
      rw [ClassSpace.twist_ord, ClassSpace.chi_ord .of_finite, Mod.euler_twist]; rw [Polynomial.eval_natCast_map]; simpa using congrArg (Rat.cast (K := ℝ)) (e n)
    rw [(isAdditive_defect m t).of_isoOn_supp (on_univ _) (on_univ _) (Mod.tensorIsoOf (W.var.O.twist (n • g)) c.sheaf (c.sheaf.twist (n • g)) (TensorProduct.lid ..)
      fun _ _ _ p _ q => c.sheaf.smul_mem' p q (add_right_comm ..)).hom (.of_bijective (TensorProduct.lid ..).bijective), defect,
      IsLine.ord_adams (V := c.sheaf.twist _) ⟨b, fun x => ⟨1, x.ideal.one_notMem, Submodule.Quotient.mk (1 : W.var.A), Quotient.ind fun a => ⟨a, congrArg Submodule.Quotient.mk (mul_comm ..)⟩⟩⟩,
      ← ClassSpace.twist_ord, χ, ← one_mul (ord ..), ← ClassSpace.twist_mul, mul_pow, idem.pow_eq (by simp), ← (exp_logLine _).2, ← exp_nsmul (exp_logLine _).1, ← Nat.cast_smul_eq_nsmul ℝ,
      ← ClassSpace.logLine_nsmul, (exp_logLine _).2, ClassSpace.twist_mul, one_mul, smul_smul, χ]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_smul]; simp
  have z := congrFun (((isAdditive_defect (R := R) m t).tensor .of_finite flat).fwdDiff_twist (j := 1) (r := c.dim) (V := W.var.O) (fun V o => defect_eq_zero m
    ⟨o.1.tensor .of_finite, fun x i => have ⟨p, q⟩ := supp_tensor_subset i; have max := Point.dim_eq_zero.1 (Nat.lt_one_iff.1 (o.2 p)); ⟨max, h x (supp_quot_ring.le q) max⟩⟩)
    ⟨.of_finite, fun x _ => Nat.lt_one_add_iff.2 ((W.e.smooth.2.dim_le x).trans (W.e.smooth.2 c min).ge)⟩ g) 0
  have le : Q.natDegree ≤ c.dim := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n l => by simp [Q, -map_pow, P.coeff_eq_zero_of_natDegree_lt (d ▸ l)]
  have : Q.coeff c.dim = 0 := by_contra fun n => by
    have k := congrFun Q.fwdDiff_iter_degree_eq_factorial 0
    simp only [val, Polynomial.leadingCoeff, le.antisymm (Q.le_natDegree_of_ne_zero n), fwdDiff_iter_eq_sum_shift] at z k
    simpa [n, Nat.factorial_ne_zero] using k.symm.trans (.trans (by simp) z)
  simp [Q, -map_pow, sub_eq_zero, ← d] at this
  exact mul_right_cancel₀ (Rat.cast_ne_zero.2 pos.ne') (this.symm.trans (d ▸ mul_comm ..))

def constant (v : W.Pt) : V ⟶ W := { map := v.fromPoint.comp V.var.toPoint, moderate := ⟨0, fun _ _ => by rw [zero_smul]; erw [sub_zero]; exact .zero⟩ }

theorem comp_constant {U : Obj} (f : U ⟶ V) (v : W.Pt) : f ≫ constant v = constant v := Weil.Hom.ext (by ext : 2; exacts [f.map.alg.commutes _, map_zero f.map.deg])

theorem pt_constant (v : W.Pt) (p : V.var.Point) : (constant v).map.pt p = v.pt := v.isMax_pt.eq_of_ge <| W.var.le_of_forms fun s m =>
  (Map.mem_pt _ s.mem).2 (Set.mem_of_eq_of_mem ((congrArg (algebraMap ..) ((v.mem_pt s.mem).1 m)).trans (map_zero _)) p.ideal.zero_mem)

theorem pt_lift (f g : V ⟶ W) (p) : (fst W W).map.pt ((lift f g).map.pt p) = f.map.pt p ∧ (snd W W).map.pt ((lift f g).map.pt p) = g.map.pt p :=
  ⟨(Map.pt_comp ..).symm.trans congr(($(CartesianMonoidalCategory.lift_fst f g)).map.pt p), (Map.pt_comp ..).symm.trans congr(($(CartesianMonoidalCategory.lift_snd f g)).map.pt p)⟩

theorem pt_ident (p) : (𝟙 W : W ⟶ W).map.pt p = p := Map.pt_id p

variable (W) in
abbrev diagonal := (W ⊗ W).var.O.quot (lift (𝟙 W) (𝟙 W)).map.imageIdeal

theorem lead_diagonal : Lead γ X.d (ord R (diagonal (obj X))) (Λ.Δ (obj X).var γ) := (Germs.LimCl.one.push (lift (𝟙 (obj X)) (𝟙 _)).map).congr fun i => by
  rw [ClassSpace.push_immersion_one]; congr 2; simp [Blocks.volAt, Blocks.vol, Blocks.units]

theorem chi_along {κ : ClassSpace W.var R} {n} (f : V ⟶ W) (h : Lead γ n κ 0) (e : ∀ k, W.S.volAt k = k ^ n * V.S.volAt k) : chi (along f κ) = 0 :=
  (tendsto_nhds_unique (tendsto_const_nhds.congr fun i => by simp [e, (γ.pos i).ne', along]) (h.pull f.map).chi).trans (by simp)

set_option maxHeartbeats 400000 in
unseal CorrespondenceSpace.mult in
theorem lead_adams : Lead γ X.d (adams^[m] (ord R) (diagonal (obj X))) (((2 ^ m) ^ X.d : ℝ) • Λ.Δ (obj X).var γ) := by
  let δ := (lift (𝟙 (obj X)) (𝟙 _)).map
  let ι (v : (obj X).Pt) : obj X ⟶ obj X ⊗ obj X := lift (constant v) (𝟙 _)
  have supp : (obj X ⊗ obj X).var.supp (diagonal (obj X)) = .range δ.pt := supp_quot_ring.trans δ.range_pt_eq.symm
  have meet {v p c} (l : δ.pt c ≤ (ι v).map.pt p) : c ≤ v.pt := by simpa only [pt_lift, pt_ident, δ, ι, pt_constant] using (fst (obj X) (obj X)).map.pt_mono l
  have one (v) : chi (along (ι v) (ord R (diagonal (obj X)))) = 1 := by
    have eq := ((Weil.ordinary R).int_snd (X := obj X) ((Weil.ordinary R).pull (ι v) ((Weil.ordinary R).Δ _))).symm.trans
      (.trans (by simp [ι, comp_constant]) ((Weil.ordinary R).int_Δ (constant v) 1))
    have : Nontrivial ((Weil.ordinary R).A (obj X)) := ⟨ord R v.pt.sheaf, 0, fun e => by simpa [ClassSpace.chi_ord .of_finite, Point.euler_sheaf v.isMax_pt, (Point.degree_pos v.isMax_pt).ne'] using congrArg chi e⟩
    rw [← ClassSpace.push_immersion_one]
    exact (smul_left_injective ℝ (one_ne_zero (α := (Weil.ordinary R).A (obj X))) (eq.trans ((map_one _).trans (one_smul ℝ _).symm)) :)
  have val (v) : chi (along (ι v) (adams^[m] (ord R) (diagonal (obj X)))) = weight R m v.pt := by
    have fin := (ι v).map.finOn_tor (V := diagonal (obj X)) ⟨.of_finite, supp.le⟩ (projDimLE _)
    obtain ⟨N, z⟩ := eventually_atTop.1 fin.null
    have e (m) := (along_adams (R := R) m (ι v) (diagonal _)).trans (altSum_eq_sum fun n l => (isAdditive_adams (ClassSpace.isAdditive_ord R) m).null (z n l))
    rw [← mul_one (weight ..), ← one v, e, show along _ (ord ..) = _ from e 0, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_zsmul, map_zsmul, mul_smul_comm]
    refine congrArg _ (sub_eq_zero.1 (defect_eq_zero m ⟨(fin.each n).1, fun p i => ?_⟩))
    obtain ⟨c, e⟩ := (fin.each n).2 i
    obtain rfl : c = p := by simpa only [pt_lift, pt_ident, δ, ι] using congrArg (snd (obj X) (obj X)).map.pt e
    obtain rfl : c = v.pt := by simpa only [pt_lift, pt_ident, δ, ι, pt_constant] using congrArg (fst (obj X) (obj X)).map.pt e
    exact ⟨v.isMax_pt, rfl⟩
  have dim (c : (obj X).var.Point) : c.dim ≤ X.d ∧ (IsMin c → c.dim = X.d) := by simpa [Blocks.dim] using And.intro ((obj X).e.smooth.2.dim_le c) ((obj X).e.smooth.2 c)
  have all : supported R (.range δ.pt) ≤ .span ℝ (.range fun c : (obj X).var.Component => ord R (δ.pt c).sheaf) ⊔ Weil.below _ R X.d := SubvarietyCycleClass.supported_le fun M o => by
    obtain ⟨s, k, e⟩ := SubvarietyCycleClass.exists_cycle R (m := X.d) ⟨o.1, o.2.trans (Set.range_subset_iff.2 fun c => Nat.lt_succ_of_le ((δ.dim_pt_le c).trans (dim c).1))⟩
    refine Submodule.mem_sup.2 ⟨_, multiset_sum_mem _ (Multiset.forall_mem_map_iff.2 fun z i => ?_), _, e, add_sub_cancel ..⟩
    obtain ⟨c, rfl⟩ := o.2 ((k z).1 i).1
    exact Submodule.subset_span ⟨⟨c, isMin_iff_forall_not_lt.2 fun b l => (Point.dim_lt l).not_ge ((dim b).1.trans (((k _).1 i).2.ge.trans (δ.dim_pt_le c)))⟩, rfl⟩
  have this (m) : ∃ t : (obj X).var.Component → ℝ, adams^[m] (ord R) (diagonal (obj X)) - ∑ c, t c • ord R (δ.pt c).sheaf ∈ Weil.below _ R X.d :=
    have ⟨_, p, _, q, e⟩ := Submodule.mem_sup.1 (all (supp ▸ adams_mem m _)); ((Submodule.mem_span_range_iff_exists_fun ℝ).1 p).imp fun _ k => by rwa [k, ← e, add_sub_cancel_left]
  choose t low using this
  have near (m) (c : (obj X).var.Component) {v} (l : c.1 ≤ v.pt) : chi (along (ι v) (adams^[m] (ord R) (diagonal (obj X)))) = t m c * chi (along (ι v) (ord R (δ.pt c).sheaf)) := by
    have := chi_along γ (ι v) (SubvarietyCycleClass.lead_below γ (low m)) fun k => (Blocks.volAt_prod X.blocks X.blocks k).trans (by simp [Blocks.volAt, Blocks.vol, Blocks.units])
    simp only [map_sub, sub_eq_zero, map_sum, map_smul] at this
    refine this.trans (Fintype.sum_eq_single c fun b n => smul_eq_zero_of_right _ ((congrArg chi ?_).trans (map_zero _)))
    have := SubvarietyCycleClass.pull_mem (ι v).map (SubvarietyCycleClass.ord_mem (R := R) (V := (δ.pt b).sheaf) (S := .Ici (δ.pt b)) ⟨.of_finite, supp_quot_ring.le⟩)
    exact (Submodule.mem_bot ℝ).1 (SubvarietyCycleClass.supported_le (fun M o => (Submodule.mem_bot ℝ).2 ((ClassSpace.isAdditive_ord R).null ((Mod.null_iff M).2 (Set.eq_empty_of_forall_notMem fun p i =>
      n (Subtype.ext (Point.isMin_unique b.2 c.2 (meet (p := p) (o.2 i)) l)))))) this)
  have key (c : (obj X).var.Component) : t m c = (2 ^ m) ^ X.d * t 0 c := by
    have e {v : (obj X).Pt} (l : c.1 ≤ v.pt) : t m c = weight R m v.pt * t 0 c ∧ t 0 c ≠ 0 := by
      have := (near 0 c l).symm.trans (one v); exact ⟨by rw [← val, near m c l]; linear_combination -t m c * this, left_ne_zero_of_mul_eq_one this⟩
    obtain ⟨v, l, -⟩ := c.1.exists_coords_ne c.1.ideal.one_notMem
    rw [(e l).1, weight_eq (R := R) (W := obj X) m c.2 (t := weight R m v.pt) fun x k max => by
      obtain ⟨w, rfl⟩ := Point.exists_coords max; exact mul_right_cancel₀ (e l).2 ((e k).1.symm.trans (e l).1), (dim c).2 c.2]
  refine Lead.of_sub (((lead_diagonal γ).const_smul _).congr fun _ => smul_comm ..) ?_
  simpa [key, smul_sub, Finset.smul_sum, mul_smul] using sub_mem (low m) (Submodule.smul_mem _ ((2 ^ m) ^ X.d : ℝ) (low 0))

end Arakelov.Flag
