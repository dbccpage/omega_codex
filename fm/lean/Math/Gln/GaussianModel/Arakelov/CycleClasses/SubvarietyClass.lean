import Gln.GaussianModel.Varieties.WeilCohomology.MainTheorem

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.SubvarietyCycleClass
open CategoryTheory Filter Topology RamanujanBound Variety GaussianFoundations.Laurent GaussianCohomology ClassSpace GaussianVarieties GaussianVarieties.Weil
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {m : ℕ}

section
variable {X Y : Variety Qbar} [X.Projective] [Y.Projective] {S T : Set X.Point} {V : X.Mod} {κ : ClassSpace X R}

variable (R) in
def supported (S : Set X.Point) : Submodule ℝ (ClassSpace X R) := .span ℝ (ord R '' {V | V.IsCoherentSupportedIn S})

theorem ord_mem (o : V.IsCoherentSupportedIn S) : ord R V ∈ supported R S := Submodule.subset_span ⟨V, o, rfl⟩

theorem supported_le {A : Submodule ℝ (ClassSpace X R)} (h : ∀ V : X.Mod, V.IsCoherentSupportedIn S → ord R V ∈ A) : supported R S ≤ A := Submodule.span_le.2 (Set.forall_mem_image.2 h)

theorem altSum_mem {H : ℕ → X.Mod} (h : ∀ i, (H i).IsCoherentSupportedIn S) : Variety.altSum (ord R) H ∈ supported R S :=
  finsum_induction (· ∈ supported R S) (zero_mem _) (fun _ _ => add_mem) fun i => Submodule.smul_of_tower_mem _ _ (ord_mem (h i))

theorem push_mem (f : Map X Y) [f.Linear] (h : κ ∈ supported R S) : push f κ ∈ supported R (f.pt '' S) :=
  supported_le (A := (supported R _).comap (push f).toLinearMap) (fun V o => show push f (ord R V) ∈ supported R _ from push_ord (R := R) f o.1 ▸
    altSum_mem fun i => ⟨o.1.push_H f i, (o.1.supp_push_H f i).trans (Set.image_mono o.2)⟩) h

theorem pull_mem [X.IsSmooth] (f : Map Y X) [f.Linear] (h : κ ∈ supported R S) : ClassSpace.pull f κ ∈ supported R (f.pt ⁻¹' S) :=
  supported_le (A := (supported R _).comap (ClassSpace.pull f).toLinearMap) (fun V o => show ClassSpace.pull f (ord R V) ∈ supported R _ from pull_ord (R := R) f o.1 ▸
    altSum_mem fun i => ⟨f.coherent_tor o.1 i, (RightExact.supp_tor _ V i).trans (Set.preimage_mono o.2)⟩) h

variable (R) in
theorem exists_cycle (o : V.IsCoherentSupportedIn (X.pointsOfDimLT (m + 1))) :
    ∃ s : Multiset X.Point, (∀ z, z ∈ s ↔ z ∈ X.supp V ∧ z.dim = m) ∧ ord R V - (s.map (ord R ·.sheaf)).sum ∈ below X R m := by
  obtain ⟨N, _, f, iso⟩ := o.1.exists_finite
  rw [← (isAdditive_ord R).of_isoOn (.of_finite (Set.subset_univ _)) f iso, ← iso.supp_eq]
  refine N.devissage (P := fun V => ∃ s : Multiset X.Point, (∀ z, z ∈ s ↔ z ∈ X.supp V ∧ z.dim = m) ∧ ord R V - (s.map (ord R ·.sheaf)).sum ∈ below X R m)
    (fun N _ n => ⟨0, by simp [N.null_iff.1 n, (isAdditive_ord R).null n]⟩) (fun x mem g => ?_) fun K N Q _ _ _ f g i s e ⟨a, ha, p⟩ ⟨b, hb, q⟩ => ⟨a + b, ?_, ?_⟩
  · have supp : X.supp (x.sheaf.twist g) = .Ici x := supp_quot_ring
    have le {z} (h : x ≤ z) : z.dim ≤ x.dim := h.eq_or_lt.elim (· ▸ le_rfl) (Point.dim_lt · |>.le)
    obtain l | rfl := Nat.lt_succ_iff_lt_or_eq.1 (o.2 (iso.supp_eq.le mem))
    · exact ⟨0, fun z => iff_of_false (by simp) fun h => ((le (supp.le h.1)).trans_lt l).ne h.2,
        by simpa using! ord_mem (R := R) (S := X.pointsOfDimLT m) ((x.over.on.twist g).mono fun _ h => (le h).trans_lt l)⟩
    refine ⟨{x}, fun z => Multiset.mem_singleton.trans ⟨fun e => ⟨supp.ge e.ge, e ▸ rfl⟩, fun h => (eq_of_le_of_not_lt (supp.le h.1) fun l => (Point.dim_lt l).ne h.2).symm⟩, ?_⟩
    simpa using (isAdditive_ord R).twist_sub_mem (H := (below X R x.dim).toAddSubgroup) (fun _ => ord_mem) (x.over.on.mono fun _ h => Nat.lt_succ_of_le (le h)) g
  · simp [ha, hb, supp_of_exact (X := X) (f := f.hom) (g := g.hom) e i s, or_and_right]
  · convert add_mem p q using 1
    rw [(isAdditive_ord R).exact f g (.of_finite (Set.subset_univ _)) i e s]; simp; abel

variable (R) in
theorem exists_divisor {z : X.Point} {s : X.Form} (n : s.val ∉ z.ideal) : ∃ N : X.Mod, N.IsCoherentSupportedIn (X.pointsOfDimLT z.dim) ∧ ord R N = ord R z.sheaf - ord R (z.sheaf.twist (-s.deg)) := by
  refine ⟨Jacobian.divisor z s, Jacobian.on_quot fun y h => ?_, Jacobian.divisor_eq ((isAdditive_ord R).mono (Set.subset_univ _)) n⟩
  rw [mem_zeros, sup_le_iff, Ideal.span_singleton_le_iff_mem] at h
  exact Point.dim_lt (lt_of_le_of_ne (show z ≤ y from h.2) fun e => n (e ▸ h.1))

theorem exists_push (f : Map X Y) [f.Linear] (z : X.Point) (e : (f.pt z).dim = z.dim) :
    ∃ r > (0 : ℕ), push f (ord R z.sheaf) - r • ord R (f.pt z).sheaf ∈ below Y R z.dim := by
  have c := z.over.on.1
  have on (i) : (f.push (z.sheaf.H i)).IsCoherentSupportedIn {x | f.pt z = x ∨ x.dim < z.dim} := ⟨c.push_H f i, (c.supp_push_H f i).trans <|
    Set.forall_mem_image.2 fun x l => (show f.pt z ≤ f.pt x from f.pt_mono (z.over.on.2 l)).eq_or_lt.imp_right (e ▸ Point.dim_lt ·)⟩
  obtain ⟨s, mem, low⟩ := exists_cycle R (m := z.dim) ((on 0).mono fun x h => Nat.lt_succ_of_le (h.elim (· ▸ e.le) le_of_lt))
  have eq := Multiset.eq_replicate_of_mem fun x h => (((on 0).2 ((mem x).1 h).1).resolve_right ((mem x).1 h).2.not_lt).symm
  refine ⟨s.card, Multiset.card_pos_iff_exists_mem.2 ⟨_, (mem _).2 ⟨?_, e⟩⟩, ?_⟩
  · refine by_contra fun n => ?_
    obtain ⟨s, n, e⟩ := (Mod.notMem_supp _).1 n (f.toPush (z.sheaf.H 0) 0 ⟨_, z.sheaf.toH.map_mem ⟨1, f.deg.map_zero ▸ X.one_mem, rfl⟩⟩)
    replace e := congrArg (f.fromPush _) e
    rw [map_smulₛₗ, f.fromPush_toPush, LinearMap.map_zero, ← map_smul] at e
    obtain ⟨t, irr, nt⟩ := z.exists_form
    obtain ⟨k, e⟩ := toH_eq_zero.1 e _ irr
    simpa [z.isPrime.mul_mem_iff_mem_or_mem, mt (z.isPrime.mem_of_pow_mem k) nt, mt (f.mem_pt s.mem).2 n] using (Submodule.Quotient.mk_eq_zero _).1 e
  rw [eq, Multiset.map_replicate, Multiset.sum_replicate] at low
  rw [← sub_add_sub_cancel, push_ord f c]
  refine add_mem ?_ low
  rw [Variety.altSum, finsum_eq_sum_of_support_subset (s := .range (z.dim + 1)), Finset.sum_range_succ', pow_zero, one_smul, add_sub_cancel_right]
  · refine sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (ord_mem ⟨(on _).1, fun x h => ((on _).2 h).resolve_left ?_⟩)
    rintro rfl
    exact c.notMem_supp_push_of_dim f (fun y l _ => by have := Point.dim_anti (z.over.on.2 l); omega) h
  refine fun i n => Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun l => n (smul_eq_zero_of_right _ ((isAdditive_ord R).null ((Mod.null_iff _).2 ?_)))))
  exact Set.eq_empty_of_forall_notMem fun x => c.notMem_supp_push_of_dim f fun y l _ => by have := Point.dim_anti (z.over.on.2 l); omega
end

variable [IsHard (lin R)] [AlgClosed R] (γ : Germs F R) {V W : Obj} {κ κ' : ClassSpace W.var R} {a : Λ W.var γ}

abbrev Lead (m : ℕ) (κ : ClassSpace W.var R) := γ.LimCl fun i => (W.S.volAt (γ.n i) / γ.n i ^ m) • κ

theorem exists_lead (z : W.var.Point) : ∃ a, Lead γ z.dim (ord R z.sheaf) a := ⟨_, (γ.boundedCl_ord z.over.on.1 fun _ h => Point.dim_anti (z.over.on.2 h)).lim⟩

def cycle (z : W.var.Point) : Λ W.var γ := (exists_lead γ z).choose

theorem lead_cycle (z : W.var.Point) : Lead γ z.dim (ord R z.sheaf) (cycle γ z) := (exists_lead γ z).choose_spec

theorem tendsto_inv : Tendsto (fun i => (γ.n i : ℝ)⁻¹) γ.filter (𝓝 0) := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp γ.tendsto

theorem lead_below (h : κ ∈ below W.var R m) : Lead γ m κ 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨V, o, rfl⟩ := h
    obtain _ | m := m
    · simpa [Lead, (isAdditive_ord R).null (o.mono fun _ => Nat.not_lt_zero _).null] using Germs.LimCl.zero
    simpa [Lead, smul_smul, pow_succ, ← div_div, inv_mul_eq_div] using (γ.boundedCl_ord o.1 fun _ h => Nat.le_of_lt_succ (o.2 h)).lim.smul (tendsto_inv γ)
  | zero => simpa [Lead] using Germs.LimCl.zero
  | add _ _ _ _ a b => simpa [Lead] using a.add b
  | smul c _ _ a => simpa [Lead, smul_comm c] using a.smul (tendsto_const_nhds (x := c))

variable {γ} in
theorem Lead.of_sub (h : Lead γ m κ a) (l : κ' - κ ∈ below W.var R m) : Lead γ m κ' a := by simpa [Lead, smul_sub] using h.add (lead_below γ l)

theorem exists_lead_ord {N : W.var.Mod} (o : N.IsCoherentSupportedIn (W.var.pointsOfDimLT (m + 1))) :
    ∃ a ∈ AddSubmonoid.closure (cycle γ '' {z ∈ W.var.supp N | z.dim = m}), Lead γ m (ord R N) a := by
  obtain ⟨s, mem, low⟩ := exists_cycle R o
  refine ⟨(s.map (cycle γ)).sum, multiset_sum_mem _ (Multiset.forall_mem_map_iff.2 fun z h => AddSubmonoid.subset_closure ⟨z, (mem z).1 h, rfl⟩), .of_sub ?_ low⟩
  simp only [Lead, Germs.LimCl, Multiset.smul_sum, map_multiset_sum, Multiset.map_map]
  exact tendsto_multiset_sum _ fun z h => ((mem z).1 h).2 ▸ lead_cycle γ z

theorem push_cycle (f : V ⟶ W) (z) : ∃ r : ℕ, (0 < r ↔ (f.map.pt z).dim = z.dim) ∧ Λ.push f.map (cycle γ z) = r • cycle γ (f.map.pt z) := by
  have {a} (h : Lead γ z.dim (push f.map (ord R z.sheaf)) a) : Λ.push f.map (cycle γ z) = a :=
    ((lead_cycle γ z).push f.map).unique h fun i => by rw [map_smul, smul_smul, div_mul_div_cancel₀ (γ.volAt_ne _ _)]
  obtain l | e := (f.map.dim_pt_le z).lt_or_eq
  · refine ⟨0, by omega, (this (lead_below γ ?_)).trans (zero_smul ..).symm⟩
    exact supported_le (fun _ o => ord_mem (o.mono (Set.forall_mem_image.2 fun _ h => (Point.dim_anti (f.map.pt_mono h)).trans_lt l))) (push_mem f.map (ord_mem z.over.on))
  obtain ⟨r, p, low⟩ := exists_push (R := R) f.map z e
  refine ⟨r, iff_of_true p e, this (.of_sub ?_ low)⟩
  simpa only [Lead, e, Nat.cast_smul_eq_nsmul, smul_comm r] using (lead_cycle γ (f.map.pt z)).smul (tendsto_const_nhds (x := (r : ℝ)))

theorem mul_ω {X : Factor} (g : W ⟶ obj X) {z : W.var.Point} (e : z.dim = m + 1) :
    cycle γ z * Λ.pull g.map (ω γ X) ∈ AddSubmonoid.closure (cycle γ '' {x : W.var.Point | x.dim = m}) := by
  obtain ⟨v, l, -⟩ := z.exists_coords_ne z.ideal.one_notMem
  obtain ⟨j, n⟩ := exists_value g v
  let s : W.var.Form := ⟨_, _, form_mem g j⟩
  replace n : s.val ∉ z.ideal := fun h => n ((v.mem_pt s.mem).1 (l h))
  obtain ⟨N, o, eq⟩ := exists_divisor R n
  rw [e] at o
  obtain ⟨a, mem, lim⟩ := exists_lead_ord γ o
  refine Set.mem_of_eq_of_mem ?_ (AddSubmonoid.closure_mono (Set.image_mono fun _ => And.right) mem)
  have one := (lim_ω γ X).pull g.map
  simp only [map_smul, pull_logLine, show g.map.deg (degree (𝟙 _)) = degree g from rfl] at one
  have zero : γ.LimCl (fun _ => -logLine (degree g)) (0 : Λ W.var γ) := by simpa [smul_smul, (γ.pos _).ne'] using one.smul (tendsto_inv γ).neg
  have unit : γ.LimCl (fun _ => ∑ j ∈ .range (W.var.dim + 1), ((j + 1).factorial : ℝ)⁻¹ • (-logLine (degree g)) ^ j) (1 : Λ W.var γ) := by
    convert tendsto_finsetSum (.range (W.var.dim + 1)) fun j _ => (zero.pow j).smul (tendsto_const_nhds (x := ((j + 1).factorial : ℝ)⁻¹)) using 0
    simp [Germs.LimCl, Finset.sum_range_succ']
  refine (mul_one _).symm.trans ((((lead_cycle γ z).mul one).mul unit).unique lim fun i => ?_)
  rw [smul_mul_smul_comm, smul_mul_assoc, e, pow_succ, ← div_div, div_mul_cancel₀ _ (mod_cast (γ.pos i).ne'), eq, ← twist_ord,
    twist_eq_sum (n := W.var.dim + 1 + 1) _ (by omega), Finset.sum_range_succ' _ (_ + 1)]
  congr 1
  have neg : logLine (-s.deg) = -(logLine (degree g) : ClassSpace W.var R) := by simp [logLine, s]
  simp only [add_apply, sum_apply, smul_apply, chern_pow_eq_mul, neg]
  rw [Finset.mul_sum]; simp [pow_succ, mul_comm, mul_left_comm, mul_assoc]

end Arakelov.SubvarietyCycleClass
