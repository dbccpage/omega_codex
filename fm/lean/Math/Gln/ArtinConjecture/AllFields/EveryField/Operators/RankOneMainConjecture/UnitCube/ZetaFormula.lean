import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.UnitCube.Unfolding
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FlagsOfPairs
noncomputable section
open scoped Classical Pointwise
open Filter Topology NumberField
namespace ArtinAllFields.EF.R1Cube
open Matrix Ch ArtinAllFields.Cx Lc ArtinAllFields.Zeta ArtinAllFields.Zeta.RankOneMeasure
open Kron (IsTest IsDist kuhn)
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)} {χ : Kˣ →* R} {c : Ker 1 1 K R}
  {la : (Af K)ˣ → R}

variable (c) in
def ee (t : List (FibreVertex₂ K 1)) (U : Set (Af K)) : R := c (t.map fun v => pairUp (v, default)) {y | y 0 0 ∈ U}

variable (X S c la) in
def zOne : R := X.zetaCo S (cong p K 1) (cong p K 1) stdTest c la
  (fun s (f : GA K 1 → R) => if s.length = 1 then ∑ᶠ x : GA K 1 ⧸ latOne p S, f x.out else 0) [default] fun a => if a ∈ latOne p S then 1 else 0

variable (n X S χ c la) in
structure IsLevelInvariantZeta : Prop extends EF.Op.IsZeta X S χ c la where
  cong : lvl n S ≤ ideleCongruenceSubgroup₂ p K
  inv : ∀ x, ∀ u ∈ lvl n S, weight X la (x * u) = weight X la x

theorem eventually_dp (h : EF.Op.IsZeta X S χ c la) : ∀ᶠ n in atTop, IsLevelInvariantZeta n X S χ c la := by
  filter_upwards [eventually_inv' X h.lev.finite h.cls, eventually_deep (la := fun _ => 1) X h.lev h.nil ⟨.const _, fun _ _ => rfl, fun _ _ _ => rfl⟩] with n a b
  exact ⟨h, b.cong, fun x u m => congrArg₂ (· * ·) (by rw [map_mul, a _ (cl_mem m _)]) (by simpa only [weight, one_mul] using b.inv x u m)⟩

theorem IsLevelInvariantZeta.dist (h : IsLevelInvariantZeta n X S χ c la) (t) : IsDist (nz S) (ee c t) := fun _ _ a b k => h.ker.dist _ trivial _ _ (test_entry a) (test_entry b) (k.preimage _)

theorem IsLevelInvariantZeta.isLab (h : IsLevelInvariantZeta n X S χ c la) : IsCocompactLabelling X.latAct X.good (translationAction₂ (toIdeleQuotient X (lvl n S))) fun g => lat (ideleCongruenceSubgroup₂ p K) g.out :=
  isCocompactLabelling_ray h.lev.finite h.cong ideleCongruenceSubgroup_le_lvl <| (lat_good (x := 1)).1 (by simpa [lat, ideleCongruenceSubgroup₂] using X.coset_good (N := 1) isOpen_cong le_rfl 1)

theorem IsLevelInvariantZeta.isCoc (h : IsLevelInvariantZeta n X S χ c la) (bd : ∀ t U, (fib K 1 1).bd t → IsTest (nz S) U → ee c t U = 0) :
    IsCoc (fib K 1 1) (translationAction₂ (toIdeleQuotient X (lvl n S))) fun g t => weight X la g.out * ee c t (g.out • ball n S ∅) := by
  refine isCoc_ball (χ := (Units.coeHom R).comp ((eps p X.P R).comp princ) * χ.comp invMonoidHom) (fun x => ?_) subset_rfl h.inv fun γ x => ?_
  · have t := test_nz (n := n) h.lev.finite x
    generalize x • ball n S ∅ = U at t
    refine ⟨congrFun h.ker.nil _, fun _ b => bd _ _ b t, fun γ s => ?_, fun s => (ArtinSoluble.Z.K.cob_map _ (c · _) s).symm.trans (h.ker.closed _ _ trivial (test_entry t))⟩
    refine Eq.trans (congrArg₂ (· * ·) ?_ (congrArg₂ c ?_ ?_)) (h.ker.sym _ ⟨(γ, 1), rfl⟩ _ _ trivial (test_entry t))
    · simp [Side.orientationGenerator, X.cls_emb]
    · rw [List.map_map, List.map_map]
      exact List.map_congr_left fun v _ => Eq.trans (by simp) (Tr.pairUp_act (γ, 1) v default)
    · have e (y : Mat K 1 1) : entry K (X.mvMat (γ, 1) y) = io X.P γ • y 0 0 := by
        change X.mvMat (γ, 1) y 0 0 = _
        rw [Side.mvMat, ← scalar_det₂ (X.emb γ)⁻¹, map_inv, det_emb, inv_inv, map_one, Units.val_one, Matrix.one_mul]
        simp [Matrix.mul_apply, Units.smul_def, mul_comm]
      exact Set.ext fun y => ⟨fun ⟨z, a, b⟩ => ⟨fun _ _ => z, a, (entry K).injective ((e _).trans b)⟩, fun ⟨z, a, b⟩ => ⟨_, a, b ▸ (e z).symm⟩⟩
  have e (x) : eps p X.P R (cl X.P x) = eps p X.P R x := eps_congr (by simp +contextual)
  simp [weight, io, mul_comm (princ _), h.cls.princ, e]; ring

theorem IsLevelInvariantZeta.zOne_eq (h : IsLevelInvariantZeta n X S χ c la) :
    zOne X S c la = tp n X S fun g t => weight X la g.out * ee c t (g.out • ball n S ∅) := by
  simp only [zOne, Side.zetaCo, Side.transfer, Fib.pull, List.length_singleton, Finset.sum_range_one, zero_add, Nat.sub_self, mul_zero, pow_zero,
    one_smul, List.drop_zero, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, ez_singleton_eq_ite, Prod.map_id, List.map_id]
  refine congrArg _ (funext fun t => ?_)
  have fin := h.isLab.finite (isFam_fund_rank_one X) t
  have key (r : List (FibreVertex₂ K 1)) : ∑ᶠ b : GA K 1 ⧸ latOne p S, push c (r.map (·, default))
      (fun z => X.fund 1 1 [X.zetaLattice S (Cx.cong p K 1) default z] t •
        X.zetaKernel S (Cx.cong p K 1) stdTest la (fun a => if a ∈ latOne p S then (1 : R) else 0) z) b.out =
      ∑ g ∈ fin.toFinset, X.fund 1 1 [lat (ideleCongruenceSubgroup₂ p K) g.out] t • (weight X la g.out * ee c r (g.out • ball n S ∅)) := by
    have e (x : (Af K)ˣ) (b : GA K 1 ⧸ latOne p S) : IsSUnit S (x / b.out.det⁻¹) ↔ b = ((scale₃ x)⁻¹ : GA K 1) := by
      conv_rhs => rw [← QuotientGroup.out_eq' b, eq_comm, QuotientGroup.eq]
      simp [← mem_latOne h.lev]
    have I (b : (Af K)ˣ) := And.right <| integ_spread' (a := b) (n := n) (F := fun x => X.fund 1 1 [lat (ideleCongruenceSubgroup₂ p K) x] t • weight X la x)
      (h.dist r) h.lev.finite
      (fun x u m => by simp only [h.inv x u m, (lat_eq (O := ideleCongruenceSubgroup₂ p K) (x := x * u) (a := x)).2 (by simpa using h.cong m)])
      fin.toFinset (by simp +contextual)
    have J (φ : Af K → R) : (integ (c (r.map fun v => pairUp (v, default))) fun y => φ (y 0 0)) = integ (ee c r) φ := rfl
    simp only [← J] at I
    simp only [push, zker_latOne_indicator_eq_spread h.lev h.cls fun a => X.fund 1 1 [a] t, List.map_map, Function.comp_def, I]
    · simp only [e]
      rw [finsum_sum_comm _ _ fun g _ => (Set.finite_singleton (((scale₃ g.out)⁻¹ : GA K 1) : _ ⧸ latOne p S)).subset fun b n => (ite_ne_right_iff.1 n).1]
      exact Finset.sum_congr rfl fun g _ => by rw [finsum_eq_single _ _ fun _ n => if_neg n, if_pos rfl, smul_mul_assoc]
  rw [finsum_eq_sum_of_support_subset_of_finite _ (fun y n => left_ne_zero_of_smul n) fin]
  simp only [cup, ← List.map_drop, key]
  obtain e | ⟨g, m⟩ := fin.toFinset.eq_empty_or_nonempty
  · simp only [e, Finset.sum_empty, ite_self]
  · have l := h.isLab.length (isFam_fund_rank_one X) (fin.mem_toFinset.1 m)
    simp [l, List.ne_nil_of_length_eq_add_one l]

theorem isSch_indicator_shell_weight (h : EF.Op.IsZeta X S χ c la) (a) : IsSch (nz S) ((shell S a).indicator fun y => weight X la (glue S a y)) :=
  (eventually_dp h).exists.elim fun _ h => (integ_shell' (h.dist []) h.lev.finite h.inv a).1

theorem zOne_formula (X : Side p K) : ∃ u : ℤˣ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (S χ) (c : Ker 1 1 K R) la, EF.Op.IsZeta X S χ c la →
    (∀ t U, (fib K 1 1).bd t → IsTest (nz S) U → ee c t U = 0) → ∀ (ι : Type) [Fintype ι] (a : ι → (Af K)ˣ),
    (∀ x, ∃! i, ∃ γ, IsSUnit ∅ (x * princ γ / a i)) → (∀ i, part S (a i) = 1) → Units.torsionOrder K * zOne X S c la =
      (u : ℤ) * ∑ i, kuhn (fun t => integ (ee c t) ((shell S (a i)).indicator fun y => weight X la (glue S (a i) y))) (corner K) := by
  refine (top_classes X).imp fun u hu R _ _ S χ c la h bd ι _ a ha one => ?_
  obtain ⟨n, h⟩ := (eventually_dp h).exists
  rw [h.zOne_eq, ← nsmul_eq_mul, tp, hu R S h.lev.finite n _ _ h.isLab (h.isCoc bd) ι (fun i => a i), zsmul_eq_mul]
  · simp only [fun t a => (integ_shell' (h.dist t) h.lev.finite h.inv a).2, kuhn, Finset.smul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  · refine QuotientGroup.mk_surjective.forall.2 fun x => (existsUnique_congr fun i => ?_).1 (ha (cl X.P x)⁻¹)
    refine (exists_congr fun γ => ?_).trans scl_surjective.exists.symm
    have (y : (Af K)ˣ) : IsSUnit ∅ (cl X.P y) ↔ y ∈ lvl 0 ∅ :=
      ⟨fun h => by simpa using cl_mem (n := 0) (S := ∅) (x := cl X.P y) (fun v => ⟨h v (by simp), by simp⟩) X.P, fun h v _ => (cl_mem h _ v).1⟩
    have e : cl X.P (a i) = (a i)⁻¹ := idele_ext fun v => by
      by_cases m : v ∈ X.P
      · simp [show evU v (a i) = 1 by simpa [side_sub X h.lev m] using congrArg (evU v) (one i)]
      · simp [m]
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, ← QuotientGroup.mk_div, eq_comm, QuotientGroup.eq, ← this]
    simp [io, e, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]

end ArtinAllFields.EF.R1Cube
