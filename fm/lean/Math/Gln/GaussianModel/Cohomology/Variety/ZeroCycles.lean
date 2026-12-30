import Gln.GaussianModel.Cohomology.Variety.SubschemeClass
import Gln.GaussianModel.Cohomology.Variety.Points
import Gln.GaussianModel.Cohomology.Variety.DiagonalSelfIntersection
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Chern

noncomputable section
namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety GaussianFoundations.Laurent Finset

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {V : X.Mod} {x y : X.Point} {n : ℕ} {g : X.G}

section
variable {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] {z : ClassSpace X R}

variable (X R) in
def zeroCycles : Submodule ℝ (ClassSpace X R) := .span ℝ ((fun y : X.Point => ord R y.sheaf) '' {y | IsMax y})

theorem zeroCycles_le {A : Submodule ℝ (ClassSpace X R)} (h : ∀ y : X.Point, IsMax y → ord R y.sheaf ∈ A) : zeroCycles X R ≤ A :=
  Submodule.span_le.2 (Set.forall_mem_image.2 h)

theorem ord_twist_point (m : IsMax y) (g : X.G) : ord R (y.sheaf.twist g) = ord R y.sheaf :=
  Jacobian.twist_point ((isAdditive_ord R).mono (Set.subset_univ _)) m g

theorem ord_mem_zeroCycles (o : V.IsCoherentSupportedIn (X.pointsOfDimLT 1)) : ord R V ∈ zeroCycles X R :=
  (isAdditive_ord R).mem (o.mono (Set.subset_univ _)) (zeroCycles X R).toAddSubgroup fun y s g =>
    have m := Point.dim_eq_zero.1 (Nat.lt_one_iff.1 (o.supp s))
    Submodule.subset_span ⟨y, m, (ord_twist_point m g).symm⟩

theorem twist_zeroCycle (h : z ∈ zeroCycles X R) (g : X.G) : twist g z = z :=
  zeroCycles_le (A := LinearMap.eqLocus (twist g : ClassSpace X R →L[ℝ] _).toLinearMap .id) (fun _ m => (twist_ord ..).trans (ord_twist_point m g)) h

theorem push_mem_zeroCycles (f : Map X Y) [f.Linear] [f.Affine] (h : z ∈ zeroCycles X R) : push f z ∈ zeroCycles Y R := by
  refine zeroCycles_le (A := (zeroCycles Y R).comap (push f : ClassSpace X R →L[ℝ] _).toLinearMap) (fun y m => ?_) h
  change push f (ord R y.sheaf) ∈ zeroCycles Y R
  rw [push_ord_of_le f Map.Affine.out y.over.on.coherent]
  refine ord_mem_zeroCycles ⟨f.coherent_of_bijOn y.over.on.coherent _ (f.bijOn_fromPush _), fun w s => ?_⟩
  have : f.pt y ≤ w := le_of_forms fun a i => Module.annihilator_le_of_mem_support s <| Module.mem_annihilator.2 <| (f.push y.sheaf).induction
    (fun _ _ hv => f.push_eq ((f.push y.sheaf).smul_mem a.mem hv) (zero_mem _) (by rw [map_smulₛₗ, map_zero, y.over.kills _ ((f.mem_pt a.mem).1 i)]))
    fun _ _ a b => by rw [smul_add, a, b, add_zero]
  exact (Point.dim_anti this).trans_lt (by simp [Point.dim_eq_zero.2 m])

theorem norm_point_le (m : IsMax y) : ‖ord R y.sheaf‖ ≤ X.width * (X.width * y.degree) := by
  have c := y.over.on.coherent
  have le (i g) : (y.sheaf.h i g : ℝ) ≤ y.degree := by
    cases i
    exacts [Nat.cast_le.2 (y.h_sheaf m g).le, by simp [Mod.h_eq_zero (y.H_sheaf m _ g)]]
  refine (norm_cl_le (E := y.sheaf.times R R) fun _ => Rep.fine_times R c fun i => y.H_sheaf m i _).trans ?_
  simpa [Rep.size, Rep.total, Rep.dimH_times _ c] using sum_le_sum (s := range X.width) fun a _ => sum_le_sum (s := range X.width) fun i _ => le i (a • X.pol)

theorem ord_point_eq {y' : X.Point} (l : x ≤ y) (l' : x ≤ y') (m : IsMax y) (m' : IsMax y') :
    (y.degree : ℝ)⁻¹ • ord R y.sheaf = (y'.degree : ℝ)⁻¹ • ord R y'.sheaf := (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ => by
  simpa [div_eq_inv_mul] using ((isAdditive_ord (X := X) R).map φ).slope_eq (C := ‖φ‖ * X.width * X.width)
    (fun _ m => by simpa [mul_assoc] using φ.le_opNorm_of_le (norm_point_le m)) l l' m m'

theorem chern_pow_top (l : X.dim ≤ n) (g : X.G) : (chern g : ClassSpace X R →L[ℝ] _) ^ n = (twist g - 1) ^ n := by
  rw [← neg_sub, neg_pow, ← neg_neg g, ← chern_pow_eq _ l, ← neg_pow, chern_neg]

theorem twist_sub_one_pow_succ (g : X.G) (n : ℕ) (z : ClassSpace X R) : ((twist g - 1) ^ (n + 1) : ClassSpace X R →L[ℝ] _) z =
    twist g (((twist g - 1) ^ n : ClassSpace X R →L[ℝ] _) z) - ((twist g - 1) ^ n : ClassSpace X R →L[ℝ] _) z := by rw [pow_succ']; rfl

theorem chern_pow_mem_zeroCycles (l : X.dim ≤ n) (g : X.G) (c : X.Coherent V) : (chern g ^ n : ClassSpace X R →L[ℝ] _) (ord R V) ∈ zeroCycles X R := by
  have o : V.IsCoherentSupportedIn (X.pointsOfDimLT (n + 1)) := ⟨c, fun x _ => Nat.lt_succ_of_le (x.dim_le.trans l)⟩
  rw [chern_pow_top l]
  clear l c
  induction n generalizing V with
  | zero => exact ord_mem_zeroCycles o
  | succ n ih =>
    rw [pow_succ]
    change ((twist g - 1) ^ n : ClassSpace X R →L[ℝ] _) (twist g (ord R V) - ord R V) ∈ zeroCycles X R
    rw [twist_ord]
    exact (isAdditive_ord R).twist_sub_mem
      (H := ((zeroCycles X R).comap ((twist g - 1) ^ n : ClassSpace X R →L[ℝ] _).toLinearMap).toAddSubgroup) (fun _ => ih) o g

theorem chi_chern_pow_pos (p : X.PureDim n) (hg : X.Ample g) (c : X.Component) : 0 < chi ((chern g ^ n : ClassSpace X R →L[ℝ] _) (ord R c.1.sheaf)) := by
  have o := c.1.over.on
  have e (n : ℕ) (a) : chi (twist a (((twist g - 1) ^ n : ClassSpace X R →L[ℝ] _) (ord R c.1.sheaf))) = ((List.replicate n g).foldr fwdDiff c.1.sheaf.euler a : ℤ) := by
    induction n generalizing a with
    | zero => simp [twist_ord, chi_ord (o.twist a).coherent]
    | succ n ih => rw [twist_sub_one_pow_succ, map_sub, map_sub, twist_twist, ih, ih, ← Int.cast_sub]; rfl
  replace e := e n 0
  rw [twist_zero] at e
  rw [chern_pow_top (dim_le_iff.2 p.dim_le), e, Int.cast_pos]
  exact o.coherent.fwdDiff_euler_pos _ (by simp [hg]) (by simp [p.dim_le]) ⟨c.1, by simp, by simp [p _ c.2]⟩ 0

variable [X.IsSmooth]

theorem pull_push_diagonal_one (p : X.PureDim n) :
    pull ((Map.id X).pair (.id X)) (push ((Map.id X).pair (.id X)) 1) = X.diagConormal.eulerClass (ord R) := by
  rw [push_immersion_one, pull_ord _ .of_finite, Map.altSum_tor_self _ p.isLocalCompleteIntersectionOf_diagonal (isAdditive_ord R)]

theorem diagonal_mem_zeroCycles [Infinite k] (p : X.PureDim n) : pull ((Map.id X).pair (.id X)) (push ((Map.id X).pair (.id X)) 1) ∈ zeroCycles X R := by
  rw [pull_push_diagonal_one p, ← Submodule.Quotient.mk_eq_zero]
  exact (map_altSum (zeroCycles X R).mkQ ((Filter.eventually_gt_atTop n).mono fun _ l => (isAdditive_ord R).null (p.bundle_diagConormal.null_wedge l))).trans <|
    p.bundle_diagConormal.eulerClass_eq_zero (dim_le_iff.2 p.dim_le) ((isAdditive_ord R).map (zeroCycles X R).mkQ)
      fun _ o => (Submodule.Quotient.mk_eq_zero _).2 (ord_mem_zeroCycles o)

end

variable {R : Type} [OpField R] [Algebra k R] [X.IsSmooth] {z : ClassSpace X R}

theorem ord_mul_of_disjoint (h : ∀ w, x ≤ w → ¬y ≤ w) : ord R x.sheaf * ord R y.sheaf = 0 := by
  rw [← push_cutMap_one, ← push_cutMap_one, ← push_pull_eq_mul, pull_push_of_disjoint, map_zero]
  exact fun a b e => h _ ((X.range_pt_cut x.ideal).le ⟨b, rfl⟩) ((X.range_pt_cut y.ideal).le ⟨a, e⟩)

variable (X R) in
theorem idempotents_components : CompleteOrthogonalIdempotents fun c : X.Component => ord R c.1.sheaf :=
  CompleteOrthogonalIdempotents.iff_ortho_complete.2
    ⟨fun c d n => ord_mul_of_disjoint fun _ a b => n (Subtype.ext (Point.isMin_unique c.2 d.2 a b)), (isAdditive_ord R).sum_components⟩

theorem exists_pointClass (c : X.Component) : ∃ p : ClassSpace X R, ∀ z ∈ zeroCycles X R, ord R c.1.sheaf * z = chi (ord R c.1.sheaf * z) • p := by
  obtain ⟨w, l, mw⟩ := c.1.exists_isMax
  refine ⟨(w.degree : ℝ)⁻¹ • ord R w.sheaf, fun z h => ?_⟩
  generalize e : (w.degree : ℝ)⁻¹ • ord R w.sheaf = p
  induction h using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [mul_add, map_add, add_smul, ← a, ← b]
  | smul _ _ _ a => rw [mul_smul_comm, map_smul, smul_assoc, ← a]
  | mem _ h =>
    obtain ⟨y, m : IsMax y, rfl⟩ := h
    have zero {x : X.Point} (n : ¬x ≤ y) : ord R x.sheaf * ord R y.sheaf = 0 := ord_mul_of_disjoint fun _ a b => n (a.trans (m b))
    by_cases le : c.1 ≤ y
    swap; · simp [zero le]
    have one := congr($((idempotents_components X R).complete) * ord R y.sheaf)
    rw [sum_mul, one_mul, Fintype.sum_eq_single c fun d n => zero fun h => n (Subtype.ext (Point.isMin_unique d.2 c.2 h le))] at one
    beta_reduce
    rw [one, chi_ord y.over.on.coherent, y.euler_sheaf m, ← e, ord_point_eq l le mw m, Int.cast_natCast, smul_inv_smul₀ (mod_cast (y.degree_pos m).ne')]

theorem zeroCycle_eq_sum (p : X.PureDim n) (hg : X.Ample g) (h : z ∈ zeroCycles X R) :
    ∃ a : X.Component → ℝ, z = ∑ c, a c • (chern g ^ n : ClassSpace X R →L[ℝ] _) (ord R c.1.sheaf) := by
  have H (c : X.Component) : ∃ a : ℝ, ord R c.1.sheaf * z = a • (chern g ^ n : ClassSpace X R →L[ℝ] _) (ord R c.1.sheaf) := by
    obtain ⟨q, H⟩ := exists_pointClass (R := R) c
    have mul (u : ClassSpace X R) : u * (chern g ^ n : ClassSpace X R →L[ℝ] _) 1 = (chern g ^ n : ClassSpace X R →L[ℝ] _) u := by
      rw [chern_pow_top (dim_le_iff.2 p.dim_le)]
      exact n.rec (mul_one u) fun n ih => by rw [twist_sub_one_pow_succ, twist_sub_one_pow_succ, mul_sub, mul_twist, ih]
    have e := H _ (chern_pow_mem_zeroCycles (V := X.O) (dim_le_iff.2 p.dim_le) g .of_finite)
    rw [ord_O, mul, ← inv_smul_eq_iff₀ (chi_chern_pow_pos p hg c).ne'] at e
    exact ⟨_, (H z h).trans ((congrArg _ e.symm).trans (smul_smul ..))⟩
  choose a e using H
  exact ⟨a, by simp only [← e, ← sum_mul, (idempotents_components X R).complete, one_mul]⟩

end GaussianCohomology.ClassSpace
