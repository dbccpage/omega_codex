import Gln.GaussianModel.ArthurParameters.Chow.FrobeniusSpecialisation
import Gln.GaussianModel.ArthurParameters.Trace.Limit.PureClasses

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Limit.Pure
open RamanujanBound Variety Cut Chow Set
open Special.Leads (like_pull like_quot flat_frobenius)
variable {k : Type} [Field k] [IsAlgClosed k] {X : Variety k} [X.Projective] {Γ H : Type} [Group Γ] {C : X.Covering Γ} [C.Smooth] {T : Cone k}
  [AddCommGroup H] [Module ℂ H] {ρ : Representation ℂ Γ H} {c : X.Point → H} (p : ℕ) [Fact p.Prime] [CharP k p] {V : X.Mod} {x y : X.Point}

theorem minimal_of_mult {I : Ideal X.A} (ne : y.mult (X.A ⧸ I) ≠ 0) : Minimal (· ∈ X.zeros I) y := by
  refine ⟨supp_quot_ring.le (by_contra fun n => ne (Point.mult_of_notMem n)), fun x m l a h => by_contra fun n => ?_⟩
  have d : Disjoint (y.ideal.primeCompl : Set X.A) x.ideal := disjoint_compl_left_iff_subset.2 l
  have := IsLocalization.isPrime_of_isPrime_disjoint _ y.Ring x.ideal x.isPrime d
  rw [Point.mult, Point.length_quot, Ne, ENat.toNat_eq_zero, not_or] at ne
  have := (isFiniteLength_iff_isNoetherian_isArtinian.1 (Module.length_ne_top_iff.1 ne.2)).2
  have := isArtinian_of_surjective _ _ (Submodule.factor_surjective (Ideal.map_mono (f := algebraMap X.A y.Ring) m))
  have : IsArtinianRing (y.Ring ⧸ x.ideal.map (algebraMap X.A y.Ring)) := isArtinian_of_tower y.Ring this
  have := IsLocalRing.eq_maximalIdeal (Ideal.Quotient.maximal_of_isField (x.ideal.map (algebraMap X.A y.Ring)) (IsArtinianRing.isField_of_isDomain _))
  obtain ⟨t, no, m⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff y.ideal.primeCompl y.Ring x.ideal a).1
    (this.ge ((IsLocalization.AtPrime.to_map_mem_maximal_iff y.Ring y.ideal a).2 h))
  exact x.isPrime.mul_notMem (mt (@l t) no) n m

def part (N d : ℕ) : Polynomial ℂ := Lagrange.basis (.range (N + 1)) (fun j : ℕ => (p ^ j : ℂ)) (N - d)

theorem aeval_of (o : V.IsCoherentSupportedIn (C.dom ρ c)) (P : Polynomial ℂ) :
    P.aeval (C.frobenius (p := p)).pull (C.of ρ c V) = ∑ n ∈ P.support, P.coeff n • C.of ρ c ((X.frobenius p n).pull V) := by
  have sub (n) : ((X.frobenius p n).pull V).IsCoherentSupportedIn (C.dom ρ c) := ⟨o.1.pull _, fun x m => o.2 (by simpa using (X.frobenius p n).supp_pull_subset V m)⟩
  refine (Polynomial.aeval_endomorphism ..).trans (Finset.sum_congr rfl fun n h => congrArg (P.coeff n • ·) ?_)
  clear h
  induction n with
  | zero => rw [X.frobenius_zero p]; exact (Mod.Like.of_iso (Map.pullId V)).symm.apply_eq (C.isAdditive_of ρ c) o
  | succ n ih =>
    have flat : (C.frobenius (p := p)).toMap.FlatOn C.Z := flat_frobenius p (Covering.Smooth.out (C := C)) 1
    have a := RightExact.acyclic_of_injOn (T := (C.frobenius (p := p)).toMap.rightExact) (U := C.Z) flat ((X.frobenius p n).pull V)
    rw [pow_succ', Module.End.mul_apply, ih, Stack.pull_of_acyclic (C.frobenius (p := p)) (sub n) a,
      show c ∘ (C.frobenius (p := p)).pt = c from funext fun x => congrArg c (X.frobenius_pt p 1 x)]
    exact ((Mod.Like.of_iso ((X.frobenius p n).pullComp V _ (X.frobenius_add p n 1).symm)).apply_eq (C.isAdditive_of ρ c) (sub _)).symm

theorem cyc_eq (m : x ∈ C.dom ρ c) : C.cyc ρ x (c x) = (part p X.dim x.dim).aeval (C.frobenius (p := p)).pull (C.of ρ c x.sheaf) := by rw [Covering.of_sheaf m]; rfl

variable [X.Integral]

theorem part_eq_zero {d} (le : d ≤ X.dim) (lt : x.dim < d) (m : H) : (part p X.dim d).aeval (C.frobenius (p := p)).pull (C.gen ρ x m) = 0 := by
  have key (y : X.Point) (lt : y.dim < d) (m) : (part p X.dim d).aeval (C.frobenius (p := p)).pull (C.cyc ρ y m) = 0 := by
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (Covering.mem_codim.1 (Covering.cyc_mem_codim (j := X.dim - y.dim) (by omega) m)), part,
      Lagrange.eval_basis_of_ne (v := fun j : ℕ => (p ^ j : ℂ)) (by omega) (by simp), zero_smul]
  simpa [key x lt] using Covering.below_le_of_cyc (H := LinearMap.ker ((part p X.dim d).aeval (C.frobenius (p := p)).pull))
    (fun y _ l => key y (l.trans lt)) (Covering.gen_sub_cyc (C := C) (ρ := ρ) x m)

local instance smooth_whole : (whole T).Smooth := ⟨fun x _ => T.smooth x (by simp)⟩

theorem mem_whole (y) : y ∈ (whole T).dom (.trivial ℂ Unit ℂ) 1 := ⟨show y ∈ T.B.zeros ⊥ by simp, fun _ _ => rfl⟩
theorem on_whole {V : T.B.Mod} (c : T.B.Coherent V) : V.IsCoherentSupportedIn ((whole T).dom (.trivial ℂ Unit ℂ) 1) := ⟨c, fun y _ => mem_whole y⟩

variable [IsDomain X.A] (ψ : Chart X T)

open Classical in
theorem special_apply (x y) : special ψ x y = if T.unitForm.val ∉ y.ideal ∧ y.dim = x.dim then (y.mult (T.B.A ⧸ ψ.initial x) : ℂ) else 0 :=
  finsum_single_apply ((finite_minimal (isClosed_zeros (ψ.initial x))).subset fun _ h => minimal_of_mult (Nat.cast_ne_zero.1 h.2)) y

theorem against_special {y} (core : y ∈ T.B.zeros T.core) (dim : ∀ z : T.B.Point, T.unitForm.val ∉ z.ideal → ψ.initial x ≤ z.ideal → z.dim ≤ x.dim) :
    letI P := part p T.B.dim x.dim
    (whole T).against _ y (test (p := p) (whole T) (.trivial ℂ Unit ℂ) 1 (special ψ x)) =
      ∑ n ∈ P.support, P.coeff n * chi y ((T.B.frobenius p n).pull (T.B.O.quot (ψ.initial x))) := by
  classical
  set P := part p T.B.dim x.dim
  let A := (whole T).against (.trivial ℂ Unit ℂ) y
  have val {V : T.B.Mod} (c : T.B.Coherent V) : (A ∘ₗ P.aeval ((whole T).frobenius (p := p)).pull) ((whole T).of _ 1 V) =
      ∑ n ∈ P.support, P.coeff n * chi y ((T.B.frobenius p n).pull V) := by
    rw [LinearMap.comp_apply, aeval_of p (on_whole c), map_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [map_smul, against_of (m := 1) (mem_whole y).1 (on_whole (c.pull _)) fun _ _ _ => rfl]; simp
  have mem {z} : z ∈ (special ψ x).support ↔ (T.unitForm.val ∉ z.ideal ∧ z.dim = x.dim) ∧ z.mult (T.B.A ⧸ ψ.initial x) ≠ 0 := by
    rw [Finsupp.mem_support_iff, special_apply, ite_ne_right_iff, Nat.cast_ne_zero]
  have o : (T.B.O.quot (ψ.initial x)).IsCoherentSupportedIn (T.B.zeros (ψ.initial x)) := .of_finite (supp_quot_ring (I := ψ.initial x)).le
  refine .trans (.symm (.trans (additive_ext ((((whole T).isAdditive_of _ 1).mono fun y _ => mem_whole y).map (A ∘ₗ P.aeval ((whole T).frobenius (p := p)).pull))
    (IsAdditive.sum (t := (special ψ x).support) fun z m => (Point.isAdditive_mult (x := z) fun _ a => (minimal_of_mult (mem.1 m).2).not_lt a).map
      (zmultiplesHom ℂ (A ((whole T).cyc _ z 1)))) (fun _ _ l m => mem_zeros_of_le m l) (fun w m => ?_) o) ?_)) (val o.1)
  swap
  · rw [test, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun z m => by simp [special_apply, (mem.1 m).1, A]
  have other (z) (h : z ∈ (special ψ x).support) (ne : z ≠ w) : zmultiplesHom ℂ (A ((whole T).cyc _ z 1)) (z.mult w.sheaf) = 0 := by
    rw [Point.mult_of_notMem fun s => ne ((minimal_of_mult (mem.1 h).2).eq_of_ge m (w.over.on.2 s))]; simp
  by_cases h : w ∈ (special ψ x).support
  · rw [Finset.sum_eq_single_of_mem w h other, show (whole T).cyc (.trivial ℂ Unit ℂ) w 1 = _ from cyc_eq p (mem_whole w), (mem.1 h).1.2]; simp [P]
  rw [Finset.sum_eq_zero fun z m => other z m (ne_of_mem_of_not_mem m h)]
  by_cases off : T.unitForm.val ∈ w.ideal
  · refine (val w.over.on.1).trans (Finset.sum_eq_zero fun n _ => ?_)
    rw [chi_eq_zero fun z l s => Cone.unitForm_notMem (mem_zeros_of_le core l) (w.over.on.2 (by simpa using (T.B.frobenius p n).supp_pull_subset w.sheaf s) off)]; simp
  rw [LinearMap.comp_apply, Covering.of_sheaf (mem_whole w), part_eq_zero p (x.dim_le.trans ψ.dim_eq.le), map_zero]
  exact (dim w off m).lt_of_ne fun e => h (mem.2 ⟨⟨off, e⟩, (Point.mult_pos o.1 (fun z s l => (Point.dim_lt l).not_ge (e ▸ dim z (mt (l.le ·) off) (o.2 s)))
    ((supp_quot_ring (I := ψ.initial x)).ge m)).ne'⟩)

variable (smooth : ∀ x ∈ ψ.core, Algebra.IsSmoothAt k x.ideal)
include smooth

theorem exists_likes {y} (core : y ∈ T.B.zeros T.core) (n) : ∃ V : (T.B.prod X).Mod, V.IsCoherentSupportedIn (graph (Ici y) ψ.pt) ∧
    Mod.Like univ ((T.B.fst X).push (V.H 0)) ((T.B.frobenius p n).pull y.sheaf) ∧ Mod.Like univ ((T.B.snd X).push (V.H 0)) ((X.frobenius p n).pull (ψ.pt y).sheaf) :=
  have ⟨V, o, ⟨u, a⟩, v, b⟩ := exists_thick ψ p smooth core n
  ⟨V, o, ((like_quot _ (J := power p n y.ideal) rfl).trans (.of_isoOn u a)).symm, ((like_quot _ (J := power p n (ψ.pt y).ideal) rfl).trans (.of_isoOn v b)).symm⟩

include p

theorem exists_reduced {y} (core : y ∈ T.B.zeros T.core) : ∃ V : (T.B.prod X).Mod, V.IsCoherentSupportedIn (graph (Ici y) ψ.pt) ∧
    Mod.Like univ ((T.B.fst X).push (V.H 0)) y.sheaf ∧ Mod.Like univ ((T.B.snd X).push (V.H 0)) (ψ.pt y).sheaf := by
  obtain ⟨V, o, a, b⟩ := exists_likes p ψ smooth core 0
  rw [Variety.frobenius_zero] at a b
  exact ⟨V, o, a.trans (.of_iso (Map.pullId _)), b.trans (.of_iso (Map.pullId _))⟩

theorem push_single {y} (r : ℂ) (core : y ∈ T.B.zeros T.core) : push ψ.pt (.single y r) = .single (ψ.pt y) r := by
  obtain ⟨V, o, a, b⟩ := exists_reduced p ψ smooth core
  have low : V.IsCoherentSupportedIn (upTo y.dim) := o.mono fun w g => g.2.dim.ge.trans (Point.dim_anti g.1)
  have a := a.apply_eq (isAdditive_cycle y.dim) (push_H_on _ low (mapsTo_upTo _) 0)
  have b := b.apply_eq (isAdditive_cycle y.dim) (push_H_on _ low (mapsTo_upTo _) 0)
  rw [cycle_push _ low, cycle_sheaf rfl] at a
  rw [cycle_push _ low, cycle_sheaf (ψ.dim_pt core)] at b
  rw [← Finsupp.smul_single_one, map_smul, ← a, ((isMap_chart ψ).mono (isUpperSet_Ici y) fun _ => mem_zeros_of_le core).isRoofPresentation_graph.push
    (on_mono (cycle_on low) fun _ h => o.2 h.1), b, Finsupp.smul_single_one]

theorem exists_transfer (dom : ψ.core ⊆ C.dom ρ c) (detect : ∀ z ∈ on (T.B.zeros T.core), degree z = 0 → z ∈ rat (T.B.zeros T.core)) :
    ∃ τ : (whole T).Test (.trivial ℂ Unit ℂ) →ₗ[ℂ] C.Test ρ, ∀ y ∈ T.B.zeros T.core,
      τ ((whole T).gen _ y 1) = C.gen ρ (ψ.pt y) (c (ψ.pt y)) ∧ τ ((whole T).cyc (p := p) _ y 1) = C.cyc ρ (ψ.pt y) (c (ψ.pt y)) := by
  have m := isMap_chart ψ
  have t := m.isRoofPresentation_graph.mapsTo (mapsTo_iff_image_subset.2 dom)
  obtain ⟨φ, h⟩ := exists_factor m detect (isAdditive_push _ (C.isAdditive_of ρ c) t fun w g => by rw [m.snd_eq g, ψ.dim_pt g.1, g.2.dim])
  obtain ⟨E, val⟩ : ∃ E : (whole T).Test (.trivial ℂ Unit ℂ) →ₗ[ℂ] T.B.G → ℂ, ∀ {V : T.B.Mod}, T.B.Coherent V → E ((whole T).of _ 1 V) = fun g => (V.euler g : ℂ) := by
    refine ⟨.pi fun g => (whole T).degreeOn _ T.B.generic ∘ₗ Test.twist g, fun c => funext fun g => ?_⟩
    rw [LinearMap.pi_apply, LinearMap.comp_apply, Stack.twist_of (on_whole c)]
    exact ((Covering.compatible_move (mem_whole _).1 fun w _ => generic_le w).degree_of ((on_whole c).twist g) fun _ _ => Eq.refl (1 : ℂ)).trans (by simp)
  have key {y} (core : y ∈ T.B.zeros T.core) {M N} (ex : ∃ V : (T.B.prod X).Mod, V.IsCoherentSupportedIn (graph (Ici y) ψ.pt) ∧ Mod.Like univ ((T.B.fst X).push (V.H 0)) M ∧
      Mod.Like univ ((T.B.snd X).push (V.H 0)) N) : (φ ∘ₗ E) ((whole T).of _ 1 M) = C.of ρ c N := by
    obtain ⟨V, o, a, b⟩ := ex
    have o : V.IsCoherentSupportedIn (graph (T.B.zeros T.core) ψ.pt) := o.mono fun _ => And.imp_left (mem_zeros_of_le core)
    have c' := o.1.push_H (T.B.fst X) 0
    rw [← a.apply_eq ((whole T).isAdditive_of _ 1) (on_whole c'), ← b.apply_eq (C.isAdditive_of ρ c) (push_H_on _ o t 0), LinearMap.comp_apply, val c', h V o]
  refine ⟨φ ∘ₗ E, fun y core => ?_⟩
  have d := dom ⟨y, core, rfl⟩
  refine ⟨by simpa only [Covering.of_sheaf d, Covering.of_sheaf (mem_whole y), Pi.one_apply] using key core (exists_reduced p ψ smooth core), ?_⟩
  rw [cyc_eq p d, show (whole T).cyc (.trivial ℂ Unit ℂ) y 1 = _ from cyc_eq p (mem_whole y), aeval_of p (on_whole y.over.on.1), aeval_of p (sheaf_on Covering.isUpperSet_dom d),
    ψ.dim_pt core, ψ.dim_eq, map_sum]
  simp only [map_smul, key core (exists_likes p ψ smooth core _)]

omit smooth p ψ in
theorem _root_.ArthurParameters.Limit.transports [Fact (ringChar k).Prime] {T} (𝒦 : Cut.Carrier C T) {i} (s : 𝒦.Site i) : Transports C (𝒦.chart s) := by
  have smooth (x) (m : x ∈ (𝒦.chart s).core) := Covering.Smooth.out x (𝒦.core_subset s m)
  refine ⟨fun x y => by simp [special_apply], push_single (ringChar k) _ smooth, fun {H} _ _ ρ c m x y h dim d move => ?_, fun {H} _ _ ρ c a z dom detect oa oz e => ?_⟩
  · obtain ⟨R, _, good⟩ := ((Carrier.Model.eventually_full (𝒦 := 𝒦)).and Carrier.Model.eventually_good).exists
    have := Fact.mk good
    have core : (T i).point y ∈ (T i).B.zeros (T i).core := Cone.mem_core.2 h
    rw [pure, against_special (ringChar k) _ core dim, cyc_eq (ringChar k) d, aeval_of _ (sheaf_on Covering.isUpperSet_dom d), map_sum, Finset.sum_smul, (𝒦.chart s).dim_eq]
    refine Finset.sum_congr rfl fun n _ => ?_
    have o : ((X.frobenius (ringChar k) n).pull x.sheaf).IsCoherentSupportedIn (Ici x) := ⟨x.over.on.1.pull _, fun _ m => x.over.on.2 (by simpa using Map.supp_pull_subset _ x.sheaf m)⟩
    rw [map_smul, against_of (𝒦.core_subset s ⟨_, core, rfl⟩) (o.mono (Covering.isUpperSet_dom.Ici_subset d)) fun z m => move z (o.2 m), mul_smul, Int.cast_smul_eq_zsmul]
    exact congrArg (fun j : ℤ => _ • j • m) (Special.Leads.chi_power (c := ⟨i, s⟩) (y := ⟨y, Cone.unitForm_notMem core⟩) (ringChar k) (R.leads _) core x n)
  obtain ⟨τ, h⟩ := exists_transfer (ringChar k) _ smooth dom detect
  refine .trans ?_ ((congrArg τ e).trans (on_eq (τ ∘ₗ pure _) (test C ρ c ∘ₗ push _) oz fun y m => ?_))
  · rw [map_finsuppSum]; exact Finset.sum_congr rfl fun y m => by simp only [map_smul, (h y (oa m)).1]
  · simpa [push_single (ringChar k) _ smooth _ m, pure, test] using (h y m).2

end ArthurParameters.Limit.Pure
