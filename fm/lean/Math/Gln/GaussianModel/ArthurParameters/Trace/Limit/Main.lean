import Gln.GaussianModel.ArthurParameters.Trace.Limit.IdempotentCycles
import Gln.GaussianModel.ArthurParameters.Trace.Limit.NeighbouringCone
import Gln.GaussianModel.ArthurParameters.Trace.Limit.IdentityClassDetector
import Gln.GaussianModel.ArthurParameters.Trace.Limit.PureClassesInChart

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArthurParameters.Limit
open RamanujanBound Variety Chow Satake Cartan
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime] {C : Cartan ι}
  {G : Chevalley C n} {D w w' : List C.Node} {Z : Variety k} [Z.Projective] [Z.Integral] [IsDomain Z.A] {Γ M : Type} [Group Γ] {Y : Z.Covering Γ}
  [AddCommGroup M] [Module ℂ M]

variable (k G w) in
theorem exists_precise (ξ) : ∃ N, ∀ F : G.ConeData w k, F.ξ = ξ → Precise F N := by
  obtain ⟨⟨N, h⟩, W, le⟩ := And.intro (exists_isRadius k G w ξ) (Finite.exists_le fun S : ∀ b, G.Rows w k w.length b => (ξ (∑ b, G.excess (S b))).toNat)
  refine ⟨N + W + 2, fun F e => ⟨by omega, h F e _ (by omega), fun l ne => ?_⟩⟩
  have p : F.cone.π l ∈ F.cone.part _ := F.wedge_mem le_rfl l.1
  have := congrArg Prod.snd (DirectSum.degree_eq_of_mem_mem F.cone.part (F.cone.π_part l) p ne)
  change F.q * F.ξ (_ + ∑ b, G.excess (G.top b _)) + _ = _ at this
  simp only [Chevalley.excess_top, Finset.sum_const_zero, add_zero, map_add, mul_add, add_right_inj, e] at this
  have := le l.1; zify; nlinarith [Int.toNat_le.1 this]

theorem exists_generic {B : Variety k} [B.Projective] (x : B.Point) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (v : B.Coords K),
    Algebra.EssFiniteType k K ∧ Algebra.trdeg k K = x.dim ∧ v.pt = x ∧ field v = ⊤ := by
  obtain ⟨φ, zero, onto⟩ := exists_toField x.coords
  rw [x.pt_coords] at zero
  refine ⟨_, _, _, ⟨φ, fun le => have ⟨s, m, n⟩ := x.exists_form; n ((zero s.mem).1 (le m))⟩, IntermediateField.essFiniteType_iff.2 (fg_field _), by simpa using trdeg_field x.coords,
    Point.ext_forms fun s => (Coords.mem_pt _ s.mem).trans (zero s.mem), top_unique fun z _ => ?_⟩
  obtain ⟨g, a, p, b, q, -, rfl⟩ := onto z
  exact div_mem_field (X := B) ⟨φ, _⟩ p q

theorem line_facts (K : Type) [Field K] [Algebra k K] [Algebra.EssFiniteType k K] : Algebra.EssFiniteType k (RatFunc K) ∧
    Algebra.trdeg k (RatFunc K) = Algebra.trdeg k K + 1 ∧ Transcendental (IsScalarTower.toAlgHom k K (RatFunc K)).fieldRange (RatFunc.X : RatFunc K) := by
  have := Algebra.EssFiniteType.of_isLocalization (RatFunc K) (nonZeroDivisors (Polynomial K))
  have := IsLocalization.isAlgebraic (RatFunc K) (nonZeroDivisors (Polynomial K))
  have := Algebra.EssFiniteType.comp k K (Polynomial K)
  have := (faithfulSMul_iff_algebraMap_injective ..).2 (RatFunc.algebraMap_injective K)
  refine ⟨.comp k (Polynomial K) _, ?_, RatFunc.transcendental_X.ringHom_of_comp_eq (IsScalarTower.toAlgHom k K (RatFunc K)).rangeRestrict.toRingHom (RingHom.id _)
    (AlgHom.rangeRestrict_surjective _) Function.injective_id rfl⟩
  rw [← trdeg_add_eq k K (A := RatFunc K), ← trdeg_add_eq K (Polynomial K) (A := RatFunc K), trdeg_eq_zero (R := Polynomial K)]; simp

open Chevalley Word Module in
theorem Pair.Overlap.exists_limit {P : Pair k G w w'} {ψ : Cut.Chart Z P.F.cone} {ψ' N} (O : P.Overlap ψ ψ' N) (pr : Precise P.F N) (site : IsSite ψ Y.Z)
    (T : Transports Y ψ) (sub : ψ'.core ⊆ Y.Z) {x} (core : x ∈ P.F'.cone.B.zeros P.F'.cone.core) (dim : x.dim = P.ℓ) :
    (∀ z : P.F.cone.B.Point, P.F.cone.unitForm.val ∉ z.ideal → ψ.initial (ψ'.pt x) ≤ z.ideal → z.dim ≤ P.ℓ) ∧
    ∃ α ∈ localised k G (w := w ++ w) fun ε => walk ((w ++ w).take (w.length + P.ℓ)) ε.1 = G.pos (loop k) P.g ∧ walk w ε.1 = 1,
    ∃ β ∈ localised k G fun ε => walk ((w ++ w).take (w.length + P.ℓ)) ε.1 = G.pos (loop k) P.g ∧ walk (w ++ w) ε.1 ≠ 1,
      (∀ Q, degree (α + β) (Chow.Sym.map (rotated (P.F.q * P.F'.q) w.length P.ℓ) Q) = P.F.q ^ P.ℓ * degree (push (down P.F').pt (.single x 1)) Q) ∧
      ∀ Q, degree (push (down P.F).pt (special ψ (ψ'.pt x))) Q = degree α (Chow.Sym.map (after w.length) Q) := by
  classical
  obtain ⟨K, _, _, l, _, td, rfl, top⟩ := exists_generic x
  obtain ⟨x, pt, le, val⟩ := exists_image ψ' l core
  obtain ⟨s, rfl⟩ := P.F'.model.coords_surjective l
  obtain ⟨a, sp⟩ := P.exists_spliced (P.F'.mem_core.1 core)
  let i := IsScalarTower.toAlgHom k K (RatFunc K)
  obtain ⟨_, td', tr⟩ := line_facts (k := k) K
  rw [td, dim] at td'
  have ne := RatFunc.X_ne_zero (K := K)
  have core' : G.last w' (P.F'.gal (s.map (i : K →+* RatFunc K))) ∈ G.I (loop _) := by
    rw [← Twist.map_gal, last, ← along_chamber]; exact (Loop.maps _).mem_group G (P.F'.mem_core.1 core)
  obtain ⟨v, hv⟩ := exists_sat (θ := 1) (x := x.pt) (l := x.eval) (fun s n => Ne.isUnit (mt (x.mem_pt s.mem).2 n)) (Ideal.one_notMem _)
  have hv' (a) : i.comp v (Cut.toSec Z a) = (enlarge x i).eval a := congrArg i (hv a)
  have mult (t : Clears P.F.cone) {y} (u : t.val ∉ y.ideal) := site.mult (y := y) t ne hv' tr (fun f => ⟨v f, rfl⟩) u
  rw [pt_enlarge, pt] at mult
  set b := (G.model (w ++ w) k).coords a
  have change (f) := eval_map (G.model (w ++ w) k) i a f
  have ideal : (P.family ne (a.map (i : K →+* RatFunc K))).ideal = initial P.action b.pt.ideal :=
    (ideal_leading _ ne tr fun f => ⟨_, (change f).symm⟩).trans (by rw [(field_comp (v := b) change).1])
  have rank : finrank (P.family ne (a.map (i : K →+* RatFunc K))).ratios (RatFunc K) = finrank (field b) K := by
    rw [Pair.family, ratios_leading, (field_comp (v := b) change).2, finrank_line]
  have add := trdeg_add_eq k (field b) (A := K)
  rw [trdeg_field, td, dim] at add
  let L := (finrank (field b) K : ℂ) • cycle (G.B (w ++ w) k) P.ℓ ((G.B (w ++ w) k).O.quot (initial P.action b.pt.ideal))
  have hL := cycle_apply (d := P.ℓ) ((initial_on (T := P.action) b.pt).mono fun _ h => le_trans h (Nat.cast_le.1 (le_self_add.trans add.le)))
  have loc {p : (G.B (w ++ w) k).Point → Prop} {q : Satake.Sub (w ++ w) → Prop} [DecidablePred p]
      (h : ∀ y ε, p y → (y ∈ inner k G w → walk w ε.1 = 1) ∧ (walk (w ++ w) ε.1 = 1 → y ∈ inner k G w) → q ε) :
      L.filter p ∈ localised k G fun ε => walk ((w ++ w).take (w.length + P.ℓ)) ε.1 = G.pos (loop k) P.g ∧ q ε := by
    rw [Finsupp.filter_eq_sum]
    refine sum_mem fun y m => Finsupp.smul_single_one y (L y) ▸ Submodule.smul_mem _ _ ?_
    obtain ⟨⟨nz, d, m⟩, py⟩ : (finrank (field b) K ≠ 0 ∧ y.dim = P.ℓ ∧ Point.mult (X := G.B (w ++ w) k) y ((G.B (w ++ w) k).O.quot (initial P.action b.pt.ideal)) ≠ 0) ∧ p y := by
      simpa only [L, Finset.mem_filter, Finsupp.mem_support_iff, Finsupp.smul_apply, hL, smul_ne_zero_iff, ite_ne_right_iff, Nat.cast_ne_zero] using m
    have := (Family.mult_eq (F := P.family ne (a.map (i : K →+* RatFunc K))) (y := y) trivial
      (ideal.trans_le ((supp_quot_ring (I := initial P.action b.pt.ideal)).le (by_contra fun n => m (Point.mult_of_notMem (X := G.B (w ++ w) k) n)))) (ringChar k) (d ▸ td'.le)).2
    rw [rank, ideal] at this
    obtain ⟨V, o, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero (this.symm.trans_ne (mul_ne_zero nz m))
    exact ((sp.map i).mem_localised ne core' o).imp fun _ e => ⟨e.1, fun ε n => (e.2 ε n).imp_right (h y ε py)⟩
  refine ⟨fun z off le => ?_, L.filter (· ∈ inner k G w), loc fun _ _ p h => h.1 p, L.filter (· ∉ inner k G w), loc fun _ _ p h => mt h.2 p, fun Q => ?_, fun Q => ?_⟩
  · obtain ⟨t, u⟩ := exists_clears off
    have := site.map_ideal t ne hv' tr (fun f => ⟨v f, rfl⟩) u
    rw [pt_enlarge, pt] at this
    exact Family.dim_le (F := (site.leading t).family (i.comp v) ne) u
      ((Ideal.map_le_iff_le_comap.1 (this.trans_le ((Ideal.map_mono le).trans Localization.AtPrime.map_eq_maximalIdeal.le))).trans Localization.AtPrime.under_maximalIdeal.le) td'.le
  · have : degree L = degree (image b) := by
      rw [image, ← Finsupp.smul_single_one, map_smul, map_smul]
      obtain z | pos := (finrank (field b) K).eq_zero_or_pos
      · simp [z]
      have := Module.finite_of_finrank_pos pos
      rw [← degree_initial (T := P.action), show b.pt.dim = P.ℓ by simpa [trdeg_eq_zero] using add]
    rw [Finsupp.filter_add_filter_not, this, sp.degree, show (G.model w' k).coords _ = Coords.map (P.F'.model.coords s) (down P.F') from
      Coords.ext (AlgHom.ext fun f => (P.F'.value_pull _ f.1).symm), ← push_image, image, top, IntermediateField.finrank_top, Nat.cast_one]
    exact degree_scale ((pure_down _).2 (by simpa)) (mod_cast P.F.q_ne_zero) Q
  obtain ⟨S, f, m, inside, deg, drop⟩ := exists_drop k G w
  rw [← deg _ fun _ h => inside (Finset.mem_filter.1 h).2]
  refine congrArg (degree · Q) (Finsupp.ext ((show (down P.F).pt.Surjective from P.F.map_bijective.2).forall.2 fun y => ?_))
  obtain ⟨t, ht⟩ : ∃ t : Clears P.F.cone, P.F.cone.unitForm.val ∉ y.ideal → t.val ∉ y.ideal := by
    by_cases h : P.F.cone.unitForm.val ∈ y.ideal
    exacts [⟨(exists_clears (Cut.Cone.Pt.generic _).base_off).choose, absurd h⟩, (exists_clears h).imp fun _ p _ => p]
  have one := Family.push_eq (F := (site.leading t).family (i.comp v) ne) (U := {y | t.val ∉ y.ideal}) ((down P.F).pt y) (ringChar k) td'.le le_rfl
    (isMap (down P.F) isUpperSet_univ) (Set.subset_univ _) (z := (special ψ (ψ'.pt (P.F'.model.coords s).pt)).filter (t.val ∉ ·.ideal)) fun z => by
      by_cases u : t.val ∈ z.ideal
      exacts [by simp [u], by simp [u, T.special_apply, mult t u, mt (z.ideal.mem_of_dvd t.dvd) u, (ψ'.dim_pt core).trans dim]]
  have two := Family.push_eq (F := P.family ne (a.map (i : K →+* RatFunc K))) ((down P.F).pt y) (ringChar k) td'.le (Set.subset_univ _) m inside
    (z := (cycle (G.B (w ++ w) k) P.ℓ ((G.B (w ++ w) k).O.quot (initial P.action b.pt.ideal))).filter (· ∈ inner k G w)) fun z => by
      rw [Finsupp.filter_apply, hL, ideal, ← ite_and]; push_cast; congr
  rw [site.ratios t ne hv', (field_comp (v := x) (j := i) (w := enlarge x i) fun _ => rfl).2, finrank_line, top_unique (top.ge.trans le), IntermediateField.finrank_top,
    Nat.cast_one, one_mul] at one
  simp only [O.share_eq ne core' (sp.map i) pr site sub (v := i.comp v) (fun e => by
    simpa only [hv', show ∀ f, evalAt P.F'.model (s.map (i : K →+* RatFunc K)) f = _ from eval_map _ i s, map_mul] using! congrArg i (val e))
    (fun K _ _ b m h => drop K b m (inside h)) t ht] at one
  rw [← two, rank] at one
  refine .trans (not_not.1 fun no => ?_) (one.trans (by rw [Finsupp.filter_smul, map_smul]; rfl))
  rw [← sub_eq_zero, ← Finsupp.sub_apply, ← map_sub] at no
  by_cases h : P.F.cone.unitForm.val ∈ y.ideal
  exacts [(push_down ..).1 no (by simp [Finsupp.filter_apply, T.special_apply, h]), (push_down ..).1 no (by simp [ht h])]

theorem graded_eq {E : List C.Node} {a : Mat E E} {d} (h : IsHom (Satake.H E) (Satake.H E) d a) (q y) : graded q y a = Satake.ch q y E 0 a := by
  classical
  rw [Satake.ch, Finset.sum_subtype (p := fun j : Satake.Sub E => walk E j.1 = y) (F := (stalk E y).fintype) _ (by simp)]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  obtain ⟨p, -, e : frac p = _⟩ := integral_mem (mul_mem_word ((stalks E).c_mem j.1) (h.maps ((stalks E).P_mem j.1)) rfl)
  refine (congrArg (val _) e.symm).trans (.trans ?_ (congrArg origin e))
  rw [(hasValue_frac _ p).eq, origin_frac, atCo]; congr; ext (_ | _) <;> simp

theorem Pair.Overlap.against {P : Pair k G w w'} {ψ : Cut.Chart Z P.F.cone} {ψ' N} (O : P.Overlap ψ ψ' N) (pr : Precise P.F N) (site : IsSite ψ Y.Z)
    (t : Transports Y ψ) (t' : Transports Y ψ') {y} {A : Mat P.D P.D} (probe : HasClassOfMorphism P.F y A) {x : Mat P.D.reverse P.D.reverse}
    (hom : IsHom (Satake.H _) (Satake.H _) 0 x) {z} (o : z ∈ on (P.F'.cone.B.zeros P.F'.cone.core)) (dim : ∀ y ∈ z.support, y.dim = P.ℓ)
    (cls : Trace.HasClass (push P.F'.map.pt z) (correspondenceCycle x w')) (ρ : Representation ℂ Γ M) {c m} (dom : ψ'.core ⊆ Y.dom ρ c)
    (sheet : ∀ v ∈ ψ'.core, ψ.pt (P.F.cone.point y) ≤ v → ρ (Y.move (ψ.pt (P.F.cone.point y)) v) (c v) = m) :
    Y.against ρ (ψ.pt (P.F.cone.point y)) (test Y ρ c (push ψ'.pt z)) =
      (Satake.ch (P.F.q * P.F'.q) (G.pos (Chevalley.loop k) P.g)⁻¹ _ 0 (x * dual A) / P.F'.q ^ P.ℓ) • m := by
  classical
  choose le α hα β hβ total part using fun v : z.support => O.exists_limit pr site t (fun _ h => (dom h).1) (o v.2) (dim _ v.2)
  have sum : ∑ v : z.support, z v • Finsupp.single v.1 (1 : ℂ) = z := by simpa using (Finset.sum_attach ..).trans z.sum_single
  have ne : (P.F.q : ℂ) ^ P.ℓ ≠ 0 := pow_ne_zero _ (mod_cast P.F.q_ne_zero)
  have d (v : z.support) := (ψ'.dim_pt (o v.2)).trans (dim _ v.2)
  obtain ⟨Q, red⟩ := exists_reduces (d := P.D.length) ((bend_mem_iff_isHom (d := 0) probe.hom.flip.keeps (P.rev ▸ P.word)).2 probe.hom.flip.cast)
  obtain ⟨μ, a, hμ⟩ := sum_mem (t := .univ) fun v _ => Submodule.smul_mem _ (z v.1 / P.F.q ^ P.ℓ) (hα v)
  obtain ⟨ν, b, hν⟩ := sum_mem (t := .univ) fun v _ => Submodule.smul_mem _ (z v.1 / P.F.q ^ P.ℓ) (hβ v)
  have main := degree_limit (E := P.D.reverse) (P.word.trans (by simp [P.rev])) (P.word'.trans (by simp [P.rev])) a b (y := G.pos (Chevalley.loop k) P.g)
    (by simpa only [List.length_reverse] using hμ) (by simpa only [List.length_reverse] using hν) hom.keeps cls (q := P.F.q * P.F'.q) (by linarith [P.lt])
    (fun Q => by
      conv_rhs => rw [← sum]
      simp only [List.length_reverse, ← Finset.sum_add_distrib, ← smul_add, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      exact Finset.sum_congr rfl fun v _ => (congrArg _ (total v Q)).trans (by rw [smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ ne]; rfl))
    probe.hom.dual red fun ε b c e => by
      obtain ⟨⟨b, rfl⟩, c, rfl⟩ := And.intro (Sub.reverse.surjective b) (Sub.reverse.surjective c)
      rw [show correspondenceCycle (Satake.flip A) w ε = _ from .trans (by simp [correspondenceCycle, e]) (bend_apply_append_reverse (Satake.flip A) b c)]
      by_cases z : Satake.flip A b c = 0
      exacts [by simp [z], by simp [euler_reverse, walk_eq probe.hom.flip.keeps z]]
  trans (∑ v : z.support, z v * degree (α v) (Chow.Sym.map (after w.length) Q)) • m
  · conv_lhs => rw [← sum]
    simp only [map_sum, map_smul, Finset.sum_smul, mul_smul]; congr! 2 with v
    rw [t'.push_single 1 (o v.2), test, Finsupp.linearCombination_single, one_smul, t.against ρ probe.core (d v ▸ le v) (dom ⟨_, o v.2, rfl⟩)
      fun x l => sheet x (ψ'.isUpperSet_core l ⟨_, o v.2, rfl⟩), probe.against (fun y h => ?_) red]
    · exact congrArg (· • m) (part v Q)
    · exact by_contra fun no => Finsupp.mem_support_iff.1 h (by simp [t.special_apply, d v, no])
  refine congrArg (· • m) ((div_left_inj' ne).1 (.trans ?_ (main.trans (by simp [graded_eq (hom.mul probe.hom.dual rfl), mul_pow, div_div, mul_comm]))))
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_div, smul_eq_mul, div_mul_eq_mul_div]

end ArthurParameters.Limit
