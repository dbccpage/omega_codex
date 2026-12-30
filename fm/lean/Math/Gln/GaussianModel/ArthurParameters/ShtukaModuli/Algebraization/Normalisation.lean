import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.RationalSections
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.SiegelDegree
import Gln.GaussianModel.ArthurParameters.Trace.Limit.MultiplicityValuations

noncomputable section
namespace ArthurParameters.Carrier.Germs
open RamanujanBound Variety Polynomial

section
variable {R D : Type} [CommRing R] [CommRing D] [IsDomain D] {a b : R}

def Under (a b : R) : Prop := ∃ q : R[X], q.Monic ∧ (q.scaleRoots b).eval a = 0

theorem Under.map (h : Under a b) (f : R →+* D) : Under (f a) (f b) :=
  let ⟨q, m, e⟩ := h; ⟨_, m.map f, by rw [← map_scaleRoots _ _ _ (by simp [m]), eval_map_apply, e, map_zero]⟩

theorem under_iff [Algebra R D] [FaithfulSMul R D] (n : b ≠ 0) {φ : D} (e : algebraMap R D b * φ = algebraMap R D a) : Under a b ↔ IsIntegral R φ :=
  exists_congr fun q => and_congr_right' <| by
    rw [← FaithfulSMul.algebraMap_eq_zero_iff R D, ← eval₂_at_apply, ← e, scaleRoots_eval₂_mul]; simp [n]

end

variable {k Z : Type} [Field k] {P : Variety k} {d : ℕ} {T : Z → Germ P d} (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectField k]

structure Ext.IsNormal (E : Ext T) : Prop where
  finite : Module.Finite P.A E.A
  dvd {a b : E.X.Form} : b.val ≠ 0 → Under a.val b.val → b.val ∣ a.val
  algebraic {g f} : f ∈ rational T g → ∃ t : E.X.Form, t.val ≠ 0 ∧ ∃ a ∈ E.deg (t.deg + g), E.val t.val * f = E.val a

include p

theorem Under.dvd {a b : MvPowerSeries (Fin d) k} (h : Under a b) (n : b ≠ 0) : b ∣ a := by
  let ι := algebraMap (MvPowerSeries (Fin d) k) (FractionRing (MvPowerSeries (Fin d) k))
  have e : ι b * (ι a / ι b) = ι a := mul_div_cancel₀ _ (by simpa [ι])
  obtain ⟨c, ne, h⟩ := ((under_iff n e).1 h).isAlmostIntegral
  obtain ⟨m, ne⟩ := MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero _ |>.1 (nonZeroDivisors.ne_zero ne)
  have : CharP (MvPowerSeries (Fin d) k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨D⟩ := (RamanujanBound.IsPBasis.pow (p := p) (v := MvPowerSeries.X) (Formal.isPBasis_X (k := k) (p := p) (d := d)) m.degree).dual
  obtain ⟨α, u⟩ : ∃ α, IsUnit (D.θ α c) := by
    by_contra! z
    refine ne (mem_small_iff.1 ?_ m (Nat.lt_pow_self hp.out.one_lt))
    rw [← one_mul c, ← one_pow, ← D.sum_θ]
    exact sum_mem fun α _ => Ideal.mul_mem_right _ _ (pow_mem_small (by simpa [MvPowerSeries.isUnit_iff_constantCoeff] using z α) _)
  obtain ⟨f, hf⟩ := h (p ^ m.degree)
  have : a ^ p ^ m.degree * c = b ^ p ^ m.degree * f := IsFractionRing.injective _ (FractionRing (MvPowerSeries (Fin d) k)) <| by
    rw [map_mul, map_mul, hf, Algebra.smul_def, mul_left_comm, map_pow, map_pow, ← mul_pow, e, mul_comm]
  exact u.dvd_mul_right.1 ⟨D.θ α f, by simpa [D.θ_mul] using congrArg (D.θ α) this⟩

variable (k) in
theorem finite_of_relations {A N ι : Type} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [CommRing N] [IsDomain N] [Algebra A N]
    [FaithfulSMul A N] [Algebra.IsIntegral A N] (v : ι → N) (span : ∀ n, n ∈ Submodule.span A (.range v)) {r : ℕ}
    (rel : ∀ e : Fin r → ι, ¬ LinearIndependent A (v ∘ e)) : Module.Finite A N := by
  obtain ⟨t, ind, max⟩ := exists_maximal_linearIndepOn A v
  have fin : t.Finite := by_contra fun n =>
    let e := Set.Infinite.natEmbedding _ n; rel (fun i => e i) (LinearIndependent.comp ind (fun i : Fin r => e i) (e.injective.comp Fin.val_injective))
  set M := Submodule.span A (v '' t)
  have tors (n : N) : n ∈ (Submodule.torsion A (N ⧸ M)).comap M.mkQ := Submodule.span_le.2 (Set.range_subset_iff.2 fun i => by
    obtain ⟨a, n, m⟩ : ∃ a : A, a ≠ 0 ∧ a • v i ∈ M :=
      (em (i ∈ t)).elim (fun m => ⟨1, one_ne_zero, M.smul_mem _ (Submodule.subset_span ⟨i, m, rfl⟩)⟩) (max i)
    exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero n⟩, (Submodule.Quotient.mk_eq_zero M).2 m⟩) (span n)
  obtain ⟨n, g, inj, finite⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  let : Algebra R A := g.toAlgebra
  let : Algebra R N := Algebra.compHom N g.toRingHom
  have : IsScalarTower R A N := .of_algebraMap_eq' rfl
  have : Module.Finite R A := finite
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective ..).2 inj
  have : FaithfulSMul R N := .trans R A N
  have : Algebra.IsIntegral R N := .trans A
  let := FractionRing.liftAlgebra R (FractionRing N)
  have : FiniteDimensional (FractionRing R) (FractionRing N) := Module.rank_lt_aleph0_iff.1 <| by
    have : Module.Finite R (M.restrictScalars R) := .of_fg (Submodule.fg_span (fin.image v)).restrictScalars
    rw [Algebra.IsAlgebraic.rank_of_isFractionRing R _ N, ← rank_quotient_add_rank_of_isDomain (M.restrictScalars R), rank_eq_zero_iff.2, zero_add]
    · exact Module.rank_lt_aleph0 ..
    rintro ⟨n⟩
    obtain ⟨a, z⟩ := tors n
    obtain ⟨c, ne, b, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) a.1).exists_nonzero_dvd a.2
    refine ⟨c, ne, (Submodule.Quotient.mk_eq_zero _ (x := c • n)).2 ?_⟩
    rw [← algebraMap_smul A c, e, mul_comm, mul_smul]
    exact M.smul_mem _ ((Submodule.Quotient.mk_eq_zero M).1 z)
  have := FFinite.of_finiteType k R p
  have := Limit.finite_closure (K := FractionRing N) R (FractionRing R) p (FFinite.finite R p)
  have : Module.Finite R N := .of_injective ((IsScalarTower.toAlgHom R N (FractionRing N)).codRestrict (integralClosure R _) fun n =>
    (Algebra.IsIntegral.isIntegral n).map _).toLinearMap fun _ _ e => IsFractionRing.injective N (FractionRing N) (congrArg Subtype.val e)
  exact .of_restrictScalars_finite R A N

variable [P.Projective] (H : IsTube T)
include H

namespace Ext
variable (E : Ext T)

theorem relation : ∃ r, ∀ f : Fin r → E.X.Form, ∃ a : Fin r → P.Form, (∃ i, E.ι (a i).val ≠ 0) ∧ ∑ i, E.ι (a i).val * (f i).val = 0 :=
  (H.relation p).imp fun r h f => by
    obtain ⟨l, a, m, ⟨i, n⟩, e⟩ := h _ _ fun i => E.val_mem (f i).mem
    exact ⟨fun i => ⟨_, _, m i⟩, ⟨i, fun z => n (by simpa using congrArg E.val z)⟩,
      E.eq_zero (g := l) (sum_mem fun i _ => E.X.mul_mem (E.ι_mem (m i)) (f i).mem (sub_add_cancel ..)) (by simpa using e)⟩

theorem finite (int : E.ι.IsIntegral) : Module.Finite P.A E.A := by
  have := E.isDomain H
  have : Algebra.FiniteType k E.ι.range := .of_surjective _ E.ι.rangeRestrict_surjective
  have : Algebra.IsIntegral E.ι.range E.A := ⟨RingHom.IsIntegral.tower_top E.ι.rangeRestrict.toRingHom (algebraMap _ E.A) int⟩
  obtain ⟨r, rel⟩ := E.relation p H
  refine RingHom.Finite.comp (RingHom.finite_algebraMap.2 ?_) (.of_surjective E.ι.rangeRestrict.toRingHom E.ι.rangeRestrict_surjective)
  refine finite_of_relations k p (r := r) (fun s : E.X.Form => s.val)
    (E.X.O.induction (fun g a h => Submodule.subset_span ⟨⟨g, a, h⟩, rfl⟩) fun _ _ => add_mem) fun f => ?_
  obtain ⟨a, ⟨i, n⟩, e⟩ := rel f
  exact Fintype.not_linearIndependent_iff.2 ⟨fun i => E.ι.rangeRestrict (a i).val, e, i, fun z => n (congrArg Subtype.val z)⟩

theorem exists_integral (f : E.X.Form) : ∃ t : P.Form, E.ι t.val ≠ 0 ∧ IsIntegral P.A (E.ι t.val * f.val) := by
  classical
  obtain ⟨r, rel⟩ := E.relation p H
  obtain ⟨a, ⟨i, n⟩, e⟩ := rel fun i => f ^ i.1
  let c i := if E.ι (a i).val = 0 then 0 else (a i).val
  have ec (i) : E.ι (c i) = E.ι (a i).val := by dsimp only [c]; split_ifs <;> simp [*]
  have ne : ofFn r c ≠ 0 := fun z => n (by rw [← ec, ← ofFn_coeff_eq_val_of_lt c i.2, z]; simp)
  have lt := (natDegree_lt_iff_degree_lt ne).2 (ofFn_degree_lt c)
  have lead : (ofFn r c).leadingCoeff = _ := ofFn_coeff_eq_val_of_lt c lt
  have int := isIntegral_leadingCoeff_smul (ofFn r c) f.val (by simpa [ofFn_eq_sum_monomial, ← ec] using! e)
  rw [lead, smul_def, ec] at int
  exact ⟨_, fun z => leadingCoeff_ne_zero.2 ne (lead.trans (ite_eq_left z)), int⟩

end Ext

theorem IsTube.exists_normal : ∃ E : Ext T, E.IsNormal := by
  obtain ⟨E, full⟩ := exists_full T
  have := E.isDomain H
  let B := Algebra.adjoin k {a : E.A | (∃ g, a ∈ E.deg g) ∧ IsIntegral P.A a}
  have mem {g a} (h : a ∈ E.deg g) (i : IsIntegral P.A a) : a ∈ B := Algebra.subset_adjoin ⟨⟨g, h⟩, i⟩
  let Y := E.X.subring B (E.X.proj_mem_adjoin fun _ h => h.1)
  let N : Ext T :=
    { A := B
      deg := Y.deg
      graded := Y.graded
      ι := E.ι.codRestrict B (P.O.induction (fun _ _ h => mem (E.ι_mem h) isIntegral_algebraMap) fun _ _ a b => by rw [map_add]; exact add_mem a b)
      ι_mem := E.ι_mem
      val := E.val.comp B.val
      val_ι := E.val_ι
      eq_zero h e := Subtype.ext (E.eq_zero h e)
      val_mem := E.val_mem }
  have int : N.ι.IsIntegral := fun a => (Algebra.adjoin_le (S := (integralClosure P.A E.A).restrictScalars k) (fun _ h => h.2) a.2).imp fun q h =>
    ⟨h.1, Subtype.ext ((hom_eval₂ q N.ι.toRingHom B.val.toRingHom a).trans h.2)⟩
  refine ⟨N, N.finite p H int, fun {a b} n u => ?_, fun {g f} h => ?_⟩
  · have ne (z) := mt (N.injective H z b) n
    choose f e using fun z => (u.map (N.germ z).eval.toRingHom).dvd p (ne z)
    replace e : N.val a.val = N.val b.val * f := funext e
    obtain ⟨c, hc, rfl⟩ := full _ f (rational_div (N.val_mem b.mem) ne (e ▸ N.val_mem a.mem))
    have e : b.val.1 * c = a.val.1 := sub_eq_zero.1 (E.eq_zero (sub_mem (E.X.mul_mem b.mem hc (add_sub_cancel ..)) a.mem)
      (by rw [map_sub, map_mul, sub_eq_zero]; exact e.symm))
    have i : IsIntegral B c := (under_iff (R := B) (D := E.A) n e).1 u
    refine ⟨⟨c, mem hc (isIntegral_trans (A := integralClosure P.A E.A) c ?_)⟩, Subtype.ext e.symm⟩
    exact i.map_of_comp_eq (B.val.toRingHom.codRestrict (integralClosure P.A E.A) fun a =>
      Algebra.adjoin_le (S := (integralClosure P.A E.A).restrictScalars k) (fun _ h => h.2) a.2) (.id _) rfl
  · obtain ⟨a, ha, rfl⟩ := full g f h
    obtain ⟨t, n, i⟩ := E.exists_integral p H ⟨g, a, ha⟩
    have m := E.X.mul_mem (E.ι_mem t.mem) ha rfl
    exact ⟨N.map.form t, fun z => n (congrArg Subtype.val z), ⟨_, mem m i⟩, m, (map_mul E.val (E.ι t.val) a).symm⟩

end ArthurParameters.Carrier.Germs
