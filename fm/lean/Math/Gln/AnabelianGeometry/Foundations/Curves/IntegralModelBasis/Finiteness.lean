import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.Statement
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.FiniteOverRationalField
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
namespace LtL_M1b_FN

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem sep {k L : Type} [Field k] [Field L] [Algebra k L] (u : L) (hu : Transcendental k u)
    [FiniteDimensional (IntermediateField.adjoin k ({u} : Set L)) L] :
    ∃ (n : ℕ) (s : Fin n → L), (∀ j, s j ∈ separableClosure (IntermediateField.adjoin k ({u} : Set L)) L ∧
      IsIntegral (Algebra.adjoin k ({u} : Set L)) (s j)) ∧
      ∀ x : L, x ∈ separableClosure (IntermediateField.adjoin k ({u} : Set L)) L →
        IsIntegral (Algebra.adjoin k ({u} : Set L)) x →
          x ∈ Submodule.span (Algebra.adjoin k ({u} : Set L)) (Set.range s) := by
  set K := IntermediateField.adjoin k ({u} : Set L)
  set A := Algebra.adjoin k ({u} : Set L)
  set S := separableClosure K L
  let e := Polynomial.algEquivOfTranscendental k u hu
  have : IsIntegrallyClosed A := IsIntegrallyClosed.of_equiv e.toRingEquiv
  have : IsNoetherianRing A := isNoetherianRing_of_ringEquiv _ e.toRingEquiv
  have : IsScalarTower A S L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hfin := IsIntegralClosure.finite A K S (integralClosure A S)
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := integralClosure A S)
  let f : integralClosure A S →ₗ[A] L :=
    ((IsScalarTower.toAlgHom A S L).comp (integralClosure A S).val).toLinearMap
  refine ⟨n, fun j => ((s j : S) : L), fun j => ⟨(s j : S).2, ?_⟩, fun x hxS hx => ?_⟩
  · exact (s j).2.map (IsScalarTower.toAlgHom A S L)
  · have hxi : IsIntegral A (⟨x, hxS⟩ : S) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom A S L) (algebraMap S L).injective).1 hx
    have hmem : (⟨⟨x, hxS⟩, hxi⟩ : integralClosure A S) ∈ Submodule.span A (Set.range s) := by
      rw [hs]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
    have h2 := congrArg f hc
    rw [map_sum] at h2
    have h3 : f ⟨⟨x, hxS⟩, hxi⟩ = x := rfl
    rw [h3] at h2
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, ?_⟩
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    rfl

end LtL_M1b_FN
namespace LtL_M1b_FN2

theorem pow_mem {k L : Type} [Field k] [Field L] [Algebra k L] (u : L) (p e : ℕ) [ExpChar L p] (m : ℕ) :
    u ^ m ∈ Submodule.span ((Algebra.adjoin k ({u} : Set L)).toSubring.map (iterateFrobenius L p e))
      (Set.range fun r : Fin (p ^ e) => u ^ (r : ℕ)) := by
  have hq : 0 < p ^ e := pow_pos (expChar_pos L p) e
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < p ^ e
    · exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
    · push Not at hm
      have h1 := ih (m - p ^ e) (by omega)
      have hu : u ^ p ^ e ∈ (Algebra.adjoin k ({u} : Set L)).toSubring.map (iterateFrobenius L p e) :=
        ⟨u, Algebra.subset_adjoin (Set.mem_singleton u), by rw [iterateFrobenius_def]⟩
      have h2 := Submodule.smul_mem _ (⟨_, hu⟩ : (Algebra.adjoin k ({u} : Set L)).toSubring.map
        (iterateFrobenius L p e)) h1
      have h3 : u ^ m = u ^ p ^ e * u ^ (m - p ^ e) := by rw [← pow_add]; congr 1; omega
      rw [h3]; exact h2

theorem adj_mem {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (u : L) (p e : ℕ) [ExpChar L p]
    (a : L) (ha : a ∈ Algebra.adjoin k ({u} : Set L)) :
    a ∈ Submodule.span ((Algebra.adjoin k ({u} : Set L)).toSubring.map (iterateFrobenius L p e))
      (Set.range fun r : Fin (p ^ e) => u ^ (r : ℕ)) := by
  have hq : 0 < p ^ e := pow_pos (expChar_pos L p) e
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨P, rfl⟩ := ha
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (P.coeff i) hq
  have hc : algebraMap k L (P.coeff i) ∈ (Algebra.adjoin k ({u} : Set L)).toSubring.map (iterateFrobenius L p e) :=
    ⟨algebraMap k L d, Subalgebra.algebraMap_mem _ d, by rw [iterateFrobenius_def, ← map_pow, hd]⟩
  have h2 := Submodule.smul_mem _ (⟨_, hc⟩ : (Algebra.adjoin k ({u} : Set L)).toSubring.map
        (iterateFrobenius L p e)) (pow_mem (k := k) u p e i)
  rw [Algebra.smul_def]
  exact h2

end LtL_M1b_FN2

namespace LtL_M1b_FN3

theorem exists_spanning_integral_elements {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (u : L) (hu : Transcendental k u)
    [FiniteDimensional (IntermediateField.adjoin k ({u} : Set L)) L] :
    ∃ (n : ℕ) (y : Fin n → L), (∀ i, IsIntegral (Algebra.adjoin k ({u} : Set L)) (y i)) ∧
      ∀ x : L, IsIntegral (Algebra.adjoin k ({u} : Set L)) x →
        ∃ Q : Fin n → Polynomial k, x = ∑ i, Polynomial.aeval u (Q i) * y i := by
  set K := IntermediateField.adjoin k ({u} : Set L)
  set A := Algebra.adjoin k ({u} : Set L)
  obtain ⟨p, hp⟩ := ExpChar.exists k
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap k L).injective p
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  set S := separableClosure K L
  have : ExpChar S p := expChar_of_injective_algebraMap (algebraMap K S).injective p
  have : FiniteDimensional S L := Module.Finite.right K S L
  set e := IsPurelyInseparable.exponent S L
  have hpow : ∀ x : L, x ^ p ^ e ∈ S := fun x => by
    obtain ⟨y, hy⟩ := IsPurelyInseparable.exponent_def' (K := S) (L := L) p x
    rw [← hy]; exact y.2
  obtain ⟨n, s, hs1, hs2⟩ := LtL_M1b_FN.sep u hu
  set φ := iterateFrobenius L p e
  set R' := A.toSubring.map φ
  let g : Fin n × Fin (p ^ e) → L := fun jr => u ^ (jr.2 : ℕ) * s jr.1
  set M' : Submodule R' L := Submodule.span R' (Set.range g)
  have hR' : IsNoetherianRing R' := by
    have e1 := Polynomial.algEquivOfTranscendental k u hu
    have : IsNoetherianRing A := isNoetherianRing_of_ringEquiv _ e1.toRingEquiv
    exact isNoetherianRing_of_ringEquiv _ (A.toSubring.equivMapOfInjective φ φ.injective)
  have hM' : IsNoetherian R' M' := isNoetherian_of_fg_of_noetherian M' (Submodule.fg_span (Set.finite_range g))
  have hmulg : ∀ a ∈ A, ∀ jr, a * g jr ∈ M' := by
    intro a ha jr
    have h1 := LtL_M1b_FN2.adj_mem u p e (a * u ^ (jr.2 : ℕ))
      (mul_mem ha (pow_mem (Algebra.subset_adjoin (Set.mem_singleton u)) _))
    let f : L →ₗ[R'] L :=
      { toFun := fun z => z * s jr.1
        map_add' := fun z w => add_mul z w _
        map_smul' := fun c z => smul_mul_assoc c z _ }
    have h2 := Submodule.mem_map_of_mem (f := f) h1
    rw [Submodule.map_span] at h2
    have h3 : a * g jr = f (a * u ^ (jr.2 : ℕ)) := by simp only [f, g, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
    rw [h3]
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨(jr.1, r), rfl⟩
  have hmul : ∀ a ∈ A, ∀ y ∈ M', a * y ∈ M' := by
    intro a ha y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨jr, rfl⟩ := hy; exact hmulg a ha jr
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  have hSM : ∀ y ∈ Submodule.span A (Set.range s), y ∈ M' := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      have h0 : s j = g (j, ⟨0, pow_pos (expChar_pos L p) e⟩) := by simp [g]
      rw [h0]; exact Submodule.subset_span ⟨_, rfl⟩
    | zero => exact zero_mem _
    | add y z _ _ h1 h2 => exact add_mem h1 h2
    | smul a y _ h => exact hmul a a.2 y h
  set N : Submodule R' L := Submodule.span R' (φ '' {x : L | IsIntegral A x})
  have hNM : N ≤ M' := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    apply hSM
    have hxq : φ x = x ^ p ^ e := by show iterateFrobenius L p e x = _; rw [iterateFrobenius_def]
    rw [hxq]
    exact hs2 _ (hpow x) (IsIntegral.pow hx _)
  have hNfg : N.FG := isNoetherian_submodule.1 hM' N hNM
  obtain ⟨T, hT, hTeq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hNfg
  have hpre : ∀ t : T, ∃ b, IsIntegral A b ∧ φ b = t := fun t => by
    obtain ⟨b, hb, h⟩ := hT t.2
    exact ⟨b, hb, h⟩
  choose bb hbb using hpre
  refine ⟨T.card, fun i => bb (T.equivFin.symm i), fun i => (hbb _).1, fun x hx => ?_⟩
  have hφx : φ x ∈ Submodule.span R' (T : Set L) := by
    rw [← hTeq]; exact Submodule.subset_span ⟨x, hx, rfl⟩
  rw [Submodule.mem_span_finset] at hφx
  obtain ⟨c, -, hc⟩ := hφx
  have hc' : ∀ t : L, ∃ a, a ∈ A ∧ φ a = (c t : L) := fun t => by
    obtain ⟨a, ha, h⟩ := (c t).2
    exact ⟨a, ha, h⟩
  choose aa haa using hc'
  have hcoef : ∀ t : L, ∃ Q : Polynomial k, Polynomial.aeval u Q = aa t := fun t => by
    have h : aa t ∈ Algebra.adjoin k ({u} : Set L) := (haa t).1
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    obtain ⟨Q, hQ⟩ := h
    exact ⟨Q, hQ⟩
  choose QQ hQQ using hcoef
  refine ⟨fun i => QQ (T.equivFin.symm i), ?_⟩
  apply φ.injective
  rw [map_sum, ← hc, ← Finset.sum_coe_sort T]
  refine Fintype.sum_equiv T.equivFin _ _ (fun t => ?_)
  simp only [Equiv.symm_apply_apply, map_mul, hQQ, (haa _).2, (hbb t).2]
  rfl

end LtL_M1b_FN3

section H
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem transcendental_red_parameter₂ {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (i : Fin M.n) : Transcendental κ (M.red i M.t) := by
  intro halg
  obtain ⟨c', hc'⟩ := (M.rd i).1.2.2 _ halg
  obtain ⟨c, rfl⟩ := b.ok.2.1 c'
  have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
  have h1 := hG.2 c c.2
  have h0 := hG.2 0 (zero_mem _)
  rw [map_zero, sub_zero] at h0
  have ht : M.t ∈ M.V i := (M.V i).valuation_le_one_iff _ |>.1 (le_of_eq h0)
  have hc : algebraMap Ω F c ∈ M.V i := (hG.1 c).2 c.2
  have hu : IsUnit (⟨M.t - algebraMap Ω F c, sub_mem ht hc⟩ : M.V i) :=
    ((M.V i).valuation_eq_one_iff _).2 h1
  have hR := (hu.map (M.R i)).ne_zero
  apply hR
  have e1 : (⟨M.t - algebraMap Ω F c, sub_mem ht hc⟩ : M.V i) = ⟨M.t, ht⟩ - ⟨algebraMap Ω F c, hc⟩ := rfl
  rw [e1, map_sub, (M.rd i).2.2.2 c hc]
  have e2 : M.red i M.t = M.R i ⟨M.t, ht⟩ := dif_pos ht
  rw [← e2, ← hc', sub_self]

theorem residueIntegralClosureFinite_holds : ResidueIntegralClosureFinite := by
  intro l _ Ω κ F _ _ _ _ b M i
  have : IsAlgClosed κ := b.ok.1.2.1
  have := PadicSections.Y.Fin_fd (M.rd i).1 (transcendental_red_parameter₂ M i)
  exact LtL_M1b_FN3.exists_spanning_integral_elements (M.red i M.t) (transcendental_red_parameter₂ M i)

end H
end PadicSections.G.LocalCurveModels
