import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Evaluation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.DegreesDigitsReciprocityWeil
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.EF.MC.Ints
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Function
variable (p : ℕ) [Fact p.Prime] (O : Type) {O' : Type} [CommRing O] [IsCNL O] [Ints p O] [CommRing O']

section
include p
theorem isDomain : IsDomain O := (inj (p := p)).isDomain _
theorem charZero : CharZero O := (e (p := p)).charZero
end
variable {p O}

theorem norm_p : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one

theorem norm_le_of_bdd (f : O' →+* ℂ_[p]) (h : ∃ M : ℝ, ∀ a, ‖f a‖ ≤ M) (a) : ‖f a‖ ≤ 1 := le_of_not_gt fun l => by
  obtain ⟨M, h⟩ := h
  obtain ⟨n, k⟩ := pow_unbounded_of_one_lt M l
  exact k.not_ge (by simpa using h (a ^ n))

theorem norm_le (a : O) : ‖e (p := p) a‖ ≤ 1 := norm_le_of_bdd _ point.bdd a

theorem dvd_pow [IsDomain O'] [IsLocalRing O'] [IsPrincipalIdealRing O'] {a b : O'} (h : a ≠ 0) (m : b ∈ maximalIdeal O') : ∃ n, a ∣ b ^ n := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.mem_radical_iff, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  exact fun P k => (eq_maximalIdeal (k.2.isMaximal (ne_bot_of_le_ne_bot (by simpa) k.1))).ge m

theorem norm_lt_of_le [IsDomain O'] [IsLocalRing O'] [IsPrincipalIdealRing O'] (f : O' →+* ℂ_[p]) (h : ∀ a, ‖f a‖ ≤ 1) (a) (m : a ∈ maximalIdeal O') : ‖f a‖ < 1 := by
  have := f.charZero
  obtain ⟨n, c, k⟩ := dvd_pow (NeZero.ne (p : O')) m
  refine lt_of_pow_lt_pow_left₀ n zero_le_one ?_
  rw [← norm_pow, ← map_pow, k, map_mul, norm_mul, map_natCast, one_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (h c)).trans_lt norm_p

theorem norm_lt_iff {a : O} : ‖e (p := p) a‖ < 1 ↔ a ∈ maximalIdeal O := by
  have := isDomain p O
  have := pid p (O := O)
  refine ⟨fun l u => ?_, norm_lt_of_le _ norm_le a⟩
  obtain ⟨b, k⟩ := u.exists_right_inv
  exact ((mul_le_of_le_one_right (norm_nonneg _) (norm_le (p := p) b)).trans_lt l).ne (by rw [← norm_mul, ← map_mul, k, map_one, norm_one])

variable (p O)

theorem p_mem : (p : O) ∈ maximalIdeal O := (norm_lt_iff (p := p)).1 (by rw [map_natCast]; exact norm_p)

theorem isDiscreteValuationRing_integers₂ : @IsDiscreteValuationRing O _ (isDomain p O) :=
  have := isDomain p O; have := charZero p O; have := pid p (O := O)
  { not_a_field' h := NeZero.ne (p : O) (h.le (p_mem p O)) }

variable {O}

theorem exists_digit (a : O) : ∃ u : Blk.Unr p, u.1 ∈ Blk.digits p ∧ a - unr u ∈ maximalIdeal O := by
  obtain ⟨x, h⟩ : ∃ x : PadicAlgCl p, dist (e (p := p) a) x < 1 := UniformSpace.Completion.denseRange_coe.exists_dist_lt _ one_pos
  obtain ⟨y, m, k⟩ := ArtinSoluble.L.Blk.WeilDegreesDigits.exists_digit (x := x) (by
    simpa using (dist_triangle_max 0 (e (p := p) a) x).trans (max_le (by simpa using norm_le a) h.le))
  refine ⟨⟨y, Algebra.subset_adjoin m⟩, m, (norm_lt_iff (p := p)).1 ?_⟩
  rw [map_sub, e_unr, ← dist_eq_norm]
  exact (dist_triangle_max _ (x : ℂ_[p]) _).trans_lt (max_lt h (by rwa [UniformSpace.Completion.dist_eq, dist_eq_norm]))

variable {p}

theorem exists_of_finite [IsDedekindDomain O'] [Algebra O O'] [Module.Finite O O'] (f : O' →+* ℂ_[p]) (hf : Injective f) (h : ∀ a, f (algebraMap O O' a) = e a) :
    ∃ (_ : IsCNL O') (_ : Ints p O'), e = f := by
  have c := isCNL_of_finite_of_isDomain (algebraMap O O') (RingHom.finite_algebraMap.2 ‹_›)
  obtain ⟨n, b, s⟩ := Module.Finite.exists_fin (R := O) (M := O')
  have le := norm_le_of_bdd f ⟨∑ i, ‖f (b i)‖, fun a => by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 (s.ge (x := a) trivial)
    simp only [map_sum, Algebra.smul_def, map_mul, h]
    exact norm_sum_le_of_le _ fun i _ => (norm_mul ..).trans_le (mul_le_of_le_one_left (norm_nonneg _) (norm_le _))⟩
  exact ⟨c, ⟨f, (algebraMap O O').comp unr, isPoint_of_norm le (norm_lt_of_le f le), hf, inferInstance, fun a => (h _).trans (e_unr a)⟩, rfl⟩

section
variable [IsCNL O'] [Ints p O'] {i : O →+* O'} (he : (e (p := p)).comp i = e)
include he

theorem e_map (a) : e (p := p) (i a) = e a := RingHom.congr_fun he a
theorem injective : Injective i := fun a b h => inj (p := p) (by rw [← e_map he, h, e_map he])
theorem isLocalHom : IsLocalHom i := ⟨fun a => by simp only [← notMem_maximalIdeal, ← norm_lt_iff (p := p), e_map he, imp_self]⟩
theorem comp_unr : i.comp (unr (p := p)) = unr := RingHom.ext fun a => inj (p := p) (by rw [RingHom.comp_apply, e_map he, e_unr, e_unr])

theorem residue_onto : Surjective ((residue O').comp i) := residue_surjective.forall.2 fun a =>
  let ⟨u, _, h⟩ := exists_digit p a; ⟨unr u, (Ideal.Quotient.eq.2 (by rwa [← comp_unr he] at h)).symm⟩

theorem finite : i.Finite := by
  have := isLocalHom he; have := isDomain p O'; have := charZero p O'; have := pid p (O := O')
  refine finite_of_radical (maximalIdeal O) i (le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (map_maximalIdeal_le i)) fun a m => ?_) (residue_onto he)
  exact (dvd_pow (NeZero.ne (p : O')) m).imp fun n h => Ideal.mem_of_dvd _ h (by simpa using Ideal.mem_map_of_mem i (p_mem p O))

theorem free : letI := i.toAlgebra; Module.Free O O' := by
  let := i.toAlgebra
  have := isDomain p O; have := isDomain p O'; have := pid p (O := O)
  have : Module.Finite O O' := finite he
  have := (faithfulSMul_iff_algebraMap_injective O O').2 (injective he)
  infer_instance
end

theorem exists_larger {s : Set ℂ_[p]} (fin : s.Finite) (int : ∀ z ∈ s, (e (O := O)).IsIntegralElem z) :
    ∃ (O' : Type) (_ : CommRing O') (_ : IsCNL O') (_ : PComplete p O') (_ : Ints p O') (i : O →+* O') (_ : IsLocalHom i),
      (e (p := p)).comp i = e ∧ ∀ z ∈ s, ∃ a : O', e a = z := by
  have := isDomain p O; have := charZero p O; have := pid p (O := O)
  have key {C : Type} [Field C] (g : O →+* C) (hg : Injective g) {s : Set C} (fin : Finite s) (int : ∀ z ∈ s, g.IsIntegralElem z) :
      ∃ (O' : Type) (_ : CommRing O') (_ : IsDedekindDomain O') (_ : Algebra O O') (_ : Module.Finite O O') (f : O' →+* C),
        Injective f ∧ (∀ a, f (algebraMap O O' a) = g a) ∧ s ⊆ .range f := by
    let := g.toAlgebra
    have := (faithfulSMul_iff_algebraMap_injective O C).2 hg
    let := FractionRing.liftAlgebra O C
    let L := IntermediateField.adjoin (FractionRing O) s
    have : FiniteDimensional (FractionRing O) L := IntermediateField.finiteDimensional_adjoin fun z m => IsIntegral.tower_top (R := O) (int z m)
    exact ⟨integralClosure O L, _, integralClosure.isDedekindDomain O (FractionRing O) L, inferInstance, IsIntegralClosure.finite O (FractionRing O) L _,
      L.val.toRingHom.comp (integralClosure O L).val.toRingHom, Subtype.val_injective.comp Subtype.val_injective, fun _ => rfl, fun z m =>
      ⟨⟨⟨z, IntermediateField.subset_adjoin _ _ m⟩, IntermediateField.coe_isIntegral_iff.1 (int z m)⟩, rfl⟩⟩
  obtain ⟨O', _, _, _, _, f, hf, h, sub⟩ := key e inj fin int
  obtain ⟨c, I, rfl⟩ := exists_of_finite f hf h
  exact ⟨O', _, c, .of_mem (maximalIdeal _) (p_mem p O'), I, algebraMap O O', isLocalHom (RingHom.ext h), RingHom.ext h, sub⟩

theorem exists_splits {P : Polynomial O} (m : P.Monic) :
    ∃ (O' : Type) (_ : CommRing O') (_ : IsCNL O') (_ : PComplete p O') (_ : Ints p O') (i : O →+* O') (_ : IsLocalHom i), (e (p := p)).comp i = e ∧ (P.map i).Splits := by
  obtain ⟨O', _, c, k, I, i, l, he, s⟩ := exists_larger (P.map (e (p := p))).roots.finite_toSet fun z h =>
    ⟨P, m, (Polynomial.eval_map ..).symm.trans (Polynomial.isRoot_of_mem_roots h)⟩
  exact ⟨O', _, c, k, I, i, l, he, .of_splits_map_of_injective (inj (p := p)) (IsAlgClosed.splits _) (by rw [Polynomial.map_map, he]; exact s)⟩

end ArtinAllFields.EF.MC.Ints
