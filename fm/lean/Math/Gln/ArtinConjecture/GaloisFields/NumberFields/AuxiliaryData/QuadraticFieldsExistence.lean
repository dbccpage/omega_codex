import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties

set_option autoImplicit false

open scoped NumberField Pointwise
open DworkFamily.St

noncomputable section
namespace ArtinGaloisProofs.FinitelyManyRamified

theorem exists_nat_mem (d : Zb) (hd : d ≠ 0) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ P : Ideal Zb, d ∈ P → (c : Zb) ∈ P := by
  have hint : IsIntegral ℤ d := Algebra.IsIntegral.isIntegral d
  have hne : (Ideal.span {d}).comap (algebraMap ℤ Zb) ≠ ⊥ :=
    Ideal.comap_ne_bot_of_integral_mem hd (Ideal.mem_span_singleton_self d) hint
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨z.natAbs, Int.natAbs_ne_zero.mpr hz0, fun P hP => ?_⟩
  have h : (z : Zb) ∈ P := by
    have : algebraMap ℤ Zb z ∈ Ideal.span {d} := Ideal.mem_comap.mp hz
    exact (Ideal.span_singleton_le_iff_mem (I := P)).mpr hP (by simpa using this)
  rcases Int.natAbs_eq z with e | e <;> rw [e] at h
  · simpa using h
  · simpa using h

theorem finite_ramified (F : Fld) (hF : FiniteDimensional ℚ F) :
    {l : ℕ | l.Prime ∧ ¬ ArtinGalois.Data.UnrIn F l}.Finite := by
  classical
  let b := Module.finBasis ℚ F
  have hsc : ∀ i, ∃ m : ℤ, m ≠ 0 ∧ IsIntegral ℤ (m • ((b i : F) : Qb)) := by
    intro i
    have ha : IsAlgebraic ℤ ((b i : F) : Qb) :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).mpr (Algebra.IsAlgebraic.isAlgebraic _)
    exact ha.exists_integral_multiple
  choose m hm hint using hsc
  let U : Finset Qb := Finset.univ.biUnion fun i =>
    ((minpoly ℚ (m i • ((b i : F) : Qb))).map (algebraMap ℚ Qb)).roots.toFinset
  have hU : ∀ (σ : AbsGaloisRat) i, σ (m i • ((b i : F) : Qb)) ∈ U := by
    intro σ i
    simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, Multiset.mem_toFinset]
    refine ⟨i, ?_⟩
    rw [Polynomial.mem_roots_map (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)),
      ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  let W : Finset Zb := ((U ×ˢ U).preimage (fun x : Zb × Zb => ((x.1 : Qb), (x.2 : Qb)))
    (by
      intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (NumberField.RingOfIntegers.ext h.1) (NumberField.RingOfIntegers.ext h.2))).image
    (fun x => x.1 - x.2) |>.erase 0
  have hW : ∀ d ∈ W, ∃ c : ℕ, c ≠ 0 ∧ ∀ P : Ideal Zb, d ∈ P → (c : Zb) ∈ P :=
    fun d hd => exists_nat_mem d (Finset.ne_of_mem_erase hd)
  choose c hc0 hcP using hW
  refine (W.attach.biUnion fun d => (c d.1 d.2).divisors).finite_toSet.subset ?_
  rintro l ⟨hl, hun⟩
  by_contra hgood
  apply hun
  intro P hP hlP g hg σ x hx
  have key : ∀ i, g (σ (m i • ((b i : F) : Qb))) = σ (m i • ((b i : F) : Qb)) := by
    intro i
    by_contra hne
    let y : Zb := ⟨σ (m i • ((b i : F) : Qb)),
      (hint i).map (σ.toAlgHom.restrictScalars ℤ)⟩
    have hd : g • y - y ∈ W := by
      refine Finset.mem_erase.mpr ⟨fun h => hne ?_, Finset.mem_image.mpr ⟨(g • y, y), ?_, rfl⟩⟩
      · exact congrArg Subtype.val (sub_eq_zero.mp h)
      · exact Finset.mem_preimage.mpr (Finset.mem_product.mpr ⟨hU (g * σ) i, hU σ i⟩)
    have hdP : g • y - y ∈ P := hg y
    have hcm := hcP _ hd P hdP
    apply hgood
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]
    refine ⟨⟨_, hd⟩, Finset.mem_attach _ _, Nat.mem_divisors.mpr ⟨?_, hc0 _ hd⟩⟩
    by_contra hnd
    have hcop : Nat.Coprime l (c _ hd) := hl.coprime_iff_not_dvd.mpr hnd
    obtain ⟨u, v, huv⟩ := Nat.Coprime.cast (R := Zb) hcop
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one, ← huv]
    exact P.add_mem (P.mul_mem_left _ hlP) (P.mul_mem_left _ hcm)
  have key' : ∀ i, g (σ ((b i : F) : Qb)) = σ ((b i : F) : Qb) := by
    intro i
    have h := key i
    simp only [map_zsmul] at h
    exact smul_right_injective Qb (hm i) h
  have hlin : (g.toLinearMap ∘ₗ σ.toLinearMap) ∘ₗ F.val.toLinearMap = σ.toLinearMap ∘ₗ F.val.toLinearMap :=
    b.ext fun i => key' i
  exact LinearMap.congr_fun hlin ⟨x, hx⟩

end ArtinGaloisProofs.FinitelyManyRamified

namespace ArtinGalois.BNodes2
open ArtinGalois.Data

theorem splitUnramifiedFieldOfChebotarev_holds : SplitUnramifiedFieldOfChebotarev := by
  intro _ d1 S hS
  have hbad := ArtinGaloisProofs.FinitelyManyRamified.finite_ramified d1.L d1.fdL
  have h0 : 8 * S.prod id ≠ 0 :=
    mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun l hl => (hS l hl).ne_zero)
  have : NeZero (8 * S.prod id) := ⟨h0⟩
  have pick : ∀ (a : ZMod (8 * S.prod id)), IsUnit a → ∀ T : Finset ℕ,
      ∃ l : ℕ, l.Prime ∧ (l : ZMod (8 * S.prod id)) = a ∧ UnrIn d1.L l ∧ l ∉ T := by
    intro a ha T
    obtain ⟨l, ⟨hl, hla⟩, hlB⟩ :=
      ((Nat.infinite_setOfPred_prime_and_eq_mod ha).sdiff (hbad.union T.finite_toSet)).nonempty
    refine ⟨l, hl, hla, ?_, fun h => hlB (Or.inr h)⟩
    by_contra h
    exact hlB (Or.inl ⟨hl, h⟩)
  obtain ⟨q1, hq1, cq1, uq1, -⟩ := pick (-1) isUnit_one.neg ∅
  obtain ⟨q2, hq2, cq2, uq2, dq2⟩ := pick (-1) isUnit_one.neg {q1}
  obtain ⟨l1, hl1, cl1, ul1, dl1⟩ := pick 1 isUnit_one {q1, q2}
  obtain ⟨l2, hl2, cl2, ul2, dl2⟩ := pick 1 isUnit_one {q1, q2, l1}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at dq2 dl1 dl2
  refine ⟨{ S := S, prime_of_mem_S := hS, q1 := q1, q2 := q2, l1 := l1, l2 := l2,
            prime := ⟨hq1, hq2, hl1, hl2⟩
            distinct := ?_
            unr := ?_
            cong := ⟨cq1, cq2, cl1, cl2⟩ }, rfl⟩
  · simp [Ne.symm dq2, Ne.symm dl1.1, Ne.symm dl1.2, Ne.symm dl2.1, Ne.symm dl2.2.1, Ne.symm dl2.2.2]
  · simp [uq1, uq2, ul1, ul2]

end ArtinGalois.BNodes2
