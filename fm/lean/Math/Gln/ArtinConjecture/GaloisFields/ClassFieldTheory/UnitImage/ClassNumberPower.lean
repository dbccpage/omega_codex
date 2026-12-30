import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.GlobalArtinMap
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedZpCharacter
open CharactersWithLocalConditions WeilDeligneTheory
set_option linter.unusedSectionVars false
variable {k : Fld} [NumberField k] {A : Type} [CommGroup A] [TopologicalSpace A] [T2Space A]
  [IsTopologicalGroup A]

lemma exists_gen (v : HeightOneSpectrum (𝓞 k)) :
    ∃ α : 𝓞 k, Ideal.span {α} = v.asIdeal ^ classNumber k := by
  have hI : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 k)) := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  have hJ : v.asIdeal ^ classNumber k ∈ nonZeroDivisors (Ideal (𝓞 k)) := pow_mem hI _
  have hp : (v.asIdeal ^ classNumber k).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff hJ]
    have : (⟨v.asIdeal ^ classNumber k, hJ⟩ : nonZeroDivisors (Ideal (𝓞 k))) =
        ⟨v.asIdeal, hI⟩ ^ classNumber k := rfl
    rw [this, map_pow]
    exact pow_card_eq_one
  obtain ⟨α, hα⟩ := hp.principal
  exact ⟨α, hα.symm⟩

lemma withZero_eq_exp_of_le_of_not_le {x : WithZero (Multiplicative ℤ)} {n : ℤ} (h1 : x ≤ WithZero.exp n) (h2 : ¬ x ≤ WithZero.exp (n - 1)) :
    x = WithZero.exp n := by
  have hx : x ≠ 0 := by rintro rfl; exact h2 zero_le
  rw [← WithZero.exp_log hx] at h1 h2 ⊢
  rw [WithZero.exp_le_exp] at h1 h2
  rw [show WithZero.log x = n by omega]

lemma val_at {α : 𝓞 k} {v : HeightOneSpectrum (𝓞 k)} (hα : Ideal.span {α} = v.asIdeal ^ classNumber k) :
    Valued.v (((α : k)) : v.adicCompletion k) = WithZero.exp (-(classNumber k : ℤ)) := by
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap]
  have m : α ∈ v.asIdeal ^ classNumber k := hα ▸ Ideal.mem_span_singleton_self α
  refine withZero_eq_exp_of_le_of_not_le ((v.intValuation_le_pow_iff_mem α _).2 m) fun h => ?_
  have h' : v.intValuation α ≤ WithZero.exp (-((classNumber k + 1 : ℕ) : ℤ)) := by
    rw [show (-((classNumber k + 1 : ℕ) : ℤ)) = -(classNumber k : ℤ) - 1 by push_cast; ring]; exact h
  have m2 := (v.intValuation_le_pow_iff_mem α _).1 h'
  have : v.asIdeal ^ classNumber k ≤ v.asIdeal ^ (classNumber k + 1) := by
    rw [← hα, Ideal.span_singleton_le_iff_mem]; exact m2
  exact (Ideal.pow_succ_lt_pow v.ne_bot (classNumber k)).not_ge this

lemma val_ne {α : 𝓞 k} {v : HeightOneSpectrum (𝓞 k)} (hα : Ideal.span {α} = v.asIdeal ^ classNumber k)
    {w : HeightOneSpectrum (𝓞 k)} (hw : w ≠ v) : Valued.v (((α : k)) : w.adicCompletion k) = 1 := by
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', RingOfIntegers.coe_eq_algebraMap]
  refine le_antisymm (w.valuation_le_one α) (not_lt.1 fun h => hw ?_)
  rw [HeightOneSpectrum.valuation_lt_one_iff_mem] at h
  have h1 : v.asIdeal ^ classNumber k ≤ w.asIdeal := by
    rw [← hα, Ideal.span_singleton_le_iff_mem]; exact h
  have h2 : v.asIdeal ≤ w.asIdeal := w.isPrime.le_of_pow_le h1
  exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top h2).symm


lemma phi_inf [IsTotallyComplex k] (x) : globalArtinMap₂ k (x, 1) = 1 := by
  have : IsEmpty {w : InfinitePlace k // w.IsReal} :=
    ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) w.2⟩
  obtain ⟨x, z⟩ := x
  rw [Subsingleton.elim x 1]
  exact (WeilDeligneTheory.F.globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.2.2 z

lemma nu_fin_units (F : Ab (Gal k) →* A) (hFc : Continuous F)
    (hF : ∀ P : Ideal Zb, P.IsMaximal → ∀ g : Gal k, (g : G) ∈ Ine P → F (toAb g) = 1)
    (a : IdeleGroup₄ k) (h1 : a.1 = 1)
    (h2 : ∀ w, Valued.v ((WeilDeligneTheory.evI w a : (w.adicCompletion k)ˣ) : w.adicCompletion k) = 1) : nu F a = 1 := by
  have ht := WeilDeligneTheory.F.tends_prod a
  have e : ((1, a.2) : IdeleGroup₄ k) = a := Prod.ext h1.symm rfl
  rw [e] at ht
  have hZ : IsClosed {x : IdeleGroup₄ k | nu F x = 1} := isClosed_eq (nu_cont hFc) continuous_const
  exact hZ.mem_of_tendsto ht (Eventually.of_forall fun S => by
    show nu F _ = 1
    rw [map_prod]; exact Finset.prod_eq_one fun w _ => nu_unit F hF w _ (h2 w))

lemma nu_pi [IsTotallyComplex k] (F : Ab (Gal k) →* A) (hFc : Continuous F)
    (hF : ∀ P : Ideal Zb, P.IsMaximal → ∀ g : Gal k, (g : G) ∈ Ine P → F (toAb g) = 1)
    (v : HeightOneSpectrum (𝓞 k)) :
    ∃ ϖ : (v.adicCompletion k)ˣ, WeilDeligneTheory.F.od ϖ = classNumber k ∧ nu F (WeilDeligneTheory.F.atI v ϖ) = 1 := by
  obtain ⟨α, hα⟩ := exists_gen v
  have hα0 : (α : k) ≠ 0 := by
    rintro h
    have : α = 0 := by exact_mod_cast h
    rw [this, Ideal.span_singleton_zero] at hα
    exact pow_ne_zero _ v.ne_bot hα.symm
  set u : kˣ := Units.mk0 (α : k) hα0
  set ϖ := WeilDeligneTheory.evI v (principalIdele₄ k u)
  refine ⟨ϖ, WeilDeligneTheory.F.completion_ord_eq_iff.2 (val_at hα), ?_⟩
  set c : IdeleGroup₄ k := (1, (principalIdele₄ k u).2)
  have hc : nu F c = 1 := by
    have e : principalIdele₄ k u = ((principalIdele₄ k u).1, 1) * c := Prod.ext (mul_one _).symm (one_mul _).symm
    have h0 : nu F (principalIdele₄ k u) = 1 := by
      show F (globalArtinMap₂ k _) = 1; rw [(ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.1 u, map_one]
    rw [e, map_mul] at h0
    have h3 : nu F ((principalIdele₄ k u).1, 1) = 1 := by show F (globalArtinMap₂ k _) = 1; rw [phi_inf, map_one]
    rwa [h3, one_mul] at h0
  have hb : nu F (c * (WeilDeligneTheory.F.atI v ϖ)⁻¹) = 1 := by
    refine nu_fin_units F hFc hF _ ?_ fun w => ?_
    · show (1 : _) * ((WeilDeligneTheory.F.atI v ϖ)⁻¹).1 = 1
      rw [one_mul, Prod.fst_inv, (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele v ϖ).1, inv_one]
    · rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      by_cases hwv : w = v
      · subst hwv
        have h1 : ((WeilDeligneTheory.evI w (WeilDeligneTheory.F.atI w ϖ) : (w.adicCompletion k)ˣ) : w.adicCompletion k) =
            (ϖ : w.adicCompletion k) := (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele w ϖ).2.1
        have h2 : ((WeilDeligneTheory.evI w c : (w.adicCompletion k)ˣ) : w.adicCompletion k) = (ϖ : w.adicCompletion k) := rfl
        rw [h1, h2, mul_inv_cancel₀ ϖ.ne_zero, map_one]
      · have h1 : ((WeilDeligneTheory.evI w (WeilDeligneTheory.F.atI v ϖ) : (w.adicCompletion k)ˣ) : w.adicCompletion k) = 1 :=
          (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele v ϖ).2.2 w hwv
        have h2 : ((WeilDeligneTheory.evI w c : (w.adicCompletion k)ˣ) : w.adicCompletion k) = ((α : k) : w.adicCompletion k) := rfl
        rw [h1, h2, inv_one, mul_one]; exact val_ne hα hwv
  rw [map_mul, map_inv, hc, one_mul, inv_eq_one] at hb
  exact hb

end ArtinGaloisProofs.UnramifiedZpCharacter
