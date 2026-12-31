import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.ClassNumberPower
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeFrobeniusValues
open CharactersWithLocalConditions WeilDeligneTheory ArtinGaloisProofs.UnramifiedZpCharacter

set_option linter.unusedSectionVars false
variable {k : Fld} [NumberField k] {A : Type} [CommGroup A] [TopologicalSpace A] [T2Space A]
  [IsTopologicalGroup A]

lemma nu_unit' (F : Ab (Gal k) →* A) (v : HeightOneSpectrum (𝓞 k))
    (hF : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal →
      ∀ g : Gal k, (g : G) ∈ Ine P → F (toAb g) = 1)
    (b : (v.adicCompletion k)ˣ) (hb : Valued.v (b : v.adicCompletion k) = 1) :
    nu F (WeilDeligneTheory.F.atI v b) = 1 := by
  obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over k v
  have hL := WeilDeligneTheory.F.phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr ⟨k, inferInstance, v, P, hP, ho⟩
  obtain ⟨π, hπ⟩ := WeilDeligneTheory.F.ex_pi v
  have hb0 : WeilDeligneTheory.F.od b = 0 := WeilDeligneTheory.F.completion_ord_eq_iff.2 (by rw [neg_zero, WithZero.exp_zero]; exact hb)
  have hu1 : Valued.v ((π * b : (v.adicCompletion k)ˣ) : v.adicCompletion k) = WithZero.exp (-1) :=
    WeilDeligneTheory.F.completion_ord_eq_iff.1 (by rw [WeilDeligneTheory.F.completion_ord_mul, hπ, hb0, add_zero])
  have hu2 : Valued.v ((π : (v.adicCompletion k)ˣ) : v.adicCompletion k) = WithZero.exp (-1) :=
    WeilDeligneTheory.F.completion_ord_eq_iff.1 hπ
  obtain ⟨g1, e1⟩ := WeilDeligneTheory.F.toAb_surj (localArtinMap₂ ⟨k, inferInstance, v, P, hP, ho⟩ (π * b))
  obtain ⟨g2, e2⟩ := WeilDeligneTheory.F.toAb_surj (localArtinMap₂ ⟨k, inferInstance, v, P, hP, ho⟩ π)
  have f1 := hL.1 _ g1 hu1 e1
  have f2 := hL.1 _ g2 hu2 e2
  have e : localArtinMap₂ ⟨k, inferInstance, v, P, hP, ho⟩ b = toAb (g1 * g2⁻¹) := by
    have : b = (π * b) * π⁻¹ := by rw [mul_comm π b, mul_inv_cancel_right]
    rw [this, map_mul, map_inv, e1, e2]; rfl
  have key := (WeilDeligneTheory.F.globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.1 v P hP ho b (WeilDeligneTheory.F.atI v b) (g1 * g2⁻¹)
    (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele v b) e
  show F (globalArtinMap₂ k (WeilDeligneTheory.F.atI v b)) = 1
  rw [key]
  exact hF P hP ho _ (by simpa using mul_inv_mem_inertia_of_isFrob f1 f2)

lemma nu_fin_units' (F : Ab (Gal k) →* A) (hFc : Continuous F) (a : IdeleGroup₄ k) (h1 : a.1 = 1)
    (h2 : ∀ w, WeilDeligneTheory.evI w a = 1 ∨ (Valued.v ((WeilDeligneTheory.evI w a : (w.adicCompletion k)ˣ) : w.adicCompletion k) = 1 ∧
      ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = w.asIdeal →
        ∀ g : Gal k, (g : G) ∈ Ine P → F (toAb g) = 1)) : nu F a = 1 := by
  have ht := WeilDeligneTheory.F.tends_prod a
  have e : ((1, a.2) : IdeleGroup₄ k) = a := Prod.ext h1.symm rfl
  rw [e] at ht
  have hZ : IsClosed {x : IdeleGroup₄ k | nu F x = 1} := isClosed_eq (nu_cont hFc) continuous_const
  exact hZ.mem_of_tendsto ht (Eventually.of_forall fun S => by
    show nu F _ = 1
    rw [map_prod]; exact Finset.prod_eq_one fun w _ => by
      rcases h2 w with h | ⟨hu, hr⟩
      · rw [h, map_one, map_one]
      · exact nu_unit' F w hr _ hu)

lemma val_at' {α : 𝓞 k} {v : HeightOneSpectrum (𝓞 k)} {h : ℕ} (hα : Ideal.span {α} = v.asIdeal ^ h) :
    Valued.v (((α : k)) : v.adicCompletion k) = WithZero.exp (-(h : ℤ)) := by
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap]
  have m : α ∈ v.asIdeal ^ h := hα ▸ Ideal.mem_span_singleton_self α
  refine withZero_eq_exp_of_le_of_not_le ((v.intValuation_le_pow_iff_mem α _).2 m) fun hh => ?_
  have h' : v.intValuation α ≤ WithZero.exp (-((h + 1 : ℕ) : ℤ)) := by
    rw [show (-((h + 1 : ℕ) : ℤ)) = -(h : ℤ) - 1 by push_cast; ring]; exact hh
  have m2 := (v.intValuation_le_pow_iff_mem α _).1 h'
  have : v.asIdeal ^ h ≤ v.asIdeal ^ (h + 1) := by
    rw [← hα, Ideal.span_singleton_le_iff_mem]; exact m2
  exact (Ideal.pow_succ_lt_pow v.ne_bot h).not_ge this

lemma val_ne' {α : 𝓞 k} {v : HeightOneSpectrum (𝓞 k)} {h : ℕ} (hα : Ideal.span {α} = v.asIdeal ^ h)
    {w : HeightOneSpectrum (𝓞 k)} (hw : w ≠ v) : Valued.v (((α : k)) : w.adicCompletion k) = 1 := by
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', RingOfIntegers.coe_eq_algebraMap]
  refine le_antisymm (w.valuation_le_one α) (not_lt.1 fun hh => hw ?_)
  rw [HeightOneSpectrum.valuation_lt_one_iff_mem] at hh
  have h1 : v.asIdeal ^ h ≤ w.asIdeal := by
    rw [← hα, Ideal.span_singleton_le_iff_mem]; exact hh
  have h2 : v.asIdeal ≤ w.asIdeal := w.isPrime.le_of_pow_le h1
  exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top h2).symm

end ArtinGaloisProofs.HeckeFrobeniusValues
