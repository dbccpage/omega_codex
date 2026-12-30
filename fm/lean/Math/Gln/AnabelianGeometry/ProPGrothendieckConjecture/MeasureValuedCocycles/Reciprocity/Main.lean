import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusPowersGenerate
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField Polynomial
open scoped Pointwise IntermediateField
section
variable {K Ω A : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [CommGroup A] [IsAlgClosure K Ω]

private theorem rc_ind (d : Ideal (𝓞 K) → A) (n : ℕ) : ∀ G : (𝓞 K)[X], G.natDegree = n → G.Monic → G.coeff 0 ≠ 0 →
    (∀ a : 𝓞 Ω, aeval a G = 0 → om d (Ideal.span {(minpoly (𝓞 K) a).coeff 0}) = 1) → om d (Ideal.span {G.coeff 0}) = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn hG h0 h
  by_cases h1 : G.natDegree = 0
  · rw [hG.natDegree_eq_zero.1 h1, coeff_one_zero, Ideal.span_singleton_one, idealExtension_top₂]
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (G.map (algebraMap (𝓞 K) Ω)) (by
    rw [hG.degree_map]; exact fun e => h1 (natDegree_eq_of_degree_eq_some e))
  have hz' : aeval z G = 0 := by rwa [IsRoot, eval_map_algebraMap] at hz
  let a : 𝓞 Ω := ⟨z, isIntegral_trans (R := ℤ) (A := 𝓞 K) z ⟨G, hG, hz'⟩⟩
  have ha : aeval a G = 0 := RingOfIntegers.ext ((aeval_algebraMap_apply Ω a G).symm.trans hz')
  have hi : IsIntegral (𝓞 K) a := Algebra.IsIntegral.isIntegral a
  obtain ⟨G', e⟩ := minpoly.isIntegrallyClosed_dvd hi ha
  have hG' : G'.Monic := (minpoly.monic hi).of_mul_monic_left (e ▸ hG)
  have hd : G.natDegree = _ := e ▸ (minpoly.monic hi).natDegree_mul hG'
  have hp := minpoly.natDegree_pos hi
  have e0 : G.coeff 0 = (minpoly (𝓞 K) a).coeff 0 * G'.coeff 0 := by rw [← mul_coeff_zero, ← e]
  rw [e0] at h0
  rw [e0, ← Ideal.span_singleton_mul_span_singleton, idealExtension_mul₂ d (by simpa using left_ne_zero_of_mul h0) (by simpa using right_ne_zero_of_mul h0),
    h a ha, one_mul]
  exact ih _ (by omega) G' rfl hG' (right_ne_zero_of_mul h0) fun b hb => h b (by rw [e, map_mul, hb, mul_zero])

private theorem rc_norm (a : 𝓞 Ω) : ∃ (E : IntermediateField K Ω) (_ : NumberField E) (b : 𝓞 E), algebraMap (𝓞 E) (𝓞 Ω) b = a ∧
    Ideal.relNorm (𝓞 K) (Ideal.span {b}) = Ideal.span {(minpoly (𝓞 K) a).coeff 0} := by
  have hi : IsIntegral K (a : Ω) := Algebra.IsIntegral.isIntegral _
  have := IntermediateField.adjoin.finiteDimensional hi
  have : NumberField K⟮(a : Ω)⟯ := NumberField.of_module_finite K _
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let b : 𝓞 K⟮(a : Ω)⟯ := ⟨IntermediateField.AdjoinSimple.gen K (a : Ω),
    (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K⟮(a : Ω)⟯ Ω).injective).1 a.isIntegral_coe⟩
  refine ⟨_, inferInstance, b, rfl, ?_⟩
  have e : Algebra.intNorm (𝓞 K) (𝓞 K⟮(a : Ω)⟯) b = (-1) ^ (IntermediateField.adjoin.powerBasis hi).dim * (minpoly (𝓞 K) a).coeff 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [Algebra.algebraMap_intNorm (L := K⟮(a : Ω)⟯), map_mul, map_pow, map_neg, map_one, ← coeff_map,
      ← minpoly.isIntegrallyClosed_eq_field_fractions K Ω (Algebra.IsIntegral.isIntegral a)]
    have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (IntermediateField.adjoin.powerBasis hi)
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen] at this
    exact this
  rw [Ideal.relNorm_singleton, e, Ideal.span_singleton_mul_left_unit (isUnit_neg_one.pow _)]
end

theorem thRC : UnramifiedTotallyComplex → GaloisSubgroupPrimeLemma → NormFrobeniusCompatibility → FrobeniusElementProperties → ReciprocityWithLocalComponents := by
  intro hUR hKR hNF hFE p _ K Ω _ _ _ _ _ _ r ψ d ho hd
  obtain ⟨f, M, hf, hf0, hc, hM⟩ := hKR p K Ω ψ.ker inferInstance ho
  have key : ∀ ν : 𝓞 K, IsNonzeroCoprimeIdeal p (Ideal.span {ν}) → (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w →
      MulAction.stabilizer (Ω ≃ₐ[K] Ω) w ≤ ψ.ker ∨ ν - 1 ∈ w.comap (algebraMap (𝓞 K) (𝓞 Ω)) ^ M) → om d (Ideal.span {f.coeff 0 * ν}) = 1 := by
    intro ν hν hw
    have e0 : (f + C (f.coeff 0 * (ν - 1))).coeff 0 = f.coeff 0 * ν := by rw [coeff_add, coeff_C_zero]; ring
    have hc' : IsNonzeroCoprimeIdeal p (Ideal.span {f.coeff 0 * ν}) := Ideal.span_singleton_mul_span_singleton (f.coeff 0) ν ▸ idealCoprime_mul_iff.2 ⟨hc, hν⟩
    have h0 : f.coeff 0 * ν ≠ 0 := fun e => hc'.1 (by rw [e]; simp)
    rw [← e0]
    refine rc_ind (Ω := Ω) d _ _ rfl (hf.add_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 hf0))) (e0 ▸ h0) fun a ha => ?_
    obtain ⟨E, _, b, hb, hn⟩ := rc_norm (K := K) a
    have : IsAlgClosure E Ω := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
    have : IsTotallyComplex E := isTotallyComplex_of_algebra K E
    obtain ⟨h1, h2⟩ := hNF K Ω E _ p ψ d hd
    have hdv : a ∣ algebraMap (𝓞 K) (𝓞 Ω) (f.coeff 0 * ν) := by
      have := congrArg (aeval a) (X_mul_divX_add (f + C (f.coeff 0 * (ν - 1))))
      rw [ha, e0, map_add, map_mul, aeval_X, aeval_C] at this
      exact ⟨-_, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_right this⟩
    have hcb : IsNonzeroCoprimeIdeal p (Ideal.span {b}) := by
      refine idealCoprime_iff.2 ⟨fun e => h0 ?_, fun Q hQ hl hp => ?_⟩
      · rw [Ideal.span_singleton_eq_bot] at e
        rw [← hb, e, map_zero, zero_dvd_iff] at hdv
        exact FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 Ω) (hdv.trans (map_zero _).symm)
      · obtain ⟨w, hw, rfl⟩ := gal_over E Ω Q
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hb] at hl
        rw [Ideal.mem_comap, map_natCast] at hp
        refine (idealCoprime_iff.1 hc').2 (w.comap (algebraMap (𝓞 K) (𝓞 Ω))) (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w)
          ((Ideal.span_singleton_le_iff_mem _).2 (w.mem_of_dvd hdv hl)) ?_
        rwa [Ideal.mem_comap, map_natCast]
    rw [← hn, ← h2 _ hcb.1]
    refine hUR p E Ω r (ψ.comp (rs E)) _ (isOpen_comap_galoisRestrictScalars E ψ.ker ho) h1 (fun w hw' => ?_) b hcb
    by_cases hp : (p : 𝓞 Ω) ∈ w
    · intro g hg
      have hs : rs E g ∈ MulAction.stabilizer (Ω ≃ₐ[K] Ω) w := w.inertia_le_stabilizer (show rs E g ∈ w.inertia (Ω ≃ₐ[K] Ω) from hg)
      rcases hw w hw' hp with h | h
      · exact h hs
      · refine hM _ a w (rs E g) hw' hp (Ideal.mul_mem_left _ _ h) ha hs ?_
        rw [← hb]
        exact RingOfIntegers.ext (g.commutes (b : E))
    · exact ((hFE E Ω).2 _ p _).1 ⟨_, h1⟩ w hw' hp
  refine ⟨M, fun ν hν hw => ?_⟩
  have a1 := key ν hν hw
  have a2 := key 1 (Ideal.span_singleton_one (α := 𝓞 K) ▸ idealCoprime_top p) fun w _ _ => Or.inr (by simp)
  rw [mul_one] at a2
  rwa [← Ideal.span_singleton_mul_span_singleton, idealExtension_mul₂ d hc.1 hν.1, a2, one_mul] at a1
end ProPGrothendieck.MeasureValuedCocycles
