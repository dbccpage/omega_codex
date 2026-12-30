import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.FrobeniusSquareRoots
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial EllipticTateModule
open scoped Nat
noncomputable section
namespace ModularityOverCMFields.FrobeniusEigenvalueRoots

theorem p1 (a q : ℤ) (w : ℕ) (hw : w ≠ 0) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (l : ℕ) [Fact l.Prime], SplC l N →
    ∃ x : ZMod l, (x ^ w) ^ 2 - a * x ^ w + q = 0 := by
  let f : ℤ[X] := X ^ 2 - C a * X + C q
  have hm : f.Monic := by simp only [f]; monicity!
  have hdg : f.natDegree = 2 := by simp only [f]; compute_degree!
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_aeval_eq_zero Qb f (by
    rw [degree_eq_natDegree hm.ne_zero, hdg]; decide)
  have hu' : u ^ 2 - a * u + q = 0 := by simpa [f] using hu
  have huint : IsIntegral ℤ u := ⟨f, hm, by rwa [← aeval_def]⟩
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero hw)
  have hint : IsIntegral ℤ γ := IsIntegral.of_pow (Nat.pos_of_ne_zero hw) (hγ ▸ huint)
  refine ⟨IntermediateField.adjoin ℚ {γ}, IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral γ), fun l _ hS => ?_⟩
  have lp : l.Prime := Fact.out
  obtain ⟨P, hP, hl⟩ := TotallyRealFunctoriality.V4.ex_P lp
  obtain ⟨fr, hφ⟩ := EllipticTateModule.ine.2.2.1 ⊥ P inferInstance hP
  have hφD := (EllipticTateModule.ine.2.2.2 ⊥ ⊥ P fr inferInstance inferInstance hP hφ).1.1
  have hfix : fr γ = γ := mem_Gal_adjoin.1 (hS P hP hl hφD)
  let y : Zb := ⟨γ, hint⟩
  have hy : fr • y = y := RingOfIntegers.ext hfix
  have h2 := hφ.2 y
  rw [card_bot lp hP hl, hy] at h2
  letI := Ideal.Quotient.field P
  have e1 : (Ideal.Quotient.mk P y) ^ l = Ideal.Quotient.mk P y := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 h2
    rw [map_sub, map_pow, sub_eq_zero] at this; exact this.symm
  have hc : CharP (Zb ⧸ P) l := (CharP.charP_iff_prime_eq_zero lp).2
    (by simpa using (Ideal.Quotient.eq_zero_iff_mem.2 hl))
  obtain ⟨z, hz⟩ := PerfectRingCohomology.PhiModuleAlgebra.int_of_pow (p := l) e1
  refine ⟨z, ?_⟩
  have e2 : (y ^ w) ^ 2 - a * y ^ w + q = 0 := RingOfIntegers.ext (by
    have yy : algebraMap Zb Qb y = γ := rfl
    simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_zero, yy, hγ]; exact hu')
  have e3 : (((z ^ w) ^ 2 - a * z ^ w + q : ℤ) : Zb) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := congrArg (Ideal.Quotient.mk P) e2
    simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_zero, hz] at this
    push_cast; simpa using this
  have e4 := (int_mem lp hP hl _).1 e3
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 e4
  push_cast at this
  linear_combination this

theorem p2 (M : Fld) (hM : FiniteDimensional ℚ M) : ∃ w : ℕ, w ≠ 0 ∧ ∀ z ∈ M, ∀ n : ℕ, n ≠ 0 → z ^ n = 1 → z ^ w = 1 := by
  let D := Module.finrank ℚ M
  refine ⟨(D + 1)! ^ D, (pow_pos (Nat.factorial_pos _) _).ne', fun z hz n hn h1 => ?_⟩
  have hpr : IsPrimitiveRoot z (orderOf z) := IsPrimitiveRoot.orderOf z
  have o0 : 0 < orderOf z := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h1⟩)
  have hd : (minpoly ℚ z).natDegree ≤ D := by
    have e : minpoly ℚ z = minpoly ℚ (⟨z, hz⟩ : M) := (IntermediateField.minpoly_eq (⟨z, hz⟩ : M)).symm
    rw [e]
    exact minpoly.natDegree_le _
  have ht : (orderOf z).totient ≤ D := by
    rw [← natDegree_cyclotomic (orderOf z) ℚ, cyclotomic_eq_minpoly_rat hpr o0]; exact hd
  obtain ⟨m, hm⟩ := InertPlaceTraceZero.tot_dvd o0.ne' ht
  rw [hm, pow_mul, pow_orderOf_eq_one, one_pow]

theorem p5 (k X : Fld) (hX : FiniteDimensional ℚ X) (h : k ≤ X) :
    ∃ X', X ≤ X' ∧ FiniteDimensional ℚ X' ∧ GalOver k X' := by
  let L := IntermediateField.normalClosure ℚ X Qb
  have hn : Normal ℚ L := normalClosure.normal ℚ X Qb
  have hl : X ≤ L := IntermediateField.le_normalClosure X
  refine ⟨L, hl, inferInstance, h.trans hl, fun g _ t ht => mem_Gal.2 fun x hx => ?_⟩
  have m : g⁻¹ x ∈ L := IntermediateField.normal_iff_forall_map_le.1 hn (g⁻¹ : G).toAlgHom ⟨x, hx, rfl⟩
  simp only [AlgEquiv.mul_apply]
  rw [mem_Gal.1 ht _ m]
  exact AlgEquiv.apply_symm_apply g x

end ModularityOverCMFields.FrobeniusEigenvalueRoots
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open PolarisedDeformation (kp)
noncomputable section
namespace ModularityOverCMFields.FrobeniusEigenvalueRoots

lemma conj_of_cc {c : G} (h : IsComplexConjugation₄ c) : PolarisedDeformation.GreenbergWilesCohomology.Conj c := h

lemma nf_of {K : Fld} (h : FiniteDimensional ℚ K) : NumberField K :=
  { to_charZero := inferInstance, to_finiteDimensional := h }

lemma conj_mem_gal_of_quadratic₂ {A B : Fld} (Q : IsQuadraticExtensionFld A B) {s g : G} (hs : s ∈ Gal A) (hg : g ∈ Gal B) : s * g * s⁻¹ ∈ Gal B := by
  by_cases m : s ∈ Gal B
  · exact mul_mem (mul_mem m hg) (inv_mem m)
  · have gA := Gal_anti Q.le hg
    refine Q.two _ (mul_mem hs gA) _ (inv_mem hs) (fun e => m ?_) fun e => m (by simpa using inv_mem e)
    simpa using mul_mem e (inv_mem hg)

section
variable (F : Fld) [NumberField F] [IsCMField F]

lemma cx (c : G) (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : c ∉ Gal F := fun m => IsCMField.complexConj_ne_one F
  (AlgEquiv.ext fun a => Subtype.ext ((AutomorphicRepresentationsGL.La.cc_eq hc a).trans (mem_Gal.1 m a a.2)))

lemma qd_kp_self : IsQuadraticExtensionFld (kp F) F where
  le := inf_le_left
  fd := inferInstance
  two g hg h hh gn hn := by
    have i2 := PolarisedDeformation.kb.maximalReal_eq_maximalReal F ▸ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two F
    exact (Subgroup.mul_mem_iff_of_index_two (H := (Gal F).subgroupOf (Gal (kp F))) i2
      (a := ⟨g, hg⟩) (b := ⟨h, hh⟩)).2 (iff_of_false gn hn)
  ne := PolarisedDeformation.kb.maximalReal_eq_maximalReal F ▸ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.exists_s F
end

lemma conj_notMem_Gal_of_imaginaryQuadratic {T E : Fld} (t : TR T) (hE : ImaginaryQuadratic E) (c : G) (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : c ∉ Gal E :=
  ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.cmf T E t hE).choose_spec.choose_spec.choose_spec.1 c hc).2.1

theorem realSubfield_sup_eq {A F₁ : Fld} (t : TR F₁) (c : G) (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c)
    (h2 : ∀ g ∈ Gal F₁, g ∉ Gal A → g * c ∈ Gal A) : kp (A ⊔ F₁) = F₁ := by
  refine le_antisymm (fun x hx => ?_) (PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield t le_sup_right)
  obtain ⟨xL, xc⟩ := PolarisedDeformation.hf.mem_maximalRealSubfield_iff₂.1 hx
  refine CharactersWithLocalConditions.mem_of_fixed fun g hg => ?_
  by_cases m : g ∈ Gal A
  · exact mem_Gal.1 (mem_Gal_sup.2 ⟨m, hg⟩) x xL
  · have e := mem_Gal.1 (mem_Gal_sup.2 ⟨h2 g hg m, mul_mem hg (PolarisedDeformation.hf.tr_conj t hc)⟩) x xL
    simpa [AlgEquiv.mul_apply, xc c hc] using e

theorem p4 (F₁ E : Fld) (t : TR F₁) (hE : ImaginaryQuadratic E) : IsCMNumberField₃ (F₁ ⊔ E) ∧ kp (F₁ ⊔ E) = F₁ := by
  obtain ⟨fd, nf, cm, c1, ⟨c, hc⟩, two, -, -⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cmf F₁ E t hE
  refine ⟨⟨nf, cm⟩, ?_⟩
  rw [sup_comm]
  exact realSubfield_sup_eq t c hc fun g hg m => two g hg c (c1 c hc).1 m (c1 c hc).2.1

theorem p3 (F : Fld) (h : IsCMNumberField₃ F) : TR (kp F) ∧ IsQuadraticExtensionFld (kp F) F ∧ (∀ c, IsComplexConjugation₄ c → c ∈ Gal (kp F) ∧ c ∉ Gal F) ∧
    (∀ s ∈ Gal (kp F), ∀ g ∈ Gal F, s * g * s⁻¹ ∈ Gal F) ∧ (∀ E, ImaginaryQuadratic E → IsCMNumberField₃ (F ⊔ E) ∧ (E ≤ F → kp F ⊔ E = F)) ∧
    (∀ F', F ≤ F' → kp F ≤ kp F') ∧ ∀ F₁, TR F₁ → kp F ≤ F₁ → IsCMNumberField₃ (F ⊔ F₁) ∧ kp (F ⊔ F₁) = F₁ := by
  obtain ⟨nf, cm⟩ := h
  have Q := qd_kp_self F
  have tk : TR (kp F) := PolarisedDeformation.hf.totallyReal_maximalRealSubfield₂ F
  obtain ⟨φ, c, hc⟩ := InertPlaceTraceZero.ex_cc
  have hc' : PolarisedDeformation.GreenbergWilesCohomology.Conj c := ⟨φ, hc⟩
  refine ⟨tk, Q, fun c h => ⟨PolarisedDeformation.kb.conj_mem h, cx F c h⟩, fun s hs g hg => conj_mem_gal_of_quadratic₂ Q hs hg, fun E hE => ⟨?_, fun hle => ?_⟩,
    fun F' h => inf_le_inf_right _ h, fun F₁ t hk => ⟨?_, ?_⟩⟩
  · obtain ⟨nf', cm'⟩ := (p4 (kp F) E tk hE).1
    have e : (kp F ⊔ E) ⊔ F = F ⊔ E := le_antisymm (sup_le (sup_le (inf_le_left.trans le_sup_left) le_sup_right) le_sup_left)
      (sup_le le_sup_right (le_sup_right.trans le_sup_left))
    have : FiniteDimensional ℚ E := PolarisedDeformation.hf.fd_le (le_sup_right : E ≤ kp F ⊔ E)
    have n1 := nf_of (K := (kp F ⊔ E) ⊔ F) inferInstance
    have n2 := nf_of (K := F ⊔ E) inferInstance
    exact ⟨n2, SolubleTowers.Tw.cm_congr e (AutomorphicTensorProduct.isCMField_sup (kp F ⊔ E) F)⟩
  · refine le_antisymm (sup_le inf_le_left hle) fun a ha => CharactersWithLocalConditions.mem_of_fixed fun g hg => ?_
    obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg
    by_cases gk : g ∈ Gal F
    · exact mem_Gal.1 gk a ha
    · exfalso
      have := Q.two g g1 c (PolarisedDeformation.kb.conj_mem hc') gk (cx F c hc')
      exact conj_notMem_Gal_of_imaginaryQuadratic tk hE c hc' (by simpa using mul_mem (inv_mem g2) (Gal_anti hle this))
  · have := t.1
    have := t.2
    have : FiniteDimensional ℚ F := inferInstance
    have n1 := nf_of (K := F ⊔ F₁) inferInstance
    have n2 := nf_of (K := F₁ ⊔ F) inferInstance
    exact ⟨n1, SolubleTowers.Tw.sup_cm cm t.2⟩
  · exact realSubfield_sup_eq t c hc' fun g hg m => Q.two g (Gal_anti hk hg) c (PolarisedDeformation.kb.conj_mem hc') m (cx F c hc')

end ModularityOverCMFields.FrobeniusEigenvalueRoots
end
end
section
noncomputable section
namespace ModularityOverCMFields.M

theorem frobenius_eigenvalue_roots : FrobeniusRootsAndCMFields :=
  ⟨FrobeniusEigenvalueRoots.p1, FrobeniusEigenvalueRoots.p2, FrobeniusEigenvalueRoots.p3, FrobeniusEigenvalueRoots.p4, FrobeniusEigenvalueRoots.p5⟩

end ModularityOverCMFields.M
end
end
