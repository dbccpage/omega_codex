import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.TableBaseChange
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.NumberFieldRestriction

noncomputable section

universe u

namespace PadicSections
namespace V

open B

theorem tableRing_fractionRing_finrank (h5 : MulTableNormalityLemma.{u}) {K : Type u} [Field K] [IsAlgClosed K] {m : ℕ}
    {d : Fin (m + 1) → ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K)
    (hdeg : MulTableDegreeCondition m d c) (hdom : IsDomain (MulTableRing K m c))
    (hnorm : IsIntegrallyClosed (MulTableRing K m c)) (hfree : LinearIndependent K (MulTableMonomial K m c)) :
    IsFunField K (FractionRing (MulTableRing K m c)) ∧ IsGenus K (FractionRing (MulTableRing K m c)) (PoleOrderGapCount d) ∧
      Transcendental K (MulTableGenericPoint K m c none) ∧
      Module.finrank (IntermediateField.adjoin K ({MulTableGenericPoint K m c none} : Set _))
        (FractionRing (MulTableRing K m c)) = m + 1 := by
  have := hdom
  exact h5 K m d c hdeg hnorm _ _ _ (frac_rel c) (frac_indep hfree) (frac_gen c)

theorem goodReduction_at_valuationSubring (h3 : ResidueFieldIsAlgClosed₂.{u}) (h4 : MulTableMonomialsIndependent.{u}) (h5 : MulTableNormalityLemma.{u})
    (h6 : MulTableGaussValuation.{u}) (h7 : GaussValuationUniqueExtension.{u}) (h8 : GaussValuationOfTranscendentalRed.{u})
    {L : Type u} [Field L] {FL : Type u} [Field FL] [Algebra L FL] {E : Type u} [Field E]
    [Algebra L E] {F : Type u} [Field F] [Algebra E F] [Algebra FL F] [IsAlgClosed E]
    (hext : IsConstantFieldExtension L FL E F)
    (hagree : ∀ c : L, algebraMap FL F (algebraMap L FL c) = algebraMap E F (algebraMap L E c))
    {T : Finset FL} (D : DegreeOnePlaceMulTable L FL T) (O : ValuationSubring E)
    (hΛ : UnitsClosureSubring D.Z ≤ (O.comap (algebraMap L E)).toSubring)
    (hres : ∀ c : O, ∃ p : Polynomial (O.comap (algebraMap L E)), p.Monic ∧
      O.valuation (p.eval₂ ((algebraMap L E).comp (algebraMap (O.comap (algebraMap L E)) L))
        (c : E)) < 1) :
    ∃ (Fb : Type u) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField O) Fb)
      (G : GoodRed E O F Fb), (∃ x : FL, G.NoDefectBy (algebraMap FL F x)) ∧
      (∀ f ∈ T, algebraMap FL F f ∈ G.A ∧ G.A.valuation (algebraMap FL F f) = 1) ∧
      IntermediateField.adjoin (IsLocalRing.ResidueField O)
        (G.red '' (Set.range (algebraMap FL F) ∩ (G.A : Set F))) = ⊤ ∧
      ∀ B : ValuationSubring F, (∀ c : E, algebraMap E F c ∈ B ↔ c ∈ O) →
        (∀ f : FL, algebraMap FL F f ∈ B ↔ algebraMap FL F f ∈ G.A) → B = G.A := by
  classical
  let φE : UnitsClosureSubring D.Z →+* E := (algebraMap L E).comp (UnitsClosureSubring D.Z).subtype
  let ψ : UnitsClosureSubring D.Z →+* O :=
    φE.codRestrict O (fun z => ValuationSubring.mem_comap.1 (hΛ z.2))
  have hψ : (algebraMap O E).comp ψ = φE := RingHom.ext fun _ => rfl
  have heq : (algebraMap FL F).comp ((algebraMap L FL).comp (UnitsClosureSubring D.Z).subtype) =
      (algebraMap E F).comp φE := RingHom.ext fun z => hagree z
  have hrelF : SatisfiesMulTable ((algebraMap E F).comp φE) D.c (algebraMap FL F D.x)
      (fun i => algebraMap FL F (D.om i)) := by
    have := satisfiesMulTable_comp _ (algebraMap FL F) D.rel
    rw [heq] at this
    exact this
  have hrelE := satisfiesMulTable_map φE (algebraMap E F) hrelF
  have hrelO : SatisfiesMulTable ((algebraMap E F).comp (algebraMap O E))
      (fun i j l => (D.c i j l).map ψ) (algebraMap FL F D.x) (fun i => algebraMap FL F (D.om i)) := by
    apply satisfiesMulTable_map
    rw [RingHom.comp_assoc, hψ]
    exact hrelF
  have hindE : LinearIndependent E (fun a : ℕ × Fin (D.m + 1) =>
      algebraMap FL F D.x ^ a.1 * algebraMap FL F (D.om a.2)) := by
    have := linearIndependent_constantExtension₂ (E := E) (F := F) hext D.indep
    simpa only [map_mul, map_pow] using this
  have hgenE : IntermediateField.adjoin E (insert (algebraMap FL F D.x)
      (Set.range fun i => algebraMap FL F (D.om i))) = ⊤ := by
    have := adjoin_image_eq_top_constantExtension hext hagree D.gen
    rw [Set.image_insert_eq, ← Set.range_comp] at this
    exact this
  obtain ⟨-, hnormE⟩ := D.fibre E φE
  obtain ⟨hfunE, hgenusE, -, hrkE⟩ := h5 E D.m D.d _ (mulTableDegreeCondition_map φE D.deg) hnormE F _ _
    hrelE hindE hgenE
  have : IsAlgClosed (IsLocalRing.ResidueField O) := h3 E O
  have hck : (fun i j l => ((D.c i j l).map ψ).map (IsLocalRing.residue O)) =
      fun i j l => (D.c i j l).map ((IsLocalRing.residue O).comp ψ) := by
    funext i j l
    rw [Polynomial.map_map]
  obtain ⟨hdomk, hnormk⟩ := D.fibre (IsLocalRing.ResidueField O) ((IsLocalRing.residue O).comp ψ)
  have hfreek := h4 L FL T D (IsLocalRing.ResidueField O) ((IsLocalRing.residue O).comp ψ)
  rw [← hck] at hdomk hnormk hfreek
  have hdegk : MulTableDegreeCondition D.m D.d (fun i j l => ((D.c i j l).map ψ).map (IsLocalRing.residue O)) := by
    rw [hck]
    exact mulTableDegreeCondition_map _ D.deg
  obtain ⟨A, hxA, homA, res, hint, hval, hsurj, hres0, hconst, hresx, hresom, hunit⟩ :=
    h6 E O F D.m (fun i j l => (D.c i j l).map ψ) _ _ hrelO hindE hgenE hdomk hfreek
  obtain ⟨hfunk, hgenusk, htrk, hrkk⟩ := tableRing_fractionRing_finrank h5
    (fun i j l => ((D.c i j l).map ψ).map (IsLocalRing.residue O)) hdegk hdomk hnormk hfreek
  let G : GoodRed E O F _ :=
    { A := A, int_iff := hint, val_surj := hval, res := res, res_surj := hsurj,
      res_eq_zero := hres0, res_const := fun e he => hconst e he _, genus := PoleOrderGapCount D.d,
      fun_F := hfunE, isFunField_reduction := hfunk, genus_F := hgenusE, isGenus_reduction := hgenusk }
  have hredx : G.red (algebraMap FL F D.x) = MulTableGenericPoint _ D.m _ none := by
    rw [Defs_red_mem G hxA]
    exact hresx
  have hnd : G.NoDefectBy (algebraMap FL F D.x) := by
    refine ⟨hxA, ?_, ?_, ?_⟩
    · rw [hredx]; exact htrk
    · rw [hrkE]; omega
    · rw [hredx, hrkE, hrkk]
  refine ⟨_, inferInstance, inferInstance, G, ⟨D.x, hnd⟩, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨p, q, ⟨a, ha⟩, ⟨b, hb⟩, hfq⟩ := D.rep f hf
    have hev : ∀ r : ℕ × Fin (D.m + 1) →₀ UnitsClosureSubring D.Z,
        MulTableEval ((algebraMap E F).comp (algebraMap O E)) (algebraMap FL F D.x)
          (fun i => algebraMap FL F (D.om i)) (r.mapRange ψ ψ.map_zero) =
        algebraMap FL F (MulTableEval ((algebraMap L FL).comp (UnitsClosureSubring D.Z).subtype) D.x D.om r) := by
      intro r
      rw [← mulTableEval_comp, RingHom.comp_assoc, hψ, map_mulTableEval, heq]
    have hp := hunit (p.mapRange ψ ψ.map_zero) ⟨a, by rw [Finsupp.mapRange_apply]; exact ha.map ψ⟩
    have hq := hunit (q.mapRange ψ ψ.map_zero) ⟨b, by rw [Finsupp.mapRange_apply]; exact hb.map ψ⟩
    rw [hev] at hp hq
    have hfq' := congrArg (algebraMap FL F) hfq
    rw [map_mul] at hfq'
    have hv : A.valuation (algebraMap FL F f) = 1 := by
      have := congrArg A.valuation hfq'
      rw [map_mul, hq.2, hp.2, mul_one] at this
      exact this
    exact ⟨(A.valuation_le_one_iff _).1 hv.le, hv⟩
  · rw [eq_top_iff, ← frac_gen (fun i j l => ((D.c i j l).map ψ).map (IsLocalRing.residue O))]
    apply IntermediateField.adjoin.mono
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨algebraMap FL F D.x, ⟨⟨D.x, rfl⟩, hxA⟩, hredx⟩
    · exact ⟨algebraMap FL F (D.om i), ⟨⟨D.om i, rfl⟩, homA i⟩,
        by rw [Defs_red_mem G (homA i)]; exact hresom i⟩
  · intro B hBE hBF
    exact h7 E O F _ G _ hnd B hBE (h8 L FL E F hagree O _ G D.x hxA hnd.2.1 hres B hBE hBF)

theorem almost_all_of_table_steps (h1 : MulTableExists.{u}) (h2 : MemAlmostAllValuationRings.{u}) (h3 : ResidueFieldIsAlgClosed₂.{u})
    (h4 : MulTableMonomialsIndependent.{u}) (h5 : MulTableNormalityLemma.{u}) (h6 : MulTableGaussValuation.{u}) (h7 : GaussValuationUniqueExtension.{u})
    (h8 : GaussValuationOfTranscendentalRed.{u}) : Api_AlmostAll6.{u} := by
  classical
  intro L _ _ FL _ _ E _ _ F _ _ _ halgc halg hfun hext hagree hpt T hT
  have : IsAlgClosed E := halgc
  obtain ⟨D⟩ := h1 L FL hfun hpt T hT
  let bad : Set (ValuationSubring L) := ⋃ z ∈ D.Z, ({O : ValuationSubring L | z ∉ O} ∪ {O : ValuationSubring L | z⁻¹ ∉ O})
  have hbad : bad.Finite :=
    Set.Finite.biUnion D.Z.finite_toSet (fun z _ => (h2 L z).union (h2 L z⁻¹))
  refine ⟨hbad.toFinset.image (fun O : ValuationSubring L => ringChar (IsLocalRing.ResidueField O)), ?_⟩
  intro O hO hS
  obtain ⟨-, -, hchar, hres⟩ := valuationComapNumberField_holds L E halg O hO
  have hgood : ∀ z ∈ D.Z, z ∈ O.comap (algebraMap L E) ∧ z⁻¹ ∈ O.comap (algebraMap L E) := by
    intro z hz
    by_contra hn
    apply hS
    rw [Finset.mem_image]
    refine ⟨O.comap (algebraMap L E), (Set.Finite.mem_toFinset _).2 ?_, hchar⟩
    simp only [bad, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨z, hz, by tauto⟩
  have hΛ : UnitsClosureSubring D.Z ≤ (O.comap (algebraMap L E)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro y (hy | ⟨z, hz, rfl⟩)
    · exact (hgood y hy).1
    · exact (hgood z hz).2
  exact goodReduction_at_valuationSubring h3 h4 h5 h6 h7 h8 hext hagree D O hΛ hres

end V
end PadicSections
