import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.OrdinaryPath.ComponentContainment
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.TamePoints.Tameness
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.IntegerChoice
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.FamilyExists
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Part01
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Main
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Corollary.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResiduallyTrivialTowers
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

theorem crystalline_path_identity_holds : ThetaMeasures.CrystallinePath.PlainFieldFrobeniusFamily p :=
  ThetaMeasures.CrystallinePath.plainFieldFrobeniusFamily_of_reduction_tame_component ThetaMeasures.CrystallinePath.lemma1 ThetaMeasures.CrystallinePath.nIdem ThetaMeasures.CrystallinePath.nPeriods ThetaMeasures.CrystallinePath.nDwork
    ThetaMeasures.CrystallinePath.nFrobBasis ThetaMeasures.CrystallinePath.nPerturb ThetaMeasures.CrystallinePath.nAction ThetaMeasures.CrystallinePath.nCrys
    ThetaMeasures.CrystallinePath.nCharpoly ThetaMeasures.CrystallinePath.twistStep ThetaMeasures.CrystallinePath.unbrokenOfPoly ThetaMeasures.CrystallinePath.nApproxPlain
    ThetaMeasures.CrystallinePath.nRed ThetaMeasures.CrystallinePath.nTame ThetaMeasures.CrystallinePath.nComp

theorem chain {C : Const p} {w : ℕ} (hPD : PlainPotentiallyDiagonalisable C w) (V' : PadicHodge.LRep p C.N)
    (hU' : ∀ K : PField p, Plain K → UnramifiedQuadraticBase C ≤ K → Unbroken C w K V')
    (hL' : ∀ K : PField p, Plain K → UnramifiedQuadraticBase C ≤ K → IsLiftQ (fun s : K.fixingSubgroup => (V' s).val))
    {k : ℕ} (Q : Fin k → PadicHodge.LRep p C.N) (L₀ : PField p) (hP₀ : Plain L₀) (hK₀ : UnramifiedQuadraticBase C ≤ L₀)
    (hQ : ∀ j K, Plain K → L₀ ≤ K → Unbroken C w K (Q j) ∧ IsLiftQ (fun s : K.fixingSubgroup => (Q j s).val)) :
    ∃ L, IsGaloisTower₂ L₀ L ∧ Plain L ∧ ∀ j, Connects L (hodge C w) V' (Q j) := by
  have key : ∀ m : ℕ, ∃ L, IsGaloisTower₂ L₀ L ∧ Plain L ∧ ∀ j : Fin k, j.val < m → Connects L (hodge C w) V' (Q j) := by
    intro m
    induction m with
    | zero => exact ⟨L₀, Relation.ReflTransGen.refl, hP₀, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨L, hT, hP, hc⟩ := ih
      by_cases hm : m < k
      · have hle : L₀ ≤ L := field_le_of_tower₂ hT
        have hKL : UnramifiedQuadraticBase C ≤ L := hK₀.trans hle
        obtain ⟨L', hT', hP', hc'⟩ := hPD L V' (Q ⟨m, hm⟩) hP (hU' L hP hKL) (hQ _ L hP hle).1 (hL' L hP hKL)
          (hQ _ L hP hle).2
        refine ⟨L', fieldTower_trans hT hT', hP', fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact connects_mono (p := p) C w L L' V' (Q j) hP.fd hP'.fd (field_le_of_tower₂ hT') (hc j hj)
        · have e : j = ⟨m, hm⟩ := Fin.ext hj
          rw [e]; exact hc'
      · exact ⟨L, hT, hP, fun j hj => hc j (lt_of_lt_of_le j.2 (not_lt.1 hm))⟩
  obtain ⟨L, hT, hP, hc⟩ := key k
  exact ⟨L, hT, hP, fun j => hc j j.2⟩

theorem join_main : ST.join (p := p) := by
  intro C hPD
  obtain ⟨ws, Vs, Vinf, S, n₁, hSinf, hn₁, -, h2w, hw0, h71, hne, hK, hUnb⟩ := divisibleWeightExists (p := p) C 1 one_pos
  refine ⟨ws n₁, h2w, ?_⟩
  intro 𝒦₁ V hKP hU hL
  have hK0₁ : UnramifiedQuadraticBase C ≤ 𝒦₁ := quadraticField_le_of_root_mem C hU.root
  have hbase : ∀ K : PField p, FiniteDimensional ℚ_[p] K → Big C K →
      BaseRep C K (ws n₁) (Vs n₁) ∧ SumAndPoleConditionAt C (ws n₁) (Vs n₁) :=
    fun K hfd hB => (hK K hfd hB).1 n₁ hn₁
  have hL' : ∀ K : PField p, Plain K → UnramifiedQuadraticBase C ≤ K → IsLiftQ (fun s : K.fixingSubgroup => (Vs n₁ s).val) :=
    fun K hP hk => isLiftQ_of_one (hbase K hP.fd (big_of_plain hP hk)).1.crys (hbase K hP.fd (big_of_plain hP hk)).1.one
  have hU' : ∀ K : PField p, Plain K → UnramifiedQuadraticBase C ≤ K → Unbroken C (ws n₁) K (Vs n₁) := fun K hP hk => hUnb K hP.fd hk
  obtain ⟨Ka, hTa, hPa, Va, hVa, Kb₀, hTb₀, hPb₀, k, E', a', hE', hconn⟩ :=
    crystalline_path_identity_holds (p := p) (2 * C.b) C.h (ws n₁) (odd_p C) (one_le_n C) (gap_h C) 𝒦₁ hKP ((k0_le_iff C 𝒦₁).2 hK0₁)
  obtain ⟨Kb, hTbb, hPb, htame⟩ := ArtinAllFieldsProofs.CrystallinePath.tamePoint_tameness (p := p) (2 * C.b) Kb₀ hPb₀
  have hTb := fieldTower_trans hTb₀ hTbb
  have := hPb₀.fd
  have hab₀ : Ka ≤ Kb₀ := field_le_of_tower₂ hTb₀
  have hb₀b : Kb₀ ≤ Kb := field_le_of_tower₂ hTbb
  have := hPb.fd
  have h1b : 𝒦₁ ≤ Kb := field_le_of_tower₂ (fieldTower_trans hTa hTb)
  have hab : Ka ≤ Kb := field_le_of_tower₂ hTb
  have hKb : UnramifiedQuadraticBase C ≤ Kb := hK0₁.trans h1b
  obtain ⟨L₀, hT₀, hP₀, hc₀⟩ := hPD (ws n₁) Kb V (Vs n₁) hPb (unbroken_mono hU h1b) (hU' Kb hPb hKb)
    (isLiftQ_mono hL h1b) (hL' Kb hPb hKb)
  have hbL₀ : Kb ≤ L₀ := field_le_of_tower₂ hT₀
  have hconn' : ∀ E a, ThetaMeasures.CrystallinePath.IsTotallyRamifiedCoefficientField₂ E → ThetaMeasures.CrystallinePath.IsDistinguishedParameter E a →
      ∃ (j : Fin k) (X X' : GL (Fin (2 * C.b + 1)) (PadicAlgCl p)),
      Connects Kb (hodge C (ws n₁)) (fun g => X⁻¹ * Va E a g * X) (fun g => X'⁻¹ * Va (E' j) (a' j) g * X') := by
    intro E a hE ha
    obtain ⟨j, X, X', hc⟩ := hconn E a hE ha
    exact ⟨j, X, X', connects_mono (p := p) C (ws n₁) Kb₀ Kb _ _ hPb₀.fd hPb.fd hb₀b (by rw [← wt_eq_hodge]; exact hc)⟩
  have hQex : ∀ j : Fin k, ∃ (j' : Fin k) (X X' : GL (Fin (2 * C.b + 1)) (PadicAlgCl p)),
      Connects Kb (hodge C (ws n₁)) (fun g => X⁻¹ * Va (E' j) (a' j) g * X)
        (fun g => X'⁻¹ * Va (E' j') (a' j') g * X') := fun j => hconn' _ _ (hE' j).1 (hE' j).2
  choose jj XX XX' hXX using hQex
  let Q : Fin k → PadicHodge.LRep p C.N := fun j g => (XX j)⁻¹ * Va (E' j) (a' j) g * XX j
  have hQK : ∀ (j : Fin k) (K : PField p), FiniteDimensional ℚ_[p] K → Kb ≤ K →
      IsCrys K (hodge C (ws n₁)) (Q j) ∧ IsLiftQ (fun s : K.fixingSubgroup => (Q j s).val) := by
    intro j K hfd hle
    exact connects_left (connects_mono (p := p) C (ws n₁) Kb K _ _ inferInstance hfd hle (hXX j))
  have hQ : ∀ j K, Plain K → L₀ ≤ K →
      Unbroken C (ws n₁) K (Q j) ∧ IsLiftQ (fun s : K.fixingSubgroup => (Q j s).val) := by
    intro j K hP hle
    have := hP.fd
    have hbK : Kb ≤ K := hbL₀.trans hle
    obtain ⟨hc, hl⟩ := hQK j K hP.fd hbK
    exact ⟨unbroken_conj_over_larger_field (hVa _ _ (hE' j).1 (hE' j).2) (hE' j).1 (hE' j).2 (hab.trans hbK) (hKb.trans hbK) (XX j) hc, hl⟩
  obtain ⟨𝒦₂, hT₂, hP₂, hc₂⟩ := chain (hPD (ws n₁)) (Vs n₁) hU' hL' Q L₀ hP₀ (hKb.trans hbL₀) hQ
  refine ⟨𝒦₂, fieldTower_trans (fieldTower_trans (fieldTower_trans hTa hTb) hT₀) hT₂, hP₂, ?_⟩
  intro 𝒦 h𝒦 hfd
  have h02 : L₀ ≤ 𝒦₂ := field_le_of_tower₂ hT₂
  have h2𝒦 : 𝒦₂ ≤ 𝒦 := h𝒦
  have hB : Big C 𝒦 := big_mono (big_of_plain hP₂ (hKb.trans (hbL₀.trans h02))) h2𝒦
  have hVV : Connects 𝒦 (hodge C (ws n₁)) V (Vs n₁) :=
    connects_mono (p := p) C _ L₀ 𝒦 _ _ hP₀.fd hfd (h02.trans h2𝒦) hc₀
  have hb𝒦 : Kb ≤ 𝒦 := hbL₀.trans (h02.trans h2𝒦)
  have h1𝒦 : 𝒦₁ ≤ 𝒦 := h1b.trans hb𝒦
  obtain ⟨E₁, hE₁, hcomp⟩ := comp_exists (p := p) C (ws n₁) 𝒦 V (connects_left hVV).1 (isLiftQ_mono hL h1𝒦)
  obtain ⟨hbs, hbinf, hL2ArchimedeanRestriction, htri, hdiag⟩ := hK 𝒦 hfd hB
  refine cor (p := p) C 𝒦 hB (ws n₁) h2w V (Vs n₁) ⟨E₁, hE₁, fun E hE hEfd => ?_⟩ ?_
  · obtain ⟨X, ρ, hX, hconj⟩ := hcomp E hE hEfd
    have hVX : ∃ x : X.Pt, pt ρ x = fun s => (V s.1).val :=
      hconj _ (isLiftQ_mono hL h1𝒦) ⟨1, isUnit_one, fun g => by simp⟩
    have hV'X := comp_connects (p := p) hX hVV hVX
    have hQX : ∀ j, ∃ x : X.Pt, pt ρ x = fun s => (Q j s.1).val := fun j =>
      comp_connects (p := p) hX (connects_mono (p := p) C _ 𝒦₂ 𝒦 _ _ hP₂.fd hfd h2𝒦 (hc₂ j)) hV'X
    exact ⟨X, ρ, hX, containsCompanionCrystallineReps_main hab hb𝒦 hab₀ hb₀b htame Va hVa E' a' hconn' XX hX hQX (fun j => hQK j 𝒦 hfd hb𝒦), hV'X, hconj⟩
  · exact three (p := p) C 𝒦 hB (ws n₁) (Vs n₁) Vinf (hbs n₁ hn₁).1 hw0 hbinf htri hdiag
      (lemma6 (p := p) C 𝒦 hB (ws n₁) (Vs n₁) (hbs n₁ hn₁).1 (hbs n₁ hn₁).2)
      (lemma6 (p := p) C 𝒦 hB 0 Vinf hbinf hL2ArchimedeanRestriction)
      (fun I _ E ϖ hϖ => crystallineFamilyExistence_holds (p := p) C ws Vs Vinf S hSinf h71 hne 𝒦 hB (fun n hn => (hbs n hn).1) n₁ hn₁ I E ϖ hϖ)

end ArtinAllFieldsProofs.ResiduallyTrivialTowers
