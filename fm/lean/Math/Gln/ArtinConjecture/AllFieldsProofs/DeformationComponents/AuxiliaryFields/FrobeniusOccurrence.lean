import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.FrobeniusOccurrence
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TiltApproximation.Approximation
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.StableLattice.Lattice
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ConjugateRestriction.Main
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FinitelyManyComponents.Main
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ResiduallyTrivialRestriction.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.CrystallinePath
open ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def Lemma3P : Prop :=
  ∀ (n : ℕ) (h : Fin (n + 1) → ℤ) (w : ℕ), Odd p → 1 ≤ n → (∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) →
    ∀ 𝒦 : PField p, KPlain 𝒦 → K0 p ≤ 𝒦 →
      ∃ 𝒦₁ : PField p, IsGaloisTower₂ 𝒦 𝒦₁ ∧ Plain 𝒦₁ ∧
        ∀ (E : PField p) (a : Fin (n + 1) → PadicAlgCl p), IsTotallyRamifiedCoefficientField₂ E → IsDistinguishedParameter E a →
          ∃ V : PadicHodge.LRep p (n + 1), IsCompanionCrystallineRep 𝒦₁ E h w a V

variable (p) in
def PlainFieldFrobeniusFamily : Prop :=
  ∀ (n : ℕ) (h : Fin (n + 1) → ℤ) (w : ℕ), Odd p → 1 ≤ n → (∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) →
    ∀ 𝒦 : PField p, KPlain 𝒦 → K0 p ≤ 𝒦 →
      ∃ 𝒦₁ : PField p, IsGaloisTower₂ 𝒦 𝒦₁ ∧ Plain 𝒦₁ ∧
        ∃ V : PField p → (Fin (n + 1) → PadicAlgCl p) → PadicHodge.LRep p (n + 1),
          (∀ E a, IsTotallyRamifiedCoefficientField₂ E → IsDistinguishedParameter E a → IsCompanionCrystallineRep 𝒦₁ E h w a (V E a)) ∧
          ∃ 𝒦₂ : PField p, IsGaloisTower₂ 𝒦₁ 𝒦₂ ∧ Plain 𝒦₂ ∧
            ∃ (k : ℕ) (E' : Fin k → PField p) (a' : Fin k → Fin (n + 1) → PadicAlgCl p),
              (∀ j, IsTotallyRamifiedCoefficientField₂ (E' j) ∧ IsDistinguishedParameter (E' j) (a' j)) ∧
              ∀ E a, IsTotallyRamifiedCoefficientField₂ E → IsDistinguishedParameter E a → ∃ (j : Fin k) (X X' : GL (Fin (n + 1)) (PadicAlgCl p)),
                Connects 𝒦₂ (wt h w) (fun g => X⁻¹ * V E a g * X) (fun g => X'⁻¹ * V (E' j) (a' j) g * X')

variable (p) in
def NApproxPlain : Prop := ∀ 𝒦 : PField p, KPlain 𝒦 → ∀ κ m : ℕ, ∃ 𝒦' : PField p, IsGaloisTower₂ 𝒦 𝒦' ∧ Plain 𝒦' ∧ HasApprox 𝒦' κ m

variable (p) in
def LatticeReductionOfRepresentation : Prop :=
  ∀ (N : ℕ) (𝒦₁ E : PField p) (V : PadicHodge.LRep p N), FiniteDimensional ℚ_[p] 𝒦₁ → IsTotallyRamifiedCoefficientField₂ E →
    PadicHodge.IsRepL 𝒦₁.fixingSubgroup V → (∀ g ∈ 𝒦₁.fixingSubgroup, ∀ i j, (V g).val i j ∈ E) →
    ∃ X : GL (Fin N) (PadicAlgCl p), ∀ g ∈ 𝒦₁.fixingSubgroup, ∀ i j,
      ‖(X⁻¹ * V g * X).val i j‖ ≤ 1 ∧ ‖(X⁻¹ * V g * X).val i j ^ p ^ 2 - (X⁻¹ * V g * X).val i j‖ < 1

variable (p) in
def TameTowerPlainField : Prop :=
  ∀ (n : ℕ) (h : Fin (n + 1) → ℤ) (w : ℕ), Odd p → 1 ≤ n → (∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) →
    ∀ (𝒦 𝒦₁ : PField p) (u' : PadicAlgCl p), KPlain 𝒦 → K0 p ≤ 𝒦 → IsGaloisTower₂ 𝒦 𝒦₁ → Plain 𝒦₁ → u' ∈ 𝒦₁ →
    ∃ 𝒦₂ : PField p, IsGaloisTower₂ 𝒦₁ 𝒦₂ ∧ Plain 𝒦₂ ∧
    ∀ (E : PField p) (a : Fin (n + 1) → PadicHodge.OE E) (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E))
      (P P' M : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) (ρ : PadicHodge.Γ p → GL (Fin (n + 1)) (PadicAlgCl p)),
      IsTotallyRamifiedCoefficientField₂ E → IsDistinguishedParameter E (fun i => (a i : PadicAlgCl p)) → IsEmbeddingIdempotentPair E e₀ e₁ →
      P.map (PadicHodge.mφ p _).B = P * IdempotentGluedFrobeniusMatrix E e₀ e₁ h w a → M.map (PadicHodge.mφ p _).B = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ mTop h w • M →
      PadicHodge.IsRepL 𝒦₁.fixingSubgroup ρ → (∀ g ∈ 𝒦₁.fixingSubgroup, ∀ i j, (ρ g).val i j ∈ E) →
      P' * P = PadicHodge.tB p (PadicHodge.OE E) ^ mTop h w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) →
      ActOn E 𝒦₁.fixingSubgroup (2 * mTop h w) ρ (P' * M) →
      ∃ X : GL (Fin (n + 1)) (PadicAlgCl p), IsLiftQ (fun s : 𝒦₂.fixingSubgroup => (X⁻¹ * ρ s * X).val)

variable (p) in
def CrystallineLiftComponentExists : Prop :=
  ∀ (n : ℕ) (𝒦₂ : PField p) (m : PadicHodge.Γ p → Fin (n + 1) → ℤ) (I : Type) (U : I → PadicHodge.LRep p (n + 1)), Plain 𝒦₂ →
    (∀ i, IsLiftQ (fun s : 𝒦₂.fixingSubgroup => (U i s).val) ∧ IsCrys 𝒦₂ m (U i)) →
    ∃ (k : ℕ) (j : Fin k → I), ∀ i, ∃ l, Connects 𝒦₂ m (U i) (U (j l))

theorem nApproxPlain : NApproxPlain p := exists_approx
theorem nRed : LatticeReductionOfRepresentation p := fun _ _ _ _ _ hE hV hV' =>
  let ⟨X, hX⟩ := ArtinAllFieldsProofs.CompactStableLattice.exists_basis hV hV'
  ⟨X, fun g hg i j => ⟨(hX g hg i j).2, hE.2.2 _ (hX g hg i j).1 (hX g hg i j).2⟩⟩
theorem nTame : TameTowerPlainField p := by
  intro n h w _ _ _ 𝒦 𝒦₁ u' _ _ _ h1 _
  obtain ⟨𝒦₂, hT, h2, hk⟩ := ArtinAllFieldsProofs.TameResiduallyTrivialRestriction.tame_main n 𝒦₁ h1
  exact ⟨𝒦₂, hT, h2, fun E a e₀ e₁ P P' M ρ hE _ _ _ _ hρ hval _ _ => hk E ρ hE.1 hE.2.2 hρ hval⟩
theorem nComp : CrystallineLiftComponentExists p := fun n 𝒦₂ m _ U h hU =>
  ArtinAllFieldsProofs.GenericFibreComponents.exists_classes n 𝒦₂ h.fd m U hU
theorem lemma3P_of (h1 : Lemma3 p) (h2 : NApproxPlain p) : Lemma3P p := by
  intro n h w hp hn hh 𝒦 hK h0
  obtain ⟨κ, m₀, hL⟩ := h1 n h w hp hn hh
  obtain ⟨𝒦₁, hT, hP, hA⟩ := h2 𝒦 hK κ m₀
  refine ⟨𝒦₁, hT, hP, fun E a hE ha => hL 𝒦₁ hP.fd (h0.trans ?_) hA E a hE ha⟩
  clear hP hA ha
  induction hT with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans hstep.1
theorem plainFieldFrobeniusFamily_of_reduction_tame_component (h0 : Lemma1 p) (h1 : ExistsEmbeddingIdempotentPair p) (h2 : NPeriods p) (h3 : NDwork p) (h4 : NFrobBasis p)
    (h5 : NPerturb p) (h6 : NAction p) (h7 : ActionRepIsCrystalline p) (h8 : NCharpoly p) (h9 : TwistStep p) (h10 : UnbrokenOfPoly p)
    (h11 : NApproxPlain p) (h12 : LatticeReductionOfRepresentation p) (h13 : TameTowerPlainField p) (h14 : CrystallineLiftComponentExists p) : PlainFieldFrobeniusFamily p := by
  classical
  intro n h w hp hn hg 𝒦 hK hK0
  obtain ⟨κ, m₀, hcon⟩ := ArtinAllFieldsProofs.CrystallineTwistRestriction.construct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hn h w hg
  obtain ⟨𝒦₁, hT₁, hP₁, u', hu, r, d, hap⟩ := h11 𝒦 hK κ m₀
  have hK1 : K0 p ≤ 𝒦₁ := hK0.trans (ArtinAllFieldsProofs.CrystallineTwistRestriction.le_of_tower₁₄ hT₁)
  let ρ : PField p → (Fin (n + 1) → PadicAlgCl p) → PadicHodge.LRep p (n + 1) := fun E a =>
    if H : IsTotallyRamifiedCoefficientField₂ E ∧ IsDistinguishedParameter E a then
      (hcon 𝒦₁ u' hP₁.fd hK1 hu ⟨r, d, hap⟩ E (fun i => ⟨a i, H.2.1 i⟩) H.1 H.2).choose
    else 1
  have hρ : ∀ E a (hE : IsTotallyRamifiedCoefficientField₂ E) (ha : IsDistinguishedParameter E a), ArtinAllFieldsProofs.CrystallineTwistRestriction.Data 𝒦₁ E h w (fun i => (⟨a i, ha.1 i⟩ : PadicHodge.OE E)) (ρ E a) := by
    intro E a hE ha
    simp only [ρ, dif_pos (And.intro hE ha)]
    exact (hcon 𝒦₁ u' hP₁.fd hK1 hu ⟨r, d, hap⟩ E _ hE ha).choose_spec
  refine ⟨𝒦₁, hT₁, hP₁, fun E a => twE (ρ E a) (h 0 + w), fun E a hE ha => (hρ E a hE ha).2, ?_⟩
  obtain ⟨𝒦₂, hT₂, hP₂, htame⟩ := h13 n h w hp hn hg 𝒦 𝒦₁ u' hK hK0 hT₁ hP₁ hu
  have hX : ∀ i : {x : PField p × (Fin (n + 1) → PadicAlgCl p) // IsTotallyRamifiedCoefficientField₂ x.1 ∧ IsDistinguishedParameter x.1 x.2},
      ∃ X : GL (Fin (n + 1)) (PadicAlgCl p), IsLiftQ (fun s : 𝒦₂.fixingSubgroup => (X⁻¹ * ρ i.1.1 i.1.2 s * X).val) := by
    rintro ⟨⟨E, a⟩, hE, ha⟩
    obtain ⟨⟨e₀, e₁, P, P', M, he, hP, hM, hr, hrE, hPP, hact⟩, -⟩ := hρ E a hE ha
    exact htame E (fun i => ⟨a i, ha.1 i⟩) e₀ e₁ P P' M _ hE ha he hP hM hr hrE hPP hact
  choose X hX using hX
  let U : {x : PField p × (Fin (n + 1) → PadicAlgCl p) // IsTotallyRamifiedCoefficientField₂ x.1 ∧ IsDistinguishedParameter x.1 x.2} → PadicHodge.LRep p (n + 1) :=
    fun i g => (X i)⁻¹ * twE (ρ i.1.1 i.1.2) (h 0 + w) g * X i
  obtain ⟨k, j, hj⟩ := h14 n 𝒦₂ (wt h w) _ U hP₂ fun i =>
    ⟨ArtinAllFieldsProofs.CrystallineTwistRestriction.lift_twist hP₂ _ (hX i), ArtinAllFieldsProofs.CrystallineTwistRestriction.crys_res_conj hP₂.fd (ArtinAllFieldsProofs.CrystallineTwistRestriction.le_of_tower₁₄ hT₂) (X i) (hρ _ _ i.2.1 i.2.2).2.2.1⟩
  refine ⟨𝒦₂, hT₂, hP₂, k, fun l => (j l).1.1, fun l => (j l).1.2, fun l => (j l).2, fun E a hE ha => ?_⟩
  obtain ⟨l, hl⟩ := hj ⟨(E, a), hE, ha⟩
  exact ⟨l, X ⟨(E, a), hE, ha⟩, X (j l), hl⟩

end ThetaMeasures.CrystallinePath
