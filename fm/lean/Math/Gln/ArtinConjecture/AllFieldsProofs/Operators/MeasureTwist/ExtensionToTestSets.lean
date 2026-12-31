import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.TwoMaps
import Gln.ArtinConjecture.AllFieldsProofs.Operators.TestSetExtension.UnionsAndTranslates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)


variable (N) in
theorem off (hS : S.IsUniv) (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [PComplete p O]
    [Algebra (Z2 p) O] [Module.Finite (Z2 p) O] (η : G →* Oˣ) (hη : ∀ g, (η g : O) - 1 ∈ maximalIdeal O)
    (hfin : ∃ n, 0 < n ∧ ∀ g, η g ^ n = 1) (ι : O →+* ℂ_[p]) (hi : Function.Injective ι) (hι : IsPoint ι)
    (hz : ∀ z : Z2 p, ι (algebraMap _ O z) = ((z : PadicAlgCl p) : ℂ_[p])) (Z' : OpenSubgroup (Z2 p)ˣ) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (hZ' : (Z' : Subgroup (Z2 p)ˣ) ≤ χ.ker) (r : Pt K × Chars G ℂ_[p] → ℂ_[p])
    (h : ∀ V : Set (GL (Fin N) K), IsTest .univ V → V ⊆ cpt K N → (∀ z ∈ Z', ∀ x, cen N F z * x ∈ V ↔ x ∈ V) → ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s (triv N) y.1.χ → ∀ α, ∑ᶠ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * E.val ι (mT F s N S O η hη (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 O) else 0) α) y.2 = r y * ∑ᶠ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * E.val ι (mE F s N S O η hη (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 O) else 0) α) y.2) :
    ∀ V : Set (GL (Fin N) K), IsTest .univ V → (∀ z ∈ Z', ∀ x, cen N F z * x ∈ V ↔ x ∈ V) → ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s (triv N) y.1.χ → ∀ α, ∑ᶠ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * E.val ι (mT F s N S O η hη (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 O) else 0) α) y.2 = r y * ∑ᶠ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * E.val ι (mE F s N S O η hη (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 O) else 0) α) y.2 := by
  classical
  letI : Fintype ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) := Fintype.ofFinite _
  obtain ⟨θ, hθ, hlc, hθ1⟩ := exists_theta O η hη hfin ι hι
  have base : ∀ W : Set (GL (Fin N) K), IsTest .univ W → W ⊆ cpt K N → (∀ z ∈ Z', ∀ x, cen N F z * x ∈ W ↔ x ∈ W) →
      ArtinAllFieldsProofs.IndicatorTwistValues.PP F s S N Z' ι η θ χ r W :=
    fun W hW hWc hWs => (ArtinAllFieldsProofs.IndicatorTwistValues.claim_iff F s S Z' hι η hη θ hθ χ r W hW).1 (h W hW hWc hWs)
  have hcc : ∀ (c : GL (Fin N) K) (z : (Z2 p)ˣ) (k : GL (Fin N) K), c⁻¹ * (cen N F z * k) ∈ cpt K N ↔ c⁻¹ * k ∈ cpt K N :=
    fun c z k => by
      rw [← mul_assoc, ← ArtinAllFieldsProofs.UnitDeterminantTranslate.cen_comm F z c⁻¹, mul_assoc]; exact GroupRingFactorisation.cen_mul_mem
  have main : ∀ T : Finset (GL (Fin N) K), ∀ V : Set (GL (Fin N) K), IsTest .univ V → (∀ z ∈ Z', ∀ x, cen N F z * x ∈ V ↔ x ∈ V) →
      (∀ x ∈ V, ∃ c ∈ T, c⁻¹ * x ∈ cpt K N) → ArtinAllFieldsProofs.IndicatorTwistValues.PP F s S N Z' ι η θ χ r V := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro V hV hVs hT
      have e : V = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
        obtain ⟨c, hc, -⟩ := hT x hx
        simp at hc
      subst e
      exact base ∅ ⟨isCompact_empty, isOpen_empty, Set.subset_univ _⟩ (Set.empty_subset _) fun z _ x => by simp
    | insert c T hcT ih =>
      intro V hV hVs hT
      have hC : IsClopen {x : GL (Fin N) K | c⁻¹ * x ∈ cpt K N} := RationalInterpolation.isClopen_cpt.preimage (continuous_const.mul continuous_id)
      have t1 : IsTest .univ (V ∩ {x : GL (Fin N) K | c⁻¹ * x ∈ cpt K N}) :=
        ⟨hV.compact.inter_right hC.isClosed, hV.isOpen.inter hC.isOpen, Set.subset_univ _⟩
      have t2 : IsTest .univ (V \ {x : GL (Fin N) K | c⁻¹ * x ∈ cpt K N}) :=
        ⟨hV.compact.diff hC.isOpen, hV.isOpen.sdiff hC.isClosed, Set.subset_univ _⟩
      have P2 := ih (V \ {x : GL (Fin N) K | c⁻¹ * x ∈ cpt K N}) t2
        (fun z hz x => and_congr (hVs z hz x) (not_congr (hcc c z x))) fun x hx => by
          obtain ⟨d, hd, m⟩ := hT x hx.1
          rcases Finset.mem_insert.1 hd with rfl | hd
          · exact absurd m hx.2
          · exact ⟨d, hd, m⟩
      have tW : IsTest .univ ({k : GL (Fin N) K | c * k ∈ V} ∩ cpt K N) :=
        ⟨(ArtinAllFieldsProofs.TranslateIndicatorValues.test_pre V hV c).compact.inter_right RationalInterpolation.isClopen_cpt.isClosed,
          (ArtinAllFieldsProofs.TranslateIndicatorValues.test_pre V hV c).isOpen.inter RationalInterpolation.isClopen_cpt.isOpen, Set.subset_univ _⟩
      have sW : ∀ z ∈ Z', ∀ x, cen N F z * x ∈ {k : GL (Fin N) K | c * k ∈ V} ∩ cpt K N ↔ x ∈ {k : GL (Fin N) K | c * k ∈ V} ∩ cpt K N :=
        fun z hz x => by
          have e : c * (cen N F z * x) = cen N F z * (c * x) := by
            rw [← mul_assoc, ← mul_assoc, ArtinAllFieldsProofs.UnitDeterminantTranslate.cen_comm F z c]
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, e]
          exact and_congr (hVs z hz _) GroupRingFactorisation.cen_mul_mem
      have P1 := ArtinAllFieldsProofs.IndicatorTwistValues.pp_translate F s S Z' hι η hη hfin θ hθ hlc hθ1 χ r tW Set.inter_subset_right c⁻¹
        (base _ tW Set.inter_subset_right sW)
      have e1 : {x | c⁻¹ * x ∈ {k : GL (Fin N) K | c * k ∈ V} ∩ cpt K N} = V ∩ {x : GL (Fin N) K | c⁻¹ * x ∈ cpt K N} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mul_inv_cancel_left]
      rw [e1] at P1
      have hU := ArtinAllFieldsProofs.IndicatorTwistValues.pp_union_of_disjoint F s S Z' hι η hη hfin θ hlc hθ1 χ r t1 t2
        (Set.disjoint_left.2 fun x h1 h2 => h2.2 h1.2) P1 P2
      rwa [Set.inter_union_diff] at hU
  intro V hV hVs
  obtain ⟨T, hT⟩ := hV.compact.elim_finite_subcover (fun c : GL (Fin N) K => {x | c⁻¹ * x ∈ cpt K N})
    (fun c => (RationalInterpolation.isClopen_cpt.preimage (continuous_const.mul continuous_id)).isOpen)
    fun x _ => Set.mem_iUnion.2 ⟨x, by simpa using RationalInterpolation.one_mem_cpt⟩
  refine (ArtinAllFieldsProofs.IndicatorTwistValues.claim_iff F s S Z' hι η hη θ hθ χ r V hV).2 (main T V hV hVs fun x hx => ?_)
  have := hT hx
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at this
  obtain ⟨c, hc, m⟩ := this
  exact ⟨c, hc, m⟩

end ArtinAllFieldsProofs.CentralActionTwist
