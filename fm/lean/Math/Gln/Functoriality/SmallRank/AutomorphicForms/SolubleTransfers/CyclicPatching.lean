import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange TemperedAtInfinityOfSupercuspidal)
namespace CyclicPatching
theorem isTotallyComplex_of_le₃ {a b : Fld} (h : a ≤ b) (t : IsTotallyComplex a) : IsTotallyComplex b := by
  let _ := (incl h).toAlgebra
  exact isTotallyComplex_of_algebra a b
theorem split_of {K K₁ : Fld} [NumberField K] [NumberField K₁] {t τ} {χ : Hecke Q0}
    (C : CycExt K K₁ 2 t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) χ)) {v : AutomorphicTensorProduct.Pl K} (h : lch χ (und (rationals_le K) v) = 1) : SplitIn C.le v := by
  refine (splitIn_iff AutomorphicTensorProduct.places C Nat.prime_two v).2 ?_
  rw [localCharacter_nmH_eq_characterCompNorm rfl, h]; rfl
theorem square (hQ : SplitImaginaryQuadraticExists₂) (hC : Cmp) (hT : TwF) {k k' : Fld} [NumberField k] [NumberField k'] {d s σ η}
    (C : CycExt k k' d s σ η) (hd : d.Prime) (a : Adm k) (B : Finset (AutomorphicTensorProduct.Pl k)) :
    ∃ (k₁ k₁' : Fld) (_ : NumberField k₁) (_ : NumberField k₁') (s₁ : _) (σ₁ : _) (η₁ : _) (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁)
      (s₂ : _) (σ₂ : _) (η₂ : _) (C₂ : CycExt k' k₁' 2 s₂ σ₂ η₂) (s₃ : _) (σ₃ : _) (η₃ : _) (_ : CycExt k₁ k₁' d s₃ σ₃ η₃),
      k₁ ≠ k' ∧ Adm k' ∧ Adm k₁ ∧ IsTotallyComplex k₁ ∧ IsTotallyComplex k₁' ∧ (∀ v ∈ B, SplitIn C₁.le v) ∧
      ∀ w, und C.le w ∈ B → SplitIn C₂.le w := by
  obtain ⟨E, _, s0, σ0, χ, cm, C0, hR, hE⟩ := hQ k' (B.image (und (rationals_le k)))
  obtain ⟨n1, -⟩ := hT.2.2.2.2.2.2 k E
  obtain ⟨n2, -⟩ := hT.2.2.2.2.2.2 k' E
  have e1 := (hE k C.le).1
  have e2 := (hE k' le_rfl).1
  obtain ⟨s₁, σ₁, -, C₁⟩ := (hC Q0 E 2 s0 σ0 χ C0 Nat.prime_two k (k ⊔ E) (rationals_le k) rfl).resolve_left e1
  obtain ⟨s₂, σ₂, -, C₂⟩ := (hC Q0 E 2 s0 σ0 χ C0 Nat.prime_two k' (k' ⊔ E) (rationals_le k') rfl).resolve_left e2
  have hne : k ⊔ E ≠ k' := fun e => e2 (e ▸ le_sup_right)
  have e3 : k' ⊔ E = (k ⊔ E) ⊔ k' := by
    rw [sup_right_comm, sup_eq_right.2 C.le]
  obtain ⟨s₃, σ₃, -, C₃⟩ := (hC k k' d s σ η C hd (k ⊔ E) (k' ⊔ E) le_sup_left e3).resolve_left
    fun h => hne (CompositumBaseChange.eq_of_le C C₁ hd h)
  have tE : IsTotallyComplex E := inferInstance
  refine ⟨k ⊔ E, k' ⊔ E, n1, n2, s₁, σ₁, _, C₁, s₂, σ₂, _, C₂, s₃, σ₃, _, C₃, hne, ?_, ?_, isTotallyComplex_of_le₃ le_sup_right tE,
    isTotallyComplex_of_le₃ le_sup_right tE, fun v hv => split_of C₁ (hR _ (Finset.mem_image_of_mem _ hv)), fun w hw => split_of C₂ (hR _ ?_)⟩
  · exact (hT.1 1 k k' (PrimeCyclicTowerLe.step 0 k k k' d s σ η C (PrimeCyclicTowerLe.refl 0 k) hd)).2.2.2.2.2 inferInstance a
  · exact (hT.1 1 k _ (PrimeCyclicTowerLe.step 0 k k _ 2 _ _ _ C₁ (PrimeCyclicTowerLe.refl 0 k) Nat.prime_two)).2.2.2.2.2 inferInstance a
  · rw [BaseChangeAndInduction.placeUnder_trans₂ (rationals_le k) C.le w]; exact Finset.mem_image_of_mem _ hw
end CyclicPatching
open CompositumBaseChange in
theorem aIm (h : ComplexCyclicInductionAndBaseChange) (hQ : SplitImaginaryQuadraticExists₂) (hC : Cmp) (hT : TwF) : AIm := by
  intro k k' _ _ d s σ η C hd ad b ub
  have P := AutomorphicTensorProduct.places
  have hG := BaseChangeAndInduction.Main.glob
  have hW := BaseChangeAndInduction.Main.wOps
  obtain ⟨A, uA, hA⟩ := BaseChangeAndInduction.Main.patchI k (KnownInductionSupportPlaces C.le b) (InductionSupport C.le η d b) (tt C.le b) (fun B => by
    obtain ⟨k₁, k₁', _, _, s₁, σ₁, η₁, C₁, s₂, σ₂, η₂, C₂, s₃, σ₃, η₃, C₃, hne, a', a₁, t₁, t₁', h1, h3⟩ :=
      CyclicPatching.square hQ hC hT C hd ad B
    obtain ⟨-, bc1, F1⟩ := h k k₁ 2 s₁ σ₁ η₁ C₁ Nat.prime_two ad (Or.inr ⟨rfl, t₁⟩)
    obtain ⟨-, bc2, -⟩ := h k' k₁' 2 s₂ σ₂ η₂ C₂ Nat.prime_two a' (Or.inr ⟨rfl, t₁'⟩)
    obtain ⟨ai3, -, -⟩ := h k₁ k₁' d s₃ σ₃ η₃ C₃ hd a₁ (Or.inl t₁)
    obtain ⟨b1, ub1, wb1, eb1⟩ := bc2 b ub
    obtain ⟨A₁, uA₁, wA₁, eA₁⟩ := hasAutomorphicInduction_mem hW C₃.le b1 (fun π hπ => ai3 π (ub1 π hπ)) ub1
    refine ⟨k₁, inferInstance, s₁, σ₁, η₁, C₁, A₁, F1, TwistActionPoleCount.hasBaseChange_of_unitary_of_cusp hW C₁.le bc1, uA₁,
      sat_ae P hG C C₁ C₂ C₃ hd hne b wb1 wA₁, fun v hvB hvG => ⟨h1 v hvB, fun v₁ e he => ?_⟩⟩
    by_cases sv : SplitIn C.le v
    · rw [InductionSupport, if_pos sv]
      exact exact_split P C C₁ C₂ C₃ hd hne b eb1 eA₁ sv (fun w hw => h3 w (by rw [hw]; exact hvB)) he
    · rw [InductionSupport, if_neg sv]
      obtain ⟨w, hw, hs⟩ := hvG.resolve_left sv
      have mw : und C.le w = v := BaseChangeAndInduction.mem_placesOver₆.1 (by rw [hw]; exact Finset.mem_singleton_self _)
      exact isobaricSupport_eq_map_pull_inductionDatum P BaseChangeAndInduction.Main.locN hG C C₁ C₂ C₃ hd hne b ub1 uA₁ wA₁ eb1 hw hs (h3 w (by rw [mw]; exact hvB)) he)
  exact hasAutomorphicInduction_of P hG C hd uA hA
open SplitPlaceTransport in
theorem bCm (h : ComplexCyclicInductionAndBaseChange) (hQ : SplitImaginaryQuadraticExists₂) (hC : Cmp) (hT : TwF) : BCm := by
  intro k k' _ _ d s σ η C hd ad a ua
  have hPl := AutomorphicTensorProduct.places
  have hG := BaseChangeAndInduction.Main.glob
  have hW := BaseChangeAndInduction.Main.wOps
  have hE := BaseChangeAndInduction.Main.exponentBounds_holds
  let Gs : Set (AutomorphicTensorProduct.Pl k') := {w | (∃ e, IsSplitCompletionIso (incl C.le) (und C.le w) w e) ∨ (a.f.loc (und C.le w)).Sph}
  let t : AutomorphicTensorProduct.Pl k' → Multiset ℂ := fun w => (satI {a} (und C.le w)).map (· ^ fd C.le w)
  obtain ⟨A', uA', hA'⟩ := BaseChangeAndInduction.Main.patchI k' Gs (BaseChangeExpectedSupport C.le a) t fun B => by
    obtain ⟨k1, k1', _, _, s1, σ1, η1, C1, s2, σ2, η2, C2, s3, σ3, η3, C3, hne, a', a₁, t₁, t₁', sp1, sp3⟩ :=
      CyclicPatching.square hQ hC hT C hd ad (B.image (und C.le))
    obtain ⟨-, bc1, -⟩ := h k k1 2 s1 σ1 η1 C1 Nat.prime_two ad (Or.inr ⟨rfl, t₁⟩)
    obtain ⟨-, bc2, F2⟩ := h k' k1' 2 s2 σ2 η2 C2 Nat.prime_two a' (Or.inr ⟨rfl, t₁'⟩)
    obtain ⟨-, bc3, -⟩ := h k1 k1' d s3 σ3 η3 C3 hd a₁ (Or.inl t₁)
    obtain ⟨A0, uA0, wA0, x0⟩ := bc1 a ua
    obtain ⟨A1, uA1, wA1, x1⟩ := TwistActionPoleCount.hasBaseChange_of_unitary_of_cusp hW C3.le bc3 A0 uA0
    refine ⟨k1', inferInstance, s2, σ2, η2, C2, A1, F2, TwistActionPoleCount.hasBaseChange_of_unitary_of_cusp hW C2.le bc2, uA1, ?_, fun w hB hGw => ?_⟩
    · have tr := ((hW k k1 C1.le {a} {a} A0 A0).2 wA0).2.2.2.2.2 k1' C3.le A1 wA1
      filter_upwards [tr] with w1 h1
      refine h1.trans ?_
      change (satI {a} (und (C.le.trans C2.le) w1)).map (· ^ fd (C.le.trans C2.le) w1) =
        ((satI {a} (und C.le (und C2.le w1))).map (· ^ fd C.le (und C2.le w1))).map (· ^ fd C2.le w1)
      rw [BaseChangeAndInduction.placeUnder_trans₂ C.le C2.le w1, BaseChangeAndInduction.fd_trans C.le C2.le w1, Multiset.map_map]
      exact Multiset.map_congr rfl fun x _ => pow_mul _ _ _
    · have hv : und C.le w ∈ B.image (und C.le) := Finset.mem_image_of_mem _ hB
      exact ⟨sp3 w hv, fun w1 e1 he1 =>
        exact_step hPl BaseChangeAndInduction.Main.locN hG hE C hd C1 C2 C3 a ua uA0 uA1 wA1 x0 x1 hGw (sp1 _ hv) he1⟩
  exact final_step hG hE C.le a ua uA' hA'
theorem aC (h : ComplexCyclicInductionAndBaseChange) (hQ : SplitImaginaryQuadraticExists₂) (hC : Cmp) (hT : TwF) : CyclicInductionAndBaseChange := fun k k' _ _ d s σ η C hd ad =>
  have a := aIm h hQ hC hT k k' d s σ η C hd ad
  have b := bCm h hQ hC hT k k' d s σ η C hd ad
  ⟨a, b, BaseChangeAndInduction.Main.f33 k k' d s σ η C hd a b⟩
end SolubleTowers
