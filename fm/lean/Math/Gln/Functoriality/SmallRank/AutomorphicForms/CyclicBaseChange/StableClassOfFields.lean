import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.CyclicPatching
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerTransfers
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.BaseChangeFibres
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange TemperedAtInfinityOfSupercuspidal)
namespace SolubleTransferFields
theorem square {𝒜 : Fld → Prop} (U : Up 𝒜) (hQ : SplitImaginaryQuadraticExists₂) (hC : Cmp) (hT : TwF) {k k' : Fld} [NumberField k] [NumberField k'] {d s σ η}
    (C : CycExt k k' d s σ η) (hd : d.Prime) (a : 𝒜 k) (B : Finset (AutomorphicTensorProduct.Pl k)) :
    ∃ (k₁ k₁' : Fld) (_ : NumberField k₁) (_ : NumberField k₁') (s₁ : _) (σ₁ : _) (η₁ : _) (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁)
      (s₂ : _) (σ₂ : _) (η₂ : _) (C₂ : CycExt k' k₁' 2 s₂ σ₂ η₂) (s₃ : _) (σ₃ : _) (η₃ : _) (_ : CycExt k₁ k₁' d s₃ σ₃ η₃),
      k₁ ≠ k' ∧ 𝒜 k' ∧ 𝒜 k₁ ∧ IsTotallyComplex k₁ ∧ IsTotallyComplex k₁' ∧ (∀ v ∈ B, SplitIn C₁.le v) ∧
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
  refine ⟨k ⊔ E, k' ⊔ E, n1, n2, s₁, σ₁, _, C₁, s₂, σ₂, _, C₂, s₃, σ₃, _, C₃, hne, ?_, ?_, SolubleTowers.CyclicPatching.isTotallyComplex_of_le₃ le_sup_right tE,
    SolubleTowers.CyclicPatching.isTotallyComplex_of_le₃ le_sup_right tE, fun v hv => SolubleTowers.CyclicPatching.split_of C₁ (hR _ (Finset.mem_image_of_mem _ hv)), fun w hw => SolubleTowers.CyclicPatching.split_of C₂ (hR _ ?_)⟩
  · exact U k k' C.le inferInstance a
  · exact U k _ C₁.le inferInstance a
  · rw [BaseChangeAndInduction.placeUnder_trans₂ (rationals_le k) C.le w]; exact Finset.mem_image_of_mem _ hw
end SolubleTransferFields
open CompositumBaseChange in
theorem aIm {𝒜 : Fld → Prop} (U : Up 𝒜) (h : ArthurClozelTotallyComplex 𝒜) (hQ : SplitImaginaryQuadraticExists₂) (hC : Cmp) (hT : TwF) :
    ForallCyclicOverClass 𝒜 fun k k' _ _ _ _ _ _ C => AllAutomorphicInduction C.le := by
  intro k k' _ _ d s σ η C hd ad b ub
  have P := AutomorphicTensorProduct.places
  have hG := BaseChangeAndInduction.Main.glob
  have hW := BaseChangeAndInduction.Main.wOps
  obtain ⟨A, uA, hA⟩ := BaseChangeAndInduction.Main.patchI k (KnownInductionSupportPlaces C.le b) (InductionSupport C.le η d b) (tt C.le b) (fun B => by
    obtain ⟨k₁, k₁', _, _, s₁, σ₁, η₁, C₁, s₂, σ₂, η₂, C₂, s₃, σ₃, η₃, C₃, hne, a', a₁, t₁, t₁', h1, h3⟩ :=
      SolubleTransferFields.square U hQ hC hT C hd ad B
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
theorem bCm {𝒜 : Fld → Prop} (U : Up 𝒜) (h : ArthurClozelTotallyComplex 𝒜) (hQ : SplitImaginaryQuadraticExists₂) (hC : Cmp) (hT : TwF) :
    ForallCyclicOverClass 𝒜 fun k k' _ _ _ _ _ _ C => AllUnitaryCuspFormsHaveBaseChange C.le := by
  intro k k' _ _ d s σ η C hd ad a ua
  have hPl := AutomorphicTensorProduct.places
  have hG := BaseChangeAndInduction.Main.glob
  have hW := BaseChangeAndInduction.Main.wOps
  have hE := BaseChangeAndInduction.Main.exponentBounds_holds
  let Gs : Set (AutomorphicTensorProduct.Pl k') := {w | (∃ e, IsSplitCompletionIso (incl C.le) (und C.le w) w e) ∨ (a.f.loc (und C.le w)).Sph}
  let t : AutomorphicTensorProduct.Pl k' → Multiset ℂ := fun w => (satI {a} (und C.le w)).map (· ^ fd C.le w)
  obtain ⟨A', uA', hA'⟩ := BaseChangeAndInduction.Main.patchI k' Gs (BaseChangeExpectedSupport C.le a) t fun B => by
    obtain ⟨k1, k1', _, _, s1, σ1, η1, C1, s2, σ2, η2, C2, s3, σ3, η3, C3, hne, a', a₁, t₁, t₁', sp1, sp3⟩ :=
      SolubleTransferFields.square U hQ hC hT C hd ad (B.image (und C.le))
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
theorem aC {𝒜 : Fld → Prop} (U : Up 𝒜) (h : ArthurClozelTotallyComplex 𝒜) (hQ : SplitImaginaryQuadraticExists₂) (hC : Cmp) (hT : TwF) : ArthurClozel₂ 𝒜 := fun k k' _ _ d s σ η C hd ad =>
  have a := aIm U h hQ hC hT k k' d s σ η C hd ad
  have b := bCm U h hQ hC hT k k' d s σ η C hd ad
  ⟨a, b, BaseChangeAndInduction.Main.f33 k k' d s σ η C hd a b⟩
end CyclicBaseChange.C
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.In
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllUnitaryCuspFormsHaveBaseChange WeakBaseChangeInfinitesimalCharacter)
namespace SolubleTransferFields
variable {𝒜 : Fld → Prop} {k k' K : Fld} [NumberField k] [NumberField k'] [NumberField K] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem gb_of_prime_cyclic_extension (I : AutomorphicTensorProduct.In) (O : WeakBaseChangeInfinitesimalCharacter) (U : Up 𝒜) (h : ArthurClozelTotallyComplex 𝒜) (C : CycExt k k' d s σ η) (hd : d.Prime) (ad : 𝒜 k)
    (c : IsTotallyComplex k ∨ (d = 2 ∧ IsTotallyComplex k')) : BaseChangePreservesInfChar C.le :=
  ⟨fun A u => by
    obtain ⟨A', u', w, -⟩ := TwistActionPoleCount.hasBaseChange_of_unitary_of_cusp I.wops C.le (h k k' d s σ η C hd ad c).2.1 A u
    exact ⟨A', u', w⟩, fun A A' u u' w => (O k k' d s σ η C hd c A A' u u').1 w⟩
theorem gb_adjoin_imaginary_quadratic₂ (I : AutomorphicTensorProduct.In) (O : WeakBaseChangeInfinitesimalCharacter) (U : Up 𝒜) (h : ArthurClozelTotallyComplex 𝒜) (cm : Cmp) (T : TwF) {E : Fld} [NumberField E] [IsCMField E] {s σ χ}
    (CE : CycExt Q0 E 2 s σ χ) (nE : ¬ E ≤ k) (ad : 𝒜 k) (e : K = k ⊔ E) :
    ∃ l : k ≤ K, BaseChangePreservesInfChar l ∧ IsTotallyComplex K ∧ 𝒜 K := by
  obtain ⟨t, τ, -, C⟩ := (cm Q0 E 2 s σ χ CE Nat.prime_two k K (rationals_le k) e).resolve_left nE
  have tc : IsTotallyComplex K := isTotallyComplex_of_le₄ (k := E) (e ▸ le_sup_right)
  exact ⟨C.le, gb_of_prime_cyclic_extension I O U h C Nat.prime_two ad (.inr ⟨rfl, tc⟩), tc, U k K C.le inferInstance ad⟩
theorem top (I : AutomorphicTensorProduct.In) (O : WeakBaseChangeInfinitesimalCharacter) (U : Up 𝒜) (h : ArthurClozelTotallyComplex 𝒜) (q : SplitImaginaryQuadraticExists₂) (cm : Cmp) (T : TwF) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (ad : 𝒜 k) : ∃ (K : Fld) (_ : NumberField K) (l : k' ≤ K), BaseChangePreservesInfChar l ∧ BaseChangePreservesInfChar (C.le.trans l) := by
  obtain ⟨E, _, s₀, σ₀, χ, _, CE, -, hE⟩ := q k' ∅
  obtain ⟨n1, -⟩ := T.2.2.2.2.2.2 k E
  obtain ⟨n2, -⟩ := T.2.2.2.2.2.2 k' E
  obtain ⟨l1, g1, t1, a1⟩ := gb_adjoin_imaginary_quadratic₂ I O U h cm T CE (hE k C.le).1 ad (K := k ⊔ E) rfl
  have e : k' ⊔ E = (k ⊔ E) ⊔ k' := by
    rw [sup_comm (k ⊔ E), ← sup_assoc, sup_eq_left.2 C.le]
  rcases cm k k' d s σ η C hd (k ⊔ E) (k' ⊔ E) l1 e with l | ⟨t, τ, -, C1⟩
  · obtain ⟨l2, g2, -⟩ := gb_adjoin_imaginary_quadratic₂ I O U h cm T CE (hE k' le_rfl).1 ((U k k' C.le inferInstance ad)) (K := k ⊔ E)
      (by rw [e, sup_eq_left.2 l])
    exact ⟨_, n1, l2, g2, g1⟩
  · obtain ⟨l2, g2, -⟩ := gb_adjoin_imaginary_quadratic₂ I O U h cm T CE (hE k' le_rfl).1 ((U k k' C.le inferInstance ad)) (K := k' ⊔ E) rfl
    exact ⟨_, n2, l2, g2, g1.trans I (gb_of_prime_cyclic_extension I O U h C1 hd a1 (.inl t1))⟩
theorem infChar_weakBaseChange (I : AutomorphicTensorProduct.In) (O : WeakBaseChangeInfinitesimalCharacter) (U : Up 𝒜) (h : ArthurClozelTotallyComplex 𝒜) (q : SplitImaginaryQuadraticExists₂) (cm : Cmp) (T : TwF) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (ad : 𝒜 k) (A : Isob k) (A' : Isob k') (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A') (w : WBC C.le A A') (φ : k' →+* ℂ) :
    isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl C.le)) := by
  obtain ⟨K, _, l, g', g⟩ := top I O U h q cm T C hd ad
  obtain ⟨B, uB, wB⟩ := g'.1 A' u'
  obtain ⟨ψ, rfl⟩ := InductionSelfDuality.exists_ext l φ
  rw [← g'.2 A' B u' uB wB, g.2 A B u uB (((I.wops k k' C.le A A A' A').2 w).2.2.2.2.2 K l B wB)]
  rfl
end SolubleTransferFields
theorem infCharCompatibility_of_arthurClozel {𝒜 : Fld → Prop} (U : Up 𝒜) (I : AutomorphicTensorProduct.In) (O : UnitaryConverseTheorem.SolubleBaseChangeInduction.WeakBaseChangeInfinitesimalCharacter) (h : ArthurClozelTotallyComplex 𝒜) (q : SplitImaginaryQuadraticExists₂) (cm : Cmp) (T : TwF) : InfCharCompatibility 𝒜 := by
  intro k k' _ _ d s σ η C hd ad A A' u u'
  refine ⟨SolubleTransferFields.infChar_weakBaseChange I O U h q cm T C hd ad A A' u u', fun w φ => ?_⟩
  obtain ⟨ψ, rfl⟩ := InductionSelfDuality.exists_ext C.le φ
  rw [← SolubleTransferFields.infChar_weakBaseChange I O U h q cm T C hd ad A _ u (TwistActionPoleCount.unit_orb σ d u') ((I.p1 k k' d s σ η C hd A A A' A' u u u' u').2.1.1 w).1,
    infChar_orbit_eq_sum, sum_fib C hd ψ (isobaricInfinitesimalCharacter A')]
end CyclicBaseChange.C
end
end
section
open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction)
def BCt (𝒜 : Fld → Prop) : Prop := ∀ (n : ℕ) (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K), 𝒜 k → PrimeCyclicTowerLe n k K → ∀ A : Isob k,
  ∃ A', rank A' = rank A ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' ∧ A.card ≤ A'.card ∧ ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))) ∧
    ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w)
def AIt (𝒜 : Fld → Prop) : Prop := ∀ (n : ℕ) (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K), 𝒜 k → PrimeCyclicTowerLe n k K → ∀ B : Isob K, AutomorphicTensorProduct.Unit B →
  ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h B A ∧
    ∀ φ, isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : K →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter B φ'
namespace SolubleTransferFields
variable {𝒜 : Fld → Prop}
section
open SolubleTowers.NonUnitaryCyclicLifts
set_option backward.isDefEq.respectTransparency false in
theorem baseChange_tower_aux (U : Up 𝒜) (I : AutomorphicTensorProduct.In) (hN : NonUnitaryIsobaricCyclicTransfer) (h : ArthurClozel₂ 𝒜) (hI : InfCharCompatibility 𝒜) {n : ℕ} {k K : Fld} (t : PrimeCyclicTowerLe n k K) :
    ∀ [NumberField k] [NumberField K] (hle : k ≤ K), 𝒜 k → ∀ A : Isob k,
    ∃ A', rank A' = rank A ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' ∧ A.card ≤ A'.card ∧ ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl hle))) ∧
      ∀ w, SphI A (und hle w) → SphI A' w ∧ satI A' w = (satI A (und hle w)).map (· ^ fd hle w) := by
  induction t with
  | refl n k =>
    intro _ _ hle _ A
    have e : ∀ w, und hle w = w := fun w => ((AutomorphicTensorProduct.splitF k k k le_rfl le_rfl).2.2.2.1 w).1
    refine ⟨A, rfl, fun u => ⟨u, le_rfl, fun φ => ?_⟩, fun w s => ?_⟩
    · congr 1
    · rw [e] at s ⊢
      have : fd hle w = 1 := BaseChangeAndInduction.LocalBaseChange₃.fd_refl w
      simp [s, this]
  | step n k₀ k' k'' d s σ η C t hp ih =>
    intro _ _ hle adm A
    have h1 := twLe t
    have adm' : 𝒜 k' := U _ _ h1 inferInstance adm
    obtain ⟨A1, r1, u1, e1⟩ := ih h1 adm A
    obtain ⟨-, bc, -⟩ := h k' k'' d s σ η C hp adm'
    obtain ⟨A2, r2, u2, e2⟩ := one hN C hp bc A1
    refine ⟨A2, r2.trans r1, fun uA => ?_, fun w hw => ?_⟩
    · obtain ⟨uA1, c1, i1⟩ := u1 uA
      obtain ⟨uA2, c2⟩ := u2 uA1
      have W : WBC C.le A1 A2 := by
        filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := C.le) (sph_ev I A1)] with w s using (e2 w s).2
      refine ⟨uA2, c1.trans c2, fun φ => ?_⟩
      rw [(hI k' k'' d s σ η C hp adm' A1 A2 uA1 uA2).1 W φ, i1]
      rfl
    · have sp := (AutomorphicTensorProduct.splitF k₀ k' k'' h1 C.le).1 w
      have hw' : SphI A (und h1 (und C.le w)) := sp.1 ▸ hw
      obtain ⟨a, b⟩ := e1 _ hw'
      obtain ⟨c, d'⟩ := e2 w a
      refine ⟨c, ?_⟩
      have s1 : und hle w = und h1 (und C.le w) := sp.1
      have s2 : fd hle w = fd h1 (und C.le w) * fd C.le w := sp.2
      rw [d', b, Multiset.map_map, s1, s2]
      exact Multiset.map_congr rfl fun x _ => (pow_mul x _ _).symm
end
section
open SolubleTowers.InductionAlongTowers
theorem go (U : Up 𝒜) (hAC : ArthurClozel₂ 𝒜) (IA : InfCharCompatibility 𝒜) (F : TwF) (n : ℕ) (k K : Fld) (t : PrimeCyclicTowerLe n k K) : ∀ [NumberField k] [NumberField K] (h : k ≤ K), 𝒜 k →
    ∀ B : Isob K, AutomorphicTensorProduct.Unit B → ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h B A ∧
      ∀ φ, isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : K →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter B φ' := by
  induction t with
  | refl n k =>
    intro _ _ h ad B u
    refine ⟨B, u, isWeakInduction_self h B, fun φ => ?_⟩
    have e : ∀ φ' : k →+* ℂ, φ'.comp (incl h) = φ' := fun _ => RingHom.ext fun _ => rfl
    simp only [e]
    rw [Finset.filter_eq' Finset.univ φ]
    simp
  | step n k k' k'' d s σ η C t hd ih =>
    intro _ _ h ad B u
    have hk := (F.1 n k k' t).1
    have ad' := U _ _ hk inferInstance ad
    obtain ⟨A', u', w', -⟩ := hasAutomorphicInduction_of_unitary C.le (hAC k' k'' d s σ η C hd ad').1 B u
    obtain ⟨A, uA, wA, iA⟩ := ih hk ad A' u'
    have i' := (IA k' k'' d s σ η C hd ad' A' B u' u).2 w'
    refine ⟨A, uA, TotallyRealFunctoriality.isWeakInduction_trans wA w', fun φ => ?_⟩
    have cc : ∀ φ'' : k'' →+* ℂ, (φ''.comp (incl C.le)).comp (incl hk) = φ''.comp (incl h) := fun _ => RingHom.ext fun _ => rfl
    rw [iA φ, Finset.sum_congr rfl fun φ' _ => i' φ',
      ← Finset.sum_fiberwise_of_maps_to (g := fun φ'' : k'' →+* ℂ => φ''.comp (incl C.le))
        (t := Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl hk) = φ)) (fun φ'' hφ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
          rw [cc, hφ])]
    refine Finset.sum_congr rfl fun φ' hφ' => Finset.sum_congr ?_ fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ'
    ext φ''
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e => ⟨by rw [← cc, e, hφ'], e⟩, fun e => e.2⟩
end
section
open SolubleTowers.E1
variable {k K : Fld} [NumberField k] [NumberField K]
theorem r1 [Algebra k K] (I : AutomorphicTensorProduct.In) (hA : AIt 𝒜) (hW : WXa) (hP : PlaceDictionary₃) {n : ℕ} (h : k ≤ K) (hi : RamanujanSelberg.Inc k K)
    (ha : 𝒜 k) (ht : PrimeCyclicTowerLe n k K) : RamanujanSelberg.R1 k K := by
  intro π
  have hB := unit_one π
  obtain ⟨A, uA, wA, iA⟩ := hA n k K h ha ht {TotallyRealFunctoriality.ofUnitaryCusp π} hB
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP k K h hi
  obtain ⟨S, -, hS, hSat⟩ := p5 A
  obtain ⟨uS, iS⟩ := hS uA
  refine ⟨S, uS, fun v hv => ?_, fun τ => ?_⟩
  · have hU := (p3 v (fun w hw => (hv w hw).1)).1
    have hsB : ∀ w, und h w = v → SphI ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob K) w := fun w hw =>
      (sph_one π w).2 (hv w (by rw [← (p1 w).1]; exact hw)).2
    obtain ⟨sA, eA⟩ := hW k K h _ A v hB uA wA hU hsB
    have e2 := (p4 (satI A v) (fun w => satI ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob K) w) v
      (fun c => CMBaseChange.satake_ne_zero₂ I sA 0 c rfl) (fun w hw c => CMBaseChange.satake_ne_zero₂ I (hsB w hw) 0 c rfl)).1 eA
    have h3 := hSat v sA
    rw [e2] at h3
    simpa only [SolubleTowers.E1.satake_singleton_ofUnitaryCusp₂] using h3
  · rw [iS, iA]
    simp only [infinityType_singleton_ofUnitaryCusp, p2]

theorem r6 [Algebra k K] (hB : BCt 𝒜) (hP : PlaceDictionary₃) {n : ℕ} (h : k ≤ K) (hi : RamanujanSelberg.Inc k K)
    (ha : 𝒜 k) (ht : PrimeCyclicTowerLe n k K) : RamanujanSelberg.R6 k K := by
  intro π
  obtain ⟨A, -, hU, hX⟩ := hB n k K h ha ht {TotallyRealFunctoriality.ofUnitaryCusp π}
  obtain ⟨uA, -, iA⟩ := hU (unit_one π)
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP k K h hi
  obtain ⟨-, -, -, -, p5'⟩ := hP K K le_rfl (fun x => rfl)
  obtain ⟨S, -, hS, hSat⟩ := p5' A
  obtain ⟨uS, iS⟩ := hS uA
  refine ⟨S, uS, fun w hw => ?_, fun τ => ?_⟩
  · have hu := (p1 w).1
    obtain ⟨s1, s2⟩ := hX w ((sph_one π _).2 (by rw [hu]; exact hw))
    have h3 := hSat w s1
    rw [s2, SolubleTowers.E1.satake_singleton_ofUnitaryCusp₂, (p1 w).1, (p1 w).2] at h3
    exact h3
  · rw [iS, iA, infinityType_singleton_ofUnitaryCusp, p2]
end
end SolubleTransferFields
open SolubleTransferFields in
theorem bCt {𝒜 : Fld → Prop} (U : Up 𝒜) (I : AutomorphicTensorProduct.In) (hN : NonUnitaryIsobaricCyclicTransfer) (h : ArthurClozel₂ 𝒜) (hI : InfCharCompatibility 𝒜) : BCt 𝒜 :=
  fun n k K _ _ hle adm t A => baseChange_tower_aux U I hN h hI t hle adm A
open SolubleTransferFields in
theorem aIt {𝒜 : Fld → Prop} (U : Up 𝒜) (A : ArthurClozel₂ 𝒜) (IA : InfCharCompatibility 𝒜) (F : TwF) : AIt 𝒜 :=
  fun n k K _ _ h ad t B u => go U A IA F n k K t h ad B u
end CyclicBaseChange.C
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open RamanujanSelberg.RamificationInertiaTransport (oi)
namespace SolubleTransferFields
variable {𝒜 : Fld → Prop} {k k' : Fld} [NumberField k] [NumberField k'] [Algebra k k'] {d : ℕ} {t : G} {τ : k' ≃+* k'} {η : Hecke k}
section
open SolubleTowers.E1
theorem modelE (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (hAC : ArthurClozel₂ 𝒜) (hP : PlaceDictionary₃) (hi : RamanujanSelberg.Inc k k') (ha : 𝒜 k) (C : CycExt k k' d t τ η)
    (hd : d.Prime) : CuspidalityCriteria k k' := by
  obtain ⟨aI, aB, f1, f2, -⟩ := hAC k k' d t τ η C hd ha
  obtain ⟨p1, -, -, p4, -⟩ := hP k k' C.le hi
  have toUC : ∀ {l : Fld} [NumberField l] (b : CF l), AutomorphicTensorProduct.Unit ({b} : Isob l) → ∃ ρ : UC l, TotallyRealFunctoriality.ofUnitaryCusp ρ = b :=
    fun b u => ⟨⟨b.1, b.2, u b (Multiset.mem_singleton_self b)⟩, rfl⟩
  have hτ : ∀ x : k, τ (algebraMap k k' x) = algebraMap k k' x := fun x => by
    apply Subtype.ext
    rw [C.res, hi x]
    exact C.mem x
  have d1 := hd.one_lt
  refine ⟨fun π => ?_, fun π' => ?_⟩
  · have ua := unit_one π
    obtain ⟨A', uA', wA', -⟩ := aB (TotallyRealFunctoriality.ofUnitaryCusp π) π.2.2
    by_cases ht : twI η {TotallyRealFunctoriality.ofUnitaryCusp π} = {TotallyRealFunctoriality.ofUnitaryCusp π}
    · obtain ⟨b, ub, eA, cb, wb⟩ := (f1 _ A' ua uA' wA').2 ht
      obtain ⟨ρ, rfl⟩ := toUC b ub
      refine Or.inr ⟨⟨ρ, (induction_iff_isWeakInduction T I C.le p1 p4).2 wb⟩, ?_⟩
      rintro ⟨ρ', hρ⟩
      have w2 := (baseChange_iff_weakBaseChange T C.le p1).1 hρ
      have e : A' = {TotallyRealFunctoriality.ofUnitaryCusp ρ'} := I.smo k' _ _ uA' (unit_one ρ') (by
        filter_upwards [wA', w2] with w x y
        rw [x, y])
      have c1 := congrArg Multiset.card e
      rw [eA, BaseChangeAndInduction.TwistActionPoleCount.card_orb] at c1
      simp at c1
      omega
    · have c := (f1 _ A' ua uA' wA').1 ht
      obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 c
      obtain ⟨ρ, rfl⟩ := toUC b uA'
      refine Or.inl ⟨⟨ρ, (baseChange_iff_weakBaseChange T C.le p1).2 wA'⟩, ?_⟩
      rintro ⟨ρ', hρ⟩
      have w2 := (induction_iff_isWeakInduction T I C.le p1 p4).1 hρ
      exact ht ((I.p1 k k' d t τ η C hd {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp ρ'} {TotallyRealFunctoriality.ofUnitaryCusp ρ'} ua ua (unit_one ρ') (unit_one ρ')).2.1.1 w2).2
  · have ub := unit_one π'
    obtain ⟨A, uA, wA, -⟩ := aI (TotallyRealFunctoriality.ofUnitaryCusp π') π'.2.2
    have key : cjI τ {TotallyRealFunctoriality.ofUnitaryCusp π'} = {TotallyRealFunctoriality.ofUnitaryCusp π'} → ∃ π : UC k, BU π π' := fun hc => by
      obtain ⟨a, ua, -, wa⟩ := (f2 _ A ub uA wA).2 hc
      obtain ⟨ρ, rfl⟩ := toUC a ua
      exact ⟨ρ, (baseChange_iff_weakBaseChange T C.le p1).2 wa⟩
    have back : (∃ π : UC k, BU π π') → IsGaloisInvariant k π' := fun ⟨π, h⟩ => invariant_of_baseChange T.tr h
    have cj := conj_eq_self_of_isGaloisInvariant (π' := π') T I τ hτ
    refine ⟨⟨fun h => key (cj h), back⟩, fun h => ?_, ?_⟩
    · have nc : cjI τ {TotallyRealFunctoriality.ofUnitaryCusp π'} ≠ {TotallyRealFunctoriality.ofUnitaryCusp π'} := fun e => h (back (key e))
      have c := (f2 _ A ub uA wA).1 nc
      obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 c
      obtain ⟨ρ, rfl⟩ := toUC a uA
      exact ⟨ρ, (induction_iff_isWeakInduction T I C.le p1 p4).2 wA⟩
    · rintro ⟨ρ, hρ⟩ hv
      have w2 := (induction_iff_isWeakInduction T I C.le p1 p4).1 hρ
      obtain ⟨a, -, eA, -⟩ := (f2 _ {TotallyRealFunctoriality.ofUnitaryCusp ρ} ub (unit_one ρ) w2).2 (cj hv)
      have c1 := congrArg Multiset.card eA
      rw [card_twistOrbit_singleton] at c1
      simp at c1
      omega
end
section
open SolubleTowers.BaseChangeFibres₂
theorem modelF (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (hAC : ArthurClozel₂ 𝒜) (hP : PlaceDictionary₃) (hi : RamanujanSelberg.Inc k k') (ha : 𝒜 k) (C : CycExt k k' d t τ η)
    (hd : d.Prime) (p p' : UC k) (r : UC k') (h1 : E1.BU p r) (h2 : E1.BU p' r) :
    ∃ (x : UC k) (c : AutomorphicTensorProduct.Pl k → ℂ), x.1.1 = 1 ∧ (∀ᶠ v in cofinite, RamanujanSelberg.sph x v ∧ RamanujanSelberg.sat x v = {c v}) ∧
      (∀ᶠ v in cofinite, RamanujanSelberg.sat p' v = (RamanujanSelberg.sat p v).map (c v * ·)) ∧
      ∀ᶠ w : AutomorphicTensorProduct.Pl k' in cofinite, c (w.under (𝓞 k)) ^ w.asIdeal.inertiaDeg (𝓞 k) = 1 := by
  obtain ⟨-, -, -, -, -, -, f5⟩ := hAC k k' d t τ η C hd ha
  obtain ⟨p1, -, -, -, -⟩ := hP k k' C.le hi
  obtain ⟨j, hj⟩ := f5 _ _ _ (E1.unit_one p) (E1.unit_one p') (E1.unit_one r)
    ((E1.baseChange_iff_weakBaseChange T C.le p1).1 h1) ((E1.baseChange_iff_weakBaseChange T C.le p1).1 h2)
  refine ⟨⟨⟨1, (η.pow j).cusp⟩, one_pos, BaseChangeAndInduction.Ar.unitary_cyclicChar_pow C hd j⟩, fun v => (lch (η.pow j) v (SymplecticTransfer.unif v) : ℂ), rfl,
    sat_cusp I (η.pow j), ?_, ?_⟩
  · filter_upwards [TotallyRealFunctoriality.eventually_satake_twist I.glob (η.pow j) {TotallyRealFunctoriality.ofUnitaryCusp p}] with v e
    rw [← hj, E1.satake_singleton_ofUnitaryCusp₂, E1.satake_singleton_ofUnitaryCusp₂] at e
    rw [e]
    exact Multiset.map_congr rfl fun z _ => mul_comm _ _
  · have o : ∀ {l : Fld} [NumberField l] (v : AutomorphicTensorProduct.Pl l), satI ({TotallyRealFunctoriality.ofUnitaryCusp (UC.one l)} : Isob l) v = {1} := fun v => by
      rw [E1.satake_singleton_ofUnitaryCusp₂]; exact (one_sat I.glob v).2
    have w0 : WBC C.le {TotallyRealFunctoriality.ofUnitaryCusp (UC.one k)} {TotallyRealFunctoriality.ofUnitaryCusp (UC.one k')} := Eventually.of_forall fun w => by
      rw [o, o]; simp
    have q := ((I.p1 k k' d t τ η C hd _ _ _ _ (E1.unit_one (UC.one k)) (E1.unit_one (UC.one k))
      (E1.unit_one (UC.one k')) (E1.unit_one (UC.one k'))).1 w0).2.1
    filter_upwards [q, E1.ev_under (E := k') (TotallyRealFunctoriality.eventually_satake_twist I.glob η {TotallyRealFunctoriality.ofUnitaryCusp (UC.one k)})] with w a b
    rw [(p1 w).1, (p1 w).2, b, o, o] at a
    simp only [Multiset.map_singleton, one_mul] at a
    have e := Multiset.singleton_inj.1 a
    rw [BaseChangeAndInduction.localCharacter_zpow]
    exact chr_pow _ j _ _ e.symm
end
end SolubleTransferFields
end CyclicBaseChange.C
end
end
