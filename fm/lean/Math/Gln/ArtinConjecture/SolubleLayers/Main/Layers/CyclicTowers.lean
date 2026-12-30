import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.BaseChangeInduction
set_option autoImplicit false
namespace CyclicBaseChange.C.Wide
open AutomorphicRepresentationsGL CharactersWithLocalConditions SolubleTowers
structure ClosedUnderCyclicExtension (𝒜 : Fld → Prop) : Prop where
  step : ∀ {k K : Fld} [NumberField k] [NumberField K] {d s σ η}, CycExt k K d s σ η → 𝒜 k → 𝒜 K

theorem ClosedUnderCyclicExtension.tower {𝒜 n k K} (U : ClosedUnderCyclicExtension 𝒜) (t : PrimeCyclicTowerLe n k K) (h : 𝒜 k) : 𝒜 K := by
  induction t with
  | refl => exact h
  | step _ _ _ _ _ _ _ _ C _ _ ih => exact U.step C (ih h)

theorem galois_of_hom {F Ω A : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω] [CommGroup A] {k K : IntermediateField F Ω} (le : k ≤ K)
    (ξ : k.fixingSubgroup →* A) (h : ∀ g, ξ g = 1 ↔ g.1 ∈ K.fixingSubgroup) : ∃ _ : Algebra k K, IsGalois k K ∧ Group.IsSolvable (K ≃ₐ[k] K) := by
  obtain ⟨χ, e⟩ : ∃ χ : (Ω ≃ₐ[k] Ω) →* A, χ.ker = (IntermediateField.extendScalars le).fixingSubgroup :=
    ⟨ξ.comp k.fixingSubgroupEquiv.symm.toMonoidHom, Subgroup.ext fun g => h _⟩
  suffices ∀ L : IntermediateField k Ω, χ.ker = L.fixingSubgroup → ∃ _ : Algebra k L, IsGalois k L ∧ Group.IsSolvable (L ≃ₐ[k] L) from this _ e
  intro L e
  have := (InfiniteGalois.normal_iff_isGalois L).1 (e ▸ χ.normal_ker)
  refine ⟨_, this, isSolvable_of_comm ((AlgEquiv.restrictNormalHom_surjective Ω).forall₂.2 fun a b => ?_)⟩
  rw [← map_mul, ← map_mul, MonoidHom.eq_iff, L.restrictNormalHom_ker, ← e, ← MonoidHom.eq_iff, map_mul, map_mul, mul_comm]

theorem closedUnderCyclicExtension_of_solvable {𝒜 : Fld → Prop} (h : ∀ (k K : Fld) [NumberField k] [NumberField K] [Algebra k K] [IsGalois k K], Group.IsSolvable (K ≃ₐ[k] K) → 𝒜 k → 𝒜 K) :
    ClosedUnderCyclicExtension 𝒜 := ⟨fun C => by
  obtain ⟨ξ, e, -⟩ := C.hom
  obtain ⟨_, _, s⟩ := galois_of_hom C.le ξ e
  exact h _ _ s⟩
end CyclicBaseChange.C.Wide
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.C.Wide
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange TemperedAtInfinityOfSupercuspidal)
theorem square {𝒜 : Fld → Prop} (U : ClosedUnderCyclicExtension 𝒜) (hQ : SplitImaginaryQuadraticExists₂) (hC : Cmp) (hT : TwF) {k k' : Fld} [NumberField k] [NumberField k'] {d s σ η}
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
  · exact U.step C a
  · exact U.step C₁ a
  · rw [BaseChangeAndInduction.placeUnder_trans₂ (rationals_le k) C.le w]; exact Finset.mem_image_of_mem _ hw
open CompositumBaseChange in
theorem aIm {𝒜 : Fld → Prop} (U : ClosedUnderCyclicExtension 𝒜) (h : ArthurClozelTotallyComplex 𝒜) (hQ : SplitImaginaryQuadraticExists₂) (hC : Cmp) (hT : TwF) :
    ForallCyclicOverClass 𝒜 fun k k' _ _ _ _ _ _ C => AllAutomorphicInduction C.le := by
  intro k k' _ _ d s σ η C hd ad b ub
  have P := AutomorphicTensorProduct.places
  have hG := BaseChangeAndInduction.Main.glob
  have hW := BaseChangeAndInduction.Main.wOps
  obtain ⟨A, uA, hA⟩ := BaseChangeAndInduction.Main.patchI k (KnownInductionSupportPlaces C.le b) (InductionSupport C.le η d b) (tt C.le b) (fun B => by
    obtain ⟨k₁, k₁', _, _, s₁, σ₁, η₁, C₁, s₂, σ₂, η₂, C₂, s₃, σ₃, η₃, C₃, hne, a', a₁, t₁, t₁', h1, h3⟩ :=
      square U hQ hC hT C hd ad B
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
theorem bCm {𝒜 : Fld → Prop} (U : ClosedUnderCyclicExtension 𝒜) (h : ArthurClozelTotallyComplex 𝒜) (hQ : SplitImaginaryQuadraticExists₂) (hC : Cmp) (hT : TwF) :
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
      square U hQ hC hT C hd ad (B.image (und C.le))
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
theorem aC {𝒜 : Fld → Prop} (U : ClosedUnderCyclicExtension 𝒜) (h : ArthurClozelTotallyComplex 𝒜) (hQ : SplitImaginaryQuadraticExists₂) (hC : Cmp) (hT : TwF) : ArthurClozel₂ 𝒜 := fun k k' _ _ d s σ η C hd ad =>
  have a := aIm U h hQ hC hT k k' d s σ η C hd ad
  have b := bCm U h hQ hC hT k k' d s σ η C hd ad
  ⟨a, b, BaseChangeAndInduction.Main.f33 k k' d s σ η C hd a b⟩
end CyclicBaseChange.C.Wide

open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.C.Wide
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.In
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllUnitaryCuspFormsHaveBaseChange WeakBaseChangeInfinitesimalCharacter)
variable {𝒜 : Fld → Prop} {k k' K : Fld} [NumberField k] [NumberField k'] [NumberField K] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem gb_cyclic_prime_degree (I : AutomorphicTensorProduct.In) (O : WeakBaseChangeInfinitesimalCharacter) (U : ClosedUnderCyclicExtension 𝒜) (h : ArthurClozelTotallyComplex 𝒜) (C : CycExt k k' d s σ η) (hd : d.Prime) (ad : 𝒜 k)
    (c : IsTotallyComplex k ∨ (d = 2 ∧ IsTotallyComplex k')) : BaseChangePreservesInfChar C.le :=
  ⟨fun A u => by
    obtain ⟨A', u', w, -⟩ := TwistActionPoleCount.hasBaseChange_of_unitary_of_cusp I.wops C.le (h k k' d s σ η C hd ad c).2.1 A u
    exact ⟨A', u', w⟩, fun A A' u u' w => (O k k' d s σ η C hd c A A' u u').1 w⟩
theorem gb_adjoin_imaginary_quadratic (I : AutomorphicTensorProduct.In) (O : WeakBaseChangeInfinitesimalCharacter) (U : ClosedUnderCyclicExtension 𝒜) (h : ArthurClozelTotallyComplex 𝒜) (cm : Cmp) (T : TwF) {E : Fld} [NumberField E] [IsCMField E] {s σ χ}
    (CE : CycExt Q0 E 2 s σ χ) (nE : ¬ E ≤ k) (ad : 𝒜 k) (e : K = k ⊔ E) :
    ∃ l : k ≤ K, BaseChangePreservesInfChar l ∧ IsTotallyComplex K ∧ 𝒜 K := by
  obtain ⟨t, τ, -, C⟩ := (cm Q0 E 2 s σ χ CE Nat.prime_two k K (rationals_le k) e).resolve_left nE
  have tc : IsTotallyComplex K := isTotallyComplex_of_le₄ (k := E) (e ▸ le_sup_right)
  exact ⟨C.le, gb_cyclic_prime_degree I O U h C Nat.prime_two ad (.inr ⟨rfl, tc⟩), tc, U.step C ad⟩
theorem top (I : AutomorphicTensorProduct.In) (O : WeakBaseChangeInfinitesimalCharacter) (U : ClosedUnderCyclicExtension 𝒜) (h : ArthurClozelTotallyComplex 𝒜) (q : SplitImaginaryQuadraticExists₂) (cm : Cmp) (T : TwF) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (ad : 𝒜 k) : ∃ (K : Fld) (_ : NumberField K) (l : k' ≤ K), BaseChangePreservesInfChar l ∧ BaseChangePreservesInfChar (C.le.trans l) := by
  obtain ⟨E, _, s₀, σ₀, χ, _, CE, -, hE⟩ := q k' ∅
  obtain ⟨n1, -⟩ := T.2.2.2.2.2.2 k E
  obtain ⟨n2, -⟩ := T.2.2.2.2.2.2 k' E
  obtain ⟨l1, g1, t1, a1⟩ := gb_adjoin_imaginary_quadratic I O U h cm T CE (hE k C.le).1 ad (K := k ⊔ E) rfl
  have e : k' ⊔ E = (k ⊔ E) ⊔ k' := by
    rw [sup_comm (k ⊔ E), ← sup_assoc, sup_eq_left.2 C.le]
  rcases cm k k' d s σ η C hd (k ⊔ E) (k' ⊔ E) l1 e with l | ⟨t, τ, -, C1⟩
  · obtain ⟨l2, g2, -⟩ := gb_adjoin_imaginary_quadratic I O U h cm T CE (hE k' le_rfl).1 ((U.step C ad)) (K := k ⊔ E)
      (by rw [e, sup_eq_left.2 l])
    exact ⟨_, n1, l2, g2, g1⟩
  · obtain ⟨l2, g2, -⟩ := gb_adjoin_imaginary_quadratic I O U h cm T CE (hE k' le_rfl).1 ((U.step C ad)) (K := k' ⊔ E) rfl
    exact ⟨_, n2, l2, g2, g1.trans I (gb_cyclic_prime_degree I O U h C1 hd a1 (.inl t1))⟩
theorem infI_weakBaseChange_eq_comp (I : AutomorphicTensorProduct.In) (O : WeakBaseChangeInfinitesimalCharacter) (U : ClosedUnderCyclicExtension 𝒜) (h : ArthurClozelTotallyComplex 𝒜) (q : SplitImaginaryQuadraticExists₂) (cm : Cmp) (T : TwF) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (ad : 𝒜 k) (A : Isob k) (A' : Isob k') (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A') (w : WBC C.le A A') (φ : k' →+* ℂ) :
    isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl C.le)) := by
  obtain ⟨K, _, l, g', g⟩ := top I O U h q cm T C hd ad
  obtain ⟨B, uB, wB⟩ := g'.1 A' u'
  obtain ⟨ψ, rfl⟩ := InductionSelfDuality.exists_ext l φ
  rw [← g'.2 A' B u' uB wB, g.2 A B u uB (((I.wops k k' C.le A A A' A').2 w).2.2.2.2.2 K l B wB)]
  rfl
theorem infA_of_arthurClozel {𝒜 : Fld → Prop} (U : ClosedUnderCyclicExtension 𝒜) (I : AutomorphicTensorProduct.In) (O : UnitaryConverseTheorem.SolubleBaseChangeInduction.WeakBaseChangeInfinitesimalCharacter) (h : ArthurClozelTotallyComplex 𝒜) (q : SplitImaginaryQuadraticExists₂) (cm : Cmp) (T : TwF) : InfCharCompatibility 𝒜 := by
  intro k k' _ _ d s σ η C hd ad A A' u u'
  refine ⟨infI_weakBaseChange_eq_comp I O U h q cm T C hd ad A A' u u', fun w φ => ?_⟩
  obtain ⟨ψ, rfl⟩ := InductionSelfDuality.exists_ext C.le φ
  rw [← infI_weakBaseChange_eq_comp I O U h q cm T C hd ad A _ u (TwistActionPoleCount.unit_orb σ d u') ((I.p1 k k' d s σ η C hd A A A' A' u u u' u').2.1.1 w).1,
    infChar_orbit_eq_sum, sum_fib C hd ψ (isobaricInfinitesimalCharacter A')]
end CyclicBaseChange.C.Wide

open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.C.Wide
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction)
variable {𝒜 : Fld → Prop}
section
open SolubleTowers.NonUnitaryCyclicLifts
set_option backward.isDefEq.respectTransparency false in
theorem baseChange_tower_aux (U : ClosedUnderCyclicExtension 𝒜) (I : AutomorphicTensorProduct.In) (hN : NonUnitaryIsobaricCyclicTransfer) (h : ArthurClozel₂ 𝒜) (hI : InfCharCompatibility 𝒜) {n : ℕ} {k K : Fld} (t : PrimeCyclicTowerLe n k K) :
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
    have adm' : 𝒜 k' := U.tower t adm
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
theorem go (U : ClosedUnderCyclicExtension 𝒜) (hAC : ArthurClozel₂ 𝒜) (IA : InfCharCompatibility 𝒜) (F : TwF) (n : ℕ) (k K : Fld) (t : PrimeCyclicTowerLe n k K) : ∀ [NumberField k] [NumberField K] (h : k ≤ K), 𝒜 k →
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
    have ad' := U.tower t ad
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
theorem bCt {𝒜 : Fld → Prop} (U : ClosedUnderCyclicExtension 𝒜) (I : AutomorphicTensorProduct.In) (hN : NonUnitaryIsobaricCyclicTransfer) (h : ArthurClozel₂ 𝒜) (hI : InfCharCompatibility 𝒜) : BCt 𝒜 :=
  fun n k K _ _ hle adm t A => baseChange_tower_aux U I hN h hI t hle adm A
theorem aIt {𝒜 : Fld → Prop} (U : ClosedUnderCyclicExtension 𝒜) (A : ArthurClozel₂ 𝒜) (IA : InfCharCompatibility 𝒜) (F : TwF) : AIt 𝒜 :=
  fun n k K _ _ h ad t B u => go U A IA F n k K t h ad B u
end CyclicBaseChange.C.Wide
