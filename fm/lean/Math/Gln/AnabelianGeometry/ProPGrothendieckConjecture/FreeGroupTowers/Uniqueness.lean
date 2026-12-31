import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.SolutionsUnderConstantExtension

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {k G : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {r : ℕ}

section
omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
example : (∀ (_ : k →+* Qb p) (T A B : BranchedGaloisCover k G) (α : A.KK →ₐ[k] T.KK) (β : B.KK →ₐ[k] T.KK), Fr p G r → Max A r → Max B r →
    (∀ d z, T.af d (α z) = α (A.af d z)) → (∀ d z, T.af d (β z) = β (B.af d z)) → ∀ x, ∃ y, β y = α x) ↔ FreeTowerSolutionUnique p k G r := by
  constructor
  · rintro h hF ⟨ι⟩ T _ _ ⟨A, α, a1, a2, rfl⟩ ⟨B, β, b1, b2, rfl⟩
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact h ι T A B α β hF a1 b1 (fun d z => (a2 d z).symm) (fun d z => (b2 d z).symm) x
    · rintro _ ⟨x, rfl⟩
      exact h ι T B A β α hF b1 a1 (fun d z => (b2 d z).symm) (fun d z => (a2 d z).symm) x
  · intro h ι T A B α β hF a1 b1 a2 b2 x
    have e := h hF ⟨ι⟩ T _ _ ⟨A, α, a1, fun d z => (a2 d z).symm, rfl⟩ ⟨B, β, b1, fun d z => (b2 d z).symm, rfl⟩
    have : α x ∈ β.fieldRange := e ▸ ⟨x, rfl⟩
    exact this

theorem exists_restrict_of_tower_image_stable {T T1 : BranchedGaloisCover k G} {θ : T1.KK →ₐ[k] T.KK} (hθ : T1.Mor T θ) {σ τ κ B} (h : T.LiesOverWithActionFixing σ τ κ B)
    (hk : ∀ z, τ z ∈ θ.fieldRange ↔ z ∈ θ.fieldRange) (B1 : Finset T1.KK) (hB : ∀ z ∈ B1, θ z ∈ B) :
    ∃ τ1, T1.LiesOverWithActionFixing σ τ1 κ B1 := by
  have hi : Function.Injective θ := θ.toRingHom.injective
  let e : T1.KK ≃ₐ[k] θ.fieldRange := AlgEquiv.ofInjectiveField θ
  let τ1 : RingAut T1.KK := (e.toRingEquiv.trans (dn_res _ τ hk)).trans e.toRingEquiv.symm
  have he : ∀ z, θ (τ1 z) = τ (θ z) := fun z => congrArg Subtype.val (e.apply_symm_apply (dn_res _ τ hk (e z)))
  refine ⟨τ1, fun c => hi ?_, fun d z => hi ?_, fun z hz => hi ?_⟩
  · rw [he, θ.commutes, θ.commutes, h.1]
  · rw [he, hθ, hθ, he, h.2.1]
  · rw [he, h.2.2 _ (hB z hz)]

theorem stable_of_subtowers_preserved {T T1 T2 : BranchedGaloisCover (Qb p) G} {θ1 : T1.KK →ₐ[Qb p] T.KK} {θ2 : T2.KK →ₐ[Qb p] T.KK} (h1 : T1.Mor T θ1)
    (h2 : T2.Mor T θ2) (hS : T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p))
    (k1 : ∃ B, ∀ (σ : padicAbsGaloisGroup p) τ κ, T.LiesOverWithActionFixing σ τ κ B → ∀ z, τ z ∈ θ1.fieldRange ↔ z ∈ θ1.fieldRange)
    (k2 : ∃ B, ∀ (σ : padicAbsGaloisGroup p) τ κ, T.LiesOverWithActionFixing σ τ κ B → ∀ z, τ z ∈ θ2.fieldRange ↔ z ∈ θ2.fieldRange) :
    T1.SmallAutomorphismsLiftToTowers p T2 ℚ_[p] (Tr p) := by
  classical
  obtain ⟨C1, k1⟩ := k1
  obtain ⟨C2, k2⟩ := k2
  intro B1 B2
  obtain ⟨c, hc⟩ := hS (C1 ∪ C2 ∪ (B1.image θ1 ∪ B2.image θ2)) ∅
  refine ⟨c, fun σ hσ => ?_⟩
  obtain ⟨τ, -, κ, h, -⟩ := hc σ hσ
  obtain ⟨τ1, e1⟩ := exists_restrict_of_tower_image_stable h1 h (k1 σ τ κ (liesOver_of_subset h fun z hz => by simp [hz])) B1 fun z hz =>
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
  obtain ⟨τ2, e2⟩ := exists_restrict_of_tower_image_stable h2 h (k2 σ τ κ (liesOver_of_subset h fun z hz => by simp [hz])) B2 fun z hz =>
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
  exact ⟨τ1, τ2, κ, e1, e2, trivial⟩
end

theorem solution_le_solution (hC : FreeTowerIsLargest p (Qb p) G r) (hS : FreeTowerSolutionStable p G r) (hF : Fr p G r) (T : BranchedGaloisCover (Qb p) G) (K1 K2) (s1 : Sol T r K1)
    (s2 : Sol T r K2) : K2 ≤ K1 := by
  obtain ⟨st, k1, -⟩ := hS hF T K1 s1
  obtain ⟨-, k2, -⟩ := hS hF T K2 s2
  obtain ⟨T1, θ1, -, h1, rfl⟩ := s1
  obtain ⟨T2, θ2, m2, h2, rfl⟩ := s2
  have sp : IsSubPadic p ℚ_[p] := ⟨ℚ_[p], inferInstance, inferInstance, ⟨∅, Subsingleton.elim _ _⟩, ⟨RingHom.id _⟩⟩
  have th := allUniqueTowerMorphism_holds inQ inH p (Qb p) G ℚ_[p] sp
  have c2 := (hC hF ⟨RingHom.id _⟩ T2 m2).1
  obtain ⟨φ, hφ, -⟩ := th T1 T2 c2 (stable_of_subtowers_preserved h1 h2 st k1 k2)
  have h0 : T.Mor T (AlgHom.id _ _) := fun _ _ => rfl
  have e : θ1.comp φ = θ2 := (th T T2 c2 (stable_of_subtowers_preserved h0 h2 st ⟨∅, fun _ _ _ _ z => iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩⟩ k2)).unique
    (fun d z => by rw [AlgHom.comp_apply, hφ, h1]; rfl) h2
  rintro _ ⟨x, rfl⟩
  exact ⟨φ x, DFunLike.congr_fun e x⟩
end

theorem aUNQ_of_freeTowerIsLargest (hC : allFreeTowerIsLargest) (hS : allTowerStability) : allFreeTowerSolutionUnique := by
  rintro p _ k _ _ _ G _ _ _ _ _ _ r h ⟨ι⟩ T K1 K2 s1 s2
  obtain ⟨U, J, hE⟩ := bcx_holds k (Qb p) G ι T
  have t1 := solution_adjoin_of_solution hE K1 s1
  have t2 := solution_adjoin_of_solution hE K2 s2
  have e := le_antisymm (solution_le_solution (hC p _ G r) (hS p G r) h U _ _ t2 t1) (solution_le_solution (hC p _ G r) (hS p G r) h U _ _ t1 t2)
  have h3 := (glu_holds₂ k (Qb p) G ι T T U U J J hE hE).2.2.1
  ext z
  rw [← h3 K1 z, ← h3 K2 z, e]
end ProPGrothendieck.FreeGroupTowers
