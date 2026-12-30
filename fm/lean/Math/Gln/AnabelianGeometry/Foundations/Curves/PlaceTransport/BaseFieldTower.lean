import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction
import Gln.AnabelianGeometry.Foundations.Curves.PlaceTransport.BaseFieldGenus

noncomputable section

namespace PadicSections
namespace G
namespace TowerBaseFieldChange

open B HR BaseFieldIsoTransport BaseFieldIsoGenus Pointwise

section Gen

variable {L A : Type} [Field L] [Field A] [Algebra L A]

def valuationSubringStabilizer {T : IntermediateField L A} (W : ValuationSubring T) : Subgroup (T ≃ₐ[L] T) where
  carrier := {σ | ∀ a, σ a ∈ W ↔ a ∈ W}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ a => (hσ (τ a)).trans (hτ a)
  inv_mem' := fun {σ} hσ a => by
    have := hσ (σ⁻¹ a)
    rw [show σ (σ⁻¹ a) = a from AlgEquiv.apply_symm_apply σ a] at this
    exact this.symm

variable {Eg : Type} [Group Eg] [TopologicalSpace Eg] [IsTopologicalGroup Eg]

def IsTowerMarking (T : IntermediateField L A) (κ : Set L) {n : ℕ} (F : Subgroup Eg) (c : Fin n → F)
    (s : Fin n → ValuationSubring L) (al : (T ≃ₐ[L] T) ≃ₜ* F) : Prop :=
  ∀ i, ∃ W : ValuationSubring T, (W ≠ ⊤ ∧ ∀ y ∈ κ, algebraMap L T y ∈ W) ∧
    W.comap (algebraMap L T) = s i ∧
    ∃ f : F, (valuationSubringStabilizer W).map al.toMulEquiv.toMonoidHom = MulAut.conj f • (Subgroup.zpowers (c i)).topologicalClosure

def GhT {K : Type} [Field K] (π : Eg →* HE.GK K) (T : IntermediateField L A) {n : ℕ}
    (s : Fin n → ValuationSubring L) (al : (T ≃ₐ[L] T) ≃ₜ* π.ker) (g₁ : HE.GK K) (ρ : L → L → Prop)
    (gh : T ≃+* T) : Prop :=
  (∀ x : L, ∃ y : L, gh (algebraMap L T x) = algebraMap L T y) ∧
  (∀ x : L, ∃ y : L, gh.symm (algebraMap L T x) = algebraMap L T y) ∧
  (∀ y z, ρ y z → gh (algebraMap L T y) = algebraMap L T z) ∧
  (∀ i (W : ValuationSubring T), W.comap (algebraMap L T) = s i ↔
    (W.comap gh.toRingHom).comap (algebraMap L T) = s i) ∧
  ∃ e : Eg, π e = g₁ ∧ ∀ σ σ' : T ≃ₐ[L] T, (∀ x, σ' x = gh (σ (gh.symm x))) →
    ((al σ' : π.ker) : Eg) = e * (al σ : Eg) * e⁻¹

theorem ghT_of_relation_imp {K : Type} [Field K] (π : Eg →* HE.GK K) (T : IntermediateField L A) {n : ℕ}
    (s : Fin n → ValuationSubring L) (al : (T ≃ₐ[L] T) ≃ₜ* π.ker) (g₁ : HE.GK K) {ρ ρ' : L → L → Prop}
    (hρ : ∀ y z, ρ' y z → ρ y z) (gh : T ≃+* T) (h : GhT π T s al g₁ ρ gh) : GhT π T s al g₁ ρ' gh :=
  ⟨h.1, h.2.1, fun y z hyz => h.2.2.1 y z (hρ y z hyz), h.2.2.2⟩

def markingCast {T₁ T₂ : IntermediateField L A} (h : T₁ = T₂) {F : Subgroup Eg}
    (al : (T₂ ≃ₐ[L] T₂) ≃ₜ* F) : (T₁ ≃ₐ[L] T₁) ≃ₜ* F := by
  subst h
  exact al

theorem isTowerMarking_markingCast {T₁ T₂ : IntermediateField L A} (h : T₁ = T₂) (κ : Set L) {n : ℕ} (F : Subgroup Eg)
    (c : Fin n → F) (s : Fin n → ValuationSubring L) (al : (T₂ ≃ₐ[L] T₂) ≃ₜ* F)
    (hm : IsTowerMarking T₂ κ F c s al) : IsTowerMarking T₁ κ F c s (markingCast h al) := by
  subst h
  exact hm

theorem exists_ghT_markingCast {K : Type} [Field K] (π : Eg →* HE.GK K) {T₁ T₂ : IntermediateField L A} (h : T₁ = T₂)
    {n : ℕ} (s : Fin n → ValuationSubring L) (al : (T₂ ≃ₐ[L] T₂) ≃ₜ* π.ker) (g₁ : HE.GK K)
    (ρ : L → L → Prop) (gh : T₂ ≃+* T₂) (hg : GhT π T₂ s al g₁ ρ gh) :
    ∃ gh' : T₁ ≃+* T₁, GhT π T₁ s (markingCast h al) g₁ ρ gh' ∧
      ∀ z : L, gh (algebraMap L T₂ z) = algebraMap L T₂ z → gh' (algebraMap L T₁ z) = algebraMap L T₁ z := by
  subst h
  exact ⟨gh, hg, fun _ hz => hz⟩

end Gen

section Iff

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  {Eg : Type} [Group Eg] [TopologicalSpace Eg] [IsTopologicalGroup Eg] {K : Type} [Field K]

theorem markG_iff_isTowerMarking {n : ℕ} (l : ℕ) (F : Subgroup Eg) (c : Fin n → F) (S : Fin n → HPlace k L)
    (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F) :
    IsInertiaMarking F c l S al ↔
      IsTowerMarking (twT k L A l (Set.range S)) (Set.range (algebraMap k L)) F c (fun i => (S i).1) al := by
  constructor
  · intro h i
    obtain ⟨W, ⟨V, hV, hW⟩, f, hf⟩ := h i
    rw [Set.mem_singleton_iff] at hV
    subst hV
    refine ⟨W.1, ⟨W.2.1, ?_⟩, hW, f, hf⟩
    rintro y ⟨x, rfl⟩
    exact W.2.2 x
  · intro h i
    obtain ⟨W, ⟨hne, hk⟩, hW, f, hf⟩ := h i
    exact ⟨⟨W, hne, fun x => hk _ ⟨x, rfl⟩⟩, ⟨S i, rfl, hW⟩, f, hf⟩

theorem isCompatibleLift_iff (π : Eg →* HE.GK K) {n : ℕ} (l : ℕ) (S : Fin n → HPlace k L)
    (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* π.ker) (g₁ : HE.GK K) (gt : k ≃+* k)
    (gh : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S)) :
    IsCompatibleLift l n π S al g₁ gt gh ↔
      GhT π (twT k L A l (Set.range S)) (fun i => (S i).1) al g₁
        (fun y z => ∃ x : k, y = algebraMap k L x ∧ z = algebraMap k L (gt x)) gh := by
  unfold IsCompatibleLift KeepsS MarkingIntertwinesConj twIsConj twOverSet
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨h1, h2, h3, h4, e, he, hr⟩
    refine ⟨h1, h2, ?_, h4, e, he, hr⟩
    rintro y z ⟨x, rfl, rfl⟩
    exact h3 x
  · rintro ⟨h1, h2, h3, h4, e, he, hr⟩
    exact ⟨h1, h2, fun x => h3 _ _ ⟨x, rfl, rfl⟩, h4, e, he, hr⟩

end Iff

section Trp

variable {k k' L A : Type} [Field k] [Field k'] [Field L] [Algebra k L] [Algebra k' L]
  [Field A] [Algebra L A] (φ : k ≃+* k') (hc : ∀ x, algebraMap k L x = algebraMap k' L (φ x))

theorem over_iff (S : Set (HPlace k L)) (S' : Set (HPlace k' L))
    (hS : ∀ U : ValuationSubring L, (∃ V ∈ S, V.1 = U) ↔ (∃ V ∈ S', V.1 = U))
    (E : Type) [Field E] [Algebra L E] (W : ValuationSubring E) :
    twOverSet k L S E W ↔ twOverSet k' L S' E W := by
  unfold twOverSet
  constructor
  · rintro ⟨V, hV, h⟩
    obtain ⟨V', hV', e⟩ := (hS V.1).1 ⟨V, hV, rfl⟩
    exact ⟨V', hV', h.trans e.symm⟩
  · rintro ⟨V, hV, h⟩
    obtain ⟨V', hV', e⟩ := (hS V.1).2 ⟨V, hV, rfl⟩
    exact ⟨V', hV', h.trans e.symm⟩

include hc in
theorem forall_constants_iff_of_baseIso (E : Type) [Field E] [Algebra L E] (P : E → Prop) :
    (∀ c : k, P (algebraMap L E (algebraMap k L c))) ↔ ∀ c : k', P (algebraMap L E (algebraMap k' L c)) := by
  constructor
  · intro h c
    have := h (φ.symm c)
    rwa [hc, RingEquiv.apply_symm_apply] at this
  · intro h c
    rw [hc]
    exact h _

include hc in
theorem unram_iff (S : Set (HPlace k L)) (S' : Set (HPlace k' L))
    (hS : ∀ U : ValuationSubring L, (∃ V ∈ S, V.1 = U) ↔ (∃ V ∈ S', V.1 = U))
    (E : IntermediateField L A) : twUnramOff k L A S E ↔ twUnramOff k' L A S' E := by
  unfold twUnramOff
  constructor
  · intro h W hW hk ho
    exact h W hW ((forall_constants_iff_of_baseIso φ hc _ (· ∈ W)).2 hk) (fun h' => ho ((over_iff S S' hS _ W).1 h'))
  · intro h W hW hk ho
    exact h W hW ((forall_constants_iff_of_baseIso φ hc _ (· ∈ W)).1 hk) (fun h' => ho ((over_iff S S' hS _ W).2 h'))

include hc in
theorem twT_eq_of_places_eq (l : ℕ) (S : Set (HPlace k L)) (S' : Set (HPlace k' L))
    (hS : ∀ U : ValuationSubring L, (∃ V ∈ S, V.1 = U) ↔ (∃ V ∈ S', V.1 = U)) :
    twT k L A l S = twT k' L A l S' := by
  unfold twT
  apply le_antisymm
  · exact iSup_le fun E => le_iSup_of_le
      (⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, (unram_iff φ hc S S' hS E.1).1 E.2.2.2.2⟩ :
        {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
          (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k' L A S' E}) le_rfl
  · exact iSup_le fun E => le_iSup_of_le
      (⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, (unram_iff φ hc S S' hS E.1).2 E.2.2.2.2⟩ :
        {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
          (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}) le_rfl

theorem hS_range {n : ℕ} (S : Fin n → HPlace k' L) (U : ValuationSubring L) :
    (∃ V ∈ Set.range (fun i => hpEquiv φ hc (S i)), V.1 = U) ↔ (∃ V ∈ Set.range S, V.1 = U) := by
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨S i, ⟨i, rfl⟩, h⟩
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨_, ⟨i, rfl⟩, h⟩

theorem ncard_eq {n : ℕ} (S : Fin n → HPlace k' L) :
    (Set.range (fun i => hpEquiv φ hc (S i))).ncard = (Set.range S).ncard := by
  change (Set.range ((hpEquiv φ hc) ∘ S)).ncard = _
  rw [Set.range_comp, Set.ncard_image_of_injective _ (hpEquiv φ hc).injective]

include hc in
theorem isHyperbolicCurveData_iff {n : ℕ} (g : ℕ) (S : Fin n → HPlace k' L) :
    IsHyperbolicCurveData k L A g (fun i => hpEquiv φ hc (S i)) ↔ IsHyperbolicCurveData k' L A g S := by
  unfold IsHyperbolicCurveData twHypS
  constructor
  · rintro ⟨h1, h2, h3, ⟨_, h4⟩, h5, h6⟩
    exact ⟨(isFunField_iff φ hc).1 h1, (isGenus_iff φ hc _).1 h2, Function.Injective.of_comp h3,
      ⟨Set.finite_range _, fun g' hg' => by rw [← ncard_eq φ hc S]; exact h4 g' ((isGenus_iff φ hc _).2 hg')⟩,
      h5, h6⟩
  · rintro ⟨h1, h2, h3, ⟨_, h4⟩, h5, h6⟩
    exact ⟨(isFunField_iff φ hc).2 h1, (isGenus_iff φ hc _).2 h2, (hpEquiv φ hc).injective.comp h3,
      ⟨Set.finite_range _, fun g' hg' => by rw [ncard_eq φ hc S]; exact h4 g' ((isGenus_iff φ hc _).1 hg')⟩,
      h5, h6⟩

end Trp

end TowerBaseFieldChange
end G
end PadicSections
