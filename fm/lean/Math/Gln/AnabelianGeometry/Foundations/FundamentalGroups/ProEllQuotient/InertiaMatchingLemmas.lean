import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.InertiaMatching
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

private theorem nrLEndGeoB_meet {X : Type} [TopologicalSpace X] [CompactSpace X] (t : ℕ → Set X)
    (hd : ∀ j, t (j + 1) ⊆ t j) (hn : ∀ j, (t j).Nonempty) (hc : ∀ j, IsClosed (t j)) :
    (⋂ j, t j).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hd hn
    (hc 0).isCompact hc

theorem nrLEndGeoB_lim {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (Γ : ℕ → Subgroup G) (hcl : ∀ j, IsClosed (Γ j : Set G))
    (hanti : ∀ j, Γ (j + 1) ≤ Γ j) (hsep : ∀ g : G, (∀ j, g ∈ Γ j) → g = 1)
    (φ : G →* G) (hφ : Continuous φ) {ι : Type} (x y : ι → G)
    (h : ∀ j, ∃ σ : G, ∀ i, ∃ f ∈ Γ j, y i = f * φ (σ * x i * σ⁻¹) * f⁻¹) :
    ∃ σ : G, ∀ i, y i = φ (σ * x i * σ⁻¹) := by
  have hcont : ∀ i, Continuous fun q : G × G => q.2 * φ (q.1 * x i * q.1⁻¹) * q.2⁻¹ := by
    intro i
    fun_prop
  let C : ℕ → Set G := fun j => {σ | ∀ i, ∃ f ∈ Γ j, y i = f * φ (σ * x i * σ⁻¹) * f⁻¹}
  have hCc : ∀ j, IsClosed (C j) := by
    intro j
    have : C j = ⋂ i, Prod.fst '' {q : G × G | q.2 ∈ Γ j ∧ y i = q.2 * φ (q.1 * x i * q.1⁻¹) * q.2⁻¹} := by
      ext σ
      simp only [C, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_image, Prod.exists]
      constructor
      · intro hσ i
        obtain ⟨f, hf, he⟩ := hσ i
        exact ⟨σ, f, ⟨hf, he⟩, rfl⟩
      · intro hσ i
        obtain ⟨a, f, ⟨hf, he⟩, rfl⟩ := hσ i
        exact ⟨f, hf, he⟩
    rw [this]
    refine isClosed_iInter fun i => ?_
    apply isClosedMap_fst_of_compactSpace
    refine IsClosed.inter ((hcl j).preimage continuous_snd) ?_
    exact isClosed_eq continuous_const (hcont i)
  have hCd : ∀ j, C (j + 1) ⊆ C j := by
    intro j σ hσ i
    obtain ⟨f, hf, he⟩ := hσ i
    exact ⟨f, hanti j hf, he⟩
  obtain ⟨σ, hσ⟩ := nrLEndGeoB_meet C hCd h hCc
  refine ⟨σ, fun i => ?_⟩
  have hσj : ∀ j, σ ∈ C j := Set.mem_iInter.mp hσ
  let T : ℕ → Set G := fun j => {f | f ∈ Γ j ∧ y i = f * φ (σ * x i * σ⁻¹) * f⁻¹}
  have hT : (⋂ j, T j).Nonempty := by
    refine nrLEndGeoB_meet T (fun j f hf => ⟨hanti j hf.1, hf.2⟩) (fun j => ?_) (fun j => ?_)
    · obtain ⟨f, hf, he⟩ := hσj j i
      exact ⟨f, hf, he⟩
    · refine IsClosed.inter (hcl j) ?_
      exact isClosed_eq continuous_const (by fun_prop)
  obtain ⟨f, hf⟩ := hT
  have hfj : ∀ j, f ∈ T j := Set.mem_iInter.mp hf
  have h1 : f = 1 := hsep f fun j => (hfj j).1
  have := (hfj 0).2
  rw [h1] at this
  simpa using this

def IsMatchedAtFiniteGenerators {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (π : E →* HE.GK K) (c : Fin n → π.ker) (l : ℕ) (a : Fin n → Option (HE.Cl K))
    (be : π.ker →* HR.MarkedLineGaloisGroup l a) (j : ℕ) (e : E) : Prop :=
  ∃ gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a, HR.FixesLineCoordinate l a gh ∧
    (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (π e x)) ∧
    ∀ i : Fin n, i.1 ≠ 2 → ∃ (s f : HR.MarkedLineGaloisGroup l a), twIsConj gh (be (c i)) s ∧ f ∈ nrLGam l a (j - 1) ∧
      be ⟨e * (c i).1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem (c i).1 (c i).2 e⟩ = f * s * f⁻¹

def FiniteMatchingLevelOne : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        ∀ e : E, IsMatchedAtFiniteGenerators π c l a be 1 e

def FiniteMatchingLevelTwo : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        ∀ e : E, FixesConstants₂ p (π e) → IsMatchedAtFiniteGenerators π c l a be 1 e → IsMatchedAtFiniteGenerators π c l a be 2 e

def FiniteMatchingLevelSucc : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        ∀ j : ℕ, 2 ≤ j → (∀ e : E, FixesConstants₂ p (π e) → IsMatchedAtFiniteGenerators π c l a be j e) →
          ∀ e : E, FixesConstants₂ p (π e) → IsMatchedAtFiniteGenerators π c l a be (j + 1) e

def FiniteMatchingLimit : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        ∀ e : E, (∀ j : ℕ, IsMatchedAtFiniteGenerators π c l a be j e) → NrLRelAt π l a be e

theorem geometricElementsMatched_of_finiteMatchingLimit (h1 : FiniteMatchingLevelOne) (h2 : FiniteMatchingLevelTwo) (hj : FiniteMatchingLevelSucc) (hL : FiniteMatchingLimit) :
    GeometricElementsMatched := by
  intro p n hp hn ka' K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg
    a ha hx l hl hlp be hbe hN h0 e he
  have h1' := h1 p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl
    hlp be hbe hN h0
  have h2' := h2 p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl
    hlp be hbe hN h0
  have hj' := hj p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl
    hlp be hbe hN h0
  refine hL p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl
    hlp be hbe hN h0 e ?_
  have hge : ∀ j, 2 ≤ j → ∀ e' : E, FixesConstants₂ p (π e') → IsMatchedAtFiniteGenerators π c l a be j e' := by
    intro j hj2
    induction j with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_ge m 2 with hm | hm
      · have : m = 1 := by omega
        subst this
        intro e' he'
        exact h2' e' he' (h1' e')
      · exact hj' m hm (ih hm)
  intro j
  rcases j with _ | _ | j
  · obtain ⟨gh, g1, g2, g3⟩ := h1' e
    exact ⟨gh, g1, g2, g3⟩
  · exact h1' e
  · exact hge (j + 2) (by omega) e he

def LiftsFormTorsor : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)) (gh0 gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a),
    HR.FixesLineCoordinate l a gh0 → HR.FixesLineCoordinate l a gh → (∀ x : HE.Cl K, gh (HR.cM l a x) = gh0 (HR.cM l a x)) →
    ∃ σ : HR.MarkedLineGaloisGroup l a, ∀ y, gh y = gh0 (σ y)

def LiftConjugationContinuous : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)) (gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a)
    (g : HE.GK K), HR.FixesLineCoordinate l a gh → (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (g x)) →
    ∃ φ : HR.MarkedLineGaloisGroup l a →* HR.MarkedLineGaloisGroup l a, Continuous φ ∧ ∀ s, twIsConj gh s (φ s)

def LowerCentralIntersectionTrivial : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)), l.Prime →
    ∀ s : HR.MarkedLineGaloisGroup l a, (∀ j, s ∈ nrLGam l a j) → s = 1

def MatchedOfFiniteGenerators : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        ∀ e : E, ∀ gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a, HR.FixesLineCoordinate l a gh →
          (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (π e x)) →
          (∀ i : Fin n, i.1 ≠ 2 → twIsConj gh (be (c i))
            (be ⟨e * (c i).1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem (c i).1 (c i).2 e⟩)) →
          NrLRelAt π l a be e

theorem nrLEndGeoB_compact (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)) :
    CompactSpace (HR.MarkedLineGaloisGroup l a) := by
  have := twT_isGalois (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K)))
    l (HR.ptS a)
  infer_instance

theorem nrLEndGeoB_t2 (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)) :
    T2Space (HR.MarkedLineGaloisGroup l a) := by
  have := twT_isGalois (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K)))
    l (HR.ptS a)
  exact krullTopology_t2

private theorem nrLEndGeoB_conj {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}
    (gh0 gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a) (σ : HR.MarkedLineGaloisGroup l a) (hg : ∀ y, gh y = gh0 (σ y))
    (φ : HR.MarkedLineGaloisGroup l a →* HR.MarkedLineGaloisGroup l a) (hφ : ∀ s, twIsConj gh0 s (φ s)) (x s : HR.MarkedLineGaloisGroup l a)
    (hs : twIsConj gh x s) : s = φ (σ * x * σ⁻¹) := by
  have hsy : ∀ y, gh.symm y = σ.symm (gh0.symm y) := by
    intro y
    apply gh.injective
    rw [RingEquiv.apply_symm_apply, hg, AlgEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  ext y
  rw [hs y, hφ (σ * x * σ⁻¹) y, hsy, hg]
  rfl

theorem finiteMatchingLimit_of_matchedOfFiniteGenerators (hT : LiftsFormTorsor) (hC : LiftConjugationContinuous) (hS : LowerCentralIntersectionTrivial) (hG : MatchedOfFiniteGenerators) :
    FiniteMatchingLimit := by
  intro p n hp hn ka' K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S hS' hInn hu u0 hu0 d0 b0 hD ka hk hkg
    a ha hx l hl hlp be hbe hN h0 e hall
  have := nrLEndGeoB_compact K l n a
  have := nrLEndGeoB_t2 K l n a
  obtain ⟨gh0, g01, g02, _⟩ := hall 0
  obtain ⟨φ, hφc, hφ⟩ := hC K l n a gh0 (π e) g01 g02
  let x : {i : Fin n // i.1 ≠ 2} → HR.MarkedLineGaloisGroup l a := fun i => be (c i.1)
  let y : {i : Fin n // i.1 ≠ 2} → HR.MarkedLineGaloisGroup l a := fun i =>
    be ⟨e * (c i.1).1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem (c i.1).1 (c i.1).2 e⟩
  have hmain : ∃ σ : HR.MarkedLineGaloisGroup l a, ∀ i, y i = φ (σ * x i * σ⁻¹) := by
    refine nrLEndGeoB_lim (nrLGam l a) (fun j => Subgroup.isClosed_topologicalClosure _)
      (fun j => Subgroup.topologicalClosure_mono
        (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ j))) (hS K l n a hl) φ hφc x y ?_
    intro j
    obtain ⟨gh, g1, g2, g3⟩ := hall (j + 1)
    obtain ⟨σ, hσ⟩ := hT K l n a gh0 gh g01 g1 (fun z => by rw [g2, g02])
    refine ⟨σ, fun i => ?_⟩
    obtain ⟨s, f, hs, hf, he⟩ := g3 i.1 i.2
    refine ⟨f, by simpa using hf, ?_⟩
    rw [← nrLEndGeoB_conj gh0 gh σ hσ φ hφ (x i) s hs]
    exact he
  obtain ⟨σ, hσ⟩ := hmain
  let gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a := σ.toRingEquiv.trans gh0
  have hgh : ∀ z, gh z = gh0 (σ z) := fun z => rfl
  refine hG p n hp hn ka' K hK E π hπ hπs c S hS' hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl hlp
    be hbe hN h0 e gh ?_ ?_ ?_
  · show gh (HR.tM l a) = HR.tM l a
    rw [hgh]
    have : σ (HR.tM l a) = HR.tM l a := σ.commutes _
    rw [this]; exact g01
  · intro z
    rw [hgh]
    have : σ (HR.cM l a z) = HR.cM l a z := σ.commutes _
    rw [this]; exact g02 z
  · intro i hi
    have h1 := hσ ⟨i, hi⟩
    intro w
    show y ⟨i, hi⟩ w = _
    rw [h1, hφ (σ * x ⟨i, hi⟩ * σ⁻¹) w]
    rfl

end GenusZeroPrimeToP
end G
end PadicSections
