import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.FrobeniusPullback

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem intermediateField_coe_algebraMap (E : IntermediateField L A) (z : L) :
    ((algebraMap L E z : E) : A) = algebraMap L A z := rfl

theorem intermediateField_coe_inclusion {E E' : IntermediateField L A} (hle : E ≤ E') (y : E) :
    ((IntermediateField.inclusion hle y : E') : A) = (y : A) := rfl

theorem incl_alg_gen {E E' : IntermediateField L A} (hle : E ≤ E') (z : L) :
    IntermediateField.inclusion hle (algebraMap L E z) = algebraMap L E' z := Subtype.ext rfl

theorem over_restr {E E' : IntermediateField L A} (hle : E ≤ E') (X : Set (HPlace k L))
    (W : ValuationSubring E') :
    twOverSet k L X E' W ↔ twOverSet k L X E (W.comap (IntermediateField.inclusion hle).toRingHom) := by
  have : (W.comap (IntermediateField.inclusion hle).toRingHom).comap (algebraMap L E) =
      W.comap (algebraMap L E') := by
    ext y
    show IntermediateField.inclusion hle (algebraMap L E y) ∈ W ↔ _
    rw [show IntermediateField.inclusion hle (algebraMap L E y) = algebraMap L E' y from
      Subtype.ext rfl]
    rfl
  unfold twOverSet; rw [this]

theorem comap_restr {E E' : IntermediateField L A} (hle : E ≤ E') (ψ : E ≃+* E)
    (φ : E' ≃+* E') (hag : ∀ (y : E) (y' : E'), (y' : A) = (y : A) → ((φ y' : E') : A) = ψ y)
    (W : ValuationSubring E') :
    (W.comap φ.toRingHom).comap (IntermediateField.inclusion hle).toRingHom =
      (W.comap (IntermediateField.inclusion hle).toRingHom).comap ψ.toRingHom := by
  ext y
  show φ (IntermediateField.inclusion hle y) ∈ W ↔ IntermediateField.inclusion hle (ψ y) ∈ W
  rw [show φ (IntermediateField.inclusion hle y) = IntermediateField.inclusion hle (ψ y) from
    Subtype.ext (hag y _ rfl)]

theorem twOverSet_iff_comap_of_extension {E E' : IntermediateField L A} (hle : E ≤ E') (X : Set (HPlace k L))
    (ψ : E ≃+* E) (φ : E' ≃+* E')
    (hag : ∀ (y : E) (y' : E'), (y' : A) = (y : A) → ((φ y' : E') : A) = ψ y)
    (HX : ∀ W : ValuationSubring E, twOverSet k L X E W ↔ twOverSet k L X E (W.comap ψ.toRingHom))
    (W : ValuationSubring E') :
    twOverSet k L X E' W ↔ twOverSet k L X E' (W.comap φ.toRingHom) := by
  rw [over_restr hle, over_restr hle X (W.comap φ.toRingHom),
    comap_restr hle ψ φ hag]
  exact HX _

theorem iter_up {E E' : IntermediateField L A} (hle : E ≤ E') (ψ : E ≃+* E)
    (φ : E' ≃+* E') (hag : ∀ (y : E) (y' : E'), (y' : A) = (y : A) → ((φ y' : E') : A) = ψ y)
    (m : ℕ) (y : E) :
    (⇑φ)^[m] (IntermediateField.inclusion hle y) = IntermediateField.inclusion hle ((⇑ψ)^[m] y) := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show φ (IntermediateField.inclusion hle y) = IntermediateField.inclusion hle (ψ y) from
        Subtype.ext (hag y _ rfl), ih]

theorem twFrob_of_extension {S S' : Set (HPlace k L)} (hle : twT k L A l S ≤ twT k L A l S') {Q : ℕ}
    (ψ : twT k L A l S ≃+* twT k L A l S) (hψ : twFrob Q ψ)
    (φ : twT k L A l S' ≃+* twT k L A l S')
    (hag : ∀ (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) →
      ((φ y' : twT k L A l S') : A) = ψ y)
    (HX : ∀ W : ValuationSubring (twT k L A l S),
      twOverSet k L S' _ W ↔ twOverSet k L S' _ (W.comap ψ.toRingHom)) : twFrob Q φ := by
  have hi : ∀ z : L, IntermediateField.inclusion hle (algebraMap L _ z) = algebraMap L _ z :=
    incl_alg_gen hle
  have hφ : ∀ y, φ (IntermediateField.inclusion hle y) = IntermediateField.inclusion hle (ψ y) :=
    fun y => Subtype.ext ((hag y _ (intermediateField_coe_inclusion hle y)).trans (intermediateField_coe_inclusion hle (ψ y)).symm)
  refine ⟨hψ.1, fun z => ?_, fun z => ?_, fun c => ?_, fun z => ?_, fun W => ?_⟩
  · obtain ⟨z', hz'⟩ := hψ.2.1 z
    refine ⟨z', ?_⟩
    rw [← hi, hφ, hz', hi]
  · obtain ⟨z', hz'⟩ := hψ.2.2.1 z
    refine ⟨z', ?_⟩
    rw [RingEquiv.symm_apply_eq, ← hi z', hφ, ← hz', RingEquiv.apply_symm_apply, hi]
  · rw [← hi, hφ, hψ.2.2.2.1 c, map_pow, hi]
  · apply (((hψ.2.2.2.2.1 z).image (IntermediateField.inclusion hle))).subset
    rintro y ⟨m, rfl⟩
    exact ⟨_, ⟨m, rfl⟩, by rw [← iter_up hle ψ φ hag, hi]⟩
  · exact twOverSet_iff_comap_of_extension hle S' ψ φ hag HX W

end

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem twFrob_pos {S : Set (HPlace k L)} {Q : ℕ} {ψ : twT k L A l S ≃+* twT k L A l S}
    (hψ : twFrob Q ψ) : 0 < Q := by
  apply Nat.pos_of_ne_zero
  intro hQ
  have := hψ.2.2.2.1 0
  rw [hQ, pow_zero, map_zero, map_zero, map_zero] at this
  exact zero_ne_one this

theorem below_pres {E : Type} [Field E] [Algebra L E] (χ : E ≃+* E)
    (hχ : ∀ y : L, ∃ y' : L, χ (algebraMap L E y) = algebraMap L E y') (W0 : ValuationSubring E)
    (x : HPlace k L) (hW0 : W0.comap (algebraMap L E) = x.1) (hfix : W0.comap χ.toRingHom = W0)
    (W : ValuationSubring E) (hW : W.comap (algebraMap L E) = x.1) :
    (W.comap χ.toRingHom).comap (algebraMap L E) = x.1 := by
  ext y
  obtain ⟨y', hy'⟩ := hχ y
  show χ (algebraMap L E y) ∈ W ↔ y ∈ x.1
  have h1 : algebraMap L E y' ∈ W ↔ y' ∈ x.1 := by rw [← hW]; rfl
  have h2 : algebraMap L E y' ∈ W0 ↔ y' ∈ x.1 := by rw [← hW0]; rfl
  have h3 : algebraMap L E y ∈ W0 ↔ y ∈ x.1 := by rw [← hW0]; rfl
  have h4 : χ (algebraMap L E y) ∈ W0 ↔ algebraMap L E y ∈ W0 := SetLike.ext_iff.1 hfix _
  rw [hy', h1, ← h2, ← hy', h4, h3]

theorem valuationSubring_comap_symm_eq_of_comap_eq {E : Type} [Field E] (χ : E ≃+* E) (W0 : ValuationSubring E)
    (hfix : W0.comap χ.toRingHom = W0) : W0.comap χ.symm.toRingHom = W0 := by
  ext a
  have h : χ (χ.symm a) ∈ W0 ↔ χ.symm a ∈ W0 := SetLike.ext_iff.1 hfix (χ.symm a)
  rw [RingEquiv.apply_symm_apply] at h
  exact h.symm

theorem valuationSubring_comap_comap_symm₄ {E : Type} [Field E] (χ : E ≃+* E) (W : ValuationSubring E) :
    (W.comap χ.toRingHom).comap χ.symm.toRingHom = W := by
  ext a; show χ (χ.symm a) ∈ W ↔ a ∈ W; rw [RingEquiv.apply_symm_apply]

theorem over_insert {S : Set (HPlace k L)} {x : HPlace k L} {E : Type} [Field E]
    [Algebra L E] (W : ValuationSubring E) :
    twOverSet k L (insert x S) E W ↔ (W.comap (algebraMap L E) = x.1 ∨ twOverSet k L S E W) := by
  constructor
  · rintro ⟨V, hV, h⟩
    rcases hV with rfl | hV
    · exact Or.inl h
    · exact Or.inr ⟨V, hV, h⟩
  · rintro (h | ⟨V, hV, h⟩)
    · exact ⟨x, Set.mem_insert _ _, h⟩
    · exact ⟨V, Set.mem_insert_of_mem _ hV, h⟩

theorem twOverSet_insert_iff_comap {S : Set (HPlace k L)} {x : HPlace k L} {Q : ℕ}
    (ψ : twT k L A l S ≃+* twT k L A l S) (hψ : twFrob Q ψ) (W0 : towerPlace k L A l S)
    (hW0 : W0.1.comap (algebraMap L _) = x.1) (hfix : W0.1.comap ψ.toRingHom = W0.1)
    (W : ValuationSubring (twT k L A l S)) :
    twOverSet k L (insert x S) _ W ↔ twOverSet k L (insert x S) _ (W.comap ψ.toRingHom) := by
  rw [over_insert, over_insert]
  constructor
  · rintro (h | h)
    · exact Or.inl (below_pres ψ hψ.2.1 W0.1 x hW0 hfix W h)
    · exact Or.inr ((hψ.2.2.2.2.2 W).1 h)
  · rintro (h | h)
    · left
      have := below_pres ψ.symm hψ.2.2.1 W0.1 x hW0 (valuationSubring_comap_symm_eq_of_comap_eq ψ W0.1 hfix) _ h
      rwa [valuationSubring_comap_comap_symm₄] at this
    · exact Or.inr ((hψ.2.2.2.2.2 W).2 h)

theorem exists_frobenius_extension_insert (hE : TowerAutomorphismExtends₂) (hTR : TowerRelativeTransitive) (hMo : TowerMonotoneRestrictionOnto)
    {S : Set (HPlace k L)} {x : HPlace k L} (hB : twBase k L A l) {Q : ℕ}
    (ψ : twT k L A l S ≃+* twT k L A l S) (hψ : twFrob Q ψ) (W0 : towerPlace k L A l S)
    (hW0 : W0.1.comap (algebraMap L _) = x.1) (hfix : W0.1.comap ψ.toRingHom = W0.1)
    (W : towerPlace k L A l (insert x S))
    (hWW0 : ∀ (y : twT k L A l S) (y' : twT k L A l (insert x S)), (y' : A) = (y : A) →
      (y' ∈ W.1 ↔ y ∈ W0.1)) :
    ∃ php : twT k L A l (insert x S) ≃+* twT k L A l (insert x S),
      (∀ (y : twT k L A l S) (y' : twT k L A l (insert x S)), (y' : A) = (y : A) →
        ((php y' : twT k L A l (insert x S)) : A) = ψ y) ∧
      twFrob Q php ∧ W.1.comap php.toRingHom = W.1 := by
  haveI := hB.1
  have hsub : S ⊆ insert x S := Set.subset_insert x S
  have hle := (hMo k L A l S _ hB hsub).1
  have HX := twOverSet_insert_iff_comap ψ hψ W0 hW0 hfix
  obtain ⟨φ, hag⟩ := hE k L A l S (insert x S) hB hsub ψ hψ.2.1 hψ.2.2.1
    (fun c => ⟨c ^ Q, by rw [hψ.2.2.2.1 c, map_pow, map_pow]⟩)
    (fun c => by
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (twFrob_pos hψ)
      exact ⟨d, by rw [RingEquiv.symm_apply_eq, hψ.2.2.2.1 d, ← map_pow, ← map_pow, hd]⟩)
    (fun W h => (HX W).1 h)
    (fun W h => (HX (W.comap ψ.symm.toRingHom)).2 (by
      have : (W.comap ψ.symm.toRingHom).comap ψ.toRingHom = W := by
        ext a; show ψ.symm (ψ a) ∈ W ↔ a ∈ W; rw [RingEquiv.symm_apply_apply]
      rw [this]; exact h))
  have hφF := twFrob_of_extension hle ψ hψ φ hag HX
  obtain ⟨g, hgT, hg⟩ := hTR k L A l S (insert x S) hB hsub W (towerPlaceFrobeniusPullback φ hφF W) (by
    intro y y' hy
    show y' ∈ W.1 ↔ φ y' ∈ W.1
    rw [hWW0 y y' hy, hWW0 (ψ y) (φ y') (hag y y' hy)]
    exact (SetLike.ext_iff.1 hfix y).symm)
  have hag' : ∀ (y : twT k L A l S) (y' : twT k L A l (insert x S)), (y' : A) = (y : A) →
      (((g.toRingEquiv.trans φ) y' : twT k L A l (insert x S)) : A) = ψ y := by
    intro y y' hy
    show ((φ (g y') : twT k L A l (insert x S)) : A) = ψ y
    rw [hgT y y' hy]; exact hag y y' hy
  refine ⟨g.toRingEquiv.trans φ, hag', twFrob_of_extension hle ψ hψ _ hag' HX, ?_⟩
  ext b
  show φ (g b) ∈ W.1 ↔ b ∈ W.1
  have := hg (g b)
  rw [AlgEquiv.symm_apply_apply] at this
  exact this

end

end G
end PadicSections

end
