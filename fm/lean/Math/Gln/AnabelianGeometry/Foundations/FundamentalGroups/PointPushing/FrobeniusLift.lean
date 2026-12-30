import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.GenericLifts

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
  [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}
  {S : Set (HPlace k L)} {x : HPlace k L} {z : ℕ → k} {W : towerPlace k L A l (insert x S)} {r : ℕ}
  {Wc : Fin r → towerPlace k L A l (insert x S)} {D : SdDatum l} {e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)}
  {hr : D.r = r} {eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S}

theorem genericLift_bar (hExt : TowerAutomorphismExtension) (hKeepF : LiftPreservesFunctionField) (hAd : GaloisConjHomeomorphism)
    (hGK : GaussRingPreserved) (hBar : ResidueAutomorphismInduced) (hdat : isTowerDatum z W Wc D e hr eb)
    (hFB : IsBaseChangeFunctionField k L A F) (hAAc : IsAlgClosed AA)
    (hAAa : Algebra.IsAlgebraic F AA) (hl : l.Prime) (hl0 : (l : k) ≠ 0) (hSf : S.Finite) (hxS : x ∉ S)
    (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L)
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hioL : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (hOx : O.comap (algebraMap L A) = x.1) (R : TowerReduction k L A F AA O G l S x (ConstantAndGenericPlaces k L A F S) io)
    (Q : ℕ) (php : twT k L A l (insert x S) ≃+* twT k L A l (insert x S)) (hF : twFrob Q php) (hQ0 : 0 < Q)
    (hkeepS : ∀ V ∈ S, ∀ V' : HPlace k L,
        ((∀ a a' : L, php (algebraMap L _ a) = algebraMap L _ a' → (a ∈ V.1 ↔ a' ∈ V'.1)) ∨
         (∀ a a' : L, php.symm (algebraMap L _ a) = algebraMap L _ a' → (a ∈ V.1 ↔ a' ∈ V'.1))) →
        V' ∈ S)
    (φ : twT k L A l S ≃+* twT k L A l S)
    (hφ : ∀ y, TowerInclusionOfSubset (Set.subset_insert x S) (φ y) = php (TowerInclusionOfSubset (Set.subset_insert x S) y))
    (hφs : ∀ y, TowerInclusionOfSubset (Set.subset_insert x S) (φ.symm y) =
      php.symm (TowerInclusionOfSubset (Set.subset_insert x S) y))
    (si0 : A ≃+* A) (hsi0 : ∀ y : twT k L A l (insert x S), si0 (y : A) = (php y : A))
    (hsi0O : ∀ b, si0 b ∈ O ↔ b ∈ O)
    (Φ : towerGaloisGroup₂ k L A l (insert x S) ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (hΦ : ∀ σ, twIsConj php σ (Φ σ))
    (pJΦ : ∀ σ ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
      Φ σ ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure)
    (j0 : towerGaloisGroup₂ k L A l (insert x S))
    (hj0 : j0 ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure) :
    ∃ (ta0 : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
      (c0 : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)),
      IsLiftToGenericTower io si0 φ ta0 ∧ (∀ y : twT k L A l S, si0 (y : A) = (φ y : A)) ∧
      (∀ γ, twIsConj ta0 γ (c0 γ)) ∧
      ∃ kk ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
        ∀ γ, j0⁻¹ * R.red (c0 γ) * j0 = kk * Φ (j0⁻¹ * R.red γ * j0) * kk⁻¹ := by
  set J := (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure
  have hinclL : ∀ a : L, TowerInclusionOfSubset (Set.subset_insert x S) (algebraMap L (twT k L A l S) a) =
      algebraMap L _ a := fun a => Subtype.ext rfl
  have hsiL : ∀ a a' : L, php (algebraMap L _ a) = algebraMap L _ a' →
      si0 (algebraMap L A a) = algebraMap L A a' := by
    intro a a' h
    have := hsi0 (algebraMap L _ a)
    rw [h] at this
    exact this
  have hL1 : ∀ a : L, ∃ a' : L, si0 (algebraMap L A a) = algebraMap L A a' ∧
      φ (algebraMap L _ a) = algebraMap L _ a' := by
    intro a
    obtain ⟨a', ha'⟩ := hF.2.1 a
    refine ⟨a', hsiL a a' ha', Subtype.ext ?_⟩
    have := congrArg (fun v : twT k L A l (insert x S) => (v : A)) (hφ (algebraMap L _ a))
    simp only [towerInclusionOfSubset_val] at this
    rw [this, hinclL, ha']; rfl
  have hL2 : ∀ a : L, ∃ a' : L, si0.symm (algebraMap L A a) = algebraMap L A a' ∧
      φ.symm (algebraMap L _ a) = algebraMap L _ a' := by
    intro a
    obtain ⟨a', ha'⟩ := hF.2.2.1 a
    have h1 : php (algebraMap L _ a') = algebraMap L _ a := by rw [← ha', RingEquiv.apply_symm_apply]
    refine ⟨a', (RingEquiv.symm_apply_eq si0).2 (hsiL a' a h1).symm, Subtype.ext ?_⟩
    have := congrArg (fun v : twT k L A l (insert x S) => (v : A)) (hφs (algebraMap L _ a))
    simp only [towerInclusionOfSubset_val] at this
    rw [this, hinclL, ha']; rfl
  have : IsAlgClosed k := hFB.1
  have hk1' : ∀ c : k, si0 (algebraMap k A c) = algebraMap k A (c ^ Q) := by
    intro c
    have := hsi0 (algebraMap L _ (algebraMap k L c))
    rw [hF.2.2.2.1 c] at this
    rw [map_pow, IsScalarTower.algebraMap_apply k L A]
    exact this
  have hk2 : ∀ c : k, ∃ c' : k, si0.symm (algebraMap k A c) = algebraMap k A c' := by
    intro c
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hQ0
    exact ⟨d, (RingEquiv.symm_apply_eq si0).2 (by rw [hk1' d, hd])⟩
  have hSk : ∀ V ∈ S, ∀ V' : HPlace k L, (∀ a a' : L, si0 (algebraMap L A a) = algebraMap L A a' →
      (a ∈ V.1 ↔ a' ∈ V'.1)) → V' ∈ S :=
    fun V hV V' hVV => hkeepS V hV V' (Or.inl fun a a' h => hVV a a' (hsiL a a' h))
  obtain ⟨⟨ta0, hta_io, hta_A⟩, -⟩ := hExt k L A F AA l hFB hAAc hAAa hl hl0 S hSf io hioL si0 φ hL1 hL2
    (fun c => ⟨_, hk1' c⟩) hk2 hSk
  have hs0 : ∀ y : twT k L A l S, si0 (y : A) = (φ y : A) := by
    intro y
    have := hsi0 (TowerInclusionOfSubset (Set.subset_insert x S) y)
    rw [← hφ] at this
    simpa using this
  obtain ⟨hF1, hF2⟩ := hKeepF k L A F AA l hFB hAAc hAAa hl hl0 S hSf io hioL si0 φ ta0
    (fun a => let ⟨a', h⟩ := hL1 a; ⟨a', h.2⟩) (fun a => let ⟨a', h⟩ := hL2 a; ⟨a', h.2⟩) hta_io hta_A
  obtain ⟨c0, hc0⟩ := hAd F _ ta0 hF1 hF2
  have hLF1 : ∀ a : L, ∃ a' : L, ta0 (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) (algebraMap L F a)) =
      algebraMap F _ (algebraMap L F a') := by
    intro a
    obtain ⟨a', -, h⟩ := hL1 a
    exact ⟨a', by rw [← hioL, hta_io, h, hioL]⟩
  have hLF2 : ∀ a : L, ∃ a' : L,
      ta0.symm (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) (algebraMap L F a)) =
      algebraMap F _ (algebraMap L F a') := by
    intro a
    obtain ⟨a', -, h⟩ := hL2 a
    refine ⟨a', ?_⟩
    rw [← hioL, ← hioL, RingEquiv.symm_apply_eq, hta_io, ← h, RingEquiv.apply_symm_apply]
  have hB := hGK k L A F AA l hFB hAAc hAAa hl hl0 S x hSf hxS O G io hioL hOx R si0 ta0 hsi0O hta_A hLF1 hLF2
  obtain ⟨abar, habr, habc⟩ := hBar k L A F AA l hFB hAAc hAAa hl hl0 S x hSf hxS O G io R ta0 hF1 hB
  have habI : ∀ y : twT k L A l S, abar (TowerInclusionOfSubset (Set.subset_insert x S) y) =
      php (TowerInclusionOfSubset (Set.subset_insert x S) y) := by
    intro y
    obtain ⟨hb, hr0⟩ := R.reduction_towerEmbedding y
    obtain ⟨hb2, e2⟩ := habr ⟨io y, hb⟩
    have e3 : R.r ⟨io y, hb⟩ = TowerInclusionOfSubset (Set.subset_insert x S) y :=
      Subtype.ext (by rw [hr0, towerInclusionOfSubset_val])
    obtain ⟨hb3, hr3⟩ := R.reduction_towerEmbedding (φ y)
    have e4 : R.r ⟨ta0 (io y), hb2⟩ = TowerInclusionOfSubset (Set.subset_insert x S) (φ y) := by
      have : (⟨ta0 (io y), hb2⟩ : R.B) = ⟨io (φ y), hb3⟩ := Subtype.ext (hta_io y)
      rw [this]
      exact Subtype.ext (by rw [hr3, towerInclusionOfSubset_val])
    rw [show abar (TowerInclusionOfSubset (Set.subset_insert x S) y) = abar (R.r ⟨io y, hb⟩) by rw [e3], ← e2, e4, hφ]
  have hj1L : ∀ a : L, (php.symm.trans abar) (algebraMap L _ a) = algebraMap L _ a := by
    intro a
    obtain ⟨a'', h''⟩ := hF.2.2.1 a
    simp only [RingEquiv.trans_apply]
    rw [h'', ← hinclL, habI, hinclL, ← h'', RingEquiv.apply_symm_apply]
  let j1 : towerGaloisGroup₂ k L A l (insert x S) := AlgEquiv.ofRingEquiv hj1L
  have hj1 : ∀ m, j1 m = abar (php.symm m) := fun m => rfl
  have hj1J : j1 ∈ J := mem_inertia_normalClosure_of_fixes_lower hdat j1 (fun y => by
    rw [hj1, ← hφs, habI, ← hφ, RingEquiv.apply_symm_apply])
  have hrel : ∀ γ, R.red (c0 γ) = j1 * Φ (R.red γ) * j1⁻¹ := by
    intro γ
    have hcj := habc γ (c0 γ) (fun m => hc0 γ m)
    refine AlgEquiv.ext fun m => ?_
    rw [hcj m]
    show _ = j1 (Φ (R.red γ) (j1.symm m))
    rw [hΦ (R.red γ), hj1]
    have h5 : php.symm (j1.symm m) = abar.symm m := by
      rw [RingEquiv.eq_symm_apply, ← hj1, AlgEquiv.apply_symm_apply]
    rw [RingEquiv.symm_apply_apply, h5]
  refine ⟨ta0, c0, ⟨hta_io, hta_A⟩, hs0, fun γ m => hc0 γ m, j0⁻¹ * j1 * Φ j0,
    J.mul_mem (J.mul_mem (J.inv_mem hj0) hj1J) (pJΦ j0 hj0), fun γ => ?_⟩
  rw [hrel, map_mul, map_mul, map_inv]
  group

end G
end PadicSections
