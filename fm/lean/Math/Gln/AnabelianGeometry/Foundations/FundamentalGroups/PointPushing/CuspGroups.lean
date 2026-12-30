import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.GenericLifts

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
  [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}
  {S : Set (HPlace k L)} {x : HPlace k L}

omit [Algebra k A] [IsScalarTower k L A] in
theorem subgroup_map_eq_of_mem_iff_continuousMulEquiv {G₁ : Type} [Group G₁] [TopologicalSpace G₁]
    (H H' : Subgroup G₁) (c : G₁ ≃ₜ* G₁) (h : ∀ σ, σ ∈ H ↔ c σ ∈ H') :
    H.map c.toMulEquiv.toMonoidHom = H' := by
  ext σ'
  constructor
  · rintro ⟨σ, hσ, rfl⟩; exact (h σ).1 hσ
  · intro hσ'
    refine ⟨c.symm σ', (h _).2 (by simpa using hσ'), ?_⟩
    show c (c.symm σ') = σ'
    exact c.apply_symm_apply σ'

theorem genericLift_cusp (hMove : LiftMovesCusps) (hRed : CuspReductionOfTowerHyp)
    (hBack : CuspInertiaLiftingOfTowerHyp) {z : ℕ → k} {W : towerPlace k L A l (insert x S)} {r : ℕ}
    {Wc : Fin r → towerPlace k L A l (insert x S)} (hD : towerDatumHypotheses S x z W Wc)
    (hFB : IsBaseChangeFunctionField k L A F) (hAAc : IsAlgClosed AA) (hAAa : Algebra.IsAlgebraic F AA)
    (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L)
    (hGL : ∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a)
    (hGP : ∀ (P : HPlace A F) (Q : HPlace (IsLocalRing.ResidueField O) L),
      P.1.comap (algebraMap L F) = Q.1 → G.RedAt P Q)
    (hOx : O.comap (algebraMap L A) = x.1)
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hioL : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (R : TowerReduction k L A F AA O G l S x (ConstantAndGenericPlaces k L A F S) io) (j0 : towerGaloisGroup₂ k L A l (insert x S))
    (g : towerGaloisGroup₂ k L A l S) (si : A ≃+* A)
    (ta : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (c : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))
    (hl : IsLiftToGenericTower io si g.toRingEquiv ta) (hc : ∀ γ, twIsConj ta γ (c γ)) (i : Fin r) :
    ∃ (i' : Fin r) (w : towerGaloisGroup₂ k L A l (insert x S)),
      (twStab (Wc i)).map (TransportContinuousAut (R.red.trans (InnerConjContinuousMulEquiv j0⁻¹)) c).toMulEquiv.toMonoidHom =
        (twStab (Wc i')).map (MulAut.conj w).toMonoidHom := by
  obtain ⟨hT, hxS, _, _, hWc, hWu⟩ := hD
  have hl0 := hT.2.2.2.2.2.2.1
  have hlp := hT.2.2.2.2.2.1
  set red' := R.red.trans (InnerConjContinuousMulEquiv j0⁻¹)
  have hk : ∀ c : k, j0.toRingEquiv.symm (algebraMap L _ (algebraMap k L c)) ∈ (Wc i).1 := by
    intro c
    have : j0.toRingEquiv.symm (algebraMap L (twT k L A l (insert x S)) (algebraMap k L c)) =
      algebraMap L _ (algebraMap k L c) := j0.symm.commutes _
    rw [this]; exact (Wc i).2.2 c
  set W₂ := TowerPlaceImageRingAut (Wc i) j0.toRingEquiv hk
  have hs₂ := twStab_map_conj_eq (Wc i) W₂ j0.toRingEquiv (MulAut.conj j0) (twIsConj_mulAut_conj j0) (fun a => Iff.rfl)
  obtain ⟨Vi, hViS, hVi⟩ := hWc i
  have hW₂ : twOverSet k L S _ W₂.1 := by
    refine ⟨Vi, hViS, ?_⟩
    rw [← hVi]
    ext a
    simp only [ValuationSubring.mem_comap]
    show j0.toRingEquiv.symm (algebraMap L _ a) ∈ (Wc i).1 ↔ _
    rw [show j0.toRingEquiv.symm (algebraMap L (twT k L A l (insert x S)) a) = algebraMap L _ a from
      j0.symm.commutes a]
  obtain ⟨Wt, hWt0, hWt⟩ := hBack k L A F AA l hFB hAAc hAAa hlp hl0 S x hT hxS O G hGL hGP hOx io hioL R W₂ hW₂
  have hgL : ∀ a : L, g.toRingEquiv (algebraMap L _ a) = algebraMap L _ a := fun a => g.commutes a
  have hgL' : ∀ a : L, g.toRingEquiv.symm (algebraMap L _ a) = algebraMap L _ a := fun a => g.symm.commutes a
  obtain ⟨Wt₂, hWt₂0, hmv⟩ := hMove k L A F AA l hFB hAAc hAAa hlp hl0 S hT.2.2.2.2.2.2.2.1 io hioL si
    g.toRingEquiv ta (fun a => ⟨a, hgL a⟩) (fun a => ⟨a, hgL' a⟩)
    (fun V hV V' hVV => by
      have : V' = V := Subtype.ext (by ext a; exact (hVV a a (hgL a)).symm)
      rw [this]; exact hV) hl.1 hl.2 Wt hWt0
  have hct : (twStab Wt).map c.toMulEquiv.toMonoidHom = twStab Wt₂ :=
    subgroup_map_eq_of_mem_iff_continuousMulEquiv _ _ c (fun σ => hmv σ (c σ) (hc σ))
  obtain ⟨W₄, ⟨V, hVS, hV⟩, hW₄⟩ := hRed k L A F AA l hFB hAAc hAAa hlp hl0 S x hT hxS O G hGL hGP hOx io hioL R Wt₂ hWt₂0
  obtain ⟨i', hi', _⟩ := hWu V hVS
  obtain ⟨g₄, hg₄⟩ := towerTransitiveOnPlaces_holds k L A l (insert x S) (twBase_of_twTowHyp hT) (Wc i') W₄ (by rw [hi', hV])
  have hs₄ := twStab_map_conj_eq (Wc i') W₄ g₄.toRingEquiv (MulAut.conj g₄) (twIsConj_mulAut_conj g₄)
    (fun a => hg₄ a)
  refine ⟨i', j0⁻¹ * g₄, ?_⟩
  have ered : red'.toMulEquiv.toMonoidHom =
      (MulAut.conj j0⁻¹).toMonoidHom.comp R.red.toMulEquiv.toMonoidHom := MonoidHom.ext fun γ => rfl
  have ecj : ∀ a b : towerGaloisGroup₂ k L A l (insert x S),
      (MulAut.conj a).toMonoidHom.comp (MulAut.conj b).toMonoidHom = (MulAut.conj (a * b)).toMonoidHom :=
    fun a b => MonoidHom.ext fun y => by simp [mul_assoc]
  have hX : (twStab Wt).map red'.toMulEquiv.toMonoidHom = twStab (Wc i) := by
    rw [ered, ← Subgroup.map_map, hWt, ← hs₂, Subgroup.map_map, ecj, inv_mul_cancel]
    exact Subgroup.map_id _
  have e1 : (TransportContinuousAut red' c).toMulEquiv.toMonoidHom.comp red'.toMulEquiv.toMonoidHom =
      red'.toMulEquiv.toMonoidHom.comp c.toMulEquiv.toMonoidHom :=
    MonoidHom.ext fun γ => by
      show TransportContinuousAut red' c (red' γ) = red' (c γ)
      rw [transportContinuousAut_apply, ContinuousMulEquiv.symm_apply_apply]
  rw [← hX, Subgroup.map_map, e1, ← Subgroup.map_map, hct, ered, ← Subgroup.map_map, hW₄, ← hs₄,
    Subgroup.map_map, ecj]

end G
end PadicSections
