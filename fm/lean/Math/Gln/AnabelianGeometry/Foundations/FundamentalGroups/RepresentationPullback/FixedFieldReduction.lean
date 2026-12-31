import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Reduction

noncomputable section

namespace PadicSections
namespace G

def IsFrobeniusOverIntermediate {K : Type} [Field K] (M : IntermediateField K (HE.Cl K)) (g : HE.GK K)
    (s : ValuationSubring (HE.Cl K)) : Prop :=
  (∀ a, g a ∈ s ↔ a ∈ s) ∧ ∀ a ∈ s,
    s.valuation (g a - a ^ Nat.card (IsLocalRing.ResidueField (s.comap M.val.toRingHom))) < 1

def PullbackKillsNontrivialInertia : Prop :=
  InertialPairOfNontrivialImage →
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a →
  ∀ (H : Subgroup (HE.GK (RatFunc (ZMod p)))), IsOpen (H : Set (HE.GK (RatFunc (ZMod p)))) →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (V : H →* Matrix.GeneralLinearGroup (Fin 2) E),
    (∀ i j, Continuous fun g => (V g : Matrix (Fin 2) (Fin 2) E) i j) →
    (∀ (g : H) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), W ≠ ⊤ →
      HE.InertAt (g : HE.GK (RatFunc (ZMod p))) W → V g = 1) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((V g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)) →
  ∀ s : ValuationSubring (HE.Cl K'), s ≠ ⊤ → ∀ g : HE.GK K', HE.InertAt g s →
    ∀ hg : th g ∈ H, V ⟨th g, hg⟩ = 1

def FinitePointsOverPlace : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ M : IntermediateField K' (HE.Cl K'), FiniteDimensional K' M →
    ∀ u : ValuationSubring M,
      {V : ValuationSubring (ConstantFieldCompositum₂ p (K' := K')) | ∃ s : ValuationSubring (HE.Cl K'),
        s.comap (ConstantFieldCompositum₂ p (K' := K')).val.toRingHom = V ∧ s.comap M.val.toRingHom = u}.Finite

def ExistsFrobeniusAtHit : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ M : IntermediateField K' (HE.Cl K'), FiniteDimensional K' M →
    ∀ (r : ℕ) (s : ValuationSubring (HE.Cl K')) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
      r.Prime → r ≠ p → IsInertialPair p th r s W →
      s.comap M.val.toRingHom ≠ ⊤ ∧ ∃ g ∈ M.fixingSubgroup, IsFrobeniusOverIntermediate M g s

def FrobeniusPowerAtHit : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a →
  ∀ (H : Subgroup (HE.GK (RatFunc (ZMod p)))), IsOpen (H : Set (HE.GK (RatFunc (ZMod p)))) →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (V : H →* Matrix.GeneralLinearGroup (Fin 2) E),
    (∀ i j, Continuous fun g => (V g : Matrix (Fin 2) (Fin 2) E) i j) →
    (∀ (g : H) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), W ≠ ⊤ →
      HE.InertAt (g : HE.GK (RatFunc (ZMod p))) W → V g = 1) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((V g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)) →
    (∀ s : ValuationSubring (HE.Cl K'), s ≠ ⊤ → ∀ g : HE.GK K', HE.InertAt g s →
      ∀ hg : th g ∈ H, V ⟨th g, hg⟩ = 1) →
  ∀ M : IntermediateField K' (HE.Cl K'), FiniteDimensional K' M → (∀ g ∈ M.fixingSubgroup, th g ∈ H) →
  ∀ (r : ℕ) (s : ValuationSubring (HE.Cl K')) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
    r.Prime → r ≠ p → IsInertialPair p th r s W →
  ∀ s' : ValuationSubring (HE.Cl K'), s'.comap M.val.toRingHom = s.comap M.val.toRingHom →
  ∀ g : HE.GK K', g ∈ M.fixingSubgroup → IsFrobeniusOverIntermediate M g s' → ∀ hg : th g ∈ H,
    ∃ τ h : H, HasPositiveFrobeniusDegree p h (HE.act (τ : HE.GK (RatFunc (ZMod p))) W) ∧
      ∃ k k' : ℕ, 1 ≤ k ∧ 1 ≤ k' ∧ V ⟨th g, hg⟩ ^ k = V h ^ k'

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₁₇ {L : Type} [Field L] (A : ValuationSubring L) (x : L) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using hx)), not_le]

theorem comap_ringEquiv_valuation_lt_one_iff₂ {L L' : Type} [Field L] [Field L'] (ψ : L ≃+* L')
    (A : ValuationSubring L') (x : L) :
    (A.comap ψ.toRingHom).valuation x < 1 ↔ A.valuation (ψ x) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₁₇, valuation_lt_one_iff_eq_zero_or_inv_notMem₁₇]
  simp [ValuationSubring.mem_comap, map_inv₀]

theorem valuationSubring_comap_comap_symm₂ {L L' : Type} [Field L] [Field L'] (ψ : L ≃+* L')
    (A : ValuationSubring L') : (A.comap ψ.toRingHom).comap ψ.symm.toRingHom = A := by
  ext y; simp [ValuationSubring.mem_comap]

theorem card_residueField_congr {L : Type} [Field L] {A B : ValuationSubring L} (h : A = B) :
    Nat.card (IsLocalRing.ResidueField A) = Nat.card (IsLocalRing.ResidueField B) := by
  subst h; rfl

section Transport

variable {K : Type} [Field K] {M : IntermediateField K (HE.Cl K)} (φ : HE.Cl M ≃+* HE.Cl K)
  (Φ : HE.GK M ≃* M.fixingSubgroup)

theorem comap_symm_comap_val_eq_below (hφ : ∀ x : M, φ (algebraMap M (HE.Cl M) x) = (x : HE.Cl K))
    (w' : ValuationSubring (HE.Cl M)) :
    (w'.comap φ.symm.toRingHom).comap M.val.toRingHom = HE.below w' := by
  ext m
  simp only [HE.below, ValuationSubring.mem_comap]
  change φ.symm (m : HE.Cl K) ∈ w' ↔ algebraMap M (HE.Cl M) m ∈ w'
  rw [← hφ m, RingEquiv.symm_apply_apply]

theorem symm_apply_map_eq_apply_symm (hΦ : ∀ (σ : HE.GK M) (x : HE.Cl M), φ (σ x) = (Φ σ : HE.GK K) (φ x))
    (g : HE.GK M) (y : HE.Cl K) : φ.symm ((Φ g : HE.GK K) y) = g (φ.symm y) := by
  have h := hΦ g (φ.symm y)
  rw [RingEquiv.apply_symm_apply] at h
  rw [← h, RingEquiv.symm_apply_apply]

theorem mem_comap_symm_iff_symm_mem (w' : ValuationSubring (HE.Cl M)) (y : HE.Cl K) :
    y ∈ w'.comap φ.symm.toRingHom ↔ φ.symm y ∈ w' := Iff.rfl

theorem inertAt_map_comap_symm (hΦ : ∀ (σ : HE.GK M) (x : HE.Cl M), φ (σ x) = (Φ σ : HE.GK K) (φ x))
    (w' : ValuationSubring (HE.Cl M)) (g : HE.GK M) (hg : HE.InertAt g w') :
    HE.InertAt (Φ g : HE.GK K) (w'.comap φ.symm.toRingHom) := by
  obtain ⟨h1, h2⟩ := hg
  refine ⟨fun y => ?_, fun y hy => ?_⟩
  · rw [mem_comap_symm_iff_symm_mem, mem_comap_symm_iff_symm_mem, symm_apply_map_eq_apply_symm φ Φ hΦ]; exact h1 _
  · rw [comap_ringEquiv_valuation_lt_one_iff₂, map_sub, symm_apply_map_eq_apply_symm φ Φ hΦ]
    exact h2 _ ((mem_comap_symm_iff_symm_mem φ w' y).1 hy)

theorem frobAt_iff_isFrobeniusOverIntermediate (hφ : ∀ x : M, φ (algebraMap M (HE.Cl M) x) = (x : HE.Cl K))
    (hΦ : ∀ (σ : HE.GK M) (x : HE.Cl M), φ (σ x) = (Φ σ : HE.GK K) (φ x))
    (w' : ValuationSubring (HE.Cl M)) (g : HE.GK M) :
    HE.FrobAt g w' ↔ IsFrobeniusOverIntermediate M (Φ g : HE.GK K) (w'.comap φ.symm.toRingHom) := by
  unfold HE.FrobAt IsFrobeniusOverIntermediate
  rw [card_residueField_congr (comap_symm_comap_val_eq_below φ hφ w')]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun y => ?_, fun y hy => ?_⟩
    · rw [mem_comap_symm_iff_symm_mem, mem_comap_symm_iff_symm_mem, symm_apply_map_eq_apply_symm φ Φ hΦ]; exact h1 _
    · rw [comap_ringEquiv_valuation_lt_one_iff₂, map_sub, map_pow, symm_apply_map_eq_apply_symm φ Φ hΦ]
      exact h2 _ ((mem_comap_symm_iff_symm_mem φ w' y).1 hy)
  · rintro ⟨h1, h2⟩
    refine ⟨fun b => ?_, fun b hb => ?_⟩
    · have h := h1 (φ b)
      rwa [mem_comap_symm_iff_symm_mem, mem_comap_symm_iff_symm_mem, symm_apply_map_eq_apply_symm φ Φ hΦ,
        RingEquiv.symm_apply_apply] at h
    · have h := h2 (φ b) (by rw [mem_comap_symm_iff_symm_mem, RingEquiv.symm_apply_apply]; exact hb)
      rwa [comap_ringEquiv_valuation_lt_one_iff₂, map_sub, map_pow, symm_apply_map_eq_apply_symm φ Φ hΦ,
        RingEquiv.symm_apply_apply] at h

end Transport

theorem of_cutB (hFF : FiniteExtensionIsFunctionField₂) (hKill : PullbackKillsNontrivialInertia)
    (hFib : FinitePointsOverPlace) (hFr : ExistsFrobeniusAtHit) (hPow : FrobeniusPowerAtHit) :
    RepresentationPullback := by
  intro h1a _h1d hTr p l _ _ hpl F K' _ _ _ _ _ hK th a hin H hHo E _ _ _ _ _ V hVc hVi hVl
  have hKl := hKill h1a p l hpl F K' hK th a hin H hHo E V hVc hVi hVl
  have hUo : IsOpen ((H.comap th : Subgroup (HE.GK K')) : Set (HE.GK K')) := hHo.preimage hin.cont
  have hU1 : ((H.comap th : Subgroup (HE.GK K')) : Set (HE.GK K')) ∈ nhds (1 : HE.GK K') :=
    hUo.mem_nhds (by simp [H.one_mem])
  obtain ⟨M, hMf, hMU⟩ := (krullTopology_mem_nhds_one_iff K' (HE.Cl K') _).1 hU1
  have hMH : ∀ g ∈ M.fixingSubgroup, th g ∈ H := fun g hg => hMU hg
  obtain ⟨ka, i1, i2, i3, i4, hDd⟩ := hFF p F K' hK M hMf
  obtain ⟨φ, hφ0, Φ, hΦc, _hΦc', hΦ⟩ := hTr K' (↥M) M (RingEquiv.refl _)
  have hφ : ∀ x : M, φ (algebraMap M (HE.Cl M) x) = (x : HE.Cl K') := fun x => by
    simpa using hφ0 x
  let th' : M.fixingSubgroup →* H :=
    (th.comp M.fixingSubgroup.subtype).codRestrict H (fun g => hMH g g.2)
  let WW : HE.GK M →* Matrix.GeneralLinearGroup (Fin 2) E := (V.comp th').comp Φ.toMonoidHom
  have hfp : ∀ s : ValuationSubring (HE.Cl K'),
      HE.below (s.comap φ.toRingHom) = s.comap M.val.toRingHom := fun s => by
    rw [← comap_symm_comap_val_eq_below φ hφ, valuationSubring_comap_comap_symm₂]
  refine ⟨ka, M, i1, i2, i3, inferInstance, i4, hDd, WW, ⟨fun i j => ?_, fun w' hw' g hg => ?_⟩,
    fun s => HE.below (s.comap φ.toRingHom), fun v => ?_, fun r s W hr hrp hh => ?_⟩
  · have hc : Continuous fun g : HE.GK M => th' (Φ g) :=
      Continuous.subtype_mk (hin.cont.comp (continuous_subtype_val.comp hΦc)) _
    exact (hVc i j).comp hc
  · have hs : w'.comap φ.symm.toRingHom ≠ ⊤ := by
      intro h
      apply hw'
      rw [← valuationSubring_comap_comap_symm₂ φ.symm w', RingEquiv.symm_symm, h]
      ext y; simp [ValuationSubring.mem_comap]
    exact hKl _ hs (Φ g) (inertAt_map_comap_symm φ Φ hΦ w' g hg) (hMH _ (Φ g).2)
  · refine (hFib p F K' hK M hMf v).subset ?_
    rintro V' ⟨s, hs, hfs⟩
    exact ⟨s, hs, (hfp s).symm.trans hfs⟩
  · obtain ⟨hne, g0, hg0, hfr⟩ := hFr p l hpl F K' hK th a hin M hMf r s W hr hrp hh
    refine ⟨by show HE.below (s.comap φ.toRingHom) ≠ ⊤; rw [hfp]; exact hne, ⟨s.comap φ.toRingHom, rfl, Φ.symm ⟨g0, hg0⟩, ?_⟩, ?_⟩
    · rw [frobAt_iff_isFrobeniusOverIntermediate φ Φ hφ hΦ, MulEquiv.apply_symm_apply, valuationSubring_comap_comap_symm₂]
      exact hfr
    · intro w' hw' g hg
      have hs' := (frobAt_iff_isFrobeniusOverIntermediate φ Φ hφ hΦ w' g).1 hg
      have hb : (w'.comap φ.symm.toRingHom).comap M.val.toRingHom = s.comap M.val.toRingHom := by
        rw [comap_symm_comap_val_eq_below φ hφ, hw']; exact hfp s
      obtain ⟨τ, h, hpos, k, k', hk, hk', heq⟩ := hPow p l hpl F K' hK th a hin H hHo E V hVc hVi
        hVl hKl M hMf hMH r s W hr hrp hh _ hb (Φ g) (Φ g).2 hs' (hMH _ (Φ g).2)
      exact ⟨τ, h, hpos, k, k', hk, hk', heq⟩

end G
end PadicSections
