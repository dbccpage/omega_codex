import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.Statements

noncomputable section

namespace PadicSections
namespace G

def OpenSubgroupFixedFunctionField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ G : Subgroup (HE.GK K'), IsOpen (G : Set (HE.GK K')) →
    ∃ M : IntermediateField K' (HE.Cl K'), M.fixingSubgroup ≤ G ∧ FiniteDimensional K' M ∧
      ∃ (ka : Type) (_ : Field ka) (_ : Finite ka) (_ : CharP ka p) (_ : Algebra ka M), B.IsFunField ka M

def PullbackUnramified : Prop :=
  InertialPairOfNontrivialImage → InertiaImageInertialAtConjugate →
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
  ∀ (s : ValuationSubring (HE.Cl K')) (ta : HE.GK K') (hta : th ta ∈ H), s ≠ ⊤ → HE.InertAt ta s →
    V ⟨th ta, hta⟩ = 1

def FinitePointsUnderCommonPlace : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ M : IntermediateField K' (HE.Cl K'), FiniteDimensional K' M →
    ∀ v : ValuationSubring M, {V : ValuationSubring (ConstantFieldCompositum₂ p (K' := K')) | ∃ s : ValuationSubring (HE.Cl K'),
      s.comap (ConstantFieldCompositum₂ p (K' := K')).val.toRingHom = V ∧ s.comap M.val.toRingHom = v}.Finite

def PullbackFrobeniusAtHit : Prop :=
  PullbackUnramified → InertialPairOfNontrivialImage → InertiaImageInertialAtConjugate →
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
  ∀ M : IntermediateField K' (HE.Cl K'), M.fixingSubgroup ≤ H.comap th → FiniteDimensional K' M →
  ∀ (φ : HE.Cl M ≃+* HE.Cl K') (Φ : HE.GK M ≃* M.fixingSubgroup),
    (∀ x : M, φ (algebraMap M (HE.Cl M) x) = x) →
    (∀ (σ : HE.GK M) (x : HE.Cl M), φ (σ x) = (Φ σ : HE.GK K') (φ x)) →
  ∀ (r : ℕ) (s : ValuationSubring (HE.Cl K')) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
    r.Prime → r ≠ p → IsInertialPair p th r s W →
    s.comap M.val.toRingHom ≠ ⊤ ∧
    (∃ w' : ValuationSubring (HE.Cl M), HE.below w' = s.comap M.val.toRingHom ∧ ∃ g, HE.FrobAt g w') ∧
    ∀ w' : ValuationSubring (HE.Cl M), HE.below w' = s.comap M.val.toRingHom → ∀ g, HE.FrobAt g w' →
      ∃ τ h : H, HasPositiveFrobeniusDegree p h (HE.act (τ : HE.GK (RatFunc (ZMod p))) W) ∧
        ∃ (x : H) (k k' : ℕ), (x : HE.GK (RatFunc (ZMod p))) = th (Φ g) ∧ 1 ≤ k ∧ 1 ≤ k' ∧
          V x ^ k = V h ^ k'

theorem inertAt_comap_symm_of_compatible {A B : Type} [Field A] [Field B] (φ : HE.Cl A ≃+* HE.Cl B)
    (σ : HE.GK A) (τ : HE.GK B) (hστ : ∀ x, φ (σ x) = τ (φ x))
    (w : ValuationSubring (HE.Cl A)) (hσ : HE.InertAt σ w) :
    HE.InertAt τ (w.comap φ.symm.toRingHom) := by
  have hinv : ∀ a, φ.symm (τ a) = σ (φ.symm a) := by
    intro a
    apply φ.injective
    rw [RingEquiv.apply_symm_apply, hστ, RingEquiv.apply_symm_apply]
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · show φ.symm (τ a) ∈ w ↔ φ.symm a ∈ w
    rw [hinv]; exact hσ.1 _
  · have ha' : φ.symm a ∈ w := ha
    have h1 := hσ.2 _ ha'
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at h1 ⊢
    rcases h1 with h1 | h1
    · left
      apply φ.symm.injective
      rw [map_sub, hinv, map_zero]; exact h1
    · right
      intro hmem
      apply h1
      have : φ.symm ((τ a - a)⁻¹) = (σ (φ.symm a) - φ.symm a)⁻¹ := by rw [map_inv₀, map_sub, hinv]
      rw [← this]; exact hmem

theorem comap_symm_ne_top {A B : Type} [Field A] [Field B] (φ : HE.Cl A ≃+* HE.Cl B)
    (w : ValuationSubring (HE.Cl A)) (hw : w ≠ ⊤) : w.comap φ.symm.toRingHom ≠ ⊤ := by
  intro h
  apply hw
  ext b
  refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
  have : φ b ∈ w.comap φ.symm.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
  have h2 : φ.symm (φ b) ∈ w := this
  rwa [RingEquiv.symm_apply_apply] at h2

theorem representationPullback_of_unramified_of_frobenius (hFld : OpenSubgroupFixedFunctionField) (hUnr : PullbackUnramified)
    (hFib : FinitePointsUnderCommonPlace) (hHit : PullbackFrobeniusAtHit) : RepresentationPullback := by
  intro h1a h1d hTr p l _ _ hpl F K' _ _ _ _ _ hK th a hin H hHo E _ _ _ _ _ V hVc hVi hVl
  set Gp : Subgroup (HE.GK K') := H.comap th with hGp
  have hGpo : IsOpen (Gp : Set (HE.GK K')) := hin.cont.isOpen_preimage _ hHo
  obtain ⟨M, hMG, hMfd, ka, _, _, _, _, hfun⟩ := hFld p F K' hK Gp hGpo
  obtain ⟨φ, hφ, Φ, hΦc, -, hΦ⟩ := hTr K' M M (RingEquiv.refl M)
  have hφ' : ∀ x : M, φ (algebraMap M (HE.Cl M) x) = x := fun x => hφ x
  let θ : HE.GK M →* H :=
    { toFun := fun σ => ⟨th (Φ σ : HE.GK K'), hMG (Φ σ).2⟩
      map_one' := by ext1; simp
      map_mul' := fun σ τ => by ext1; simp }
  have hθc : Continuous θ :=
    Continuous.subtype_mk (hin.cont.comp (continuous_subtype_val.comp hΦc)) _
  refine ⟨ka, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hfun,
    V.comp θ, ⟨fun i j => (hVc i j).comp hθc, ?_⟩, fun s => s.comap M.val.toRingHom,
    hFib p F K' hK M hMfd, ?_⟩
  · intro w hw σ hσ
    show V (θ σ) = 1
    exact hUnr h1a h1d p l hpl F K' hK th a hin H hHo E V hVc hVi hVl (w.comap φ.symm.toRingHom)
      (Φ σ) (hMG (Φ σ).2) (comap_symm_ne_top φ w hw)
      (inertAt_comap_symm_of_compatible φ σ (Φ σ) (hΦ σ) w hσ)
  · intro r s W hr hrp hh
    obtain ⟨hne, hex, hrel⟩ :=
      hHit hUnr h1a h1d p l hpl F K' hK th a hin H hHo E V hVc hVi hVl M hMG hMfd φ Φ hφ' hΦ r s W hr hrp hh
    refine ⟨hne, hex, fun w' hw' g hg => ?_⟩
    obtain ⟨τ, h, hpos, x, k, k', hx, hk, hk', heq⟩ := hrel w' hw' g hg
    refine ⟨τ, h, hpos, k, k', hk, hk', ?_⟩
    have : θ g = x := Subtype.ext hx.symm
    show V (θ g) ^ k = V h ^ k'
    rw [this]; exact heq

end G
end PadicSections
