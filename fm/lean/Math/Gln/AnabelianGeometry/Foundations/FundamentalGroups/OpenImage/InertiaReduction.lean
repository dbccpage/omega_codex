import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ValueComparison.Basic

noncomputable section

namespace PadicSections
namespace G

def FinitelyManyZeros : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : HE.kz (F := ZMod p) p), t ≠ 0 →
    {w : ValuationSubring (HE.kz (F := ZMod p) p) | w.valuation t < 1}.Finite

def ProPrimeInertiaMovesTameExtension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K' : Type) [Field K'] [CharP K' p]
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))), Continuous th →
    (∀ g : HE.GK K', (∀ c ∈ HE.kSet (K := K') p, g c = c) →
      ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g c = c) →
  ∀ (T : Set (HE.Cl (RatFunc (ZMod p)))) (w : ValuationSubring (HE.Cl K')), w ≠ ⊤ →
  ∀ g, HE.InertAt g w → ∀ x ∈ MaximalSolvablePrimeToPExtension (F := ZMod p) p T, th g x ≠ x →
    ∃ (r : ℕ) (ta : HE.GK K'), r.Prime ∧ r ≠ p ∧ HE.IsProLElement r ta ∧ HE.InertAt ta w ∧
      ∃ y ∈ MaximalSolvablePrimeToPExtension (F := ZMod p) p T, th ta y ≠ y

namespace TameExtensionInertiaAction

theorem fix_iSup {K L : Type} [Field K] [Field L] [Algebra K L] {ι : Sort*}
    (E : ι → IntermediateField K L) (σ : L ≃ₐ[K] L) (h : ∀ i, ∀ y ∈ E i, σ y = y) :
    ∀ x ∈ ⨆ i, E i, σ x = x := by
  have hle : (⨆ i, E i) ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    refine iSup_le fun i y hy => ?_
    rw [IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
    have hs : σ ∈ MulAction.stabilizer (L ≃ₐ[K] L) y := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact h i y hy
    have := (MulAction.stabilizer (L ≃ₐ[K] L) y).zpow_mem hs n
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
    exact this
  intro x hx
  exact (IntermediateField.mem_fixedField_iff _ _).mp (hle hx) σ (Subgroup.mem_zpowers σ)

theorem fixes_maximalSolvableTameExtension {F : Type} [Field F] (p : ℕ) (T : Set (HE.Cl (RatFunc F))) (σ : HE.GK (RatFunc F))
    (h : ∀ E : IntermediateField (HE.kz (F := F) p) (HE.Cl (RatFunc F)),
      (∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → (∀ t ∈ T, ¬ w.valuation t < 1) →
        ∀ g : HE.GK (RatFunc F), (∀ x ∈ HE.kz (F := F) p, g x = x) → HE.InertAt g w →
          ∀ x ∈ E, g x = x) → ∀ y ∈ E, σ y = y) :
    ∀ x ∈ MaximalSolvablePrimeToPExtension (F := F) p T, σ x = x := by
  unfold MaximalSolvablePrimeToPExtension
  refine fix_iSup _ σ fun E y hy => ?_
  rw [IntermediateField.mem_restrictScalars] at hy
  exact h E.1 E.2.2.2.2.2 y hy

theorem val_lt_one_iff {L : Type} [Field L] (A : ValuationSubring L) {y : L} (hy : y ≠ 0) :
    A.valuation y < 1 ↔ y⁻¹ ∉ A := by
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < A.valuation y := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).mpr hy
  constructor
  · intro h; exact one_lt_inv₀ h0 |>.mpr h
  · intro h; exact (one_lt_inv₀ h0).mp h

theorem comap_val_lt {K L : Type} [Field K] [Field L] (f : K →+* L) (A : ValuationSubring L)
    (x : K) : (A.comap f).valuation x < 1 ↔ A.valuation (f x) < 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  rw [val_lt_one_iff _ hx, val_lt_one_iff _ ((map_ne_zero f).mpr hx), ValuationSubring.mem_comap,
    map_inv₀]

theorem ne_top_of_inert {C : Type} [Field C] {g : HE.GK C} {W : ValuationSubring (HE.Cl C)}
    (hg : HE.InertAt g W) (h1 : g ≠ 1) : W ≠ ⊤ := by
  rintro rfl
  apply h1
  ext a
  by_contra hne
  have := hg.2 a trivial
  have hne' : g a - a ≠ 0 := sub_ne_zero.mpr (by simpa using hne)
  rw [val_lt_one_iff _ hne'] at this
  exact this trivial

end TameExtensionInertiaAction

namespace TameExtensionInertiaAction

theorem fix_adjoin {K L : Type} [Field K] [Field L] [Algebra K L] (S : Set L) (σ : L ≃ₐ[K] L)
    (h : ∀ y ∈ S, σ y = y) : ∀ x ∈ IntermediateField.adjoin K S, σ x = x := by
  have := fix_iSup (ι := Unit) (fun _ => IntermediateField.adjoin K S) σ
  intro x hx
  by_contra hne
  have hle : IntermediateField.adjoin K S ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
    have hs : σ ∈ MulAction.stabilizer (L ≃ₐ[K] L) y := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact h y hy
    have := (MulAction.stabilizer (L ≃ₐ[K] L) y).zpow_mem hs n
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
    exact this
  exact hne ((IntermediateField.mem_fixedField_iff _ _).mp (hle hx) σ (Subgroup.mem_zpowers σ))

theorem zeros_finite_of_finset (hZ : FinitelyManyZeros) (p : ℕ) [Fact p.Prime] (T : Finset (HE.Cl (RatFunc (ZMod p))))
    (hT : ∀ t ∈ T, t ≠ 0 ∧ t ∈ HE.kz (F := ZMod p) p) :
    (⋃ t : (T : Set (HE.Cl (RatFunc (ZMod p)))),
      {w : ValuationSubring (HE.kz (F := ZMod p) p) |
        w.valuation (⟨t.1, (hT t.1 t.2).2⟩ : HE.kz (F := ZMod p) p) < 1}).Finite := by
  have : Finite (T : Set (HE.Cl (RatFunc (ZMod p)))) := Finset.finite_toSet T
  exact Set.finite_iUnion fun t => hZ p _ fun h => (hT t.1 t.2).1 (Subtype.ext_iff.mp h)

theorem below_eq {p : ℕ} [Fact p.Prime] {K' : Type} [Field K'] (w : ValuationSubring (HE.Cl K')) :
    (w.comap (ConstantFieldCompositum₂ p (K' := K')).val.toRingHom).comap (algebraMap K' (ConstantFieldCompositum₂ p (K' := K'))) =
      HE.below w := by
  ext z
  exact Iff.rfl

theorem comap_mem_of_isInertialPair {p : ℕ} [Fact p.Prime] {K' : Type} [Field K']
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (r : ℕ) (hr : r.Prime) (hrp : r ≠ p)
    (w : ValuationSubring (HE.Cl K')) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (hit : IsInertialPair p th r w W) :
    w.comap (ConstantFieldCompositum₂ p (K' := K')).val.toRingHom ∈
      InertialPairPointsOver p th (W.comap (HE.kz (F := ZMod p) p).val.toRingHom) :=
  ⟨r, w, W, hr, hrp, hit, rfl, rfl⟩

end TameExtensionInertiaAction

theorem openImageInertiaPart_of_finite_zeros (hZ : FinitelyManyZeros) (hR : ProPrimeInertiaMovesTameExtension) : OpenImageInertiaPart := by
  intro hctx p l _ hl hpl F K' _ _ _ _ _ hK th a hin T hT
  obtain ⟨h1a, -, -, -, -, h4, -, -, hN, hH, -⟩ := hctx
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have : CharP (HE.Cl K') p :=
    charP_of_injective_algebraMap (algebraMap K' (HE.Cl K')).injective p
  let Z : Set (ValuationSubring (HE.kz (F := ZMod p) p)) :=
    ⋃ t : (T : Set (HE.Cl (RatFunc (ZMod p)))),
      {w | w.valuation (⟨t.1, (hT t.1 t.2).2⟩ : HE.kz (F := ZMod p) p) < 1}
  have hZf : Z.Finite := TameExtensionInertiaAction.zeros_finite_of_finset hZ p T hT
  let S : Set (ValuationSubring K') := ⋃ w0 ∈ Z,
    (fun V : ValuationSubring (ConstantFieldCompositum₂ p (K' := K')) => V.comap (algebraMap K' (ConstantFieldCompositum₂ p (K' := K')))) ''
      InertialPairPointsOver p th w0
  refine ⟨S, hZf.biUnion fun w0 _ => (h4 hN hH p l hl hpl F K' hK th a hin w0).image _, ?_⟩
  intro w hw hbw g hg x hx
  by_contra hne
  have hgeo : ∀ g' : HE.GK K', (∀ c ∈ HE.kSet (K := K') p, g' c = c) →
      ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g' c = c := fun g' hg' => (hin.ker g').mpr hg'
  obtain ⟨r, ta, hr, hrp, hpro, hta, y, hy, hmov⟩ :=
    hR p K' th hin.cont hgeo (T : Set (HE.Cl (RatFunc (ZMod p)))) w hw g hg x hx hne
  have hne1 : th ta ≠ 1 := fun h => hmov (by simp [h])
  obtain ⟨W, hit, hW⟩ := h1a p l hl hpl F K' hK th a hin r w ta hr hrp hw hpro hta hne1
  have hWtop := TameExtensionInertiaAction.ne_top_of_inert hW hne1
  have hfk : ∀ z ∈ HE.kz (F := ZMod p) p, th ta z = z :=
    TameExtensionInertiaAction.fix_adjoin _ (th ta) (hgeo ta (GeometricInertiaUnitRoots.inertGeo p hta))
  have hT0 : ∃ t ∈ T, W.valuation t < 1 := by
    by_contra hno
    push_neg at hno
    exact hmov (TameExtensionInertiaAction.fixes_maximalSolvableTameExtension p (T : Set (HE.Cl (RatFunc (ZMod p)))) (th ta)
      (fun E hE => hE W hWtop (fun t ht => not_lt.mpr (hno t ht)) (th ta) hfk hW) y hy)
  obtain ⟨t, htT, htv⟩ := hT0
  have hw0 : W.comap (HE.kz (F := ZMod p) p).val.toRingHom ∈ Z :=
    Set.mem_iUnion.mpr ⟨⟨t, htT⟩, (TameExtensionInertiaAction.comap_val_lt _ W _).mpr htv⟩
  apply hbw
  exact Set.mem_biUnion hw0 ⟨_, TameExtensionInertiaAction.comap_mem_of_isInertialPair th r hr hrp w W hit, TameExtensionInertiaAction.below_eq w⟩

end G
end PadicSections
