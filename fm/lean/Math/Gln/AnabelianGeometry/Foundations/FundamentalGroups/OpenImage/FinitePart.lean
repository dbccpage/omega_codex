import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.FinitePartPlace

noncomputable section

namespace PadicSections
namespace G

open ConstantFixingAutomorphisms GaloisOpenImageEqualizerField TameExtensionSeparable TameExtensionInertiaFixed

theorem openImageFinitePart_of_place (hP : LgpL7OFinPlaceStmt) : OpenImageFinitePart := by
  intro hctx p l _ hl hpl F K' _ _ _ _ _ hK th a hin T hT
  obtain ⟨h1a, h1b, h1c, h1d, h3, h4, h5, hC, hN, hH, h0⟩ := hctx
  have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  obtain ⟨w, hw, hwT⟩ := hP p T hT
  set M := MaximalSolvablePrimeToPExtension (F := ZMod p) p (T : Set (HE.Cl (RatFunc (ZMod p)))) with hM
  have hbot : HE.kz (F := ZMod p) p ≤ M := kz_le_of_set _
  have hk : ∀ g ∈ HE.barPart (K := K') p ⊤, ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g c = c :=
    fun g hg => (hin.ker g).mpr hg.2
  let P : IntermediateField (HE.kz (F := ZMod p) p) (HE.Cl (RatFunc (ZMod p))) → Prop := fun L₁ =>
    ∀ x ∈ L₁, x ∈ M ∧ ∀ g ∈ HE.barPart (K := K') p ⊤, th g x = x
  have hbd : ∀ L₁ : IntermediateField (HE.kz (F := ZMod p) p) (HE.Cl (RatFunc (ZMod p))),
      FiniteDimensional (HE.kz (F := ZMod p) p) L₁ → P L₁ →
      Module.finrank (HE.kz (F := ZMod p) p) L₁ ≤ (InertialPairPointsOver p th w).ncard + 1 := by
    intro L₁ hfd hP1
    have hle : HE.kz (F := ZMod p) p ≤ L₁.restrictScalars (RatFunc (ZMod p)) := fun x hx =>
      L₁.algebraMap_mem ⟨x, hx⟩
    have hext : IntermediateField.extendScalars hle = L₁ := IntermediateField.ext fun _ => Iff.rfl
    have hfix : IsGeometricImageFixedExtension p th (L₁.restrictScalars (RatFunc (ZMod p))) := by
      refine ⟨hle, ?_, fun x hx => mSep _ x (hP1 x hx).1, fun g hg x hx => (hP1 x hx).2 g ⟨Subgroup.mem_top _, hg⟩⟩
      rw [IntermediateField.relfinrank_eq_finrank_of_le hle, hext]
      exact Module.finrank_pos
    have hunr : ∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
        W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w →
        ∀ g, HE.InertAt g W → ∀ x ∈ L₁.restrictScalars (RatFunc (ZMod p)), g x = x := by
      intro W hW g hg x hx
      have hWt : W ≠ ⊤ := by
        rintro rfl
        apply hw
        rw [← hW]
        ext y
        simp
      exact mInert _ W hWt (fun t ht => hwT W hW t ht) g
        (fix_constantExtension_of_fix_constants g (TrivialPartnerConstants.inert_const (E := RatFunc (ZMod p)) p g W hg)) hg x (hP1 x hx).1
    have := h5 h3 h4 h1b h1c hC hN hH p l hl hpl F K' hK th a hin _ hfix w hw hunr
    rw [IntermediateField.relfinrank_eq_finrank_of_le hle, hext] at this
    exact this
  have hkzE : ∀ g : {g // g ∈ HE.barPart (K := K') p ⊤}, HE.kz (F := ZMod p) p ≤ eqF (th g.1) 1 :=
    fun g x hx => (mem_eqF _ _ _).mpr (fix_constantExtension_of_fix_constants (th g.1) (hk g.1 g.2) x hx)
  let F0 : IntermediateField (HE.kz (F := ZMod p) p) (HE.Cl (RatFunc (ZMod p))) :=
    IntermediateField.extendScalars hbot ⊓ ⨅ g, IntermediateField.extendScalars (hkzE g)
  have hF0 : ∀ x, x ∈ F0 ↔ x ∈ M ∧ ∀ g ∈ HE.barPart (K := K') p ⊤, th g x = x := by
    intro x
    rw [IntermediateField.mem_inf, ← SetLike.mem_coe (x := x) (p := ⨅ g, _), IntermediateField.coe_iInf,
      Set.mem_iInter]
    refine and_congr Iff.rfl ⟨fun h g hg => (mem_eqF _ _ _).mp (h ⟨g, hg⟩), fun h g => (mem_eqF _ _ _).mpr (h g.1 g.2)⟩
  have hPF : ∀ L₁, L₁ ≤ F0 → P L₁ := fun L₁ h x hx => (hF0 x).mp (h hx)
  classical
  have hbot1 : (∃ L₁ : IntermediateField (HE.kz (F := ZMod p) p) (HE.Cl (RatFunc (ZMod p))),
      FiniteDimensional (HE.kz (F := ZMod p) p) L₁ ∧ L₁ ≤ F0 ∧ Module.finrank (HE.kz (F := ZMod p) p) L₁ = 1) :=
    ⟨⊥, inferInstance, bot_le, IntermediateField.finrank_bot⟩
  obtain ⟨L₁, hfd, hL₁, hN⟩ := Nat.findGreatest_spec (P := fun n => ∃ L₁ : IntermediateField (HE.kz (F := ZMod p) p) (HE.Cl (RatFunc (ZMod p))),
      FiniteDimensional (HE.kz (F := ZMod p) p) L₁ ∧ L₁ ≤ F0 ∧ Module.finrank (HE.kz (F := ZMod p) p) L₁ = n)
    (m := 1) (n := (InertialPairPointsOver p th w).ncard + 1) (by omega) hbot1
  have hmax : ∀ L₂ : IntermediateField (HE.kz (F := ZMod p) p) (HE.Cl (RatFunc (ZMod p))),
      FiniteDimensional (HE.kz (F := ZMod p) p) L₂ → L₂ ≤ F0 →
      Module.finrank (HE.kz (F := ZMod p) p) L₂ ≤ Module.finrank (HE.kz (F := ZMod p) p) L₁ := by
    intro L₂ h2 h2F
    rw [hN]
    exact Nat.le_findGreatest (hbd L₂ h2 (hPF L₂ h2F)) ⟨L₂, h2, h2F, rfl⟩
  have hall : F0 ≤ L₁ := by
    intro x hx
    have hxi : IsIntegral (HE.kz (F := ZMod p) p) x :=
      (Algebra.IsIntegral.isIntegral (R := RatFunc (ZMod p)) x).tower_top
    have : FiniteDimensional (HE.kz (F := ZMod p) p) (IntermediateField.adjoin (HE.kz (F := ZMod p) p) {x}) :=
      IntermediateField.adjoin.finiteDimensional hxi
    have h2F : L₁ ⊔ IntermediateField.adjoin (HE.kz (F := ZMod p) p) {x} ≤ F0 :=
      sup_le hL₁ (IntermediateField.adjoin_simple_le_iff.mpr hx)
    have heq := IntermediateField.eq_of_le_of_finrank_le (le_sup_left (a := L₁)) (hmax _ inferInstance h2F)
    have hx2 : x ∈ L₁ ⊔ IntermediateField.adjoin (HE.kz (F := ZMod p) p) {x} :=
      le_sup_right (a := L₁) (IntermediateField.mem_adjoin_simple_self _ x)
    rw [← heq] at hx2
    exact hx2
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := HE.kz (F := ZMod p) p) (M := L₁)
  let S : Set (HE.Cl (RatFunc (ZMod p))) := Set.range (fun i => (b i : HE.Cl (RatFunc (ZMod p))))
  have hSL : L₁ ≤ IntermediateField.adjoin (HE.kz (F := ZMod p) p) S := by
    intro y hy
    have hmem : (⟨y, hy⟩ : L₁) ∈ Submodule.span (HE.kz (F := ZMod p) p) (Set.range b) := by
      rw [hb]; exact Submodule.mem_top
    have h2 := Submodule.mem_map_of_mem (f := L₁.val.toLinearMap) hmem
    rw [Submodule.map_span, ← Set.range_comp] at h2
    have h3 : Submodule.span (HE.kz (F := ZMod p) p) S ≤
        (IntermediateField.adjoin (HE.kz (F := ZMod p) p) S).toSubalgebra.toSubmodule :=
      Submodule.span_le.mpr (IntermediateField.subset_adjoin _ _)
    exact h3 h2
  refine ⟨IntermediateField.adjoin (RatFunc (ZMod p)) S, ?_, ?_, ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ((hF0 _).mp (hL₁ (b i).2)).1
  · exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  · intro s hs hsL x hxM hxf
    have hx1 : x ∈ IntermediateField.adjoin (HE.kz (F := ZMod p) p) S :=
      hSL (hall ((hF0 x).mpr ⟨hxM, hxf⟩))
    have hkzs : HE.kz (F := ZMod p) p ≤ eqF s 1 := fun y hy => (mem_eqF _ _ _).mpr (fix_constantExtension_of_fix_constants s hs y hy)
    have hle : IntermediateField.adjoin (HE.kz (F := ZMod p) p) S ≤ IntermediateField.extendScalars hkzs := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      exact (mem_eqF _ _ _).mpr (hsL y (IntermediateField.subset_adjoin _ _ hy))
    exact (mem_eqF _ _ _).mp (hle hx1)

end G
end PadicSections
