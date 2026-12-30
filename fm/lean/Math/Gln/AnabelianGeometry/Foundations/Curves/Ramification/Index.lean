import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.DecompositionGroupOrder
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.DegreeOnePlace
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.IndexPrimeToP

noncomputable section

namespace PadicSections
namespace G

open B V K

theorem exists_ramificationIndex_over_functionField (hFund : FundamentalIdentityRamification) (hLift : WildInertiaLifting) (p : ℕ) (hp : p.Prime)
    (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (F F' Ω : Type) [Field F] [Field F'] [Field Ω] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F'] [Algebra F' Ω]
    [Algebra F Ω] [IsScalarTower F F' Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
    (hK0 : IsFunField k F)
    (w : ValuationSubring Ω) (V' : HPlace k F') (V : HPlace k F)
    (hw : w.comap (algebraMap F' Ω) = V'.1) (hV : V'.1.comap (algebraMap F F') = V.1) :
    ∃ e : ℕ, LiesOverWithRamificationIndex V' V e ∧ 0 < e ∧
      ((∀ σ : Ω ≃ₐ[F] Ω, (∀ a, σ a ∈ w ↔ a ∈ w) →
          (∀ a ∈ w, w.valuation (σ a - a) < 1) →
          ∀ x : F', σ (algebraMap F' Ω x) = algebraMap F' Ω x) → e = 1) ∧
      ((∀ σ : Ω ≃ₐ[F] Ω, (∀ a, σ a ∈ w ↔ a ∈ w) →
          (∀ a ∈ w, w.valuation (σ a - a) < 1) →
          (∀ a : Ω, a ≠ 0 → w.valuation (σ a * a⁻¹ - 1) < 1) →
          ∀ x : F', σ (algebraMap F' Ω x) = algebraMap F' Ω x) → ¬ p ∣ e) := by
  classical
  obtain ⟨hF', hfundF'⟩ := hFund k (F) F' hK0 inferInstance inferInstance
  obtain ⟨S, eF, hS, heF, -⟩ := hfundF' V
  have hV'S : V' ∈ S := (hS V').2 hV
  obtain ⟨he0, heR⟩ := heF V' hV'S
  set e := eF V' with he_def
  obtain ⟨-, hU0, -, -, -, hdeg0, -⟩ := PadicSections.V.CBaseT_base k (F) hK0
  obtain ⟨-, hUF', -, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F' hF'
  have hwV : w.comap (algebraMap (F) Ω) = V.1 := by
    rw [IsScalarTower.algebraMap_eq (F) F' Ω, ← ValuationSubring.comap_comap, hw]
    exact hV
  obtain ⟨hk1, hO⟩ := const_approx_of_deg_one_place_below w V hwV (hdeg0 V)
  have hresk := exists_const_valuation_sub_lt_one_of_algebraic (k := k) (K0 := F) w hk1 hO
  have hres0 : ∀ a ∈ w, ∃ c : F, w.valuation (a - algebraMap (F) Ω c) < 1 :=
    fun a ha => let ⟨c, hc⟩ := hresk a ha; ⟨algebraMap k (F) c, hc⟩
  have hDI := valuation_apply_sub_lt_one_of_residue_from_base w hres0
  let _ : Algebra k Ω := ((algebraMap (F) Ω).comp (algebraMap k (F))).toAlgebra
  have : IsScalarTower k (F) Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : IsAlgClosure (F) Ω := ⟨inferInstance, inferInstance⟩
  set L := IntermediateField.normalClosure (F) F' Ω with hLdef
  have hsep : Algebra.IsSeparable (F)
      (⨆ f : F' →ₐ[F] Ω, f.fieldRange : IntermediateField (F) Ω) :=
    IntermediateField.isSeparable_iSup (h := fun f => AlgEquiv.Algebra.isSeparable
      (AlgEquiv.ofInjectiveField f))
  have : Algebra.IsSeparable (F) L := hsep
  have : IsGalois (F) L := isGalois_iff.2 ⟨inferInstance, inferInstance⟩
  have : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.tower_top (K := F) L
  have : IsScalarTower k (F) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower k F' L := IsScalarTower.of_algebraMap_eq (fun c => by
    apply Subtype.ext
    change algebraMap (F) Ω (algebraMap k (F) c) =
      algebraMap F' Ω (algebraMap k F' c)
    rw [IsScalarTower.algebraMap_apply k (F) F', ← IsScalarTower.algebraMap_apply (F) F' Ω])
  have : IsGalois F' L := IsGalois.tower_top_of_isGalois (F) F' L
  have : FiniteDimensional F' L := FiniteDimensional.right (F) F' L
  obtain ⟨hL, -⟩ := hFund k (F) L hK0 inferInstance inferInstance
  obtain ⟨-, hUL, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base k L hL
  have hwL_top : w.comap (algebraMap L Ω) ≠ ⊤ := by
    intro htop
    apply V.2.2
    rw [← hwV, IsScalarTower.algebraMap_eq (F) L Ω, ← ValuationSubring.comap_comap, htop]
    ext; simp
  let WL : HPlace k L := ⟨w.comap (algebraMap L Ω), fun c => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      change algebraMap (F) Ω (algebraMap k (F) c) ∈ w
      rw [← ValuationSubring.mem_comap, hwV]; exact V.2.1 c, hwL_top⟩
  have hWLV : PlaceLiesOver₅ WL V := by
    change (w.comap (algebraMap L Ω)).comap (algebraMap (F) L) = V.1
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]; exact hwV
  have hWLV' : PlaceLiesOver₅ WL V' := by
    change (w.comap (algebraMap L Ω)).comap (algebraMap F' L) = V'.1
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]; exact hw
  obtain ⟨eL, heL, -, heLc⟩ := ramificationIndex_eq_card_place_stabilizer (k := k) (F := F) (E := L) (Ω := Ω)
    hFund hK0 w WL rfl V hWLV
  obtain ⟨e', he', -, he'c⟩ := ramificationIndex_eq_card_place_stabilizer (k := k) (F := F') (E := L) (Ω := Ω)
    hFund hF' w WL rfl V' hWLV'
  have hmul := place_ramificationIndex_mul_tower he' heR (hUF' V')
  have heq : eL = e' * e := place_ramificationIndex_unique heL hmul (hU0 V) (hUL WL)
  let D : Subgroup (L ≃ₐ[F] L) :=
    { carrier := {τ | HPlace.push (ConstantPreservingAut₄ τ) WL = WL}
      mul_mem' := by
        intro a b ha hb
        change HPlace.push (ConstantPreservingAut₄ (a * b)) WL = WL
        rw [place_push_algEquiv_mul]
        change HPlace.push (ConstantPreservingAut₄ b) WL = WL at hb
        change HPlace.push (ConstantPreservingAut₄ a) WL = WL at ha
        rw [hb, ha]
      one_mem' := place_push_algEquiv_one WL
      inv_mem' := by
        intro a ha
        change HPlace.push (ConstantPreservingAut₄ a) WL = WL at ha
        change HPlace.push (ConstantPreservingAut₄ a⁻¹) WL = WL
        conv_lhs => rw [← ha]
        rw [← place_push_algEquiv_mul, inv_mul_cancel, place_push_algEquiv_one] }
  let H : Subgroup (L ≃ₐ[F] L) :=
    { carrier := {τ | τ ∈ D ∧ ∀ x : F', τ (algebraMap F' L x) = algebraMap F' L x}
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨D.mul_mem ha hb, fun x => ?_⟩
        rw [AlgEquiv.mul_apply, hb', ha']
      one_mem' := ⟨D.one_mem, fun x => rfl⟩
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨D.inv_mem ha, fun x => ?_⟩
        rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, ha'] }
  have hHD : H ≤ D := fun τ h => h.1
  have hcardD : Nat.card D = eL := by
    rw [heLc, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun τ => by
      rw [Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩))
  have hcardH : Nat.card H = e' := by
    rw [he'c, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr
      { toFun := fun τ => ⟨AlgEquiv.ofRingEquiv (f := (τ : L ≃ₐ[F] L).toRingEquiv) τ.2.2,
          by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have h1 := τ.2.1
            change HPlace.push (ConstantPreservingAut₄ (τ : L ≃ₐ[F] L)) WL = WL at h1
            calc _ = HPlace.push (ConstantPreservingAut₄ (τ : L ≃ₐ[F] L)) WL := Subtype.ext rfl
              _ = WL := h1⟩
        invFun := fun δ => ⟨δ.1.restrictScalars (F), by
          have h1 := (Finset.mem_filter.1 δ.2).2
          refine ⟨?_, fun x => δ.1.commutes x⟩
          change HPlace.push (ConstantPreservingAut₄ (δ.1.restrictScalars (F))) WL = WL
          calc _ = HPlace.push (ConstantPreservingAut₄ δ.1) WL := Subtype.ext rfl
            _ = WL := h1⟩
        left_inv := fun τ => by ext; rfl
        right_inv := fun δ => by ext; rfl }
  have hcard : Nat.card D = Nat.card H * e := by rw [hcardD, hcardH, heq]
  have hkeep : ∀ τ ∈ D, ∀ a : L, ((τ a : L) : Ω) ∈ w ↔ (a : Ω) ∈ w := by
    intro τ hτ a
    change HPlace.push (ConstantPreservingAut₄ τ) WL = WL at hτ
    have h1 := congrArg (fun W : HPlace k L => τ a ∈ W.1) hτ
    simp only [eq_iff_iff] at h1
    change τ.symm (τ a) ∈ WL.1 ↔ τ a ∈ WL.1 at h1
    rw [AlgEquiv.symm_apply_apply] at h1
    exact h1.symm
  have hfix : ∀ τ ∈ D, ∀ σ : Ω ≃ₐ[F] Ω, (∀ y : L, σ y = ((τ y : L) : Ω)) →
      (∀ x : F', σ (algebraMap F' Ω x) = algebraMap F' Ω x) → τ ∈ H := by
    intro τ hτ σ hσL hσF
    refine ⟨hτ, fun x => Subtype.ext ?_⟩
    rw [← hσL]
    exact hσF x
  refine ⟨e, heR, he0, ?_, ?_⟩
  · intro hI
    apply index_eq_one_of_card_eq_mul_of_le D H e hHD hcard
    intro τ hτ
    obtain ⟨σ, hσw, hσL⟩ := exists_algEquiv_stabilizing_extending_normal w L τ (hkeep τ hτ)
    exact hfix τ hτ σ hσL (hI σ hσw (hDI σ hσw))
  · intro hP
    apply not_dvd_index_of_primePow_order_mem p hp D H e hcard
    rintro τ hτ ⟨n, hn⟩
    obtain ⟨σ, hσw, hσI, hσW, hσL⟩ := hLift p hp (F) Ω w hres0 L inferInstance
      inferInstance τ n hn (hkeep τ hτ)
    exact hfix τ hτ σ hσL (hP σ hσw hσI hσW)

end G
end PadicSections
