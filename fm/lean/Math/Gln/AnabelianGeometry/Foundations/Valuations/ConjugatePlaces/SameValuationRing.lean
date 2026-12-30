import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import Gln.AnabelianGeometry.Foundations.PlacesAndClosedSubgroups.PlaceExtensionality
import Gln.AnabelianGeometry.Foundations.PlacesAndClosedSubgroups.PlaceRange

noncomputable section

open Pointwise PadicSections.K.IntegralClosureLeadingCoeff PadicSections.K.S3ValT

namespace PadicSections.G.HR

set_option backward.isDefEq.respectTransparency.types false in
theorem exists_algEquiv_stabilizer_conj_residue_maps (K L Ω : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [Field Ω] (W : ValuationSubring L) (π₁ π₂ : W →+* Ω) [IsLocalHom π₁] [IsLocalHom π₂]
    (hA : ∀ (a : L) (ha : a ∈ W), a ∈ A0 K L W → π₁ ⟨a, ha⟩ = π₂ ⟨a, ha⟩) :
    ∃ g : L ≃ₐ[K] L, (∀ x, x ∈ W ↔ g x ∈ W) ∧
      ∀ (x : L) (h : x ∈ W) (h' : g x ∈ W), π₂ ⟨g x, h'⟩ = π₁ ⟨x, h⟩ := by
  set A := A0 K L W with hAdef
  let _ := act K L W
  let _ : TopologicalSpace (integralClosure A L) := ⊥
  have : DiscreteTopology (integralClosure A L) := ⟨rfl⟩
  have hA1 : A ≤ W.toSubring := inf_le_left
  have hB1 : ∀ b : integralClosure A L, (b : L) ∈ W := fun b => intCl_le A W hA1 b b.2
  have : ContinuousSMul (L ≃ₐ[K] L) (integralClosure A L) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro b
    convert stabilizer_isOpen_of_isIntegral (K := K) (b : L) using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    exact ⟨fun hg => congrArg Subtype.val hg, fun hg => Subtype.ext hg⟩
  have : SMulCommClass (L ≃ₐ[K] L) A (integralClosure A L) := ⟨fun σ a b => by
    apply Subtype.ext
    change σ ((a : L) * b) = (a : L) * σ b
    rw [map_mul, A0_fix K L W σ a a.2]⟩
  have : Algebra.IsInvariant A (integralClosure A L) (L ≃ₐ[K] L) := ⟨fun b hb => by
    have hfix : ∀ σ : L ≃ₐ[K] L, σ (b : L) = b := fun σ => congrArg Subtype.val (hb σ)
    have hbot : (b : L) ∈ (⊥ : IntermediateField K L) :=
      (InfiniteGalois.mem_bot_iff_fixed (b : L)).mpr hfix
    obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp hbot
    have hA' : (b : L) ∈ A := Subring.mem_inf.mpr ⟨hB1 b, ⟨k, hk⟩⟩
    exact ⟨⟨b, hA'⟩, Subtype.ext rfl⟩⟩
  let φ : integralClosure A L →+* W :=
    { toFun := fun b => ⟨b, hB1 b⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let P : Ideal (integralClosure A L) := (IsLocalRing.maximalIdeal W).comap φ
  have hP : ∀ b, b ∈ P ↔ W.valuation (b : L) < 1 := fun b => W.valuation_lt_one_iff (φ b)
  let p : Ideal A := P.under A
  have : P.LiesOver p := ⟨rfl⟩
  have hker : ∀ (π : W →+* Ω) [IsLocalHom π] (b : integralClosure A L),
      π (φ b) = 0 ↔ b ∈ P := by
    intro π _ b
    change _ ↔ φ b ∈ IsLocalRing.maximalIdeal W
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro h hu; exact (hu.map π).ne_zero h
    · intro h; by_contra h'; exact h ((isUnit_iff_ne_zero.mpr h').of_map π)
  let ρ : ∀ (π : W →+* Ω) [IsLocalHom π], integralClosure A L ⧸ P →+* Ω := fun π _ =>
    Ideal.Quotient.lift P (π.comp φ) (fun b hb => (hker π b).mpr hb)
  have hρ : ∀ (π : W →+* Ω) [IsLocalHom π] (b : integralClosure A L),
      ρ π (Ideal.Quotient.mk P b) = π (φ b) := fun _ _ _ => rfl
  have hρinj : ∀ (π : W →+* Ω) [IsLocalHom π], Function.Injective (ρ π) := by
    intro π _
    refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hρ] at hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hker π b).mp hy)
  have hrng : ∀ y : integralClosure A L ⧸ P, ∃ z, ρ π₂ z = ρ π₁ y := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨b', hb', e⟩ := place_range_on_integralClosure K L Ω W π₂ π₁ (fun a ha h => (hA a ha h).symm) b b.2
    exact ⟨Ideal.Quotient.mk P ⟨b', hb'⟩, e.symm⟩
  have hrng' : ∀ z : integralClosure A L ⧸ P, ∃ y, ρ π₁ y = ρ π₂ z := by
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨b', hb', e⟩ := place_range_on_integralClosure K L Ω W π₁ π₂ hA b b.2
    exact ⟨Ideal.Quotient.mk P ⟨b', hb'⟩, e.symm⟩
  choose ψ hψ using hrng
  have hψ2 : ∀ y z, ρ π₂ z = ρ π₁ y → ψ y = z := fun y z h => hρinj π₂ ((hψ y).trans h.symm)
  let ψr : integralClosure A L ⧸ P →+* integralClosure A L ⧸ P :=
    { toFun := ψ
      map_one' := hψ2 1 1 (by rw [map_one, map_one])
      map_mul' := fun y y' => hψ2 _ _ (by rw [map_mul, map_mul, hψ, hψ])
      map_zero' := hψ2 0 0 (by rw [map_zero, map_zero])
      map_add' := fun y y' => hψ2 _ _ (by rw [map_add, map_add, hψ, hψ]) }
  have hψbij : Function.Bijective ψr := by
    refine ⟨fun y y' h => hρinj π₁ ((hψ y).symm.trans ((congrArg (ρ π₂) h).trans (hψ y'))), ?_⟩
    intro z
    obtain ⟨y, hy⟩ := hrng' z
    exact ⟨y, hψ2 y z hy.symm⟩
  have hψA : ∀ a : A ⧸ p, ψr (algebraMap (A ⧸ p) (integralClosure A L ⧸ P) a) =
      algebraMap (A ⧸ p) (integralClosure A L ⧸ P) a := by
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    apply hψ2
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver, hρ, hρ]
    exact (hA (a : L) _ a.2).symm
  let e : (integralClosure A L ⧸ P) ≃ₐ[A ⧸ p] (integralClosure A L ⧸ P) :=
    AlgEquiv.ofBijective { ψr with commutes' := hψA } hψbij
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := L ≃ₐ[K] L) p P e
  have hgB : ∀ b : integralClosure A L, π₂ (φ (g.1 • b)) = π₁ (φ b) := by
    intro b
    have h1 := congrArg (fun f => f (Ideal.Quotient.mk P b)) hg
    simp only [Ideal.Quotient.stabilizerHom_apply] at h1
    have h2 : ρ π₂ (Ideal.Quotient.mk P (g.1 • b)) = ρ π₂ (e (Ideal.Quotient.mk P b)) :=
      congrArg (ρ π₂) h1
    rw [← hρ, ← hρ]
    exact h2.trans (hψ _)
  have hgP : g.1 • P = P := g.2
  let σ : L ≃ₐ[K] L := g.1
  let W₃ := W.comap (σ.toRingEquiv : L →+* L)
  have hW3 : ∀ x, x ∈ W₃ ↔ σ x ∈ W := fun x => ValuationSubring.mem_comap
  have hc : ∀ b ∈ (integralClosure A L).toSubring,
      W.valuation b < 1 ↔ W₃.valuation b < 1 := by
    intro b hb
    let b' : integralClosure A L := ⟨b, hb⟩
    have e1 : W.valuation b < 1 ↔ b' ∈ P := (hP b').symm
    have e2 : b' ∈ P ↔ g.1 • b' ∈ P := by
      have h := (Ideal.smul_mem_pointwise_smul_iff (a := g.1) (S := P) (x := b')).symm
      rwa [hgP] at h
    have e3 : g.1 • b' ∈ P ↔ W.valuation (σ b) < 1 := hP _
    rw [e1, e2, e3, vlt, vlt, hW3, map_inv₀, map_eq_zero_iff _ σ.injective]
  have h23 : ∀ x ∈ W, x ∈ W₃ := eqW K A W W₃ hc (fun k hk => by
    have h1 := (hW3 _).mp hk
    rw [AlgEquiv.commutes] at h1
    exact Subring.mem_inf.mpr ⟨h1, ⟨k, rfl⟩⟩)
  have h32 : ∀ x ∈ W₃, x ∈ W := eqW K A W₃ W (fun b hb => (hc b hb).symm)
    (fun k hk => Subring.mem_inf.mpr ⟨hk, ⟨k, rfl⟩⟩)
  have hWσ : ∀ x, x ∈ W ↔ σ x ∈ W := fun x =>
    ⟨fun h => (hW3 x).mp (h23 x h), fun h => h32 x ((hW3 x).mpr h)⟩
  let τW : W →+* W :=
    { toFun := fun x => ⟨σ x, (hWσ x).mp x.2⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun x y => Subtype.ext (map_mul σ (x : L) y)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun x y => Subtype.ext (map_add σ (x : L) y) }
  have heq : π₂.comp τW = π₁ := place_ext_on_integralClosure K L Ω W (π₂.comp τW) π₁ (fun b hb => hgB ⟨b, hb⟩)
  refine ⟨σ, hWσ, fun x h h' => ?_⟩
  exact congrArg (fun f => f ⟨x, h⟩) heq

end PadicSections.G.HR
