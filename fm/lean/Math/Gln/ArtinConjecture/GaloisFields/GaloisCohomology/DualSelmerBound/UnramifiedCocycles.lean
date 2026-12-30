import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.DualSelmerBound.IteratedDescent
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Sel
noncomputable section
namespace ArtinGaloisProofs.DualModuleBound
open ArtinGaloisProofs.AdjointCocycleLevel (adjointAction_eq_self_of_trivial twistedHom_apply_one gal_mem)

variable {p : ℕ} [Fact p.Prime] (E : Cf p)

theorem card_D (m : ℕ) [Finite (IntegersModPrimePow₃ E m)] : Nat.card (TorsionMatrixDual E m) ≤ Nat.card (TorsionMatrixModule E m) := by
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  haveI : Fintype (TorsionMatrixModule E m) := Fintype.ofFinite _
  have inj : Function.Injective fun f : TorsionMatrixDual E m => (ZMod.stdAddChar (N := p ^ m)).compAddMonoidHom f := by
    intro f f' e
    ext x
    have := congrArg (fun ψ : AddChar (TorsionMatrixModule E m) ℂ => ψ x) e
    exact ZMod.injective_stdAddChar this
  calc Nat.card (TorsionMatrixDual E m) ≤ Nat.card (AddChar (TorsionMatrixModule E m) ℂ) := Nat.card_le_card_of_injective _ inj
    _ = Nat.card (TorsionMatrixModule E m) := by rw [Nat.card_eq_fintype_card, AddChar.card_eq, Nat.card_eq_fintype_card]

def UnramifiedDualCocycles (δ : Qb) (r₀ : Rep p (OE E)) (F : Fld) (j : ℕ) : Set (G → TorsionMatrixDual E j) :=
  {w | Z1d p j (Gal F) (fun g => am E δ r₀ j g) w ∧ IsLocallyConstantOnSubgroup (Gal F) w ∧
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ u ∈ Ine P ⊓ Gal F, w u = 0) ∧ ∀ g, g ∉ Gal F → w g = 0}

theorem finite_Tset {δ s : Qb} {F : Fld} (fd : FiniteDimensional ℚ_[p] E) (r₀ : Rep p (OE E)) (ok : Ok δ s F)
    (hl : IsLift δ s F r₀) {j : ℕ} (hj : 1 ≤ j) [Finite (IntegersModPrimePow₃ E j)] : (UnramifiedDualCocycles E δ r₀ F j).Finite := by
  have hF : FiniteDimensional ℚ F := ok.tr.1
  have hl' := ArtinGaloisProofs.LiftingIterationStep.push_isLift (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ j})) Ideal.Quotient.mk_surjective hl
  obtain ⟨N, hN, hIn2⟩ := ArtinGaloisProofs.B3full.exists_finite_field_gal_subset (m := j) hF (push (Ideal.Quotient.mk _) r₀) (isComplete_integers_mod_pow E fd hj) hl'
    (Set.toFinite _)
  have hk'F : Gal (compositumField δ s F) ≤ Gal F := ArtinGaloisProofs.AdjointCocycleLevel.gal_anti le_sup_left
  have hNF : ∀ g ∈ Gal N, g ∈ Gal F := fun g hg => hk'F (hIn2 g hg).1.1
  have hr := hl'.hom
  have a1 : ∀ x : TorsionMatrixModule E j, am E δ r₀ j 1 x = x := fun x => adjointAction_eq_self_of_trivial (twistedHom_apply_one hr) rfl x
  have vanish : ∀ w ∈ UnramifiedDualCocycles E δ r₀ F j, ∀ g ∈ Gal N, w g = 0 := by
    intro w hw g hg
    obtain ⟨hz1, ⟨N₀, hN₀, hf⟩, hine, -⟩ := hw
    have w1 : ∀ x, w 1 x = 0 := by
      intro x
      have := hz1 1 (Gal F).one_mem 1 (Gal F).one_mem x
      simp only [mul_one, inv_one, ArtinGaloisProofs.FiniteOrderAnnihilation.one_of_fix (Subgroup.one_mem _), one_mul, a1] at this
      simpa using this
    ext x
    refine (hIn2 g hg).2 (fun a => w a x) (fun a b ha hb => ?_) ⟨N₀, hN₀, fun a ha ha1 => ?_⟩
      fun P hP hPp a ha ha1 => ?_
    · have haF := hk'F ha.1
      have hak : a ∈ Gal (kF δ F) := ArtinGaloisProofs.AdjointCocycleLevel.gal_anti (ArtinGaloisProofs.AdjointCocycleLevel.adjoinField_le_compositumField δ s F) ha.1
      have hinv : push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ j})) r₀ a⁻¹ = 1 := by
        rw [ArtinGaloisProofs.LiftOfSeedRepresentation.r_inv hl' hak, ha.2.2, inv_one]
      have hd : a⁻¹ δ = δ := gal_mem (inv_mem hak) (ArtinGaloisProofs.AdjointCocycleLevel.generator_mem_adjoinField δ F)
      have h3 := hz1 a haF b (hk'F hb.1) x
      rw [ArtinGaloisProofs.FiniteOrderAnnihilation.one_of_fix ha.2.1, one_mul] at h3
      change w (a * b) x = w a x + w b x
      rw [h3]
      show w a x + w b (am E δ r₀ j a⁻¹ x) = w a x + w b x
      rw [show am E δ r₀ j a⁻¹ x = x from adjointAction_eq_self_of_trivial hinv hd x]
    · change w a x = 0
      have := hf 1 (Gal F).one_mem a ⟨hk'F ha1.1, ha⟩
      rw [one_mul] at this
      rw [this, w1]
    · change w a x = 0
      rw [hine P hP hPp a ⟨ha, hk'F ha1.1⟩]
      rfl
  have hopen : IsOpen ((Gal N : Subgroup G) : Set G) := ArtinGaloisProofs.B3full.gal_open N hN
  haveI : Finite (G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ hopen
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  haveI : Finite (TorsionMatrixDual E j) := Finite.of_injective (fun f : TorsionMatrixDual E j => (f : TorsionMatrixModule E j → ZMod (p ^ j)))
    DFunLike.coe_injective
  have inj : Function.Injective fun w : UnramifiedDualCocycles E δ r₀ F j => fun c : G ⧸ Gal N => w.1 c.out := by
    rintro ⟨w, hw⟩ ⟨w', hw'⟩ e
    apply Subtype.ext
    funext g
    show w g = w' g
    by_cases hg : g ∈ Gal F
    · obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Gal N) g
      have e1 := congrFun e (g : G ⧸ Gal N)
      simp only at e1
      rw [hh] at e1
      have hgh : g = (g * h) * (h : G)⁻¹ := by group
      have hhF := hNF _ h.2
      have key : ∀ v ∈ UnramifiedDualCocycles E δ r₀ F j, v g = v (g * h) := by
        intro v hv
        have hv0 := vanish v hv _ (inv_mem h.2)
        ext x
        have := hv.1 (g * h) (mul_mem hg hhF) (h : G)⁻¹ (inv_mem hhF) x
        rw [← hgh, hv0] at this
        simpa using this
      rw [key w hw, key w' hw', e1]
    · rw [hw.2.2.2 g hg, hw'.2.2.2 g hg]
  haveI : Finite (UnramifiedDualCocycles E δ r₀ F j) := Finite.of_injective _ inj
  exact Set.toFinite _

end ArtinGaloisProofs.DualModuleBound
