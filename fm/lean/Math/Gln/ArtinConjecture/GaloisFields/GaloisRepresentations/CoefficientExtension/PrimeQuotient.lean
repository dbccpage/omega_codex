import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CoefficientExtension.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.B3large
variable {p : ℕ} [Fact p.Prime]

instance valOE (E : Cf p) : ValuationRing (OE E) := by
  rw [ValuationRing.iff_dvd_total]
  refine ⟨fun a b => ?_⟩
  by_cases ha : (a : Ql p) = 0
  · right; rw [show a = 0 from Subtype.ext ha]; exact dvd_zero b
  by_cases hb : (b : Ql p) = 0
  · left; rw [show b = 0 from Subtype.ext hb]; exact dvd_zero a
  rcases le_total ‖(b : Ql p)‖ ‖(a : Ql p)‖ with h | h
  · left; exact LocalLiftingRing.dvd_of_norm ha h
  · right; exact LocalLiftingRing.dvd_of_norm hb h

section gal
variable {E E' : Cf p} [hEE : Fact (E ≤ E')]
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem flat_integers_extension₂ : Module.Flat (OE E) (OE E') := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout]
  rw [eq_bot_iff]
  rintro x ⟨⟨r, hr⟩, h⟩
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  have h1 : LocalLiftingRing.inc hEE.out r * x = 0 := h
  have h2 : LocalLiftingRing.inc hEE.out r ≠ 0 := fun h0 => hr0 (Subtype.ext (congrArg Subtype.val h0 :))
  exact (mul_eq_zero.1 h1).resolve_left h2

theorem nzd (B : CompleteNoetherianLocalAlgebra E) [IsDomain B.R] (c : B.R) (hc : c ≠ 0) :
    algebraMap B.R (TT (E' := E') B) c ∈ nonZeroDivisors (TT (E' := E') B) := by
  have := flat_integers_extension₂ (E := E) (E' := E')
  let f : B.R →ₗ[OE E] B.R := LinearMap.mulRight (OE E) c
  have hf : Function.Injective f := fun a b h => mul_right_cancel₀ hc h
  have hl := Module.Flat.lTensor_preserves_injective_linearMap (M := OE E') f hf
  have e : ∀ t : TT (E' := E') B, t * algebraMap B.R _ c = LinearMap.lTensor (OE E') f t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [add_mul, ha, hb, map_add]
    | tmul o b =>
      show (o ⊗ₜ[OE E] b) * ((1 : OE E') ⊗ₜ c) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.lTensor_tmul]; rfl
  rw [mem_nonZeroDivisors_iff_right]
  intro t ht
  rw [e] at ht
  exact hl (ht.trans (map_zero _).symm)

def sA (σ : RingAut (OE E')) (hσ : ∀ o : OE E, σ (LocalLiftingRing.inc hEE.out o) = LocalLiftingRing.inc hEE.out o) :
    OE E' →ₐ[OE E] OE E' :=
  { σ.toRingHom with commutes' := hσ }

variable {G : Type} [Group G] [Fintype G] (act : G →* RingAut (OE E'))
  (hfix : ∀ g (o : OE E), act g (LocalLiftingRing.inc hEE.out o) = LocalLiftingRing.inc hEE.out o)

def gT (B : CompleteNoetherianLocalAlgebra E) (g : G) : TT (E' := E') B →ₐ[OE E] TT (E' := E') B :=
  Algebra.TensorProduct.map (sA (act g) (hfix g)) (AlgHom.id (OE E) B.R)

theorem tensorGaloisAction_tmul (B : CompleteNoetherianLocalAlgebra E) (g : G) (o : OE E') (b : B.R) :
    gT act hfix B g (o ⊗ₜ b) = act g o ⊗ₜ b := rfl

theorem tensorGaloisAction_mul (B : CompleteNoetherianLocalAlgebra E) (g h : G) (t : TT (E' := E') B) :
    gT act hfix B (g * h) t = gT act hfix B g (gT act hfix B h t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul o b => rw [tensorGaloisAction_tmul, tensorGaloisAction_tmul, tensorGaloisAction_tmul, map_mul]; rfl

theorem tensorGaloisAction_algebraMap (B : CompleteNoetherianLocalAlgebra E) (g : G) (b : B.R) :
    gT act hfix B g (algebraMap B.R (TT (E' := E') B) b) = algebraMap B.R (TT (E' := E') B) b := by
  show gT act hfix B g ((1 : OE E') ⊗ₜ b) = (1 : OE E') ⊗ₜ b
  rw [tensorGaloisAction_tmul, map_one]

theorem tensorPoint_tensorGaloisAction (B : CompleteNoetherianLocalAlgebra E) (x : B.R →ₐ[OE E] OE E) (g : G) (t : TT (E' := E') B) :
    ptT B x (gT act hfix B g t) = act g (ptT B x t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, ← map_add, ← map_add]
  | tmul o b =>
    rw [tensorGaloisAction_tmul, ptT, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    simp only [AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [map_mul, algebraMap_integers_apply, hfix]

variable (hinv : ∀ x : OE E', (∀ g, act g x = x) → ∃ o : OE E, LocalLiftingRing.inc hEE.out o = x)
include hinv hfix

theorem trace_mem (B : CompleteNoetherianLocalAlgebra E) (t : TT (E' := E') B) :
    ∃ c : B.R, ∑ g : G, gT act hfix B g t = algebraMap B.R (TT (E' := E') B) c := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by simp only [map_add, Finset.sum_add_distrib, hc, hd]⟩
  | tmul o b =>
    have hs : ∀ h : G, act h (∑ g : G, act g o) = ∑ g : G, act g o := fun h => by
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => by simp [map_mul]
    obtain ⟨o₀, ho₀⟩ := hinv _ hs
    refine ⟨o₀ • b, ?_⟩
    simp only [tensorGaloisAction_tmul]
    rw [← TensorProduct.sum_tmul, ← ho₀]
    show _ = (1 : OE E') ⊗ₜ (o₀ • b)
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl

omit hinv in
theorem tensorGaloisAction_one (B : CompleteNoetherianLocalAlgebra E) (t : TT (E' := E') B) : gT act hfix B 1 t = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | tmul o b => rw [tensorGaloisAction_tmul, map_one]; rfl

theorem prime_both (B : CompleteNoetherianLocalAlgebra E) [IsDomain B.R] (x₀ x₁ : B.R →ₐ[OE E] OE E) :
    ∃ 𝔭 : Ideal (TT (E' := E') B), 𝔭.IsPrime ∧ 𝔭 ≤ RingHom.ker (ptT B x₀) ∧
      𝔭 ≤ RingHom.ker (ptT B x₁) := by
  have hK₁ : (RingHom.ker (ptT (E' := E') B x₁)).IsPrime := RingHom.ker_isPrime _
  have hK₀ : (RingHom.ker (ptT (E' := E') B x₀)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨𝔭, h𝔭, hle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := RingHom.ker (ptT (E' := E') B x₁)) bot_le
  have hprime : 𝔭.IsPrime := h𝔭.1.1
  have hcomap : ∀ c : B.R, algebraMap B.R (TT (E' := E') B) c ∈ 𝔭 → c = 0 := fun c hc => by
    by_contra h0
    exact Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes h𝔭) hc (nzd B c h0)
  refine ⟨𝔭, hprime, fun b hb => ?_, hle⟩
  let Nb := ∏ g : G, gT act hfix B g b
  have hN𝔭 : Nb ∈ 𝔭 := by
    classical
    show ∏ g : G, gT act hfix B g b ∈ 𝔭
    rw [← Finset.mul_prod_erase Finset.univ (fun g => gT act hfix B g b) (Finset.mem_univ 1)]
    exact Ideal.mul_mem_right _ _ (by rw [tensorGaloisAction_one]; exact hb)
  have hinvN : ∀ h : G, gT act hfix B h Nb = Nb := fun h => by
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g => by simp [tensorGaloisAction_mul]
  obtain ⟨c, hc⟩ := trace_mem act hfix hinv B Nb
  have hsum : ∑ g : G, gT act hfix B g Nb = (Fintype.card G : TT (E' := E') B) * Nb := by
    simp only [hinvN, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc0 : c = 0 := hcomap c (by rw [← hc, hsum]; exact 𝔭.mul_mem_left _ hN𝔭)
  have hcard : (Fintype.card G : TT (E' := E') B) * Nb = 0 := by
    rw [← hsum, hc, hc0, map_zero]
  have hB : (Fintype.card G : B.R) ≠ 0 := fun h0 => by
    have h1 := congrArg (fun z => ((x₀ z : OE E) : Ql p)) h0
    simp only [map_natCast, map_zero] at h1
    exact (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (by exact_mod_cast h1)
  have hnz := nzd (E' := E') B _ hB
  rw [map_natCast] at hnz
  have hN0 : Nb = 0 := (mem_nonZeroDivisors_iff_left.1 hnz) _ hcard
  have hmem : Nb ∈ RingHom.ker (ptT (E' := E') B x₀) := by rw [hN0]; exact zero_mem _
  obtain ⟨g, -, hg⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hK₀)).1 hmem
  rw [RingHom.mem_ker, tensorPoint_tensorGaloisAction act hfix] at hg
  rw [RingHom.mem_ker]
  exact (map_eq_zero_iff _ (act g).injective).1 hg

end gal

section step
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem tensStep {E E' : Cf p} (hE : E ≤ E') (fd : FiniteDimensional ℚ_[p] E)
    (fd' : FiniteDimensional ℚ_[p] E') {G : Type} [Group G] [Fintype G] (act : G →* RingAut (OE E'))
    (hfix : ∀ g (o : OE E), act g (LocalLiftingRing.inc hE o) = LocalLiftingRing.inc hE o)
    (hinv : ∀ x : OE E', (∀ g, act g x = x) → ∃ o : OE E, LocalLiftingRing.inc hE o = x)
    (B : CompleteNoetherianLocalAlgebra E) [IsDomain B.R] (x₀ x₁ : B.R →ₐ[OE E] OE E) :
    ∃ (C : CompleteNoetherianLocalAlgebra E') (φ : B.R →+* C.R) (z₀ z₁ : C.R →ₐ[OE E'] OE E'), IsDomain C.R ∧
      (∀ b ∈ maximalIdeal B.R, φ b ∈ maximalIdeal C.R) ∧ (∀ b, z₀ (φ b) = LocalLiftingRing.inc hE (x₀ b)) ∧
      (∀ b, z₁ (φ b) = LocalLiftingRing.inc hE (x₁ b)) ∧
      ∀ o : OE E, φ (algebraMap _ B.R o) = algebraMap (OE E') C.R (LocalLiftingRing.inc hE o) := by
  haveI : Fact (E ≤ E') := ⟨hE⟩
  obtain ⟨𝔭, h𝔭, h0, h1⟩ := prime_both act hfix hinv B x₀ x₁
  let T := baseChangeCompleteLocal (E' := E') fd fd' B
  haveI : IsLocalRing (TT (E' := E') B) := T.lr
  have hle : 𝔭 ≤ maximalIdeal T.R := le_maximalIdeal h𝔭.ne_top
  let C := LocalLiftingRing.A.quotientCompleteLocal T 𝔭 hle
  refine ⟨C, (Ideal.Quotient.mk 𝔭).comp (algebraMap B.R (TT (E' := E') B)),
    Ideal.Quotient.liftₐ 𝔭 (ptT B x₀) (fun a ha => h0 ha),
    Ideal.Quotient.liftₐ 𝔭 (ptT B x₁) (fun a ha => h1 ha), ?_, ?_, ?_, ?_, ?_⟩
  · show IsDomain (TT (E' := E') B ⧸ 𝔭)
    exact Ideal.Quotient.isDomain 𝔭
  · intro b hb
    have e := LocalLiftingRing.A.quot_max T 𝔭 hle
    exact e ▸ Ideal.mem_map_of_mem (Ideal.Quotient.mk 𝔭) (tens_max fd fd' B b hb)
  · intro b; exact tensorPoint_algebraMap B x₀ b
  · intro b; exact tensorPoint_algebraMap B x₁ b
  · intro o
    show Ideal.Quotient.mk 𝔭 (algebraMap B.R (TT (E' := E') B) (algebraMap _ B.R o)) = _
    rw [tens_alg]; rfl
end step
end ArtinGaloisProofs.B3large
