import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.IdealFiltration
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section M
variable {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) (𝔟 : Ideal S.B.R)

def FiltrationSubmodule₃ : Submodule S.B.R S.𝔞 := Submodule.comap (Submodule.subtype S.𝔞) (FiltrationIdeal₂ S 𝔟 S.m)

abbrev GradedQuotientModule : Type := S.𝔞 ⧸ FiltrationSubmodule₃ S 𝔟

def pk (k : ℕ) : S.𝔞 →ₗ[S.B.R] S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (k + S.m) :=
  (Algebra.linearMap S.B.R (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (k + S.m))).comp
    ((LinearMap.mulLeft S.B.R ((p : S.B.R) ^ k)).comp (Submodule.subtype S.𝔞))

theorem powMulQuotientMap_apply (k : ℕ) (a : S.𝔞) : pk S 𝔟 k a = Ideal.Quotient.mk _ ((p : S.B.R) ^ k * a) := rfl

theorem gradedRelations_le_ker_powMulQuotientMap (k : ℕ) : FiltrationSubmodule₃ S 𝔟 ≤ LinearMap.ker (pk S 𝔟 k) := by
  intro x hx
  rw [LinearMap.mem_ker, powMulQuotientMap_apply, Ideal.Quotient.eq_zero_iff_mem]
  have hx' : (x : S.B.R) ∈ FiltrationIdeal₂ S 𝔟 S.m := hx
  obtain ⟨b, hb, y, hy, e⟩ := Submodule.mem_sup.1 hx'
  rw [← e, mul_add]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hb))
    (Ideal.mem_sup_right (by simpa [add_comm] using pow_mul_mem_powMulIdeal S.𝔞 k S.m y hy))

def io (k : ℕ) : GradedQuotientModule S 𝔟 →ₗ[S.B.R] S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (k + S.m) := (FiltrationSubmodule₃ S 𝔟).liftQ (pk S 𝔟 k) (gradedRelations_le_ker_powMulQuotientMap S 𝔟 k)

theorem gradedEmbedding_mk (k : ℕ) (a : S.𝔞) :
    io S 𝔟 k (Submodule.Quotient.mk a) = Ideal.Quotient.mk _ ((p : S.B.R) ^ k * a) := rfl

theorem gradedEmbedding_mem_transitionKernel (k : ℕ) (x : GradedQuotientModule S 𝔟) : io S 𝔟 k x ∈ TransitionKernel S 𝔟 k (k + S.m) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [gradedEmbedding_mk]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (mem_powMulIdeal_iff.2 ⟨a, a.2, rfl⟩))

theorem gradedEmbedding_injective (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) (k : ℕ) :
    Function.Injective (io S 𝔟 k) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.mem_ker, gradedEmbedding_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  show (a : S.B.R) ∈ FiltrationIdeal₂ S 𝔟 S.m
  obtain ⟨b, hb, y, hy, e⟩ := Submodule.mem_sup.1 hx
  obtain ⟨a', ha', rfl⟩ := mem_powMulIdeal_iff.1 hy
  have h1 : (p : S.B.R) ^ k * ((a : S.B.R) - (p : S.B.R) ^ S.m * a') ∈ 𝔟 := by
    have : (p : S.B.R) ^ k * ((a : S.B.R) - (p : S.B.R) ^ S.m * a') = b := by
      rw [mul_sub, ← e]; ring
    rw [this]; exact hb
  have h2 := tf S 𝔟 hfree h1
  have : (a : S.B.R) = ((a : S.B.R) - (p : S.B.R) ^ S.m * a') + (p : S.B.R) ^ S.m * a' := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mem_sup_left h2) (Ideal.mem_sup_right (mem_powMulIdeal_iff.2 ⟨a', ha', rfl⟩))

theorem exists_gradedEmbedding_eq_of_mem_transitionKernel (k : ℕ) (y : S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (k + S.m)) (hy : y ∈ TransitionKernel S 𝔟 k (k + S.m)) :
    ∃ x, io S 𝔟 k x = y := by
  obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
  obtain ⟨b, hb, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
  obtain ⟨a, ha, rfl⟩ := mem_powMulIdeal_iff.1 hw
  refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, ?_⟩
  rw [gradedEmbedding_mk, map_add, Ideal.Quotient.eq_zero_iff_mem.2 (show b ∈ FiltrationIdeal₂ S 𝔟 (k + S.m) from Ideal.mem_sup_left hb), zero_add]

def ioH (k : ℕ) : GradedQuotientModule S 𝔟 →+ TransitionKernel S 𝔟 k (k + S.m) where
  toFun x := ⟨io S 𝔟 k x, gradedEmbedding_mem_transitionKernel S 𝔟 k x⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def gradedModuleAddEquiv (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) (k : ℕ) : GradedQuotientModule S 𝔟 ≃+ TransitionKernel S 𝔟 k (k + S.m) :=
  AddEquiv.ofBijective (ioH S 𝔟 k)
    ⟨fun x y h => gradedEmbedding_injective S 𝔟 hfree k (congrArg Subtype.val h),
     fun y => (exists_gradedEmbedding_eq_of_mem_transitionKernel S 𝔟 k y.1 y.2).elim fun x hx => ⟨x, Subtype.ext hx⟩⟩

theorem gradedModuleAddEquiv_coe (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) (k : ℕ) (x : GradedQuotientModule S 𝔟) :
    (gradedModuleAddEquiv S 𝔟 hfree k x : S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (k + S.m)) = io S 𝔟 k x := rfl

theorem gradedEmbedding_smul (k : ℕ) (b : S.B.R) (x : GradedQuotientModule S 𝔟) :
    io S 𝔟 k (b • x) = Ideal.Quotient.mk _ b * io S 𝔟 k x := by
  rw [map_smul, Algebra.smul_def]; rfl

theorem factor_gradedEmbedding {j k : ℕ} (h : j ≤ k) (x : GradedQuotientModule S 𝔟) :
    Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.add_le_add_right h S.m)) (io S 𝔟 k x) =
      io S 𝔟 j (((p : S.B.R) ^ (k - j)) • x) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [gradedEmbedding_mk, Ideal.Quotient.factor_mk, ← Submodule.Quotient.mk_smul, gradedEmbedding_mk]
  congr 1
  show (p : S.B.R) ^ k * (a : S.B.R) = (p : S.B.R) ^ j * ((p : S.B.R) ^ (k - j) * a)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

end M
end ArtinGaloisProofs.LiftingIterationStep
