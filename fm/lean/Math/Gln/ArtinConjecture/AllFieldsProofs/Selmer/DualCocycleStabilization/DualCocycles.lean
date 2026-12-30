import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualCocycleStabilization.FrobeniusDetection
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualCocycleStabilization.ArtinianTorsionModule
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.TateDual
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {D : Setting p}

abbrev DualPowerSeriesCochain (D : Setting p) (n : ℕ) : Type := D.K.G → Mat n (PowerSeries (ZMod p)) →+ ZMod p

def muX : DualPowerSeriesCochain D n →ₗ[ZMod p] DualPowerSeriesCochain D n where
  toFun z := fun g => (z g).comp (DistribSMul.toAddMonoidHom _ (PowerSeries.X : PowerSeries (ZMod p)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem muX_pow_apply (N : ℕ) (z : DualPowerSeriesCochain D n) (g : D.K.G) (M : Mat n (PowerSeries (ZMod p))) :
    ((muX ^ N) z) g M = z g ((PowerSeries.X : PowerSeries (ZMod p)) ^ N • M) := by
  induction N generalizing M with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply]
    show ((muX ^ N) z) g ((PowerSeries.X : PowerSeries (ZMod p)) • M) = _
    rw [ih, smul_smul, ← pow_succ]

structure IsTorsionDualCocycle (y : Arc p n) (S₀ : D.K.Lev) (z : DualPowerSeriesCochain D n) : Prop where
  co : ∀ g h M, z (g * h) M = z g M + z h (y (↑g)⁻¹ * M * y ↑g)
  lc : ∀ M, ∃ V : Set D.K.G, IsOpen V ∧ (1 : D.K.G) ∈ V ∧ ∀ g h, h ∈ V → z (g * h) M = z g M
  sc : ∀ g (a : PowerSeries (ZMod p)), z g (a • 1) = 0
  un : ∀ g ∈ inertiaOff D.K.G S₀.set, z g = 0
  tor : ∃ N, ∀ g M, z g ((PowerSeries.X : PowerSeries (ZMod p)) ^ N • M) = 0

def KillsFrobeniusAtNewPrimes (y : Arc p n) (S₀ S : D.K.Lev) (z : DualPowerSeriesCochain D n) : Prop :=
  ∀ v : TamePrime D.K, v.1 ∈ S.primes → v.1 ∉ S₀.primes → ∀ a : PowerSeries (ZMod p), z (frob v.1) (a • y ↑(frob v.1)) = 0

theorem IsTorsionDualCocycle.add {y : Arc p n} {S₀ : D.K.Lev} {z₁ z₂ : DualPowerSeriesCochain D n} (h₁ : IsTorsionDualCocycle y S₀ z₁) (h₂ : IsTorsionDualCocycle y S₀ z₂) :
    IsTorsionDualCocycle y S₀ (z₁ + z₂) where
  co g h M := by simp only [Pi.add_apply, AddMonoidHom.add_apply, h₁.co, h₂.co]; abel
  lc M := by
    obtain ⟨V₁, o₁, m₁, e₁⟩ := h₁.lc M
    obtain ⟨V₂, o₂, m₂, e₂⟩ := h₂.lc M
    exact ⟨V₁ ∩ V₂, o₁.inter o₂, ⟨m₁, m₂⟩, fun g h hh => by
      simp only [Pi.add_apply, AddMonoidHom.add_apply, e₁ g h hh.1, e₂ g h hh.2]⟩
  sc g a := by simp [h₁.sc, h₂.sc]
  un g hg := by simp [h₁.un g hg, h₂.un g hg]
  tor := by
    obtain ⟨N₁, e₁⟩ := h₁.tor
    obtain ⟨N₂, e₂⟩ := h₂.tor
    refine ⟨N₁ + N₂, fun g M => ?_⟩
    simp only [Pi.add_apply, AddMonoidHom.add_apply]
    rw [pow_add, mul_smul, e₁, zero_add, smul_comm, e₂]

theorem IsTorsionDualCocycle.smul {y : Arc p n} {S₀ : D.K.Lev} {z : DualPowerSeriesCochain D n} (h : IsTorsionDualCocycle y S₀ z) (c : ZMod p) : IsTorsionDualCocycle y S₀ (c • z) where
  co g h' M := by simp only [Pi.smul_apply, AddMonoidHom.smul_apply, h.co, smul_add]
  lc M := by
    obtain ⟨V, o, m, e⟩ := h.lc M
    exact ⟨V, o, m, fun g h' hh => by simp only [Pi.smul_apply, AddMonoidHom.smul_apply, e g h' hh]⟩
  sc g a := by simp [h.sc]
  un g hg := by simp [h.un g hg]
  tor := by
    obtain ⟨N, e⟩ := h.tor
    exact ⟨N, fun g M => by simp [e]⟩

theorem IsTorsionDualCocycle.zero (y : Arc p n) (S₀ : D.K.Lev) : IsTorsionDualCocycle y S₀ (0 : DualPowerSeriesCochain D n) where
  co _ _ _ := by simp
  lc _ := ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ => rfl⟩
  sc _ _ := rfl
  un _ _ := rfl
  tor := ⟨0, fun _ _ => rfl⟩

theorem IsTorsionDualCocycle.mu {y : Arc p n} {S₀ : D.K.Lev} {z : DualPowerSeriesCochain D n} (h : IsTorsionDualCocycle y S₀ z) : IsTorsionDualCocycle y S₀ (muX z) where
  co g h' M := by
    simp only [muX, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply]
    rw [h.co, mul_smul_comm, smul_mul_assoc]
  lc M := h.lc _
  sc g a := by
    simp only [muX, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply]
    rw [smul_smul]; exact h.sc g _
  un g hg := by
    ext M
    simp [muX, h.un g hg]
  tor := by
    obtain ⟨N, e⟩ := h.tor
    refine ⟨N, fun g M => ?_⟩
    simp only [muX, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply]
    rw [smul_comm]; exact e g _

theorem KillsFrobeniusAtNewPrimes.add {y : Arc p n} {S₀ S : D.K.Lev} {z₁ z₂ : DualPowerSeriesCochain D n} (h₁ : KillsFrobeniusAtNewPrimes y S₀ S z₁) (h₂ : KillsFrobeniusAtNewPrimes y S₀ S z₂) :
    KillsFrobeniusAtNewPrimes y S₀ S (z₁ + z₂) := fun v h1 h2 a => by simp [h₁ v h1 h2 a, h₂ v h1 h2 a]

variable (y : Arc p n) (S₀ : D.K.Lev)

def Zmod : Submodule (ZMod p) (DualPowerSeriesCochain D n) where
  carrier := {z | IsTorsionDualCocycle y S₀ z}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := IsTorsionDualCocycle.zero y S₀
  smul_mem' c _ h := h.smul c

def DualCocyclesKillingNewPrimes (S : D.K.Lev) : Submodule (ZMod p) (DualPowerSeriesCochain D n) where
  carrier := {z | IsTorsionDualCocycle y S₀ z ∧ KillsFrobeniusAtNewPrimes y S₀ S z}
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
  zero_mem' := ⟨IsTorsionDualCocycle.zero y S₀, fun _ _ _ _ => rfl⟩
  smul_mem' c _ h := ⟨h.1.smul c, fun v h1 h2 a => by simp [h.2 v h1 h2 a]⟩

theorem levelCocycles_le_Zmod (S : D.K.Lev) : DualCocyclesKillingNewPrimes y S₀ S ≤ Zmod (D := D) y S₀ := fun _ h => h.1

theorem muX_mem_levelCocycles (S : D.K.Lev) : ∀ z ∈ DualCocyclesKillingNewPrimes y S₀ S, muX z ∈ DualCocyclesKillingNewPrimes y S₀ S := fun z h => ⟨h.1.mu, fun v h1 h2 a => by
  simp only [muX, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply]
  rw [smul_smul]; exact h.2 v h1 h2 _⟩

theorem Zmod_mu : ∀ z ∈ Zmod (D := D) y S₀, muX z ∈ Zmod (D := D) y S₀ := fun _ h => IsTorsionDualCocycle.mu h

theorem Zmod_tors : ∀ z ∈ Zmod (D := D) y S₀, ∃ N, (muX ^ N) z = 0 := fun z h => by
  obtain ⟨N, e⟩ := IsTorsionDualCocycle.tor h
  exact ⟨N, funext fun g => AddMonoidHom.ext fun M => by rw [muX_pow_apply, e]; rfl⟩

theorem levelCocycles_antitone {S T : D.K.Lev} (h : S ≤ T) : DualCocyclesKillingNewPrimes y S₀ T ≤ DualCocyclesKillingNewPrimes y S₀ S := fun z hz =>
  ⟨hz.1, fun v h1 h2 a => hz.2 v (by rw [Fld.Lev.mem_primes] at h1 ⊢; exact h h1) h2 a⟩

end ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
