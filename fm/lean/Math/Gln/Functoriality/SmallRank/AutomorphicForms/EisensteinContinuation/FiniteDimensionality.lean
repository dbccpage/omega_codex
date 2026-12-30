import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.GenuineBumpFunction
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.D
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover E4 GlobalWeilRepresentation EisensteinContinuation.C
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}
  {ρ ρ' : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
variable (S0 n) in
def LeviMaximalCompact : Subgroup (NormOneAdelicGL F S0 n) := (AdelicMaximalCompactSubgroup S0 n).comap (adelicSiegelLeviHom.comp (G1 F S0 (Fin n)).subtype)
def InAdmL (l : LeviMeasureData F S0 n) : Prop := ∀ ρ, l.Cusp ρ → ∀ T : Submodule ℂ (LeviMaximalCompact (F := F) S0 n → ℂ),
  FiniteDimensional ℂ T → ∃ W : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ), FiniteDimensional ℂ W ∧
    ∀ φ ∈ ρ, (∀ a, (fun κ : LeviMaximalCompact S0 n => φ (a * κ.1)) ∈ T) → φ ∈ W
theorem KL_mem (κ : LeviMaximalCompact (F := F) S0 n) (k : MetaplecticMaximalCompact C M) : prH C M (mH C M κ.1.1 * k.1) ∈ AdelicMaximalCompactSp S0 n := by
  rw [metaplecticProjection_mul, metaplecticProjection_leviLift]; exact mul_mem_KA κ.2 k.2
def LeviCompactRestriction₂ (k : MetaplecticMaximalCompact C M) : (MetaplecticMaximalCompact C M → ℂ) →ₗ[ℂ] (LeviMaximalCompact (F := F) S0 n → ℂ) := LinearMap.pi fun κ =>
  (γH C M κ.1.1 * ad (rh n) κ.1.1)⁻¹ • LinearMap.proj ⟨_, KL_mem κ k⟩
theorem res_type {w : AdelicMetaplecticGroup C M → ℂ} (g : Gen w) (hN : IsSiegelUnipotentInvariant w) (he : IsFixedByIdempotent f w) (k : MetaplecticMaximalCompact C M) (a : NormOneAdelicGL F S0 n) :
    (fun κ : LeviMaximalCompact S0 n => metaplecticLeviRestriction w k.1 (a * κ.1)) ∈ (𝒯 f).map (LeviCompactRestriction₂ k) := by
  refine ⟨_, Submodule.smul_mem _ (γH C M a.1 * ad (rh n) a.1)⁻¹ (he (mH C M a.1)), funext fun κ => ?_⟩
  have := congrFun (Psi_leviLift_mul g hN κ.1.1 k.1) a.1
  rw [Pi.smul_apply, rightTranslate_apply₂, smul_eq_mul] at this
  rw [res_Psi]
  change (γH C M κ.1.1 * ad (rh n) κ.1.1)⁻¹ * Psi w (mH C M κ.1.1 * k.1) a.1 = Psi w k.1 (a.1 * κ.1.1)
  rw [this, inv_mul_cancel_left₀ (mul_ne_zero (E4.γH_ne _) (ad_ne _ _))]
theorem T_pts {du} (hf : Sec C M ρ du f) : ∃ P : Finset (MetaplecticMaximalCompact C M), ∀ κ ∈ 𝒯 f, (∀ k ∈ P, κ k = 0) → κ = 0 := by
  classical
  obtain ⟨k, τ, c, -, h⟩ := exists_lagrange_interpolation_kType hf
  refine ⟨Finset.univ.biUnion fun j => (c j).support, fun κ hκ h0 => ?_⟩
  rw [h κ hκ]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finsupp.sum, Finset.sum_eq_zero fun x hx => by
    rw [h0 x (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hx⟩), mul_zero], zero_smul]
theorem zero_of_Psi {w : AdelicMetaplecticGroup C M → ℂ} (g : Gen w) (hN : IsSiegelUnipotentInvariant w) (h : ∀ k : MetaplecticMaximalCompact C M, Psi w k.1 = 0) : w = 0 := by
  funext x
  obtain ⟨a, u, hu, k, hk, rfl⟩ := cover_iwasawa_decomposition x
  rw [mul_assoc, apply_leviLift_mul w, Psi_unipotentLift_mul g hN hu, h ⟨k, hk⟩]; simp
theorem fd_false [NeZero n] (hA : InAdmL l) (hρ : l.Cusp ρ') {du} (hf : Sec C M ρ du f) :
    FiniteDimensional ℂ (𝒲 ρ' f false) := by
  have := T_fd hf
  obtain ⟨P, hP⟩ := T_pts hf
  choose W h1 h2 using fun k : P => hA ρ' hρ ((𝒯 f).map (LeviCompactRestriction₂ k.1)) inferInstance
  have : FiniteDimensional ℂ (Submodule.pi Set.univ W) :=
    (Submodule.fg_iff_finiteDimensional _).1 (Submodule.fg_pi fun k => (Submodule.fg_iff_finiteDimensional _).2 (h1 k))
  let Λ : 𝒲 ρ' f false →ₗ[ℂ] (P → NormOneAdelicGL F S0 n → ℂ) :=
    ⟨⟨fun w k => metaplecticLeviRestriction w.1 k.1.1, fun a b => funext fun k => metaplecticLeviRestriction_add _ _ _⟩,
      fun c a => funext fun k => metaplecticLeviRestriction_smul _ _ _⟩
  have res : ∀ w : 𝒲 ρ' f false, ∀ x, metaplecticLeviRestriction w.1 x ∈ ρ' ∧ Psi w.1 x = ex (metaplecticLeviRestriction w.1 x) := fun w x => by
    obtain ⟨φ, hφ, e⟩ := E6.sec_Psi w.2.1 x
    have : metaplecticLeviRestriction w.1 x = φ := by rw [res_Psi]; funext a; exact (congrFun e _).trans (E2.ex_coe _ _)
    rw [this]; exact ⟨hφ, e⟩
  refine FiniteDimensional.of_injective (Λ.codRestrict (Submodule.pi Set.univ W) fun w k _ =>
    h2 k _ (res w _).1 (res_type (GenFn.gen w.2.1.1) w.2.1.2.2.1 w.2.2 k.1)) ?_
  rw [injective_iff_map_eq_zero]
  intro w hw
  refine Subtype.ext (zero_of_Psi (GenFn.gen w.2.1.1) w.2.1.2.2.1 fun k => funext fun a => ?_)
  have := hP _ (w.2.2 (mH C M a)) fun k hk => by
    have h0 : metaplecticLeviRestriction w.1 k.1 = 0 := congrFun (congrArg Subtype.val hw) ⟨k, hk⟩
    rw [onK, apply_leviLift_mul w.1, (res w _).2, h0]; simp [ex]
  rw [E4.Psi, show w.1 (mH C M a * k.1) = 0 from congrFun this k]; simp
theorem W_true (hn : 1 ≤ n) : 𝒲 ρ f true = 𝒲 (E6.starρ ρ) f false :=
  Submodule.ext fun _ => and_congr_left fun _ => E6.sec_star_iff hn
theorem inFd (hA : InAdmL l) : AutomorphicSpaceFiniteDimensional m l ε := by
  intro ρ hρ du f hf S
  have : NeZero n := ⟨by have := S.hn; omega⟩
  have := fd_false hA hρ hf
  have : FiniteDimensional ℂ (𝒲 ρ f true) := W_true (ρ := ρ) (f := f) S.hn ▸ fd_false hA (E6.star_cusp hρ) hf
  exact Submodule.finiteDimensional_sup (𝒲 ρ f false) (𝒲 ρ f true)
end EisensteinContinuation.D
