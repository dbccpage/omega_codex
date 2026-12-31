import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalVectors.Averaging
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SurjectivitySpectrum
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SphericalMultiplicityOne₂
open UnitarySimilitudeShimura

variable {Γ : Type} [Group Γ] {V : Type} [AddCommGroup V] [Module ℂ V]

def T (K : Subgroup Γ) (ρ : Γ →* Module.End ℂ V) (φ : {φ : Γ → ℤ // HFn K φ}) : Module.End ℂ (subgroupFixedVectors K ρ) :=
  (hk K ρ φ.1).restrict fun _ hx => Hk.heckeOperator_mem_fixedVectors₃ φ.2 hx

theorem T_val (K : Subgroup Γ) (ρ : Γ →* Module.End ℂ V) (φ : {φ : Γ → ℤ // HFn K φ}) (x : subgroupFixedVectors K ρ) :
    ((T K ρ φ x : subgroupFixedVectors K ρ) : V) = hk K ρ φ.1 x := rfl

theorem T_comm (K : Subgroup Γ) (ρ : Γ →* Module.End ℂ V)
    (hcomm : ∀ φ ψ : Γ → ℤ, HFn K φ → HFn K ψ → conv K φ ψ = conv K ψ φ) (φ ψ : {φ : Γ → ℤ // HFn K φ}) :
    T K ρ φ * T K ρ ψ = T K ρ ψ * T K ρ φ := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  show hk K ρ φ.1 (hk K ρ ψ.1 x) = hk K ρ ψ.1 (hk K ρ φ.1 x)
  rw [← Hk.heckeOperator_conv φ.2 ψ.2 x.2, ← Hk.heckeOperator_conv ψ.2 φ.2 x.2, hcomm φ.1 ψ.1 φ.2 ψ.2]

theorem simple (K : Subgroup Γ) (ρ : Γ →* Module.End ℂ V) (hfin : ∀ g : Γ, (MulAction.orbit K (g : Γ ⧸ K)).Finite)
    (hirr : ∀ y : V, y ≠ 0 → ∀ z : V, z ∈ Submodule.span ℂ (Set.range fun g => ρ g y))
    (Y : Submodule ℂ (subgroupFixedVectors K ρ)) (hY : ∀ φ, ∀ u ∈ Y, T K ρ φ u ∈ Y) {u : subgroupFixedVectors K ρ} (hu : u ∈ Y) (h0 : u ≠ 0) :
    Y = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx := gen hfin u.2 x.2 (hirr u (fun e => h0 (Subtype.ext e)) x)
  have le : Submodule.span ℂ {w | ∃ φ, HFn K φ ∧ w = hk K ρ φ u} ≤ Y.map (subgroupFixedVectors K ρ).subtype := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨T K ρ ⟨φ, hφ⟩ u, hY _ u hu, rfl⟩
  obtain ⟨w, hw, e⟩ := le hx
  rwa [show x = w from Subtype.ext e.symm]

theorem countable_heckeFunctions (K : Subgroup Γ) [Countable (Γ ⧸ K)] : Countable {φ : Γ → ℤ // HFn K φ} := by
  let f : {φ : Γ → ℤ // HFn K φ} → (Γ ⧸ K →₀ ℤ) := fun φ =>
    Finsupp.ofSupportFinite (fun δ => φ.1 δ.out) φ.2.2
  refine Function.Injective.countable (f := f) fun φ ψ h => Subtype.ext (funext fun γ => ?_)
  have h1 := congrArg (fun F : Γ ⧸ K →₀ ℤ => F (γ : Γ ⧸ K)) h
  have a := Hk.phi_out φ.2 1 γ
  have b := Hk.phi_out ψ.2 1 γ
  simp only [one_mul] at a b
  rw [← a, ← b]
  exact h1

theorem scalar (K : Subgroup Γ) (ρ : Γ →* Module.End ℂ V) (hfin : ∀ g : Γ, (MulAction.orbit K (g : Γ ⧸ K)).Finite)
    (hcnt : Countable (Γ ⧸ K)) (hcomm : ∀ φ ψ : Γ → ℤ, HFn K φ → HFn K ψ → conv K φ ψ = conv K ψ φ)
    (hirr : ∀ y : V, y ≠ 0 → ∀ z : V, z ∈ Submodule.span ℂ (Set.range fun g => ρ g y))
    {y : V} (hy : y ∈ subgroupFixedVectors K ρ) (h0 : y ≠ 0) (φ : {φ : Γ → ℤ // HFn K φ}) : ∃ c : ℂ, T K ρ φ = c • 1 := by
  let e : subgroupFixedVectors K ρ := ⟨y, hy⟩
  have e0 : e ≠ 0 := fun h => h0 (congrArg Subtype.val h)
  have : Nontrivial (subgroupFixedVectors K ρ) := ⟨⟨e, 0, e0⟩⟩
  have kerS : ∀ A : Module.End ℂ (subgroupFixedVectors K ρ), (∀ ψ, A * T K ρ ψ = T K ρ ψ * A) →
      ∀ ψ, ∀ u ∈ LinearMap.ker A, T K ρ ψ u ∈ LinearMap.ker A := by
    intro A hA ψ u hu
    rw [LinearMap.mem_ker] at hu ⊢
    rw [← Module.End.mul_apply, hA ψ, Module.End.mul_apply, hu, map_zero]
  have rngS : ∀ A : Module.End ℂ (subgroupFixedVectors K ρ), (∀ ψ, A * T K ρ ψ = T K ρ ψ * A) →
      ∀ ψ, ∀ u ∈ LinearMap.range A, T K ρ ψ u ∈ LinearMap.range A := by
    rintro A hA ψ _ ⟨v, rfl⟩
    exact ⟨T K ρ ψ v, by rw [← Module.End.mul_apply, hA ψ, Module.End.mul_apply]⟩
  have commT : ∀ ψ, Commute (T K ρ φ) (T K ρ ψ) := fun ψ => T_comm K ρ hcomm φ ψ
  have commC : ∀ c : ℂ, ∀ ψ, (T K ρ φ - c • (1 : Module.End ℂ (subgroupFixedVectors K ρ))) * T K ρ ψ = T K ρ ψ * (T K ρ φ - c • (1 : Module.End ℂ (subgroupFixedVectors K ρ))) := fun c ψ =>
    ((commT ψ).sub_left (Commute.smul_left (Commute.one_left _) c)).eq
  have commP : ∀ (p : Polynomial ℂ) ψ, Polynomial.aeval (T K ρ φ) p * T K ρ ψ =
      T K ρ ψ * Polynomial.aeval (T K ρ φ) p := by
    intro p ψ
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      exact (Commute.mul_left (Algebra.commute_algebraMap_left a _) ((commT ψ).pow_left n)).eq
  by_contra hne
  simp only [not_exists] at hne
  have inj : ∀ c : ℂ, Function.Injective (T K ρ φ - c • (1 : Module.End ℂ (subgroupFixedVectors K ρ))) := by
    intro c
    rw [← LinearMap.ker_eq_bot]
    by_contra hk
    obtain ⟨u, hu, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    have := simple K ρ hfin hirr _ (kerS _ (commC c)) hu u0
    exact hne c (sub_eq_zero.1 (LinearMap.ker_eq_top.1 this))
  have surj : ∀ c : ℂ, Function.Surjective (T K ρ φ - c • (1 : Module.End ℂ (subgroupFixedVectors K ρ))) := by
    intro c
    rw [← LinearMap.range_eq_top]
    refine simple K ρ hfin hirr _ (rngS _ (commC c)) (LinearMap.mem_range_self _ e) ?_
    intro h
    exact e0 (inj c (by rw [h, map_zero]))
  have hV : Module.rank ℂ (subgroupFixedVectors K ρ) ≤ Cardinal.aleph0 := by
    have le : subgroupFixedVectors K ρ ≤ Submodule.span ℂ {w | ∃ φ, HFn K φ ∧ w = hk K ρ φ y} :=
      fun z hz => gen hfin hy hz (hirr y h0 z)
    have hc : Set.Countable {w | ∃ φ, HFn K φ ∧ w = hk K ρ φ y} := by
      have := countable_heckeFunctions K
      refine (Set.countable_range fun φ : {φ : Γ → ℤ // HFn K φ} => hk K ρ φ.1 y).mono ?_
      rintro _ ⟨φ, hφ, rfl⟩
      exact ⟨⟨φ, hφ⟩, rfl⟩
    exact (Submodule.rank_mono le).trans ((rank_span_le _).trans (Cardinal.mk_le_aleph0_iff.2 hc.to_subtype))
  have nil := WhittakerFunctionals.spec_pt hV (T K ρ φ) e (fun p hp => by
    have := simple K ρ hfin hirr _ (kerS _ (commP p)) (LinearMap.mem_ker.2 hp) e0
    exact LinearMap.ker_eq_top.1 this) (fun c _ => surj c)
  obtain ⟨k, hk⟩ := nil
  have i0 : Function.Injective (T K ρ φ) := by
    have := inj 0
    simpa using this
  have ik : Function.Injective (T K ρ φ ^ k) := by
    rw [Module.End.coe_pow]; exact i0.iterate k
  exact e0 (ik (by rw [hk, LinearMap.zero_apply, map_zero]))

theorem core (K : Subgroup Γ) (ρ : Γ →* Module.End ℂ V) (hfin : ∀ g : Γ, (MulAction.orbit K (g : Γ ⧸ K)).Finite)
    (hcnt : Countable (Γ ⧸ K)) (hcomm : ∀ φ ψ : Γ → ℤ, HFn K φ → HFn K ψ → conv K φ ψ = conv K ψ φ)
    (hirr : ∀ y : V, y ≠ 0 → ∀ z : V, z ∈ Submodule.span ℂ (Set.range fun g => ρ g y))
    {y z : V} (hy : y ∈ subgroupFixedVectors K ρ) (hz : z ∈ subgroupFixedVectors K ρ) (h0 : y ≠ 0) : ∃ c : ℂ, z = c • y := by
  have hs := gen hfin hy hz (hirr y h0 z)
  have le : Submodule.span ℂ {u | ∃ φ, HFn K φ ∧ u = hk K ρ φ y} ≤ Submodule.span ℂ {y} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨c, hc⟩ := scalar K ρ hfin hcnt hcomm hirr hy h0 ⟨φ, hφ⟩
    have h1 := congrArg Subtype.val (LinearMap.congr_fun hc ⟨y, hy⟩)
    rw [T_val] at h1
    exact Submodule.mem_span_singleton.2 ⟨c, by rw [h1]; rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (le hs)
  exact ⟨c, hc.symm⟩

end ArtinGaloisProofs.SphericalMultiplicityOne₂
