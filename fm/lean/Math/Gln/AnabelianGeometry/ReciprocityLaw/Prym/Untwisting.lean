import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Kolchin
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Monsky
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.PartBasis
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Steps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
open Filter Topology Module PartBasis

namespace Untwist
variable {K : Type} [Field K] {X : Extension K} {O S : Subgroup X.E} {g p f : ℕ} [Fact p.Prime]
  {θ η : X.E → ℂ_[p]} {μ : X.E → ℤ_[p]} {e : X.E}

def action (he : conj e θ = θ) : End ℂ_[p] (part θ) := (conj e).restrict (conj_mem_part he)

@[simp] theorem coe_action (he : conj e θ = θ) (l : part θ) : (action he l).1 = conj e l.1 := rfl

def representation {U : Subgroup X.E} (hU : ∀ e ∈ U, conj e θ = θ) : U →* End ℂ_[p] (part θ) where
  toFun e := action (hU e e.2)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

theorem isOfFinOrder_action {N : Subgroup X.E} (hN : ∀ᶠ e in 𝓝 1, e ∈ N → Fixes θ e) (hmem : e ∈ N)
    (he : conj e θ = θ) : IsOfFinOrder (action he) := by
  obtain ⟨n, hn, h⟩ := frequently_atTop.1 ((mapClusterPt_one_atTop_pow e).frequently hN) 1
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, LinearMap.ext fun l => Subtype.ext ?_⟩
  rw [action, End.pow_restrict]
  simpa using h (N.pow_mem hmem n) l l.2

theorem trace_conj (τ : X.E) (he : conj (τ⁻¹ * e * τ) θ = θ) :
    trace (conj τ θ) e = trace θ (τ⁻¹ * e * τ) := by
  have he' : conj e (conj τ θ) = conj τ θ := by
    conv_rhs => rw [← he]
    ext; simp [mul_assoc]
  have hτ : conj τ⁻¹ (conj τ θ) = θ := by ext; simp [mul_assoc]
  let φ : part θ ≃ₗ[ℂ_[p]] part (conj τ θ) :=
    { (conj τ).restrict fun _ => conj_mem_part_conj τ with
      invFun l := ⟨conj τ⁻¹ l.1, by simpa only [hτ] using conj_mem_part_conj τ⁻¹ l.2⟩
      left_inv _ := by ext; simp [mul_assoc]
      right_inv _ := by ext; simp [mul_assoc] }
  rw [trace_eq he, trace_eq he', ← LinearMap.trace_conj' _ φ]
  congr 1
  ext l x
  exact congrArg l.1 (show e⁻¹ * x * e =
    τ⁻¹⁻¹ * ((τ⁻¹ * e * τ)⁻¹ * (τ⁻¹ * x * τ) * (τ⁻¹ * e * τ)) * τ⁻¹ by group)

theorem exists_restriction (hS : X.IsCover S) (hO : X.IsCover O) (hη : IsCharacter S η)
    {χ : X.E → ℂ_[p]} (hχ : IsCharacter O χ) (hone : ∀ x ∈ O, χ x = 1) :
    ∃ r : part η →ₗ[ℂ_[p]] part (η * χ), Function.Injective r ∧ ∀ l, (r l).1 = l.1 * χ := by
  have hker {x} (hx : (η * χ) x = 1) : η x = 1 ∧ x ∈ O := by
    have := ((hη.mul hχ).mem_of_eq_one hx).2
    exact ⟨by simpa [hone x this] using hx, this⟩
  refine ⟨(LinearMap.mulRight _ χ).restrict fun l hl => ⟨fun x hx => ?_, ⟨?_, fun x hx y hy => ?_⟩,
    fun d x hd => ?_⟩, (injective_iff_map_eq_zero _).2 fun l hl => ?_, fun _ => rfl⟩
  · by_cases h : x ∈ O
    · simp [hl.1 x (by simpa [hone x h] using hx)]
    · simp [hχ.eq_zero h]
  · exact (hl.2.1.continuousOn.mono fun x hx => (hker hx).1).congr fun x hx => by
      simp [hone x (hker hx).2]
  · simp [hone, O.mul_mem, (hker hx).2, (hker hy).2, hl.2.1.map_mul x (hker hx).1 y (hker hy).1]
  · have := (hχ.ne_zero_iff d).1 (right_ne_zero_of_mul hd)
    simp [hl.2.2 d x (left_ne_zero_of_mul hd), hχ.map_conj this, hone d this, ← mul_assoc]
  · ext x
    obtain hx | hx := ne_or_eq (η x) 1
    · exact l.2.1 x hx
    obtain ⟨n, hn, hpow⟩ := hO.exists_pow_mem
    have : l.1 (x ^ n) * χ (x ^ n) = 0 := congrArg (·.1 (x ^ n)) hl
    simpa [l.2.2.1.map_pow (O := hη.ker) hx, hone _ (hpow x (hS.le_Δ (hη.mem_of_eq_one hx))), hn]
      using this

theorem tendsto_conj_apply (hO : X.IsCover O) (hθ : IsCharacter O θ) (l : part θ) {x : X.E}
    (hx : θ x = 1) : Tendsto (fun e => conj e l.1 x) (𝓝 1) (𝓝 (l.1 x)) :=
  (l.2.2.1.continuousOn x hx).tendsto.comp (f := fun e => e⁻¹ * x * e) <| tendsto_nhdsWithin_iff.2
    ⟨Continuous.tendsto' (by fun_prop) _ _ (by simp),
      (hθ.eventually_conj_eq hO).mono fun _ he => (congrFun he x).trans hx⟩

theorem eventually_unipotent (hX : X.HasType g 0) (hg : 1 ≤ g) (hO : X.IsCover O) (hf : ¬ p ∣ f)
    (hpow : ∀ x ∈ O, η x ^ f = 1) (hne : ∃ x ∈ O, η x ≠ 1) {ζ : ℕ → ℂ_[p]}
    (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m)) {θ : ℕ → X.E → ℂ_[p]} (hθ : ∀ m, IsCharacter O (θ m))
    (hval : ∀ m, ∀ x ∈ O, θ m x = η x * ζ m ^ (μ x).appr m) :
    FiniteDimensional ℂ_[p] (part (θ 0)) ∧ ∀ᶠ e in 𝓝 1, ∀ he : ∀ m, conj e (θ m) = θ m,
      (∀ᶠ m in atTop, IsOfFinOrder (action (he m))) → IsNilpotent (action (he 0) - 1) := by
  have hzero (x) (hx : x ∈ O) : θ 0 x = η x := by simp [hval 0 x hx, PadicInt.appr]
  obtain ⟨a, b, h⟩ := exists_presentation hX hg hO
  obtain ⟨s, hs⟩ := exists_generator_ne_one hO h (hθ 0)
    (hne.imp fun x hx => ⟨hx.1, (hzero x hx.1).trans_ne hx.2⟩)
  obtain ⟨Λ, hclosed, hΛ, monsky⟩ := exists_iwasawaAlgebra hf hζ
  replace hΛ (x : O) : (θ · x) ∈ Λ ∧ (θ 0 x ≠ 1 → ∃ F ∈ Λ, ∀ m, F m * (1 - θ m x) = 1) := by
    rw [hzero x x.2]
    simpa only [hval _ x x.2] using hΛ (η x) (μ x) (hpow x x.2)
  obtain ⟨F, hF, hinv⟩ := (hΛ _).2 hs
  choose B hB using fun m => exists_basis hO h (hθ m)
    (sub_ne_zero.1 (right_ne_zero_of_mul_eq_one (hinv m))).symm
  have hloop (m) (i j : Index s) : (B m j).1 (loop a b i) = if i = j then 1 else 0 := by
    simp only [← hB, Basis.repr_self_apply, eq_comm]
  have hnear : ∀ᶠ e in 𝓝 1, ∀ i j : Index s,
      ‖conj e (B 0 j).1 (loop a b i) - (B 0 j).1 (loop a b i)‖ < ‖(p : ℂ_[p])‖ :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (tendsto_conj_apply hO (hθ 0) (B 0 j) (apply_loop (hθ 0) i)).eventually
        (eventually_norm_sub_lt _ (norm_pos_iff.2 (NeZero.ne _)))
  refine ⟨.of_basis (B 0), hnear.mono fun e hnear he horder => ?_⟩
  let A (m) := LinearMap.toMatrixAlgEquiv (B m) (action (he m))
  have hA (m i j) : A m i j = conj e (B m j).1 (loop a b i) :=
    (LinearMap.toMatrixAlgEquiv_apply ..).trans (hB ..)
  rw [← IsNilpotent.map_iff (LinearMap.toMatrixAlgEquiv (B 0)).injective, map_sub, map_one]
  refine monsky _ A (fun i j => ?_)
    (horder.mono fun m => (LinearMap.toMatrixAlgEquiv (B m)).toMonoidHom.isOfFinOrder) fun i j => ?_
  · simp only [hA]
    refine values_mem (P := Λ.toAddSubgroup) (s := s) hO h hθ (fun m => (B m j).2) hclosed
      (fun x _ => Λ.mul_mem (hΛ x).1) (fun v hv => ?_) (fun i => ?_)
      fun m => (congrFun (he m) _).trans (apply_loop (hθ m) i)
    · simpa [Pi.mul_def, ← mul_assoc, hinv] using Λ.mul_mem hF hv
    · simp only [hloop]
      split_ifs
      exacts [Λ.one_mem, Λ.zero_mem]
  · simpa only [Matrix.sub_apply, Matrix.one_apply, hA, hloop] using hnear i j

theorem eventually_trace_eq [FiniteDimensional ℂ_[p] (part η)] {N : Subgroup X.E} (hN : N.Normal)
    (h : ∀ᶠ e in 𝓝 1, ∃ he : conj e η = η, e ∈ N → IsNilpotent (action he - 1)) {τ : X.E}
    (hτ : τ ∈ N) : ∀ᶠ e in 𝓝 1, trace (conj τ η) e = trace η e := by
  obtain ⟨U, hU⟩ := Extension.exists_openNormal_of_eventually h
  choose hU hnil using hU
  filter_upwards [U.mem_nhds_one] with e (he : e ∈ U.toSubgroup)
  have he' := U.isNormal'.conj_mem' e he τ
  have hk : τ⁻¹ * e * τ * e⁻¹ ∈ N := by
    simpa only [mul_assoc] using N.mul_mem (N.inv_mem hτ) (hN.conj_mem τ hτ e)
  have := trace_mul_of_unipotent (representation (U := U.toSubgroup) hU) (hN.subgroupOf _)
    (fun k => hnil k k.2) (k := ⟨_, he'⟩ * ⟨e, he⟩⁻¹) hk ⟨e, he⟩
  rw [inv_mul_cancel_right] at this
  rwa [trace_conj τ (hU _ he'), trace_eq (hU _ he'), trace_eq (hU _ he)]

end Untwist

open Untwist in
theorem untwisting : Untwisting := by
  intro K _ _ X g p f _ S O N μ η _ hg hX hS hO hle hμ hη hf hpow hne hN hkeep hfix τ hτ
  obtain ⟨ζ, hζ, hfix⟩ : ∃ ζ : ℕ → ℂ_[p], (∀ m, IsPrimitiveRoot (ζ m) (p ^ m)) ∧
      ∀ᶠ m in atTop, ∀ᶠ e : X.E in 𝓝 1, e ∈ N → Fixes (η * power O μ m (ζ m)) e := by
    have (m : ℕ) : Nonempty {ζ : ℂ_[p] // IsPrimitiveRoot ζ (p ^ m)} :=
      nonempty_subtype.2 (HasEnoughRootsOfUnity.exists_primitiveRoot _ _)
    obtain ⟨ζ, hζ⟩ := Filter.skolem.1 (hfix.mono fun _ h => Subtype.exists'.1 (bex_def.2 h))
    exact ⟨fun m => ζ m, fun m => (ζ m).2, hζ⟩
  have hχ (m) := hμ.isCharacter_power (hζ m).pow_eq_one
  obtain ⟨_, hunip⟩ := eventually_unipotent (μ := μ) hX (by omega) hO hf (fun x hx => hpow x (hle hx))
    hne hζ (fun m => hη.mul_of_le (hχ m) hle) fun m x hx => congrArg (η x * ·) (power_of_mem hx)
  obtain ⟨r, hinj, hr⟩ := exists_restriction hS hO hη (hχ 0) fun x hx =>
    (power_of_mem hx).trans (pow_zero _)
  have := FiniteDimensional.of_injective r hinj
  refine eventually_trace_eq hN ?_ hτ
  filter_upwards [hunip, hη.eventually_conj_eq hS, hO.eventually_conj_mem_iff] with e hunip he hmem
  refine ⟨he, fun heN => ?_⟩
  have heχ (m) : conj e (power O μ m (ζ m)) = power O μ m (ζ m) := conj_eq_self_iff.2 fun x => by
    by_cases hx : x ∈ O <;> simp [power_of_mem, power_of_notMem, hmem, hx, hkeep e heN x]
  have heθ (m) : conj e (η * power O μ m (ζ m)) = η * power O μ m (ζ m) := by
    rw [Prym.conj_mul, he, heχ]
  obtain ⟨n, hn⟩ := hunip heθ (hfix.mono fun m h => isOfFinOrder_action h heN _)
  have hcomm : (action (heθ 0) - 1) ∘ₗ r = r ∘ₗ (action he - 1) :=
    LinearMap.ext fun l => Subtype.ext (by simp [hr, Prym.conj_mul, heχ])
  refine ⟨n, LinearMap.ext fun l => hinj ?_⟩
  simpa [hn] using (LinearMap.congr_fun (End.commute_pow_left_of_commute hcomm n) l).symm

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
