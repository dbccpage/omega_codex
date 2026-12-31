import Mathlib
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.c2b
theorem common_ker {T C ι : Type} [CommRing T] [Algebra ℂ T] [AddCommGroup C] [Module T C] [Module ℂ C]
    [IsScalarTower ℂ T C] (x : ι → T) : ∀ (d : ℕ) (K : Submodule ℂ C), Module.finrank ℂ K = d → FiniteDimensional ℂ K →
    (∀ t : T, ∀ v ∈ K, t • v ∈ K) → (∀ p, ∀ v ∈ K, ∃ k : ℕ, x p ^ k • v = 0) → K ≠ ⊥ →
    ∃ v ∈ K, v ≠ 0 ∧ ∀ p, x p • v = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K hd hfd hT hn hK
  by_cases hall : ∀ p, ∀ v ∈ K, x p • v = 0
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    exact ⟨v, hv, hv0, fun p => hall p v hv⟩
  push Not at hall
  obtain ⟨p, v, hv, hpv⟩ := hall
  let K' : Submodule ℂ C :=
    { carrier := {w | w ∈ K ∧ x p • w = 0}
      add_mem' := fun {a b} ha hb => ⟨K.add_mem ha.1 hb.1, by rw [smul_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨K.zero_mem, smul_zero _⟩
      smul_mem' := fun c w hw => ⟨K.smul_mem c hw.1, by rw [smul_comm, hw.2, smul_zero]⟩ }
  have hle : K' ≤ K := fun w hw => hw.1
  have hlt : K' < K := lt_of_le_of_ne hle fun h => hpv (by
    have : v ∈ K' := h ▸ hv
    exact this.2)
  have hfd' : FiniteDimensional ℂ K' := Submodule.finiteDimensional_of_le hle
  have hdlt : Module.finrank ℂ K' < d := hd ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hne : K' ≠ ⊥ := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    obtain ⟨k, hk⟩ := hn p w hw
    have hex : ∃ k : ℕ, x p ^ k • w = 0 := ⟨k, hk⟩
    let k0 := Nat.find hex
    have hk0 : x p ^ k0 • w = 0 := Nat.find_spec hex
    have hk0pos : k0 ≠ 0 := fun h => hw0 (by
      have := hk0; rw [h, pow_zero, one_smul] at this; exact this)
    obtain ⟨j, hj⟩ : ∃ j, k0 = j + 1 := ⟨k0 - 1, by omega⟩
    have hmin : x p ^ j • w ≠ 0 := Nat.find_min hex (by omega)
    intro hbot
    have hmem : x p ^ j • w ∈ K' := ⟨hT _ w hw, by rw [smul_smul, ← pow_succ', ← hj]; exact hk0⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmin hmem
  obtain ⟨u, hu, hu0, hux⟩ := ih _ hdlt K' rfl hfd' (fun t w hw => ⟨hT t w hw.1, by rw [smul_comm, hw.2, smul_zero]⟩)
    (fun q w hw => hn q w hw.1) hne
  exact ⟨u, hle hu, hu0, hux⟩

theorem fill {T C Y ι : Type} [CommRing T] [Algebra ℂ T] [AddCommGroup C] [Module T C] [AddCommGroup Y] [Module ℂ Y]
    (X2 : Submodule T C) (X3 : Submodule ℂ Y) (xp : ι → T) (θ : T → ℂ) (F : Y → C) (pair : C → Y → ℂ)
    (hfin : ∃ (m : ℕ) (v : Fin m → C), ∀ x ∈ X2, ∃ z : Fin m → ℂ, x = ∑ j, algebraMap ℂ T (z j) • v j)
    (hlin : ∀ y ∈ X3, ∀ y' ∈ X3, ∀ s : ℂ, F (s • y + y') = algebraMap ℂ T s • F y + F y')
    (hinj : Set.InjOn F X3) (hmem : ∀ y ∈ X3, F y ∈ X2)
    (hnil : ∀ x ∈ X2, ∀ p, ∃ k : ℕ, xp p ^ k • x = 0)
    (hE : ∀ x, (∀ p, xp p • x = 0) → ∃ y ∈ X3, F y = x)
    (Pl : ∀ z ∈ X2, ∀ z' ∈ X2, ∀ s : ℂ, ∀ y ∈ X3, pair (algebraMap ℂ T s • z + z') y = s * pair z y + pair z' y)
    (Pt : ∀ z ∈ X2, ∀ t, ∀ y ∈ X3, pair (t • z) y = θ t * pair z y)
    (Pc : ∀ z ∈ X2, ∀ y ∈ X3, ∀ y' ∈ X3, ∀ s : ℂ, pair z (s • y + y') = (starRingEnd ℂ) s * pair z y + pair z y')
    (Pp : ∀ y ∈ X3, pair (F y) y = 0 → y = 0) :
    ∀ x ∈ X2, ∃ y ∈ X3, F y = x := by
  intro x hx
  obtain ⟨m, v, hv⟩ := hfin
  letI : Module ℂ C := Module.compHom C (algebraMap ℂ T)
  haveI : IsScalarTower ℂ T C := ⟨fun a b c => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let X2c : Submodule ℂ C := X2.restrictScalars ℂ
  have hleSpanRange : X2c ≤ Submodule.span ℂ (Set.range v) := fun z hz => by
    obtain ⟨a, rfl⟩ := hv z hz
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (a j) (Submodule.subset_span ⟨j, rfl⟩)
  haveI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  haveI : FiniteDimensional ℂ X2c := Submodule.finiteDimensional_of_le hleSpanRange
  have hz0 : F 0 = 0 := by
    have e := hlin 0 X3.zero_mem 0 X3.zero_mem 1
    rw [one_smul, add_zero, map_one, one_smul] at e
    have e2 := congrArg (· - F 0) e
    simpa using e2.symm
  let Lm : X3 →ₗ[ℂ] X2c :=
    { toFun := fun y => ⟨F y, hmem y y.2⟩
      map_add' := fun y y' => Subtype.ext (by
        have e := hlin y y.2 y' y'.2 1
        rw [one_smul, map_one, one_smul] at e
        exact e)
      map_smul' := fun s y => Subtype.ext (by
        have e := hlin y y.2 0 X3.zero_mem s
        rw [add_zero, hz0, add_zero] at e
        exact e) }
  have hLinj : Function.Injective Lm := fun y y' h => Subtype.ext (hinj y.2 y'.2 (congrArg Subtype.val h))
  haveI : FiniteDimensional ℂ X3 := Module.Finite.of_injective Lm hLinj
  have hp0 : ∀ y ∈ X3, pair 0 y = 0 := fun y hy => by
    have e := Pl 0 X2.zero_mem 0 X2.zero_mem (-1) y hy
    rw [smul_zero, add_zero] at e
    linear_combination e
  let K : Submodule ℂ C :=
    { carrier := {z | z ∈ X2 ∧ ∀ y ∈ X3, pair z y = 0}
      add_mem' := fun {a b} ha hb => ⟨X2.add_mem ha.1 hb.1, fun y hy => by
        have e := Pl a ha.1 b hb.1 1 y hy
        rw [map_one, one_smul] at e
        rw [e, ha.2 y hy, hb.2 y hy]; ring⟩
      zero_mem' := ⟨X2.zero_mem, hp0⟩
      smul_mem' := fun s a ha => ⟨X2.smul_mem _ ha.1, fun y hy => by
        have e := Pl a ha.1 0 X2.zero_mem s y hy
        rw [add_zero] at e
        show pair (algebraMap ℂ T s • a) y = 0
        rw [e, ha.2 y hy, hp0 y hy]; ring⟩ }
  have hKle : K ≤ X2c := fun z hz => hz.1
  have hKbot : K = ⊥ := by
    by_contra hne
    obtain ⟨z, hz, hzne, hzx⟩ := common_ker xp _ K rfl (Submodule.finiteDimensional_of_le hKle)
      (fun t z hz => ⟨X2.smul_mem t hz.1, fun y hy => by rw [Pt z hz.1 t y hy, hz.2 y hy, mul_zero]⟩)
      (fun p z hz => hnil z hz.1 p) hne
    obtain ⟨y, hy, hyz⟩ := hE z hzx
    have hy0 := Pp y hy (by rw [hyz]; exact hz.2 y hy)
    subst hy0
    exact hzne (by rw [← hyz, hz0])
  let d := Module.finrank ℂ X3
  let b := Module.finBasis ℂ X3
  have hφ3 : ∀ z ∈ X2, (∀ j, pair z (b j) = 0) → ∀ y ∈ X3, pair z y = 0 := fun z hz hb y hy => by
    have h0 : pair z 0 = 0 := by
      have e := Pc z hz 0 X3.zero_mem 0 X3.zero_mem 1
      rw [one_smul, add_zero, map_one, one_mul] at e
      linear_combination -e
    let f : X3 →ₛₗ[starRingEnd ℂ] ℂ :=
      { toFun := fun y => pair z y
        map_add' := fun y y' => by
          have e := Pc z hz y y.2 y' y'.2 1
          rw [one_smul, map_one, one_mul] at e
          exact e
        map_smul' := fun s y => by
          have e := Pc z hz y y.2 0 X3.zero_mem s
          rw [add_zero, h0, add_zero] at e
          exact e }
    have hf : f = 0 := b.ext fun j => hb j
    exact congrArg (fun g : X3 →ₛₗ[starRingEnd ℂ] ℂ => g ⟨y, hy⟩) hf
  let Ψ : X2c →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun z j => pair z (b j)
      map_add' := fun z z' => funext fun j => by
        have e := Pl z z.2 z' z'.2 1 (b j) (b j).2
        rw [map_one, one_smul, one_mul] at e
        exact e
      map_smul' := fun s z => funext fun j => by
        have e := Pl z z.2 0 X2.zero_mem s (b j) (b j).2
        rw [add_zero, hp0 _ (b j).2, add_zero] at e
        exact e }
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    have hzK : (z : C) ∈ K := ⟨z.2, hφ3 z z.2 (fun j => congrFun hz j)⟩
    rw [hKbot, Submodule.mem_bot] at hzK
    exact (Submodule.mem_bot ℂ).2 (Subtype.ext hzK)
  have h1 : Module.finrank ℂ X2c ≤ d := by
    have := LinearMap.finrank_le_finrank_of_injective hΨ
    simpa using this
  have h2 : LinearMap.range Lm = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hLinj]
    exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hLinj) h1
  obtain ⟨y, hy⟩ : (⟨x, hx⟩ : X2c) ∈ LinearMap.range Lm := h2 ▸ Submodule.mem_top
  exact ⟨y, y.2, congrArg Subtype.val hy⟩
end ArtinGaloisProofs.c2b
