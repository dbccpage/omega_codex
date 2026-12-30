import Mathlib
set_option autoImplicit false
namespace ArtinGaloisProofs.CompleteRingCompactness

variable {K V : Type} [NormedField K] [AddCommGroup V] [Module K V]

theorem ev_in (U : Module.End K V) (l : K) (R : Submodule K V) (hR : ∀ x ∈ R, U x ∈ R) (y : V) (hyR : y ∈ R)
    (hy : y ∈ U.maxGenEigenspace l) (hy0 : y ≠ 0) : ∃ z ∈ R, z ≠ 0 ∧ U z = l • z := by
  rw [Module.End.mem_maxGenEigenspace] at hy
  set g := U - l • (1 : Module.End K V) with hg
  have hgR : ∀ n, ∀ x ∈ R, (g ^ n) x ∈ R := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [pow_succ', Module.End.mul_apply]
      have := ih x hx
      simp only [hg, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      exact R.sub_mem (hR _ this) (R.smul_mem l this)
  classical
  let k0 := Nat.find hy
  have hk0 : (g ^ k0) y = 0 := Nat.find_spec hy
  have hk0pos : k0 ≠ 0 := by
    intro h
    rw [h, pow_zero, Module.End.one_apply] at hk0
    exact hy0 hk0
  refine ⟨(g ^ (k0 - 1)) y, hgR _ _ hyR, Nat.find_min hy (by omega), ?_⟩
  have : g ((g ^ (k0 - 1)) y) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0pos)]
    exact hk0
  simp only [hg, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at this
  exact sub_eq_zero.mp this

theorem range_ker_fitting_eq_iSup_maxGenEigenspace [IsAlgClosed K] [FiniteDimensional K V] (U E W : Module.End K V) (hE : E * E = E)
    (hUE : U * E = E * U) (hWU : W * U = E)
    (hU1 : ∀ (l : K) (z : V), z ≠ 0 → U z = l • z → ‖l‖ ≤ 1)
    (hW1 : ∀ (l : K) (z : V), z ≠ 0 → W z = l • z → ‖l‖ ≤ 1)
    (hN : ∀ (l : K) (z : V), z ≠ 0 → E z = 0 → U z = l • z → ‖l‖ < 1) :
    LinearMap.range E = (⨆ a : {a : K // ‖a‖ = 1}, U.maxGenEigenspace a.1) ∧
      LinearMap.ker E = ⨆ a : {a : K // ‖a‖ < 1}, U.maxGenEigenspace a.1 := by
  set UP := ⨆ a : {a : K // ‖a‖ = 1}, U.maxGenEigenspace a.1 with hUPdef
  set NP := ⨆ a : {a : K // ‖a‖ < 1}, U.maxGenEigenspace a.1 with hNPdef
  have hEE : ∀ x, E (E x) = E x := fun x => by rw [← Module.End.mul_apply, hE]
  have hUEx : ∀ x, U (E x) = E (U x) := fun x => by rw [← Module.End.mul_apply, hUE, Module.End.mul_apply]
  have hmaps := Module.End.mapsTo_maxGenEigenspace_of_comm (f := U) (g := E) hUE
  have hRinv : ∀ x ∈ LinearMap.range E, U x ∈ LinearMap.range E := by
    rintro _ ⟨w, rfl⟩; exact ⟨U w, (hUEx w).symm⟩
  have hKinv : ∀ x ∈ LinearMap.ker E, U x ∈ LinearMap.ker E := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← hUEx, hx, map_zero]
  have hunit : ∀ (l : K) (z : V), z ∈ LinearMap.range E → z ≠ 0 → U z = l • z → ‖l‖ = 1 := by
    rintro l z ⟨w, rfl⟩ hz hUz
    have hEz : E (E w) = E w := hEE w
    have h1 := hU1 l _ hz hUz
    have hW : l • W (E w) = E w := by
      rw [← map_smul, ← hUz, ← Module.End.mul_apply, hWU, hEz]
    have hl0 : l ≠ 0 := by
      rintro rfl; rw [zero_smul] at hW; exact hz hW.symm
    have hW' : W (E w) = l⁻¹ • E w := by
      calc W (E w) = l⁻¹ • (l • W (E w)) := by rw [smul_smul, inv_mul_cancel₀ hl0, one_smul]
        _ = l⁻¹ • E w := by rw [hW]
    have h2 := hW1 l⁻¹ _ hz hW'
    rw [norm_inv] at h2
    have hpos : 0 < ‖l‖ := norm_pos_iff.mpr hl0
    have : 1 ≤ ‖l‖ := by
      by_contra hlt
      push Not at hlt
      have := one_lt_inv₀ hpos |>.mpr hlt
      linarith
    linarith
  have htop := Module.End.iSup_maxGenEigenspace_eq_top U
  have hR : LinearMap.range E ≤ UP := by
    rintro x ⟨w, rfl⟩
    have hw : w ∈ ⨆ l, U.maxGenEigenspace l := by rw [htop]; trivial
    refine Submodule.iSup_induction (fun l => U.maxGenEigenspace l) (motive := fun y => E y ∈ UP) hw ?_ ?_ ?_
    · intro l y hy
      by_cases h0 : E y = 0
      · rw [h0]; exact UP.zero_mem
      · obtain ⟨z, hzR, hz0, hUz⟩ := ev_in U l _ hRinv (E y) ⟨y, rfl⟩ (hmaps l hy) h0
        have h1 := hunit l z hzR hz0 hUz
        exact (le_iSup (fun a : {a : K // ‖a‖ = 1} => U.maxGenEigenspace a.1) ⟨l, h1⟩) (hmaps l hy)
    · rw [map_zero]; exact UP.zero_mem
    · intro a b ha hb; rw [map_add]; exact UP.add_mem ha hb
  have hK : LinearMap.ker E ≤ NP := by
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hw : x ∈ ⨆ l, U.maxGenEigenspace l := by rw [htop]; trivial
    have := Submodule.iSup_induction (fun l => U.maxGenEigenspace l) (motive := fun y => y - E y ∈ NP) hw
      (fun l y hy => by
        have hm : y - E y ∈ U.maxGenEigenspace l := Submodule.sub_mem _ hy (hmaps l hy)
        by_cases h0 : y - E y = 0
        · rw [h0]; exact NP.zero_mem
        · have hk : y - E y ∈ LinearMap.ker E := by
            rw [LinearMap.mem_ker, map_sub, hEE, sub_self]
          obtain ⟨z, hzK, hz0, hUz⟩ := ev_in U l _ hKinv (y - E y) hk hm h0
          have h1 := hN l z hz0 hzK hUz
          exact (le_iSup (fun a : {a : K // ‖a‖ < 1} => U.maxGenEigenspace a.1) ⟨l, h1⟩) hm)
      (by rw [map_zero, sub_zero]; exact NP.zero_mem)
      (fun a b ha hb => by
        rw [map_add, add_sub_add_comm]; exact NP.add_mem ha hb)
    rwa [hx, sub_zero] at this
  have hdisj : Disjoint UP NP := by
    have h := (Module.End.independent_maxGenEigenspace U).disjoint_biSup_biSup
      (s := {a : K | ‖a‖ = 1}) (t := {a : K | ‖a‖ < 1})
      (Set.disjoint_left.mpr fun a (h1 : ‖a‖ = 1) (h2 : ‖a‖ < 1) => by linarith)
    simpa only [hUPdef, hNPdef, iSup_subtype, Set.mem_ofPred_eq] using h
  refine ⟨le_antisymm hR fun x hx => ?_, le_antisymm hK fun x hx => ?_⟩
  · have h1 : x - E x ∈ NP := hK (by rw [LinearMap.mem_ker, map_sub, hEE, sub_self])
    have h2 : x - E x ∈ UP := UP.sub_mem hx (hR ⟨x, rfl⟩)
    have := Submodule.disjoint_def.mp hdisj _ h2 h1
    rw [sub_eq_zero] at this
    exact ⟨x, this.symm⟩
  · have h1 : E x ∈ UP := hR ⟨x, rfl⟩
    have h2 : x - E x ∈ NP := hK (by rw [LinearMap.mem_ker, map_sub, hEE, sub_self])
    have h3 : E x ∈ NP := by
      have := NP.sub_mem hx h2
      rwa [sub_sub_cancel] at this
    exact Submodule.disjoint_def.mp hdisj _ h1 h3

end ArtinGaloisProofs.CompleteRingCompactness
