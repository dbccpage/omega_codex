import Mathlib
section
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness
variable {K M : Type} [Group K] [AddCommGroup M] [Module ℂ M] (act : Representation ℂ K M)

def Inv (Y : Submodule ℂ M) : Prop := ∀ k, ∀ x ∈ Y, act k x ∈ Y
def Irr (r : Submodule ℂ M) : Prop := Inv act r ∧ r ≠ ⊥ ∧ ∀ r' ≤ r, Inv act r' → r' = ⊥ ∨ r' = r

theorem exists_irr {Y : Submodule ℂ M} [FiniteDimensional ℂ Y] (hY : Inv act Y) (h0 : Y ≠ ⊥) :
    ∃ r ≤ Y, Irr act r := by
  classical
  have ex : ∃ d, ∃ r ≤ Y, Inv act r ∧ r ≠ ⊥ ∧ Module.finrank ℂ r = d := ⟨_, Y, le_rfl, hY, h0, rfl⟩
  obtain ⟨r, hrY, hr, hr0, hd⟩ := Nat.find_spec ex
  refine ⟨r, hrY, hr, hr0, fun r' hr' hi => ?_⟩
  by_contra hc
  push_neg at hc
  have : FiniteDimensional ℂ r := Submodule.finiteDimensional_of_le hrY
  have lt : Module.finrank ℂ r' < Module.finrank ℂ r := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hr' hc.2)
  exact absurd (Nat.find_min' ex ⟨r', hr'.trans hrY, hi, hc.1, rfl⟩) (by rw [← hd] at *; omega)

theorem schur {r : Submodule ℂ M} [FiniteDimensional ℂ r] (hr : Irr act r) (β : M →ₗ[ℂ] M)
    (hβ : ∀ x ∈ r, β x ∈ r) (hc : ∀ k, ∀ x ∈ r, β (act k x) = act k (β x)) : ∃ b : ℂ, ∀ x ∈ r, β x = b • x := by
  have : Nontrivial r := Submodule.nontrivial_iff_ne_bot.2 hr.2.1
  obtain ⟨b, hb⟩ := Module.End.exists_eigenvalue (β.restrict hβ)
  let E : Submodule ℂ M := { carrier := {x | x ∈ r ∧ β x = b • x}
                             zero_mem' := ⟨r.zero_mem, by simp⟩
                             add_mem' := fun h h' => ⟨r.add_mem h.1 h'.1, by rw [map_add, h.2, h'.2, smul_add]⟩
                             smul_mem' := fun c _ h => ⟨r.smul_mem c h.1, by rw [map_smul, h.2, smul_comm]⟩ }
  have hE : Inv act E := fun k x hx => ⟨hr.1 k x hx.1, by rw [hc k x hx.1, hx.2, map_smul]⟩
  rcases hr.2.2 E (fun x hx => hx.1) hE with h | h
  · exfalso
    obtain ⟨x, hx⟩ := hb.exists_hasEigenvector
    refine hx.2 (Subtype.ext ?_)
    have : (x : M) ∈ E := ⟨x.2, by simpa using congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hx.1)⟩
    rw [h] at this; simpa using this
  · exact ⟨b, fun x hx => by rw [← h] at hx; exact hx.2⟩

theorem normal_fixed_vectors_trivial_or_all {r : Submodule ℂ M} (hr : Irr act r) (N : Subgroup K) [N.Normal] :
    (∀ x ∈ r, (∀ k ∈ N, act k x = x) → x = 0) ∨ ∀ x ∈ r, ∀ k ∈ N, act k x = x := by
  let E : Submodule ℂ M := { carrier := {x | x ∈ r ∧ ∀ k ∈ N, act k x = x}
                             zero_mem' := ⟨r.zero_mem, fun _ _ => map_zero _⟩
                             add_mem' := fun h h' => ⟨r.add_mem h.1 h'.1, fun k hk => by rw [map_add, h.2 k hk, h'.2 k hk]⟩
                             smul_mem' := fun c _ h => ⟨r.smul_mem c h.1, fun k hk => by rw [map_smul, h.2 k hk]⟩ }
  have hE : Inv act E := fun g x hx => ⟨hr.1 g x hx.1, fun k hk => by
    have := hx.2 (g⁻¹ * k * g) (by simpa using Subgroup.Normal.conj_mem inferInstance k hk g⁻¹)
    calc act k (act g x) = act g (act (g⁻¹ * k * g) x) := by
          simp only [map_mul, Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul]; group
      _ = act g x := by rw [this]⟩
  rcases hr.2.2 E (fun x hx => hx.1) hE with h | h
  · left; intro x hx hf
    have : x ∈ E := ⟨hx, hf⟩
    rw [h] at this; simpa using this
  · right; intro x hx
    rw [← h] at hx; exact hx.2
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
section
open MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness
variable {Kt Kw V : Type} [Group Kt] [Group Kw] [TopologicalSpace Kw] [IsTopologicalGroup Kw] [MeasurableSpace Kw]
  [BorelSpace Kw] [SecondCountableTopology Kw] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (act : Representation ℂ Kt V) (emb : Kw →* Kt)

theorem loc_const {Uo : Subgroup Kw} (ho : IsOpen (Uo : Set Kw)) {T : V}
    (hT : ∀ x ∈ Uo, act (emb x) T = T) : Continuous fun x => act (emb x) T := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  have : ∀ᶠ x in 𝓝 x0, act (emb x) T = act (emb x0) T := by
    have h1 : Tendsto (fun x => x0⁻¹ * x) (𝓝 x0) (𝓝 1) := by
      simpa using (continuous_const.mul continuous_id).tendsto x0 (f := fun x : Kw => x0⁻¹ * x)
    filter_upwards [h1 (ho.mem_nhds Uo.one_mem)] with x hx
    have e : x = x0 * (x0⁻¹ * x) := by group
    rw [e, map_mul, map_mul, Module.End.mul_apply, hT _ hx]
  exact (tendsto_const_nhds.congr' (this.mono fun _ h => h.symm))

def shellOperator (ν : Measure Kw) (φ : Kw → ℂ) (T : V) : V := ∫ x, φ x • act (emb x) T ∂ν

variable {act emb}
theorem int_of {ν : Measure Kw} {φ : Kw → ℂ} (hφ : Integrable φ ν) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {g : Kw → W} (hg : Continuous g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) : Integrable (fun x => φ x • g x) ν :=
  (hφ.norm.mul_const C).mono' (hφ.1.smul hg.aestronglyMeasurable) (.of_forall fun x => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))

theorem shellOperator_mem {ν : Measure Kw} {φ : Kw → ℂ} (hφ : Integrable φ ν) (hiso : ∀ k T, ‖act k T‖ = ‖T‖)
    {r : Submodule ℂ V} [FiniteDimensional ℂ r] {Uo : Subgroup Kw}
    (ho : IsOpen (Uo : Set Kw)) (hinv : ∀ x, ∀ T ∈ r, act (emb x) T ∈ r) (hU : ∀ x ∈ Uo, ∀ T ∈ r, act (emb x) T = T)
    {T : V} (hT : T ∈ r) : shellOperator act emb ν φ T ∈ r := by
  have hc : Continuous fun x => (⟨act (emb x) T, hinv x T hT⟩ : r) :=
    (loc_const act emb ho fun x hx => hU x hx T hT).subtype_mk _
  have hi := int_of hφ hc (C := ‖T‖) fun x => by
    show ‖act (emb x) T‖ ≤ ‖T‖; rw [hiso]
  have : shellOperator act emb ν φ T = r.subtypeL (∫ x, φ x • (⟨act (emb x) T, hinv x T hT⟩ : r) ∂ν) := by
    rw [← r.subtypeL.integral_comp_comm hi]; rfl
  rw [this]; exact Submodule.coe_mem _

theorem schur' {r : Submodule ℂ V} [FiniteDimensional ℂ r] (hr : Irr act r) (β : r →ₗ[ℂ] r)
    (hc : ∀ k (x : r), (β ⟨act k x, hr.1 k x x.2⟩ : V) = act k (β x)) : ∃ b : ℂ, ∀ x : r, β x = b • x := by
  have : Nontrivial r := Submodule.nontrivial_iff_ne_bot.2 hr.2.1
  obtain ⟨b, hb⟩ := Module.End.exists_eigenvalue β
  let E : Submodule ℂ V := (Module.End.eigenspace β b).map r.subtype
  have hE : Inv act E := by
    rintro k _ ⟨y, hy, rfl⟩
    refine ⟨⟨act k y, hr.1 k y y.2⟩, Module.End.mem_eigenspace_iff.2 (Subtype.ext ?_), rfl⟩
    rw [hc k y, Module.End.mem_eigenspace_iff.1 hy]; simp
  rcases hr.2.2 E (by rintro _ ⟨y, -, rfl⟩; exact y.2) hE with h | h
  · exfalso
    obtain ⟨x, hx⟩ := hb.exists_hasEigenvector
    have : (x : V) ∈ E := ⟨x, hx.1, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact hx.2 (Subtype.ext this)
  · refine ⟨b, fun x => ?_⟩
    have : (x : V) ∈ E := by rw [h]; exact x.2
    obtain ⟨y, hy, e⟩ := this
    obtain rfl : y = x := Subtype.ext e
    exact Module.End.mem_eigenspace_iff.1 hy

theorem int_conj (ν : Measure Kw) [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (F : Kw → W) (g : Kw) : ∫ x, F (g * x * g⁻¹) ∂ν = ∫ x, F x ∂ν := by
  simp only [mul_assoc]
  rw [integral_mul_right_eq_self (fun y => F (g * y)) g⁻¹, integral_mul_left_eq_self F g]

theorem shellOperator_scalar {ν : Measure Kw} [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {φ : Kw → ℂ}
    (hφ : Integrable φ ν) (hφc : ∀ g x, φ (g * x * g⁻¹) = φ x) (hiso : ∀ k T, ‖act k T‖ = ‖T‖) (c : Kt →* Kw)
    (hgrp : ∀ k x, k * emb x = emb (c k * x * (c k)⁻¹) * k) {r : Submodule ℂ V} [FiniteDimensional ℂ r]
    (hr : Irr act r) {Uo : Subgroup Kw} (ho : IsOpen (Uo : Set Kw)) (hU : ∀ x ∈ Uo, ∀ T ∈ r, act (emb x) T = T) :
    ∃ b : ℂ, ∀ T ∈ r, shellOperator act emb ν φ T = b • T := by
  have hinv : ∀ x, ∀ T ∈ r, act (emb x) T ∈ r := fun x T hT => hr.1 _ T hT
  have hint : ∀ T ∈ r, Integrable (fun x => φ x • act (emb x) T) ν := fun T hT =>
    int_of hφ (loc_const act emb ho fun x hx => hU x hx T hT) (C := ‖T‖) fun x => (hiso _ _).le
  let β : r →ₗ[ℂ] r :=
    { toFun := fun T => ⟨shellOperator act emb ν φ T, shellOperator_mem hφ hiso ho hinv hU T.2⟩
      map_add' := fun T T' => Subtype.ext (by
        show shellOperator act emb ν φ (T + T') = shellOperator act emb ν φ T + shellOperator act emb ν φ T'
        simp only [shellOperator, map_add, smul_add]
        exact integral_add (hint T T.2) (hint T' T'.2))
      map_smul' := fun a T => Subtype.ext (by
        show shellOperator act emb ν φ (a • T) = a • shellOperator act emb ν φ T
        simp only [shellOperator, map_smul, smul_comm (φ _) a]
        exact integral_smul a _) }
  obtain ⟨b, hb⟩ := schur' hr β fun k T => by
    show shellOperator act emb ν φ (act k T) = act k (shellOperator act emb ν φ T)
    let Ak : V →L[ℂ] V := LinearMap.mkContinuous (act k) 1 fun T => by rw [hiso, one_mul]
    have e1 : act k (shellOperator act emb ν φ T) = ∫ x, φ x • act (emb (c k * x * (c k)⁻¹)) (act k T) ∂ν := by
      have := Ak.integral_comp_comm (hint T T.2)
      simp only [Ak, LinearMap.mkContinuous_apply, map_smul] at this
      rw [shellOperator, ← this]
      refine integral_congr_ae (.of_forall fun x => ?_)
      show φ x • act k (act (emb x) T) = _
      rw [← Module.End.mul_apply, ← map_mul, hgrp, map_mul, Module.End.mul_apply]
    rw [e1, shellOperator]
    have := int_conj ν (fun y => φ y • act (emb y) (act k T)) (c k)
    simp only [hφc] at this
    exact this.symm
  exact ⟨b, fun T hT => congrArg Subtype.val (hb ⟨T, hT⟩)⟩
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
