import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.ExteriorInnerProduct

open MeasureTheory ComplexConjugate Arakelov.Hodge
open scoped InnerProductSpace

noncomputable section
namespace GeneralLinearForms.KahlerHodge
namespace Harmonic

def chr (t : ℕ × ℕ) : ℂˣ →* ℂ := Units.coeHom ℂ ^ t.1 * ((starRingEnd ℂ).toMonoidHom.comp (Units.coeHom ℂ)) ^ t.2

theorem chr_apply (t) (z : ℂˣ) : chr t z = z.val ^ t.1 * conj z.val ^ t.2 := by simp [chr]

theorem two_pow {a b : ℕ} (h : (2 : ℂ) ^ a = 2 ^ b) : a = b := Nat.pow_right_injective le_rfl (by exact_mod_cast h)

theorem chr_injective : Function.Injective chr := fun ⟨p, q⟩ ⟨p', q'⟩ h => by
  have e (z : ℂ) (k : z ≠ 0) : z ^ p * conj z ^ q = z ^ p' * conj z ^ q' := by simpa [chr_apply] using DFunLike.congr_fun h (.mk0 z k)
  have a : p + q = p' + q' := two_pow (by simpa [map_ofNat, pow_add] using e 2 two_ne_zero)
  have b : (p - q : ℤ) = p' - q' := eq_of_zpow fun z k => by
    have z0 : z ≠ 0 := by rintro rfl; simp at k
    have := e z z0
    rw [← Complex.inv_eq_conj k] at this
    simpa [zpow_sub₀ z0, div_eq_mul_inv] using this
  ext <;> dsimp only <;> omega

theorem indep {V : Type} [AddCommGroup V] [Module ℂ V] {s : Finset (ℕ × ℕ)} {v : ℕ × ℕ → V} (h : ∀ z : ℂ, z ≠ 0 → ∑ t ∈ s, (z ^ t.1 * conj z ^ t.2) • v t = 0) : ∀ t ∈ s, v t = 0 :=
  fun t ht => (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l =>
    linearIndependent_iff'.1 ((linearIndependent_monoidHom ℂˣ ℂ).comp chr chr_injective) s (fun t => l (v t))
      (funext fun z => by simpa [chr_apply, mul_comm] using congrArg l (h z z.ne_zero)) t ht

theorem abstract {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {D δ : Module.End ℂ V} (adj : ∀ a b, ⟪D a, b⟫_ℂ = ⟪a, δ b⟫_ℂ) (sq : ∀ a, D (D a) = 0) :
    (∀ h, (D * δ + δ * D) h = 0 → D h = 0 ∧ δ h = 0) ∧ (∀ u, δ (D u) = 0 → D u = 0) ∧
    (St_fredholm → Elliptic (fun a b => ⟪a, b⟫_ℂ) (D + δ) → ∀ a, D a = 0 → ∃ h u, D h = 0 ∧ δ h = 0 ∧ a = h + D u) := by
  have adj' (a b) : ⟪δ a, b⟫_ℂ = ⟪a, D b⟫_ℂ := by rw [← inner_conj_symm, ← adj, inner_conj_symm]
  have sq' (a) : δ (δ a) = 0 := ext_inner_left ℂ fun b => by simp [← adj, sq]
  have one (u) (h : δ (D u) = 0) : D u = 0 := by rw [← inner_self_eq_zero (𝕜 := ℂ), adj, h, inner_zero_right]
  have two (u) (h : D (δ u) = 0) : δ u = 0 := by rw [← inner_self_eq_zero (𝕜 := ℂ), adj', h, inner_zero_right]
  refine ⟨fun h e => ?_, one, fun F E a ha => ?_⟩
  · replace e : D (δ h) + δ (D h) = 0 := e
    exact ⟨one _ (two _ (by simpa [sq] using congrArg D e)), two _ (one _ (by simpa [sq'] using congrArg δ e))⟩
  · obtain ⟨h, u, e, rfl⟩ := F V (D + δ) (fun a b => by simp [inner_add_left, inner_add_right, adj, adj', add_comm]) E a
    have p := one h (by simpa [sq'] using congrArg δ e)
    have q := two h (by simpa [sq] using congrArg D e)
    exact ⟨h, u, p, q, by simp [two u (by simpa [p, sq] using ha)]⟩

variable {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {M : Kahler n X} {μ : Measure X}

theorem re_nonneg (a : Ext (E n)) : 0 ≤ (ip a a).re := by rw [ExteriorInnerProduct.exteriorInner_self_eq_sum_norm_sq, Complex.ofReal_re]; positivity

@[reducible] def core (L : M.Local) (O : M.Ops) (W : M.Volume μ) : InnerProductSpace.Core ℂ M.Ω :=
  have := W.finite
  have := W.pos
  have ct (a b) := L.cont (O.innerProductMem a b)
  have int (a b) : Integrable _ μ := (ct a b).integrable_of_hasCompactSupport (.of_compactSpace _)
  { inner := M.inn μ
    conj_inner_symm a b := by simp only [Kahler.inn, ← integral_conj, ExteriorInnerProduct.conj_exteriorInner]
    re_inner_nonneg a := by
      rw [Kahler.inn, ← integral_re (int a a)]
      exact integral_nonneg fun x => re_nonneg _
    add_left a b c := by
      simp only [Kahler.inn]
      rw [← integral_add (int a c) (int b c)]
      simp [← ExteriorInnerProduct.exteriorInnerLinear_apply]
    smul_left a b r := by
      simp only [Kahler.inn]
      rw [← integral_const_mul]
      simp [← ExteriorInnerProduct.exteriorInnerLinear_apply]
    definite a h := by
      have h : M.inn μ a a = 0 := h
      ext x : 2
      refine ExteriorInnerProduct.definite _ ?_
      by_contra ne
      have := (Complex.continuous_re.comp (ct a a)).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := x) (.of_compactSpace _) (fun x => re_nonneg _)
        fun k => ne (by rw [ExteriorInnerProduct.exteriorInner_self_eq_sum_norm_sq]; simpa only [Function.comp, ExteriorInnerProduct.exteriorInner_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.ofReal_eq_zero] using k)
      have e := integral_re (int a a)
      rw [Kahler.inn] at h
      rw [h, map_zero] at e
      exact this.ne' e }
end Harmonic
open Harmonic

theorem s_harmonic : St_harmonic := by
  intro F n X _ _ _ _ _ M _ _ L O μ δ W A E a ha
  obtain ⟨k1, k2, k3⟩ := @abstract M.Ω (core L O W).toNormedAddCommGroup (InnerProductSpace.ofCore (core L O W).toCore) M.D δ A.adj O.sq
  obtain ⟨h, u, p, q, rfl⟩ := k3 F E a ha
  have ty (t : ℕ × ℕ) (b : M.Ω) : M.IsType t.1 t.2 b ↔ ∀ z, O.S z b = (z ^ t.1 * conj z ^ t.2) • b :=
    forall_congr' fun z => by simp [Subtype.ext_iff, funext_iff, O.S_eq]
  let T (t : ℕ × ℕ) : Submodule ℂ M.Ω := ⨅ z : ℂ, LinearMap.eqLocus (O.S z).toLinearMap ((z ^ t.1 * conj z ^ t.2) • .id)
  have hT (t b) : b ∈ T t ↔ ∀ z, O.S z b = (z ^ t.1 * conj z ^ t.2) • b := by simp [T]
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp T h).1 <| (Submodule.span_le.2 <| by
    rintro b ⟨p, q, k⟩
    exact Submodule.mem_iSup_of_mem (p, q) ((hT _ _).2 ((ty (p, q) b).1 k))) (O.types.ge Submodule.mem_top)
  simp only [hT] at hf
  rw [Finsupp.sum] at *
  have har : ∀ t ∈ f.support, (M.D * δ + δ * M.D) (f t) = 0 := indep fun z z0 => by
    have := LinearMap.congr_fun (A.turn z z0).eq (∑ t ∈ f.support, f t)
    rw [Module.End.mul_apply, Module.End.mul_apply, show (M.D * δ + δ * M.D) (∑ t ∈ f.support, f t) = 0 by
      rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, p, q, map_zero, map_zero, add_zero], map_zero] at this
    simpa only [AlgHom.toLinearMap_apply, map_sum, hf, map_smul] using this.symm
  refine ⟨f.support, f, ⟨u, by simp⟩, fun t ht => ⟨(k1 _ (har t ht)).1, (k1 _ (har t ht)).2, (ty t _).2 (hf t), fun r hr => ?_⟩⟩
  have d : O.S 2 (∑ t ∈ f.support, f t + M.D u) = (2 : ℂ) ^ r • (∑ t ∈ f.support, f t + M.D u) := Subtype.ext (funext fun x => (O.S_eq ..).trans (hr x))
  have e : ∑ t ∈ f.support, ((2 : ℂ) ^ (t.1 + t.2) - 2 ^ r) • f t = M.D ((2 : ℂ) ^ r • u - (2 : ℂ) • O.S 2 u) := by
    have tu : O.S 2 (M.D u) = (2 : ℂ) • M.D (O.S 2 u) := by simpa using O.turn 2 u
    simp only [map_add, map_sum, hf, map_ofNat, tu, ← pow_add] at d
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, map_sub, map_smul]
    rw [smul_add] at d
    rw [sub_eq_sub_iff_add_eq_add, d, add_comm]
  rw [k2 _ (by
    rw [← e, map_sum]
    exact Finset.sum_eq_zero fun t ht => by rw [map_smul, (k1 _ (har t ht)).2, smul_zero])] at e
  have := indep (v := fun t => ((2 : ℂ) ^ (t.1 + t.2) - 2 ^ r) • f t) (fun z _ => by
    simpa only [map_sum, map_smul, hf, map_zero, smul_smul, mul_comm] using congrArg (O.S z) e) t ht
  exact two_pow (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right (Finsupp.mem_support_iff.1 ht)))

end GeneralLinearForms.KahlerHodge
