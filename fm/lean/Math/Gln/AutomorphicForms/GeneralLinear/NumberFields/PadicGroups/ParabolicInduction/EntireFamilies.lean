import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.GenericSteps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

namespace ThetaLc
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem entire_of_separating {V : Type} [AddCommGroup V] [Module ℂ V] (F : Submodule ℂ V) [FiniteDimensional ℂ F] {f : E → V} (mem : ∀ s, f s ∈ F)
    (sep : ∀ x ≠ 0, ∃ l : Module.Dual ℂ V, l x ≠ 0 ∧ Differentiable ℂ fun s => l (f s)) (l : Module.Dual ℂ V) : Differentiable ℂ fun s => l (f s) := by
  let D : Submodule ℂ (Module.Dual ℂ F) := ⟨⟨⟨{l | Differentiable ℂ fun s => l ⟨f s, mem s⟩}, fun a b => a.add b⟩, differentiable_const 0⟩, fun c _ a => a.const_smul c⟩
  have z : D.dualCoannihilator = ⊥ := (Submodule.eq_bot_iff _).2 fun x a => by_contra fun c =>
    have ⟨l, i, j⟩ := sep x.1 (by simpa using c); i ((Submodule.mem_dualCoannihilator x).1 a (l ∘ₗ F.subtype) j)
  have : D = ⊤ := by rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D), z, Submodule.dualAnnihilator_bot]
  exact (show l ∘ₗ F.subtype ∈ D from this ▸ trivial)

section
variable {π π' : Adm v n}
def Commutes (C : Set (GLv v n)) (e : π.V ≃ₗ[ℂ] π'.V) : Prop := ∀ κ ∈ C, ∀ x, π'.ρ κ (e x) = e (π.ρ κ x)
theorem Commutes.symm {C} {e : π.V ≃ₗ[ℂ] π'.V} (h : Commutes C e) : Commutes C e.symm := fun κ c x => by
  obtain ⟨x, rfl⟩ := e.surjective x
  simp [h κ c]
theorem Commutes.fixed {D : π.V ≃ₗ[ℂ] π'.V} (h : Commutes (KO v n) D) {e : Level v} {x} (a : x ∈ π.fixed e) : D x ∈ π'.fixed e := fun κ c => (h κ c.1 x).trans (congrArg D (a κ c))
theorem Commutes.trace {D : π.V ≃ₗ[ℂ] π'.V} (c : Commutes (KO v n) D) {e : Level v} {ν} (h : Adm.Keeps e ν) {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ (π.fixed e)) :
    π'.trace h = ∑ i, (b.coord i ∘ₗ π.toFixed e) (D.symm (comb π'.ρ ν (D (b i)))) := by
  let F : π.fixed e ≃ₗ[ℂ] π'.fixed e := .ofLinearMap (D.toLinearMap.restrict fun _ => c.fixed) (D.symm.toLinearMap.restrict fun _ => c.symm.fixed) (by ext; simp) (by ext; simp)
  rw [Adm.trace, LinearMap.trace_eq_matrix_trace ℂ (b.map F), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, LinearMap.toMatrix_apply]
  exact congrArg (b.coord i) (π.toFixed_coe e (F.symm _)).symm
theorem Commutes.trace_eq {D : π.V ≃ₗ[ℂ] π'.V} (c : Commutes Set.univ D) {e : Level v} {ν} (h : Adm.Keeps e ν) : π'.trace h = π.trace h := by
  rw [Commutes.trace (fun κ _ => c κ trivial) h (Module.finBasis ..), Commutes.trace (D := .refl ℂ π.V) (fun _ _ _ => rfl) h (Module.finBasis ..)]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  exact (D.symm_apply_eq).2 (map_comb D.toLinearMap (fun g x => (c g trivial x).symm) ν _).symm

variable {h : m + m' = n} {τ σ : Adm v m} {τ' σ' : Adm v m'} {ℓ : π.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V} {ℓ' : π'.V →ₗ[ℂ] σ.V ⊗[ℂ] σ'.V} {e : τ.V ≃ₗ[ℂ] σ.V} {e' : τ'.V ≃ₗ[ℂ] σ'.V}
theorem levi_tmul (a b x y) : τ.levi τ' a b (x ⊗ₜ y) = sqrtDelta a b • (τ.ρ a x ⊗ₜ τ'.ρ b y) := rfl
theorem levi_mul (a a' b b') : τ.levi τ' (a * a') (b * b') = τ.levi τ' a b * τ.levi τ' a' b' := by
  have e a b : τ.levi τ' a b = sqrtDelta a b • TensorProduct.map (τ.ρ a) (τ'.ρ b) := rfl
  simp only [e, sqrtDelta_mul, map_mul, TensorProduct.map_mul, smul_mul_smul_comm]
theorem levi_congr {C C'} (he : Commutes C e) (he' : Commutes C' e') {a b} (ha : a ∈ C) (hb : b ∈ C') (z) : σ.levi σ' a b (TensorProduct.congr e e' z) = TensorProduct.congr e e' (τ.levi τ' a b z) := by
  induction z with
  | tmul x y => simp [levi_tmul, he a ha, he' b hb]
  | add x y hx hy => simp [hx, hy]
theorem left (A : π.Induced h τ τ' ℓ) {y a b} (B : Blocks h y a b) (g x) : ℓ (π.ρ (y * g) x) = τ.levi τ' a b (ℓ (π.ρ g x)) := (A.mapsTo (Set.mem_univ x)).1 y a b g B
theorem induced_ext_maximalCompact (A : π.Induced h τ τ' ℓ) {x x'} (c : ∀ κ ∈ KO v n, ℓ (π.ρ κ x) = ℓ (π.ρ κ x')) : x = x' := A.injOn trivial trivial <| funext fun g => by
  obtain ⟨y, a, b, B, κ, k, rfl⟩ := iwasawa_blocks h g
  simp only [left A B, c κ k]
theorem exists_vector (A : π.Induced h τ τ' ℓ) (A' : π'.Induced h σ σ' ℓ') (he : Commutes (KO v m) e) (he' : Commutes (KO v m') e') (x) :
    ∃ x', ∀ κ ∈ KO v n, ℓ' (π'.ρ κ x') = TensorProduct.congr e e' (ℓ (π.ρ κ x)) := by
  obtain ⟨-, d, f⟩ := A.mapsTo (Set.mem_univ x)
  choose y a b B κ k E using iwasawa_blocks (v := v) h
  let F (g : GLv v n) := σ.levi σ' (a g) (b g) (TensorProduct.congr e e' (ℓ (π.ρ (κ g) x)))
  have u {y' a' b' κ'} (B' : Blocks h y' a' b') (k' : κ' ∈ KO v n) : F (y' * κ') = σ.levi σ' a' b' (TensorProduct.congr e e' (ℓ (π.ρ κ' x))) := by
    have z := B'.inv.mul (B (y' * κ'))
    have w : κ' = y'⁻¹ * y (y' * κ') * κ (y' * κ') := by rw [mul_assoc, ← E, inv_mul_cancel_left]
    have o := z.blocks_mem_maximalCompact (by rw [eq_mul_inv_of_mul_eq w.symm]; exact mul_mem k' (inv_mem (k _)))
    have := left A z (κ (y' * κ')) x
    rw [← w] at this
    rw [this, ← levi_congr he he' o.1 o.2, ← Module.End.mul_apply, ← levi_mul, mul_inv_cancel_left, mul_inv_cancel_left]
  obtain ⟨x', -, r⟩ := A'.surjOn (a := F) ⟨fun y' a' b' g B' => by
    rw [show y' * g = y' * y g * κ g by rw [mul_assoc, ← E], u (B'.mul (B g)) (k g), levi_mul]; rfl,
    d, fun o ho g => by
    rw [show g * o = y g * (κ g * o) by rw [← mul_assoc, ← E], u (B g) (mul_mem (k g) ho.1), show ℓ _ = _ from f o ho (κ g)]⟩
  refine ⟨x', fun o ho => (congrFun r o).trans ?_⟩
  simpa [Adm.levi, TensorProduct.map_one] using u (blocks_one h) ho
theorem induced (A : π.Induced h τ τ' ℓ) (A' : π'.Induced h σ σ' ℓ') (he : Commutes (KO v m) e) (he' : Commutes (KO v m') e') : ∃ D : π.V ≃ₗ[ℂ] π'.V, Commutes (KO v n) D ∧
    ∀ κ ∈ KO v n, ∀ g y a b, ∀ κ' ∈ KO v n, Blocks h y a b → κ * g = y * κ' → ∀ x,
      ℓ (π.ρ κ (D.symm (π'.ρ g (D x)))) = (TensorProduct.congr e e').symm (σ.levi σ' a b (TensorProduct.congr e e' (ℓ (π.ρ κ' x)))) := by
  choose D hD using exists_vector A A' he he'
  let D' : π.V ≃ₗ[ℂ] π'.V := .ofBijective ⟨⟨D, fun x y => induced_ext_maximalCompact A' fun g c => by simp [hD _ g c]⟩, fun z x => induced_ext_maximalCompact A' fun g c => by simp [hD _ g c]⟩
    ⟨fun x y c => induced_ext_maximalCompact A fun g k => (TensorProduct.congr e e').injective (by rw [← hD _ g k, ← hD _ g k, show D x = D y from c]), fun x' =>
      have ⟨x, c⟩ := exists_vector A' A he.symm he'.symm x'
      ⟨x, induced_ext_maximalCompact A' fun g k => (hD x g k).trans (by rw [c g k, ← TensorProduct.congr_symm, LinearEquiv.apply_symm_apply])⟩⟩
  have i : ∀ x, ∀ κ ∈ KO v n, ℓ' (π'.ρ κ (D' x)) = TensorProduct.congr e e' (ℓ (π.ρ κ x)) := hD
  refine ⟨D', fun o ho x => induced_ext_maximalCompact A' fun g k => ?_, fun κ k g y a b κ' k' B c x => ?_⟩
  · rw [← rep_mul, i x _ (mul_mem k ho), i _ g k, rep_mul]
  · rw [LinearEquiv.eq_symm_apply, ← i _ κ k, D'.apply_symm_apply, ← rep_mul, c, left A' B, i _ _ k']
theorem commutes_induced (A : π.Induced h τ τ' ℓ) (he : Commutes Set.univ e) (he' : Commutes Set.univ e') {D : π.V ≃ₗ[ℂ] π'.V}
    (c : ∀ κ ∈ KO v n, ∀ g y a b, ∀ κ' ∈ KO v n, Blocks h y a b → κ * g = y * κ' → ∀ x,
      ℓ (π.ρ κ (D.symm (π'.ρ g (D x)))) = (TensorProduct.congr e e').symm (σ.levi σ' a b (TensorProduct.congr e e' (ℓ (π.ρ κ' x))))) : Commutes Set.univ D := fun g _ x =>
  D.symm_apply_eq.1 <| induced_ext_maximalCompact A fun κ k => by
    obtain ⟨y, a, b, B, κ', k', r⟩ := iwasawa_blocks h (κ * g)
    rw [c κ k g y a b κ' k' B r, levi_congr he he' trivial trivial, LinearEquiv.symm_apply_apply, ← rep_mul, r, left A B]
theorem unique {ℓ' : π'.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V} (A : π.Induced h τ τ' ℓ) (A' : π'.Induced h τ τ' ℓ') : ∃ D : π.V ≃ₗ[ℂ] π'.V, Commutes Set.univ D :=
  have ⟨D, _, c⟩ := induced (e := .refl ..) (e' := .refl ..) A A' (fun _ _ _ => rfl) fun _ _ _ => rfl
  ⟨D, commutes_induced A (fun _ _ _ => rfl) (fun _ _ _ => rfl) c⟩
end

def Deforms (π : Adm v n) (P : E → Adm v n) (Z : Set E) : Prop := ∃ D : ∀ s, π.V ≃ₗ[ℂ] (P s).V, (∀ s, Commutes (KO v n) (D s)) ∧ (∀ s ∈ Z, Commutes Set.univ (D s)) ∧
  ∀ (l : Module.Dual ℂ π.V) g x, Differentiable ℂ fun s => l ((D s).symm ((P s).ρ g (D s x)))
variable {π : Adm v n} {P : E → Adm v n} {Z Z' : Set E}
theorem Deforms.mono (d : Deforms π P Z) (le : Z' ⊆ Z) : Deforms π P Z' := d.imp fun _ a => ⟨a.1, fun s z => a.2.1 s (le z), a.2.2⟩
theorem Deforms.trace (d : Deforms π P Z) {e : Level v} {ν} (h : Adm.Keeps e ν) : (Differentiable ℂ fun s => (P s).trace h) ∧ ∀ s ∈ Z, (P s).trace h = π.trace h := by
  obtain ⟨D, a, b, c⟩ := d
  refine ⟨?_, fun s z => (b s z).trace_eq h⟩
  simp only [fun s => (a s).trace h (Module.finBasis ..), comb_apply, Finsupp.sum, map_sum, map_smul]
  exact .fun_sum fun i _ => .fun_sum fun g _ => (c _ g _).const_smul (ν g)
theorem deforms_twist {ρ : Irr v n} {P : E → Irr v n} {f : E → ℂ} (hf : Differentiable ℂ f) (h : ∀ s, ρ.Twist (P s) (absPow (f s))) : Deforms ρ.toAdm (fun s => (P s).toAdm) {s | f s = 0} := by
  choose D hD using h
  refine ⟨D, fun s κ k x => by rw [hD, absPow_det_of_mem_maximalCompact _ k, one_smul], fun s (z : f s = 0) κ _ x => by rw [hD, z, absPow_zero, one_smul], fun l g x => ?_⟩
  simp only [hD, map_smul, LinearEquiv.symm_apply_apply, absPow, smul_eq_mul]
  fun_prop
theorem Deforms.induced {h : m + m' = n} {τ : Adm v m} {τ' : Adm v m'} {Q : E → Adm v m} {Q' : E → Adm v m'} {ℓ} {ℓ' : ∀ s, (P s).V →ₗ[ℂ] (Q s).V ⊗[ℂ] (Q' s).V} (d : Deforms τ Q Z) (d' : Deforms τ' Q' Z') (A : π.Induced h τ τ' ℓ)
    (A' : ∀ s, (P s).Induced h (Q s) (Q' s) (ℓ' s)) : Deforms π P (Z ∩ Z') := by
  obtain ⟨e, a, b, c⟩ := d
  obtain ⟨e', a', b', c'⟩ := d'
  choose D i j using fun s => ThetaLc.induced A (A' s) (a s) (a' s)
  refine ⟨D, i, fun s z => commutes_induced A (b s z.1) (b' s z.2) (j s), fun l g x => ?_⟩
  obtain ⟨o, ho⟩ := π.exists_level x
  obtain ⟨d, -, hd⟩ := o.exists_conj g
  refine entire_of_separating (π.fixed d) (fun s => (i s).symm.fixed (Fixed.move ((i s).fixed ho) hd)) (fun z z0 => ?_) l
  obtain ⟨κ, k, u⟩ : ∃ κ ∈ KO v n, ℓ (π.ρ κ z) ≠ 0 := by_contra fun w => z0 (induced_ext_maximalCompact A (by simpa using w))
  obtain ⟨l₁, l₂, w⟩ := exists_dual_tensor u
  obtain ⟨y, α, β, B, κ', k', r⟩ := iwasawa_blocks h (κ * g)
  refine ⟨l₁ ∘ₗ contractRight l₂ ∘ₗ ℓ ∘ₗ π.ρ κ, w.trans_ne one_ne_zero, ?_⟩
  simp only [LinearMap.comp_apply, fun s => j s κ k g y α β κ' k' B r x]
  induction ℓ (π.ρ κ' x) with
  | tmul x y =>
    simp only [TensorProduct.congr_tmul, levi_tmul, map_smul, TensorProduct.congr_symm_tmul, contractRight_tmul]
    exact ((c' l₂ β y).smul (c l₁ α x)).const_smul (sqrtDelta α β)
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
end ThetaLc

end GeneralLinearForms.LocalBijection
