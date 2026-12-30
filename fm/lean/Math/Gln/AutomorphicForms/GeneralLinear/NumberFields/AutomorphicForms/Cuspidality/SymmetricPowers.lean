import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.PowersOfVectors
open Matrix
open LanglandsGroupTheory.Forms (tensorPower)
open GeneralLinearForms.Link.ST (Scalar)
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
namespace GeneralLinearForms.Cuspidal.Sym
open GeneralLinearForms.LanglandsGroupStatements
open Ten Finset Filter
open SteinbergRankThree.Full.Input (Mean)
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n k : ℕ} {ρ : Param Γ n}

theorem exists_unit {v : Fin n → ℂ} (h : v ≠ 0) : ∃ (a : ℂ) (w : Fin n → ℂ), star w ⬝ᵥ w = 1 ∧ v = a • w := by
  obtain ⟨p, i⟩ := Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 h)
  set r := √(star v ⬝ᵥ v).re
  have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 p).ne'
  have r2 : star v ⬝ᵥ v = r * r := Complex.ext (by simp [r, p.le]) (by simp [← i])
  refine ⟨r, (r : ℂ)⁻¹ • v, ?_, (smul_inv_smul₀ r0 v).symm⟩
  simp only [star_smul, smul_dotProduct, dotProduct_smul, r2, smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  field_simp

theorem part_a (t : St_tensor) (l : St_lie) (z : St_casimir) (hn : 0 < n) (mv : Moves ρ) (i2 : Irred (pw true 2 ρ)) : Irred (pw true k ρ) := by
  obtain ⟨𝔤, h, hs, hc, -⟩ := l Γ n ρ hn mv k
  have eig : ∀ A : TensorPowerOperator k n, (∀ X ∈ 𝔤, Commute A (der k X)) → ∀ v, v ≠ 0 → ∃ a : ℂ, A *ᵥ pv k v = a • pv k v := fun A hA v v0 => by
    obtain ⟨r, w, w1, rfl⟩ := exists_unit v0
    obtain ⟨H, m, hH, Hw, neg⟩ := z Γ n ρ hn i2 𝔤 h hs w w1
    obtain ⟨a, ha⟩ := ker_der w1 hH Hw neg (y := A *ᵥ pv k w) (by rw [mulVec_mulVec, ← (hA H m).eq, ← mulVec_mulVec, derivation_mulVec_vectorPower_eq_zero Hw, mulVec_zero])
    exact ⟨a, by rw [vectorPower_smul, mulVec_smul, ha, smul_comm]⟩
  refine (t.2 Γ n ρ hn true k).2.2 ⟨nofun, fun A hA => ?_⟩
  have c1 : ∀ X ∈ 𝔤, Commute A (der k X) := fun X m => hc X m A fun g => ⟨1, one_pow _, by rw [one_smul, (hA g).eq]⟩
  have c2 : ∀ X ∈ 𝔤, Commute Aᴴ (der k X) := fun X m => by
    have := congrArg conjTranspose (c1 _ (h.star X m)).eq
    rw [conjTranspose_mul, conjTranspose_mul, derivation_conjTranspose, conjTranspose_conjTranspose] at this
    exact this.symm
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨μ, hμ⟩ := eig _ c2 (Pi.single i 1) (by simp)
  have : (A - star μ • 1) * proj true k n = 0 := mul_proj_zero fun v hv => by
    obtain ⟨a, ha⟩ := eig _ c1 v fun e => hv i (congrFun e i)
    have e : star (pv k (Pi.single i 1)) ⬝ᵥ A *ᵥ pv k v = star (Aᴴ *ᵥ pv k (Pi.single i 1)) ⬝ᵥ pv k v := by
      rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
    rw [ha, hμ, star_smul, dotProduct_smul, smul_dotProduct, star_pv_dotProduct_pv] at e
    rw [sub_mulVec, ha, smul_mulVec, one_mulVec, mul_right_cancel₀ (pow_ne_zero k (by simpa using hv i)) e, sub_self]
  rw [sub_mul, sub_eq_zero, smul_mul_assoc, one_mul] at this
  exact ⟨star μ, by rw [mul_assoc, this, mul_smul_comm, proj_proj]⟩

theorem mean_quot {Q : Type} [Group Q] [Fintype Q] (π : Γ →* Q) (hπ : Function.Surjective π) (F : Q → ℂ) : Mean (F ∘ π) ((Fintype.card Q : ℂ)⁻¹ * ∑ a, F a) := by
  refine ⟨Q, univ, fun _ => (Fintype.card Q : ℂ)⁻¹, Function.surjInv hπ, by simp, fun x y => ?_⟩
  rw [← mul_sum, ← Equiv.sum_comp ((Equiv.mulLeft (π x)).trans (Equiv.mulRight (π y))) F]
  simp [Function.surjInv_eq]

theorem part_b (t : St_tensor) (hn : 2 ≤ n) (Δ : Subgroup Γ) [Δ.FiniteIndex] (hΔ : ∀ g ∈ Δ, Scalar (ρ g).val) : ∀ᶠ k in atTop, ¬ Irred (pw true k ρ) := by
  let Q := Γ ⧸ Δ.normalCore
  have : Fintype Q := Fintype.ofFinite _
  have n0 : 0 < n := by omega
  refine eventually_atTop.2 ⟨Fintype.card Q, fun k hk hi => ?_⟩
  have tr := (t.2 Γ n ρ n0 true k).1
  set f := pw true k ρ * star (pw true k ρ) with hf
  have e : f = (fun a : Q => f a.out) ∘ QuotientGroup.mk' _ := funext fun g => by
    obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul Δ.normalCore g
    obtain ⟨c, hc⟩ := hΔ δ (Δ.normalCore_le δ.2)
    have c1 : c * star c = 1 := by
      have := congrFun (congrFun (ρ δ).2.2 ⟨0, n0⟩) ⟨0, n0⟩
      simpa [hc, mul_comm] using this
    change _ = f (QuotientGroup.mk g).out
    simp only [hδ, hf, Pi.mul_apply, Pi.star_apply, tr, map_mul, Submonoid.coe_mul, hc, tensorPower_smul₂, map_one, mul_smul_comm, mul_one, trace_smul, smul_eq_mul, star_mul', star_pow]
    rw [mul_mul_mul_comm, ← mul_pow, c1, one_pow, one_mul]
  have m := mean_quot (QuotientGroup.mk' Δ.normalCore) (QuotientGroup.mk'_surjective _) fun a : Q => f a.out
  rw [← e] at m
  have s : ∑ a : Q, f a.out = Fintype.card Q := ((inv_mul_eq_one₀ (by simp)).1 (m.unique hi.2)).symm
  have le := single_le_sum (f := fun a : Q => f a.out) (fun a _ => mul_star_self_nonneg _) (mem_univ 1)
  have f1 : f (1 : Q).out = ((n + k - 1).choose k * (n + k - 1).choose k : ℕ) := by
    refine (congrFun e 1).symm.trans ?_
    simp [hf, tr, trace_proj]
  rw [s, f1, Nat.cast_le] at le
  have := Nat.choose_le_choose k (show k + 1 ≤ n + k - 1 by omega)
  rw [Nat.choose_succ_self_right] at this
  nlinarith
end Sym

theorem s_sym (_c : St_char) (t : St_tensor) (l : St_lie) (z : St_casimir) : St_sym := fun _ _ _ _ _ hn =>
  ⟨fun mv i2 _ => Sym.part_a t l z hn mv i2, fun h ⟨Δ, _, hΔ⟩ => Sym.part_b t h Δ hΔ⟩
end GeneralLinearForms.Cuspidal
