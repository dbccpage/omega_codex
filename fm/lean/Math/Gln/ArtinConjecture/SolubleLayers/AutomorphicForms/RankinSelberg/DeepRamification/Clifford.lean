import Mathlib
noncomputable section
open Matrix Module
namespace ArtinSoluble.X.A12.Deep
variable {G : Type} [Group G] {n m l : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℂ} {Φ : G} {N : Subgroup G} {H : Set G} {v : Fin n → ℂ} {χ : G → ℂ}

variable (ρ Φ N v χ) in
structure Ind : Prop where
  normal : N.Normal
  mem : Φ ^ n ∈ N
  ne : v ≠ 0
  eig : ∀ w ∈ N, ρ w *ᵥ v = χ w • v
  basis : ∃ b : Basis (ZMod n) ℂ (Fin n → ℂ), ∀ i, b i = ρ (Φ ^ i.val) *ᵥ v

theorem exists_ind (hn : n.Prime) (ν : G →* ℂ) (ne : ν Φ ≠ 1) {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) (e : ∀ w, A * ρ w = ν w • (ρ w * A)) :
    ∃ v χ, Ind ρ Φ ν.ker v χ := by
  have := Fact.mk hn
  have U (w) : IsUnit (ρ w) := (Group.isUnit w).map ρ
  have pw : ν Φ ^ n = 1 := by
    have := congrArg det (e Φ)
    rw [det_smul, det_mul_comm, Fintype.card_fin] at this
    exact (right_eq_mul₀ ((isUnit_iff_isUnit_det _).1 ((U Φ).mul hA)).ne_zero).1 this
  have pr := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime pw ne)
  obtain ⟨c, hc⟩ := End.exists_eigenvalue A.mulVecLin
  obtain ⟨v, hv, v0⟩ := hc.exists_hasEigenvector
  replace hv : A *ᵥ v = c • v := End.mem_eigenspace_iff.1 hv
  have c0 : c ≠ 0 := fun z => v0 (mulVec_injective_of_isUnit hA (by simp [hv, z]))
  have E (w) : A *ᵥ ρ w *ᵥ v = (ν w * c) • ρ w *ᵥ v := by rw [mulVec_mulVec, e, smul_mulVec, ← mulVec_mulVec, hv, mulVec_smul, mul_smul]
  have inj : Function.Injective fun i : ZMod n => ν (Φ ^ i.val) * c := fun i j h => ZMod.val_injective n (pr.pow_inj i.val_lt j.val_lt (by simpa [c0] using h))
  obtain ⟨b, hb⟩ : ∃ b : Basis (ZMod n) ℂ (Fin n → ℂ), ∀ i, b i = ρ (Φ ^ i.val) *ᵥ v :=
    ⟨basisOfLinearIndependentOfCardEqFinrank (End.eigenvectors_linearIndependent' A.mulVecLin _ inj (fun i => ρ (Φ ^ i.val) *ᵥ v)
      fun i => ⟨End.mem_eigenspace_iff.2 (E _), fun z => v0 (mulVec_injective_of_isUnit (U _) (z.trans (mulVec_zero _).symm))⟩) (by simp), by simp⟩
  refine ⟨v, fun w => b.repr (ρ w *ᵥ v) 0, inferInstance, by simpa, v0, fun w m => ?_, b, hb⟩
  refine (b.sum_repr _).symm.trans ((Fintype.sum_eq_single 0 fun i i0 => smul_eq_zero_of_left ?_ _).trans (by simp [hb]))
  have k : b.coord i ∘ₗ A.mulVecLin = (ν (Φ ^ i.val) * c) • b.coord i := b.ext fun j => by
    rw [LinearMap.comp_apply, mulVecLin_apply, hb, E, ← hb]; by_cases c : j = i <;> simp [c]
  replace k := LinearMap.congr_fun k (ρ w *ᵥ v)
  rw [LinearMap.comp_apply, mulVecLin_apply, E, map_smul, ν.mem_ker.1 m] at k
  exact (mul_eq_mul_right_iff.1 k).resolve_left fun e => i0 (inj (by simpa using e.symm))

theorem indep {V ι α : Type} [AddCommGroup V] [Module ℂ V] (T : α → V →ₗ[ℂ] V) {c : ι → α → ℂ} (hc : Function.Injective c) {y : ι → V} (y0 : ∀ i, y i ≠ 0)
    (e : ∀ i a, T a (y i) = c i a • y i) : LinearIndependent ℂ y := by
  refine linearIndependent_iff'.2 fun s => ?_
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s nj ih =>
    intro g z
    have k (i) (m : i ∈ s) : g i = 0 := by
      obtain ⟨a, ne⟩ := Function.ne_iff.1 (hc.ne (ne_of_mem_of_not_mem m nj))
      refine (mul_eq_zero.1 (ih (fun i => g i * (c i a - c j a)) ?_ i m)).resolve_right (sub_ne_zero.2 ne)
      have := congrArg (T a - c j a • LinearMap.id : V →ₗ[ℂ] V) z
      simp only [map_sum, map_smul, map_zero] at this
      simpa [e, mul_smul, sub_smul] using this
    rw [Finset.sum_cons, Finset.sum_eq_zero fun i m => by simp [k i m]] at z
    exact (Finset.forall_mem_cons _ _).2 ⟨by simpa [y0] using z, k⟩

variable {ρ' : G →* Matrix (Fin m) (Fin m) ℂ} {π : G →* Matrix (Fin l) (Fin l) ℂ}

variable (ρ ρ' π) in
def IsTensorProductRep : Prop := l = n * m ∧ ∃ t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ, Submodule.span ℂ {c | ∃ a b, c = t a b} = ⊤ ∧
  ∀ a b w, π w *ᵥ t a b = t (ρ w *ᵥ a) (ρ' w *ᵥ b)

theorem IsTensorProductRep.equiv (h : IsTensorProductRep ρ ρ' π) {ι : Type} [Fintype ι] (b : Basis ι ℂ (Fin n → ℂ)) : ∃ e : (Fin l → ℂ) ≃ₗ[ℂ] ι → Fin m → ℂ,
    ∀ w (c : ι → ℂ), (∀ i, ρ w *ᵥ b i = c i • b i) → ∀ u, e (π w *ᵥ u) = fun i => c i • ρ' w *ᵥ e u i := by
  obtain ⟨d, t, s, h⟩ := h
  let F : (ι → Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ := ∑ i, t (b i) ∘ₗ .proj i
  have S : Function.Surjective F := LinearMap.range_eq_top.1 (top_unique (s ▸ Submodule.span_le.2 fun _ ⟨a, y, e⟩ => ⟨fun i => b.repr a i • y, by
    conv_rhs => rw [e, ← b.sum_repr a, map_sum]
    simp [F]⟩))
  let e := LinearEquiv.ofBijective F ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [finrank_pi_fintype, ← finrank_eq_card_basis b, d])).2 S, S⟩
  refine ⟨e.symm, fun w c k => e.surjective.forall.2 fun y => ?_⟩
  rw [e.symm_apply_eq, e.symm_apply_apply]; change π w *ᵥ F y = F _; simp [F, mulVec_sum, h, k]

theorem IsTensorProductRep.finrank_le (h : IsTensorProductRep ρ ρ' π) (z : ∀ w ∈ H, ρ w = 1) {S : Submodule ℂ (Fin l → ℂ)} {S' : Submodule ℂ (Fin m → ℂ)}
    (a : ∀ u ∈ S, ∀ w ∈ H, π w *ᵥ u = u) (b : ∀ y, (∀ w ∈ H, ρ' w *ᵥ y = y) → y ∈ S') : finrank ℂ S ≤ n * finrank ℂ S' := by
  obtain ⟨e, h⟩ := h.equiv (Pi.basisFun ℂ _)
  let F : S →ₗ[ℂ] Fin n → S' := .pi fun i => (.proj i ∘ₗ e.toLinearMap ∘ₗ S.subtype).codRestrict S' fun u => b _ fun w m => by
    simpa [a u u.2 w m] using (congrFun (h w 1 (fun _ => by rw [z w m, one_mulVec]; simp) u) i).symm
  simpa [finrank_pi_fintype] using F.finrank_le_finrank_of_injective fun u v k => Subtype.ext (e.injective (funext fun i => congrArg Subtype.val (congrFun k i)))

namespace Ind
variable (h : Ind ρ Φ N v χ) {w w' : G}
include h

theorem conj (m : w ∈ N) (g) : ρ w *ᵥ ρ g *ᵥ v = χ (g⁻¹ * w * g) • ρ g *ᵥ v := by
  rw [← mulVec_smul, ← h.eig _ (h.normal.conj_mem' w m g)]; simp only [mulVec_mulVec, ← map_mul]; group
theorem one : χ 1 = 1 := smul_left_injective ℂ h.ne (by simpa using (h.eig 1 (one_mem _)).symm)
theorem mul (m : w ∈ N) (m' : w' ∈ N) : χ (w * w') = χ w * χ w' := smul_left_injective ℂ h.ne (by
  dsimp only; rw [← h.eig _ (mul_mem m m'), map_mul, ← mulVec_mulVec, h.eig _ m', mulVec_smul, h.eig _ m, mul_comm, mul_smul])
theorem inner (m : w ∈ N) (m' : w' ∈ N) : χ (w'⁻¹ * w * w') = χ w := by
  rw [h.mul (mul_mem (inv_mem m') m) m', mul_comm, ← h.mul m' (mul_mem (inv_mem m') m), mul_inv_cancel_left]

theorem scalar_or (hn : n.Prime) (nH : ∀ w ∈ H, ∀ g, g⁻¹ * w * g ∈ H) (le : H ⊆ N) (t : IsTensorProductRep ρ ρ' π) (lt : m < n) :
    (∀ w ∈ H, ρ w = χ w • 1) ∨ ∀ u, (∀ w ∈ H, π w *ᵥ u = u) → u = 0 := by
  have := Fact.mk hn
  obtain ⟨b, hb⟩ := h.basis
  by_cases c : Function.Injective fun (i : Fin n) (w : H) => (χ ((Φ ^ i.1)⁻¹ * w * Φ ^ i.1))⁻¹
  · obtain ⟨e, E⟩ := t.equiv b
    refine .inr fun u k => e.map_eq_zero_iff.1 (funext fun i => not_not.1 fun y0 => lt.not_ge ?_)
    have Y (w) (m : w ∈ H) : ρ' w *ᵥ e u i = (χ ((Φ ^ i.val)⁻¹ * w * Φ ^ i.val))⁻¹ • e u i := by
      have := congrFun (E w (fun i => χ ((Φ ^ i.val)⁻¹ * w * Φ ^ i.val)) (fun i => by rw [hb, h.conj (le m)]) u) i
      rw [k w m] at this
      exact (eq_inv_smul_iff₀ (left_ne_zero_of_smul (this.symm.trans_ne y0))).2 this.symm
    generalize Φ ^ i.val = g at Y
    simpa using (indep (fun w : H => (ρ' w).mulVecLin) c (y := fun j => ρ' (Φ ^ j.1 * g⁻¹) *ᵥ e u i)
      (fun j z => y0 (mulVec_injective_of_isUnit ((Group.isUnit _).map ρ') (z.trans (mulVec_zero _).symm))) fun j w => by
        generalize Φ ^ j.1 = a
        have := congrArg (ρ' (a * g⁻¹) *ᵥ ·) (Y _ (nH _ w.2 (a * g⁻¹)))
        simp only [mulVecLin_apply, mulVec_mulVec, mulVec_smul, ← map_mul] at this ⊢
        simpa [-map_mul, mul_assoc] using this).fintype_card_le_finrank
  obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.1 c
  let S : Subgroup G := {
    carrier := {g | ∀ w ∈ H, χ (g⁻¹ * w * g) = χ w}
    one_mem' := by simp
    mul_mem' := fun {g g'} a b w m => by simpa [mul_assoc] using (b _ (nH w m g)).trans (a w m)
    inv_mem' := fun {g} a w m => by simpa [mul_assoc] using (a _ (nH w m g⁻¹)).symm }
  have s1 : Φ ^ n ∈ S := fun w m => h.inner (le m) h.mem
  have s2 : (Φ ^ j.1)⁻¹ * Φ ^ i.1 ∈ S := fun w m => by simpa [mul_assoc] using congrFun e ⟨_, nH w m (Φ ^ j.1)⁻¹⟩
  obtain ⟨x, y, k⟩ := (Nat.prime_iff_prime_int.1 hn).irreducible.coprime_iff_not_dvd.2 fun d : (n : ℤ) ∣ i.1 - j.1 =>
    ne (Fin.ext ((Nat.modEq_of_dvd d).symm.eq_of_lt_of_lt i.2 j.2))
  have s : Φ ∈ S := by
    rw [← zpow_one Φ, ← k]
    convert mul_mem (zpow_mem s1 x) (zpow_mem s2 y) using 1; group
  exact .inl fun w m => toLin'.injective (b.ext fun i => by
    rw [toLin'_apply, toLin'_apply, hb, h.conj (le m), S.pow_mem s _ w m, smul_mulVec, one_mulVec])

theorem invariant (le : w ∈ N) (e : ρ w = χ w • 1) (g) : χ (g⁻¹ * w * g) = χ w := smul_left_injective ℂ h.ne (by
  dsimp only
  rw [← h.eig _ (h.normal.conj_mem' w le g), map_mul, map_mul, e, mul_smul_one, smul_mul, ← map_mul]; simp [smul_mulVec])

end Ind
end ArtinSoluble.X.A12.Deep
