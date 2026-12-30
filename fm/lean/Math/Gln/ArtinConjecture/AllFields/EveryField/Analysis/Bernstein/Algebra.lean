import Mathlib
namespace ArtinAllFields.EF.An.Bern
variable {R : Type} [Ring R] {S : Subring R} {q : ℕ} {a b t : R}

def IsUnitAfterInverting (S : Subring R) (q : ℕ) (a : R) : Prop := ∃ V ∈ S, ∃ n : ℕ, V * a = q ^ n • (1 : R) ∧ a * V = q ^ n • (1 : R)

theorem IsUnitAfterInverting.one : IsUnitAfterInverting S q 1 := ⟨1, S.one_mem, 0, by simp⟩

theorem IsUnitAfterInverting.mul (ha : IsUnitAfterInverting S q a) (hb : IsUnitAfterInverting S q b) : IsUnitAfterInverting S q (a * b) := by
  obtain ⟨V, hV, n, a1, a2⟩ := ha
  obtain ⟨W, hW, m, b1, b2⟩ := hb
  refine ⟨W * V, S.mul_mem hW hV, n + m, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc V, a1, smul_one_mul, mul_smul_comm, b1, pow_add, mul_smul]
  · rw [mul_assoc, ← mul_assoc b, b2, smul_one_mul, mul_smul_comm, a2, add_comm, pow_add, mul_smul]

theorem IsUnitAfterInverting.left (ha : IsUnitAfterInverting S q a) (hq : IsSMulRegular R q) (e : a * b = a * t) : b = t := by
  obtain ⟨V, -, n, a1, -⟩ := ha
  refine hq.pow n ?_
  simpa only [← mul_assoc, a1, smul_one_mul] using congrArg (V * ·) e

theorem IsUnitAfterInverting.right (ha : IsUnitAfterInverting S q a) (hq : IsSMulRegular R q) (e : b * a = t * a) : b = t := by
  obtain ⟨V, -, n, -, a1⟩ := ha
  refine hq.pow n ?_
  simpa only [mul_assoc, a1, mul_smul_one] using congrArg (· * V) e

theorem IsUnitAfterInverting.of_mul (ha : IsUnitAfterInverting S q a) (hq : IsSMulRegular R q) (m : a ∈ S) (hb : IsUnitAfterInverting S q (a * b)) : IsUnitAfterInverting S q b := by
  obtain ⟨W, hW, n, b1, b2⟩ := hb
  refine ⟨W * a, S.mul_mem hW m, n, by rwa [mul_assoc], ha.left hq ?_⟩
  simp only [← mul_assoc, b2, smul_one_mul, mul_smul_one]

theorem IsUnitAfterInverting.comm (ha : IsUnitAfterInverting S q a) (hq : IsSMulRegular R q) (c : Commute t a) (d : Commute t (b * a)) : Commute t b :=
  ha.right hq (by rw [mul_assoc, d.eq, mul_assoc, mul_assoc, c.eq])

theorem tau {c : ℤ} (ab : a * b = b * a) (tt : t * t = c • t + (c + 1) • 1) (ta : t * a = b * t - c • b) (tb : t * b = a * t + c • b)
    {τ : R} (e : τ = (a - b) * t + c • b) : τ * a = b * τ ∧ τ * b = a * τ ∧ τ * τ = ((c + 1) • a - b) * ((c + 1) • b - a) := by
  have ab' (x : R) := congrArg (· * x) ab
  have ta' (x : R) := congrArg (· * x) ta
  have tb' (x : R) := congrArg (· * x) tb
  simp only [mul_assoc] at ab' ta' tb'
  simp only [e, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, ab, ab', ta, ta', tb, tb', tt, mul_one]
  refine ⟨?_, ?_, ?_⟩ <;> module

open MvPolynomial in
open scoped IsMulCommutative in
theorem exists_hom {ι : Type} (x : ι → R) (hx : ∀ i, x i ∈ S) (c : ∀ i j, Commute (x i) (x j)) :
    ∃ φ : MvPolynomial ι ℤ →+* R, (∀ i, φ (X i) = x i) ∧ ∀ f, φ f ∈ S := by
  have := Subring.isMulCommutative_closure (s := Set.range x) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact c i j)
  let ψ : MvPolynomial ι ℤ →+* Subring.closure (Set.range x) :=
    eval₂Hom (Int.castRingHom _) fun i => ⟨x i, Subring.subset_closure ⟨i, rfl⟩⟩
  exact ⟨(Subring.subtype _).comp ψ, by simp [ψ], fun f => Subring.closure_le.2 (Set.range_subset_iff.2 hx) (ψ f).2⟩

open MvPolynomial in
theorem exists_perm {n : ℕ} (x : Fin n → R) (hx : ∀ i, x i ∈ S) (c : ∀ i j, Commute (x i) (x j))
    (H : ∀ i j : Fin n, i.1 + 1 = j → ∃ τ ∈ S, (∀ k, τ * x k = x (Equiv.swap i j k) * τ) ∧ τ * τ = (q • x i - x j) * (q • x j - x i))
    (π : Equiv.Perm (Fin n)) : ∃ τ ∈ S, ∃ τ' ∈ S, Commute τ τ' ∧ (∀ k, τ * x k = x (π k) * τ ∧ τ' * x (π k) = x k * τ') ∧
    τ * τ' ∈ Submonoid.closure {y | ∃ i j, i ≠ j ∧ y = q • x i - x j} := by
  obtain ⟨φ, hφ, mφ⟩ := exists_hom x hx c
  obtain ⟨D, sD, mD, dD⟩ : ∃ D : MvPolynomial (Fin n) ℤ, (∀ σ : Equiv.Perm (Fin n), rename σ D = D) ∧
      φ D ∈ Submonoid.closure {y | ∃ i j, i ≠ j ∧ y = q • x i - x j} ∧ ∀ i j, i ≠ j → q • X i - X j ∣ D := by
    refine ⟨∏ y ∈ Finset.univ.offDiag, (q • X y.1 - X y.2), fun σ => ?_, ?_, fun i j h => ?_⟩
    · rw [map_prod]; exact Finset.prod_equiv (σ.prodCongr σ) (by simp) (by simp)
    · rw [← Submonoid.mem_comap]
      exact Submonoid.prod_mem _ fun y hy => Submonoid.mem_comap.2 (Submonoid.subset_closure ⟨y.1, y.2, by simpa using hy, by simp [hφ]⟩)
    · exact Finset.dvd_prod_of_mem (fun y : Fin n × Fin n => (q • X y.1 - X y.2 : MvPolynomial (Fin n) ℤ)) (a := (i, j)) (by simpa)
  have sc {τ : R} {σ : Equiv.Perm (Fin n)} (h : ∀ k, SemiconjBy τ (x k) (x (σ k))) (f) : SemiconjBy τ (φ f) (φ (rename σ f)) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp only [eq_intCast, map_intCast]; exact Int.commute_cast _ _
    | add f g a b => simpa only [map_add] using a.add_right b
    | mul_X f k a => simpa only [map_mul, rename_X, hφ] using a.mul_right (h k)
  have cm {τ : R} {σ : Equiv.Perm (Fin n)} (h : ∀ k, SemiconjBy τ (x k) (x (σ k))) {f} (e : rename σ f = f) : Commute τ (φ f) := by
    have := sc h f; rwa [e] at this
  let M : Submonoid (Equiv.Perm (Fin n)) :=
    { carrier := {π | ∃ τ ∈ S, ∃ τ' ∈ S, (∀ k, SemiconjBy τ (x k) (x (π k))) ∧ (∀ k, SemiconjBy τ' (x k) (x (π.symm k))) ∧
        ∃ m : ℕ, τ * τ' = φ D ^ m ∧ τ' * τ = φ D ^ m}
      one_mem' := ⟨1, S.one_mem, 1, S.one_mem, fun _ => .one_left _, fun _ => .one_left _, 0, by simp⟩
      mul_mem' := by
        rintro π σ ⟨a, ha, a', ha', a1, a2, m, a3, a4⟩ ⟨b, hb, b', hb', b1, b2, l, b3, b4⟩
        refine ⟨_, S.mul_mem ha hb, _, S.mul_mem hb' ha', fun k => (a1 _).mul_left (b1 k), fun k => (b2 _).mul_left (a2 k), l + m, ?_, ?_⟩
        · rw [← mul_assoc, mul_assoc a, b3, ((cm a1 (sD _)).pow_right _).eq, mul_assoc, a3, pow_add]
        · rw [← mul_assoc, mul_assoc b', a4, ((cm b2 (sD _)).pow_right _).eq, mul_assoc, b4, add_comm, pow_add] }
  have sw (i j : Fin n) (e : i.1 + 1 = j) : Equiv.swap i j ∈ M := by
    obtain ⟨τ, m, h1, h2⟩ := H i j e
    obtain ⟨g, hg⟩ := dD i j (by omega)
    have k : τ * (τ * φ (g * rename (Equiv.swap i j) g)) = φ D ^ 2 := by
      have : D * rename (Equiv.swap i j) D = (q • X i - X j) * (q • X j - X i) * (g * rename (Equiv.swap i j) g) := by
        simp [hg]; ring
      rw [sD] at this
      rw [sq, ← map_mul, this, ← mul_assoc τ, h2]; simp [hφ]
    refine ⟨τ, m, _, S.mul_mem m (mφ _), h1, fun k => SemiconjBy.mul_left (h1 k) (cm (σ := 1) (c k) (by simp)).symm, 2, k, ?_⟩
    rw [← k, mul_assoc, (cm h1 _).eq]
    rw [map_mul, rename_rename, ← Equiv.Perm.coe_mul, Equiv.swap_mul_self]; simp [mul_comm]
  have all {n : ℕ} (M : Submonoid (Equiv.Perm (Fin n))) (h : ∀ i j : Fin n, i.1 + 1 = j → Equiv.swap i j ∈ M) (π) : π ∈ M := by
    cases n with
    | zero => exact Subsingleton.elim 1 π ▸ M.one_mem
    | succ n => exact ((Equiv.Perm.mclosure_swap_castSucc_succ n).ge.trans (Submonoid.closure_le.2 (Set.range_subset_iff.2 fun i => h _ _ rfl))) trivial
  obtain ⟨a, ha, a', ha', a1, a2, m, a3, a4⟩ := all M sw π
  exact ⟨a, ha, a', ha', a3.trans a4.symm, fun k => ⟨a1 k, by simpa using (a2 (π k)).eq⟩, a3 ▸ pow_mem mD _⟩

end ArtinAllFields.EF.An.Bern
