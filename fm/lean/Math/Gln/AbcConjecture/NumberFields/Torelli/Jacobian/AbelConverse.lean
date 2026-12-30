import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

private lemma smoothTensor_zero (S : Surf) (p q : ℤ) : S.IsSmoothEverywhere p q 0 := fun _ => Surf.SmoothAt.zero

private lemma smoothTensor_smul_add {S : Surf} {p q : ℤ} {a b : S.C → ℂ} (ha : S.IsSmoothEverywhere p q a) (hb : S.IsSmoothEverywhere p q b) (r : ℂ) :
    S.IsSmoothEverywhere p q (r • a + b) := fun P => ((ha P).const_mul r).add (hb P)

private lemma del_zero (S : Surf) (q : ℤ) : S.del q 0 = 0 := by
  funext P
  have e : S.pull 0 q 0 (S.loc P) = fun _ => 0 := by funext z; simp [Surf.pull]
  simp [Surf.del, Surf.rd, e, dz]

private lemma cl_hol {S : Surf} {a : S.C → ℂ} (ha : ∀ P, S.HolAt 1 a P) : S.IsClosedForm a 0 :=
  ⟨fun P => (ha P).smoothAt, smoothTensor_zero S 0 1, by
    rw [del_zero]; funext P; exact (ha P).delBar_eq_zero_of_holAt⟩

private lemma intble_mul {S : Surf} {a b : S.C → ℂ} (ha : S.IsSmoothEverywhere 1 0 a) (hb : S.IsSmoothEverywhere 0 1 b) :
    S.AreaIntegrable fun R => a R * b R :=
  Surf.areaIntegrable_of_surfaceContDiffAt fun P => by simpa using ((ha P).mul (hb P)).surfaceContDiffAt_of_smoothAt 0

private lemma intble_mul' {S : Surf} {a b : S.C → ℂ} (ha : S.IsSmoothEverywhere 1 0 a) (hb : S.IsSmoothEverywhere 0 1 b) :
    S.AreaIntegrable fun R => b R * a R := by
  simpa only [mul_comm] using intble_mul ha hb


private lemma weak_sum {S : Surf} (hW : WeakLaws) {n g : ℕ} (φ : Fin g → S.C → ℂ)
    (hφ : ∀ j P, S.HolAt 1 (φ j) P) (D : Fin n → S.C →₀ ℤ) (f β : Fin n → S.C → ℂ)
    (c : Fin n → Fin g → ℂ) (hw : ∀ k, S.Weak (D k) (f k) (β k))
    (hc : ∀ k j, (S.int fun R => β k R * φ j R) = c k j) (s : Finset (Fin n)) :
    ∃ h γ, S.Weak (∑ k ∈ s, D k) h γ ∧ ∀ j, (S.int fun R => γ R * φ j R) = ∑ k ∈ s, c k j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, 0, ?_, fun j => by simp [Surf.int_zero]⟩
    have h1 := ((hW S).2 (fun _ => 1) (fun _ => Surf.SmoothAt.const 1) (fun _ => one_ne_zero)).1
    have h2 : S.delBar₂ 0 (fun _ => (1 : ℂ)) / (fun _ => 1) = 0 := by
      funext P
      have e : S.rd 0 0 (fun _ => (1 : ℂ)) P = fun _ => 1 := by funext z; simp [Surf.chartCoeff_type_zero_zero]
      simp [Surf.delBar₂, e, dzBar_const]
    simpa [h2] using h1
  | insert k s hk ih =>
    obtain ⟨h, γ, hwh, hγ⟩ := ih
    obtain ⟨h', hw', -⟩ := ((hW S).1 _ _ _ hwh).2.2.2 _ _ _ (hw k)
    refine ⟨h', γ + β k, ?_, fun j => ?_⟩
    · rw [Finset.sum_insert hk, add_comm]; exact hw'
    · have e : (fun R => (γ + β k) R * φ j R) = fun R => γ R * φ j R + β k R * φ j R := by
        funext R; simp [add_mul]
      rw [e, Surf.int_add (intble_mul' (fun P => (hφ j P).smoothAt) hwh.1)
        (intble_mul' (fun P => (hφ j P).smoothAt) (hw k).1), hγ, hc, Finset.sum_insert hk, add_comm]

private lemma join_sum {S : Surf} {J : (S.C → ℂ) → (S.C → ℂ) → ℂ}
    (hlin : ∀ a b a' b' (r : ℂ), S.IsSmoothEverywhere 1 0 a → S.IsSmoothEverywhere 0 1 b → S.IsSmoothEverywhere 1 0 a' → S.IsSmoothEverywhere 0 1 b' →
      J (r • a + a') (r • b + b') = r * J a b + J a' b')
    {ι : Type} (s : Finset ι) (r : ι → ℂ) (a : ι → S.C → ℂ) (ha : ∀ i, S.IsSmoothEverywhere 1 0 (a i)) :
    J (fun R => ∑ i ∈ s, r i * a i R) 0 = ∑ i ∈ s, r i * J (a i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e := hlin 0 0 0 0 1 (smoothTensor_zero S 1 0) (smoothTensor_zero S 0 1) (smoothTensor_zero S 1 0) (smoothTensor_zero S 0 1)
    simp only [smul_zero, add_zero, one_mul] at e
    have z : (fun _ : S.C => (0 : ℂ)) = 0 := rfl
    simp only [Finset.sum_empty, z]
    linear_combination -e
  | insert k s hk ih =>
    have hs : S.IsSmoothEverywhere 1 0 (fun R => ∑ i ∈ s, r i * a i R) := fun P =>
      Surf.SmoothAt.sum s _ fun i _ => (ha i P).const_mul (r i)
    have e := hlin (a k) 0 (fun R => ∑ i ∈ s, r i * a i R) 0 (r k) (ha k) (smoothTensor_zero S 0 1) hs
      (smoothTensor_zero S 0 1)
    simp only [smul_zero, add_zero] at e
    have h : (fun R => ∑ i ∈ insert k s, r i * a i R) = r k • a k + fun R => ∑ i ∈ s, r i * a i R := by
      funext R; simp [Finset.sum_insert hk]
    rw [h, e, ih, Finset.sum_insert hk]

theorem Abel.abelDual_proof [UptoEnergy] : JoinLaws → Exact → WeakLaws → Thom → Solvable → AbelDual := by
  intro hJ hE hW hT hS S g φ n P Q I hφ hI hsy
  have hsm : ∀ j, S.IsSmoothEverywhere 1 0 (φ j) := fun j P => (hφ.hol j P).smoothAt
  choose f β hw hth using fun k => hT S (P k) (Q k) (I k) (hI k)
  have hc : ∀ k j, (S.int fun R => β k R * φ j R) = π * I k (φ j) 0 := by
    intro k j
    have e := hth k (φ j) 0 (cl_hol (hφ.hol j))
    simpa [Surf.int_zero] using e
  obtain ⟨h, γ, hwh, hγ⟩ := weak_sum hW φ hφ.hol (fun k => Finsupp.single (Q k) 1 - Finsupp.single (P k) 1)
    f β _ hw hc Finset.univ
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℂ (Fin g), x = ∑ k, S.vecOf φ (I k) := ⟨_, rfl⟩
  have hxj : ∀ j, (S.int fun R => φ j R * γ R) = π * x j := by
    intro j
    rw [show (fun R => φ j R * γ R) = fun R => γ R * φ j R from funext fun R => mul_comm _ _, hγ,
      ← Finset.mul_sum, hx]
    simp [Surf.vecOf]
  obtain ⟨A0, hA0⟩ : ∃ A0 : S.C → ℂ, A0 = fun R => ∑ i, (π * conj (x i)) * φ i R := ⟨_, rfl⟩
  have hA0h : ∀ P, S.HolAt 1 A0 P := fun P => by
    rw [hA0]; exact Surf.HolAt.sum _ _ fun i _ => (hφ.hol i P).const_mul _
  have hC0 : S.IsSmoothEverywhere 0 1 fun R => conj (A0 R) := fun P => (hA0h P).smoothAt.conj
  have hA0c : ∀ j, (S.int fun R => φ j R * conj (A0 R)) = π * x j := by
    intro j
    have e : (fun R => φ j R * conj (A0 R)) = fun R => ∑ i, (π * x i) * (φ j R * conj (φ i R)) := by
      funext R; rw [hA0]; simp only [map_sum, map_mul, conj_conj, conj_ofReal, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, Surf.int_sum _ _ fun i _ => (intble_mul (hsm j) fun P => (hsm i P).conj).const_mul _]
    simp_rw [Surf.int_const_mul, hφ.on]
    simp
  have hγs : S.IsSmoothEverywhere 0 1 γ := hwh.1
  obtain ⟨v, hv, hvb⟩ := (hS S).2 (fun R => γ R - conj (A0 R)) (fun P => (hγs P).sub (hC0 P)) (by
    intro b hb
    obtain ⟨c, rfl⟩ := hφ.all b hb
    have e : (fun R => (∑ j, c j • φ j) R * (γ R - conj (A0 R))) =
        fun R => ∑ j, c j * (φ j R * γ R - φ j R * conj (A0 R)) := by
      funext R
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, Surf.int_sum _ _ fun j _ =>
      ((intble_mul (hsm j) hγs).sub (intble_mul (hsm j) hC0)).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Surf.int_const_mul, Surf.int_sub (intble_mul (hsm j) hγs) (intble_mul (hsm j) hC0), hxj,
      hA0c, sub_self, mul_zero])
  have hvs : S.IsSmoothEverywhere 0 0 v := hv
  obtain ⟨A, hA⟩ : ∃ A : S.C → ℂ, A = (-1 : ℂ) • S.del 0 v + A0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : S.C → ℂ, B = (-1 : ℂ) • S.delBar₂ 0 v + (-1 : ℂ) • fun R => conj (A0 R) :=
    ⟨_, rfl⟩
  have hdv : S.IsSmoothEverywhere 1 0 (S.del 0 v) := fun P => (hv P).del
  have hdbv : S.IsSmoothEverywhere 0 1 (S.delBar₂ 0 v) := fun P => (hv P).delBar_smoothAt
  have hA0s : S.IsSmoothEverywhere 1 0 A0 := fun P => (hA0h P).smoothAt
  have hC1 : S.IsSmoothEverywhere 0 1 ((-1 : ℂ) • fun R => conj (A0 R)) := fun P => (hC0 P).const_mul (-1)
  have hcl : S.IsClosedForm A B := by
    refine ⟨hA ▸ smoothTensor_smul_add hdv hA0s (-1), hB ▸ smoothTensor_smul_add hdbv hC1 (-1), ?_⟩
    funext P
    have e1 : S.delBar₂ 1 A P = -1 * S.delBar₂ 1 (S.del 0 v) P := by
      rw [hA, show (-1 : ℂ) • S.del 0 v + A0 = fun Q => (-1) * S.del 0 v Q + A0 Q from rfl,
        Surf.delBar_add (((hv P).del.const_mul (-1)).surfaceContDiffAt_of_smoothAt 1) ((hA0h P).smoothAt.surfaceContDiffAt_of_smoothAt 1),
        Surf.delBar_const_mul, (hA0h P).delBar_eq_zero_of_holAt, add_zero]
    have e2 : S.del 1 B P = -1 * S.delBar₂ 1 (S.del 0 v) P := by
      rw [hB, show (-1 : ℂ) • S.delBar₂ 0 v + ((-1 : ℂ) • fun R => conj (A0 R)) =
          fun Q => (-1) * S.delBar₂ 0 v Q + (-1) * conj (A0 Q) from rfl,
        Surf.del_add (((hv P).delBar_smoothAt.const_mul (-1)).surfaceContDiffAt_of_smoothAt 1) (((hC0 P).const_mul (-1)).surfaceContDiffAt_of_smoothAt 1),
        Surf.del_const_mul, Surf.del_const_mul, Surf.del_delBar_eq_laplacian ((hv P).surfaceContDiffAt_of_smoothAt 2), Surf.del_conj,
        (hA0h P).delBar_eq_zero_of_holAt, map_zero, mul_zero, add_zero, Surf.lap]
    rw [e1, e2]
  have hper : ∀ R J, S.Joins R R J → exp (J A B) = 1 := by
    intro R J hJR
    obtain ⟨-, hlin, hconj, hder⟩ := (hJ S).2 R R J hJR
    have h00 : J 0 0 = 0 := by
      have e := hlin 0 0 0 0 1 (smoothTensor_zero S 1 0) (smoothTensor_zero S 0 1) (smoothTensor_zero S 1 0) (smoothTensor_zero S 0 1)
      simp only [smul_zero, add_zero, one_mul] at e
      linear_combination -e
    have e1 := hlin _ _ _ _ (-1) hdv hdbv hA0s hC1
    have e2 := hlin A0 0 0 _ 1 hA0s (smoothTensor_zero S 0 1) (smoothTensor_zero S 1 0) hC1
    simp only [one_smul, smul_zero, add_zero, zero_add, one_mul] at e2
    have e3 := hlin 0 (fun R => conj (A0 R)) 0 0 (-1) (smoothTensor_zero S 1 0) hC0 (smoothTensor_zero S 1 0)
      (smoothTensor_zero S 0 1)
    simp only [smul_zero, add_zero, h00] at e3
    have e4 := hconj A0 0
    rw [show (fun R => conj ((0 : S.C → ℂ) R)) = 0 from funext fun R => by simp] at e4
    have e5 : J A0 0 = π * ⟪x, S.vecOf φ J⟫_ℂ := by
      rw [hA0, join_sum hlin _ _ _ hsm, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RCLike.inner_apply, Surf.vecOf, PiLp.toLp_apply]
      ring
    obtain ⟨m, hm⟩ := hsy _ (AddSubgroup.subset_closure ⟨R, J, hJR, rfl⟩)
    have e6 : J A B = m * (2 * π * Complex.I) := by
      rw [hA, hB, e1, (hder v hvs).1, sub_self, e2, e3, e4, e5]
      have : (⟪x, S.vecOf φ J⟫_ℂ).im = m := by rw [hx]; exact hm
      rw [map_mul, conj_ofReal]
      have h := Complex.sub_conj ⟪x, S.vecOf φ J⟫_ℂ
      rw [this] at h
      push_cast at h
      linear_combination (π : ℂ) * h
    rw [e6, Complex.exp_int_mul_two_pi_mul_I]
  obtain ⟨u, hu, hu0, -, hub⟩ := (hE S A B hcl).2 hper
  obtain ⟨hwu, -⟩ := (hW S).2 u hu hu0
  rw [hub] at hwu
  obtain ⟨h2, hw2, -⟩ := ((hW S).1 _ _ _ hwh).2.2.2 _ _ _ hwu
  have hz : γ + B = 0 := by
    funext R
    have e := congrFun hvb R
    rw [hB]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e]
    ring
  rw [hz, add_zero] at hw2
  exact ⟨h2, ((hW S).1 _ _ _ hw2).2.1 rfl⟩

end AbcNumberFields.Torelli
