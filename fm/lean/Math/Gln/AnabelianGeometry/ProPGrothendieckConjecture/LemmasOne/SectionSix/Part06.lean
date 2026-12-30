import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part04

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
theorem r_sa {H K : Type} [AddCommGroup H] [Field K] [CharZero K] {A : Set H} (f : H →+ K) (h : ∀ x ∈ A, f x = 0) {x} (o : ∃ N : ℤ, N ≠ 0 ∧ N • x ∈ AddSubgroup.closure A) : f x = 0 := by
  obtain ⟨N, n, o⟩ := o
  simpa [n] using (AddSubgroup.closure_le f.ker).2 h o
variable {k K Z Z' E I I' : Type} [Field k] [CharZero k] [Field K] [CharZero K] [AddCommGroup Z] [Module k Z] [AddCommGroup Z'] [Module k Z'] [AddCommGroup E] [Module k E] {J : I → Z →ₗ[k] E} {J' : I' → E →ₗ[k] Z'}
omit [CharZero k] in
theorem r_par {L L' : Z' →+ K} {z z' : Z} {A B A' B' : I' → K} {p q p' q' : I → K} (f : ∀ i j, L (J' j (J i z)) = A j * q i - B j * p i ∧ L' (J' j (J i z)) = A' j * q i - B' j * p i)
    (f' : ∀ i j, L (J' j (J i z')) = A j * q' i - B j * p' i ∧ L' (J' j (J i z')) = A' j * q' i - B' j * p' i) (d : ∀ i i', q i * p' i' - p i * q' i' = 0) {u u' j j'} (a : ∃ N : ℤ, N ≠ 0 ∧ N • u ∈ AddSubgroup.closure (Set.range J'))
    (a' : ∃ N : ℤ, N ≠ 0 ∧ N • u' ∈ AddSubgroup.closure (Set.range J')) (c : ∃ N : ℤ, N ≠ 0 ∧ N • j ∈ AddSubgroup.closure (Set.range J)) (c' : ∃ N : ℤ, N ≠ 0 ∧ N • j' ∈ AddSubgroup.closure (Set.range J)) :
    L (u (j z)) * L' (u' (j' z')) = L (u (j' z')) * L' (u' (j z)) := by
  let D := fun (u u' : E →ₗ[k] Z') (j j' : Z →ₗ[k] E) => L (u (j z)) * L' (u' (j' z')) - L (u (j' z')) * L' (u' (j z))
  refine sub_eq_zero.1 (r_sa (.mk' (D · u' j j') fun _ _ => by simp only [D, LinearMap.add_apply, map_add]; ring) ?_ a)
  rintro _ ⟨s, rfl⟩
  refine r_sa (.mk' (D (J' s) · j j') fun _ _ => by simp only [D, LinearMap.add_apply, map_add]; ring) ?_ a'
  rintro _ ⟨s', rfl⟩
  refine r_sa (.mk' (D (J' s) (J' s') · j') fun _ _ => by simp only [D, LinearMap.add_apply, map_add]; ring) ?_ c
  rintro _ ⟨i, rfl⟩
  refine r_sa (.mk' (D (J' s) (J' s') (J i) ·) fun _ _ => by simp only [D, LinearMap.add_apply, map_add]; ring) ?_ c'
  rintro _ ⟨i', rfl⟩
  simp only [D, AddMonoidHom.mk'_apply, f, f']
  linear_combination (B s * A' s' - A s * B' s') * d i i'
omit [CharZero k] in
theorem r_van [Fintype I] {L : Z' →+ K} {z : Z} {A B : I' → K} {p q : I → K} (f : ∀ i j, L (J' j (J i z)) = A j * q i - B j * p i) {m : I → ℤ} (h : ∑ i, m i • p i = 0) (h' : ∑ i, m i • q i = 0) {u}
    (a : ∃ N : ℤ, N ≠ 0 ∧ N • u ∈ AddSubgroup.closure (Set.range J')) : L (u ((∑ i, m i • J i) z)) = 0 := by
  refine r_sa (.mk' (fun u : E →ₗ[k] Z' => L (u _)) fun _ _ => L.map_add _ _) ?_ a
  rintro _ ⟨j, rfl⟩
  simp only [AddMonoidHom.mk'_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, f, smul_sub, ← mul_smul_comm, Finset.sum_sub_distrib, ← Finset.mul_sum, h, h', mul_zero, sub_zero]
theorem r_inj [Fintype I] [Fintype I'] [DecidableEq I] {P : I → E →ₗ[k] Z} {x : I' → E →ₗ[k] Z} {N : ℕ} (n : N ≠ 0) (jj : ∀ s t, J s ∘ₗ P t = if s = t then N • LinearMap.id else 0) (h : ∀ i z, N • x i z = ∑ s, P s (J s (x i z)))
    (m : I' → ℤ) (o : ∑ i, m i • ∑ s, (J s ∘ₗ x i) ∘ₗ J s = 0) : ∑ i, m i • x i = 0 := LinearMap.ext fun z => by
  have tf : ∀ {V : Type} [AddCommGroup V] [Module k V] (v : V), N • v = 0 → v = 0 := fun v q => (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 n : (N : k) ≠ 0)).1 ((Nat.cast_smul_eq_nsmul _ _ _).trans q)
  have e : ∀ t, ∑ i, m i • J t (x i z) = 0 := fun t => tf _ (by
    refine Eq.trans ?_ (LinearMap.congr_fun o (P t z))
    rw [Finset.smul_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_eq_single t (fun s _ q => by simp [show J s (P t z) = 0 by simpa [q] using LinearMap.congr_fun (jj s t) z]) (by simp)]
    simp [show J t (P t z) = N • z by simpa using LinearMap.congr_fun (jj t t) z])
  refine tf _ ?_
  rw [LinearMap.sum_apply, Finset.smul_sum, Finset.sum_congr rfl fun i _ => show _ = ∑ s, P s (m i • J s (x i z)) by rw [LinearMap.smul_apply, smul_comm, h, Finset.smul_sum]; simp, Finset.sum_comm]
  exact Finset.sum_eq_zero fun s _ => by rw [← map_sum, e, map_zero]
theorem r_sol {A B p q p' q' δ : K} (e : q * p' - p * q' = δ) (d : δ ≠ 0) : A = p' / δ * (A * q - B * p) + -p / δ * (A * q' - B * p') ∧ B = q' / δ * (A * q - B * p) + -q / δ * (A * q' - B * p') := by
  constructor <;> field_simp <;> rw [← e] <;> ring
theorem r_lin {A : Type} [CommRing A] [Fintype I] (f : A →+ K) {m : I → ℤ} {x : I → A} {c : Fin 2 → A} {y : Fin 2 → I → A} (h : ∀ i, x i = ∑ s, c s * y s i) (o : ∀ s, ∑ i, m i • y s i = 0) (w) : ∑ i, m i • f (x i * w) = 0 := by
  have : ∑ i, m i • x i = 0 := by simp only [h, Fin.sum_univ_two, smul_add, ← mul_smul_comm, Finset.sum_add_distrib, ← Finset.mul_sum, o, mul_zero, add_zero]
  simpa only [Finset.sum_mul, smul_mul_assoc, map_sum, map_zsmul, zero_mul, map_zero] using congrArg (fun x => f (x * w)) this
end ProPGrothendieck.ProPGrothendieckLemmas
