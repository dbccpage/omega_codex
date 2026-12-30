import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TranslationOfFunctions

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module LinearMap
section
variable {K : Type} [Field K]
theorem r2_dec {X I : Type} [AddCommGroup X] [Module K X] [Module.Finite K X] [Fintype I] {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (g : ∀ i, M i →ₗ[K] X) (f : ∀ i, X →ₗ[K] M i) (s : ∀ x, ∑ i, g i (f i x) = x) (r : ∀ i m, f i (g i m) = m) (T : End K X) (S : ∀ i, End K (M i)) (c : ∀ i m, T (g i m) = g i (S i m)) :
    trace K X T = ∑ i, trace K (M i) (S i) := by
  have fi : ∀ i, Module.Finite K (M i) := fun i => .of_injective (g i) (Function.LeftInverse.injective (r i))
  have e : T = ∑ i, (T ∘ₗ g i) ∘ₗ f i := LinearMap.ext fun x => by
    simp only [LinearMap.sum_apply, comp_apply, ← map_sum, s]
  conv_lhs => rw [e]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_comp_comm']
  exact congrArg _ (LinearMap.ext fun m => by simp [c, r])
theorem trace_eq_sum_and_finrank_eq_of_charpoly [Infinite K] {E : Type} [AddCommGroup E] [Module K E] [Module.Finite K E] (T : End K E) {n : ℕ} (z : Fin n → K) (h : ∀ a, LinearMap.det (a • 1 - T) = ∏ i, (a - z i)) :
    trace K E T = ∑ i, z i ∧ finrank K E = n := by
  have e : T.charpoly = ∏ i, (Polynomial.X - Polynomial.C (z i)) := Polynomial.funext fun a => by
    rw [LinearMap.eval_charpoly]
    exact (h a).trans (by simp [Polynomial.eval_prod])
  refine ⟨?_, ?_⟩
  · rw [trace_eq_matrix_trace K (Module.finBasis K E), Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix, e, Polynomial.prod_X_sub_C_nextCoeff, neg_neg]
  · rw [← T.charpoly_natDegree, e, Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp
theorem r2_o1 [IsAlgClosed K] [CharZero K] {A : Type} [CommGroup A] [Finite A] [DecidableEq A] [Fintype (A →* Kˣ)] (a : A) : ∑ ψ : A →* Kˣ, ((ψ a : Kˣ) : K) = if a = 1 then (Nat.card A : K) else 0 := by
  have : NeZero (Monoid.exponent A) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  split_ifs with h
  · subst h
    simp [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A K, Nat.card_eq_fintype_card]
  · obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A K h
    have e : ((χ a : Kˣ) : K) * ∑ ψ : A →* Kˣ, ((ψ a : Kˣ) : K) = ∑ ψ : A →* Kˣ, ((ψ a : Kˣ) : K) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft χ) _ _ fun ψ => by simp
    exact (mul_eq_zero.1 (show (((χ a : Kˣ) : K) - 1) * _ = 0 by rw [sub_mul, e, one_mul, sub_self])).resolve_left (sub_ne_zero.2 fun z => hχ (Units.ext z))
end
theorem r2_cnt {G R ι : Type} [Group G] [Fintype G] [CommRing R] (φ : G →* G) (S : Finset ι) (a : ι → R) (g : ι → G) {r : ℕ} (c : Fin r → G) (x₀ : G) (q : R)
    (H : ∀ y : G, q * (Nat.card {j // y * x₀ * (φ y)⁻¹ * c j = 1} : R) = ∑ h ∈ S, a h * (Nat.card {z : G // z⁻¹ * (y * x₀ * (φ y)⁻¹) * φ z * g h = 1} : R)) :
    ∃ s : R, q * (Nat.card {j // ∃ y, c j * (y * x₀ * (φ y)⁻¹) = 1} : R) = Fintype.card G * s := by
  classical
  let P : G → Prop := fun x => ∃ y, x = y * x₀ * (φ y)⁻¹
  have hP : ∀ z x, P (z * x * (φ z)⁻¹) ↔ P x := fun z x => ⟨fun ⟨y, e⟩ => ⟨z⁻¹ * y, by
    have := congrArg (fun w => z⁻¹ * w * φ z) e
    simpa [mul_assoc] using this⟩, fun ⟨y, e⟩ => ⟨z * y, by rw [e, map_mul, mul_inv_rev]; group⟩⟩
  have cd : ∀ {α : Type} [Fintype α] (p : α → Prop), (Nat.card {j // p j} : R) = ∑ j, if p j then 1 else 0 := fun p => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  let e : G → R := fun x => if P x then 1 else 0
  have sg : ∀ (t : G) (p : G → Prop), (∀ x, p x ↔ x = t) → ∑ x, e x * (if p x then 1 else 0) = e t := fun t p h => by
    rw [Finset.sum_eq_single t (fun b _ n => by rw [if_neg (mt (h b).1 n), mul_zero]) (fun n => (n (Finset.mem_univ t)).elim), if_pos ((h t).2 rfl), mul_one]
  have H' : ∀ x, e x * (q * ∑ j, if x * c j = 1 then 1 else 0) = e x * ∑ h ∈ S, a h * ∑ z, if z⁻¹ * x * φ z * g h = 1 then 1 else 0 := fun x => by
    by_cases m : P x
    · obtain ⟨y, rfl⟩ := m
      have := H y
      simp only [cd] at this
      rw [this]
    · simp [e, m]
  have L := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => H' x
  refine ⟨∑ h ∈ S, a h * e (g h)⁻¹, ?_⟩
  have l0 : (Nat.card {j // ∃ y, c j * (y * x₀ * (φ y)⁻¹) = 1} : R) = ∑ j, e (c j)⁻¹ := by
    rw [cd]
    refine Finset.sum_congr rfl fun j _ => ?_
    have k : (∃ y, c j * (y * x₀ * (φ y)⁻¹) = 1) ↔ P (c j)⁻¹ := exists_congr fun y => mul_eq_one_iff_inv_eq
    by_cases w : P (c j)⁻¹
    · rw [if_pos (k.2 w)]; exact (if_pos w).symm
    · rw [if_neg (mt k.1 w)]; exact (if_neg w).symm
  rw [l0]
  have l1 : ∑ x, e x * (q * ∑ j, if x * c j = 1 then 1 else 0) = q * ∑ j, e (c j)⁻¹ := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sg (c j)⁻¹ (fun x => x * c j = 1) fun x => mul_eq_one_iff_eq_inv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
  have l2 : ∑ x, e x * ∑ h ∈ S, a h * ∑ z, (if z⁻¹ * x * φ z * g h = 1 then 1 else 0) = Fintype.card G * ∑ h ∈ S, a h * e (g h)⁻¹ := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun z _ => show ∑ x, e x * (a h * if z⁻¹ * x * φ z * g h = 1 then 1 else 0) = a h * e (g h)⁻¹ by
      rw [show e (g h)⁻¹ = e (z * (g h)⁻¹ * (φ z)⁻¹) from if_congr (hP z _).symm rfl rfl, ← sg (z * (g h)⁻¹ * (φ z)⁻¹) (fun x => z⁻¹ * x * φ z * g h = 1) fun x => ⟨fun k => by
        have := congrArg (fun w => z * w * (g h)⁻¹ * (φ z)⁻¹) k
        simpa [mul_assoc] using this, fun k => by subst k; group⟩, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _]
    simp
  rw [← l1, L, l2]
end ProPGrothendieck.SO.A.B
