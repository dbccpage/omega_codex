import Gln.AbelianVarieties.MumfordTate.TateForms.Valuations.AdditionLawBounds.ValuationBounds
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.KernelModuloLevel

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem size_int_iff {F : Type} [Field F] [NumberField F] (x : F) : IsIntegral ℤ x ↔
    ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      v.adicAbv (K := F) (b := 2) one_lt_two x ≤ 1 := by
  constructor
  · intro h v
    exact v.adicAbv_coe_le_one (K := F) one_lt_two (⟨x, h⟩ : 𝓞 F)
  · intro h
    obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := 𝓞 F) F x (fun v => by
        have h1 : v.adicAbvDef (K := F) (b := 2) one_lt_two x ≤ 1 := by exact_mod_cast h v
        exact (WithZeroMulInt.toNNReal_le_one_iff one_lt_two).1 h1)
    exact y.isIntegral_coe

theorem size_core (ι : Type) [Fintype ι] : ∃ e : ℕ, ∀ (F : IntermediateField ℚ ℂ) [NumberField F]
    (A : ℝ) (D n M : ℕ) (y d : (Fin n → ℤ) → ι → ℂ)
    (W : ι → ι → ι → ι → ℂ) (B : ι → ι → ι → ι → ι → ι → ℂ) (Nu : ι → ι → ℂ) (j : ι),
    D ≠ 0 → 1 ≤ A → M ≠ 0 → (∀ x i, y x i ∈ F) → (∀ x i, d x i ∈ F) →
    (∀ i j p q, W i j p q ∈ F) → (∀ i j p q r s, B i j p q r s ∈ F) → (∀ i p, Nu i p ∈ F) →
    (∀ i j p q, IsSmallAlgebraicInteger A (D * W i j p q)) → (∀ i j p q r s, IsSmallAlgebraicInteger A (D * B i j p q r s)) →
    (∀ i p, IsSmallAlgebraicInteger A (D * Nu i p)) → y 0 j ≠ 0 → IsSmallAlgebraicInteger A (D * (y 0 j)⁻¹) → (∀ i, IsSmallAlgebraicInteger A (D * d 0 i)) →
    (∀ x, ∃ i, y x i ≠ 0) → (∀ x l, y (x + M • l) = y x ∧ d (x + M • l) = d x) →
    (∀ x i j, d x i * y x j - y x i * d x j = ∑ p, ∑ q, W i j p q * (y x p * y x q)) →
    (∀ x i, y x i ^ 4 = ∑ p, Nu i p * y (x + x) p) →
    (∀ x x' i j, y (x + x') i * y (x - x') j
      = ∑ p, ∑ q, ∑ r, ∑ s, B i j p q r s * (y x p * y x q * (y x' r * y x' s))) →
    (∀ x x' i j, 2 * d (x + x') i * y (x - x') j = ∑ p, ∑ q, ∑ r, ∑ s, B i j p q r s *
      ((d x p * y x q + y x p * d x q) * (y x' r * y x' s)
        + y x p * y x q * (d x' r * y x' s + y x' r * d x' s))) →
    ∀ x i, IsSmallAlgebraicInteger (D ^ e * (2 * A) ^ e) (D ^ e * y x i) ∧
      IsSmallAlgebraicInteger (D ^ e * (4 * M * (2 * A) ^ e)) (D ^ e * (2 * M * d x i)) := by
  obtain ⟨e, he⟩ := val_bounds ι
  refine ⟨e, ?_⟩
  intro F _ A D n M y d W B Nu j hD hA hM my md mW mB mN sW sB sN hj sj sd nz per wr nu fe fd x i
  have key : ∀ (v : AbsoluteValue F ℝ) (θ A' : ℝ), 1 ≤ θ → 1 ≤ A' →
      (∀ a b, v (a + b) ≤ θ * max (v a) (v b)) → (∀ z : F, IsSmallAlgebraicInteger A (D * (z : ℂ)) → v z ≤ A') →
      v ⟨y x i, my x i⟩ ≤ (θ * A') ^ e ∧ v (2 * M * ⟨d x i, md x i⟩) ≤ 4 * M * (θ * A') ^ e ∧
      (θ = 1 → v (2 * M * ⟨d x i, md x i⟩) ≤ A' ^ e) := by
    intro v θ A' hθ hA' tri hv
    refine he F v θ A' n M (fun x i => ⟨y x i, my x i⟩) (fun x i => ⟨d x i, md x i⟩)
      (fun i j p q => ⟨W i j p q, mW ..⟩) (fun i j p q r s => ⟨B i j p q r s, mB ..⟩)
      (fun i p => ⟨Nu i p, mN ..⟩) hθ hA' hM tri (fun _ _ _ _ => hv _ (sW ..))
      (fun _ _ _ _ _ _ => hv _ (sB ..)) (fun _ _ => hv _ (sN ..)) ⟨j, ?_⟩ (fun _ => hv _ (sd ..))
      ?_ ?_ ?_ ?_ ?_ ?_ x i
    · have h1 := hv (⟨y 0 j, my 0 j⟩ : F)⁻¹ sj
      have h2 : 0 < v ⟨y 0 j, my 0 j⟩ := v.pos (fun h => hj (congrArg Subtype.val h))
      rw [map_inv₀, inv_le_iff_one_le_mul₀ h2] at h1
      exact h1
    · intro x
      obtain ⟨i, hi⟩ := nz x
      exact ⟨i, fun h => hi (congrArg Subtype.val h)⟩
    · intro x l
      exact ⟨funext fun i => Subtype.ext (congrFun (per x l).1 i),
        funext fun i => Subtype.ext (congrFun (per x l).2 i)⟩
    · intro x i j
      apply F.val.injective
      simp only [map_sum, map_mul, map_sub]
      exact wr x i j
    · intro x i
      apply F.val.injective
      simp only [map_sum, map_mul, map_pow]
      exact nu x i
    · intro x x' i j
      apply F.val.injective
      simp only [map_sum, map_mul]
      exact fe x x' i j
    · intro x x' i j
      apply F.val.injective
      simp only [map_sum, map_mul, map_add, map_ofNat]
      exact fd x x' i j
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hD
  have toC : ∀ z : F, IsIntegral ℤ z ↔ IsIntegral ℤ (z : ℂ) := fun z =>
    (isIntegral_algHom_iff (F.val.toRingHom.toIntAlgHom) F.val.injective).symm
  have fin : IsIntegral ℤ ((D : F) ^ e * ⟨y x i, my x i⟩) ∧
      IsIntegral ℤ ((D : F) ^ e * (2 * M * ⟨d x i, md x i⟩)) := by
    rw [size_int_iff, size_int_iff, ← forall_and]
    intro w
    set v := w.adicAbv (K := F) (b := 2) one_lt_two with hv
    have p0 : 0 < v (D : F) := v.pos (by exact_mod_cast hD)
    have p1 : v (D : F) ≤ 1 := (size_int_iff _).1 (by exact_mod_cast isIntegral_algebraMap (R := ℤ) (A := F) (x := (D : ℤ))) w
    obtain ⟨k1, -, k2⟩ := key v 1 (v D)⁻¹ le_rfl ((one_le_inv₀ p0).2 p1)
      (fun a b => by rw [one_mul]; exact w.isNonarchimedean_adicAbv one_lt_two a b)
      (fun z hz => by
        have h1 : v (D * z) ≤ 1 := (size_int_iff _).1 ((toC _).2 (by simpa using hz.1)) w
        rw [map_mul] at h1
        rw [← mul_one (v D)⁻¹, le_inv_mul_iff₀ p0]
        exact h1)
    have k3 := k2 rfl
    rw [one_mul] at k1
    have h5 : v (D : F) ^ e * (v D)⁻¹ ^ e = 1 := by rw [← mul_pow, mul_inv_cancel₀ p0.ne', one_pow]
    constructor
    · rw [map_mul, map_pow, ← h5]; gcongr
    · rw [map_mul, map_pow, ← h5]; gcongr
  have inf : ∀ σ : ℂ ≃+* ℂ, ‖σ (y x i)‖ ≤ (2 * A) ^ e ∧
      ‖σ (2 * M * d x i)‖ ≤ 4 * M * (2 * A) ^ e := by
    intro σ
    obtain ⟨k1, k2, -⟩ := key (NumberField.place ((σ : ℂ →+* ℂ).comp F.val.toRingHom)) 2 A
      one_le_two hA
      (fun a b => ((AbsoluteValue.add_le _ a b).trans (by
        rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))))
      (fun z hz => by
        have h1 := hz.2 σ
        rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h1
        exact le_trans (le_mul_of_one_le_left (norm_nonneg (σ z)) hD1) h1)
    exact ⟨k1, k2⟩
  refine ⟨⟨(toC _).1 fin.1, fun σ => ?_⟩, ⟨(toC _).1 fin.2, fun σ => ?_⟩⟩
  · rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    gcongr; exact (inf σ).1
  · rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    gcongr; exact (inf σ).2

theorem size_finite {α : Type} {M : ℕ} (hM : M ≠ 0) (f : (Fin n → ℤ) → α)
    (h : ∀ x l, f (x + M • l) = f x) : (Set.range f).Finite := by
  refine ((Set.Finite.pi' (fun _ : Fin n => Set.finite_Ico (0 : ℤ) M)).image f).subset ?_
  rintro _ ⟨x, rfl⟩
  have hM' : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  refine ⟨fun a => x a % M, fun a => ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩, ?_⟩
  rw [← h _ (fun a => x a / M)]
  congr 1
  funext a
  simp [Int.emod_add_mul_ediv]

noncomputable def ThetaSystem₂.sizeVal (T : ThetaSystem₂ X g ι) (k : Option (Fin g)) (i : ι) (x : Fin n → ℂ) : ℂ :=
  k.elim (T.Y i x 0) fun k => pd k (T.Y i x) 0

theorem ThetaSystem₂.size_fin (T : ThetaSystem₂ X g ι) {N : ℕ} (hN : N ≠ 0) (k i) :
    (Set.range fun m => T.sizeVal k i (rq N m)).Finite :=
  size_finite (M := 8 * N ^ 2) (by positivity) _ fun x l => by
    simp only [ThetaSystem₂.sizeVal, T.periodic hN]

theorem ThetaSystem₂.size_alg [NumberField K] (T : ThetaSystem₂ X g ι) {N : ℕ} (hN : N ≠ 0) (k i m) :
    IsIntegral ℚ (T.sizeVal k i (rq N m)) := by
  have : Countable K := Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.toEquiv.symm
  have h := (orbit_deg (F := K) (x := T.sizeVal k i (rq N m)) (T.size_fin hN k i).toFinset
    (fun γ => by
      obtain ⟨U, -, hU⟩ := T.law γ N hN
      rw [Set.Finite.mem_toFinset]
      refine ⟨U *ᵥ m, ?_⟩
      cases k with
      | none => exact (hU m i).symm
      | some k => exact (T.law_deriv γ hN hU m i k).symm)).1
  exact isIntegral_trans _ h

theorem rationalVector_zero (N : ℕ) : rq N (0 : Fin n → ℤ) = 0 := by funext a; simp [rq]
theorem rationalVector_add (N : ℕ) (x y : Fin n → ℤ) : rq N (x + y) = rq N x + rq N y := by
  funext a; simp [rq, add_div]
theorem rationalVector_sub (N : ℕ) (x y : Fin n → ℤ) : rq N (x - y) = rq N x - rq N y := by
  funext a; simp [rq, sub_div]

theorem ThetaSystem₂.size [NumberField K] (T : ThetaSystem₂ X g ι) : ∃ (δ : ℕ) (H : ℝ), δ ≠ 0 ∧ 1 ≤ H ∧
    ∀ N : ℕ, N ≠ 0 → ∀ m i, IsSmallAlgebraicInteger H (δ * T.Y i (rq N m) 0) ∧
      ∀ k, IsSmallAlgebraicInteger (H * N ^ 2) (δ * N ^ 2 * pd k (T.Y i (rq N m)) 0) := by
  obtain ⟨e, he⟩ := size_core ι
  obtain ⟨j, hj⟩ := T.nz 0
  have hK : ∀ z : K, IsAlgebraic ℚ (z : ℂ) := fun z =>
    ((Algebra.IsIntegral.isIntegral (R := ℚ) z).map K.val).isAlgebraic
  have h0 : ∀ k i, IsAlgebraic ℚ (T.sizeVal k i 0) := fun k i => by
    have := (T.size_alg one_ne_zero k i 0).isAlgebraic
    rwa [rationalVector_zero] at this
  obtain ⟨D, A, hD, hA, hs⟩ := exists_common_denominator_small_family
    (J := (Fin g × ι × ι × ι × ι) ⊕ (ι × ι × ι × ι × ι × ι) ⊕ (ι × ι) ⊕ Unit ⊕ (Fin g × ι))
    (x := Sum.elim (fun a => (T.W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 : ℂ))
      (Sum.elim (fun a => (T.B a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 : ℂ))
      (Sum.elim (fun a => (T.Nu a.1 a.2 : ℂ)) (Sum.elim (fun _ => (T.Y j 0 0)⁻¹)
        (fun a => pd a.1 (T.Y a.2 0) 0)))))
    (by
      rintro (a | a | a | a | a)
      · exact hK _
      · exact hK _
      · exact hK _
      · exact (h0 none j).inv
      · exact h0 (some a.1) a.2)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hD
  have hH : (1 : ℝ) ≤ D ^ e * (2 * A) ^ e :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) (one_le_pow₀ (by linarith))
  refine ⟨16 * D ^ e, 32 * (D ^ e * (2 * A) ^ e), by positivity, by linarith, ?_⟩
  intro N hN m i
  let S : Set ℂ := ⋃ p : Option (Fin g) × ι, Set.range fun m => T.sizeVal p.1 p.2 (rq N m)
  have hS : Finite S := Set.finite_iUnion fun p => T.size_fin hN p.1 p.2
  have f1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin (by
      intro z hz
      obtain ⟨p, m, rfl⟩ := Set.mem_iUnion.1 hz
      exact T.size_alg hN _ _ _)
  let F : IntermediateField ℚ ℂ := K ⊔ IntermediateField.adjoin ℚ S
  have f2 : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_sup _ _
  have : NumberField F := ⟨⟩
  have mK : ∀ z : K, (z : ℂ) ∈ F := fun z => (le_sup_left : K ≤ F) z.2
  have mS : ∀ k i m, T.sizeVal k i (rq N m) ∈ F := fun k i m =>
    (le_sup_right : _ ≤ F) (IntermediateField.subset_adjoin ℚ S
      (Set.mem_iUnion.2 ⟨(k, i), m, rfl⟩))
  have hM : 8 * N ^ 2 ≠ 0 := by positivity
  have s0 : IsSmallAlgebraicInteger A ((D : ℂ) * 0) := by
    rw [mul_zero]; exact ⟨isIntegral_zero, fun σ => by simp; linarith⟩
  have hj' : T.Y j (rq N 0) 0 ≠ 0 := by rwa [rationalVector_zero]
  have sj : IsSmallAlgebraicInteger A (D * (T.Y j (rq N 0) 0)⁻¹) := by
    rw [rationalVector_zero]; exact hs (.inr (.inr (.inr (.inl ()))))
  have nu : ∀ x i, T.Y i (rq N x) 0 ^ 4 = ∑ p, (T.Nu i p : ℂ) * T.Y p (rq N (x + x)) 0 := by
    intro x i; rw [rationalVector_add, T.null, add_zero]
  have fe : ∀ x x' i j, T.Y i (rq N (x + x')) 0 * T.Y j (rq N (x - x')) 0
      = ∑ p, ∑ q, ∑ r, ∑ s, (T.B i j p q r s : ℂ) * (T.Y p (rq N x) 0 * T.Y q (rq N x) 0 *
        (T.Y r (rq N x') 0 * T.Y s (rq N x') 0)) := by
    intro x x' i j; rw [rationalVector_add, rationalVector_sub, ← T.fe, add_zero, sub_zero]
  constructor
  · have h := (he F A D n (8 * N ^ 2) (fun x i => T.Y i (rq N x) 0) (fun _ _ => 0)
      (fun _ _ _ _ => 0) (fun i j p q r s => T.B i j p q r s) (fun i p => T.Nu i p) j hD hA hM
      (fun x i => mS none i x) (fun _ _ => F.zero_mem) (fun _ _ _ _ => F.zero_mem)
      (fun _ _ _ _ _ _ => mK _) (fun _ _ => mK _) (fun _ _ _ _ => s0)
      (fun i j p q r s => hs (.inr (.inl (i, j, p, q, r, s))))
      (fun i p => hs (.inr (.inr (.inl (i, p))))) hj' sj (fun _ => s0) (fun x => T.nz _)
      (fun x l => ⟨by simp only [T.periodic hN], rfl⟩) (by simp) nu fe (by simp) m i).1
    have h2 := ((isSmallAlgebraicInteger_natCast 16).mul h).mono (H' := 32 * (D ^ e * (2 * A) ^ e)) (by push_cast; linarith)
    convert h2 using 1
    push_cast; ring
  · intro k
    have h := (he F A D n (8 * N ^ 2) (fun x i => T.Y i (rq N x) 0)
      (fun x i => pd k (T.Y i (rq N x)) 0)
      (fun i j p q => T.W k i j p q) (fun i j p q r s => T.B i j p q r s) (fun i p => T.Nu i p)
      j hD hA hM
      (fun x i => mS none i x) (fun x i => mS (some k) i x) (fun _ _ _ _ => mK _)
      (fun _ _ _ _ _ _ => mK _) (fun _ _ => mK _) (fun i j p q => hs (.inl (k, i, j, p, q)))
      (fun i j p q r s => hs (.inr (.inl (i, j, p, q, r, s))))
      (fun i p => hs (.inr (.inr (.inl (i, p))))) hj' sj
      (fun i => by rw [rationalVector_zero]; exact hs (.inr (.inr (.inr (.inr (k, i))))))
      (fun x => T.nz _)
      (fun x l => ⟨by simp only [T.periodic hN], by simp only [T.periodic hN]⟩)
      (fun x i j => T.wr k i j _ _) nu fe
      (fun x x' i j => by rw [rationalVector_add, rationalVector_sub]; exact T.partialDeriv_additionFormula k i j _ _) m i).2
    convert h using 1
    · push_cast; ring
    · push_cast; ring

end MumfordTateTateForms
