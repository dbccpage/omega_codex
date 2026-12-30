import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Series.HighestVector
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
namespace ArtinAllFields.EF.An.SmallSlope
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc RatioSeries
variable {N ℓ : ℕ} [NeZero N] (𝒱 : Weight N) {F α X : Type} [Field F] [CharZero F] [AddCommGroup X] [Module ℚ X] {n : ℤ}

theorem burnside (n0 : n ≠ 0) {P : Submodule ℚ X} (t : 𝒱.d → 𝒱.d → X) (h : ∀ m : Matrix (Fin N) (Fin N) ℤ, ∑ u, ∑ v, 𝒱.ρ (1 + n • m) u v • t u v ∈ P) (u v) : t u v ∈ P := by
  let f (i : 𝒱.d × 𝒱.d) (m : Matrix (Fin N) (Fin N) ℤ) : ℚ := (𝒱.ρ (1 + n • m) i.1 i.2 : ℤ)
  have : LinearIndependent ℤ f := Fintype.linearIndependent_iff.2 fun g z => Fintype.linearIndependent_iff.1 𝒱.indep g <| by
    refine MvPolynomial.funext_set (fun i => .range fun t : ℤ => (1 : Matrix (Fin N) (Fin N) ℤ) i.1 i.2 + n * t)
      (fun i => Set.infinite_range_of_injective fun a b => by simp [n0]) fun x hx => ?_
    choose m hm using fun i => hx i trivial
    obtain rfl := funext hm
    have := congrFun z (.of fun i j => m (i, j))
    simp only [Finset.sum_apply, Pi.smul_apply, f, zsmul_eq_mul (α := ℚ), Pi.zero_apply, ← Int.cast_mul, ← Int.cast_sum, Int.cast_eq_zero] at this
    simp only [map_sum, map_zsmul, map_zero]
    exact this
  have top := span_flip_eq_top_iff_linearIndependent.2 ((LinearIndependent.iff_fractionRing ℤ ℚ).1 this)
  have le : Submodule.span ℚ (.range (flip f)) ≤ P.comap (Fintype.linearCombination ℚ fun i : 𝒱.d × 𝒱.d => t i.1 i.2) :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun m => by
      simpa only [SetLike.mem_coe, Submodule.mem_comap, Fintype.linearCombination_apply, flip, f, Int.cast_smul_eq_zsmul, Fintype.sum_prod_type] using h m
  simpa using le (top.ge (Submodule.mem_top (x := Pi.single (u, v) 1)))

def tp (g : Matrix (Fin N) (Fin N) F) : F := ∏ i : Fin N, (g.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det ^ (𝒱.hw i - if h : i.1 + 1 < N then 𝒱.hw ⟨_, h⟩ else 0)

variable {P : Submodule ℚ (α → F)} (Y : α → Matrix (Fin N) (Fin N) F)

theorem forall_hv_mul_mem_iff_forall_tp_mul_mem (c : α → F) : (∀ v, (fun a => hv 𝒱 (Y a) v * c a) ∈ P) ↔ ∀ g : Matrix (Fin N) (Fin N) ℤ, g 0 0 ≠ 0 → (fun a => tp 𝒱 (g.map (Int.castRingHom F) * Y a) * c a) ∈ P := by
  obtain ⟨k, ne, h⟩ := 𝒱.exists_covec
  have sat {n : ℤ} (h : n ≠ 0) {x} : n • x ∈ P ↔ x ∈ P := by rw [← Int.cast_smul_eq_zsmul ℚ, P.smul_mem_iff (Int.cast_ne_zero.2 h)]
  have key (g : Matrix (Fin N) (Fin N) ℤ) : ∑ u, ∑ v, 𝒱.ρ g u v • k u • (fun a => hv 𝒱 (Y a) v * c a) = (k ⬝ᵥ 𝒱.vec) • fun a => tp 𝒱 (g.map (Int.castRingHom F) * Y a) * c a := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul (α := F)]
    rw [← mul_assoc, tp, ← h, ← hv, highestVector_mul, ← Weight.map_ρ]
    simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, map_apply, eq_intCast]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨fun m g _ => (sat ne).1 (key g ▸ sum_mem fun u _ => sum_mem fun v _ => zsmul_mem (zsmul_mem (m v) _) _), fun m v => ?_⟩
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  refine (sat (left_ne_zero_of_mul hu)).1 (burnside 𝒱 two_ne_zero (fun u v => k u • fun a => hv 𝒱 (Y a) v * c a) (fun g => ?_) u v)
  rw [key, sat ne]
  exact m _ (by rw [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul]; omega)

theorem single_mem (n0 : n ≠ 0) (Z : α → 𝒱.d) (u) : (fun a => if Z a = u then (1 : F) else 0) ∈
    Submodule.span ℚ (.range fun (m : Matrix (Fin N) (Fin N) ℤ) a => hv 𝒱 ((1 + n • m).map (Int.castRingHom F)) (Z a)) := by
  obtain ⟨v, ne⟩ := Function.ne_iff.1 𝒱.vec_ne
  rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ) |>.2 ne), Int.cast_smul_eq_zsmul]
  refine burnside 𝒱 n0 (fun u v => 𝒱.vec v • fun a => if Z a = u then (1 : F) else 0) (fun m => ?_) u v
  refine Submodule.subset_span ⟨m, funext fun a => ?_⟩
  dsimp only
  rw [← map_highestVector]
  generalize 1 + n • m = g
  simp [hv, mulVec, dotProduct]

variable {𝒱} {𝒲 : Weight N} (hw : 𝒲.hw = 𝒱.hw + Pi.single 0 ℓ)
include hw

theorem topCoefficient_eq_mul_pow (g : Matrix (Fin N) (Fin N) F) : tp 𝒲 g = tp 𝒱 g * g 0 0 ^ ℓ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
  have e (i : ℕ) (h) : 𝒲.hw ⟨i + 1, h⟩ = 𝒱.hw ⟨i + 1, h⟩ := by simp [hw]
  have e' (i : Fin n) : 𝒲.hw i.succ = 𝒱.hw i.succ := e ..
  have d : (g.submatrix (Fin.castLE (0 : Fin (n + 1)).2) (Fin.castLE (0 : Fin (n + 1)).2)).det = g 0 0 := det_fin_one _
  simp only [tp, Fin.prod_univ_succ, e, e']
  rw [d, mul_right_comm, ← pow_add, hw, Pi.add_apply, Pi.single_eq_same, Nat.sub_add_comm]
  split_ifs with h
  · have := 𝒱.highestWeightEq 0
    have := 𝒱.highestWeightEq ⟨_, h⟩
    have := 𝒱.anti (show 0 < (⟨_, h⟩ : Fin (n + 1)) from Nat.succ_pos _)
    dsimp only at *; omega
  · exact Nat.zero_le _

theorem up_mem (u) : (fun a => hv 𝒲 (Y a) u * (Y a 0 0 ^ ℓ)⁻¹) ∈
    Submodule.span ℚ (.range fun (g : 𝒱.d × (Fin N → ℤ)) a => hv 𝒱 (Y a) g.1 * (∑ i, g.2 i * (Y a i 0 / Y a 0 0)) ^ ℓ) := by
  refine (forall_hv_mul_mem_iff_forall_tp_mul_mem 𝒲 Y _).2 (fun g ne => ?_) u
  simp only [topCoefficient_eq_mul_pow hw, mul_assoc]
  refine (forall_hv_mul_mem_iff_forall_tp_mul_mem 𝒱 Y _).1 (fun v => ?_) g ne
  refine Submodule.subset_span ⟨(v, g 0), funext fun a => ?_⟩
  simp only [mul_apply, map_apply, eq_intCast, ← div_eq_mul_inv, ← div_pow, Finset.sum_div, mul_div_assoc]

theorem low_mem (y0 : ∀ a, Y a 0 0 ≠ 0) (v) : (fun a => hv 𝒱 (clr (Y a)) v * 1) ∈ Submodule.span ℚ (.range fun u a => hv 𝒲 (Y a) u * (Y a 0 0 ^ ℓ)⁻¹) := by
  set P := Submodule.span ℚ (.range fun u a => hv 𝒲 (Y a) u * (Y a 0 0 ^ ℓ)⁻¹)
  refine (forall_hv_mul_mem_iff_forall_tp_mul_mem 𝒱 _ _).2 (fun g ne => ?_) v
  have m (u) : (fun a => hv 𝒲 (clr (Y a)) u * (Y a 0 0 ^ ℓ)⁻¹) ∈ P := (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun v => RatioSeries.proj 𝒲 u v, funext fun a => by
    simp [hv_clr_eq_proj_mulVec 𝒲 (y0 a), mulVec, dotProduct, Finset.sum_mul, Rat.smul_def, mul_assoc]⟩
  convert P.smul_mem ((g 0 0 : ℚ) ^ ℓ)⁻¹ ((forall_hv_mul_mem_iff_forall_tp_mul_mem 𝒲 _ _).1 m g ne) using 1
  funext a
  have : (g.map (Int.castRingHom F) * clr (Y a)) 0 0 = g 0 0 * Y a 0 0 := by simp [mul_apply, clr, y0]
  rw [Pi.smul_apply, topCoefficient_eq_mul_pow hw, this, Rat.smul_def, mul_pow]
  have := y0 a
  have : (g 0 0 : F) ≠ 0 := Int.cast_ne_zero.2 ne
  push_cast; field_simp

omit hw in
theorem prod_int {ι O : Type} [Fintype ι] {β : ι → Type} {i : O → F} {π : F} (hq : ∀ q : ℚ, ∀ᶠ k : ℕ in .atTop, ∃ b, i b = π ^ k * q) {f : ι → α → F} {g : ∀ σ, β σ → α → F}
    (h : ∀ σ, f σ ∈ Submodule.span ℚ (.range (g σ))) : ∀ᶠ k : ℕ in .atTop, ∃ (n : ℕ) (u : Fin n → ∀ σ, β σ) (c : Fin n → O), ∀ a, π ^ k * ∏ σ, f σ a = ∑ m, i (c m) * ∏ σ, g σ (u m σ) a := by
  classical
  have : ∏ σ, f σ ∈ Submodule.span ℚ (.range fun u : ∀ σ, β σ => ∏ σ, g σ (u σ)) := by
    choose c h using fun σ => Finsupp.mem_span_range_iff_exists_finsupp.1 (h σ)
    simp only [← h, Finsupp.sum, Finset.prod_univ_sum, Finset.prod_smul]
    exact sum_mem fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  obtain ⟨n, q, v, e⟩ := Submodule.mem_span_set'.1 this
  choose u hu using fun m => (v m).2
  filter_upwards [Filter.eventually_all.2 fun m => hq (q m)] with k h
  choose c h using h
  exact ⟨n, u, c, fun a => by rw [← Finset.prod_apply, ← e]; simp [h, ← hu, Finset.mul_sum, mul_assoc, Rat.smul_def]⟩

end ArtinAllFields.EF.An.SmallSlope
