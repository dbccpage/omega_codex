import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.RankinSelbergPole
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
open Cv
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
open B2 Filter Topology
section
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka ℂ} {pi : P ka K → Kˣ} {sq : ℂ}
theorem WhittakerTranslateFrame.off (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S : Finset (P ka K)} {A : Sat ka K ℂ} (hS : S.Nonempty) (hc : Cusp k sq (sS S) A) : ∃ V, V ∉ S := by
  by_contra h
  push Not at h
  obtain ⟨B, B', -, -, -, h4⟩ := E.p.r3 ka K ℂ gen K0 om ψ k E.fr sq S A E.sq hS hc k A hc
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset B'.toFinset
  have := (h4 (z / sq ^ 2)).2 fun V hV => absurd (mem_valuationSubring_set_iff.2 (h V)) hV
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 E.sq_ne)] at this
  exact hz (Multiset.mem_toFinset.2 this)
theorem WhittakerTranslateFrame.tendsto_norm_sq_mul_pow_zero (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S N x} {A : Sat ka K ℂ} (hx : x ∈ S) (hc : Cusp (k + 1) sq (sS S) A) {φ W : Fam ka K (k + 1) → ℂ} (h1 : IsCuspFormWithoutCentralCharacter N φ)
    (h2 : ∀ V, V ∉ S → N V = 0 ∧ EigAt sq φ V (A V)) (hW : IsWhittakerFunction₂ om ψ φ W) (g : Fam ka K (k + 1)) (hg : ∀ V, g V = if V ∈ S then 1 else tp pi (t0 k K0) V) :
    Tendsto (fun m : ℕ => ‖W (g * Pi.mulSingle x (Lo.pw (pi x) (Pi.single 0 (m : ℤ))))‖ ^ 2 *
      ((Nat.card (Lo.κ x.1) : ℝ) ^ k / Nat.card (Lo.κ x.1)) ^ m) atTop (𝓝 0) := by
  have hS : S.Nonempty := ⟨x, hx⟩
  have := E.fr.1
  have hq : (0 : ℝ) < Nat.card ka := by exact_mod_cast Nat.card_pos
  obtain ⟨V₀, hV₀⟩ := E.off hS hc
  obtain ⟨C, d₀, hC⟩ := E.w_bound h1 hW (E.bdd h1 (h2 _ hV₀).1 (h2 _ hV₀).2 (E.cusp_ne hc hV₀).2 (E.map_conj_satake_eq_map_inv hS hc hV₀))
  obtain ⟨Q, r, n₁, c, c0, hL⟩ := E.exists_LS_mul_inv_recurrence_eq_const hS hc
  have hE : IsHeckeEigenOffSet sq S N φ A := ⟨au_top_of_isC0_of_adelic_cst E.cst h1, fun V hV => ⟨(h2 V hV).1, (E.cusp_ne hc hV).2, (h2 V hV).2⟩⟩
  have : ∀ V, ∃ s : (Fin (k + 1) → ℤ) → ℂ, V ∉ S → SymmetricFunctionAlgebra.IsSch (A V) s := fun V => by
    by_cases h : V ∈ S
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨s, hs⟩ := (E.p.se ℂ _ _ (E.cusp_ne hc h).1 (E.cusp_ne hc h).2).exists
      exact ⟨s, fun _ => hs⟩
  choose s hs using this
  let Pa : (Fin (k + 1) → B.HDiv ka K) → ℂ := fun a => ∏ᶠ (V) (_ : V ∉ S), s V (fun i => a i V) * (starRingEnd ℂ) (s V fun i => a i V)
  have eu : ∀ n : ℕ, ∃ X : Finset (Fin (k + 1) → B.HDiv ka K), (∀ a ∈ X, (∀ i, Off S (a i)) ∧ hd a (k + 1) = n) ∧ ‖PartialLSeriesCoeff S (A.mul A.inv) n‖ ≤ ∑ a ∈ X, ‖Pa a‖ := by
    intro n
    have := E.p.e2 ka K ℂ gen K0 om ψ (k + 1) E.fr 0 S A A.inv s (fun V => starRingEnd ℂ ∘ s V) n fun V hV =>
      ⟨(E.cusp_ne hc hV).1, by simpa [Sat.inv] using (E.cusp_ne hc hV).1, (E.cusp_ne hc hV).2, by simpa [Sat.inv] using (E.cusp_ne hc hV).2, hs V hV,
        by rw [Sat.inv, ← E.map_conj_satake_eq_map_inv hS hc hV]; exact isSch_map _ (hs V hV)⟩
    have e : ∀ f : Fin (k + 1) → ℤ, Fin.append f (0 : Fin 0 → ℤ) = f := fun f => Fin.append_right_nil f _ rfl
    simp only [e] at this
    rw [← this]
    exact norm_finsum _ Pa
  choose X hX hX' using eu
  let a0 : Fin (k + 1) → B.HDiv ka K := fun i => (t0 k K0 i).filter (· ∉ S)
  let em : ℕ → Fin (k + 1) → B.HDiv ka K := fun m i => Finsupp.single x ((Pi.single 0 (m : ℤ) : Fin (k + 1) → ℤ) i)
  have t1 : tp pi a0 = g := by
    ext1 V
    rw [hg]
    split_ifs with h
    · simp only [tp, a0, Finsupp.filter_apply, h, not_true, if_false]; exact diagonalPow_zero₂ _
    · simp only [tp, a0, Finsupp.filter_apply, h, not_false_eq_true, if_true]
  have t2 : ∀ m, tp pi (em m) = Pi.mulSingle x (Lo.pw (pi x) (Pi.single 0 (m : ℤ))) := by
    intro m
    ext1 V
    by_cases h : V = x
    · subst h; simp [tp, em]
    · simp only [tp, em, Finsupp.single_eq_of_ne h, Pi.mulSingle_eq_of_ne h]; exact diagonalPow_zero₂ _
  have t3 : ∀ m, hd (em m) (k + 1) = (m * x.deg : ℕ) := by
    intro m; simp [hd, em, deg_single, Pi.single_apply, Nat.lt_succ_iff, Fin.is_le]
  have t4 : ∀ m, de (em m) = (k * (m * x.deg) : ℕ) := by
    intro m; simp [de, em, deg_single, Pi.single_apply]
  refine beta_zero (fun n => PartialLSeriesCoeff S (A.mul A.inv) n / (Nat.card ka : ℂ) ^ n) Q r n₁ c c0 hL _ (fun _ => by positivity) x.deg (d₀ - hd a0 (k + 1)).toNat
    (C * (Nat.card ka : ℝ) ^ hd a0 (k + 1) / (Nat.card ka : ℝ) ^ de a0) fun M d hd₀ hM => ?_
  have hm : ∀ m ∈ Finset.range M, m * x.deg ≤ d := fun m h => (Nat.mul_le_mul_right _ (Finset.mem_range.1 h).le).trans hM
  have b := hC (hd a0 (k + 1) + d) (by omega) (((Finset.range M).sigma fun m => X (d - m * x.deg)).image fun p => a0 + em p.1 + p.2) (by
    intro a ha
    obtain ⟨⟨m, a⟩, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨p1, p2⟩ := Finset.mem_sigma.1 hp
    have := hm m p1
    refine ⟨by rw [partial_divisor_sum_add, partial_divisor_sum_add, t3, (hX _ _ p2).2]; dsimp only; omega, add_nonneg (add_nonneg ?_ ?_) ((hX _ _ p2).1 _).1⟩
    · simp [a0, t0]
    · simp only [em, Finsupp.single_nonneg, Pi.single_apply]; split_ifs <;> simp)
  rw [Finset.sum_image (by
    rintro ⟨m, a⟩ hp ⟨m', a'⟩ hp' e
    have p := ((hX _ _ (Finset.mem_sigma.1 hp).2).1 0).2 x hx
    have p' := ((hX _ _ (Finset.mem_sigma.1 hp').2).1 0).2 x hx
    have e1 := DFunLike.congr_fun (congrFun e 0) x
    dsimp only at p p' e
    simp [em, p, p'] at e1
    subst e1
    rw [add_left_cancel e]), Finset.sum_sigma, zpow_add₀ hq.ne', zpow_natCast] at b
  rw [le_div_iff₀ (by positivity), ← mul_le_mul_iff_left₀ (pow_pos hq d), mul_assoc C]
  refine le_trans ?_ b
  rw [mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun m h => ?_
  rw [Finset.sum_congr rfl fun a ha => E.whittaker_norm_sq_eq_mul_finprod hE hW s hs (a0 + em m) (fun V hV => by
    rw [torus_element_add, t1, t2, Pi.mul_apply, onS_mulSingle_of_mem hx _ V hV, hg, if_neg hV, mul_one]) a (hX _ _ ha).1, ← Finset.mul_sum, torus_element_add, t1, t2, modulus_degree_add₂, t4]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hX' _) (by positivity))
  rw [(E.loc x).1, norm_div, norm_pow, Complex.norm_natCast, pow_sub₀ _ hq.ne' (hm m h), zpow_add₀ hq.ne', zpow_natCast, Nat.cast_pow, div_pow]
  field_simp
  ring
end
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ} {sq : Om}
theorem WhittakerTranslateFrame.dec (E : WhittakerTranslateFrame gen K0 om ψ pi sq) : Dec K0 om ψ pi sq k := by
  intro S A x io φ g hx hφ hg
  rcases hφ.2 with rfl | ⟨⟨c0, φ₀, N₀, c1, ⟨g₀, c2, c2'⟩, c3⟩, N, h1, h2⟩
  · simp [E.wf_zero]
  have E' : WhittakerTranslateFrame gen K0 om (io.toMonoidHom.compAddChar ψ) pi (io sq) := ⟨E.p, ⟨E.fr.1, E.fr.2.1, inferInstance, inferInstance, E.fr.2.2.2.2.1, fun e => E.fr.2.2.2.2.2 (by
    ext a
    apply io.injective
    simpa using DFunLike.congr_fun e a)⟩, E.un, by rw [← map_pow, E.sq, map_natCast]⟩
  have cj := E.p.cj ka K Om gen K0 om ψ k E.fr ℂ io
  exact E'.tendsto_norm_sq_mul_pow_zero (A := fun V => (A V).map io) hx ⟨c0, io ∘ φ₀, N₀, (cj N₀ φ₀ φ₀).2.1 c1, ⟨g₀, c2, by simpa using c2'⟩, fun V hV => ⟨(c3 V hV).1, (cj N₀ φ₀ φ₀).2.2.2.2 _ _ _ (c3 V hV).2⟩⟩
    ((cj N φ φ).1 h1) (fun V hV => ⟨(h2 V hV).1, (cj N φ φ).2.2.2.2 _ _ _ (h2 V hV).2⟩) ((cj N φ _).2.2.1 (E.wf hφ).1) g hg

theorem WhittakerTranslateFrame.plus (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S A x} (hx : x ∈ S) (h0 : K0 x = 0) {C : Submodule Om (Fam ka K (k + 1) → Om)} (hC : Tr x C) (hle : C ≤ E.CuspidalEigenspace k S A)
    [Module.Finite Om (RowEquivariantSubmodule x C)] :
    (∀ f ∈ RowEquivariantSubmodule x C, ∀ n n', HeckeSumOnFamilies x (Lo.Len x.1 (pi x) · n) (HeckeSumOnFamilies x (Lo.Len x.1 (pi x) · n') f) = HeckeSumOnFamilies x (Lo.Len x.1 (pi x) · n') (HeckeSumOnFamilies x (Lo.Len x.1 (pi x) · n) f)) ∧
    ∃ (B : Multiset Om) (n₀ : ℕ), (∀ io : Om →+* ℂ, ∀ b ∈ B, ‖io b‖ < ‖io sq‖ ^ ((k + 1) * x.deg)) ∧
      ∀ n, n₀ ≤ n → ∀ f ∈ RowEquivariantSubmodule x C, ∑ i ∈ Finset.range (n + 1), EulerPolynomialCoeff B i • HeckeSumOnFamilies x (Lo.Len x.1 (pi x) · (n - i)) f = 0 := by
  obtain ⟨hq, ψ', hF, -⟩ := E.loc x
  have := E.fr.2.2.2.1
  obtain ⟨h1, B, n₀, h2, h3⟩ := HeckeRootBoundMain.loc E.p.zm hF hC
  refine ⟨h1, B, n₀, fun io b hb => ?_, h3⟩
  obtain ⟨-, f, f1, f2, f3⟩ := h2 b hb
  by_contra hn
  refine f2 (E.ker E.dec hx h0 (A := A) ⟨f1.1, fun y => hle (f1.2 y)⟩ io b ?_ f3)
  have e : (Nat.card ka : ℝ) = ‖io sq‖ ^ 2 := by rw [← norm_pow, ← map_pow, E.sq]; simp
  rw [hq, Nat.cast_pow, e]
  calc _ = (‖io sq‖ ^ ((k + 1) * x.deg)) ^ 2 := by ring
    _ ≤ _ := by gcongr; exact not_lt.1 hn
end PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
