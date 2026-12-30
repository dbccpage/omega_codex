import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.HeisenbergAction
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.WeilRepresentationPresentation
open SymplecticTransfer AdelicSymplecticBasics
theorem chunk {G H : Type} [Group G] [Group H] (Ω : Set G) (f : G → H)
    (gen : ∀ l : List G, ∃ t, ∀ g ∈ l, g * t ∈ Ω)
    (mul : ∀ x y, x ∈ Ω → y ∈ Ω → x * y ∈ Ω → f (x * y) = f x * f y) :
    ∃ σ : G →* H, ∀ x ∈ Ω, σ x = f x := by
  have wd : ∀ g t t', t ∈ Ω → g * t ∈ Ω → t' ∈ Ω → g * t' ∈ Ω →
      f (g * t) * (f t)⁻¹ = f (g * t') * (f t')⁻¹ := fun g t t' a b a' b' => by
    obtain ⟨u, hu⟩ := gen [1, g, t⁻¹, t'⁻¹]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, one_mul] at hu
    have k : ∀ t, t ∈ Ω → g * t ∈ Ω → t⁻¹ * u ∈ Ω → f (g * t) * (f t)⁻¹ = f (g * u) * (f u)⁻¹ := fun t a b c => by
      have e1 := mul _ _ b c (by simpa [mul_assoc] using hu.2.1)
      have e2 := mul _ _ a c (by simpa using hu.1)
      simp only [mul_assoc, mul_inv_cancel_left] at e1 e2
      rw [e1, e2]; group
    rw [k t a b hu.2.2.1, k t' a' b' hu.2.2.2]
  have ex : ∀ g, ∃ t, t ∈ Ω ∧ g * t ∈ Ω := fun g => by simpa using gen [1, g]
  choose τ h1 h2 using ex
  refine ⟨MonoidHom.mk' (fun g => f (g * τ g) * (f (τ g))⁻¹) fun g h => ?_, fun x hx => ?_⟩
  · obtain ⟨t, ht⟩ := gen [1, h, g * h]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, one_mul] at ht
    rw [wd _ _ t (h1 _) (h2 _) ht.1 ht.2.2, wd g _ (h * t) (h1 _) (h2 _) ht.2.1 (by simpa [mul_assoc] using ht.2.2),
      wd h _ t (h1 _) (h2 _) ht.1 ht.2.1]
    simp [mul_assoc]
  · simp [mul x _ hx (h1 x) (h2 x)]
variable {K : Type} {n : ℕ}
section ring
variable [CommRing K]
def Om (g : Sp n K) : Prop := IsUnit g.val.toBlocks₂₁
theorem Om_mS_mul_iff (a : GL (Fin n) K) (g : Sp n K) : Om (mS a * g) ↔ Om g := by
  have : (mS a * g).val.toBlocks₂₁ = (invTranspose a).val * g.val.toBlocks₂₁ := by
    rw [Submonoid.coe_mul, ← fromBlocks_toBlocks g.val, siegelLevi_val]; simp [fromBlocks_multiply, invTranspose]
  rw [Om, this, Units.isUnit_units_mul]; rfl
theorem Om_mul_mS_iff (a : GL (Fin n) K) (g : Sp n K) : Om (g * mS a) ↔ Om g := by
  have : (g * mS a).val.toBlocks₂₁ = g.val.toBlocks₂₁ * a.val := by
    rw [Submonoid.coe_mul, ← fromBlocks_toBlocks g.val, siegelLevi_val]; simp [fromBlocks_multiply]
  rw [Om, this, Units.isUnit_mul_units]; rfl
theorem Om_nS_mul_iff (a : Sym n K) (g : Sp n K) : Om (nS a * g) ↔ Om g := by
  have : (nS a * g).val.toBlocks₂₁ = g.val.toBlocks₂₁ := by
    rw [Submonoid.coe_mul, ← fromBlocks_toBlocks g.val, siegelUnipotent_val]; simp [fromBlocks_multiply]
  rw [Om, this]; rfl
theorem Om_mul_nS_iff (a : Sym n K) (g : Sp n K) : Om (g * nS a) ↔ Om g := by
  have : (g * nS a).val.toBlocks₂₁ = g.val.toBlocks₂₁ := by
    rw [Submonoid.coe_mul, ← fromBlocks_toBlocks g.val, siegelUnipotent_val]; simp [fromBlocks_multiply]
  rw [Om, this]; rfl
theorem Om_wSp : Om (wSp n K) := by simp [Om, wSp_val]
theorem toBlocks_mul_weyl_unipotent_weyl (g : Sp n K) (β : Sym n K) : (g * (wSp n K * nS β * wSp n K)).val.toBlocks₂₁ =
    g.val.toBlocks₂₂ * β.1 - g.val.toBlocks₂₁ := by
  simp only [Submonoid.coe_mul]
  rw [← fromBlocks_toBlocks g.val]
  simp [wSp_val, siegelUnipotent_val, fromBlocks_multiply, sub_eq_add_neg, add_comm]
theorem Om_wSp_nS_wSp_iff_isUnit (β : Sym n K) : Om (wSp n K * nS β * wSp n K) ↔ IsUnit β.1 := by
  have := toBlocks_mul_weyl_unipotent_weyl 1 β
  rw [one_mul] at this
  rw [Om, this, OneMemClass.coe_one, ← fromBlocks_one, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₁]; simp
structure Rel (n : ℕ) (K : Type) [CommRing K] (H : Type) [Group H] where
  m : GL (Fin n) K →* H
  u : Sym n K → H
  w : H
  u_add : ∀ b b', u (b + b') = u b * u b'
  r1 : ∀ a b, m a * u b = u (symCongruence a.val b) * m a
  r2 : ∀ a, w * m a = m (invTranspose a) * w
  r3 : ∀ (b β : Sym n K) (c : GL (Fin n) K), c.val = β.1 → b.1 * β.1 = -1 → w * u b * w = u β * m c * w * u β
theorem symplectic_weyl_unipotent_weyl_relation (b β : Sym n K) (c : GL (Fin n) K) (hc : c.val = β.1) (h : b.1 * β.1 = -1) :
    wSp n K * nS b * wSp n K = nS β * mS c * wSp n K * nS β := by
  have h1 : (c⁻¹).val = -b.1 := by
    have : -b.1 * c.val = 1 := by rw [hc, neg_mul, h, neg_neg]
    rw [← Matrix.one_mul (c⁻¹).val, ← this, Matrix.mul_assoc]; simp
  have h2 : β.1 * b.1 = -1 := by
    have := c.mul_inv
    rw [hc, h1, mul_neg] at this; rw [← this, neg_neg]
  have h3 : b.1ᵀ = b.1 := b.2
  refine Subtype.ext ?_
  simp only [Submonoid.coe_mul, siegelLevi_val, siegelUnipotent_val, wSp_val, fromBlocks_multiply, h1, hc]
  simp [h, h2, h3]
def symplecticRelations (n : ℕ) (K : Type) [CommRing K] : Rel n K (Sp n K) :=
  ⟨siegelLeviHom₂, nS, wSp n K, siegelUnipotent_add₂, siegelLevi_mul_siegelUnipotent, weylElement_mul_siegelLevi, symplectic_weyl_unipotent_weyl_relation⟩
variable {H : Type} [Group H]
def Rel.cell (R : Rel n K H) (a : GL (Fin n) K) (b β : Sym n K) : H := R.m a * R.u b * R.w * R.u β
theorem Rel.u_zero (R : Rel n K H) : R.u 0 = 1 := by simpa using R.u_add 0 0
theorem Rel.r1' (R : Rel n K H) (a b) : R.u b * R.m a = R.m a * R.u (symCongruence (a⁻¹).val b) := by
  rw [R.r1, symCongruence_symCongruence]; simp
theorem Rel.cell_mul (R : Rel n K H) (a b β a' b' β') : R.cell a b β * R.cell a' b' β' =
    R.m a * R.u b * R.m (invTranspose a') * (R.w * R.u (symCongruence (a'⁻¹).val β + b') * R.w) * R.u β' := by
  simp only [Rel.cell, R.u_add, mul_assoc]
  rw [← mul_assoc (R.u β), R.r1', mul_assoc, ← mul_assoc R.w, R.r2]; simp only [mul_assoc]
theorem exists_negInv {b : Sym n K} (h : IsUnit b.1) : ∃ (β : Sym n K) (c : GL (Fin n) K), c.val = β.1 ∧ b.1 * β.1 = -1 := by
  obtain ⟨c, hc⟩ := h
  have h3 : b.1ᵀ = b.1 := b.2
  refine ⟨⟨(-c⁻¹).val, ?_⟩, -c⁻¹, rfl, by simp [← hc]⟩
  change _ᵀ = _
  rw [Units.val_neg, transpose_neg, Matrix.coe_units_inv, transpose_nonsing_inv, hc, h3]
theorem cell_mul' (a a' : GL (Fin n) K) (b β b' β') (h : IsUnit (symCongruence (a'⁻¹).val β + b').1) : ∃ A B C,
    ∀ (H : Type) [Group H] (R : Rel n K H), R.cell a b β * R.cell a' b' β' = R.cell A B C := by
  obtain ⟨γ, c, hc, e⟩ := exists_negInv h
  refine ⟨a * invTranspose a' * c, symCongruence (c⁻¹).val (symCongruence ((invTranspose a')⁻¹).val b + γ), γ + β', fun H _ R => ?_⟩
  rw [R.cell_mul, R.r3 _ γ c hc e, Rel.cell, map_mul, map_mul, mul_assoc (R.m a * R.m (invTranspose a')) (R.m c), ← R.r1', R.u_add, R.u_add,
    mul_assoc (R.m a) (R.u b), R.r1']
  simp only [mul_assoc]
theorem cell_inj {a a' : GL (Fin n) K} {b β b' β'} (h : (symplecticRelations n K).cell a b β = (symplecticRelations n K).cell a' b' β') :
    a = a' ∧ b = b' ∧ β = β' := by
  have v : ∀ a b β, ((symplecticRelations n K).cell a b β).val = fromBlocks (-(a.val * b.1)) (a.val - a.val * b.1 * β.1)
      (-(invTranspose a).val) (-((invTranspose a).val * β.1)) := fun a b β => by
    change (mS a * nS b * wSp n K * nS β).val = _
    rw [Submonoid.coe_mul, Submonoid.coe_mul, siegelLevi_mul_siegelUnipotent_val, wSp_val, siegelUnipotent_val]
    simp [fromBlocks_multiply, invTranspose, sub_eq_add_neg, add_comm]
  have := congrArg Subtype.val h
  rw [v, v, fromBlocks_inj] at this
  obtain ⟨h1, -, h3, h4⟩ := this
  rw [neg_inj] at h1 h3 h4
  obtain rfl : a = a' := inv_injective (Units.ext (transpose_injective h3))
  exact ⟨rfl, Subtype.ext ((Units.mul_right_inj _).1 h1), Subtype.ext ((Units.mul_right_inj _).1 h4)⟩
theorem Om_spRel_cell (a : GL (Fin n) K) (b β) : Om ((symplecticRelations n K).cell a b β) := by
  change Om (mS a * nS b * wSp n K * nS β)
  rw [Om_mul_nS_iff, mul_assoc, Om_mS_mul_iff, Om_nS_mul_iff]; exact Om_wSp
end ring
end LocalHarmonicAnalysis.WeilRepresentationPresentation
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.WeilRepresentationPresentation
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem hensel2 {ε : Fv F v} (h : ‖ε‖ < 1) : ∃ s, 1 + s + ε * s ^ 2 = 0 := by
  let S := {s : Fv F v | ‖s‖ ≤ 1}
  have : CompleteSpace S := (isCompact_int v).isClosed.completeSpace_coe
  have : Nonempty S := ⟨⟨0, by simp [S]⟩⟩
  let T : S → S := fun s => ⟨-1 - ε * s.1 ^ 2, norm_sub_le_of_le_local (by simp) (by
    rw [norm_mul, norm_pow]; exact mul_le_one₀ h.le (by positivity) (pow_le_one₀ (norm_nonneg _) s.2))⟩
  have hT : ContractingWith ‖ε‖₊ T := ⟨h, LipschitzWith.of_dist_le_mul fun s t => by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have : (T s).1 - (T t).1 = -(ε * (s.1 - t.1) * (s.1 + t.1)) := by simp only [T]; ring
    rw [this, norm_neg, norm_mul, norm_mul]
    exact mul_le_of_le_one_right (by positivity) (norm_add_le_of_le_local s.2 t.2)⟩
  have := congrArg Subtype.val hT.fixedPoint_isFixedPt.eq
  exact ⟨(hT.fixedPoint T).1, by simp only [T] at this; linear_combination -this⟩
theorem exists_sq {t : Fv F v} (h : ‖t - 1‖ < ‖(4 : Fv F v)‖) : ∃ s, t = s ^ 2 := by
  obtain ⟨s, hs⟩ := hensel2 (ε := -((t - 1) / 4)) (by
    rw [norm_neg, norm_div, div_lt_one (norm_pos_iff.2 (by norm_num))]; exact h)
  exact ⟨1 - 2 * ((t - 1) / 4) * s, by linear_combination (t - 1) * hs⟩
theorem chevalley_warning_ternary_quadratic {κ : Type} [Field κ] [Finite κ] (q : Fin 3 → Fin 3 → κ) :
    ∃ x : Fin 3 → κ, x ≠ 0 ∧ ∑ i, ∑ j, q i j * (x i * x j) = 0 := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨p, hp⟩ := CharP.exists κ
  have pp := (CharP.char_is_prime κ p)
  let f : MvPolynomial (Fin 3) κ := ∑ i, ∑ j, MvPolynomial.C (q i j) * (MvPolynomial.X i * MvPolynomial.X j)
  have hd : f.totalDegree < Fintype.card (Fin 3) := by
    refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum_le fun i _ =>
      MvPolynomial.totalDegree_finsetSum_le (d := 2) fun j _ => ?_) (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simpa using MvPolynomial.totalDegree_mul (MvPolynomial.X i : MvPolynomial (Fin 3) κ) (MvPolynomial.X j)
  have h := char_dvd_card_solutions p hd
  by_contra! e
  rw [Fintype.card_eq_one_iff.2 ⟨⟨0, by simp [f]⟩, fun x => Subtype.ext (by
    by_contra h0; exact e x.1 h0 (by simpa [f] using x.2))⟩] at h
  exact pp.one_lt.ne' (Nat.dvd_one.1 h)
theorem chevalley_warning_ternary_quadratic_local (q : Fin 3 → Fin 3 → Fv F v) (h : ∀ i j, ‖q i j‖ ≤ 1) : ∃ a : Fin 3 → Fv F v,
    (∀ i, ‖a i‖ ≤ 1) ∧ (∃ i, ¬ ‖a i‖ < 1) ∧ ‖∑ i, ∑ j, q i j * (a i * a j)‖ < 1 := by
  choose r hr using fun i j => exists_int_approx (h i j) one_pos
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  obtain ⟨x, x0, hx⟩ := chevalley_warning_ternary_quadratic fun i j => Ideal.Quotient.mk v.asIdeal (r i j)
  choose a ha using fun i => Ideal.Quotient.mk_surjective (x i)
  refine ⟨fun i => toV v (a i), fun i => norm_toCompletion_integer_le_one _, ?_, ?_⟩
  · by_contra! e
    exact x0 (funext fun i => by rw [← ha i]; exact Ideal.Quotient.eq_zero_iff_mem.2 ((norm_toCompletion_lt_one_iff₂ _).1 (e i)))
  · have h1 : ‖toV v ((∑ i, ∑ j, r i j * (a i * a j) : 𝓞 F) : F)‖ < 1 := by
      rw [norm_toCompletion_lt_one_iff₂, ← Ideal.Quotient.eq_zero_iff_mem]; simpa [ha] using hx
    have h2 : ‖∑ i, ∑ j, (q i j - toV v (r i j)) * (toV v (a i) * toV v (a j))‖ < 1 := by
      rw [norm_lt_one_iff]
      refine norm_sum_le_of_le_local _ _ (inv_pos.2 (residueCard_pos₃ v)).le fun i _ => norm_sum_le_of_le_local _ _ (inv_pos.2 (residueCard_pos₃ v)).le fun j _ => ?_
      rw [norm_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (norm_toCompletion_integer_le_one _) (norm_nonneg _)
        (norm_toCompletion_integer_le_one _))).trans ((norm_lt_one_iff _).1 (hr i j))
    convert norm_add_lt_of_lt_local h1 h2 using 2
    push_cast
    simp only [map_sum, map_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
section spr
variable {V : Type} [AddCommGroup V] [Module (Fv F v) V] (Q : QuadraticForm (Fv F v) V)
  (an : ∀ x, Q x = 0 → x = 0)
theorem Q_add (x y : V) : Q (x + y) = Q x + Q y + QuadraticMap.polar Q x y := by
  rw [QuadraticMap.polar]; ring
include an
theorem pol_le (x y : V) : ‖QuadraticMap.polar Q x y‖ ^ 2 ≤ ‖Q x‖ * ‖Q y‖ := by
  by_contra! e
  have B0 : QuadraticMap.polar Q x y ≠ 0 := fun h => by
    rw [h] at e; simp at e; exact absurd e (not_lt.2 (by positivity))
  obtain ⟨s, hs⟩ := hensel2 (ε := Q x * Q y / QuadraticMap.polar Q x y ^ 2) (by
    rw [norm_div, norm_mul, norm_pow, div_lt_one (by positivity)]; exact e)
  have := an (x + (Q x / QuadraticMap.polar Q x y * s) • y) (by
    rw [Q_add, QuadraticMap.map_smul, QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul]
    field_simp at hs ⊢
    linear_combination Q x * hs)
  generalize Q x / QuadraticMap.polar Q x y * s = t at this
  obtain rfl := eq_neg_of_add_eq_zero_left this
  rw [QuadraticMap.polar_neg_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self, QuadraticMap.map_neg,
    QuadraticMap.map_smul] at e
  have h2 : ‖(2 : Fv F v)‖ ≤ 1 := by simpa [one_add_one_eq_two] using norm_add_le_of_le_local (v := v) (x := 1) (y := 1) (r := 1)
  simp only [smul_eq_mul, nsmul_eq_mul, norm_neg, norm_mul, Nat.cast_ofNat] at e
  have : ‖(2 : Fv F v)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
  nlinarith [mul_nonneg (sq_nonneg ‖t‖) (sq_nonneg ‖Q y‖)]
theorem pol_le' {x y : V} {r : ℝ} (hx : ‖Q x‖ ≤ r) (hy : ‖Q y‖ ≤ r) : ‖QuadraticMap.polar Q x y‖ ≤ r :=
  abs_le_of_sq_le_sq' ((pol_le Q an x y).trans (by
    rw [sq]; exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))) ((norm_nonneg _).trans hx) |>.2
theorem Q_lt {x y : V} {r : ℝ} (hx : ‖Q x‖ < r) (hy : ‖Q y‖ < r) : ‖Q (x + y)‖ < r := by
  rw [Q_add]
  exact (norm_add_le_of_le_local (norm_add_le_of_le_local (le_max_left _ _) (le_max_right _ _))
    (pol_le' Q an (le_max_left _ _) (le_max_right _ _))).trans_lt (max_lt hx hy)
theorem approx2 (c : Fv F v) (hc : c ≠ 0) : ∃ x y : V, ∀ z, ‖Q z‖ ≤ ‖c‖ → ∃ a b : Fv F v,
    ‖Q (z + (a • x + b • y))‖ < ‖c‖ := by
  have cp := norm_pos_iff.2 hc
  have sm : ∀ (a : Fv F v) z, ‖Q z‖ ≤ ‖c‖ → ‖a‖ < 1 → ‖Q (-(a • z))‖ < ‖c‖ := fun a z hz ha => by
    rw [QuadraticMap.map_neg, QuadraticMap.map_smul, smul_eq_mul, norm_mul, norm_mul]
    have : ‖a‖ * ‖a‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ha ha.le
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg a)]
  have un : ∀ (a : Fv F v) z, ‖a‖ ≤ 1 → ¬ ‖a‖ < 1 → a ≠ 0 ∧ ‖Q (a • z)‖ = ‖Q z‖ := fun a z h1 h2 => by
    have : ‖a‖ = 1 := le_antisymm h1 (not_lt.1 h2)
    exact ⟨norm_pos_iff.1 (this ▸ one_pos), by simp [QuadraticMap.map_smul, this]⟩
  by_cases h : ∃ x y : V, ‖Q x‖ ≤ ‖c‖ ∧ ‖Q y‖ ≤ ‖c‖ ∧ ∀ a b : Fv F v, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → (¬ ‖a‖ < 1 ∨ ¬ ‖b‖ < 1) →
      ¬ ‖Q (a • x + b • y)‖ < ‖c‖
  · obtain ⟨x, y, hx, hy, h⟩ := h
    refine ⟨x, y, fun z hz => ?_⟩
    have d : ∀ t : Fv F v, ‖t‖ ≤ ‖c‖ → ‖t / c‖ ≤ 1 := fun t ht => by rw [norm_div, div_le_one cp]; exact ht
    obtain ⟨a, h1, h2, h3⟩ := chevalley_warning_ternary_quadratic_local ![![Q x / c, QuadraticMap.polar Q x y / c, QuadraticMap.polar Q x z / c],
      ![0, Q y / c, QuadraticMap.polar Q y z / c], ![0, 0, Q z / c]] (by
        have n0 : ‖(0 : Fv F v)‖ ≤ 1 := by simp
        simp only [Fin.forall_fin_succ, cons_val_zero, cons_val_succ, IsEmpty.forall_iff, and_true]
        exact ⟨⟨d _ hx, d _ (pol_le' Q an hx hy), d _ (pol_le' Q an hx hz)⟩, ⟨n0, d _ hy, d _ (pol_le' Q an hy hz)⟩,
          n0, n0, d _ hz⟩)
    have h4 : ‖Q (a 0 • x + a 1 • y + a 2 • z)‖ < ‖c‖ := by
      rw [← div_lt_one cp, ← norm_div]
      refine lt_of_eq_of_lt (congrArg norm ?_) h3
      simp [Q_add, QuadraticMap.map_smul, Fin.sum_univ_three]; ring
    by_cases h5 : ‖a 2‖ < 1
    · refine absurd ?_ (h (a 0) (a 1) (h1 0) (h1 1) ?_)
      · simpa using Q_lt Q an h4 (sm _ z hz h5)
      · obtain ⟨i, hi⟩ := h2
        fin_cases i
        exacts [Or.inl hi, Or.inr hi, absurd h5 hi]
    · obtain ⟨a0, e⟩ := un (a 2) (z + ((a 0 / a 2) • x + (a 1 / a 2) • y)) (h1 2) h5
      refine ⟨_, _, lt_of_eq_of_lt (e.symm.trans (congrArg (fun x => ‖Q x‖) ?_)) h4⟩
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ a0]; abel
  · push Not at h
    by_cases h' : ∃ x, ‖Q x‖ = ‖c‖
    · obtain ⟨x, hx⟩ := h'
      refine ⟨x, 0, fun z hz => ?_⟩
      obtain ⟨a, b, ha, hb, h1, h2⟩ := h x z hx.le hz
      by_cases h5 : ‖b‖ < 1
      · have := Q_lt Q an h2 (sm _ z hz h5)
        rw [add_neg_cancel_right, (un a x ha (not_lt.2 (h1.resolve_right (not_le.2 h5)))).2] at this
        exact absurd this hx.not_lt
      · obtain ⟨a0, e⟩ := un b (z + ((a / b) • x + (0 : Fv F v) • (0 : V))) hb h5
        refine ⟨_, _, lt_of_eq_of_lt (e.symm.trans (congrArg (fun x => ‖Q x‖) ?_)) h2⟩
        simp only [smul_add, smul_smul, mul_div_cancel₀ _ a0, smul_zero]; abel
    · exact ⟨0, 0, fun z hz => ⟨0, 0, by simpa using lt_of_le_of_ne hz fun e => h' ⟨z, e⟩⟩⟩
end spr
end LocalHarmonicAnalysis.WeilRepresentationPresentation
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} (v : Pl F)
theorem exists_R (m : ℕ) : ∃ R : Finset (Fv F v), (R.card : ℝ) = qv v ^ m ∧ (∀ r ∈ R, ‖r‖ ≤ 1) ∧
    (∀ r ∈ R, ∀ r' ∈ R, ‖r - r'‖ ≤ (qv v)⁻¹ ^ m → r = r') ∧ ∀ x, ‖x‖ ≤ 1 → ∃ r ∈ R, ‖x - r‖ ≤ (qv v)⁻¹ ^ m := by
  classical
  induction m with
  | zero => exact ⟨{0}, by simp, by simp, by simp, fun x hx => ⟨0, by simp, by simpa using hx⟩⟩
  | succ m ih =>
    obtain ⟨R, a1, a2, a3, a4⟩ := ih
    obtain ⟨S, b1, b2, b3, b4⟩ := exists_reps (v := v)
    have q0 := inv_residueCard_pos₂ v
    have q1 := inv_residueCard_lt_one₂ v
    have pn : ∀ x, ‖(unif v).val * x‖ = (qv v)⁻¹ * ‖x‖ := fun x => by rw [norm_mul, norm_unif]
    have key : ∀ s ∈ S, ∀ r ∈ R, ∀ s' ∈ S, ∀ r' ∈ R,
        ‖s + (unif v).val * r - (s' + (unif v).val * r')‖ ≤ (qv v)⁻¹ ^ (m + 1) → s = s' ∧ r = r' := by
      intro s hs r hr s' hs' r' hr' h
      have h1 : ‖(unif v).val * (r - r')‖ ≤ (qv v)⁻¹ := by
        rw [pn]; exact mul_le_of_le_one_right q0.le (norm_sub_le_of_le_local (a2 r hr) (a2 r' hr'))
      have h2 := norm_sub_le_of_le_local (h.trans (pow_le_of_le_one q0.le q1.le (Nat.succ_ne_zero _))) h1
      obtain rfl : s = s' := b3 s hs s' hs' (lt_of_le_of_lt (le_of_eq_of_le (by congr 1; ring) h2) q1)
      refine ⟨rfl, a3 r hr r' hr' (le_of_mul_le_mul_left ?_ q0)⟩
      rw [← pn, ← pow_succ']; exact le_of_eq_of_le (by congr 1; ring) h
    refine ⟨(S ×ˢ R).image fun p => p.1 + (unif v).val * p.2, ?_, ?_, ?_, fun x hx => ?_⟩
    · rw [Finset.card_image_of_injOn fun p hp p' hp' e => ?_, Finset.card_product, Nat.cast_mul, a1, b1, pow_succ']
      obtain ⟨c1, c2⟩ := Finset.mem_product.1 hp
      obtain ⟨d1, d2⟩ := Finset.mem_product.1 hp'
      have := key _ c1 _ c2 _ d1 _ d2 (by rw [show p.1 + _ = _ from e, sub_self, norm_zero]; positivity)
      exact Prod.ext this.1 this.2
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨c1, c2⟩ := Finset.mem_product.1 hp
      exact norm_add_le_of_le_local (b2 _ c1) (by rw [pn]; exact mul_le_one₀ q1.le (norm_nonneg _) (a2 _ c2))
    · intro r hr r' hr' h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hr'
      obtain ⟨c1, c2⟩ := Finset.mem_product.1 hp
      obtain ⟨d1, d2⟩ := Finset.mem_product.1 hp'
      obtain ⟨e1, e2⟩ := key _ c1 _ c2 _ d1 _ d2 h
      rw [e1, e2]
    · obtain ⟨s, hs, h⟩ := b4 x hx
      rw [norm_lt_one_iff] at h
      have e : x - s = (unif v).val * (((unif v)⁻¹).val * (x - s)) := by simp
      obtain ⟨r, hr, h'⟩ := a4 (((unif v)⁻¹).val * (x - s)) (le_of_mul_le_mul_left (by rw [← pn, ← e, mul_one]; exact h) q0)
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product hs hr), ?_⟩
      rw [← sub_sub, e, ← mul_sub, pn, pow_succ']
      exact mul_le_mul_of_nonneg_left h' q0.le
def RR' (m : ℕ) : Finset (Fv F v) := (exists_R v m).choose
theorem R_spec (m : ℕ) : ((RR' v m).card : ℝ) = qv v ^ m ∧ (∀ r ∈ RR' v m, ‖r‖ ≤ 1) ∧
    (∀ r ∈ RR' v m, ∀ r' ∈ RR' v m, ‖r - r'‖ ≤ (qv v)⁻¹ ^ m → r = r') ∧
    ∀ x, ‖x‖ ≤ 1 → ∃ r ∈ RR' v m, ‖x - r‖ ≤ (qv v)⁻¹ ^ m := (exists_R v m).choose_spec
variable {v}
def uU {A : Type} [Field A] (g : Fin n → Fin n → A) : GL (Fin n) A :=
  GeneralLinearGroup.mkOfDetNeZero (of fun i j => if i < j then g i j else if i = j then 1 else 0) (by
    rw [det_of_isUpperTriangular fun i j (h : j < i) => by simp [not_lt.2 h.le, h.ne']]; simp)
theorem unitriangular_val {A : Type} [Field A] (g : Fin n → Fin n → A) (i j) :
    (uU g).val i j = if i < j then g i j else if i = j then 1 else 0 := rfl
theorem uniT_uU {A : Type} [Field A] (g : Fin n → Fin n → A) : UniT (uU g) := fun i j h => by
  rw [unitriangular_val, if_neg (not_lt.2 h), one_apply]
def cst (μ : Fin n → ℕ) : Fin n → ℤ := fun i => μ i
def hU (μ : Fin n → ℕ) (f : Fin n → Fin n → Fv F v) : GL (Fin n) (Fv F v) :=
  uU fun i j => f i j * ((unif v ^ μ j)⁻¹).val
def hM (μ : Fin n → ℕ) (f : Fin n → Fin n → Fv F v) : GL (Fin n) (Fv F v) := hU μ f * tμ n v (cst μ)
theorem mul_t (u : GL (Fin n) (Fv F v)) (μ : Fin n → ℤ) (i j) :
    (u * tμ n v μ).val i j = u.val i j * (unif v ^ μ j).val := by
  rw [Units.val_mul, tμ, dg, mul_diagonal]
theorem hermiteMatrix_val (μ : Fin n → ℕ) (f : Fin n → Fin n → Fv F v) (i j) :
    (hM μ f).val i j = if i < j then f i j else if i = j then (unif v).val ^ μ j else 0 := by
  rw [hM, mul_t, hU, unitriangular_val, cst, zpow_natCast]
  split_ifs
  · rw [mul_assoc, Units.inv_mul, mul_one]
  · simp
  · simp
open Classical in
variable (v) in
def UpperTriangularResidueArrays (μ : Fin n → ℕ) : Finset (Fin n → Fin n → Fv F v) :=
  Fintype.piFinset fun i => Fintype.piFinset fun j => if i < j then RR' v (μ i) else {0}
theorem mem_Hs {μ : Fin n → ℕ} {f : Fin n → Fin n → Fv F v} :
    f ∈ UpperTriangularResidueArrays v μ ↔ ∀ i j, (i < j → f i j ∈ RR' v (μ i)) ∧ (¬ i < j → f i j = 0) := by
  simp only [UpperTriangularResidueArrays, Fintype.mem_piFinset]
  exact forall₂_congr fun i j => by split_ifs with h <;> simp [h]
theorem norm_uniformizer_pow₃ (m : ℕ) : ‖(unif v).val ^ m‖ = (qv v)⁻¹ ^ m := by rw [norm_pow, norm_unif]
theorem intM_hM_of_mem_Hs {μ : Fin n → ℕ} {f} (h : f ∈ UpperTriangularResidueArrays v μ) : IsIntegralMatrix₃ v (hM μ f).val := fun i j => by
  rw [hermiteMatrix_val]; split_ifs with a b
  · exact (R_spec v _).2.1 _ ((mem_Hs.1 h i j).1 a)
  · rw [norm_uniformizer_pow₃]; exact pow_le_one₀ (inv_residueCard_pos₂ v).le (inv_residueCard_lt_one₂ v).le
  · simp
theorem hM_det (μ : Fin n → ℕ) (f : Fin n → Fin n → Fv F v) : ‖(hM μ f).val.det‖ = qv v ^ (-(∑ i, μ i : ℕ) : ℤ) := by
  rw [hM, Units.val_mul, det_mul, hU, (uniT_uU _).det, one_mul, norm_det_tμ]; simp [cst]
theorem hermiteNormalForm_unique {μ μ' : Fin n → ℕ} {f f'} (h : f ∈ UpperTriangularResidueArrays v μ) (h' : f' ∈ UpperTriangularResidueArrays v μ')
    (e : (hM μ' f')⁻¹ * hM μ f ∈ IntegralGLSubgroup v (Fin n)) : μ = μ' ∧ f = f' := by
  have e1 : cst μ = cst μ' := iwasawa_unique (uniT_uU _) (uniT_uU _) (one_mem _) e
    (show hM μ f * 1 = hM μ' f' * _ by simp)
  obtain rfl : μ = μ' := funext fun i => by simpa [cst] using congrFun e1 i
  refine ⟨rfl, ?_⟩
  set k := (hM μ f')⁻¹ * hM μ f with hk
  have ku : UniT k := by
    have a : UniT ((hU μ f')⁻¹ * hU μ f) := (uniT_uU _).inv.mul (uniT_uU _)
    intro i j hij
    rw [show k = (tμ n v (cst μ))⁻¹ * ((hU μ f')⁻¹ * hU μ f) * tμ n v (cst μ) by rw [hk, hM, hM]; group, mul_t,
      ← tμ_neg, Units.val_mul, tμ, dg, diagonal_mul, a i j hij, one_apply]
    split_ifs with c
    · subst c; simp [zpow_ne_zero _ (unif v).ne_zero]
    · simp
  have e2 : hM μ f = hM μ f' * k := by simp [hk]
  have key : ∀ d : ℕ, ∀ i j : Fin n, n ≤ i + d → i < j → k.val i j = 0 ∧ f i j = f' i j := fun d => by
    induction d with
    | zero => intro i j a; have := i.2; omega
    | succ d ih =>
      intro i j a hij
      have e3 : f i j = (unif v).val ^ μ i * k.val i j + f' i j := by
        have := congrArg (fun g : GL (Fin n) (Fv F v) => g.val i j) e2
        simp only [Units.val_mul, mul_apply] at this
        rw [hermiteMatrix_val, if_pos hij, Finset.sum_eq_add_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hij.ne
          fun l _ hl => ?_, hermiteMatrix_val, hermiteMatrix_val, if_neg (lt_irrefl _), if_pos rfl, if_pos hij, ku j j le_rfl,
          one_apply_eq, mul_one] at this
        · exact this
        rcases lt_trichotomy l i with c | c | c
        · rw [hermiteMatrix_val, if_neg (not_lt.2 c.le), if_neg c.ne', zero_mul]
        · exact absurd c hl.1
        · rcases lt_or_gt_of_ne hl.2 with c' | c'
          · rw [(ih l j (by have := Fin.lt_def.1 c; omega) c').1, mul_zero]
          · rw [ku l j c'.le, one_apply_ne c'.ne', mul_zero]
      have e4 := (R_spec v (μ i)).2.2.1 _ ((mem_Hs.1 h i j).1 hij) _ ((mem_Hs.1 h' i j).1 hij) (by
        rw [e3, add_sub_cancel_right, norm_mul, norm_uniformizer_pow₃]
        exact mul_le_of_le_one_right (pow_pos (inv_residueCard_pos₂ v) _).le ((mem_integralGLSubgroup.1 e).1 i j))
      rw [e4, right_eq_add, mul_eq_zero] at e3
      exact ⟨e3.resolve_left (pow_ne_zero _ (unif v).ne_zero), e4⟩
  funext i j
  by_cases c : i < j
  · exact (key n i j (by omega) c).2
  · rw [(mem_Hs.1 h i j).2 c, (mem_Hs.1 h' i j).2 c]
theorem exists_hermiteNormalForm {g : GL (Fin n) (Fv F v)} (hg : IsIntegralMatrix₃ v g.val) :
    ∃ μ, ∃ f ∈ UpperTriangularResidueArrays v μ, (hM μ f)⁻¹ * g ∈ IntegralGLSubgroup v (Fin n) := by
  classical
  obtain ⟨u, μ0, κ, hκ, hu, rfl⟩ := iwasawa_GL g
  set b := u * tμ n v μ0 with hb
  have bi : IsIntegralMatrix₃ v b.val := by
    have := hg.mul (mem_integralGLSubgroup.1 hκ).2
    rwa [← Units.val_mul, mul_inv_cancel_right] at this
  have p : ∀ i, 0 ≤ μ0 i := fun i => by
    have := bi i i
    rw [hb, mul_t, hu i i le_rfl, one_apply_eq, one_mul, norm_unif_zpow] at this
    simpa using (zpow_le_one_iff_right₀ (one_lt_residueCard₇ v)).1 this
  obtain ⟨μ, rfl⟩ : ∃ μ, μ0 = cst μ := ⟨fun i => (μ0 i).toNat, funext fun i => (Int.toNat_of_nonneg (p i)).symm⟩
  have bl : ∀ i j, j < i → b.val i j = 0 := fun i j h => by rw [hb, mul_t, hu i j h.le, one_apply_ne h.ne', zero_mul]
  have bd : ∀ i, b.val i i = (unif v).val ^ μ i := fun i => by
    rw [hb, mul_t, hu i i le_rfl, one_apply_eq, one_mul, cst, zpow_natCast, Units.val_pow_eq_pow_val]
  have key : ∀ d : ℕ, ∃ N : Matrix (Fin n) (Fin n) (Fv F v), IsIntegralMatrix₃ v N ∧
      (∀ i j, j ≤ i → N i j = (1 : Matrix (Fin n) (Fin n) (Fv F v)) i j) ∧
      ∀ i j : Fin n, n ≤ i + d → i < j → (b.val * N) i j ∈ RR' v (μ i) := fun d => by
    induction d with
    | zero => exact ⟨1, IsIntegralMatrix₃.one, fun _ _ _ => rfl, fun i j a => by have := i.2; omega⟩
    | succ d ih =>
      obtain ⟨N, h1, h2, h3⟩ := ih
      choose r hr hr' using fun i j => (R_spec v (μ i)).2.2.2 _ (bi.mul h1 i j)
      let X : Matrix (Fin n) (Fin n) (Fv F v) := of fun i j =>
        if (i : ℕ) + (d + 1) = n ∧ i < j then (r i j - (b.val * N) i j) / (unif v).val ^ μ i else 0
      refine ⟨N + X, fun i j => norm_add_le_of_le_local (h1 i j) ?_, fun i j h => ?_, fun i j a hij => ?_⟩
      · simp only [X, of_apply]; split_ifs
        · rw [norm_div, norm_uniformizer_pow₃, div_le_one (pow_pos (inv_residueCard_pos₂ v) _), norm_sub_rev]; exact hr' i j
        · simp
      · rw [Matrix.add_apply, h2 i j h]; simp [X, not_lt.2 h]
      · rw [Matrix.mul_add, Matrix.add_apply, mul_apply (N := X), Finset.sum_eq_single i (fun l _ hl => ?_) (by simp), bd]
        · by_cases c : (i : ℕ) + (d + 1) = n
          · simp only [X, of_apply, c, hij, and_self, if_true]
            rw [mul_div_cancel₀ _ (pow_ne_zero _ (unif v).ne_zero), add_sub_cancel]; exact hr i j
          · simp only [X, of_apply, c, false_and, if_false, mul_zero, add_zero]
            exact h3 i j (by omega) hij
        · rcases lt_or_gt_of_ne hl with c | c
          · rw [bl i l c, zero_mul]
          · have : ¬ (l : ℕ) + (d + 1) = n := by have := Fin.lt_def.1 c; omega
            simp [X, this]
  obtain ⟨N, h1, h2, h3⟩ := key n
  have eN : (uU N).val = N := Matrix.ext fun i j => by
    refine (unitriangular_val _ i j).trans ?_
    split_ifs with a c
    · rfl
    · rw [h2 i j c.ge, c, one_apply_eq]
    · rw [h2 i j (not_lt.1 a), one_apply_ne c]
  have kN : uU N ∈ IntegralGLSubgroup v (Fin n) := mem_integralGL_iff_norm_det.2 ⟨eN.symm ▸ h1, by rw [(uniT_uU N).det, norm_one]⟩
  refine ⟨μ, fun i j => if i < j then (b.val * N) i j else 0, mem_Hs.2 fun i j =>
    ⟨fun a => by rw [if_pos a]; exact h3 i j (by omega) a, fun a => if_neg a⟩, ?_⟩
  have : hM μ (fun i j => if i < j then (b.val * N) i j else 0) = b * uU N := Units.ext (Matrix.ext fun i j => by
    rw [hermiteMatrix_val, Units.val_mul b, eN]
    split_ifs with a c
    · rfl
    · subst c
      rw [mul_apply, Finset.sum_eq_single i (fun l _ hl => ?_) (by simp), bd, h2 i i le_rfl, one_apply_eq, mul_one]
      rcases lt_or_gt_of_ne hl with c | c
      · rw [bl i l c, zero_mul]
      · rw [h2 l i c.le, one_apply_ne c.ne', mul_zero]
    · have c' : j < i := lt_of_le_of_ne (not_lt.1 a) (Ne.symm c)
      rw [mul_apply, Finset.sum_eq_zero fun l _ => ?_]
      rcases lt_or_ge l i with d | d
      · rw [bl i l d, zero_mul]
      · rw [h2 l j (c'.le.trans d), one_apply_ne (c'.trans_le d).ne', mul_zero])
  rw [this, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact mul_mem (inv_mem kN) hκ
open Classical in
variable (n v) in
def HeckeIndexSet (k : ℕ) : Finset (Σ _ : Fin n → ℕ, Fin n → Fin n → Fv F v) :=
  (Finset.Nat.antidiagonalTuple n k).sigma fun μ => UpperTriangularResidueArrays v μ
theorem mem_heckeRepresentatives_iff {k : ℕ} {p : Σ _ : Fin n → ℕ, Fin n → Fin n → Fv F v} : p ∈ HeckeIndexSet n v k ↔ ∑ i, p.1 i = k ∧ p.2 ∈ UpperTriangularResidueArrays v p.1 := by
  simp [HeckeIndexSet, Finset.Nat.mem_antidiagonalTuple]
theorem sum_Tk_integral_mul_eq_sum {X : Type} [AddCommMonoid X] {φ : GL (Fin n) (Fv F v) → X} (hφ : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), φ (g * k) = φ g)
    (k : ℕ) {κ} (hκ : κ ∈ IntegralGLSubgroup v (Fin n)) : ∑ p ∈ HeckeIndexSet n v k, φ (κ * hM p.1 p.2) = ∑ p ∈ HeckeIndexSet n v k, φ (hM p.1 p.2) := by
  classical
  have : ∀ p : HeckeIndexSet n v k, ∃ q : HeckeIndexSet n v k, (hM q.1.1 q.1.2)⁻¹ * (κ * hM p.1.1 p.1.2) ∈ IntegralGLSubgroup v (Fin n) := fun p => by
    obtain ⟨a, b⟩ := mem_heckeRepresentatives_iff.1 p.2
    obtain ⟨μ, f, h1, h2⟩ := exists_hermiteNormalForm (g := κ * hM p.1.1 p.1.2) ((mem_integralGLSubgroup.1 hκ).1.mul (intM_hM_of_mem_Hs b))
    refine ⟨⟨⟨μ, f⟩, mem_heckeRepresentatives_iff.2 ⟨?_, h1⟩⟩, h2⟩
    have e := congrArg (fun g : GL (Fin n) (Fv F v) => ‖g.val.det‖) (mul_inv_cancel_left (hM μ f) (κ * hM p.1.1 p.1.2))
    simp only [Units.val_mul (hM μ f), Units.val_mul κ, det_mul, norm_mul, norm_det_K h2, norm_det_K hκ, hM_det] at e
    have := zpow_right_injective₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne' ((mul_one _).symm.trans (e.trans (one_mul _)))
    show ∑ i, μ i = k
    omega
  choose σ hσ using this
  have inj : Function.Injective σ := fun p p' e => by
    have := mul_mem (inv_mem (hσ p')) (hσ p)
    rw [e] at this
    obtain ⟨a, b⟩ := hermiteNormalForm_unique (mem_heckeRepresentatives_iff.1 p.2).2 (mem_heckeRepresentatives_iff.1 p'.2).2 (by simpa [mul_assoc] using this)
    exact Subtype.ext (Sigma.ext a (heq_of_eq b))
  rw [← Finset.sum_coe_sort, ← Finset.sum_coe_sort (HeckeIndexSet n v k)]
  refine Fintype.sum_equiv (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 inj)) _ _ fun p => ?_
  rw [Equiv.ofBijective_apply, ← hφ (hM (σ p).1.1 (σ p).1.2) _ (hσ p), mul_inv_cancel_left]
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.WeilRepresentationPresentation
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
def Cond (ψ : AddChar (Fv F v) Circle) (c : ℤ) : Prop :=
  (∀ x, ‖x‖ ≤ qv v ^ c → ψ x = 1) ∧ ∃ x, ‖x‖ ≤ qv v ^ (c + 1) ∧ ψ x ≠ 1
theorem residueCard_zpow_pos (k : ℤ) : 0 < qv v ^ k := zpow_pos (residueCard_pos₃ v) k
theorem exists_residueCard_zpow_le {η : ℝ} (h : 0 < η) : ∃ k : ℤ, qv v ^ k ≤ η :=
  let ⟨k, hk⟩ := exists_mem_Ico_zpow h (one_lt_residueCard₇ v); ⟨k, hk.1⟩
theorem exists_le_residueCard_zpow (R : ℝ) : ∃ k : ℤ, R ≤ qv v ^ k :=
  let ⟨k, hk⟩ := pow_unbounded_of_one_lt R (one_lt_residueCard₇ v); ⟨k, by simpa using hk.le⟩
theorem residueCard_zpow_mono {k l : ℤ} (h : k ≤ l) : qv v ^ k ≤ qv v ^ l := zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le h
theorem vadd_le {x y : Fin n → Fv F v} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
theorem schwartzBruhat_periodic (Φ : SchwartzBruhatSpace n v) : ∃ k : ℤ, ∀ x t, ‖t‖ ≤ qv v ^ k → Φ.1 (x + t) = Φ.1 x := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := tsupport Φ.1)
    (c := fun c : ℂ => Φ.1 ⁻¹' {c}) Φ.2.2 (fun c => Φ.2.1 _) (fun x _ => by simp)
  have key : ∀ x t, ‖t‖ ≤ δ / 2 → Φ.1 x ≠ 0 → Φ.1 (x + t) = Φ.1 x := fun x t ht hx => by
    obtain ⟨c, hc⟩ := h x (subset_tsupport _ hx)
    have h1 : Φ.1 x = c := hc (Metric.mem_ball_self hδ)
    have h2 : Φ.1 (x + t) = c := hc (by simp; linarith)
    rw [h1, h2]
  obtain ⟨k, hk⟩ := exists_residueCard_zpow_le (v := v) (half_pos hδ)
  refine ⟨k, fun x t ht => ?_⟩
  replace ht := ht.trans hk
  by_cases hx : Φ.1 x = 0
  · by_contra e
    have := key (x + t) (-t) (by rwa [norm_neg]) (by rwa [← hx])
    exact e (by simpa using this.symm)
  · exact key x t ht hx
theorem exists_bound_support_SB (Φ : SchwartzBruhatSpace n v) : ∃ k : ℤ, ∀ x, qv v ^ k < ‖x‖ → Φ.1 x = 0 := by
  obtain ⟨R, hR⟩ := Φ.2.2.isCompact.isBounded.exists_norm_le
  obtain ⟨k, hk⟩ := exists_le_residueCard_zpow (v := v) R
  exact ⟨k, fun x hx => by_contra fun e => absurd (hR x (subset_tsupport _ e)) (not_le.2 (hk.trans_lt hx))⟩
theorem mem_schwartzBruhat_of_periodic_of_support {Φ : (Fin n → Fv F v) → ℂ} {k l : ℤ} (h1 : ∀ x t, ‖t‖ ≤ qv v ^ k → Φ (x + t) = Φ x)
    (h2 : ∀ x, qv v ^ l < ‖x‖ → Φ x = 0) : Φ ∈ SchwartzBruhatSpace n v := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_,
    HasCompactSupport.intro (vec_ball_compact (qv v ^ l)) fun x hx => h2 x (not_le.1 hx)⟩
  filter_upwards [Metric.closedBall_mem_nhds x (residueCard_zpow_pos (v := v) k)] with y hy
  rw [← h1 x (y - x) (by simpa [dist_eq_norm] using hy), add_sub_cancel]
theorem integrable_schwartzBruhat (Φ : SchwartzBruhatSpace n v) : Integrable Φ.1 (integralVectorHaar n v) :=
  Φ.2.1.continuous.integrable_of_hasCompactSupport Φ.2.2
theorem norm_dot_le (x y : Fin n → Fv F v) : ‖x ⬝ᵥ y‖ ≤ ‖x‖ * ‖y‖ :=
  norm_sum_le_of_le_local _ _ (by positivity) fun i _ => by
    rw [norm_mul]; exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)
open Classical in
def ind (n : ℕ) (v : Pl F) (k : ℤ) : SchwartzBruhatSpace n v := ⟨fun x => if ‖x‖ ≤ qv v ^ k then 1 else 0,
  mem_schwartzBruhat_of_periodic_of_support (k := k) (l := k) (fun x t ht => by
    have : ‖x + t‖ ≤ qv v ^ k ↔ ‖x‖ ≤ qv v ^ k :=
      ⟨fun h => by simpa using vadd_le h (y := -t) (by rwa [norm_neg]), fun h => vadd_le h ht⟩
    simp only [this]) fun x hx => if_neg (not_le.2 hx)⟩
theorem ind_zero : (ind n v 0).1 = integralVectorIndicator n v := by funext x; simp [ind, integralVectorIndicator]
theorem int_ind (k : ℤ) (f : (Fin n → Fv F v) → ℂ) :
    ∫ x, (ind n v k).1 x * f x ∂integralVectorHaar n v = ∫ x in {x | ‖x‖ ≤ qv v ^ k}, f x ∂integralVectorHaar n v := by
  rw [← integral_indicator (meas_ball _)]; congr 1; funext x; simp [ind, Set.indicator_apply]
theorem int_ball (k : ℤ) : ∫ _ in {x : Fin n → Fv F v | ‖x‖ ≤ qv v ^ k}, (1 : ℂ) ∂integralVectorHaar n v = (qv v ^ (n * k) : ℝ) := by
  simp [Measure.real, vectorVolume_ball, ENNReal.toReal_ofReal (residueCard_zpow_pos (v := v) _).le]
variable (h : Cond ψ c)
include h
theorem Cond.lc : IsLocallyConstant fun x => (ψ x : ℂ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Metric.closedBall_mem_nhds x (residueCard_zpow_pos (v := v) c)] with y hy
  have : y = x + (y - x) := by ring
  rw [this, ψ.map_add_eq_mul, h.1 (y - x) (by simpa [dist_eq_norm] using hy), mul_one]
theorem Cond.dot_triv {k : ℤ} {x y : Fin n → Fv F v} (hx : ‖x‖ ≤ qv v ^ k) (hy : ‖y‖ ≤ qv v ^ (c - k)) :
    ψ (x ⬝ᵥ y) = 1 := h.1 _ ((norm_dot_le x y).trans ((mul_le_mul hx hy (norm_nonneg _) (residueCard_zpow_pos _).le).trans_eq (by
      rw [← zpow_add₀ (residueCard_ne_zero₄ v)]; simp)))
theorem Cond.exists_dot {k : ℤ} {y : Fin n → Fv F v} (hy : qv v ^ (c - k) < ‖y‖) :
    ∃ t, ‖t‖ ≤ qv v ^ k ∧ ψ (t ⬝ᵥ y) ≠ 1 := by
  obtain ⟨x, hx, hx'⟩ := h.2
  obtain ⟨i, hi⟩ : ∃ i, qv v ^ (c - k) < ‖y i‖ := by
    by_contra! e; exact absurd ((pi_norm_le_iff_of_nonneg (residueCard_zpow_pos _).le).2 e) (not_le.2 hy)
  have p := (residueCard_zpow_pos _).trans hi
  refine ⟨Pi.single i (x / y i), ?_, by simpa [div_mul_cancel₀ _ (norm_pos_iff.1 p)] using hx'⟩
  rw [Pi.norm_single, norm_div, div_le_iff₀ p]
  have : qv v ^ (c - k + 1) ≤ ‖y i‖ := not_lt.1 fun e => absurd ((norm_lt_zpow_iff _ _).1 e) (not_le.2 hi)
  refine hx.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (residueCard_zpow_pos _).le))
  rw [← zpow_add₀ (residueCard_ne_zero₄ v)]; congr 1; ring
def Cond.mul (q : (Fin n → Fv F v) → Fv F v) (hq : Continuous q) : Module.End ℂ (SchwartzBruhatSpace n v) where
  toFun Φ := ⟨fun x => ψ (q x) * Φ.1 x, (h.lc.comp_continuous hq).mul Φ.2.1, Φ.2.2.mul_left⟩
  map_add' _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_left_comm _ _ _)
theorem Cond.int_dot (Φ : SchwartzBruhatSpace n v) (y : Fin n → Fv F v) :
    Integrable (fun x => Φ.1 x * (ψ (x ⬝ᵥ y) : ℂ)) (integralVectorHaar n v) := by
  simpa [Cond.mul, mul_comm] using integrable_schwartzBruhat (h.mul (· ⬝ᵥ y) (by fun_prop) Φ)
def Cond.W : Module.End ℂ (SchwartzBruhatSpace n v) where
  toFun Φ := ⟨fun y => ∫ x, Φ.1 x * (ψ (x ⬝ᵥ y) : ℂ) ∂integralVectorHaar n v, by
    obtain ⟨k, hk⟩ := schwartzBruhat_periodic Φ
    obtain ⟨l, hl⟩ := exists_bound_support_SB Φ
    refine mem_schwartzBruhat_of_periodic_of_support (k := c - l) (l := c - k) (fun y t ht => ?_) fun y hy => ?_
    · congr 1; funext x
      by_cases e : ‖x‖ ≤ qv v ^ l
      · rw [dotProduct_add, ψ.map_add_eq_mul, h.dot_triv e ht, mul_one]
      · simp [hl x (not_le.1 e)]
    · obtain ⟨t, ht, e⟩ := h.exists_dot hy
      have := integral_add_right_eq_self (μ := integralVectorHaar n v) (fun x => Φ.1 x * (ψ (x ⬝ᵥ y) : ℂ)) t
      simp only [hk _ t ht, add_dotProduct, ψ.map_add_eq_mul, Circle.coe_mul, ← mul_assoc, integral_mul_const] at this
      by_contra e'
      exact e (Circle.coe_eq_one.1 (mul_left_cancel₀ e' (this.trans (mul_one _).symm)))⟩
  map_add' Φ Ψ := Subtype.ext (funext fun y => by
    simpa [add_mul] using integral_add (h.int_dot Φ y) (h.int_dot Ψ y))
  map_smul' a Φ := Subtype.ext (funext fun y => by simp [mul_assoc, integral_const_mul])
theorem Cond.W_apply (Φ : SchwartzBruhatSpace n v) (y) : (h.W Φ).1 y = ∫ x, Φ.1 x * (ψ (x ⬝ᵥ y) : ℂ) ∂integralVectorHaar n v := rfl
theorem Cond.W_ind (k : ℤ) : h.W (ind n v k) = ((qv v ^ (n * k) : ℝ) : ℂ) • ind n v (c - k) := by
  refine Subtype.ext (funext fun y => ?_)
  rw [h.W_apply, int_ind]
  by_cases e : ‖y‖ ≤ qv v ^ (c - k)
  · rw [setIntegral_congr_fun (meas_ball _) (g := fun _ => (1 : ℂ)) fun x hx => by simp [h.dot_triv hx e], int_ball]
    simp [ind, e]
  · obtain ⟨t, ht, e'⟩ := h.exists_dot (not_le.1 e)
    have := integral_char_ball_vec (integralVectorHaar n v) (ψ.compAddMonoidHom
      (AddMonoidHom.mk' (· ⬝ᵥ y) fun a b => add_dotProduct a b y)) ht e'
    simpa [ind, e] using this
theorem Cond.schur0 (T : Module.End ℂ (SchwartzBruhatSpace n v))
    (hT : ∀ y Φ, T (h.mul (· ⬝ᵥ y) (by fun_prop) Φ) = h.mul (· ⬝ᵥ y) (by fun_prop) (T Φ)) (Φ : SchwartzBruhatSpace n v)
    (h0 : Φ.1 0 = 0) : (T Φ).1 0 = 0 := by
  classical
  let cut : ∀ U : Set (Fin n → Fv F v), IsClopen U → SchwartzBruhatSpace n v → SchwartzBruhatSpace n v := fun U hU Φ =>
    ⟨U.indicator 1 * Φ.1, (show IsLocallyConstant (U.indicator 1) from by
      rw [← LocallyConstant.coe_charFn ℂ hU]; exact (LocallyConstant.charFn ℂ hU).isLocallyConstant).mul Φ.2.1, Φ.2.2.mul_left⟩
  have key : ∃ U, IsClopen U ∧ tsupport Φ.1 ⊆ U ∧ ∀ Ψ : SchwartzBruhatSpace n v, (∀ x ∉ U, Ψ.1 x = 0) → (T Ψ).1 0 = 0 := by
    refine IsCompact.induction_on (p := fun S => ∃ U, IsClopen U ∧ S ⊆ U ∧
      ∀ Ψ : SchwartzBruhatSpace n v, (∀ x ∉ U, Ψ.1 x = 0) → (T Ψ).1 0 = 0) Φ.2.2.isCompact ⟨∅, isClopen_empty, le_rfl, fun Ψ h => ?_⟩
      (fun s t st ⟨U, a, b, d⟩ => ⟨U, a, st.trans b, d⟩)
      (fun s t ⟨U, a, b, d⟩ ⟨U', a', b', d'⟩ => ⟨U ∪ U', a.union a', Set.union_subset_union b b', fun Ψ h => ?_⟩)
      fun x hx => ?_
    · rw [show Ψ = 0 from Subtype.ext (funext fun x => h x (by simp))]; simp
    · have : Ψ = cut U a Ψ + cut Uᶜ a.compl Ψ := Subtype.ext (funext fun x => by
        by_cases e : x ∈ U <;> simp [cut, e])
      rw [this, map_add]
      change (T _).1 0 + (T _).1 0 = 0
      rw [d _ fun x hx => by simp [cut, hx], d' _ fun x hx => by
        by_cases e : x ∈ U
        · simp [cut, e]
        · simp [cut, h x (by simp [e, hx])], add_zero]
    · have x0 : x ≠ 0 := by
        rintro rfl
        exact (notMem_tsupport_iff_eventuallyEq.2 ((Φ.2.1.eventually_eq 0).mono fun y hy => hy.trans h0)) hx
      obtain ⟨k, hk⟩ := exists_residueCard_zpow_le (v := v) (half_pos (norm_pos_iff.2 x0))
      obtain ⟨t, -, e⟩ := h.exists_dot (k := c - k) (y := x) (by
        rw [sub_sub_cancel]; exact hk.trans_lt (half_lt_self (norm_pos_iff.2 x0)))
      have lc := h.lc.comp_continuous (f := fun y : Fin n → Fv F v => y ⬝ᵥ t) (by fun_prop)
      refine ⟨_, mem_nhdsWithin_of_mem_nhds ((lc.isClopen_fiber (ψ (x ⬝ᵥ t))).isOpen.mem_nhds rfl), _,
        lc.isClopen_fiber (ψ (x ⬝ᵥ t)), le_rfl, fun Ψ hΨ => ?_⟩
      have e1 : h.mul (· ⬝ᵥ t) (by fun_prop) Ψ = (ψ (x ⬝ᵥ t) : ℂ) • Ψ := Subtype.ext (funext fun y => by
        by_cases e : (ψ (y ⬝ᵥ t) : ℂ) = ψ (x ⬝ᵥ t)
        · simp [Cond.mul, e]
        · simp [Cond.mul, hΨ y e])
      have e2 := congrArg (·.1 0) (hT t Ψ)
      rw [e1, map_smul] at e2
      simp only [Cond.mul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk] at e2
      rcases mul_eq_mul_right_iff.1 e2 with e3 | e3
      · exact absurd (Circle.coe_eq_one.1 (by simpa [dotProduct_comm] using e3)) e
      · exact e3
  obtain ⟨U, -, b, d⟩ := key
  exact d Φ fun x hx => image_eq_zero_of_notMem_tsupport fun e => hx (b e)
end LocalHarmonicAnalysis.WeilRepresentationPresentation
end
end
section
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.WeilRepresentationPresentation
open SymplecticTransfer AdelicSymplecticBasics
variable {K : Type} [Field K] {n : ℕ}
theorem exists_beta (g : Sp n K) : ∃ β : Sym n K, Om (g * (wSp n K * nS β * wSp n K)) := by
  classical
  obtain ⟨L, L', D, e⟩ := Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal g.val.toBlocks₂₁
  let a : GL (Fin n) K := GeneralLinearGroup.mkOfDetNeZero _ (by rw [TransvectionStruct.det_toMatrix_prod L]; exact one_ne_zero)
  let b : GL (Fin n) K := GeneralLinearGroup.mkOfDetNeZero _ (by rw [TransvectionStruct.det_toMatrix_prod L']; exact one_ne_zero)
  suffices h : ∃ β : Sym n K, Om (mS (invTranspose a) * g * mS b * (wSp n K * nS β * wSp n K)) by
    obtain ⟨β, h⟩ := h
    refine ⟨symCongruence (invTranspose b).val β, ?_⟩
    have e1 : mS b * wSp n K = wSp n K * mS (invTranspose b) := by rw [weylElement_mul_siegelLevi]; rfl
    have e2 : mS (invTranspose b) * wSp n K = wSp n K * mS b := by rw [weylElement_mul_siegelLevi]
    have : mS (invTranspose a) * g * mS b * (wSp n K * nS β * wSp n K) =
        mS (invTranspose a) * (g * (wSp n K * nS (symCongruence (invTranspose b).val β) * wSp n K) * mS b) := by
      simp only [mul_assoc]
      rw [← e2, ← mul_assoc (nS _), ← siegelLevi_mul_siegelUnipotent, ← mul_assoc (mS b), e1]; simp only [mul_assoc]
    rwa [this, Om_mS_mul_iff, Om_mul_mS_iff] at h
  have hc : (mS (invTranspose a) * g * mS b).val.toBlocks₂₁ = diagonal D := by
    rw [← e, Submonoid.coe_mul, Submonoid.coe_mul, ← fromBlocks_toBlocks g.val, siegelLevi_val, siegelLevi_val]
    simp only [fromBlocks_multiply, toBlocks_fromBlocks₂₁]
    have : ((invTranspose a)⁻¹).valᵀ = a.val := transpose_transpose _
    rw [this]; simp [a, b]
  generalize mS (invTranspose a) * g * mS b = h at hc
  obtain ⟨h, hh⟩ := h
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, h = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks h).symm⟩
  obtain rfl : c = diagonal D := hc
  have sy : diagonal D * dᵀ = d * diagonal D := by
    have := SymplecticGroup.mem_iff.1 hh
    simp only [J, fromBlocks_transpose, fromBlocks_multiply, diagonal_transpose] at this
    have := (fromBlocks_inj.1 this).2.2.2
    simpa [add_neg_eq_zero, eq_comm, -diagonal_neg, neg_add_eq_zero] using this
  let β : Sym n K := ⟨diagonal fun i => if D i = 0 then 1 else 0, isSymm_diagonal _⟩
  refine ⟨β, ?_⟩
  rw [Om, toBlocks_mul_weyl_unipotent_weyl]
  change IsUnit (d * β.1 - diagonal D)
  rw [← vecMul_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (vecMulLinear _)).2 fun x hx => ?_
  have hx : ∀ j, (x ᵥ* d) j * (if D j = 0 then 1 else 0) - x j * D j = 0 := fun j => by
    have := congrFun hx j
    simpa [vecMul_sub, ← vecMul_vecMul, β, vecMul_diagonal] using this
  have x0 : ∀ j, D j ≠ 0 → x j = 0 := fun j hj => by simpa [hj] using hx j
  have xc : x ᵥ* diagonal D = 0 := funext fun j => by
    by_cases hj : D j = 0 <;> simp [hj, x0, vecMul_diagonal]
  have xd : x ᵥ* d = 0 := funext fun j => by
    by_cases hj : D j = 0
    · simpa [hj] using hx j
    · change ∑ i, x i * d i j = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : D i = 0
      · have := congrFun (congrFun sy i) j
        simp only [diagonal_mul, mul_diagonal, hi, zero_mul] at this
        simp [(mul_eq_zero.1 this.symm).resolve_right hj]
      · simp [x0 i hi]
  have iu : IsUnit (fromBlocks a b (diagonal D) d) :=
    (isUnit_iff_isUnit_det _).2 (SymplecticGroup.symplectic_det hh)
  have := vecMul_injective_iff_isUnit.2 iu (a₁ := Sum.elim 0 x) (a₂ := 0) (by
    simp [vecMul_fromBlocks, xc, xd])
  exact funext fun i => congrFun this (.inr i)
theorem fin_roots (A B : Matrix (Fin n) (Fin n) K) {t0 : K} (h : IsUnit (A + t0 • B)) :
    {t : K | ¬ IsUnit (A + t • B)}.Finite := by
  classical
  let P : K[X] := (A.map C + (X : K[X]) • B.map C).det
  have e : ∀ t, P.eval t = (A + t • B).det := fun t => by
    rw [← coe_evalRingHom, RingHom.map_det]; congr 1; ext i j; simp; ring
  have : P ≠ 0 := fun h0 => by
    have := e t0
    rw [h0, eval_zero] at this
    exact ((isUnit_iff_isUnit_det _).1 h).ne_zero this.symm
  refine (P.roots.toFinset.finite_toSet).subset fun t ht => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots this, IsRoot, e]
  by_contra h'
  exact ht ((isUnit_iff_isUnit_det _).2 (Ne.isUnit h'))
theorem generic [Infinite K] (l : List (Sp n K)) :
    ∃ β : Sym n K, ∀ g ∈ l, Om (g * (wSp n K * nS β * wSp n K)) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons g l ih =>
    obtain ⟨β0, h0⟩ := ih
    obtain ⟨β1, h1⟩ := exists_beta g
    simp only [Om, toBlocks_mul_weyl_unipotent_weyl] at h0 h1 ⊢
    have : (⋃ x ∈ {x | x ∈ g :: l}, {t : K | ¬ IsUnit (x.val.toBlocks₂₂ * β0.1 - x.val.toBlocks₂₁ +
        t • (x.val.toBlocks₂₂ * (β1.1 - β0.1)))}).Finite := by
      refine (List.finite_toSet _).biUnion fun x hx => ?_
      rcases List.mem_cons.1 hx with rfl | hx
      · exact fin_roots _ _ (t0 := 1) (by convert h1 using 1; simp [Matrix.mul_sub])
      · exact fin_roots _ _ (t0 := 0) (by simpa using h0 x hx)
    obtain ⟨t, ht⟩ := this.exists_notMem
    refine ⟨⟨β0.1 + t • (β1.1 - β0.1), IsSymm.add β0.2 ((IsSymm.sub β1.2 β0.2).smul t)⟩, fun x hx => ?_⟩
    simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_not] at ht
    convert ht x hx using 1
    simp only [Matrix.mul_add, Matrix.mul_smul]; abel
theorem presentation [Infinite K] {H : Type} [Group H] (R : Rel n K H) :
    ∃ σ : Sp n K →* H, (∀ a, σ (mS a) = R.m a) ∧ (∀ b, σ (nS b) = R.u b) ∧ σ (wSp n K) = R.w := by
  classical
  have ex : ∀ g : Sp n K, ∃ a b β, Om g → g = (symplecticRelations n K).cell a b β := fun g => by
    by_cases h : Om g
    · obtain ⟨a, b, β, e⟩ := exists_bigcell h
      exact ⟨a, b, β, fun _ => e⟩
    · exact ⟨1, 0, 0, fun h' => absurd h' h⟩
  choose A B C hA using ex
  have val : ∀ a b β, R.cell (A ((symplecticRelations n K).cell a b β)) (B ((symplecticRelations n K).cell a b β))
      (C ((symplecticRelations n K).cell a b β)) = R.cell a b β := fun a b β => by
    obtain ⟨h1, h2, h3⟩ := cell_inj (hA _ (Om_spRel_cell a b β))
    rw [← h1, ← h2, ← h3]
  obtain ⟨σ, hσ⟩ := chunk {g | Om g} (fun g => R.cell (A g) (B g) (C g))
    (fun l => let ⟨_, h⟩ := generic l; ⟨_, h⟩) fun x y hx hy hxy => by
      have e := (symplecticRelations n K).cell_mul (A x) (B x) (C x) (A y) (B y) (C y)
      rw [← hA x hx, ← hA y hy] at e
      have u : IsUnit (symCongruence ((A y)⁻¹).val (C x) + B y).1 := by
        rw [Set.mem_ofPred_eq, e] at hxy
        change Om (mS _ * nS _ * mS _ * (wSp n K * nS _ * wSp n K) * nS _) at hxy
        rwa [Om_mul_nS_iff, mul_assoc, mul_assoc, Om_mS_mul_iff, Om_nS_mul_iff, Om_mS_mul_iff, Om_wSp_nS_wSp_iff_isUnit] at hxy
      obtain ⟨a, b, c, h⟩ := cell_mul' (A x) (A y) (B x) (C x) (B y) (C y) u
      have := h _ (symplecticRelations n K)
      rw [← hA x hx, ← hA y hy] at this
      rw [h, this, val]
  have k : ∀ a b β, σ (mS a * nS b * wSp n K * nS β) = R.m a * R.u b * R.w * R.u β := fun a b β =>
    (hσ _ (Om_spRel_cell a b β)).trans (val a b β)
  have w : σ (wSp n K) = R.w := by simpa [R.u_zero] using k 1 0 0
  exact ⟨σ, fun a => by simpa [R.u_zero, w] using k a 0 0, fun b => by simpa [R.u_zero, w] using k 1 b 0, w⟩
end LocalHarmonicAnalysis.WeilRepresentationPresentation
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.WeilRepresentationPresentation
open SymplecticTransfer AdelicSymplecticBasics
variable {K : Type} [Field K] {n : ℕ}
def dS (t : Fin n → Kˣ) : Sym n K := ⟨diagonal fun i => (t i).val, isSymm_diagonal _⟩
theorem exists_diag [CharZero K] (b : Sym n K) (h : IsUnit b.1) :
    ∃ (a : GL (Fin n) K) (t : Fin n → Kˣ), b = symCongruence a.val (dS t) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hs : LinearMap.IsSymm (Matrix.toBilin' b.1) := ⟨fun x y => by
    have h3 : b.1ᵀ = b.1 := b.2
    simp only [toBilin'_apply', RingHom.id_apply]
    rw [dotProduct_mulVec, ← mulVec_transpose, h3, dotProduct_comm]⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  let v' := v.reindex (finCongr (Module.finrank_fin_fun K))
  let P : Matrix (Fin n) (Fin n) K := of fun i j => v' i j
  have hP : IsUnit P := by
    rw [← linearIndependent_rows_iff_isUnit]; exact v'.linearIndependent
  obtain ⟨P', hP'⟩ := hP
  have e : ∀ i j, (P * b.1 * Pᵀ) i j = Matrix.toBilin' b.1 (v' i) (v' j) := fun i j => by
    rw [toBilin'_apply', dotProduct_mulVec]; rfl
  have d : P * b.1 * Pᵀ = diagonal fun i => (P * b.1 * Pᵀ) i i := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · rw [diagonal_apply_ne _ hij, e]
      simp only [v', Module.Basis.reindex_apply]
      exact hv fun h => hij ((finCongr _).symm.injective h)
  have u : IsUnit (P * b.1 * Pᵀ) := (hP' ▸ P'.isUnit).mul h |>.mul ((isUnit_transpose _).2 (hP' ▸ P'.isUnit))
  rw [d, isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at u
  refine ⟨P'⁻¹, fun i => Units.mk0 _ (u i (Finset.mem_univ _)), Subtype.ext ?_⟩
  change _ = _ * diagonal (fun i => (P * b.1 * Pᵀ) i i) * _
  rw [← d, ← hP']
  simp only [Matrix.mul_assoc, ← transpose_mul]; simp
theorem invTranspose_invTranspose₂ (a : GL (Fin n) K) : invTranspose (invTranspose a) = a := rfl
theorem invTranspose_inv (a : GL (Fin n) K) : invTranspose a⁻¹ = (invTranspose a)⁻¹ := rfl
def Rel.ofDiag [CharZero K] {H : Type} [Group H] (m : GL (Fin n) K →* H) (u : Sym n K → H) (w : H)
    (u_add : ∀ b b', u (b + b') = u b * u b') (r1 : ∀ a b, m a * u b = u (symCongruence a.val b) * m a)
    (r2 : ∀ a, w * m a = m (invTranspose a) * w)
    (r3 : ∀ t, w * u (dS t) * w = u (dS (-t⁻¹)) * m (dg (-t⁻¹)) * w * u (dS (-t⁻¹))) : Rel n K H :=
  ⟨m, u, w, u_add, r1, r2, fun b β c hc h => by
    have hb : IsUnit b.1 := by
      rw [isUnit_iff_isUnit_det]
      exact isUnit_of_mul_isUnit_left (y := β.1.det) (by
        rw [← det_mul, h, ← isUnit_iff_isUnit_det]; simp)
    obtain ⟨a, t, rfl⟩ := exists_diag b hb
    have e0 : (dS t).1 * (dS (-t⁻¹)).1 = -1 := by simp [dS, ← diagonal_neg]
    have e1 : β = symCongruence (invTranspose a).val (dS (-t⁻¹)) := Subtype.ext (hb.mul_left_cancel (by
      rw [h]
      change _ = a.val * _ * a.valᵀ * ((a⁻¹).valᵀ * _ * (a⁻¹).val)
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc a.valᵀ, ← transpose_mul, Units.inv_mul, transpose_one, Matrix.one_mul,
        ← Matrix.mul_assoc (dS t).1, e0]; simp))
    have e2 : c = invTranspose a * dg (-t⁻¹) * a⁻¹ := Units.ext (by rw [hc, e1]; rfl)
    have e3 : u (symCongruence a.val (dS t)) = m a * u (dS t) * m a⁻¹ := by rw [r1]; simp
    have e4 : u β = m (invTranspose a) * u (dS (-t⁻¹)) * m (invTranspose a)⁻¹ := by rw [r1, e1]; simp
    have e5 : m a⁻¹ * w = w * m (invTranspose a)⁻¹ := by rw [r2]; rfl
    rw [e3, e4, e2]
    simp only [map_mul, mul_assoc, e5]
    rw [← mul_assoc w (m a), r2, ← mul_assoc w (m (invTranspose a)⁻¹), r2, invTranspose_inv, invTranspose_invTranspose₂]
    have := r3 t
    simp only [map_inv, mul_assoc, inv_mul_cancel_left] at this ⊢
    rw [← mul_assoc w (m (invTranspose a)), r2, invTranspose_invTranspose₂]
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← map_inv m a, e5, map_inv]
    have := congrArg (fun x => m (invTranspose a) * x * (m (invTranspose a))⁻¹) this
    simpa only [mul_assoc] using this⟩
structure WeilCentralExtension (n : ℕ) (K : Type) [Field K] (E : Type) [Group E] where
  p : E →* Sp n K
  z : ℂˣ →* E
  cen : ∀ c x, z c * x = x * z c
  inj : Function.Injective z
  ker : ∀ x, p x = 1 ↔ ∃ c, x = z c
  M : GL (Fin n) K →* E
  N : Sym n K → E
  W : E
  pM : ∀ a, p (M a) = mS a
  pN : ∀ a, p (N a) = nS a
  pW : p W = wSp n K
  N_add : ∀ b b', N (b + b') = N b * N b'
  r1 : ∀ a b, M a * N b = N (symCongruence a.val b) * M a
  δ : Kˣ →* ℂˣ
  r2 : ∀ a, W * M a = z (δ (GeneralLinearGroup.det a)) * (M (invTranspose a) * W)
  g : Kˣ → ℂˣ
  r3 : ∀ t, W * N (dS t) * W = z (∏ i, g (t i)) * (N (dS (-t⁻¹)) * M (dg (-t⁻¹)) * W * N (dS (-t⁻¹)))
  g_sq : ∀ t s, g (t * s ^ 2) = g t * δ s
  g_mul : ∀ a b, g a ^ 2 * g b ^ 2 = g 1 ^ 2 * g (a * b) ^ 2
variable {E : Type} [Group E] (D : WeilCentralExtension n K E)
def WeilCentralExtension.κ : Kˣ →* ℂˣ := MonoidHom.mk' (fun t => g D 1 ^ 2 / g D t ^ 2) fun a b => by
  rw [div_mul_div_comm, D.g_mul a b, mul_div_mul_left_eq_div]
theorem WeilCentralExtension.κ_sq (s) : D.κ s ^ 2 * D.δ s ^ 2 = 1 := by
  rw [← map_pow]
  change D.g 1 ^ 2 / D.g (s ^ 2) ^ 2 * _ = 1
  have := D.g_sq 1 s
  rw [one_mul] at this
  rw [this, mul_pow]; simp
theorem WeilCentralExtension.exists_cover [CharZero K] (μ : Kˣ → ℂˣ) (hμ : ∀ t, μ t ^ 2 = D.κ t) (γ0 : ℂˣ)
    (hγ : γ0 ^ 2 * (D.g 1 ^ 2) ^ n = D.κ (-1) ^ n) : ∃ G : Subgroup E, (∀ g, ∃ x ∈ G, D.p x = g) ∧
    (∀ c, D.z c ∈ G ↔ c = 1 ∨ c = -1) ∧ (∀ a, D.z (μ (GeneralLinearGroup.det a)) * D.M a ∈ G) ∧
    (∀ b, D.N b ∈ G) ∧ D.z γ0 * D.W ∈ G := by
  let Z : Subgroup E := (powMonoidHom 2 : ℂˣ →* ℂˣ).ker.map D.z
  have : Z.Normal := ⟨by rintro _ ⟨c, hc, rfl⟩ g; rw [← D.cen]; simpa using ⟨c, hc, rfl⟩⟩
  let q := QuotientGroup.mk' Z
  have qz : ∀ c c', c ^ 2 = c' ^ 2 → q (D.z c) = q (D.z c') := fun c c' h =>
    QuotientGroup.eq.2 ⟨c⁻¹ * c', by simp [mul_pow, h], by simp⟩
  have zc : ∀ c x y, x * (q (D.z c) * y) = q (D.z c) * (x * y) := fun c x y => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z x
    rw [← mul_assoc, ← map_mul, ← D.cen, map_mul, mul_assoc]
  have zz : ∀ c c' y, q (D.z c) * (q (D.z c') * y) = q (D.z (c * c')) * y := fun c c' y => by
    simp only [map_mul, mul_assoc]
  let R : Rel n K (E ⧸ Z) := Rel.ofDiag
    (MonoidHom.mk' (fun a => q (D.z (μ (GeneralLinearGroup.det a))) * q (D.M a)) fun a b => by
      rw [mul_assoc, zc _ (q (D.M a)), zz, map_mul D.M, map_mul q, qz _ _]
      simp only [mul_pow, hμ, map_mul])
    (fun b => q (D.N b)) (q (D.z γ0) * q D.W) (fun b b' => by rw [D.N_add, map_mul])
    (fun a b => by
      simp only [MonoidHom.mk'_apply]
      rw [zc, mul_assoc, ← map_mul q (D.M a), D.r1, map_mul])
    (fun a => by
      simp only [MonoidHom.mk'_apply, mul_assoc]
      rw [zc _ (q D.W), ← map_mul q D.W, D.r2, zc _ (q (D.M _)), map_mul q (D.z _), zz, zz, zz, map_mul q, qz]
      have : GeneralLinearGroup.det (invTranspose a) = (GeneralLinearGroup.det a)⁻¹ := by
        rw [← map_inv]; exact Units.ext (det_transpose _)
      have h := D.κ_sq (GeneralLinearGroup.det a)
      simp only [mul_pow, hμ, this, map_inv]
      rw [mul_comm (_⁻¹), mul_assoc, mul_right_inj, eq_inv_iff_mul_eq_one, ← h, sq (D.κ _)]
      simp only [mul_comm, mul_left_comm, mul_assoc])
    (fun t => by
      simp only [MonoidHom.mk'_apply, mul_assoc]
      have := congrArg q (D.r3 t)
      simp only [map_mul, mul_assoc] at this
      rw [zc _ (q (D.N _)), zc _ (q D.W), this, zc _ (q (D.M _)), zc _ (q (D.N _)), zc _ (q (D.N _)), zz, zz, zz, qz]
      have e : GeneralLinearGroup.det (dg (-t⁻¹)) = ∏ i, (-1 * (t i)⁻¹) := Units.ext (by simp [dg])
      have e' : ∀ i, D.g (t i) ^ 2 = D.g 1 ^ 2 * (D.κ (t i))⁻¹ := fun i => by simp [WeilCentralExtension.κ]
      simp only [mul_pow, hμ, e, map_prod, map_mul, map_inv, ← Finset.prod_pow, e', Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [map_pow D.κ (-1), ← hγ]
      ac_rfl)
  obtain ⟨σ, hm, hu, hw⟩ := presentation R
  let G : Subgroup E := (σ.comp D.p).eqLocus q
  have pz : ∀ c, D.p (D.z c) = 1 := fun c => (D.ker _).2 ⟨c, rfl⟩
  have g1 : ∀ a, D.z (μ (GeneralLinearGroup.det a)) * D.M a ∈ G := fun a => by
    change σ (D.p _) = _
    rw [map_mul, pz, one_mul, D.pM, hm, map_mul]; rfl
  have g2 : ∀ b, D.N b ∈ G := fun b => by
    change σ (D.p _) = _
    rw [D.pN, hu]; rfl
  have g3 : D.z γ0 * D.W ∈ G := by
    change σ (D.p _) = _
    rw [map_mul, pz, one_mul, D.pW, hw, map_mul]; rfl
  refine ⟨G, fun g => WhittakerFunctionals.mem_of_siegelParabolic_weyl_mem (G.map D.p) (fun a => ⟨_, g1 a, by simp [pz, D.pM]⟩) (fun b => ⟨_, g2 b, D.pN b⟩)
    ⟨_, g3, by simp [pz, D.pW]⟩ g, fun c => ?_, g1, g2, g3⟩
  change σ (D.p _) = _ ↔ _
  rw [pz, map_one, eq_comm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_map_iff_mem D.inj,
    MonoidHom.mem_ker, powMonoidHom_apply]
  rw [Units.ext_iff, Units.ext_iff, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, sq_eq_one_iff]; rfl
end LocalHarmonicAnalysis.WeilRepresentationPresentation
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.WeilRepresentationPresentation
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
abbrev SchwartzBruhatEnd (n : ℕ) (v : Pl F) := Module.End ℂ (SchwartzBruhatSpace n v)
def cmp (e : (Fin n → Fv F v) ≃ₜ (Fin n → Fv F v)) : SchwartzBruhatEnd n v where
  toFun Φ := ⟨fun x => Φ.1 (e x), Φ.2.1.comp_continuous e.continuous, Φ.2.2.comp_homeomorph e⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem schwartzBruhatEnd_ext {A B : SchwartzBruhatEnd n v} (h : ∀ Φ x, (A Φ).1 x = (B Φ).1 x) : A = B :=
  LinearMap.ext fun Φ => Subtype.ext (funext (h Φ))
def opM : GL (Fin n) (Fv F v) →* SchwartzBruhatEnd n v where
  toFun a := cmp (vecMulH a)
  map_one' := schwartzBruhatEnd_ext fun Φ x => congrArg Φ.1 (vecMul_one x)
  map_mul' a b := schwartzBruhatEnd_ext fun Φ x => congrArg Φ.1 (vecMul_vecMul x a.val b.val).symm
theorem leviOperator_apply (a : GL (Fin n) (Fv F v)) (Φ x) : (opM a Φ).1 x = Φ.1 (x ᵥ* a.val) := rfl
variable (h : Cond ψ c)
include h
def Cond.ρ (a : Fin n ⊕ Fin n → Fv F v) : SchwartzBruhatEnd n v :=
  h.mul (fun x => x ⬝ᵥ (a ∘ Sum.inr) + (a ∘ Sum.inl) ⬝ᵥ (a ∘ Sum.inr) / 2) (by fun_prop) *
    cmp (Homeomorph.addRight (a ∘ Sum.inl))
theorem Cond.ρ_apply (a) (Φ : SchwartzBruhatSpace n v) : (h.ρ a Φ).1 = localHeisenbergAction ψ a Φ.1 := rfl
def Cond.N (b : Sym n (Fv F v)) : SchwartzBruhatEnd n v := h.mul (fun x => (x ᵥ* b.1) ⬝ᵥ x / 2) (by fun_prop)
theorem Cond.N_apply (b) (Φ : SchwartzBruhatSpace n v) (x) : (h.N b Φ).1 x = ψ ((x ᵥ* b.1) ⬝ᵥ x / 2) * Φ.1 x := rfl
theorem Cond.N_add (b b' : Sym n (Fv F v)) : h.N (b + b') = h.N b * h.N b' := schwartzBruhatEnd_ext fun Φ x => by
  simp [h.N_apply, vecMul_add, add_div, ψ.map_add_eq_mul, mul_assoc]
theorem Cond.N_zero : h.N (0 : Sym n (Fv F v)) = 1 := schwartzBruhatEnd_ext fun Φ x => by simp [h.N_apply]
theorem Cond.levi_mul_unipotent_operator (a) (b : Sym n (Fv F v)) : opM a * h.N b = h.N (symCongruence a.val b) * opM a := schwartzBruhatEnd_ext fun Φ x => by
  simp only [Module.End.mul_apply, h.N_apply, leviOperator_apply, symCongruence_val, ← vecMul_vecMul, vecMul_transpose]
  rw [dotProduct_comm (_ *ᵥ _), dotProduct_mulVec, dotProduct_comm]
theorem Cond.weylOperator_mul_leviOperator (a : GL (Fin n) (Fv F v)) : h.W * opM a = ((‖a.val.det‖⁻¹ : ℝ) : ℂ) • (opM (invTranspose a) * h.W) :=
  schwartzBruhatEnd_ext fun Φ y => by
    have := vec_integral_vecMul (integralVectorHaar n v) a fun x => Φ.1 x * (ψ (x ⬝ᵥ (y ᵥ* (invTranspose a).val)) : ℂ)
    refine Eq.trans ?_ this
    rw [Module.End.mul_apply, h.W_apply]; congr 1; funext x
    rw [leviOperator_apply, ← dotProduct_mulVec]
    change _ = _ * (ψ (x ⬝ᵥ a.val *ᵥ (y ᵥ* (a⁻¹).valᵀ)) : ℂ)
    rw [vecMul_transpose, mulVec_mulVec]; simp
theorem Cond.schur (T : SchwartzBruhatEnd n v) (hT : ∀ a, T * h.ρ a = h.ρ a * T) : ∃ z : ℂ, T = z • 1 := by
  have k : ∀ Φ : SchwartzBruhatSpace n v, (T Φ).1 0 = (T (ind n v 0)).1 0 * Φ.1 0 := fun Φ => by
    have := h.schur0 T (fun y Ψ => by
      have e : h.ρ (Sum.elim 0 y) = h.mul (· ⬝ᵥ y) (by fun_prop) := schwartzBruhatEnd_ext fun Φ x => by
        simp [h.ρ_apply, localHeisenbergAction, Cond.mul]
      have := LinearMap.congr_fun (hT (Sum.elim 0 y)) Ψ
      rwa [e] at this) (Φ - Φ.1 0 • ind n v 0) (by simp [ind])
    rw [map_sub, map_smul] at this
    simp only [AddSubgroupClass.coe_sub, SetLike.val_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    linear_combination this
  refine ⟨(T (ind n v 0)).1 0, schwartzBruhatEnd_ext fun Φ x => ?_⟩
  have e : ∀ Ψ : SchwartzBruhatSpace n v, (h.ρ (Sum.elim x 0) Ψ).1 0 = Ψ.1 x := fun Ψ => by simp [h.ρ_apply, localHeisenbergAction]
  rw [← e, ← Module.End.mul_apply, ← hT, Module.End.mul_apply, k, e]; rfl
def Cond.IntertwinesTwist (g : Sp n (Fv F v)) (A : SchwartzBruhatEnd n v) : Prop := ∀ a, A * h.ρ a = h.ρ (a ᵥ* (g⁻¹).val) * A
theorem Cond.IntertwinesTwist.mul {g g' : Sp n (Fv F v)} {A A'} (a : h.IntertwinesTwist g A) (b : h.IntertwinesTwist g' A') : h.IntertwinesTwist (g * g') (A * A') :=
  fun x => by rw [mul_assoc, b, ← mul_assoc, a, _root_.mul_inv_rev, Submonoid.coe_mul, vecMul_vecMul, mul_assoc]
theorem Cond.itw_symplectic_generators : (∀ a : GL (Fin n) (Fv F v), h.IntertwinesTwist (mS a) (opM a)) ∧ (∀ b : Sym n (Fv F v), h.IntertwinesTwist (nS b) (h.N b)) ∧
    h.IntertwinesTwist (wSp n _) h.W := by
  let _ : Invertible (2 : Fv F v) := invertibleOfNonzero two_ne_zero
  have eh : ∀ a (Φ : (Fin n → Fv F v) → ℂ), CellEstimates.heis ψ a Φ = localHeisenbergAction ψ a Φ := fun a Φ => by
    funext x
    rw [CellEstimates.heis, localHeisenbergAction, invOf_eq_inv, inv_mul_eq_div]; rfl
  refine ⟨fun a r => LinearMap.ext fun Φ => Subtype.ext ?_, fun b r => LinearMap.ext fun Φ => Subtype.ext ?_,
    fun r => LinearMap.ext fun Φ => Subtype.ext ?_⟩
  · have k := CellEstimates.weilLevi_heisenberg ψ 1 a.val (a⁻¹).val (by simp) Φ.1 r
    have o : ∀ Ψ : SchwartzBruhatSpace n v, (opM a Ψ).1 = CellEstimates.omM 1 a.val Ψ.1 := fun Ψ => funext fun y => (one_mul _).symm
    rw [eh, eh] at k
    rw [← siegelLevi_inv, siegelLevi_val, inv_inv, Module.End.mul_apply, Module.End.mul_apply, o, h.ρ_apply, h.ρ_apply, o]
    exact k
  · have k := CellEstimates.weilUnipotent_heisenberg ψ b.1 b.2 Φ.1 r
    rw [eh, eh] at k
    have o : ∀ Ψ : SchwartzBruhatSpace n v, (h.N b Ψ).1 = CellEstimates.omN ψ b.1 Ψ.1 := fun Ψ => funext fun y => by
      rw [h.N_apply, CellEstimates.omN, invOf_eq_inv, inv_mul_eq_div, dotProduct_mulVec]
    rw [← siegelUnipotent_neg₂, siegelUnipotent_val, Module.End.mul_apply, Module.End.mul_apply, o, h.ρ_apply, h.ρ_apply, o]
    exact k
  · have k := CellEstimates.weilWeylElement_heisenberg (integralVectorHaar n v) ψ 1 Φ.1 r
    rw [eh, eh] at k
    have o : ∀ Ψ : SchwartzBruhatSpace n v, (h.W Ψ).1 = CellEstimates.omW (integralVectorHaar n v) ψ 1 Ψ.1 := fun Ψ => funext fun y => (one_mul _).symm
    rw [wSp_inv_val, Module.End.mul_apply, Module.End.mul_apply, o, h.ρ_apply, h.ρ_apply, o]
    exact k
theorem ind_neg (k : ℤ) : opM (dg fun _ => -1) (ind n v k) = ind n v k := Subtype.ext (funext fun x => by
  have : x ᵥ* (dg fun _ => -1 : GL (Fin n) (Fv F v)).val = -x := by funext i; simp [dg, vecMul_diagonal]
  rw [leviOperator_apply, this]; simp [ind])
theorem Cond.WW : h.W * h.W = ((qv v ^ (n * c) : ℝ) : ℂ) • opM (dg fun _ : Fin n => (-1 : (Fv F v)ˣ)) := by
  have sq : (dg fun _ : Fin n => (-1 : (Fv F v)ˣ)) * (dg fun _ => -1) = 1 := by
    rw [← diagonalGL_mul₂, ← diagonalGL_one₃]; congr 1; funext; simp
  have := (h.itw_symplectic_generators.2.2.mul h h.itw_symplectic_generators.2.2).mul h (h.itw_symplectic_generators.1 (dg fun _ : Fin n => -1))
  rw [wSp_sq, ← siegelLevi_mul, sq, siegelLevi_one₂] at this
  obtain ⟨z, hz⟩ := h.schur (n := n) (h.W * h.W * opM (dg fun _ => -1)) fun a => by simpa using this a
  have e := congrArg (fun T : SchwartzBruhatEnd n v => (T (ind n v 0)).1 0) hz
  simp only [Module.End.mul_apply, ind_neg h, h.W_ind, map_smul] at e
  have : z = (qv v ^ (n * c) : ℝ) := by simpa [ind] using e.symm
  rw [← this, ← smul_one_mul z, ← hz, mul_assoc, ← map_mul, sq, map_one, mul_one]
theorem Cond.W_unit : IsUnit (h.W : SchwartzBruhatEnd n v) := by
  have : IsUnit (h.W * h.W : SchwartzBruhatEnd n v) := by
    rw [h.WW, Algebra.smul_def]
    exact (IsUnit.map _ (Ne.isUnit (by exact_mod_cast (residueCard_zpow_pos _).ne'))).mul ((Group.isUnit _).map opM)
  exact ((Commute.refl _).isUnit_mul_iff.1 this).1
def Cond.E (n : ℕ) : Subgroup (Sp n (Fv F v) × (SchwartzBruhatEnd n v)ˣ) where
  carrier := {x | h.IntertwinesTwist x.1 x.2.val}
  one_mem' := fun a => by simp
  mul_mem' := fun a b => a.mul h b
  inv_mem' := fun {x} hx a => by
    have := hx (a ᵥ* x.1.val)
    rw [vecMul_vecMul, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, vecMul_one] at this
    rw [Prod.fst_inv, Prod.snd_inv, inv_inv, Units.eq_mul_inv_iff_mul_eq, mul_assoc, ← this, Units.inv_mul_cancel_left]
def Cond.p : h.E n →* Sp n (Fv F v) := (MonoidHom.fst _ _).comp (h.E n).subtype
def Cond.ω : h.E n →* SchwartzBruhatEnd n v := (Units.coeHom _).comp ((MonoidHom.snd _ _).comp (h.E n).subtype)
theorem Cond.E_ext {x y : h.E n} (a : h.p x = h.p y) (b : h.ω x = h.ω y) : x = y :=
  Subtype.ext (Prod.ext a (Units.ext b))
def Cond.z : ℂˣ →* h.E n := MonoidHom.codRestrict
  (MonoidHom.prod 1 (Units.map (algebraMap ℂ (SchwartzBruhatEnd n v)).toMonoidHom)) _ fun z a => by
    simp [Algebra.commutes]
theorem Cond.ω_z (z : ℂˣ) : h.ω (h.z z : h.E n) = z.val • 1 := Algebra.algebraMap_eq_smul_one (A := SchwartzBruhatEnd n v) z.val
theorem Cond.ω_z_mul (z : ℂˣ) (x : h.E n) : h.ω (h.z z * x) = z.val • h.ω x := by rw [map_mul, h.ω_z, smul_one_mul]
theorem Cond.p_z (z : ℂˣ) : h.p (h.z z : h.E n) = 1 := rfl
theorem Cond.ker (x : h.E n) : h.p x = 1 ↔ ∃ z, x = h.z z := by
  refine ⟨fun e => ?_, by rintro ⟨z, rfl⟩; rfl⟩
  have e' : x.1.1 = 1 := e
  obtain ⟨z, hz⟩ := h.schur (h.ω x) fun a => by have := x.2 a; rw [e', inv_one, OneMemClass.coe_one, vecMul_one] at this; exact this
  have z0 : z ≠ 0 := by
    rintro rfl
    have := congrArg (fun T : SchwartzBruhatEnd n v => (T (ind n v 0)).1 0) (map_mul h.ω x x⁻¹)
    simp [hz, ind] at this
  exact ⟨Units.mk0 z z0, h.E_ext e (by rw [hz, h.ω_z]; rfl)⟩
theorem Cond.z_inj : Function.Injective (h.z : ℂˣ → h.E n) := fun a b e => Units.ext (by
  have := congrArg (fun T => (h.ω T (ind n v 0)).1 0) e
  simpa [h.ω_z, ind] using this)
theorem Cond.z_cen (z) (x : h.E n) : h.z z * x = x * h.z z :=
  h.E_ext (by simp [h.p_z]) (by simp [h.ω_z])
def Cond.eM : GL (Fin n) (Fv F v) →* h.E n :=
  MonoidHom.codRestrict (MonoidHom.prod siegelLeviHom₂ opM.toHomUnits) _ h.itw_symplectic_generators.1
def Cond.eN (b : Sym n (Fv F v)) : h.E n :=
  ⟨(nS b, ⟨h.N b, h.N (-b), by rw [← h.N_add, add_neg_cancel, h.N_zero],
    by rw [← h.N_add, neg_add_cancel, h.N_zero]⟩), h.itw_symplectic_generators.2.1 b⟩
def Cond.eW : h.E n := ⟨(wSp n _, h.W_unit.unit), h.itw_symplectic_generators.2.2⟩
theorem Cond.ω_M (a) : h.ω (h.eM a : h.E n) = opM a := rfl
theorem Cond.ω_N (a) : h.ω (h.eN a : h.E n) = h.N a := rfl
theorem Cond.ω_W : h.ω (h.eW : h.E n) = h.W := rfl
theorem Cond.p_M (a) : h.p (h.eM a : h.E n) = mS a := rfl
theorem Cond.p_N (a) : h.p (h.eN a : h.E n) = nS a := rfl
theorem Cond.p_W : h.p (h.eW : h.E n) = wSp n _ := rfl
end LocalHarmonicAnalysis.WeilRepresentationPresentation
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.WeilRepresentationPresentation
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem isotropic_diagonal_quadratic_five (c : Fin 5 → Fv F v) : ∃ x : Fin 5 → Fv F v, x ≠ 0 ∧ ∑ i, c i * (x i * x i) = 0 := by
  by_contra! hh
  let Q : QuadraticForm (Fv F v) (Fin 5 → Fv F v) := QuadraticMap.weightedSumSquares (Fv F v) c
  have Qv : ∀ x, Q x = ∑ i, c i * (x i * x i) := fun x => by simp [Q]
  have an : ∀ x, Q x = 0 → x = 0 := fun x h => by by_contra e; exact hh x e (Qv x ▸ h)
  have Q1 : ∀ i, Q (Pi.single i 1) = c i := fun i => by simp [Qv, Pi.single_apply]
  have c0 : ∀ i, c i ≠ 0 := fun i h => by simpa using congrFun (an _ ((Q1 i).trans h)) i
  have pol : ∀ x i, QuadraticMap.polar Q x (Pi.single i 1) = 2 * c i * x i := fun x i => by
    rw [QuadraticMap.polar, Q1, Qv, Qv, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp; ring
    · intro j _ h; simp [h]
    · simp
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x, ‖Q x‖ ≤ 1 → ‖x‖ ≤ R := by
    refine ⟨∑ i, √‖c i‖ / ‖2 * c i‖, fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      le_trans ?_ (Finset.single_le_sum (f := fun i => √‖c i‖ / ‖2 * c i‖) (fun _ _ => by positivity) (Finset.mem_univ i))⟩
    have := pol_le Q an x (Pi.single i 1)
    rw [pol, Q1, norm_mul] at this
    rw [le_div_iff₀' (norm_pos_iff.2 (mul_ne_zero two_ne_zero (c0 i)))]
    exact Real.le_sqrt_of_sq_le (this.trans (mul_le_of_le_one_left (norm_nonneg _) hx))
  obtain ⟨x1, x2, hx⟩ := approx2 Q an 1 one_ne_zero
  obtain ⟨y1, y2, hy⟩ := approx2 Q an (unif v).val (unif v).ne_zero
  have hW : Submodule.span (Fv F v) (Set.range ![x1, x2, y1, y2]) < ⊤ := by
    apply Submodule.lt_top_of_finrank_lt_finrank
    exact lt_of_le_of_lt (finrank_range_le_card _) (by simp)
  obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ hW
  have z : ∀ i, φ (![x1, x2, y1, y2] i) = 0 := fun i => hφ (Submodule.subset_span ⟨i, rfl⟩)
  have z0 : φ x1 = 0 := z 0
  have z1 : φ x2 = 0 := z 1
  have z2 : φ y1 = 0 := z 2
  have z3 : φ y2 = 0 := z 3
  have q0 := residueCard_pos₃ v
  have step : ∀ x, ‖Q x‖ ≤ 1 → ∃ x', ‖Q x'‖ ≤ 1 ∧ ‖φ x‖ = (qv v)⁻¹ * ‖φ x'‖ := fun x h => by
    obtain ⟨a, b, h1⟩ := hx x (by simpa using h)
    rw [norm_one, norm_lt_one_iff, ← norm_unif] at h1
    obtain ⟨a', b', h2⟩ := hy _ h1
    refine ⟨((unif v)⁻¹).val • (x + (a • x1 + b • x2) + (a' • y1 + b' • y2)), ?_, ?_⟩
    · rw [norm_unif, ← _root_.zpow_neg_one, show (-1 : ℤ) = -2 + 1 by rfl, norm_lt_zpow_iff] at h2
      rw [QuadraticMap.map_smul, smul_eq_mul, norm_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_unif, inv_inv]
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
      rw [_root_.zpow_neg, zpow_two]; exact mul_inv_cancel₀ (by positivity)
    · simp [z0, z1, z2, z3, norm_unif, q0.ne']
  let φ' := LinearMap.toContinuousLinearMap φ
  have bd : ∀ m : ℕ, ∀ x, ‖Q x‖ ≤ 1 → ‖φ x‖ ≤ (qv v)⁻¹ ^ m * (‖φ'‖ * R) := fun m => by
    induction m with
    | zero => intro x h; rw [pow_zero, one_mul]; exact (φ'.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hR x h) (norm_nonneg _))
    | succ m ih =>
      intro x h
      obtain ⟨x', h', e⟩ := step x h
      rw [e, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih x' h') (by positivity)
  have zero : ∀ x, ‖Q x‖ ≤ 1 → φ x = 0 := fun x h => norm_le_zero_iff.1 (by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 q0).le (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v))).mul_const (‖φ'‖ * R)
    rw [zero_mul] at this
    exact ge_of_tendsto' this fun m => bd m x h)
  refine φ0 (LinearMap.ext fun x => ?_)
  obtain ⟨t, t0, ht⟩ := NormedField.exists_norm_lt (Fv F v) (lt_min one_pos (inv_pos.2 (lt_add_of_le_of_pos (norm_nonneg (Q x)) one_pos)))
  have := zero (t • x) (by
    rw [QuadraticMap.map_smul, smul_eq_mul, norm_mul, norm_mul]
    have h1 := (lt_min_iff.1 ht).1
    have h2 := (lt_inv_comm₀ t0 (by positivity)).1 (lt_min_iff.1 ht).2
    rw [← one_div, lt_div_iff₀ t0] at h2
    nlinarith [norm_nonneg (Q x), mul_nonneg t0.le (norm_nonneg (Q x))])
  simpa [norm_pos_iff.1 t0] using this
theorem rep_neg_one (a b : Fv F v) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y z w : Fv F v, x ^ 2 - a * y ^ 2 - b * z ^ 2 + a * b * w ^ 2 = -1 := by
  obtain ⟨x, x0, h⟩ := isotropic_diagonal_quadratic_five ![1, -a, -b, a * b, 1]
  simp only [Fin.sum_univ_five, cons_val] at h
  by_cases h4 : x 4 = 0
  · rw [h4] at h
    by_cases h0 : x 0 = 0
    swap
    · exact ⟨1 - x 0 / x 0 ^ 2 * x 0, -(x 0 / x 0 ^ 2) * x 1, -(x 0 / x 0 ^ 2) * x 2, -(x 0 / x 0 ^ 2) * x 3, by
        field_simp; linear_combination h⟩
    by_cases h1 : x 1 = 0
    swap
    · exact ⟨(1 - a) / (2 * a * x 1) * x 0, 1 + (1 - a) / (2 * a * x 1) * x 1, (1 - a) / (2 * a * x 1) * x 2,
        (1 - a) / (2 * a * x 1) * x 3, by field_simp; linear_combination (1 - a) ^ 2 * h⟩
    by_cases h2 : x 2 = 0
    swap
    · exact ⟨(1 - b) / (2 * b * x 2) * x 0, (1 - b) / (2 * b * x 2) * x 1, 1 + (1 - b) / (2 * b * x 2) * x 2,
        (1 - b) / (2 * b * x 2) * x 3, by field_simp; linear_combination (1 - b) ^ 2 * h⟩
    have h3 : x 3 = 0 := by simpa [h0, h1, h2, ha, hb] using h
    exact absurd (funext fun i => by fin_cases i <;> assumption) x0
  · exact ⟨x 0 / x 4, x 1 / x 4, x 2 / x 4, x 3 / x 4, by field_simp; linear_combination h⟩
theorem quat_neg (a b : (Fv F v)ˣ) : ∃ A : GL (Fin 4) (Fv F v), ‖A.val.det‖ = 1 ∧
    symCongruence A.val (dS ![1, -a, -b, a * b]) = dS ![-1, a, b, -(a * b)] := by
  obtain ⟨x, y, z, w, h⟩ := rep_neg_one a.val b.val a.ne_zero b.ne_zero
  let A : Matrix (Fin 4) (Fin 4) (Fv F v) := !![x, y, z, w; a * y, x, a * w, z; b * z, -b * w, x, -y;
    -(a * b) * w, b * z, -a * y, x]
  have e : A * (dS ![1, -a, -b, a * b]).1 * Aᵀ = (dS ![-1, a, b, -(a * b)]).1 := by
    refine Matrix.ext fun i j => ?_
    rw [mul_apply]
    simp only [dS, mul_diagonal, Fin.sum_univ_four, transpose_apply, cons_val, Units.val_neg, Units.val_mul, Units.val_one]
    fin_cases i <;> fin_cases j <;> simp [A, -mul_eq_zero, diagonal] <;>
      first | ring1 | linear_combination h | linear_combination (-a.val) * h | linear_combination (-b.val) * h
            | linear_combination (a.val * b.val) * h
  have d := congrArg det e
  simp only [det_mul, det_transpose, dS, det_diagonal, Fin.prod_univ_four, cons_val, Units.val_neg, Units.val_mul,
    Units.val_one] at d
  have d2 : A.det ^ 2 = 1 := mul_right_cancel₀ (b := (a.val * b.val) ^ 2) (by simp) (by linear_combination d)
  have d3 : ‖A.det‖ = 1 := by
    rcases sq_eq_one_iff.1 d2 with h | h <;> simp [h]
  exact ⟨GeneralLinearGroup.mkOfDetNeZero A (norm_pos_iff.1 (d3 ▸ one_pos)), d3, Subtype.ext e⟩
theorem hyp_plane {K : Type} [Field K] [CharZero K] (a : Kˣ) : ∃ A : GL (Fin 2) K, A.val.det = a ∧
    symCongruence A.val (dS ![1, -1]) = dS ![a, -a] := by
  let A : Matrix (Fin 2) (Fin 2) K := !![(a + 1) / 2, (a - 1) / 2; (a - 1) / 2, (a + 1) / 2]
  have d : A.det = a := by simp [A, det_fin_two]; ring
  refine ⟨GeneralLinearGroup.mkOfDetNeZero A (d ▸ a.ne_zero), d, Subtype.ext ?_⟩
  ext i j
  rw [symCongruence_val, mul_apply]
  simp only [dS, mul_diagonal, Fin.sum_univ_two, transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [A, diagonal] <;> ring
end LocalHarmonicAnalysis.WeilRepresentationPresentation
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.WeilRepresentationPresentation
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
def normMonoidHomComplex (v : Pl F) : Fv F v →* ℂ where
  toFun x := (‖x‖ : ℝ)
  map_one' := by simp
  map_mul' := by simp
def δv (v : Pl F) : (Fv F v)ˣ →* ℂˣ := (Units.map (normMonoidHomComplex v))⁻¹
theorem δv_val (t : (Fv F v)ˣ) : (δv v t).val = ((‖t.val‖⁻¹ : ℝ) : ℂ) := by simp [δv, normMonoidHomComplex]
def J (Φ : SchwartzBruhatSpace n v) : ℂ := ∫ x, Φ.1 x ∂integralVectorHaar n v
theorem J_smul (a : ℂ) (Φ : SchwartzBruhatSpace n v) : J (a • Φ) = a * J Φ := by simp [J, integral_const_mul]
theorem J_M (a : GL (Fin n) (Fv F v)) (Φ : SchwartzBruhatSpace n v) : J (opM a Φ) = (‖a.val.det‖⁻¹ : ℝ) * J Φ :=
  vec_integral_vecMul _ a Φ.1
theorem J_ind (k : ℤ) : J (ind n v k) = (qv v ^ (n * k) : ℝ) := by
  rw [← int_ball, ← int_ind]; simp [J]
def I1 (ψ : AddChar (Fv F v) Circle) (t : (Fv F v)ˣ) (k : ℤ) : ℂ :=
  ∫ x in {x | ‖x‖ ≤ qv v ^ k}, (ψ (x * t * x / 2) : ℂ) ∂localFieldHaar v
theorem dS_mul_dS_neg_inv {K : Type} [Field K] (t : Fin n → Kˣ) : (dS t).1 * (dS (-t⁻¹)).1 = -1 := by simp [dS, ← diagonal_neg]
variable (h : Cond ψ c)
include h
theorem Cond.W_zero (Φ : SchwartzBruhatSpace n v) : (h.W Φ).1 0 = J Φ := by simp [h.W_apply, J]
def Cond.Gam (b β : Sym n (Fv F v)) (Γ : ℂ) : Prop := ∀ Φ, J (h.N b (h.W Φ)) = Γ * J (h.N β Φ)
theorem Cond.exists_weil_relation_of_mul_eq_neg_one (b β : Sym n (Fv F v)) (a : GL (Fin n) (Fv F v)) (ha : a.val = β.1) (e : b.1 * β.1 = -1) :
    ∃ Γ : ℂˣ, h.eW * h.eN b * h.eW = h.z Γ * (h.eN β * h.eM a * h.eW * h.eN β) ∧ h.Gam b β Γ := by
  obtain ⟨Γ, hΓ⟩ := (h.ker (h.eW * h.eN b * h.eW * (h.eN β * h.eM a * h.eW * h.eN β)⁻¹)).1 (by
    simp only [map_mul, map_inv, h.p_M, h.p_N, h.p_W, symplectic_weyl_unipotent_weyl_relation b β a ha e, mul_inv_cancel])
  rw [mul_inv_eq_iff_eq_mul] at hΓ
  refine ⟨Γ, hΓ, fun Φ => ?_⟩
  have := congrArg (fun x => (h.ω x Φ).1 0) hΓ
  simp only [h.ω_z_mul] at this
  simpa [h.ω_M, h.ω_N, h.ω_W, h.W_zero, h.N_apply, leviOperator_apply] using this
theorem Cond.Gam.conj {b β : Sym n (Fv F v)} {Γ : ℂ} (H : h.Gam b β Γ) (a : GL (Fin n) (Fv F v)) :
    h.Gam (symCongruence a.val b) (symCongruence (invTranspose a).val β) (Γ * (‖a.val.det‖⁻¹ : ℝ)) := fun Φ => by
  have e1 : h.N (symCongruence a.val b) = opM a * h.N b * opM a⁻¹ := by rw [h.levi_mul_unipotent_operator, mul_assoc, ← map_mul]; simp
  have e2 : h.N β * opM (invTranspose a)⁻¹ = opM (invTranspose a)⁻¹ * h.N (symCongruence (invTranspose a).val β) := by
    rw [h.levi_mul_unipotent_operator, symCongruence_symCongruence]; simp
  have e3 := h.weylOperator_mul_leviOperator (invTranspose a)⁻¹
  have d : ((invTranspose a)⁻¹).val.det = a.val.det := det_transpose _
  rw [d, ← invTranspose_inv, invTranspose_invTranspose₂] at e3
  have e4 := congrArg (fun T : SchwartzBruhatEnd n v => J (h.N b (T Φ))) e3
  have e5 := congrArg (fun T : SchwartzBruhatEnd n v => J (T Φ)) e2
  simp only [Module.End.mul_apply, LinearMap.smul_apply, map_smul, J_smul, J_M, d] at e4 e5
  rw [e1, Module.End.mul_apply, Module.End.mul_apply, J_M, ← e4, H, invTranspose_inv, e5, mul_assoc]
theorem Cond.J_N (b : Sym n (Fv F v)) (k : ℤ) : J (h.N b (ind n v k)) =
    ∫ x in {x | ‖x‖ ≤ qv v ^ k}, (ψ ((x ᵥ* b.1) ⬝ᵥ x / 2) : ℂ) ∂integralVectorHaar n v := by
  rw [← int_ind]; simp [J, h.N_apply, mul_comm]
theorem Cond.Gam.lim {b β : Sym n (Fv F v)} {Γ : ℂ} (H : h.Gam b β Γ) :
    ∀ᶠ k in atTop, J (h.N b (ind n v k)) = Γ := by
  have lc := h.lc.comp_continuous (f := fun x : Fin n → Fv F v => (x ᵥ* β.1) ⬝ᵥ x / 2) (by fun_prop)
  obtain ⟨η, hη, e⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (lc.eventually_eq 0)
  obtain ⟨l, hl⟩ := exists_residueCard_zpow_le (v := v) hη
  filter_upwards [eventually_ge_atTop (c - l)] with k hk
  have := H (ind n v (c - k))
  have e2 : h.N β (ind n v (c - k)) = ind n v (c - k) := Subtype.ext (funext fun x => by
    rw [h.N_apply]
    by_cases hx : ‖x‖ ≤ qv v ^ (c - k)
    · have := e (mem_closedBall_zero_iff.2 (hx.trans ((residueCard_zpow_mono (by omega)).trans hl)))
      simp only [Function.comp] at this
      simp [this]
    · simp [ind, hx])
  rw [h.W_ind, e2, map_smul, J_smul, J_ind, sub_sub_cancel, mul_comm] at this
  exact mul_right_cancel₀ (by exact_mod_cast (residueCard_zpow_pos _).ne') this
theorem Cond.J_diag (t : Fin n → (Fv F v)ˣ) (k : ℤ) : J (h.N (dS t) (ind n v k)) = ∏ i, I1 ψ (t i) k := by
  classical
  simp only [I1, ← integral_indicator (meas_ball _)]
  rw [← integral_fintype_prod_eq_prod, J, vectorVolume_eq_pi]
  congr 1; funext x
  rw [h.N_apply]
  by_cases hx : ‖x‖ ≤ qv v ^ k
  · have : ∀ i, x i ∈ {x : Fv F v | ‖x‖ ≤ qv v ^ k} := fun i => (norm_le_pi_norm x i).trans hx
    simp only [Set.indicator_of_mem (this _), ind, if_pos hx, mul_one, dS, dotProduct, vecMul_diagonal, Finset.sum_div]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ψ.map_add_eq_mul, Circle.coe_mul, ih]
  · obtain ⟨i, hi⟩ : ∃ i, x i ∉ {x : Fv F v | ‖x‖ ≤ qv v ^ k} := by
      by_contra! e; exact hx ((pi_norm_le_iff_of_nonneg (residueCard_zpow_pos _).le).2 e)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)]
    simp [ind, hx]
theorem Cond.exists_weil_relation_diagonal (t : Fin n → (Fv F v)ˣ) : ∃ Γ : ℂˣ, h.eW * h.eN (dS t) * h.eW =
    h.z Γ * (h.eN (dS (-t⁻¹)) * h.eM (dg (-t⁻¹)) * h.eW * h.eN (dS (-t⁻¹))) ∧ h.Gam (dS t) (dS (-t⁻¹)) Γ :=
  h.exists_weil_relation_of_mul_eq_neg_one _ _ _ rfl (dS_mul_dS_neg_inv t)
theorem Cond.ex_g (t : (Fv F v)ˣ) : ∃ γ : ℂˣ, ∀ᶠ k in atTop, I1 ψ t k = γ := by
  obtain ⟨Γ, -, H⟩ := h.exists_weil_relation_diagonal (fun _ : Fin 1 => t)
  exact ⟨Γ, by simpa [h.J_diag] using H.lim⟩
def Cond.g (t : (Fv F v)ˣ) : ℂˣ := (h.ex_g t).choose
theorem Cond.Gam.eq {t : Fin n → (Fv F v)ˣ} {β} {Γ : ℂ} (H : h.Gam (dS t) β Γ) : Γ = (∏ i, h.g (t i) : ℂˣ) := by
  obtain ⟨k, h1, h2⟩ := ((H.lim h).and (eventually_all.2 fun i => (h.ex_g (t i)).choose_spec)).exists
  rw [← h1, h.J_diag, Units.coe_prod]
  exact Finset.prod_congr rfl fun i _ => h2 i
theorem Cond.g_rel {t t' : Fin n → (Fv F v)ˣ} {a : GL (Fin n) (Fv F v)} (e : symCongruence a.val (dS t) = dS t') :
    ∏ i, h.g (t' i) = (∏ i, h.g (t i)) * δv v (GeneralLinearGroup.det a) := by
  obtain ⟨Γ, -, H⟩ := h.exists_weil_relation_diagonal t
  have := H.conj h a
  rw [e] at this
  refine Units.ext ?_
  rw [← this.eq h, Units.val_mul, ← H.eq h, δv_val]; rfl
theorem Cond.g_sq (t s : (Fv F v)ˣ) : h.g (t * s ^ 2) = h.g t * δv v s := by
  have := h.g_rel (t := fun _ : Fin 1 => t) (t' := fun _ => t * s ^ 2) (a := dg fun _ => s) (Subtype.ext (by
    simp only [symCongruence_val, diagonalGL_val, dS, diagonal_transpose, diagonal_mul_diagonal]
    congr 1; funext; simp; ring))
  simp only [Fin.prod_univ_one] at this
  rw [this]; congr 2; exact Units.ext (by simp [dg])
theorem Cond.g_neg (a : (Fv F v)ˣ) : h.g a * h.g (-a) = h.g 1 * h.g (-1) * δv v a := by
  obtain ⟨A, d, e⟩ := hyp_plane a
  have := h.g_rel e
  simp only [Fin.prod_univ_two, cons_val] at this
  rw [this]; congr 2; exact Units.ext d
theorem Cond.g_mul (a b : (Fv F v)ˣ) : h.g a ^ 2 * h.g b ^ 2 = h.g 1 ^ 2 * h.g (a * b) ^ 2 := by
  obtain ⟨A, d, e⟩ := quat_neg a b
  have := h.g_rel e
  have d' : δv v (GeneralLinearGroup.det A) = 1 := Units.ext (by rw [δv_val]; simp [d])
  simp only [Fin.prod_univ_four, cons_val, d', mul_one] at this
  have h1 := h.g_neg a
  have h2 := h.g_neg b
  have h3 := h.g_neg (a * b)
  rw [map_mul] at h3
  apply mul_right_cancel (b := h.g 1 * h.g (-1) * (h.g 1 * h.g (-1) * (δv v a * δv v b)))
  calc _ = h.g a * h.g b * h.g 1 * h.g (a * b) * (h.g (-1) * h.g a * h.g b * h.g (-(a * b))) := by
        rw [← h3]; simp only [sq]; ac_rfl
    _ = h.g 1 ^ 2 * h.g (a * b) ^ 2 * ((h.g a * h.g (-a)) * (h.g b * h.g (-b))) := by rw [this]; simp only [sq]; ac_rfl
    _ = _ := by rw [h1, h2]; ac_rfl
def Cond.data (n : ℕ) : WeilCentralExtension n (Fv F v) (h.E n) where
  p := h.p
  z := h.z
  cen := h.z_cen
  inj := h.z_inj
  ker := h.ker
  M := h.eM
  N := h.eN
  W := h.eW
  pM := h.p_M
  pN := h.p_N
  pW := h.p_W
  N_add b b' := h.E_ext (siegelUnipotent_add₂ b b') (h.N_add b b')
  r1 a b := h.E_ext (siegelLevi_mul_siegelUnipotent a b) (h.levi_mul_unipotent_operator a b)
  δ := δv v
  r2 a := h.E_ext (by simp only [map_mul, h.p_z, h.p_M, h.p_W, one_mul, weylElement_mul_siegelLevi])
    (by rw [h.ω_z_mul, δv_val]; exact h.weylOperator_mul_leviOperator a)
  g := h.g
  r3 t := by
    obtain ⟨Γ, e, H⟩ := h.exists_weil_relation_diagonal t
    rw [e, Units.ext (H.eq h)]
  g_sq := h.g_sq
  g_mul := h.g_mul
end LocalHarmonicAnalysis.WeilRepresentationPresentation
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.WeilRepresentationPresentation
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
def L2 (Φ : SchwartzBruhatSpace n v) : ENNReal := ∫⁻ x, ‖Φ.1 x‖ₑ ^ 2 ∂integralVectorHaar n v
def cj (Φ : SchwartzBruhatSpace n v) : SchwartzBruhatSpace n v := ⟨fun x => starRingEnd ℂ (Φ.1 x), Φ.2.1.comp _, Φ.2.2.comp_left (map_zero _)⟩
theorem L2_eq (Φ : SchwartzBruhatSpace n v) : L2 Φ = ENNReal.ofReal (∫ x, Φ.1 x * (cj Φ).1 x ∂integralVectorHaar n v).re := by
  have hi : Integrable (fun x => ‖Φ.1 x‖ ^ 2) (integralVectorHaar n v) :=
    Continuous.integrable_of_hasCompactSupport (Φ.2.1.continuous.norm.pow 2)
      (HasCompactSupport.intro Φ.2.2.isCompact fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have : ∀ x, Φ.1 x * (cj Φ).1 x = ((‖Φ.1 x‖ ^ 2 : ℝ) : ℂ) := fun x => by simp [cj, Complex.mul_conj']
  simp only [this, integral_complex_ofReal, Complex.ofReal_re]
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => by positivity), L2]
  congr 1; funext x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
theorem L2_smul (a : ℂ) (Φ : SchwartzBruhatSpace n v) : L2 (a • Φ) = ENNReal.ofReal (‖a‖ ^ 2) * L2 Φ := by
  rw [L2, L2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; funext x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm, ← mul_pow, ← enorm_mul]; rfl
theorem L2_M (a : GL (Fin n) (Fv F v)) (Φ : SchwartzBruhatSpace n v) : L2 (opM a Φ) = ENNReal.ofReal ‖a.val.det‖⁻¹ * L2 Φ :=
  vec_lintegral_vecMul _ a fun x => ‖Φ.1 x‖ₑ ^ 2
theorem Kv_le_of_generators_mem (S : Subgroup (Sp n (Fv F v))) (hm : ∀ a ∈ IntegralGLSubgroup v (Fin n), mS a ∈ S)
    (hn : ∀ b : Sym n (Fv F v), IsIntegralMatrix₃ v b.1 → nS b ∈ S) (hw : wSp n _ ∈ S) : Kv n v ≤ S := fun k hk => by
  let O := v.adicCompletionIntegers F
  let ι : O →+* Fv F v := O.subtype
  have io : ∀ {a b : Type} (A : Matrix a b O), IsIntegralMatrix₃ v (A.map ι) := fun A i j => (mem_int_iff _).1 (A i j).2
  let A : Mat n O := of fun i j => ⟨k.val i j, (mem_int_iff _).2 (mem_integralSp_iff.1 hk i j)⟩
  have hA : A ∈ Sp n O := by
    rw [SymplecticGroup.mem_iff]
    apply Matrix.map_injective (f := ι) Subtype.val_injective
    simp only [Matrix.map_mul]
    rw [show (Matrix.J (Fin n) O).map ι = Matrix.J (Fin n) (Fv F v) by simp [Matrix.J, fromBlocks_map, Matrix.map_neg]]
    exact SymplecticGroup.mem_iff.1 k.2
  obtain ⟨β0, h0⟩ := exists_beta (spMap (IsLocalRing.residue O) ⟨A, hA⟩)
  choose s hs using IsLocalRing.residue_surjective (R := O)
  let β : Sym n O := ⟨β0.1.map s, IsSymm.map β0.2 s⟩
  have hβ : symMap (IsLocalRing.residue O) β = β0 := Subtype.ext (Matrix.ext fun i j => hs _)
  rw [← hβ, ← spMap_siegelUnipotent, ← spMap_wSp (IsLocalRing.residue O), ← spMap_mul, ← spMap_mul, ← spMap_mul] at h0
  have h1 : Om ((⟨A, hA⟩ : Sp n O) * (wSp n O * nS β * wSp n O)) := by
    generalize (⟨A, hA⟩ : Sp n O) * (wSp n O * nS β * wSp n O) = g at h0
    rw [Om, isUnit_iff_isUnit_det] at h0 ⊢
    have : (spMap (IsLocalRing.residue O) g).val.toBlocks₂₁ = (IsLocalRing.residue O).mapMatrix g.val.toBlocks₂₁ := rfl
    rw [this, ← RingHom.map_det] at h0
    exact (isUnit_map_iff _ _).1 h0
  obtain ⟨a, b, b', e⟩ := exists_bigcell h1
  have e2 := congrArg (spMap ι) e
  simp only [spMap_mul, spMap_siegelLevi, spMap_siegelUnipotent, spMap_wSp] at e2
  have hN : ∀ b : Sym n O, nS (symMap ι b) ∈ S := fun b => hn _ (io _)
  have : k * (wSp n _ * nS (symMap ι β) * wSp n _) ∈ S := by
    rw [show k = spMap ι ⟨A, hA⟩ from rfl, e2]
    exact S.mul_mem (S.mul_mem (S.mul_mem (hm _ (mem_integralGLSubgroup.2 ⟨io _, by rw [← map_inv]; exact io _⟩)) (hN _)) hw) (hN _)
  rwa [S.mul_mem_cancel_right (S.mul_mem (S.mul_mem hw (hN _)) hw)] at this
theorem norm_vecMul_le' {B : Matrix (Fin n) (Fin n) (Fv F v)} {ε : ℝ} (h0 : 0 ≤ ε) (h : ∀ i j, ‖B i j‖ ≤ ε)
    (x : Fin n → Fv F v) : ‖x ᵥ* B‖ ≤ ‖x‖ * ε :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => norm_sum_le_of_le_local _ _ (by positivity) fun i _ => by
    rw [norm_mul]; exact mul_le_mul (norm_le_pi_norm x i) (h i j) (norm_nonneg _) (norm_nonneg _)
theorem ev_small (A : Matrix (Fin n) (Fin n) (Fv F v)) {ε : ℝ} (h0 : 0 < ε) :
    ∀ᶠ B in 𝓝 A, ∀ i j, ‖(B - A) i j‖ ≤ ε := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  have : Continuous fun B : Matrix (Fin n) (Fin n) (Fv F v) => ‖(B - A) i j‖ :=
    ((continuous_id.sub continuous_const).matrix_elem i j).norm
  exact this.continuousAt.eventually (eventually_le_nhds (by simpa using h0))
theorem M_ev (Φ : SchwartzBruhatSpace n v) : ∀ᶠ A in 𝓝 (1 : Matrix (Fin n) (Fin n) (Fv F v)), ∀ a : GL (Fin n) (Fv F v),
    a.val = A → opM a Φ = Φ := by
  obtain ⟨k, hk⟩ := schwartzBruhat_periodic Φ
  obtain ⟨l, hl⟩ := exists_bound_support_SB Φ
  filter_upwards [ev_small 1 (residueCard_zpow_pos (v := v) (min (k - l) (-1)))] with A hA a ha
  refine Subtype.ext (funext fun x => ?_)
  have e : x ᵥ* A = x + x ᵥ* (A - 1) := by simp [vecMul_sub]
  have b := norm_vecMul_le' (residueCard_zpow_pos _).le hA x
  rw [leviOperator_apply, ha, e]
  by_cases hx : ‖x‖ ≤ qv v ^ l
  · refine hk _ _ (b.trans ((mul_le_mul hx (residueCard_zpow_mono (min_le_left _ _)) (residueCard_zpow_pos _).le (residueCard_zpow_pos _).le).trans_eq ?_))
    rw [← zpow_add₀ (residueCard_ne_zero₄ v)]; simp
  · have p := (residueCard_zpow_pos _).trans (not_le.1 hx)
    have lt : ‖x ᵥ* (A - 1)‖ < ‖x‖ := b.trans_lt (mul_lt_of_lt_one_right p ((residueCard_zpow_mono (min_le_right _ _)).trans_lt
      (zpow_lt_one_of_neg₀ (one_lt_residueCard₇ v) (by simp))))
    rw [hl x (not_le.1 hx), hl]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne', max_eq_left lt.le]; exact not_le.1 hx
variable (h : Cond ψ c)
include h
theorem Cond.N_fix {Φ : SchwartzBruhatSpace n v} {l : ℤ} (hl : ∀ x, qv v ^ l < ‖x‖ → Φ.1 x = 0) {b : Sym n (Fv F v)}
    (hb : ∀ i j, ‖b.1 i j‖ ≤ ‖(2 : Fv F v)‖ * qv v ^ (c - 2 * l)) : h.N b Φ = Φ := by
  refine Subtype.ext (funext fun x => ?_)
  rw [h.N_apply]
  by_cases hx : ‖x‖ ≤ qv v ^ l
  · have p : 0 < ‖(2 : Fv F v)‖ := norm_pos_iff.2 two_ne_zero
    have p2 := residueCard_zpow_pos (v := v) (c - 2 * l)
    have p3 := residueCard_zpow_pos (v := v) l
    rw [h.1, Circle.coe_one, one_mul]
    rw [norm_div, div_le_iff₀ p]
    refine (norm_dot_le _ _).trans ((mul_le_mul ((norm_vecMul_le' (by positivity) hb x).trans
      (mul_le_mul_of_nonneg_right hx (by positivity))) hx (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [show qv v ^ c = qv v ^ l * qv v ^ (c - 2 * l) * qv v ^ l by
      rw [← zpow_add₀ (residueCard_ne_zero₄ v), ← zpow_add₀ (residueCard_ne_zero₄ v)]; congr 1; ring]
    ring
  · simp [hl x (not_le.1 hx)]
theorem Cond.N_ev (Φ : SchwartzBruhatSpace n v) : ∀ᶠ B in 𝓝 (0 : Matrix (Fin n) (Fin n) (Fv F v)), ∀ b : Sym n (Fv F v),
    b.1 = B → h.N b Φ = Φ := by
  obtain ⟨l, hl⟩ := exists_bound_support_SB Φ
  filter_upwards [ev_small 0 (mul_pos (norm_pos_iff.2 (two_ne_zero (α := Fv F v))) (residueCard_zpow_pos (v := v) (c - 2 * l)))]
    with B hB b hb
  exact h.N_fix hl (by simpa [hb] using hB)
theorem Cond.L2_N (b) (Φ : SchwartzBruhatSpace n v) : L2 (h.N b Φ) = L2 Φ := by
  simp only [L2, h.N_apply, enorm_mul]
  congr 1; funext x; rw [← ofReal_norm_eq_enorm, Circle.norm_coe]; simp
theorem Cond.W_symm (Φ Ψ : SchwartzBruhatSpace n v) :
    ∫ y, (h.W Φ).1 y * Ψ.1 y ∂integralVectorHaar n v = ∫ x, Φ.1 x * (h.W Ψ).1 x ∂integralVectorHaar n v := by
  simp only [h.W_apply, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap]
  · congr 1; funext x; congr 1; funext y; rw [dotProduct_comm y x]; ring
  · have := ((integrable_schwartzBruhat Ψ).mul_prod (integrable_schwartzBruhat Φ)).bdd_mul (c := 1)
      (f := fun p : (Fin n → Fv F v) × (Fin n → Fv F v) => (ψ (p.2 ⬝ᵥ p.1) : ℂ))
      (h.lc.continuous.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun p => (Circle.norm_coe _).le)
    refine this.congr (.of_forall fun p => ?_)
    simp only [Function.uncurry]; ring
theorem Cond.L2_W (Φ : SchwartzBruhatSpace n v) : L2 (h.W Φ) = ENNReal.ofReal (qv v ^ (n * c)) * L2 Φ := by
  let m : GL (Fin n) (Fv F v) := dg fun _ => -1
  have hm : ∀ x, x ᵥ* m.val = -x := fun x => by funext i; simp [m, dg, vecMul_diagonal]
  have e : cj (h.W Φ) = h.W (opM m (cj Φ)) := Subtype.ext (funext fun y => by
    change starRingEnd ℂ _ = _
    rw [h.W_apply, h.W_apply, ← integral_conj, ← integral_neg_eq_self]
    congr 1; funext x
    rw [leviOperator_apply, hm, map_mul, neg_dotProduct, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]; rfl)
  rw [L2_eq, L2_eq, e, h.W_symm, ← Module.End.mul_apply h.W, h.WW, ← ENNReal.ofReal_mul (residueCard_zpow_pos _).le,
    ← Complex.re_ofReal_mul, ← integral_const_mul]
  congr 3; funext x
  change _ * (_ * (cj Φ).1 (x ᵥ* m.val ᵥ* m.val)) = _
  rw [hm, hm, neg_neg]; ring
end LocalHarmonicAnalysis.WeilRepresentationPresentation
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.WeilRepresentationPresentation
open SymplecticTransfer AdelicSymplecticBasics
theorem decomp {K : Type} [CommRing K] {n : ℕ} (g : Sp n K) (h : IsUnit g.val.toBlocks₂₂) : ∃ a b β,
    g = mS a * nS b * (wSp n K * nS β * (wSp n K)⁻¹) ∧ (a⁻¹).val = g.val.toBlocks₂₂ᵀ ∧
    b.1 = g.val.toBlocks₂₂ᵀ * g.val.toBlocks₁₂ ∧ β.1 = -(g.val.toBlocks₂₂⁻¹ * g.val.toBlocks₂₁) := by
  have e0 : (g * wSp n K).val = fromBlocks (-g.val.toBlocks₁₂) g.val.toBlocks₁₁ (-g.val.toBlocks₂₂) g.val.toBlocks₂₁ := by
    rw [Submonoid.coe_mul, wSp_val]
    conv_lhs => rw [← fromBlocks_toBlocks g.val]
    simp [fromBlocks_multiply]
  obtain ⟨a, b, β, e⟩ := exists_bigcell (g := g * wSp n K) (by rw [e0]; simpa using h)
  have e1 := congrArg Subtype.val e
  rw [e0, Submonoid.coe_mul, Submonoid.coe_mul, siegelLevi_mul_siegelUnipotent_val, wSp_val, siegelUnipotent_val] at e1
  simp only [fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    neg_inj, Matrix.zero_mul, Matrix.neg_mul] at e1
  obtain ⟨h1, -, h3, h4⟩ := e1
  refine ⟨a, b, β, by rw [← mul_assoc, ← mul_assoc, ← e]; simp, by rw [h3, transpose_transpose], ?_, ?_⟩
  · rw [h1, h3, transpose_transpose, ← Matrix.mul_assoc]; simp
  · rw [h4, ← h3, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 h),
      Matrix.one_mul]
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  (h : Cond ψ c)
include h
def Cond.κ (t : (Fv F v)ˣ) : ℂ := ((h.data 0).κ t).val
theorem Cond.κ_sq (t) : h.κ t ^ 2 = (‖t.val‖ : ℂ) ^ 2 := by
  have := congrArg Units.val ((h.data 0).κ_sq t)
  have p : (‖t.val‖ : ℂ) ≠ 0 := by simp
  change h.κ t ^ 2 * (δv v t).val ^ 2 = 1 at this
  rw [δv_val] at this
  push_cast at this
  field_simp at this
  exact this
open Classical in
def Cond.γψ (x : Fv F v) : ℂ := if ∀ t : (Fv F v)ˣ, t.val = x → h.κ t = ‖x‖ then 1 else Complex.I
theorem Cond.γψ_norm (x) : ‖h.γψ x‖ = 1 := by unfold Cond.γψ; split_ifs <;> simp
theorem Cond.γψ_one {t : (Fv F v)ˣ} (e : h.κ t = ‖t.val‖) : h.γψ t = 1 :=
  if_pos fun _ e' => by rw [Units.ext e', e]
def Cond.μ (t : (Fv F v)ˣ) : ℂˣ := Units.mk0 ((h.γψ t)⁻¹ * (‖t.val‖ ^ (1 / 2 : ℝ) : ℝ)) (mul_ne_zero
  (inv_ne_zero (norm_pos_iff.1 (h.γψ_norm _ ▸ one_pos))) (by
    exact_mod_cast (Real.rpow_pos_of_pos (norm_pos_iff.2 t.ne_zero) _).ne'))
theorem Cond.μ_sq (t) : h.μ t ^ 2 = (h.data n).κ t := Units.ext (by
  change ((h.γψ t)⁻¹ * (‖t.val‖ ^ (1 / 2 : ℝ) : ℝ)) ^ 2 = h.κ t
  have : ((‖t.val‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2 = ‖t.val‖ := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; simp
  rw [mul_pow, this]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.κ_sq t) with e | e
  · simp [h.γψ_one e, e]
  · have : h.γψ t = Complex.I := if_neg fun e' => by
      have := (e' t rfl).symm.trans e
      simp [self_eq_neg] at this
    simp [this, e])
theorem Cond.μ_norm (t) : ‖(h.μ t).val‖ ^ 2 = ‖t.val‖ := by
  change ‖(h.γψ t)⁻¹ * (‖t.val‖ ^ (1 / 2 : ℝ) : ℝ)‖ ^ 2 = _
  rw [norm_mul, norm_inv, h.γψ_norm, Complex.norm_real, Real.norm_eq_abs, inv_one, one_mul, sq_abs, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _)]; simp
theorem Cond.μ_one {t : (Fv F v)ˣ} (e : h.κ t = 1) (e' : ‖t.val‖ = 1) : h.μ t = 1 := Units.ext (by
  change (h.γψ t)⁻¹ * (‖t.val‖ ^ (1 / 2 : ℝ) : ℝ) = 1
  simp [h.γψ_one (t := t) (by simp [e, e']), e'])
theorem Cond.μ_ev : ∀ᶠ A in 𝓝 (1 : Matrix (Fin n) (Fin n) (Fv F v)), ∀ a : GL (Fin n) (Fv F v),
    (a⁻¹).val = A → h.μ (GeneralLinearGroup.det a) = 1 := by
  have : Continuous fun A : Matrix (Fin n) (Fin n) (Fv F v) => ‖A.det - 1‖ :=
    (continuous_id.matrix_det.sub continuous_const).norm
  filter_upwards [this.continuousAt.eventually (eventually_lt_nhds (b := min 1 ‖(4 : Fv F v)‖) (by simp))] with A hA a ha
  obtain ⟨s, hs⟩ := exists_sq (lt_min_iff.1 hA).2
  have n1 : ‖A.det‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : Fv F v)) (y := A.det - 1)
      (by rw [norm_one]; exact (lt_min_iff.1 hA).1.ne')
    rwa [add_sub_cancel, norm_one, max_eq_left (lt_min_iff.1 hA).1.le] at this
  have n2 : ‖s‖ = 1 := by rwa [hs, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at n1
  have s0 : s ≠ 0 := norm_pos_iff.1 (n2 ▸ one_pos)
  have e : GeneralLinearGroup.det a = (Units.mk0 s s0)⁻¹ ^ 2 := by
    rw [inv_pow, ← inv_eq_iff_eq_inv, ← map_inv]; exact Units.ext (by rw [← ha] at hs; exact hs)
  refine h.μ_one ?_ (by simp [e, n2])
  have := h.κ_sq (Units.mk0 s s0)⁻¹
  rw [e, Cond.κ, map_pow, Units.val_pow_eq_pow_val]
  exact this.trans (by simp [n2])
def Cond.γ0 (n : ℕ) : ℂˣ := (h.μ (-1) * (h.g 1)⁻¹) ^ n
theorem Cond.ex_G (n : ℕ) : ∃ G : Subgroup (h.E n), (∀ g, ∃ x ∈ G, h.p x = g) ∧
    (∀ c, h.z c ∈ G ↔ c = 1 ∨ c = -1) ∧ (∀ a, h.z (h.μ (GeneralLinearGroup.det a)) * h.eM a ∈ G) ∧
    (∀ b, h.eN b ∈ G) ∧ h.z (h.γ0 n) * h.eW ∈ G :=
  (h.data n).exists_cover h.μ h.μ_sq (h.γ0 n) (by
    rw [← h.μ_sq, Cond.γ0, ← pow_mul, mul_comm n, pow_mul, ← mul_pow]
    congr 1
    change _ * h.g 1 ^ 2 = _
    simp [mul_pow])
theorem Cond.unitary {G : Subgroup (h.E n)} (h2 : ∀ c, h.z c ∈ G ↔ c = 1 ∨ c = -1)
    (h3 : ∀ a, h.z (h.μ (GeneralLinearGroup.det a)) * h.eM a ∈ G) (h4 : ∀ b, h.eN b ∈ G)
    (h5 : h.z (h.γ0 n) * h.eW ∈ G) {x} (hx : x ∈ G) (Φ) : L2 (h.ω x Φ) = L2 Φ := by
  let U : Subgroup (h.E n) :=
    { carrier := {x | ∀ Φ, L2 (h.ω x Φ) = L2 Φ}
      one_mem' := fun Φ => by simp
      mul_mem' := fun {a b} ha hb Φ => by rw [map_mul, Module.End.mul_apply, ha, hb]
      inv_mem' := fun {a} ha Φ => by rw [← ha, ← Module.End.mul_apply, ← map_mul]; simp }
  have hz : ∀ c, h.z c ∈ G → ‖c.val‖ = 1 := fun c hc => by rcases (h2 c).1 hc with rfl | rfl <;> simp
  have hw : ‖(h.γ0 n).val‖ ^ 2 * qv v ^ (n * c) = 1 := by
    let m : GL (Fin n) (Fv F v) := dg fun _ => -1
    let u : ℂˣ := Units.mk0 ((qv v ^ (n * c) : ℝ) : ℂ) (by exact_mod_cast (residueCard_zpow_pos _).ne')
    have e : h.z (h.γ0 n) * h.eW * (h.z (h.γ0 n) * h.eW) = h.z (h.γ0 n ^ 2 * u / h.μ (GeneralLinearGroup.det m)) *
        (h.z (h.μ (GeneralLinearGroup.det m)) * h.eM m) := by
      rw [← mul_assoc (h.z _) (h.z _), ← map_mul, div_mul_cancel]
      refine h.E_ext (by simp only [map_mul, h.p_z, h.p_M, h.p_W, one_mul]; exact wSp_sq) ?_
      rw [map_mul, h.ω_z_mul, h.ω_z_mul, h.ω_W, smul_mul_smul_comm, h.WW, smul_smul, h.ω_M, sq]; rfl
    have := G.mul_mem h5 h5
    rw [e, G.mul_mem_cancel_right (h3 m)] at this
    have k := hz _ this
    have k2 := h.μ_norm (GeneralLinearGroup.det m)
    rw [show ‖(GeneralLinearGroup.det m).val‖ = 1 by simp [m, dg], pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at k2
    simpa [k2, u, abs_of_pos (residueCard_pos₃ v)] using k
  obtain ⟨y, hy, e⟩ := WhittakerFunctionals.mem_of_siegelParabolic_weyl_mem ((G ⊓ U).map h.p)
    (fun a => ⟨_, ⟨h3 a, fun Φ => by
      rw [h.ω_z_mul, h.ω_M, LinearMap.smul_apply, L2_smul, L2_M, h.μ_norm, ← mul_assoc,
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      have : ‖a.val.det‖ ≠ 0 := norm_ne_zero_iff.2 (GeneralLinearGroup.det a).ne_zero
      simp [this]⟩, by simp [h.p_z, h.p_M]⟩)
    (fun b => ⟨_, ⟨h4 b, h.L2_N b⟩, rfl⟩)
    ⟨_, ⟨h5, fun Φ => by
      rw [h.ω_z_mul, h.ω_W, LinearMap.smul_apply, L2_smul, h.L2_W, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hw]
      simp⟩, by simp [h.p_z, h.p_W]⟩ (h.p x)
  obtain ⟨z, hz'⟩ := (h.ker (x * y⁻¹)).1 (by simp [e])
  have := hz z (hz' ▸ G.mul_mem hx (G.inv_mem hy.1))
  rw [mul_inv_eq_iff_eq_mul.1 hz', h.ω_z_mul, LinearMap.smul_apply, L2_smul, this, hy.2]; simp
theorem Cond.near {G : Subgroup (h.E n)} (h3 : ∀ a, h.z (h.μ (GeneralLinearGroup.det a)) * h.eM a ∈ G)
    (h4 : ∀ b, h.eN b ∈ G) (h5 : h.z (h.γ0 n) * h.eW ∈ G) (Φ Ψ : SchwartzBruhatSpace n v) :
    ∀ᶠ g in 𝓝 (1 : Sp n (Fv F v)), ∃ x ∈ G, h.p x = g ∧ h.ω x Φ = Φ ∧ h.ω x Ψ = Ψ := by
  have one : (1 : Sp n (Fv F v)).val = fromBlocks 1 0 0 1 := fromBlocks_one.symm
  have cD : Continuous fun g : Sp n (Fv F v) => g.val.toBlocks₂₂ := continuous_matrix fun i j => continuous_symplectic_entry _ _
  have cB : Continuous fun g : Sp n (Fv F v) => g.val.toBlocks₁₂ := continuous_matrix fun i j => continuous_symplectic_entry _ _
  have cC : Continuous fun g : Sp n (Fv F v) => g.val.toBlocks₂₁ := continuous_matrix fun i j => continuous_symplectic_entry _ _
  have t1 : Tendsto (fun g : Sp n (Fv F v) => g.val.toBlocks₂₂ᵀ) (𝓝 1) (𝓝 1) :=
    cD.matrix_transpose.tendsto' _ _ (by rw [one]; simp [-fromBlocks_one])
  have t2 : Tendsto (fun g : Sp n (Fv F v) => g.val.toBlocks₂₂ᵀ * g.val.toBlocks₁₂) (𝓝 1) (𝓝 0) :=
    (cD.matrix_transpose.matrix_mul cB).tendsto' _ _ (by rw [one]; simp [-fromBlocks_one])
  have t0 : Tendsto (fun g : Sp n (Fv F v) => g.val.toBlocks₂₂) (𝓝 1) (𝓝 1) := cD.tendsto' _ _ (by rw [one]; simp [-fromBlocks_one])
  have t3 : Tendsto (fun g : Sp n (Fv F v) => -(g.val.toBlocks₂₂⁻¹ * g.val.toBlocks₂₁)) (𝓝 1) (𝓝 0) := by
    have a := (continuousAt_matrix_inv (1 : Matrix (Fin n) (Fin n) (Fv F v)) (by
      rw [det_one]; exact NormedRing.inverse_continuousAt 1)).tendsto.comp t0
    simpa using (a.mul (cC.tendsto' _ 0 (by rw [one]; simp [-fromBlocks_one]))).neg
  have t4 : ∀ᶠ g in 𝓝 (1 : Sp n (Fv F v)), g.val.toBlocks₂₂.det ≠ 0 :=
    cD.matrix_det.continuousAt.eventually_ne (by rw [one]; simp [-fromBlocks_one])
  set w := h.z (h.γ0 n) * h.eW
  filter_upwards [t4, t1.eventually (M_ev Φ), t1.eventually (M_ev Ψ), t1.eventually h.μ_ev, t2.eventually (h.N_ev Φ),
    t2.eventually (h.N_ev Ψ), t3.eventually (h.N_ev (h.ω w⁻¹ Φ)), t3.eventually (h.N_ev (h.ω w⁻¹ Ψ))]
    with g a0 a1 a2 a3 a4 a5 a6 a7
  obtain ⟨a, b, β, e, e1, e2, e3⟩ := decomp g ((isUnit_iff_isUnit_det _).2 a0.isUnit)
  have k : ∀ Φ, opM a⁻¹ Φ = Φ → h.N b Φ = Φ → h.N β (h.ω w⁻¹ Φ) = h.ω w⁻¹ Φ →
      h.ω (h.z (h.μ (GeneralLinearGroup.det a)) * h.eM a * h.eN b * (w * h.eN β * w⁻¹)) Φ = Φ := fun Φ p q r => by
    rw [a3 a e1, map_one, one_mul]
    simp only [map_mul, Module.End.mul_apply, h.ω_N, h.ω_M, r]
    rw [← Module.End.mul_apply (h.ω w), ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply, q]
    conv_lhs => rw [← p]
    rw [← Module.End.mul_apply, ← map_mul]; simp
  refine ⟨_, G.mul_mem (G.mul_mem (h3 a) (h4 b)) (G.mul_mem (G.mul_mem h5 (h4 β)) (G.inv_mem h5)), ?_,
    k Φ (a1 _ e1) (a4 _ e2) (a6 _ e3), k Ψ (a2 _ e1) (a5 _ e2) (a7 _ e3)⟩
  rw [e]; simp only [w, map_mul, map_inv, h.p_z, h.p_M, h.p_N, h.p_W, one_mul]
end LocalHarmonicAnalysis.WeilRepresentationPresentation
end
end
