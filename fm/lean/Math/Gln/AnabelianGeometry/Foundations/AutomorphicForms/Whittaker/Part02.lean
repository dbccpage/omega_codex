import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.FiniteDoubleCosets
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HoweVectors.Part04
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Spherical.BiinvariantFunctions
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem card_inversions_eq_sum_add (I : Finset (Fin (k + 1))) :
    2 * ((Finset.univ.filter fun x : Fin (k + 1) × Fin (k + 1) => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I).card : ℤ) =
      ∑ i : Fin (k + 1), ((k : ℤ) - 2 * (i : ℕ)) * (if i ∈ I then 1 else 0) + ((I.card * (k + 1 - I.card) : ℕ) : ℤ) := by
  have h1 : ∀ i : Fin (k + 1), (k : ℤ) - 2 * (i : ℕ) = ∑ y : Fin (k + 1), ((if i < y then 1 else 0) - if y < i then (1 : ℤ) else 0) := by
    intro i
    have := i.2
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio]
    omega
  have h2 : ((I.card * (k + 1 - I.card) : ℕ) : ℤ) = ∑ x : Fin (k + 1), ∑ y : Fin (k + 1), (if x ∈ I then 1 else 0) * (if y ∈ Iᶜ then (1 : ℤ) else 0) := by
    rw [← Finset.sum_mul_sum, Finset.sum_boole, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.univ_inter, Finset.card_compl, Fintype.card_fin, Nat.cast_mul]
  have h3 : ∑ x : Fin (k + 1), ∑ y : Fin (k + 1), (if x < y ∧ x ∈ I ∧ y ∈ I then (1 : ℤ) else 0) =
      ∑ x : Fin (k + 1), ∑ y : Fin (k + 1), (if y < x ∧ y ∈ I ∧ x ∈ I then (1 : ℤ) else 0) := Finset.sum_comm
  rw [h2, ← Finset.sum_boole, Fintype.sum_prod_type, ← sub_eq_zero]
  refine Eq.trans ?_ (sub_eq_zero.2 h3.symm)
  simp only [h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rcases lt_trichotomy x y with h | h | h
  · by_cases a : x ∈ I <;> by_cases b : y ∈ I <;> simp [a, b, h, h.not_gt]
  · subst h; by_cases a : x ∈ I <;> simp [a]
  · by_cases a : x ∈ I <;> by_cases b : y ∈ I <;> simp [a, b, h, h.not_gt]

theorem whittaker_torusPow_eq_schur_mul (pi : Lo.Pieri) (se : SymmetricFunctionAlgebra.SchurFunctionExistsUnique) {O : ValuationSubring K} {π : Kˣ} {ψ : AddChar K Om} (F : Lo.Fr O π ψ)
    {W : GL (Fin (k + 1)) K → Om} (lw : Lo.IsLeftWhittakerEquivariant ψ W) (rk : Lo.IsRightIntegralInvariant₄ O W) {A : Multiset Om} (hA : A.card = k + 1) (h0 : 0 ∉ A) {r : Om}
    (hr : r ^ 2 = Nat.card (Lo.κ O)) (r0 : r ≠ 0) (e : ∀ j g, Lo.LocalHeckeOperator₄ O π j W g = r ^ (j * (k + 1 - j)) * A.esymm j * W g)
    {s : (Fin (k + 1) → ℤ) → Om} (hs : SymmetricFunctionAlgebra.IsSch A s) (a : Fin (k + 1) → ℤ) :
    r ^ (∑ i : Fin (k + 1), ((k : ℤ) - 2 * (i : ℕ)) * a i) * W (Lo.pw π a) = s a * W 1 := by
  have P := pi K O π Om ψ k F W lw rk
  have p0 : (Lo.pw π 0 : GL (Fin (k + 1)) K) = 1 := Units.ext (by simp [Lo.pw])
  have h : SymmetricFunctionAlgebra.IsSch A fun a => s a + (r ^ (∑ i : Fin (k + 1), ((k : ℤ) - 2 * (i : ℕ)) * a i) * W (Lo.pw π a) - s a * W 1) := by
    refine ⟨by simp [hs.1, p0], fun a ha => by simp [hs.2.1 a ha, (P a).1 ha], fun a ha j => ?_⟩
    have p := (P a).2 ha j
    rw [e] at p
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hs.2.2 a ha j, mul_add, mul_sub, mul_assoc]
    congr 2
    apply mul_left_cancel₀ (pow_ne_zero (j * (k + 1 - j)) r0)
    rw [← mul_assoc, mul_left_comm, p, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [← hr, ← (Finset.mem_powersetCard.1 hI).2, ← pow_mul, ← zpow_natCast r (2 * _), Nat.cast_mul 2, Nat.cast_ofNat, card_inversions_eq_sum_add]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, zpow_add₀ r0, zpow_natCast]
    ring
  have := congrFun ((se Om (k + 1) A hA h0).unique h hs) a
  simpa [sub_eq_zero] using this

variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {φ W : Fam ka K (k + 1) → Om}

theorem whittaker_sum_translate_eq_mul (wu : WhittakerFunctionUniqueness₂) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (hW : IsWhittakerFunction₂ om ψ φ W) {ι : Type} (T : Finset ι) (h : ι → Fam ka K (k + 1)) (ha : ∀ i, IsAdelicFamily (h i))
    (c : Om) (H : ∀ g, IsAdelicFamily g → ∑ i ∈ T, φ (g * h i) = c * φ g) (g) : ∑ i ∈ T, W (g * h i) = c * W g := by
  have w := wu ka K Om gen K0 om ψ k fr
  have : IsWhittakerFunction₂ om ψ (fun g => ∑ i ∈ T, φ (g * h i) - c * φ g) fun g => ∑ i ∈ T, W (g * h i) - c * W g := by
    clear H
    induction T using Finset.induction_on with
    | empty =>
      convert (w φ W φ W hW).2.1 (-c - 1) hW using 1 <;> (funext g; simp; ring)
    | insert i T hi ih =>
      convert (w _ _ _ _ ((w φ W φ W hW).2.2 _ (ha i))).2.1 1 ih using 1 <;> (funext g; simp [Finset.sum_insert hi]; ring)
  exact sub_eq_zero.1 (congrFun ((w _ _ φ W this).1 fun g hg => sub_eq_zero.2 (H g hg)) g)

theorem pw_mul_mul_pw_inv_apply (π : Kˣ) (a : Fin k → ℤ) (n : GL (Fin k) K) (i j) :
    (Lo.pw π a * n * (Lo.pw π a)⁻¹).val i j = (π : K) ^ a i * n.val i j * (π : K) ^ (-a j) := by
  show (Matrix.diagonal (fun i => (π : K) ^ a i) * n.val * Matrix.diagonal fun i => (π : K) ^ (-a i)) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem spherical_whittaker_holds : G1 → WhittakerFunctionUniqueness₂ → LocalZetaHeckeIdentity → Lo.Pieri → SymmetricFunctionAlgebra.SchurFunctionExistsUnique → ShintaniFormulaPlacewise := by
  intro g1 wu zt pr se ka K Om _ _ _ _ gen K0 om ψ k fr sq S N φ W A pi hq hpi eg hW V hV s hs g a hg gV
  obtain ⟨hc, ψ', F, hψ⟩ := (g1 ka K Om gen K0 om ψ k fr).1 V (pi V) (hpi V)
  obtain ⟨nV, h0, ei⟩ := eg.2 V hV
  have := fr.1
  have := fr.2.2.1
  have q0 : sq ≠ 0 := by
    rintro rfl
    exact (Nat.cast_ne_zero.2 (Nat.card_pos (α := ka)).ne' : ((Nat.card ka : ℕ) : Om) ≠ 0) (by rw [← hq]; simp)
  have hr : (sq ^ V.deg) ^ 2 = Nat.card (Lo.κ V.1) := by rw [hc, Nat.cast_pow, ← hq, ← pow_mul, ← pow_mul, mul_comm]
  have rk : Lo.IsRightIntegralInvariant₄ V.1 fun x => W (g * PlaceInclusionGL (k + 1) V x) := fun x h hh => by
    have := whittaker_sum_translate_eq_mul wu fr hW {()} (fun _ => PlaceInclusionGL (k + 1) V h) (fun _ => isAdelicFamily_placeInclusionGL h) 1 (fun g hg => by
      have := rightInvariant_comp_placeInclusionGL eg.1 nV hg 1 h hh
      simpa only [one_mul, map_one, mul_one, Finset.sum_singleton] using this) (g * PlaceInclusionGL (k + 1) V x)
    simpa only [one_mul, map_mul, mul_assoc, Finset.sum_singleton] using this
  have ew : EigAt sq W V (A V) := ⟨ei.1, fun n t ht g _ => by
    have t0 : t ≠ 0 := by
      rintro rfl
      simpa using ht.2 _ (hpi V).1
    obtain ⟨-, ψ'', F', -⟩ := (g1 ka K Om gen K0 om ψ k fr).1 V (Units.mk0 t t0) ht
    have fi := Lo.finite_cosets_length (k := k + 1) F' n
    refine (finsum_mem_eq_finite_toFinset_sum _ fi).trans
      (whittaker_sum_translate_eq_mul wu fr hW fi.toFinset (fun c => PlaceInclusionGL (k + 1) V c.out) (fun _ => isAdelicFamily_placeInclusionGL _) _ (fun g hg => ?_) g)
    exact (finsum_mem_eq_finite_toFinset_sum _ fi).symm.trans (ei.2 n t ht g hg)⟩
  have lw : Lo.IsLeftWhittakerEquivariant ψ' fun x => W (g * PlaceInclusionGL (k + 1) V x) := fun n x hn => by
    have p0 := (pi V).ne_zero
    have u : Lo.Up (g V * n * (g V)⁻¹) := fun i j l => by
      rw [gV, tp, pw_mul_mul_pw_inv_apply, hn i j l]
      split_ifs with e
      · subst e; rw [mul_one, ← zpow_add₀ p0, add_neg_cancel, zpow_zero]
      · simp
    have d : Lo.sd (g V * n * (g V)⁻¹) = Lo.sd n / (pi V : K) ^ K0 V := by
      rw [gV, tp, Lo.sd, Lo.sd, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pw_mul_mul_pw_inv_apply, mul_right_comm, ← zpow_add₀ p0, div_eq_mul_inv, ← zpow_neg, mul_comm]
      congr 2
      simp [t0]; ring
    have a := adelic_mul hg (isAdelicFamily_placeInclusionGL (V := V) x)
    rw [hψ, ← d, ← (unipotent_character_mulSingle u).2, ← hW.1 _ _ (unipotent_character_mulSingle (om := om) (ψ := ψ) u).1 a]
    refine congrArg W (funext fun U => ?_)
    by_cases hU : U = V
    · subst hU; simp [mul_assoc]
    · simp [hU]
  have L := whittaker_torusPow_eq_schur_mul pr se F lw rk ei.1 h0 hr (pow_ne_zero _ q0)
    ((zt K V.1 (pi V) Om ψ' (k + 1) F _ _ _ rk ei.1 hr).1.1 (local_hecke_eigen_at_place ew (hpi V) hg)) hs a
  have D : (de fun i => (Finsupp.single V (a i) : B.HDiv ka K)) = V.deg * ∑ i : Fin (k + 1), ((k : ℤ) - 2 * (i : ℕ)) * a i := by
    rw [de, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [B.HDiv.deg, Finsupp.sum_single_index (zero_mul _)]; ring
  simp only [map_one, mul_one] at L
  rw [D, mul_assoc, ← L, zpow_neg, zpow_mul, zpow_natCast, inv_mul_cancel_left₀ (zpow_ne_zero _ (pow_ne_zero _ q0))]
  rfl
end PadicSections.G.FunctionFieldLanglands.B2
