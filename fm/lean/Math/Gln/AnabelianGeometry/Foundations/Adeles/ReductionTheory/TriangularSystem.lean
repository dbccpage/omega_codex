import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.Part02
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.RowVectorAction
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.TwistedCuspForm
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.MirabolicCosets
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConstantTerm.UnipotentCommutation
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.CanonicalDivisor
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Dimension
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem mul_mem_adeleLattice_iff {c x : P ka K → K} {F E : B.HDiv ka K} (hc : ∀ V t, B.IsUnif V t → V.1.valuation (c V) = V.1.valuation t ^ F V) :
    (fun V => c V * x V) ∈ PadicSections.K.RrA E ↔ x ∈ PadicSections.K.RrA (E + F) := by
  refine forall₃_congr fun V t ht => ?_
  have h0 := B.Voc_unif_ne_zero V ht
  rw [map_mul, hc V t ht, ← le_inv_mul_iff₀ (zpow_pos (zero_lt_iff.2 h0) _), ← zpow_neg, ← zpow_add₀ h0, Finsupp.add_apply, neg_add, add_comm]

theorem adele_mul_mem {gen K0 om} (h : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om) {x y : P ka K → K} (hx : x ∈ PadicSections.K.RepartitionSpace ka K) (hy : y ∈ PadicSections.K.RepartitionSpace ka K) :
    (fun V => x V * y V) ∈ PadicSections.K.RepartitionSpace ka K := by
  obtain ⟨D, hD⟩ := exists_mem_repartitionSpace h.2.2.2.1 x hx
  obtain ⟨E, hE⟩ := exists_mem_repartitionSpace h.2.2.2.1 y hy
  refine mem_repartitions_of_mem_adeleSpace₂ (D := D + E) fun V t ht => ?_
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ (B.Voc_unif_ne_zero V ht)]
  exact mul_le_mul' (hD V t ht) (hE V t ht)

theorem exists_approximation_of_degree_gt {gen K0 om} (hK : B.IsFunField ka K) (h : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om) {c x : P ka K → K} {F E : B.HDiv ka K}
    (hc : ∀ V t, B.IsUnif V t → V.1.valuation (c V) = V.1.valuation t ^ F V) (hd : 2 * gen - 2 < (E + F).deg)
    (hx : x ∈ PadicSections.K.RepartitionSpace ka K) : ∃ f : K, (fun V => x V - c V * f) ∈ PadicSections.K.RrA E := by
  have c0 : ∀ V, c V ≠ 0 := fun V e => by
    obtain ⟨t, ht⟩ := h.2.2.1 V
    have := hc V t ht
    rw [e, map_zero] at this
    exact zpow_ne_zero _ (B.Voc_unif_ne_zero V ht) this.symm
  obtain ⟨D, hD⟩ := exists_mem_repartitionSpace h.2.2.2.1 x hx
  have h1 : (fun V => x V / c V) ∈ PadicSections.K.RrA (D + F) := (mul_mem_adeleLattice_iff hc).1 (by
    convert hD using 1
    funext V
    exact mul_div_cancel₀ _ (c0 V))
  have h2 : (K0 - (E + F)).deg < 0 := by
    have : (K0 - (E + F)).deg = K0.deg - (E + F).deg := (B.degHom ka K).map_sub _ _
    have := h.2.1
    omega
  obtain ⟨f, hf⟩ := (h.2.2.2.2.2.2.1 (E + F) _ (mem_repartitions_of_mem_adeleSpace₂ h1)).2 fun a ha => by
    rw [PrincipalDivisorDegreeZero₃.riemannRochSpace_eq_bot_of_deg_neg₄ hK _ h2, Submodule.mem_bot] at ha
    simp [ha]
  refine ⟨f, ?_⟩
  convert (mul_mem_adeleLattice_iff hc).2 hf using 1
  funext V
  simp [PadicSections.K.PrincipalRepartition, mul_sub, mul_div_cancel₀ _ (c0 V)]

theorem exists_solution_triangular_system {ι : Type} [Fintype ι] (S : ι → Prop) (w : ι → ℕ) (c : ι → ι → P ka K → K) (E : B.HDiv ka K)
    (ca : ∀ p q, c p q ∈ PadicSections.K.RepartitionSpace ka K) (ct : ∀ p q V, q ≠ p → w p ≤ w q → c p q V = 0)
    (c1 : ∀ p, S p → ∀ x ∈ PadicSections.K.RepartitionSpace ka K, ∃ f : K, (fun V => x V - c p p V * f) ∈ PadicSections.K.RrA E)
    (r : PlaceIndexedVector ka K ι) (hr : AdV r) (m : ℕ) : ∃ y : ι → K, ∀ p, S p → w p < m →
      (fun V => r p V - ∑ q, c p q V * if S q then y q else 0) ∈ PadicSections.K.RrA E := by
  induction m with
  | zero => exact ⟨0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    choose! f hf using fun p hp => c1 p hp _ (sub_mem (hr p) (Submodule.sum_mem _ (t := Finset.univ) fun q _ =>
      Submodule.smul_mem _ (if S q then y q else 0) (ca p q)))
    refine ⟨fun q => y q + if w q = m then f q else 0, fun p hp hm => ?_⟩
    have e : ∀ V, (∑ q, c p q V * if S q then y q + (if w q = m then f q else 0) else 0) =
        (∑ q, c p q V * if S q then y q else 0) + c p p V * if w p = m then f p else 0 := fun V => by
      rw [← Finset.sum_eq_single (s := Finset.univ) (f := fun q => c p q V * if w q = m then f q else 0) p
        (fun q _ hq => by
          by_cases z : w q = m
          · rw [ct p q V hq (by omega), zero_mul]
          · simp [z]) (by simp), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases s : S q
      · simp only [s, if_true, mul_add]
      · by_cases z : w q = m
        · rw [ct p q V (fun u => s (u ▸ hp)) (by omega)]; simp
        · simp [s, z]
    simp only [e]
    by_cases z : w p = m
    · convert hf p hp using 1
      funext V
      simp only [z, if_true, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_sub, mul_comm]
    · simpa only [z, if_false, mul_zero, add_zero] using hy p hp (by omega)

theorem exists_triangular_of_iwasawa_type {g : Fam ka K k} {D} (h : Tri g D) : ∃ b : Fam ka K k, IsAdelicFamily b ∧ (∀ V, (b V)⁻¹ * g V ∈ Kx k V) ∧
    (∀ V i j, j < i → (b V).val i j = 0 ∧ (b V)⁻¹.val i j = 0) ∧ ∀ i V t, B.IsUnif V t →
      V.1.valuation ((b V).val i i) = V.1.valuation t ^ D i V ∧ V.1.valuation ((b V)⁻¹.val i i) = V.1.valuation t ^ (-D i V) := by
  choose b b1 b2 b3 using h.2
  have b4 : ∀ V i j, j < i → (b V)⁻¹.val i j = 0 := fun V i j q => by
    let _ := (b V).invertible
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular (b := id) (fun i j q => b2 V i j q) q
  refine ⟨b, Set.Finite.subset h.1 fun V hV H => hV ?_, b1, fun V i j q => ⟨b2 V i j q, b4 V i j q⟩, fun i V t ht => ⟨b3 V i t ht, ?_⟩⟩
  · simpa using mul_mem H (inv_mem (b1 V))
  · have e : ((b V)⁻¹.val * (b V).val) i i = 1 := by rw [Units.inv_mul, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun j _ hj => by
      rcases lt_or_gt_of_ne hj with r | r
      · rw [b4 V i j r, zero_mul]
      · rw [b2 V j i r, mul_zero]) (by simp)] at e
    rw [eq_inv_of_mul_eq_one_left e, map_inv₀, b3 V i t ht, zpow_neg]

theorem matrix_mul_mul_apply_eq_sum_prod (x y z : Matrix (Fin k) (Fin k) K) (a b : Fin k) :
    (x * y * z) a b = ∑ q : Fin k × Fin k, x a q.1 * z q.2 b * y q.1 q.2 := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [mul_right_comm]

theorem triangular_entry_mul_eq_zero {x z : Matrix (Fin k) (Fin k) K} (hx : ∀ i j, j < i → x i j = 0) (hz : ∀ i j, j < i → z i j = 0) {p q : Fin k × Fin k}
    (h : ¬ ((p.1 : ℕ) ≤ q.1 ∧ (q.2 : ℕ) ≤ p.2)) : x p.1 q.1 * z q.2 p.2 = 0 := by
  rcases not_and_or.1 h with r | r
  · rw [hx _ _ (not_le.1 r), zero_mul]
  · rw [hz _ _ (not_le.1 r), mul_zero]

theorem not_val_eq_and_val_eq_of_ne {p q : Fin k × Fin k} (h : q ≠ p) : ¬ ((q.1 : ℕ) = p.1 ∧ (q.2 : ℕ) = p.2) :=
  fun e => h (Prod.ext (Fin.ext e.1) (Fin.ext e.2))

theorem unipotent_approximation_holds : T4 := by
  intro ka K Om _ _ _ _ gen K0 om ψ k hF g g' D D' E j hg hg'
  have hW := hF.2.2.2.2.1
  obtain ⟨b, ba, b1, b2, b3⟩ := exists_triangular_of_iwasawa_type hg
  refine ⟨fun hd hE u hu => ?_, fun hd y hy => ?_⟩
  · have ca : ∀ p q : Fin k × Fin k, (fun V => (b V)⁻¹.val p.1 q.1 * (b V).val q.2 p.2) ∈ PadicSections.K.RepartitionSpace ka K := fun p q =>
      adele_mul_mem hW (entry_mem_adeles_of_isAdelicFamily (isAdelicFamily_inv ba) _ _) (entry_mem_adeles_of_isAdelicFamily ba _ _)
    have cz := fun V p q => triangular_entry_mul_eq_zero (fun i j q => (b2 V i j q).2) (fun i j q => (b2 V i j q).1) (p := p) (q := q)
    obtain ⟨y, hy⟩ := exists_solution_triangular_system (fun p : Fin k × Fin k => (p.1 : ℕ) < j ∧ j ≤ p.2) (fun p => p.2 + (k - p.1)) _ (-E) ca
      (fun p q V h1 h2 => cz V p q (by
        have := not_val_eq_and_val_eq_of_ne h1
        have := q.1.2
        omega))
      (fun p hp x hx => exists_approximation_of_degree_gt hF.2.1 hW (F := D p.2 - D p.1) (fun V t ht => by
        rw [map_mul, (b3 _ V t ht).1, (b3 _ V t ht).2, ← zpow_add₀ (B.Voc_unif_ne_zero V ht), Finsupp.sub_apply, neg_add_eq_sub])
        (by rw [neg_add_eq_sub]; exact hd _ _ hp.1 hp.2) hx)
      (fun p => ∑ q : Fin k × Fin k, fun V => (b V)⁻¹.val p.1 q.1 * (b V).val q.2 p.2 * (if (q.1 : ℕ) < j ∧ j ≤ q.2 then u q else 0) V)
      (fun p => Submodule.sum_mem _ fun q _ => adele_mul_mem hW (ca p q) (by
        split_ifs
        exacts [hu q, zero_mem _])) (k + k + 1)
    refine ⟨y, fun V => ?_⟩
    let z : PlaceIndexedVector ka K (Fin k × Fin k) := fun p V => ((b V)⁻¹.val * UpperRightAdelicMatrix j (u - cV y) V * (b V).val : Matrix _ _ K) p.1 p.2
    have z0 : ∀ p V, ¬ ((p.1 : ℕ) < j ∧ j ≤ p.2) → z p V = 0 := fun p V hp => by
      refine (matrix_mul_mul_apply_eq_sum_prod _ _ _ _ _).trans (Finset.sum_eq_zero fun q _ => ?_)
      by_cases s : (q.1 : ℕ) < j ∧ j ≤ q.2
      · rw [cz V p q (by omega), zero_mul]
      · simp [UpperRightAdelicMatrix, s]
    have z1 : InV (-E) z := fun p => by
      by_cases s : (p.1 : ℕ) < j ∧ j ≤ p.2
      · convert hy p s (by have := p.2.2; omega) using 1
        funext V
        refine (matrix_mul_mul_apply_eq_sum_prod _ _ _ _ _).trans ?_
        rw [Finset.sum_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← mul_sub]
        congr 1
        by_cases s : (q.1 : ℕ) < j ∧ j ≤ q.2 <;> simp [UpperRightAdelicMatrix, s, cV]
      · rw [show z p = 0 from funext fun V => z0 p V s]
        exact zero_mem _
    have z2 : (b V)⁻¹ * uj j (u - cV y) V * b V = uj j z V := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, uj_val_eq_one_add_upperRightAdelicMatrix, uj_val_eq_one_add_upperRightAdelicMatrix, mul_add, add_mul, mul_one, Units.inv_mul]
      congr 1
      ext a c
      change z (a, c) V = if (a : ℕ) < j ∧ j ≤ c then z (a, c) V else 0
      split_ifs with s
      exacts [rfl, z0 _ V s]
    have := cong_conj_of_mem_Kx (inv_mem (b1 V)) (kn_uj_of_inV_neg (j := j) hE hW.2.2.1 z1 V)
    rw [← z2] at this
    convert this using 1
    simp only [Pi.mul_apply, Pi.inv_apply]
    group
  · obtain ⟨b', -, c1, c2, c3⟩ := exists_triangular_of_iwasawa_type hg'
    have hM : InAdelicMatrixLattice E fun V => (b V)⁻¹.val * y * (b' V).val := fun a c V t ht => by
      have e : (b V)⁻¹.val * y * (b' V).val = ((b V)⁻¹ * g V).val * ((g V)⁻¹.val * y * (g' V).val) * ((b' V)⁻¹ * g' V)⁻¹.val := by
        simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
      simp only []
      rw [e, matrix_mul_mul_apply_eq_sum_prod]
      refine Valuation.map_sum_le _ fun q _ => ?_
      rw [map_mul, map_mul]
      exact (mul_le_of_le_one_left' (mul_le_one' (valuation_entry_le_one_of_mem_Kx (b1 V) _ _) (valuation_entry_le_one_of_mem_Kx (inv_mem (c1 V)) _ _))).trans (hy q.1 q.2 V t ht)
    suffices H : ∀ m : ℕ, ∀ a c : Fin k, c + (k - a) < m → (c : ℕ) < j → j ≤ a → y a c = 0 from
      fun a c => H _ a c (Nat.lt_succ_self _)
    intro m
    induction m with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro a c hm h1 h2
      have h3 : (fun V => (b V)⁻¹.val a a * (b' V).val c c * y a c) ∈ PadicSections.K.RrA E := by
        convert hM a c using 1
        funext V
        beta_reduce
        rw [matrix_mul_mul_apply_eq_sum_prod, Finset.sum_eq_single (a, c) (fun q _ hq => ?_) (by simp)]
        by_cases s : (a : ℕ) ≤ q.1 ∧ (q.2 : ℕ) ≤ c
        · have : ¬ ((q.1 : ℕ) = a ∧ (q.2 : ℕ) = c) := not_val_eq_and_val_eq_of_ne hq
          have := q.1.2
          rw [ih q.1 q.2 (by omega) (by omega) (by omega), mul_zero]
        · rw [triangular_entry_mul_eq_zero (fun i j q => (b2 V i j q).2) (fun i j q => (c2 V i j q).1) (p := (a, c)) s, zero_mul]
      have h4 := (mul_mem_adeleLattice_iff (x := fun _ => y a c) (F := D' c - D a) (fun V t ht => by
        rw [map_mul, (c3 _ V t ht).1, (b3 _ V t ht).2, ← zpow_add₀ (B.Voc_unif_ne_zero V ht), Finsupp.sub_apply, neg_add_eq_sub])).1 h3
      have h5 : y a c ∈ B.LSp (E + (D' c - D a)) := Submodule.subset_span h4
      rwa [← add_sub_assoc, PrincipalDivisorDegreeZero₃.riemannRochSpace_eq_bot_of_deg_neg₄ hF.2.1 _ (hd a c h1 h2), Submodule.mem_bot] at h5
end PadicSections.G.FunctionFieldLanglands.B2
