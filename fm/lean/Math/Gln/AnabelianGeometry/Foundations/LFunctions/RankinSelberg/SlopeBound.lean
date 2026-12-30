import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.BlockEmbedding
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k a : ℕ}

theorem blockDiagonal_mul_one (b : ℕ) (x y : Fam ka K a) : bd (x * y) (1 : Fam ka K b) = bd x (1 : Fam ka K b) * bd y (1 : Fam ka K b) :=
  funext fun V => upperLeftEmbedding_mul b (x V) (y V)

theorem finite_and_po_bd_eq {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} (V₀ : P ka K)
    (hN : ∀ γ ∈ UpperUnitriangularSubgroup₂ (a + 1) K, Up (cst γ : Fam ka K _) ∧ psN om ψ (cst γ) = 1) (hc : ∀ γ, IsAdelicFamily (cst γ : Fam ka K (a + 1)))
    {φ W : Fam ka K (a + 1) → Om} (hW : IsWhittakerFunction₂ om ψ φ W) {g : Fam ka K a} (hg : IsAdelicFamily (bd g (1 : Fam ka K 1))) :
    {c : GL (Fin a) K ⧸ UpperUnitriangularSubgroup₂ a K | W (bd (cst (Quotient.out c)⁻¹ * g) (1 : Fam ka K 1)) ≠ 0}.Finite ∧
      PoincareSeries₄ (fun h => W (bd h (1 : Fam ka K 1))) g = φ (bd g (1 : Fam ka K 1)) := by
  let f : GL (Fin a) K ⧸ UpperUnitriangularSubgroup₂ a K → GL (Fin (a + 1)) K ⧸ UpperUnitriangularSubgroup₂ (a + 1) K := fun c => QuotientGroup.mk (UpperLeftEmbedding 1 (Quotient.out c))
  have hv : ∀ c, W (bd (cst (Quotient.out c)⁻¹ * g) (1 : Fam ka K 1)) = W (cst (Quotient.out (f c))⁻¹ * bd g (1 : Fam ka K 1)) := by
    intro c
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (UpperUnitriangularSubgroup₂ (a + 1) K) (UpperLeftEmbedding 1 (Quotient.out c))
    have e : cst (Quotient.out (f c))⁻¹ * bd g (1 : Fam ka K 1) = cst n.1⁻¹ * (cst (UpperLeftEmbedding 1 (Quotient.out c))⁻¹ * bd g (1 : Fam ka K 1)) := by
      funext V
      simp only [f, hn, cst, Pi.mul_apply, mul_inv_rev, mul_assoc]
    rw [e, hW.1 _ _ (hN _ (inv_mem n.2)).1 (adelic_mul (hc _) hg), (hN _ (inv_mem n.2)).2, one_mul, blockDiagonal_mul_one, ← upperLeftEmbedding_inv]
    rfl
  have hb : Set.BijOn f Set.univ {c | IsMirabolicMatrix (Quotient.out c)} := by
    refine ⟨fun c _ => ?_, fun c _ c' _ e => ?_, fun c hc => ?_⟩
    · obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (UpperUnitriangularSubgroup₂ (a + 1) K) (UpperLeftEmbedding 1 (Quotient.out c))
      show IsMirabolicMatrix (Quotient.out (f c))
      simp only [f, hn]
      exact (mir_iff_vecMul_lastRowVector _).mpr (mul_mem (show _ ∈ MirabolicSubgroup a K from (mir_iff_vecMul_lastRowVector _).mp (mir_blockEmbedding 0 _)) (nk_le_mirabolicSubgroup n.2))
    · have := QuotientGroup.eq.mp e
      rw [← upperLeftEmbedding_inv, ← upperLeftEmbedding_mul] at this
      have h2 := (unipotent_upperLeftEmbedding_iff 1).mp ((hN _ this).1.2 V₀)
      rw [← Quotient.out_eq c, ← Quotient.out_eq c']
      exact QuotientGroup.eq.mpr (Subgroup.subset_closure h2)
    · obtain ⟨x, hx⟩ := exists_unipotent_upperLeftEmbedding_inv_mul hc
      refine ⟨QuotientGroup.mk x, trivial, ?_⟩
      obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (UpperUnitriangularSubgroup₂ a K) x
      have h1 : ∀ n ∈ UpperUnitriangularSubgroup₂ a K, UpperLeftEmbedding 1 n ∈ UpperUnitriangularSubgroup₂ (a + 1) K := by
        intro n hn
        induction hn using Subgroup.closure_induction with
        | mem y hy => exact Subgroup.subset_closure ((unipotent_upperLeftEmbedding_iff 1).mpr hy)
        | one => rw [upperLeftEmbedding_one]; exact one_mem _
        | mul y z _ _ h h' => rw [upperLeftEmbedding_mul]; exact mul_mem h h'
        | inv y _ h => rw [upperLeftEmbedding_inv]; exact inv_mem h
      rw [← Quotient.out_eq c]
      refine QuotientGroup.eq.mpr ?_
      rw [hn, upperLeftEmbedding_mul, mul_inv_rev, mul_assoc]
      exact mul_mem (inv_mem (h1 _ n.2)) (Subgroup.subset_closure hx)
  obtain ⟨h1, h2⟩ := hW.2.2 _ hg
  refine ⟨(h1.preimage (f := f) (hb.injOn.mono (Set.subset_univ _))).subset fun c hc => ⟨hb.mapsTo trivial, hv c ▸ hc⟩, ?_⟩
  rw [h2, PoincareSeries₄, ← finsum_mem_univ]
  exact finsum_mem_eq_of_bijOn f hb fun c _ => hv c

theorem first_divisor_eq_of_column {g : Fam ka K (k + 1)} {D : Fin (k + 1) → B.HDiv ka K} (h : Tri g D) (V : P ka K) (r : Fin (k + 1)) (t : Kˣ) (ht : B.IsUnif V (t : K))
    (n : ℤ) (hc : ∀ i, (g V).val i r = if i = 0 then (t : K) ^ n else 0) : D 0 V = n := by
  obtain ⟨b, hb, h1, h2⟩ := h.2 V
  have h0 : V.1.valuation (t : K) ≠ 0 := by simp
  have hb0 : b.val 0 0 ≠ 0 := fun e => by
    have := h2 0 t ht
    rw [e, map_zero] at this
    exact zpow_ne_zero _ h0 this.symm
  have hi : ∀ i, b⁻¹.val i 0 * b.val 0 0 = if i = 0 then 1 else 0 := fun i => by
    have := congrFun (congrFun b.inv_mul i) 0
    rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun l _ hl => by rw [h1 l 0 (Fin.pos_of_ne_zero hl), mul_zero]) (by simp), Matrix.one_apply] at this
    exact this
  have hu : ∀ i, (b⁻¹ * g V).val i r = if i = 0 then (t : K) ^ n / b.val 0 0 else 0 := fun i => by
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single 0 (fun l _ hl => by rw [hc, if_neg hl, mul_zero]) (by simp), hc, if_pos rfl,
      eq_div_of_mul_eq hb0 (hi i)]
    split_ifs <;> ring
  have e1 := valuation_entry_le_one_of_mem_Kx hb 0 r
  have e2 := valuation_entry_le_one_of_mem_Kx (inv_mem hb) r 0
  have e3 := congrFun (congrFun (b⁻¹ * g V).inv_mul r) r
  rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun l _ hl => by rw [hu, if_neg hl, mul_zero]) (by simp), Matrix.one_apply_eq] at e3
  have e4 : V.1.valuation ((b⁻¹ * g V).val 0 r) = 1 := by
    refine le_antisymm e1 ?_
    have := congrArg V.1.valuation e3
    rw [map_mul, map_one] at this
    rw [← this]
    exact mul_le_of_le_one_left' e2
  rw [hu, if_pos rfl, map_div₀, map_zpow₀, h2 0 t ht, div_eq_one_iff_eq (zpow_ne_zero _ h0)] at e4
  exact (zpow_right_injective₀ (zero_lt_iff.mpr h0) ht.1.ne e4).symm

theorem isDeg_mul_add {g h : Fam ka K k} {d e : ℤ} (hg : IsDeg g d) (hh : IsDeg h e) : IsDeg (g * h) (d + e) := by
  obtain ⟨D, rfl, h1⟩ := hg
  obtain ⟨E, rfl, h2⟩ := hh
  refine ⟨D + E, (B.degHom ka K).map_add D E, fun V t ht => ?_⟩
  rw [Pi.mul_apply, Units.val_mul, Matrix.det_mul, map_mul, h1 V t ht, h2 V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem degree_lt_of_blockDiagonal_torus_ne_zero {m : ℕ} {φ : Fam ka K (a + m + 1) → Om} {C : ℤ} {pi : P ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hSL : ∀ g D, Tri g D → φ g ≠ 0 → hd D (a + m + 1) - C ≤ (a + m + 1 : ℕ) * hd D 1)
    (hφ : ∀ g, IsAdelicFamily g → ∀ γ, φ (cst γ * g) = φ g) (hc : ∀ γ, IsAdelicFamily (cst γ : Fam ka K (a + m + 1)) ∧ IsDeg (cst γ : Fam ka K (a + m + 1)) 0)
    (hT : ∀ g : Fam ka K (a + m + 1), IsAdelicFamily g → (∃! d, IsDeg g d) ∧ ∃ D, Tri g D ∧ IsDeg g (hd D (a + m + 1)))
    (T : Fin (a + m + 1) → B.HDiv ka K) (ht : IsAdelicFamily (tp pi T)) : ∃ d₀ : ℤ, ∀ (n : Fam ka K (a + m + 1)) (h : Fam ka K a) d, IsUnipotentTrivialColumns₃ (a + 1) n →
      IsAdelicFamily (bd h (1 : Fam ka K (m + 1))) → IsDeg h d → φ (n * bd h (1 : Fam ka K (m + 1)) * tp pi T) ≠ 0 → d < d₀ := by
  obtain ⟨e, he, -⟩ := (hT _ ht).1
  let r : Fin (a + m + 1) := ⟨a, by omega⟩
  refine ⟨(a + m + 1 : ℕ) * (T r).deg + C - e + 1, fun n h d hn hh hd' h0 => ?_⟩
  let γ : GL (Fin (a + m + 1)) K := Matrix.GeneralLinearGroup.swap K 0 r
  have hx := adelic_mul (adelic_mul hn.1.1 hh) ht
  rw [← hφ _ hx γ] at h0
  obtain ⟨hu, D, hD, hD'⟩ := hT _ (adelic_mul (hc γ).1 hx)
  have d1 : IsDeg (n * bd h (1 : Fam ka K (m + 1))) d := by
    obtain ⟨E, h1, h2⟩ := hd'
    refine ⟨E, h1, fun V t ht => ?_⟩
    have : (n V).val.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular]
      · exact Finset.prod_eq_one fun i _ => by rw [hn.1.2 V i i le_rfl, if_pos rfl]
      · intro i j hij
        exact (hn.1.2 V i j (le_of_lt hij)).trans (if_neg (ne_of_gt hij))
    rw [Pi.mul_apply, Units.val_mul, Matrix.det_mul, this, one_mul, ← h2 V t ht]
    exact congrArg _ (det_upperLeftEmbedding (m + 1) (h V))
  have d2 := hu.unique hD' (isDeg_mul_add (hc γ).2 (isDeg_mul_add d1 he))
  have d3 : D 0 = T r := by
    ext V
    refine first_divisor_eq_of_column hD V r (pi V) (hpi V) _ fun i => ?_
    have c1 : ∀ i, ((n * bd h (1 : Fam ka K (m + 1)) * tp pi T) V).val i r = if i = r then (pi V : K) ^ T r V else 0 := by
      intro i
      have c2 : ∀ l, (bd h (1 : Fam ka K (m + 1)) V).val l r = if (l : ℕ) = r then 1 else 0 := fun l =>
        (upperLeftEmbedding_apply (m + 1) (h V) l r).trans (dif_neg (by simp [r]))
      simp only [Pi.mul_apply, Units.val_mul, tp, Lo.pw, Matrix.mul_diagonal]
      rw [Matrix.mul_apply, Finset.sum_eq_single r (fun l _ hl => by rw [c2, if_neg (fun e => hl (Fin.ext e)), mul_zero]) (by simp), c2, if_pos rfl, mul_one]
      split_ifs with e
      · rw [e, hn.1.2 V r r le_rfl, if_pos rfl, one_mul]
      · rw [hn.2 V i r e (by simp [r]), zero_mul]
    rw [Pi.mul_apply, Units.val_mul]
    show (Matrix.swap K 0 r * ((n * bd h (1 : Fam ka K (m + 1)) * tp pi T) V).val : Matrix _ _ K) i r = _
    by_cases e0 : i = 0
    · rw [e0, Matrix.swap_mul_apply_left, c1]; simp
    by_cases e1 : i = r
    · rw [if_neg e0, e1, Matrix.swap_mul_apply_right, c1, if_neg (fun e => e0 (e1.trans e.symm))]
    · rw [Matrix.swap_mul_of_ne e0 e1, c1, if_neg e0, if_neg e1]
  have := hSL _ D hD h0
  have d4 : hd D 1 = (T r).deg := by
    rw [hd, Fin.sum_univ_succ, d3]; simp
  rw [d2, d4] at this
  omega
end PadicSections.G.FunctionFieldLanglands.B2
