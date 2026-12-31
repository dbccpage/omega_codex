import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem valuation_entry_le_one_of_mem_Kx {V : P ka K} {g : GL (Fin k) K} (h : g ∈ Kx k V) (i j : Fin k) : V.1.valuation (g.val i j) ≤ 1 := by
  obtain ⟨g0, rfl⟩ := h
  exact V.1.valuation_le_one (g0.val i j)

theorem valuation_det_eq_one_of_mem_Kx {V : P ka K} {g : GL (Fin k) K} (h : g ∈ Kx k V) : V.1.valuation g.val.det = 1 := by
  obtain ⟨g0, rfl⟩ := h
  have : (Matrix.GeneralLinearGroup.map V.1.subtype g0).val.det = (g0.val.det : K) :=
    (RingHom.map_det V.1.subtype g0.val).symm
  rw [this]
  exact V.1.valuation_unit (Matrix.GeneralLinearGroup.det g0)

theorem cong_zero_of_mem_Kx {V : P ka K} {g : GL (Fin k) K} (h : g ∈ Kx k V) : Cong V 0 g := by
  refine ⟨h, fun t _ i j => ?_⟩
  rw [zpow_zero, Matrix.sub_apply]
  exact Valuation.map_sub_le _ (valuation_entry_le_one_of_mem_Kx h i j) (valuation_entry_le_one_of_mem_Kx (one_mem (Kx k V)) i j)

theorem cong_one₂ (V : P ka K) (n : ℤ) : Cong V n (1 : GL (Fin k) K) :=
  ⟨one_mem _, fun t _ i j => by simp⟩

theorem cong_of_cong_add {V : P ka K} {g : GL (Fin k) K} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Cong V (a + b) g) : Cong V a g := by
  refine ⟨h.1, fun t ht i j => (h.2 t ht i j).trans ?_⟩
  lift a to ℕ using ha
  lift b to ℕ using hb
  rw [← Nat.cast_add, zpow_natCast, zpow_natCast]
  exact pow_le_pow_right_of_le_one' ht.1.le (Nat.le_add_right _ _)

theorem cong_conj_of_mem_Kx {V : P ka K} {g y : GL (Fin k) K} {a : ℤ} (hy : y ∈ Kx k V) (h : Cong V a g) : Cong V a (y * g * y⁻¹) := by
  refine ⟨mul_mem (mul_mem hy h.1) (inv_mem hy), fun t ht i j => ?_⟩
  have : (y * g * y⁻¹).val - 1 = y.val * (g.val - 1) * (y⁻¹).val := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl
  rw [this, Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right' (valuation_entry_le_one_of_mem_Kx (inv_mem hy) l j)).trans ?_
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun m _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' (valuation_entry_le_one_of_mem_Kx hy i m)).trans (h.2 t ht m l)

theorem valuation_det_sub_one_le_of_cong {V : P ka K} {g : GL (Fin k) K} {a : ℤ} (h : Cong V a g) (t : K) (ht : B.IsUnif V t) :
    V.1.valuation (g.val.det - 1) ≤ V.1.valuation t ^ a := by
  obtain ⟨⟨g0, rfl⟩, h⟩ := h
  let I : Ideal V.1 :=
    { carrier := {x | V.1.valuation (x : K) ≤ V.1.valuation t ^ a}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => Valuation.map_add_le V.1.valuation (x := (x : K)) (y := (y : K)) hx hy
      smul_mem' := fun c x hx => by
        show V.1.valuation ((c : K) * x) ≤ _
        rw [map_mul]
        exact (mul_le_of_le_one_left' (V.1.valuation_le_one c)).trans hx }
  have e : (Ideal.Quotient.mk I).mapMatrix g0.val = (Ideal.Quotient.mk I).mapMatrix 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [Ideal.Quotient.eq]
    have := h t ht i j
    show V.1.valuation _ ≤ _
    convert this using 2
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have e2 : Ideal.Quotient.mk I g0.val.det = Ideal.Quotient.mk I 1 := by
    rw [RingHom.map_det, e, map_one, map_one, Matrix.det_one]
  have : (Matrix.GeneralLinearGroup.map V.1.subtype g0).val.det = (g0.val.det : K) :=
    (RingHom.map_det V.1.subtype g0.val).symm
  rw [this]
  exact Ideal.Quotient.eq.1 e2

theorem det_eq_one_of_un {j : ℕ} {u : Fin k × Fin k → P ka K → K} {n : Fam ka K k} (h : IsParabolicUnipotentBlock j u n) (V : P ka K) : (n V).val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => by rw [h V i i, if_pos rfl]
  · intro a b hab
    have hab : (b : ℕ) < a := hab
    rw [h V a b, if_neg (by rintro rfl; omega), if_neg (by omega)]

theorem exists_mem_Kx_det_eq_mul_eq_mul {V : P ka K} {π : Kˣ} {g y y' : GL (Fin (k + 1)) K} {a : Fin (k + 1) → ℤ} (hy : y ∈ Kx _ V) (hy' : y' ∈ Kx _ V)
    (e : g = y * Lo.pw π a * y') (u : Kˣ) (hu : V.1.valuation (u : K) = 1) :
    ∃ τ ∈ Kx (k + 1) V, ∃ τ' ∈ Kx (k + 1) V, Matrix.GeneralLinearGroup.det τ = u ∧ τ * g = g * τ' := by
  have hm : (u : K) ∈ V.1 := (V.1.valuation_le_one_iff _).1 hu.le
  have hu0 : IsUnit (⟨u, hm⟩ : V.1) := (V.1.valuation_eq_one_iff _).2 hu
  have hd : IsUnit (Matrix.diagonal (Pi.mulSingle (0 : Fin (k + 1)) (⟨u, hm⟩ : V.1))) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    simpa using hu0
  let d : GL (Fin (k + 1)) K := Matrix.GeneralLinearGroup.map V.1.subtype hd.unit
  have hdK : d ∈ Kx (k + 1) V := ⟨_, rfl⟩
  have hv : d.val = Matrix.diagonal (Pi.mulSingle (0 : Fin (k + 1)) (u : K)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i = 0 <;> simp [d, h0]
    · simp [d, hij]
  have hc : d * Lo.pw π a = Lo.pw π a * d := by
    ext1
    rw [Units.val_mul, Units.val_mul, hv]
    simp only [Lo.pw, Matrix.diagonal_mul_diagonal, mul_comm]
  refine ⟨y * d * y⁻¹, mul_mem (mul_mem hy hdK) (inv_mem hy), y'⁻¹ * d * y', mul_mem (mul_mem (inv_mem hy') hdK) hy', ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
    ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, hv, Matrix.det_diagonal]
    simp
  · calc _ = y * (d * Lo.pw π a) * y' := by rw [e]; group
      _ = _ := by rw [hc, e]; group

theorem hC_map_mul (A : Multiset Om) (c : Om) (n : ℕ) : FunctionFieldLFunctionRoots.hC (A.map (c * ·)) n = c ^ n * FunctionFieldLFunctionRoots.hC A n := by
  unfold FunctionFieldLFunctionRoots.hC
  rw [← PowerSeries.coeff_rescale, map_multiset_prod (PowerSeries.rescale c), Multiset.map_map, Multiset.map_map]
  congr 3
  funext a
  ext m
  simp [mul_pow]

theorem adelic_mul {g h : Fam ka K k} (hg : IsAdelicFamily g) (hh : IsAdelicFamily h) : IsAdelicFamily (g * h) :=
  (Set.Finite.union hg hh).subset fun V hV => by
    by_contra H
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at H
    exact hV (mul_mem H.1 H.2)

theorem adelic_pow {g : Fam ka K k} (hg : IsAdelicFamily g) (n : ℕ) : IsAdelicFamily (g ^ n) :=
  Set.Finite.subset hg fun _ hV H => hV (pow_mem H n)

theorem ad_of_forall_mem_Kx {g : Fam ka K k} (hg : ∀ V, g V ∈ Kx k V) : IsAdelicFamily g :=
  Set.finite_empty.subset fun V hV => hV (hg V)

theorem isFiniteOrderCuspForm_twist {N₀ N : B.HDiv ka K} {φ ω : Fam ka K k → Om} (hφ : IsFiniteOrderCuspForm N₀ φ) (hN : 0 ≤ N)
    (h1 : ∀ g, IsAdelicFamily g → ∀ γ, ω (cst γ * g) = ω g) (h2 : ∀ g h, IsAdelicFamily g → IsInPrincipalCongruenceLevel N h → ω (g * h) = ω g)
    (h3 : ∃ M, 1 ≤ M ∧ ∀ g z, IsAdelicFamily g → IsAdelicFamily z → ω (z ^ M * g) = ω g)
    (h4 : ∀ n g : Fam ka K k, (∀ V, (n V).val.det = 1) → ω (n * g) = ω g) : IsFiniteOrderCuspForm (N₀ + N) fun g => ω g * φ g := by
  obtain ⟨a0, a1, a2, ⟨M₀, hM₀, a3⟩, a4⟩ := hφ
  obtain ⟨M, hM, h3⟩ := h3
  refine ⟨add_nonneg a0 hN, fun g hg γ => congrArg₂ _ (h1 g hg γ) (a1 g hg γ), fun g h hg hh => congrArg₂ _
    (h2 g h hg fun V => cong_of_cong_add (hN V) (a0 V) (by rw [add_comm]; exact hh V)) (a2 g h hg fun V => cong_of_cong_add (a0 V) (hN V) (hh V)),
    ⟨M₀ * M, Nat.mul_pos hM₀ hM, fun g z hg hz hc => congrArg₂ _ ?_ ?_⟩, fun j hj hk g hg => ?_⟩
  · rw [pow_mul]; exact h3 g _ hg (adelic_pow hz _)
  · rw [pow_mul']; exact a3 g _ hg (adelic_pow hz _) (pow_mem hc _)
  · obtain ⟨D₀, H⟩ := a4 j hj hk g hg
    refine ⟨D₀, fun D hD R hR nu hnu => ?_⟩
    simp only [h4 _ g (det_eq_one_of_un (hnu _))]
    rw [← Finset.mul_sum, H D hD R hR nu hnu, mul_zero]
end PadicSections.G.FunctionFieldLanglands.B2
