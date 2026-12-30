import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Gln.Functoriality.SmallRank.Assembly.AnalyticHypotheses.Statement
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.GelfandKazhdan
open SymplecticTransfer SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals
variable {F : Type} [Field F] [NumberField F] {n m : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
theorem minor_le {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {k k' : Matrix ι ι (Fv F v)}
    (hk : IsIntegralMatrix₃ v k) (hk' : IsIntegralMatrix₃ v k') (D : ι → Fv F v) (r c : σ → ι) {B : ℝ} (h0 : 0 ≤ B)
    (h : ∀ f : σ → ι, Function.Injective f → ∏ a, ‖D (f a)‖ ≤ B) :
    ‖((k * diagonal D * k').submatrix r c).det‖ ≤ B := by
  have : (k * diagonal D * k').submatrix r c = fun a => ∑ x, (k (r a) x * D x) • fun b => k' x (c b) := by
    ext a b : 2; simp [mul_apply (M := k * diagonal D), Finset.sum_apply]
  rw [this, show det (fun a => ∑ x, (k (r a) x * D x) • fun b => k' x (c b)) = _ from
    (detRowAlternating (n := σ) (R := Fv F v)).toMultilinearMap.map_sum _]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun f _ => ?_
  rw [MultilinearMap.map_smul_univ]
  by_cases i : Function.Injective f
  · rw [norm_smul, norm_prod]
    refine (mul_le_of_le_one_right (by positivity) (IsIntegralMatrix₃.det (v := v) (g := of fun a b => k' (f a) (c b))
      fun a b => hk' _ _)).trans (le_trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => ?_) (h f i))
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hk _ _)
  · obtain ⟨a, b, e, ne⟩ := Function.not_injective_iff.1 i
    rw [show (detRowAlternating (n := σ) (R := Fv F v)).toMultilinearMap (fun a b => k' (f a) (c b)) = 0 from
      det_zero_of_row_eq ne (by simp [e])]
    simpa using h0
theorem tail_le {μ : Fin m → ℤ} (h : Antitone μ) (c : Fin m) (f : Ici c → Fin m) (hf : Function.Injective f) :
    ∑ a : Ici c, μ a ≤ ∑ a, μ (f a) := by
  rw [sum_coe_sort (Ici c) μ, ← sum_image (s := univ) (f := μ) (fun a _ b _ e => hf e)]
  have e : (univ.image f).card = (Ici c).card := by rw [card_image_of_injective _ hf]; simp
  generalize univ.image f = S at e
  rw [← sum_inter_add_sum_sdiff (Ici c) S, ← sum_inter_add_sum_sdiff S (Ici c), inter_comm]
  have := card_sdiff_comm e
  have a := sum_le_card_nsmul (Ici c \ S) μ (μ c) fun x hx => h (mem_Ici.1 (mem_sdiff.1 hx).1)
  have b := card_nsmul_le_sum (S \ Ici c) μ (μ c) fun x hx => h (le_of_not_ge fun y => (mem_sdiff.1 hx).2 (mem_Ici.2 y))
  rw [this] at b; exact add_le_add_right (a.trans b) _
def hI (μ : Fin m → ℤ) : ℤ := ∑ c, ∑ b ∈ Ici c, ∑ a ∈ (Ici c)ᶜ, (μ a - μ b)
theorem hI_nonneg {μ : Fin m → ℤ} (h : Antitone μ) : 0 ≤ hI μ :=
  sum_nonneg fun c _ => sum_nonneg fun b hb => sum_nonneg fun a ha => sub_nonneg.2
    (h ((le_of_not_ge fun y => mem_compl.1 ha (mem_Ici.2 y)).trans (mem_Ici.1 hb)))
theorem hI_eq (μ : Fin m → ℤ) : hI μ = ∑ c, ((Ici c).card * ∑ a, μ a - m * ∑ a ∈ Ici c, μ a) :=
  sum_congr rfl fun c _ => by
    have : (m : ℤ) = (Ici c).card + (Ici c)ᶜ.card := by rw [← Nat.cast_add, card_add_card_compl]; simp
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_add_sum_compl (Ici c) μ]
    linear_combination (∑ x ∈ Ici c, μ x) * this
theorem prod_norm_uniformizer_zpow {σ : Type} [Fintype σ] (μ : σ → ℤ) : ∏ a, ‖(unif v ^ μ a).val‖ = qv v ^ (-∑ a, μ a) := by
  simp only [norm_unif_zpow]
  rw [← sum_neg_distrib]
  induction (univ : Finset σ) using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [prod_cons, sum_cons, ih, zpow_add₀ (residueCard_ne_zero₄ v)]
theorem tri_mat {μ ν : Fin m → ℤ} (hμ : Antitone μ) (hν : Antitone ν) {u k k' : Matrix (Fin m) (Fin m) (Fv F v)}
    (hu : ∀ a b, b ≤ a → u a b = (1 : Matrix _ _ (Fv F v)) a b) (hk : IsIntegralMatrix₃ v k) (hk' : IsIntegralMatrix₃ v k')
    (e : u * diagonal (fun a => (unif v ^ ν a).val) = k * diagonal (fun a => (unif v ^ μ a).val) * k')
    (s : ∑ a, ν a = ∑ a, μ a) :
    (ν = μ ∧ ∀ a b : Fin m, (b : ℕ) = a + 1 → ‖u a b‖ ≤ 1) ∨ (hI ν).toNat < (hI μ).toNat := by
  have q1 := one_lt_residueCard₇ v
  have M : ∀ (c a : Fin m), a ≤ c → ‖u a c‖ * qv v ^ (-∑ x : Ici c, ν x) ≤ qv v ^ (-∑ x : Ici c, μ x) := fun c a l => by
    have := minor_le hk hk' (fun a => (unif v ^ μ a).val) (fun x : Ici c => if x.1 = c then a else x.1) Subtype.val
      (B := qv v ^ (-∑ x : Ici c, μ x)) (by positivity) fun f hf => by
        rw [prod_norm_uniformizer_zpow]; exact zpow_le_zpow_right₀ q1.le (neg_le_neg (tail_le hμ c f hf))
    rw [← e, det_of_isUpperTriangular fun x y h => by
      have h : y.1 < x.1 := h
      rw [submatrix_apply, mul_diagonal, if_neg ((mem_Ici.1 y.2).trans_lt h).ne', hu _ _ h.le, one_apply_ne h.ne',
        zero_mul]] at this
    simp only [submatrix_apply, mul_diagonal, prod_mul_distrib, norm_mul] at this
    rwa [norm_prod (f := fun x : Ici c => (unif v ^ ν x).val), prod_norm_uniformizer_zpow, prod_eq_single ⟨c, mem_Ici.2 le_rfl⟩
      (fun x _ h => by rw [if_neg fun y => h (Subtype.ext y), hu _ _ le_rfl, one_apply_eq]) (by simp), if_pos rfl] at this
  have T : ∀ c, ∑ x ∈ Ici c, μ x ≤ ∑ x ∈ Ici c, ν x := fun c => by
    have := M c c le_rfl
    rw [hu _ _ le_rfl, one_apply_eq, norm_one, one_mul, zpow_le_zpow_iff_right₀ q1, sum_coe_sort (Ici c) μ,
      sum_coe_sort (Ici c) ν] at this
    omega
  by_cases h : ∀ c, ∑ x ∈ Ici c, μ x = ∑ x ∈ Ici c, ν x
  · have : ν = μ := funext fun c => by
      induction c using WellFoundedGT.induction with | _ c ih => ?_
      have := h c
      rw [← Ioi_insert, sum_insert (by simp), sum_insert (by simp), sum_congr rfl fun x hx => ih x (mem_Ioi.1 hx)] at this
      exact (add_right_cancel this).symm
    subst this
    exact .inl ⟨rfl, fun a b h => (mul_le_iff_le_one_left (by positivity)).1 (M b a (by show (a : ℕ) ≤ b; omega))⟩
  · push Not at h
    obtain ⟨c, hc⟩ := h
    have : hI ν < hI μ := by
      rw [hI_eq, hI_eq, s]
      have m0 : (0 : ℤ) < m := by exact_mod_cast c.pos
      exact sum_lt_sum (fun x _ => sub_le_sub_left (mul_le_mul_of_nonneg_left (T x) m0.le) _)
        ⟨c, mem_univ _, sub_lt_sub_left (mul_lt_mul_of_pos_left ((T c).lt_of_ne hc) m0) _⟩
    have := hI_nonneg hν
    right; omega
theorem not_anti {μ : Fin m → ℤ} (h : ¬ Antitone μ) : ∃ a b : Fin m, (b : ℕ) = a + 1 ∧ μ a < μ b := by
  by_contra c; push Not at c
  rcases m with _ | m
  · exact h fun a => a.elim0
  · exact h (Fin.antitone_iff_succ_le.2 fun i => c _ _ (by simp))
theorem norm_superdiagonalSum_le_one {u : Matrix (Fin n) (Fin n) (Fv F v)} (h : ∀ a b : Fin n, (b : ℕ) = a + 1 → ‖u a b‖ ≤ 1) :
    ‖supA u‖ ≤ 1 := by
  rw [superdiagonalSum_fin]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b _ => ?_
  split_ifs with e
  exacts [h a b e, by simp]
theorem small_c {x : Fv F v} (hx : ‖x‖ ≤ qv v) {j : ℤ} (h : 0 < j) : ‖(unif v ^ j).val * x‖ ≤ 1 := by
  rw [norm_mul, norm_unif_zpow]
  refine (mul_le_mul (zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (show -j ≤ -1 by omega)) hx (norm_nonneg _)
    (zpow_pos (residueCard_pos₃ v) _).le).trans ?_
  simp [residueCard_ne_zero₄]
theorem sphOneGL (v : Pl F) (n : ℕ) : SphOneGL v n := by
  intro χ hχ 𝒲 h hW W m h0 hK h1
  refine h0 (sph_ind (K := IntegralGLSubgroup v (Fin n)) (N := UpperUnipotentGroup n v) (κ := fun g => χ (supA g.val)) (tμ n v) Antitone
    (fun μ => (hI μ).toNat) (fun g => let ⟨u, μ, k, a, b, c⟩ := iwasawa_GL g; ⟨u, b, μ, k, a, c⟩) (fun μ hμ => ?_)
    (fun μ ν hμ hν u hu k hk k' hk' e => ?_) (h.2.2.1 W m) (hW W m) hK
    (sph_zero integralGLSubgroup_open isContinuousAntiInvolution_transpose transpose_mem_integralGL transpose_mem_doubleCoset h m h0 hK h1))
  · obtain ⟨a, b, e, l⟩ := not_anti hμ
    obtain ⟨x, hx, h1⟩ := hχ.2
    have ab : a < b := by show (a : ℕ) < b; omega
    have q : tμ n v μ * tv ab.ne ((unif v ^ (μ b - μ a)).val * x) * (tμ n v μ)⁻¹ = tv ab.ne x :=
      Units.ext (Matrix.ext fun i j => by
        rw [tμ, diagonalGL_conj_val, transvectionGL_val_apply, transvectionGL_val_apply]
        by_cases z : i = j
        · subst z; simp [show ¬ (a = i ∧ b = i) from fun x => ab.ne (x.1.trans x.2.symm), zpow_ne_zero]
        · simp only [one_apply_ne z, zero_add]
          split_ifs with y
          · rw [← y.1, ← y.2, ← mul_assoc, mul_right_comm, ← Units.val_mul, ← Units.val_mul]; simp [zpow_sub₀ (unif v).ne_zero, mul_div_cancel₀, zpow_ne_zero]
          · simp)
    refine ⟨_, mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, by rw [(unitriangular_transvection ab _).det, norm_one]⟩, q ▸ unitriangular_transvection ab x, ?_⟩
    · rw [transvectionGL_val_apply]; split_ifs with y
      · rw [← y.1, ← y.2, one_apply_ne ab.ne, zero_add]; exact small_c hx (by omega)
      · simpa using IsIntegralMatrix₃.one i j
    · rw [q]; simpa [supA_tv_eq_ite_mul, e] using fun z => h1 (Circle.ext z)
  · have e' : u * tμ n v ν = k * tμ n v μ * k'⁻¹ := by rw [e]; group
    have d := congrArg (fun g : GL (Fin n) (Fv F v) => ‖g.val.det‖) e
    simp only [Units.val_mul, det_mul, norm_mul, norm_det_K hk, norm_det_K hk', UniT.det hu, norm_det_tμ, norm_one,
      one_mul, mul_one, zpow_right_inj₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne', neg_inj] at d
    exact (tri_mat hμ hν hu (mem_integralGLSubgroup.1 hk).1 (mem_integralGLSubgroup.1 hk').2 (congrArg Units.val e') d.symm).imp_left
      fun x => ⟨x.1, by simp [hχ.1 _ (norm_superdiagonalSum_le_one x.2)]⟩
theorem wt_ρ {μ : Fin n → ℤ} : Antitone (wtL μ ∘ (ρ n).symm) → ∀ a b, ρ n a ≤ ρ n b → wtL μ b ≤ wtL μ a :=
  fun h a b l => by simpa using h l
theorem sphOneSp (v : Pl F) (n : ℕ) : SphericalWhittakerOneSp v n := by
  intro χ hχ 𝒲 h W m h0 hK h1
  refine h0 (sph_ind (K := Kv n v) (N := unipotentRadicalSp (wtB n) _) (κ := fun g => (χ (genericCharacterArg 2⁻¹ g) : ℂ)⁻¹)
    (fun μ => mS (tμ n v μ)) (fun μ => Antitone (wtL μ ∘ (ρ n).symm))
    (fun μ => (hI (wtL μ ∘ (ρ n).symm)).toNat) iwasawa_decomposition_symplectic_local (fun μ hμ => ?_)
    (fun μ ν hμ hν u hu k hk k' hk' e => ?_) (h.1.2.2.1 W m) (h.2 W m) hK
    (sph_zero isOpen_Kv isContinuousAntiInvolution_inv (fun _ => inv_mem) inv_mem_integralSp_doubleCoset h.1 m h0 hK h1))
  · obtain ⟨a, b, e, l⟩ := not_anti hμ
    obtain ⟨a, rfl⟩ := (ρ n).surjective a
    obtain ⟨b, rfl⟩ := (ρ n).surjective b
    simp only [Function.comp, Equiv.symm_apply_apply] at l
    obtain ⟨x, hx, h1⟩ := hχ.2.2
    have ab : ρ n a < ρ n b := by show (ρ n a : ℕ) < ρ n b; omega
    have ne : a ≠ b := fun z => ab.ne (by rw [z])
    have nd : ∀ a, ‖dd v n a‖ = 1 := fun a => by cases a <;> simp [dd]
    have ns : ∀ a : SymplecticIndex₂ n, ‖sg (Fv F v) a‖ = 1 := fun a => by cases a <;> simp [sg]
    generalize hy : dd v n a * dd v n b * x = y
    have hy' : ‖y‖ ≤ qv v := by rw [← hy]; simpa [nd] using hx
    have q : mS (tμ n v μ) * rtE ne ((unif v ^ (wtL μ b - wtL μ a)).val * y) * (mS (tμ n v μ))⁻¹ = rtE ne y :=
      Subtype.ext (Matrix.ext fun i j => by
        have : wtL (-μ) j = -wtL μ j := by cases j <;> simp [wtL]
        have u0 := (unif v).ne_zero
        rw [← siegelLevi_inv, ← tμ_neg, mul_val, mul_val, torusElement_val_eq_diagonal_unif_zpow, torusElement_val_eq_diagonal_unif_zpow, mul_diagonal, diagonal_mul, rootElement_val₂, rootElement_val₂,
          this, mul_add, mul_add, add_mul, add_mul]
        simp only [Units.val_zpow_eq_zpow_val, zpow_sub₀ u0, _root_.zpow_neg, Units.val_inv_eq_inv_val]
        congr 1
        · congr 1
          · by_cases z : i = j
            · subst z; rw [one_apply_eq, mul_one, mul_inv_cancel₀ (zpow_ne_zero _ u0)]
            · simp [one_apply_ne z]
          · split_ifs with y
            · rw [y.1, y.2]; field_simp
            · simp
        · split_ifs with y
          · rw [y.1, y.2, doubledWeight_swap, doubledWeight_swap, _root_.zpow_neg, _root_.zpow_neg]; field_simp
          · simp)
    refine ⟨_, mem_integralSp_iff.2 fun i j => ?_, q ▸ rootElement_mem_unipotentRadicalSp ne (ρ_lt.1 ab) y, ?_⟩
    · have := small_c hy' (show 0 < wtL μ b - wtL μ a by omega)
      rw [rootElement_val₂]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (IsIntegralMatrix₃.one i j) ?_)) ?_) <;> split_ifs <;> simp only [norm_neg, norm_mul (sg _ a * _), norm_mul (sg _ a),
          ns, one_mul, this, norm_zero, zero_le_one]
    · have : dd v n a * dd v n b * y = x := by
        have := diagonalSign_mul_self (v := v) a; have := diagonalSign_mul_self (v := v) b; grind
      rw [q]; simpa [genericArgument_rootElement ne ab, e, this] using fun z => h1 (Circle.ext z)
  · have e' := congrArg (fun g : Sp n (Fv F v) => g.val.submatrix (ρ n).symm (ρ n).symm)
      (show u * mS (tμ n v ν) = k * mS (tμ n v μ) * k'⁻¹ by rw [e]; group)
    simp only [mul_val, torusElement_val_eq_diagonal_unif_zpow, ← submatrix_mul_equiv _ _ _ (ρ n).symm, submatrix_diagonal_equiv] at e'
    have s0 : ∀ μ : Fin n → ℤ, ∑ a, (wtL μ ∘ (ρ n).symm) a = 0 := fun μ => by
      exact (Equiv.sum_comp (ρ n).symm (wtL μ)).trans (by simp [wtL])
    refine (tri_mat (μ := wtL μ ∘ (ρ n).symm) (ν := wtL ν ∘ (ρ n).symm) hμ hν (fun a b l => ?_)
      (fun a b => mem_integralSp_iff.1 hk _ _) (fun a b => mem_integralSp_iff.1 (inv_mem hk') _ _) e' (by rw [s0, s0])).imp_left fun x => ⟨?_, ?_⟩
    · rw [submatrix_apply, mem_unipotentRadicalSp.1 hu _ _ (not_lt.1 fun y => l.not_gt (by simpa using ρ_lt.2 y))]
      simp [one_apply]
    · exact funext fun i => by simpa [wtL] using congrFun x.1 (ρ n (.inl i))
    · have x : ∀ a b, (ρ n b : ℕ) = ρ n a + 1 → ‖u.val a b‖ ≤ 1 := fun a b l => by simpa using x.2 _ _ l
      rw [hχ.2.1]; · simp
      rw [genericArgument_eq_sum, show (∑ i : Fin n, ∑ j : Fin n, if (j : ℕ) = i + 1 then u.val (.inl i) (.inl j) else 0) = _ from
        (superdiagonalSum_fin (of fun i j => u.val (.inl i) (.inl j))).symm]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_superdiagonalSum_le_one fun a b l => x _ _ (by simpa [ρ_l])) ?_)
      rw [norm_mul, norm_inv, hχ.1, inv_one, mul_one]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a _ =>
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b _ => ?_
      split_ifs with e
      exacts [x _ _ (by rw [ρ_l, ρ_r]; omega), by simp]
end LocalHarmonicAnalysis.GelfandKazhdan
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Sph
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def ind (S : Finset (Fin n)) : Fin n → ℤ := fun a => if a ∈ S then 1 else 0
theorem ind_sum (S : Finset (Fin n)) : ∑ a, ind S a = S.card := by simp [ind]
theorem ind_inj : Function.Injective (ind (n := n)) := fun S T e => by
  ext a; have := congrFun e a; simp only [ind] at this; split_ifs at this <;> simp_all
abbrev SphericalWhittakerSubgroup (n : ℕ) (v : Pl F) : Subgroup (GL (Fin n) (Fv F v)) := UpperUnipotentGroup n v ⊓ IntegralGLSubgroup v (Fin n)
theorem mul_t (g : GL (Fin n) (Fv F v)) (μ a b) : (g * tμ n v μ).val a b = g.val a b * (unif v ^ μ b).val := by
  simp [tμ, diagonalGL_val]
theorem t_mul (g : GL (Fin n) (Fv F v)) (μ a b) : (tμ n v μ * g).val a b = (unif v ^ μ a).val * g.val a b := by
  simp [tμ, diagonalGL_val]
theorem nu_le {k : ℤ} : ‖(unif v ^ k).val‖ ≤ 1 ↔ 0 ≤ k := by
  rw [norm_unif_zpow, zpow_le_one_iff_right₀ (one_lt_residueCard₇ v)]; omega
theorem t_int {μ : Fin n → ℤ} (h : ∀ a, 0 ≤ μ a) : IsIntegralMatrix₃ v (tμ n v μ).val := fun a b => by
  rw [tμ, diagonalGL_val, diagonal_apply]; split_ifs
  exacts [nu_le.2 (h a), by simp]
theorem mem_sphericalWhittakerSubgroup {u : GL (Fin n) (Fv F v)} (h : UniT u) (i : IsIntegralMatrix₃ v u.val) : u ∈ SphericalWhittakerSubgroup n v :=
  ⟨h, mem_integralGL_iff_norm_det.2 ⟨i, by rw [h.det, norm_one]⟩⟩
theorem exU (M : Matrix (Fin n) (Fin n) (Fv F v)) (h : ∀ a b, b ≤ a → M a b = (1 : Matrix _ _ (Fv F v)) a b) :
    ∃ u : GL (Fin n) (Fv F v), u.val = M ∧ UniT u := by
  have : M.det = 1 := by
    rw [det_of_isUpperTriangular fun a b e => by rw [h a b (le_of_lt e)]; exact one_apply_ne (ne_of_gt e)]
    exact prod_eq_one fun a _ => by rw [h a a le_rfl, one_apply_eq]
  exact ⟨GeneralLinearGroup.mkOfDetNeZero M (by simp [this]), rfl, h⟩
theorem col_id {g h : GL (Fin n) (Fv F v)} {b} (e : ∀ a, g.val a b = h.val a b) (a) :
    (h⁻¹ * g).val a b = (1 : Matrix _ _ (Fv F v)) a b := by
  rw [← h.inv_mul, Units.val_mul, mul_apply, mul_apply]; simp only [e]
theorem cover (T : Finset (Fin n)) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : ∃ S : Finset (Fin n), S.card = T.card ∧
    ∃ u ∈ SphericalWhittakerSubgroup n v, ∃ k' ∈ IntegralGLSubgroup v (Fin n), k * tμ n v (ind T) = u * tμ n v (ind S) * k' := by
  obtain ⟨u, μ, k', hk', hu, e⟩ := iwasawa_GL (k * tμ n v (ind T))
  have i1 : IsIntegralMatrix₃ v (u * tμ n v μ).val := by
    rw [show u * tμ n v μ = k * tμ n v (ind T) * k'⁻¹ by rw [e]; group]
    exact ((mem_integralGLSubgroup.1 hk).1.mul (t_int fun a => by simp only [ind]; split_ifs <;> simp)).mul (mem_integralGLSubgroup.1 hk').2
  have i2 : IsIntegralMatrix₃ v (tμ n v ((fun _ => 1) - μ) * u⁻¹).val := by
    have : tμ n v ((fun _ => 1) - μ) * u⁻¹ = k' * tμ n v ((fun _ => 1) - ind T) * k⁻¹ := by
      rw [sub_eq_add_neg, sub_eq_add_neg, tμ_add, tμ_add, tμ_neg, tμ_neg, ← mul_assoc, tμ_const_comm,
        show u = k * tμ n v (ind T) * k'⁻¹ * (tμ n v μ)⁻¹ by rw [e]; group]; group
    rw [this]
    exact ((mem_integralGLSubgroup.1 hk').1.mul (t_int fun a => by simp only [ind, Pi.sub_apply]; split_ifs <;> simp)).mul
      (mem_integralGLSubgroup.1 hk).2
  obtain ⟨S, rfl⟩ : ∃ S, μ = ind S := ⟨univ.filter fun a => μ a = 1, funext fun a => by
    have a1 := i1 a a
    have a2 := i2 a a
    rw [mul_t, hu a a le_rfl, one_apply_eq, one_mul, nu_le] at a1
    rw [t_mul, hu.inv a a le_rfl, one_apply_eq, mul_one, nu_le] at a2
    simp only [ind, Pi.sub_apply, mem_filter, mem_univ, true_and] at a2 ⊢; split_ifs <;> omega⟩
  have d := congrArg (fun g : GL (Fin n) (Fv F v) => ‖g.val.det‖) e
  simp only [Units.val_mul, det_mul, norm_mul, norm_det_K hk, norm_det_K hk', UniT.det hu, norm_det_tμ,
    one_mul, mul_one, zpow_right_inj₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne', neg_inj, ind_sum, Nat.cast_inj] at d
  obtain ⟨u0, e0, h0⟩ := exU (of fun a b => if b ∈ S then (1 : Matrix _ _ (Fv F v)) a b else u.val a b)
    fun a b l => by rw [of_apply, hu a b l, ite_self]
  have n0 : u0 ∈ SphericalWhittakerSubgroup n v := mem_sphericalWhittakerSubgroup h0 fun a b => by
    rw [e0, of_apply]; split_ifs with x
    · exact IsIntegralMatrix₃.one a b
    · simpa [mul_t, ind, x] using i1 a b
  have c1 : ∀ b ∉ S, ∀ a, u.val a b = u0.val a b := fun b x a => by rw [e0, of_apply, if_neg x]
  obtain ⟨m, em, hm⟩ := exU (of fun a b => if a ∈ S then (u⁻¹ * u0).val a b else (1 : Matrix _ _ (Fv F v)) a b)
    fun a b l => by rw [of_apply, (hu.inv.mul h0) a b l, ite_self]
  have nm : m ∈ SphericalWhittakerSubgroup n v := mem_sphericalWhittakerSubgroup hm fun a b => by
    rw [em, of_apply]; split_ifs with x
    · have := (i2.mul (mem_integralGLSubgroup.1 n0.2).1) a b
      rwa [← Units.val_mul, mul_assoc, t_mul, show ((fun _ => 1) - ind S : Fin n → ℤ) a = 0 by simp [ind, x], zpow_zero,
        Units.val_one, one_mul] at this
    · exact IsIntegralMatrix₃.one a b
  refine ⟨S, d.symm, u0, n0, (tμ n v (ind S))⁻¹ * (u0⁻¹ * u) * tμ n v (ind S) * k', mul_mem (mem_integralGL_iff_norm_det.2
    ⟨fun a b => ?_, by simp [h0.det, hu.det, (tμ n v (ind S)).det_ne_zero]⟩) hk', by rw [e]; group⟩
  by_cases y : b ∈ S
  · by_cases x : a ∈ S
    · rw [mul_t, ← tμ_neg, t_mul, mul_right_comm, ← Units.val_mul, ← _root_.zpow_add]
      simp only [ind, x, y, Pi.neg_apply, if_true, neg_add_cancel, zpow_zero, Units.val_one, one_mul]
      rw [← inv_mul_cancel_left m (u0⁻¹ * u), Units.val_mul, mul_apply]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun c _ => ?_
      by_cases z : c ∈ S
      · have : (m * (u0⁻¹ * u)).val c b = (u⁻¹ * u0 * (u0⁻¹ * u)).val c b := by
          rw [Units.val_mul, Units.val_mul (u⁻¹ * u0), mul_apply, mul_apply]; simp only [em, of_apply, if_pos z]
        rw [this, norm_mul, show u⁻¹ * u0 * (u0⁻¹ * u) = 1 by group]
        exact mul_le_one₀ ((mem_integralGLSubgroup.1 nm.2).2 a c) (norm_nonneg _) (IsIntegralMatrix₃.one c b)
      · have := col_id (g := 1) (h := m) (b := c) (fun a => by
          rw [em, of_apply, col_id fun a => (c1 c z a).symm, ite_self]; rfl) a
        rw [mul_one] at this
        rw [this, one_apply_ne (by rintro rfl; exact z x)]; simp
    · have := ((mem_integralGLSubgroup.1 n0.2).2.mul i1) a b
      rw [mul_assoc, ← tμ_neg, t_mul, mul_assoc, Units.val_mul]
      simpa [ind, x] using this
  · rw [mul_t, ← tμ_neg, t_mul, col_id (c1 b y)]
    by_cases z : a = b
    · subst z; simp [ind, y]
    · simp [one_apply_ne z]
end LocalHarmonicAnalysis.Sph
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Sph
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def IntegralCosetSubset (t : GL (Fin n) (Fv F v)) (μ : Fin n → ℤ) (p : GL (Fin n) (Fv F v) → Prop) : Set (IntegralGLSubgroup v (Fin n)) :=
  {k | ∃ u ∈ SphericalWhittakerSubgroup n v, ∃ k' ∈ IntegralGLSubgroup v (Fin n), k * t = u * tμ n v μ * k' ∧ p u}
variable {t : GL (Fin n) (Fv F v)} {μ : Fin n → ℤ} {a b : Fin n}
theorem isOpen_XS (p) : IsOpen (IntegralCosetSubset t μ p) := isOpen_iff_mem_nhds.2 fun k ⟨u, hu, k', hk', e, h⟩ => by
  have c : Continuous fun x : IntegralGLSubgroup v (Fin n) => t⁻¹ * k.1⁻¹ * x.1 * t :=
    (continuous_const.mul continuous_subtype_val).mul continuous_const
  refine mem_of_superset ((integralGLSubgroup_open.preimage c).mem_nhds ?_) fun x hx => ?_
  · show t⁻¹ * k.1⁻¹ * k.1 * t ∈ IntegralGLSubgroup v (Fin n)
    rw [inv_mul_cancel_right, inv_mul_cancel]; exact one_mem _
  · have hx : t⁻¹ * k.1⁻¹ * x.1 * t ∈ IntegralGLSubgroup v (Fin n) := hx
    exact ⟨u, hu, _, mul_mem hk' hx, by rw [← mul_assoc, ← e]; group, h⟩
theorem adj_mul {u u' : GL (Fin n) (Fv F v)} (h : UniT u) (h' : UniT u') (e : (b : ℕ) = a + 1) :
    (u * u').val a b = u.val a b + u'.val a b := by
  have ne : a ≠ b := by rintro rfl; omega
  rw [Units.val_mul, mul_apply, ← add_sum_erase _ _ (mem_univ b), ← add_sum_erase _ _ (mem_erase.2 ⟨ne, mem_univ a⟩),
    h a a le_rfl, h' b b le_rfl, sum_eq_zero fun c hc => ?_]
  · simp
  simp only [mem_erase, ne_eq, Fin.ext_iff] at hc
  rcases lt_or_ge (c : ℕ) a with l | l
  · rw [h a c (le_of_lt l), one_apply_ne (by rintro rfl; omega), zero_mul]
  · rw [h' c b (show (b : ℕ) ≤ c by omega), one_apply_ne (by rintro rfl; omega), mul_zero]
theorem tv_mem_NO (h : a < b) {c : Fv F v} (hc : ‖c‖ ≤ 1) : tv h.ne c ∈ SphericalWhittakerSubgroup n v := mem_sphericalWhittakerSubgroup (unitriangular_transvection h c) fun i j => by
  rw [transvectionGL_val_apply]; split_ifs with y
  · rw [← y.1, ← y.2, one_apply_ne h.ne, zero_add]; exact hc
  · simpa using IsIntegralMatrix₃.one i j
theorem tv_mul_torus_eq_torus_mul_tv (h : a ≠ b) (c : Fv F v) (μ) :
    tv h c * tμ n v μ = tμ n v μ * tv h ((unif v ^ (μ b - μ a)).val * c) := Units.ext (Matrix.ext fun i j => by
  rw [mul_t, t_mul, transvectionGL_val_apply, transvectionGL_val_apply, add_mul, mul_add]
  congr 1
  · by_cases z : i = j
    · subst z; simp
    · simp [one_apply_ne z]
  · split_ifs with y
    · rw [← y.1, ← y.2, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; simp [mul_comm]
    · simp)
theorem tv_val_apply_self (h : a ≠ b) (c : Fv F v) : (tv h c).val a b = c := by simp [transvectionGL_val_apply, one_apply_ne h]
theorem local_transvection_inv (h : a ≠ b) (c : Fv F v) : (tv h c)⁻¹ = tv h (-c) := Units.ext rfl
theorem swap_step (e : (b : ℕ) = a + 1) {g u k' : GL (Fin n) (Fv F v)} (hu : u ∈ SphericalWhittakerSubgroup n v) (hk : k' ∈ IntegralGLSubgroup v (Fin n))
    (h : g = u * tμ n v μ * k') (c : ‖(unif v ^ (μ b - μ a)).val * u.val a b‖ ≤ 1) :
    ∃ u1 ∈ SphericalWhittakerSubgroup n v, ∃ k1 ∈ IntegralGLSubgroup v (Fin n), (permGL _ (Equiv.swap a b))⁻¹ * g = u1 * tμ n v (μ ∘ Equiv.swap a b) * k1 ∧
      u1.val a b = 0 := by
  have ab : a < b := by show (a : ℕ) < b; omega
  have m0 := mul_mem hu (inv_mem (tv_mem_NO ab ((mem_integralGLSubgroup.1 hu.2).1 a b)))
  have z : (u * (tv ab.ne (u.val a b))⁻¹).val a b = 0 := by
    rw [local_transvection_inv, adj_mul hu.1 (unitriangular_transvection ab _) e, tv_val_apply_self, add_neg_cancel]
  have w := permGL_mem (v := v) (Equiv.swap a b)
  refine ⟨(permGL _ (Equiv.swap a b))⁻¹ * (u * (tv ab.ne (u.val a b))⁻¹) * permGL _ (Equiv.swap a b),
    Subgroup.mem_inf.2 ⟨fun i j l => ?_, mul_mem (mul_mem (inv_mem w) (show _ ∈ IntegralGLSubgroup v _ from m0.2)) w⟩, _, mul_mem (mul_mem (inv_mem w) (show _ ∈ IntegralGLSubgroup v _ from (tv_mem_NO ab c).2)) hk, ?_, ?_⟩
  · rw [mul_permGL, permGL_inv_mul]
    by_cases y : i = b ∧ j = a
    · rw [y.1, y.2, Equiv.swap_apply_left, Equiv.swap_apply_right, z, one_apply_ne ab.ne']
    · rw [m0.1 _ _ (by
        simp only [Equiv.swap_apply_def, Fin.le_def, Fin.ext_iff] at *
        split_ifs <;> omega)]
      simp [one_apply]
  · have := tv_mul_torus_eq_torus_mul_tv ab.ne (u.val a b) μ
    rw [← tμ_perm, h, show u * tμ n v μ = u * (tv ab.ne (u.val a b))⁻¹ * (tv ab.ne (u.val a b) * tμ n v μ) by group,
      this]; group
  · rw [mul_permGL, permGL_inv_mul, Equiv.swap_apply_left, Equiv.swap_apply_right, m0.1 _ _ ab.le, one_apply_ne ab.ne']
def mS' (t : GL (Fin n) (Fv F v)) (μ : Fin n → ℤ) : ℝ := (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).real (IntegralCosetSubset t μ fun _ => True)
theorem satakeCoeff_swap (e : (b : ℕ) = a + 1) (h : μ a = μ b + 1) : mS' t μ = qv v * mS' t (μ ∘ Equiv.swap a b) := by
  have ab : a < b := by show (a : ℕ) < b; omega
  obtain ⟨R, hc, h1, h2, h3⟩ := exists_reps v
  have w := permGL_mem (v := v) (Equiv.swap a b)
  have ww : (permGL (Fv F v) (Equiv.swap a b))⁻¹ * (permGL (Fv F v) (Equiv.swap a b))⁻¹ = 1 :=
    Units.ext (Matrix.ext fun i j => by rw [permGL_inv_mul, ← mul_one (_⁻¹), permGL_inv_mul]; simp)
  have e1 : IntegralCosetSubset t μ (fun _ => True) = ⋃ r ∈ R, IntegralCosetSubset t μ fun u => ‖u.val a b - r‖ < 1 := Set.ext fun k => by
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨u, hu, k', x, y, _⟩ => let ⟨r, p, q⟩ := h3 _ ((mem_integralGLSubgroup.1 hu.2).1 a b); ⟨r, p, u, hu, k', x, y, q⟩,
      fun ⟨_, _, u, hu, k', x, y, _⟩ => ⟨u, hu, k', x, y, trivial⟩⟩
  have e2 : ∀ r (hr : r ∈ R), IntegralCosetSubset t μ (fun u => ‖u.val a b - r‖ < 1) =
      ((⟨_, mul_mem (inv_mem w) (inv_mem (tv_mem_NO ab (h1 r hr)).2)⟩ : IntegralGLSubgroup v (Fin n)) * ·) ⁻¹'
        IntegralCosetSubset t (μ ∘ Equiv.swap a b) fun _ => True := fun r hr => Set.ext fun k => by
    constructor
    · rintro ⟨u, hu, k', x, y, p⟩
      obtain ⟨u1, a1, k1, a2, a3, -⟩ := swap_step (μ := μ) e (mul_mem (inv_mem (tv_mem_NO ab (h1 r hr))) hu) x rfl (by
        rw [local_transvection_inv, adj_mul (unitriangular_transvection ab _) hu.1 e, tv_val_apply_self, neg_add_eq_sub, norm_mul, norm_unif_zpow, h]
        simpa using (mul_le_mul_of_nonneg_left ((norm_lt_one_iff _).1 p) (residueCard_pos₃ v).le).trans_eq
          (mul_inv_cancel₀ (residueCard_ne_zero₄ v)))
      exact ⟨u1, a1, k1, a2, by rw [← a3]; simp [mul_assoc, y], trivial⟩
    · rintro ⟨u, hu, k', x, y, -⟩
      obtain ⟨u1, a1, k1, a2, a3, a4⟩ := swap_step e hu x y (by
        rw [norm_mul]
        exact mul_le_one₀ (nu_le.2 (by simp [h])) (norm_nonneg _) ((mem_integralGLSubgroup.1 hu.2).1 a b))
      refine ⟨_, mul_mem (tv_mem_NO ab (h1 r hr)) a1, k1, a2, ?_, by
        beta_reduce; rw [adj_mul (unitriangular_transvection ab _) a1.1 e, tv_val_apply_self, a4]; simp⟩
      rw [show (μ ∘ Equiv.swap a b) ∘ Equiv.swap a b = μ from funext fun i => by simp] at a3
      simp only [Subgroup.coe_mul, ← mul_assoc, ww, one_mul] at a3
      rw [mul_assoc, mul_assoc, ← mul_assoc u1, ← a3]; group
  rw [mS', mS', e1, measureReal_biUnion_finset (fun r hr r' hr' ne => Set.disjoint_left.2 ?_)
    (fun r _ => (isOpen_XS _).measurableSet), sum_congr rfl (g := fun _ => (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).real
      (IntegralCosetSubset t (μ ∘ Equiv.swap a b) fun _ => True)) fun r hr => by rw [e2 r hr, Measure.real, measure_preimage_mul]; rfl,
    sum_const, nsmul_eq_mul, hc]
  rintro k ⟨u, hu, k', x, y, p⟩ ⟨u', hu', k'', x', y', p'⟩
  have : (tμ n v μ)⁻¹ * (u'⁻¹ * u) * tμ n v μ = k'' * k'⁻¹ := by
    rw [show (tμ n v μ)⁻¹ * (u'⁻¹ * u) * tμ n v μ = (tμ n v μ)⁻¹ * u'⁻¹ * (u * tμ n v μ * k') * k'⁻¹ by group,
      ← y, y']; group
  have i := (mem_integralGLSubgroup.1 (mul_mem x' (inv_mem x))).1 a b
  have j := adj_mul (UniT.inv hu'.1) hu'.1 e
  rw [inv_mul_cancel, Units.val_one, one_apply_ne ab.ne, eq_comm, add_eq_zero_iff_eq_neg] at j
  rw [← this, mul_t, ← tμ_neg, t_mul, adj_mul (UniT.inv hu'.1) hu.1 e, j, mul_right_comm, ← Units.val_mul,
    ← _root_.zpow_add, norm_mul, norm_unif_zpow, Pi.neg_apply, h] at i
  have i' : ‖-u'.val a b + u.val a b‖ < 1 := (norm_lt_one_iff _).2 (by
    rw [← one_div, le_div_iff₀' (residueCard_pos₃ v)]; simpa using i)
  refine ne (h2 r hr r' hr' ?_)
  rw [norm_sub_rev] at p
  have := norm_add_lt_of_lt_local (norm_add_lt_of_lt_local p i') p'
  rwa [show r - u.val a b + (-u'.val a b + u.val a b) + (u'.val a b - r') = r - r' by ring] at this
theorem δnh_add (μ ν : Fin n → ℤ) : δnh v (μ + ν) = δnh v μ * δnh v ν := by
  simp [δnh, ← prod_mul_distrib, ← Real.rpow_add (residueCard_pos₃ v), mul_add]
theorem δnh_pos (μ : Fin n → ℤ) : 0 < δnh v μ := prod_pos fun _ _ => Real.rpow_pos_of_pos (residueCard_pos₃ v) _
theorem δnh_zero : δnh v (0 : Fin n → ℤ) = 1 := by simp [δnh]
theorem δnh_single (i : Fin n) (k : ℤ) : δnh v (Pi.single i k) = qv v ^ (-(((n : ℝ) - 1) / 2 - i) * k) := by
  rw [δnh, prod_eq_single i (fun j _ h => by simp [h]) (by simp)]; simp
theorem δnh_swap (e : (b : ℕ) = a + 1) (h : μ a = μ b + 1) : δnh v (μ ∘ Equiv.swap a b) = qv v * δnh v μ := by
  have ne : a ≠ b := by rintro rfl; omega
  rw [show μ ∘ Equiv.swap a b = Pi.single b 1 + Pi.single a (-1) + μ from funext fun i => by
      by_cases x : i = a
      · simp [x, ne, h]
      · by_cases y : i = b
        · simp [y, ne.symm, h, add_comm]
        · simp [x, y, Equiv.swap_apply_of_ne_of_ne],
    δnh_add, δnh_add, δnh_single, δnh_single, ← Real.rpow_add (residueCard_pos₃ v), e]
  push_cast; ring_nf; simp [mul_comm]
theorem satakeCoeff_perm_of_minuscule (σ : Equiv.Perm (Fin n)) : ∀ μ : Fin n → ℤ, (∀ i, μ i = 0 ∨ μ i = 1) →
    mS' t (μ ∘ σ) * δnh v (μ ∘ σ) = mS' t μ * δnh v μ := by
  rcases n with _ | n
  · intro μ _; rw [Subsingleton.elim (μ ∘ σ) μ]
  have : σ ∈ Submonoid.closure _ := Equiv.Perm.mclosure_swap_castSucc_succ n ▸ Submonoid.mem_top σ
  induction this using Submonoid.closure_induction with
  | one => intro μ _; rfl
  | mul x y _ _ p q => intro μ h; exact (q (μ ∘ x) fun i => h _).trans (p μ h)
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro μ h
    have k : ∀ μ : Fin (n + 1) → ℤ, μ i.castSucc = μ i.succ + 1 → mS' t (μ ∘ Equiv.swap i.castSucc i.succ) *
        δnh v (μ ∘ Equiv.swap i.castSucc i.succ) = mS' t μ * δnh v μ := fun μ e => by
      rw [satakeCoeff_swap (μ := μ) (by simp) e, δnh_swap (by simp) e]; ring
    by_cases e : μ i.castSucc = μ i.succ
    · rw [show μ ∘ Equiv.swap i.castSucc i.succ = μ from funext fun j => by
        simp only [Function.comp, Equiv.swap_apply_def]; split_ifs <;> simp_all]
    by_cases e' : μ i.castSucc = μ i.succ + 1
    · exact k μ e'
    · have := k (μ ∘ Equiv.swap i.castSucc i.succ) (by
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]
        have := h i.castSucc; have := h i.succ; omega)
      rw [← this, show (μ ∘ Equiv.swap i.castSucc i.succ) ∘ Equiv.swap i.castSucc i.succ = μ from
        funext fun i => by simp]
theorem hecke (T : Finset (Fin n)) : ∃ C : ℝ, 0 < C ∧ ∀ φ : GL (Fin n) (Fv F v) → ℂ,
    (∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, φ (g * k) = φ g) → (∀ u ∈ SphericalWhittakerSubgroup n v, ∀ S, φ (u * tμ n v (ind S)) = φ (tμ n v (ind S))) →
    ∫ k : IntegralGLSubgroup v (Fin n), φ (k * tμ n v (ind T)) ∂normalizedHaar _ Set.univ =
      C * ∑ S ∈ powersetCard T.card univ, ((δnh v (ind S))⁻¹ : ℝ) * φ (tμ n v (ind S)) := by
  refine ⟨mS' (tμ n v (ind T)) (ind T) * δnh v (ind T), mul_pos (ENNReal.toReal_pos
    ((isOpen_XS _).measure_ne_zero _ ⟨1, 1, one_mem _, 1, one_mem _, by simp, trivial⟩) (measure_ne_top _ _))
    (δnh_pos _), fun φ h1 h2 => ?_⟩
  rw [show (fun k : IntegralGLSubgroup v (Fin n) => φ (k * tμ n v (ind T))) = fun k => ∑ S ∈ powersetCard T.card univ,
      (IntegralCosetSubset (tμ n v (ind T)) (ind S) fun _ => True).indicator (fun _ => φ (tμ n v (ind S))) k from funext fun k => by
    obtain ⟨S, a, u, hu, k', hk', e⟩ := cover T k.2
    rw [sum_eq_single S (fun S' _ ne => Set.indicator_of_notMem (fun (h : k ∈ IntegralCosetSubset _ (ind S') _) => let ⟨u', x, k'', y, z, _⟩ := h; ne (ind_inj
      (iwasawa_unique x.1 hu.1 y hk' (z.symm.trans e)))) _) (fun x => (x (by simp [a])).elim),
      Set.indicator_of_mem (show k ∈ IntegralCosetSubset (tμ n v (ind T)) (ind S) (fun _ => True) from ⟨u, hu, k', hk', e, trivial⟩), e, h1 _ hk', h2 _ hu],
    integral_finsetSum _ fun S _ => (integrable_const _).indicator (isOpen_XS _).measurableSet, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S T (by simpa using hS)
  have := satakeCoeff_perm_of_minuscule (t := tμ n v (ind T)) σ (ind T) fun i => by simp only [ind]; split_ifs <;> simp
  rw [show ind T ∘ σ = ind S from funext fun i => by simp [ind, ← hσ]] at this
  rw [integral_indicator_const _ (isOpen_XS _).measurableSet, ← this, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel_right₀ (δnh_pos _).ne']
  simp [mS']
end LocalHarmonicAnalysis.Sph
end
end
