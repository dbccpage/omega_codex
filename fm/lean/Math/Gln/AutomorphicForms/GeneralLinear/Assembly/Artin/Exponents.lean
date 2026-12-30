import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.InfinitePlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground 

theorem ex_add_l (z z' ζ : ℂ) : ex (z + z') ζ = ex z ζ * ex z' ζ := by
  rw [ex, ex, ex, ← exp_add]; congr 1; simp only [add_re, add_im]; push_cast; ring
theorem ex_add_r (z ζ ζ' : ℂ) : ex z (ζ + ζ') = ex z ζ * ex z ζ' := by
  rw [ex, ex, ex, ← exp_add]; congr 1; simp only [add_re, add_im]; push_cast; ring
theorem ex_neg (z ζ : ℂ) : ex z (-ζ) = (ex z ζ)⁻¹ := by
  rw [ex, ex, ← exp_neg]; congr 1; simp only [neg_re, neg_im]; push_cast; ring
theorem ex_cont (z : ℂ) : Continuous (ex z) := by
  unfold ex; fun_prop

theorem ex_inj : Function.Injective ex := fun z z' h => by
  by_contra ne
  have n0 : normSq (z - z') ≠ 0 := by rwa [Ne, normSq_eq_zero, sub_eq_zero]
  have h1 : ∀ ζ, ex (z - z') ζ = 1 := fun ζ => by
    have := ex_add_l (z - z') z' ζ
    rw [sub_add_cancel, h] at this
    exact (mul_eq_right₀ (exp_ne_zero _)).1 this.symm
  generalize z - z' = y at n0 h1
  have := h1 ⟨-(Real.pi / (2 * normSq y)) * y.im, Real.pi / (2 * normSq y) * y.re⟩
  have e : (2 * (y.re * (Real.pi / (2 * normSq y) * y.re) - y.im * (-(Real.pi / (2 * normSq y)) * y.im)) : ℝ) = Real.pi := by
    have : y.re * y.re + y.im * y.im = normSq y := (normSq_apply y).symm
    field_simp
    linear_combination this
  rw [ex, ← ofReal_mul, ← ofReal_mul, ← ofReal_sub, ← ofReal_ofNat, ← ofReal_mul, e, exp_pi_mul_I] at this
  norm_num at this

theorem ex_chars (a b : Multiset (ℂ → ℂ)) (h : ∀ χ ∈ a + b, χ 0 = 1 ∧ ∀ ζ ζ', χ (ζ + ζ') = χ ζ * χ ζ') (e : a.sum = b.sum) : a = b := by
  let φ : (a + b).toFinset → Multiplicative ℂ →* ℂ := fun χ => ⟨⟨χ.1, (h χ (Multiset.mem_toFinset.1 χ.2)).1⟩, (h χ (Multiset.mem_toFinset.1 χ.2)).2⟩
  have li : LinearIndependent ℂ fun χ : (a + b).toFinset => (χ.1 : ℂ → ℂ) :=
    (linearIndependent_monoidHom (Multiplicative ℂ) ℂ).comp φ fun x y hxy => Subtype.ext (congrArg DFunLike.coe hxy)
  rw [Finset.sum_multiset_count_of_subset a (a + b).toFinset (by simp), Finset.sum_multiset_count_of_subset b (a + b).toFinset (by simp)] at e
  have := Fintype.linearIndependent_iff.1 li (fun χ => (a.count χ.1 : ℂ) - b.count χ.1) (by
    rw [Finset.sum_coe_sort (a + b).toFinset fun χ => ((a.count χ : ℂ) - b.count χ) • χ]
    simp only [sub_smul, Finset.sum_sub_distrib, Nat.cast_smul_eq_nsmul, e, sub_self])
  refine Multiset.ext.2 fun χ => ?_
  by_cases m : χ ∈ a + b
  · exact_mod_cast sub_eq_zero.1 (this ⟨χ, Multiset.mem_toFinset.2 m⟩)
  · rw [Multiset.mem_add, not_or] at m
    rw [Multiset.count_eq_zero.2 m.1, Multiset.count_eq_zero.2 m.2]

theorem ex_dense {z z' : ℂ} (ne : z ≠ z') : Dense {ζ | ex z ζ = ex z' ζ}ᶜ := by
  let A : AddSubgroup ℂ := ⟨⟨⟨{ζ | ex z ζ = ex z' ζ}, fun {a b} (h : _ = _) (k : _ = _) => show _ = _ by rw [ex_add_r, ex_add_r, h, k]⟩, by simp [ex]⟩,
    fun {a} (h : _ = _) => show _ = _ by rw [ex_neg, ex_neg, h]⟩
  refine interior_eq_empty_iff_dense_compl.1 (Set.eq_empty_of_forall_notMem fun x hx => ne (ex_inj (funext fun ζ => ?_)))
  have o := A.isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx)
  have u := IsClopen.eq_univ ⟨A.isClosed_of_isOpen o, o⟩ ⟨0, A.zero_mem⟩
  exact (u ▸ Set.mem_univ ζ : ζ ∈ (A : Set ℂ))

theorem s_ex : St_ex where
  cont := ex_cont
  norm z ζ := by rw [ex, ← ofReal_mul, ← ofReal_mul, ← ofReal_sub, ← ofReal_ofNat, ← ofReal_mul, norm_exp_ofReal_mul_I]
  add_l := ex_add_l
  add_r := ex_add_r
  pow z ζ j := by
    rw [ex, ex, ← exp_nat_mul]; congr 1
    simp only [mul_re, mul_im, natCast_re, natCast_im]; push_cast; ring
  inj := ex_inj
  chars := ex_chars
  auxiliaryMapInjective l l' h := Multiset.map_injective ex_inj (ex_chars _ _ (fun χ m => by
      rw [← Multiset.map_add, Multiset.mem_map] at m
      obtain ⟨z, -, rfl⟩ := m
      exact ⟨by simp [ex], ex_add_r z⟩) (funext fun ζ => by
      simpa only [Pi.multiset_sum_apply, Multiset.map_map, Function.comp_def, tx] using congrFun h ζ))
  dense X _ σ hσ := (dense_iInter_of_isOpen (f := fun p : {p : X × X // p.1 ≠ p.2} => {ζ | ex (σ p.1.1) ζ = ex (σ p.1.2) ζ}ᶜ)
    (fun _ => (isClosed_eq (ex_cont _) (ex_cont _)).isOpen_compl) fun p => ex_dense (hσ.ne p.2)).mono
      fun _ h a b e => by
        by_contra ne
        exact Set.mem_iInter.1 h ⟨(a, b), ne⟩ e
  w_add F ζ ζ' := by rw [Frame.w, Frame.w, Frame.w, ← map_mul, ← map_mul]; congr 2; exact Units.ext (exp_add _ _)
  w_pow F ζ j := by rw [Frame.w, Frame.w, ← map_pow, ← map_pow]; congr 2; exact Units.ext (exp_nat_mul _ _)
  w_cont F := F.ι.continuous.comp (toWeil.continuous.comp (Units.continuous_iff.2 ⟨continuous_exp, continuous_exp.inv₀ exp_ne_zero⟩))

end GeneralLinearForms.LanglandsGroupStatements
