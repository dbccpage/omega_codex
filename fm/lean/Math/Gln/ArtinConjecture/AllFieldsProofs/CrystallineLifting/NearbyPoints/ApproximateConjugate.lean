import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.NearbyPoints.DilationPoints
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NearConjugatePoint
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal Filter Topology Polynomial
variable {p : ℕ} [Fact p.Prime] {E : PField p}

theorem exists_scale (X : Dom E) (θ : X) (Q : Polynomial E) :
    ∃ (n : ℕ) (b : X), ∀ y : X.Pt, y.f b = (p : PadicAlgCl p) ^ n * aeval (y.f θ) Q := by
  induction Q using Polynomial.induction_on' with
  | add Q Q' h h' =>
    obtain ⟨n, b, h⟩ := h; obtain ⟨n', b', h'⟩ := h'
    refine ⟨n + n', (p : X) ^ n' * b + (p : X) ^ n * b', fun y => ?_⟩
    simp only [map_add, map_mul, map_pow, map_natCast, h y, h' y]; ring
  | monomial d c =>
    have : Tendsto (fun n : ℕ => ‖(p : PadicAlgCl p)‖ ^ n * ‖(c : PadicAlgCl p)‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) DomainFamilyAlgebra.norm_p).mul_const ‖(c : PadicAlgCl p)‖
    obtain ⟨n, hn⟩ := (this.eventually (eventually_le_nhds zero_lt_one)).exists
    let c' : IntegerSubring₂ E := ⟨(p : PadicAlgCl p) ^ n * c, mul_mem (pow_mem (natCast_mem _ _) _) c.2, by simpa using hn⟩
    refine ⟨n, algebraMap (IntegerSubring₂ E) X c' * θ ^ d, fun y => ?_⟩
    rw [map_mul, map_pow, y.lin, aeval_monomial]
    show (p : PadicAlgCl p) ^ n * (c : PadicAlgCl p) * y.f θ ^ d = (p : PadicAlgCl p) ^ n * ((c : PadicAlgCl p) * y.f θ ^ d)
    ring

theorem exists_basis (X : Dom E) (x₀ : X.Pt) : ∃ (m : ℕ) (e : Fin m → X),
    ∀ a, ∃ c : Fin m → IntegerSubring₂ E, x₀.f a = x₀.f (∑ i, algebraMap (IntegerSubring₂ E) X (c i) * e i) := by
  have := X.fd
  obtain ⟨E', le, fd, h⟩ := x₀.finite
  let ι : IntegerSubring₂ E →+* IntegerSubring₂ E' := (IntegerSubring₂ E).subtype.codRestrict (IntegerSubring₂ E') fun a => ⟨le a.2.1, a.2.2⟩
  let _ := ι.toAlgebra
  have : Module.Finite (IntegerSubring₂ E) (IntegerSubring₂ E') :=
    RingHom.finite_algebraMap.1 (RingHom.Finite.of_comp_finite (f := DomainFamilyAlgebra.zp E) (g := ι)
      ((show ι.comp (DomainFamilyAlgebra.zp E) = DomainFamilyAlgebra.zp E' from RingHom.ext fun _ => rfl) ▸ DomainFamilyAlgebra.finite_padicInt_integers E'))
  let φ : X →ₗ[IntegerSubring₂ E] IntegerSubring₂ E' :=
    { toFun := fun a => ⟨x₀.f a, h a, x₀.le a⟩
      map_add' := fun a b => Subtype.ext (map_add x₀.f a b)
      map_smul' := fun c a => Subtype.ext (by
        show x₀.f (c • a) = (c : PadicAlgCl p) * x₀.f a
        rw [Algebra.smul_def, map_mul, x₀.lin]) }
  obtain ⟨m, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (LinearMap.range φ))
  choose e he using fun i => show v i ∈ LinearMap.range φ from hv ▸ Submodule.subset_span ⟨i, rfl⟩
  refine ⟨m, e, fun a => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (IntegerSubring₂ E)).1 (show φ a ∈ Submodule.span _ (Set.range v) from hv ▸ ⟨a, rfl⟩)
  refine ⟨c, congrArg Subtype.val (show φ a = φ (∑ i, algebraMap (IntegerSubring₂ E) X (c i) * e i) from ?_)⟩
  simp [← hc, ← Algebra.smul_def, he]

theorem exists_primitive (X : Dom E) (x₀ : X.Pt) {m : ℕ} (e : Fin m → X) :
    ∃ (θ : X) (P : Fin m → Polynomial E), ∀ i, aeval (x₀.f θ) (P i) = x₀.f (e i) := by
  have := X.fd
  have int (x : PadicAlgCl p) : IsIntegral E x := (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x).tower_top
  let s : Set (PadicAlgCl p) := Set.range fun i => x₀.f (e i)
  let K := IntermediateField.adjoin E s
  have : FiniteDimensional E K := IntermediateField.finiteDimensional_adjoin fun x _ => int x
  obtain ⟨z, hz⟩ := Field.exists_primitive_element E K
  have zK : (z : PadicAlgCl p) ∈ Algebra.adjoin E s := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun x _ => (int x).isAlgebraic)]
    exact z.2
  obtain ⟨n, θ, hθ⟩ : ∃ (n : ℕ) (b : X), x₀.f b = (p : PadicAlgCl p) ^ n * z := by
    generalize (z : PadicAlgCl p) = w at zK ⊢
    induction zK using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨0, e i, by simp⟩
    | algebraMap c =>
      obtain ⟨n, b, h⟩ := exists_scale X 0 (Polynomial.C c)
      exact ⟨n, b, by simpa using h x₀⟩
    | add x y _ _ h h' =>
      obtain ⟨n, b, h⟩ := h; obtain ⟨n', b', h'⟩ := h'
      exact ⟨n + n', (p : X) ^ n' * b + (p : X) ^ n * b', by simp only [map_add, map_mul, map_pow, map_natCast, h, h']; ring⟩
    | mul x y _ _ h h' =>
      obtain ⟨n, b, h⟩ := h; obtain ⟨n', b', h'⟩ := h'
      exact ⟨n + n', b * b', by simp only [map_mul, h, h']; ring⟩
  have top : IntermediateField.adjoin E {(z : PadicAlgCl p)} = K := by
    rw [← IntermediateField.lift_adjoin_simple, hz, IntermediateField.lift_top]
  have mem (i) : x₀.f (e i) ∈ Algebra.adjoin E {x₀.f θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (int _).isAlgebraic]
    have : IntermediateField.adjoin E {(z : PadicAlgCl p)} ≤ IntermediateField.adjoin E {x₀.f θ} := by
      rw [IntermediateField.adjoin_simple_le_iff, show (z : PadicAlgCl p) = ((p : PadicAlgCl p) ^ n)⁻¹ * x₀.f θ by rw [hθ, inv_mul_cancel_left₀ (pow_p_ne n)]]
      exact mul_mem (inv_mem (pow_mem (natCast_mem _ _) _)) (IntermediateField.mem_adjoin_simple_self E _)
    exact this (top.ge (IntermediateField.subset_adjoin E s ⟨i, rfl⟩))
  choose P hP using fun i => (AlgHom.mem_range _).1 (Algebra.adjoin_singleton_eq_range_aeval E (x₀.f θ) ▸ mem i)
  exact ⟨θ, P, hP⟩

theorem exists_conj (X : Dom E) (x₀ : X.Pt) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ M : ℕ, ∀ y : X.Pt, (∀ h, x₀.f h = 0 → ‖y.f h‖ ≤ ‖(p : PadicAlgCl p)‖ ^ M) →
      ∃ σ : PadicAlgCl p ≃ₐ[E] PadicAlgCl p, ∀ a, ‖σ (y.f a) - x₀.f a‖ < ε := by
  have := X.fd
  obtain ⟨m, e, he⟩ := exists_basis X x₀
  obtain ⟨θ, P, hP⟩ := exists_primitive X x₀ e
  set θ₀ := x₀.f θ with hθ₀
  have int : IsIntegral E θ₀ := (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) θ₀).tower_top
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > (0 : ℝ), ∀ w, ‖w - θ₀‖ < δ → ∀ i, ‖aeval w (P i) - x₀.f (e i)‖ < ε := by
    have : ∀ᶠ w in 𝓝 θ₀, ∀ i, ‖aeval w (P i) - x₀.f (e i)‖ < ε := eventually_all.2 fun i => by
      have c : Continuous fun w : PadicAlgCl p => aeval w (P i) := by
        simp only [aeval_def, ← eval_map]; exact Polynomial.continuous _
      simpa [dist_eq_norm, hP i] using (Metric.tendsto_nhds.1 (c.tendsto θ₀) ε ε0)
    obtain ⟨δ, δ0, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨δ, δ0, fun w hw => h (by rwa [dist_eq_norm])⟩
  obtain ⟨n₀, b₀, hb₀⟩ := exists_scale X θ (minpoly E θ₀)
  choose n b hb using fun i => exists_scale X θ (P i)
  let q := ‖(p : PadicAlgCl p)‖
  have q0 : 0 < q := norm_pos_iff.2 (NeZero.ne _)
  have t : Tendsto (fun M : ℕ => q ^ M) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one q0.le DomainFamilyAlgebra.norm_p
  have ev (η : ℝ) (h : 0 < η) : ∀ᶠ M : ℕ in atTop, q ^ M < η := t.eventually (eventually_lt_nhds h)
  obtain ⟨M, h₀, hi, hε⟩ := ((ev (q ^ n₀ * δ ^ (minpoly E θ₀).natDegree) (by positivity)).and
    ((eventually_all.2 fun i => ev (q ^ n i * ε) (by positivity)).and (ev ε ε0))).exists
  refine ⟨M, fun y hy => ?_⟩
  have small : ‖aeval (y.f θ) (minpoly E θ₀)‖ < δ ^ (minpoly E θ₀).natDegree := by
    have := (hy b₀ (by rw [hb₀, ← hθ₀, minpoly.aeval, mul_zero])).trans_lt h₀
    rw [hb₀, norm_mul, norm_pow] at this
    exact lt_of_mul_lt_mul_left this (by positivity)
  obtain ⟨r, hr, near⟩ : ∃ r, aeval r (minpoly E θ₀) = 0 ∧ ‖y.f θ - r‖ < δ := by
    by_contra! H
    have sp := IsAlgClosed.splits ((minpoly E θ₀).map (algebraMap E (PadicAlgCl p)))
    rw [← eval_map_algebraMap, sp.eval_eq_prod_roots_of_monic ((minpoly.monic int).map _)] at small
    let N : PadicAlgCl p →* ℝ := ⟨⟨norm, norm_one⟩, norm_mul⟩
    change N _ < _ at small
    rw [map_multiset_prod] at small
    rw [← Polynomial.natDegree_map (algebraMap E (PadicAlgCl p)), sp.natDegree_eq_card_roots] at small
    refine small.not_ge ?_
    have : ∀ r ∈ ((minpoly E θ₀).map (algebraMap E (PadicAlgCl p))).roots, δ ≤ ‖y.f θ - r‖ := fun r hr =>
      H r (by rw [← eval_map_algebraMap]; exact (mem_roots'.1 hr).2)
    rw [Multiset.map_map]
    calc δ ^ _ = (Multiset.map (fun _ => δ) _).prod := by rw [Multiset.map_const', Multiset.prod_replicate]
      _ ≤ _ := Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => δ0.le) (fun r hr => this r hr)
  obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root' (int.isAlgebraic) hr
  obtain ⟨σ, hσ⟩ : ∃ σ : PadicAlgCl p ≃ₐ[E] PadicAlgCl p, σ r = θ₀ := ⟨τ.symm, by rw [← hτ, AlgEquiv.symm_apply_apply]⟩
  have iso (x) : ‖σ x‖ = ‖x‖ := (spectralNorm_eq_of_equiv (σ.restrictScalars ℚ_[p]) x).symm
  have hθ : ‖σ (y.f θ) - θ₀‖ < δ := by rw [← hσ, ← map_sub, iso]; exact near
  have hk (i) : ‖σ (y.f (e i)) - x₀.f (e i)‖ < ε := by
    have h1 := hy (b i - (p : X) ^ n i * e i) (by rw [map_sub, map_mul, hb, map_pow, map_natCast, ← hθ₀, hP, sub_self])
    rw [map_sub, map_mul, hb, map_pow, map_natCast, ← mul_sub, norm_mul, norm_pow] at h1
    have h2 := lt_of_mul_lt_mul_left (h1.trans_lt (hi i)) (by positivity)
    have h3 : ‖σ (aeval (y.f θ) (P i)) - x₀.f (e i)‖ < ε := by
      rw [← AlgEquiv.coe_algHom, ← Polynomial.aeval_algHom_apply]; exact hδ _ hθ i
    rw [show σ (y.f (e i)) - x₀.f (e i) = (σ (aeval (y.f θ) (P i)) - x₀.f (e i)) - σ (aeval (y.f θ) (P i) - y.f (e i)) by rw [map_sub]; ring]
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h3 (by rwa [norm_neg, iso]))
  refine ⟨σ, fun a => ?_⟩
  obtain ⟨c, hc⟩ := he a
  have h1 : ‖y.f (a - ∑ i, algebraMap (IntegerSubring₂ E) X (c i) * e i)‖ < ε := (hy _ (by rw [map_sub, hc, sub_self])).trans_lt hε
  have sl (c : IntegerSubring₂ E) : σ (c : PadicAlgCl p) = c := σ.commutes ⟨c.1, c.2.1⟩
  have split : σ (y.f a) - x₀.f a = σ (y.f (a - ∑ i, algebraMap (IntegerSubring₂ E) X (c i) * e i))
      + ∑ i, (c i : PadicAlgCl p) * (σ (y.f (e i)) - x₀.f (e i)) := by
    rw [hc]
    simp only [map_sub, map_sum, map_mul, Dom.Pt.lin, sl, mul_sub, Finset.sum_sub_distrib]
    abel
  rw [split]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [iso]) ?_)
  obtain rfl | hm := m.eq_zero_or_pos
  · simpa using ε0
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨i, -, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le Finset.univ fun i => (c i : PadicAlgCl p) * (σ (y.f (e i)) - x₀.f (e i))
    refine hle.trans_lt ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (c i).2.2).trans_lt (hk i)

end ArtinAllFieldsProofs.NearConjugatePoint
