import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.RationalLocalFactor
import Gln.GaussianModel.QuaternionForms.Complements.Places.UnitQuaternionRepresentations.InertiaInvariants

open Complex MeasureTheory Polynomial
open GaussianFoundations QuaternionForms QuaternionForms.Local.Fields QuaternionForms.Text
open scoped Classical

noncomputable section
namespace GeneralLinearForms.B
open GeneralLinearForms.Main.Top GeneralLinearForms.Local.OnePrime
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial)
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
namespace roots

theorem eigen {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {U : Submodule ℂ V} (T : U →ₗ[ℂ] U)
    (h : ∀ x, ‖(T x : V)‖ = ‖(x : V)‖) : (∀ y ∈ T.charpoly.roots, ‖y‖ = 1) ∧ ∀ k, LinearMap.trace ℂ U (T ^ k) = ps k T.charpoly.roots := by
  have u : ∀ y ∈ T.charpoly.roots, ‖y‖ = 1 := fun y hy => by
    obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly ..).2 (isRoot_of_mem_roots hy)).exists_hasEigenvector
    have e : ‖y‖ * ‖(v : V)‖ = 1 * ‖(v : V)‖ := by
      rw [← norm_smul, one_mul, ← h v, hv.apply_eq_smul]; rfl
    exact mul_right_cancel₀ (by simpa using hv.2) e
  refine ⟨u, fun k => ?_⟩
  obtain rfl | hk := k.eq_zero_or_pos
  · simp [ps, IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree]
  obtain ⟨⟨b, hb⟩, e⟩ := Factors.isometry_factor (p := 2) T h
  simpa [ps] using terms_eq Nat.prime_two hb (A := T.charpoly.roots) (B := 0) (fun y hy => (u y (by simpa using hy)).le)
    (fun s hs => by rw [← e s hs, det_eq_eul _ (by simp)]; simp [eulerFactorPolynomial]) ⟨k, hk⟩

variable {p : ℕ} [hp : Fact p.Prime]
def rt (p : ℕ) (x : ℂ × ℕ) : ℂ := x.1 * (p : ℂ) ^ (-(x.2 / 2 : ℂ))
def tr (k : ℕ) (q : Lie.S3) (A : Multiset (ℂ × ℕ)) : ℂ := (A.map fun x : ℂ × ℕ => x.1 ^ k * spinChar x.2 q).sum

theorem factor [CompactSpace (WeilGroup.inertia p)] [MeasurableSpace (WeilGroup.inertia p)] [BorelSpace (WeilGroup.inertia p)]
    (μ : Measure (WeilGroup.inertia p)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {θ : WeilGroup p} (hθ : WeilGroup.deg θ = 1) {χ : WeilGroup p × Lie.S3 → ℂ} {M : ℂ → ℂ} (h : FactorOf (WeilGroup.Basic p) χ M) :
    ∃ A B : Multiset (ℂ × ℕ), (∀ x ∈ A + B, ‖x.1‖ = 1) ∧ (∀ s : ℂ, M s = eulerFactorPolynomial (B.map (rt p)) ((p : ℂ) ^ (-s)) / eulerFactorPolynomial (A.map (rt p)) ((p : ℂ) ^ (-s))) ∧
      ∀ k q, ∫ τ : WeilGroup.inertia p, χ (θ ^ k * τ, q) ∂μ = tr k q A - tr k q B := by
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  induction h with
  | zero => exact ⟨0, 0, by simp, by simp [eulerFactorPolynomial], by simp [tr]⟩
  | add a b h h' =>
    obtain ⟨A, B, h1, h2, h3⟩ := h
    obtain ⟨A', B', k1, k2, k3⟩ := h'
    refine ⟨A + A', B + B', fun z hz => ?_, fun s => by simp only [Pi.mul_apply, h2, k2, Multiset.map_add, eul_add, div_mul_div_comm], fun k q => ?_⟩
    · rw [add_add_add_comm, Multiset.mem_add] at hz
      exact hz.elim (h1 z) (k1 z)
    · have := (Factors.class_prime a).1
      have := (Factors.class_prime b).1
      simp only [Pi.add_apply]
      rw [integral_add (Factors.integrable _ (by fun_prop)) (Factors.integrable _ (by fun_prop)), h3, k3]
      simp only [tr, Multiset.map_add, Multiset.sum_add]; ring
  | neg _ h =>
    obtain ⟨A, B, h1, h2, h3⟩ := h
    exact ⟨B, A, add_comm A B ▸ h1, fun s => by rw [Pi.inv_apply, h2, inv_div], fun k q => by rw [← neg_sub, ← h3]; exact integral_neg _⟩
  | basic h =>
    obtain @⟨V, _, _, _, π, n, η, hπ, hη⟩ := h
    let T := π.toInvariants (WeilGroup.inertia p)
    obtain ⟨u, t⟩ := eigen (T η) fun x => hπ.1 η x
    refine ⟨(T η).charpoly.roots.map (·, n), 0, by rw [add_zero]; exact Multiset.forall_mem_map_iff.2 u, fun s => ?_, fun k q => ?_⟩
    · beta_reduce
      rw [det_eq_eul _ (by simp [p0]), neg_add, cpow_add _ _ p0]
      simp [T, eulerFactorPolynomial, rt, mul_comm, mul_left_comm]
    · have w : T θ = T η := by
        have o : T (η⁻¹ * θ) = 1 := LinearMap.ext fun x => Subtype.ext (x.2 ⟨η⁻¹ * θ, mem_inertia.2 (by rw [deg_mul, deg_inv, hθ, hη]; simp)⟩)
        rw [← mul_inv_cancel_left η θ, T.map_mul, o, mul_one]
      have m := Spins.mean_trace hπ μ (j := (WeilGroup.inertia p).subtype) continuous_subtype_val (Subgroup.range_subtype _) (θ ^ k)
      rw [map_pow, w, t] at m
      dsimp only
      rw [integral_mul_const, show ∫ τ : WeilGroup.inertia p, LinearMap.trace ℂ V (π (θ ^ k * τ)) ∂μ = _ from m]
      simp [tr, Multiset.sum_map_mul_right, ps]

theorem spin (k n : ℕ) (A : Multiset (ℂ × ℕ)) :
    ∫ q, tr k q A * spinChar n q ∂haarOn ⊤ = ps k ((A.filter (·.2 = n)).map Prod.fst) ∧ Continuous (tr k · A) := by
  have c := continuous_spinChar
  induction A using Multiset.induction_on with
  | empty => simp [tr, ps, continuous_const]
  | cons x A ih =>
    obtain ⟨e, c'⟩ := ih
    have a : ∀ q, tr k q (x ::ₘ A) = x.1 ^ k * spinChar x.2 q + tr k q A := by simp [tr]
    simp only [a, add_mul, mul_assoc]
    refine ⟨?_, by fun_prop⟩
    rw [integral_add (Factors.integrable _ (by fun_prop)) (Factors.integrable _ (by fun_prop)), e, integral_const_mul]
    simp only [← ofReal_mul, integral_complex_ofReal, integral_spinChar_mul]
    split_ifs with h <;> simp [h, ps]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {σ : Representation ℂ (WeilGroup p × Lie.S3) V}

theorem mean (hσ : IsUnitaryRep σ) (θ : WeilGroup p) :
    ∃ C : Multiset ℂ, (∀ y ∈ C, ‖y‖ = 1) ∧ ∀ k, ∫ q, LinearMap.trace ℂ V (σ (θ ^ k, q)) ∂haarOn ⊤ = ps k C := by
  have : (haarOn ⊤).IsMulLeftInvariant := ⟨fun g => map_mul_left_haarOn (Subgroup.mem_top g)⟩
  obtain ⟨u, t⟩ := eigen (σ.toInvariants ((⊥ : Subgroup _).prod ⊤) (θ, 1)) fun v => hσ.1 _ v
  refine ⟨_, u, fun k => ?_⟩
  rw [← t, ← MonoidHom.map_pow, ← Spins.mean_trace hσ (haarOn ⊤) (j := MonoidHom.inr _ _) (continuous_const.prodMk continuous_id)
    (by ext ⟨a, b⟩; simp [Subgroup.mem_prod, eq_comm])]
  simp

theorem pos (hσ : IsUnitaryRep σ) {θ : WeilGroup p} {A B : Multiset (ℂ × ℕ)} (h1 : ∀ x ∈ A + B, ‖x.1‖ = 1)
    (e : ∀ k q, LinearMap.trace ℂ V (σ (θ ^ k, q)) = tr k q A - tr k q B) : B ≤ A ∧ Module.finrank ℂ V = tr 0 1 A - tr 0 1 B := by
  refine ⟨Multiset.le_iff_count.2 fun x => ?_, by simpa [Prod.mk_one_one] using e 0 1⟩
  have hs : IsUnitaryRep (Spins.withSpin σ (MonoidHom.snd _ _) x.2) := Spins.unitary_tprod hσ (Spins.unitary_comp (Spins.unitary_spin _) continuous_snd)
  obtain ⟨C, u, t⟩ := mean hs θ
  have v := vandermonde_moment_uniqueness.2 ((A.filter (·.2 = x.2)).map Prod.fst) (C + (B.filter (·.2 = x.2)).map Prod.fst) (fun h => by
    simp only [Multiset.mem_add, Multiset.mem_map, Multiset.mem_filter] at h
    rcases h with ⟨y, h, e⟩ | h | ⟨y, h, e⟩
    exacts [by simpa [e] using h1 y (by simp [h]), by simpa using u 0 h, by simpa [e] using h1 y (by simp [h])]) fun k _ => by
    have m := t k
    obtain ⟨a, a'⟩ := spin k x.2 A
    obtain ⟨b, b'⟩ := spin k x.2 B
    have := continuous_ofReal.comp' (continuous_spinChar x.2)
    simp only [Spins.trace_withSpin, e, sub_mul, MonoidHom.coe_snd] at m
    rw [integral_sub (Factors.integrable _ (a'.fun_mul this)) (Factors.integrable _ (b'.fun_mul this)), a, b] at m
    exact (sub_eq_iff_eq_add.1 m).trans (LanglandsGroupStatements.FunctorialLifts₂.ps_add ..).symm
  have w : ∀ D : Multiset (ℂ × ℕ), ((D.filter (·.2 = x.2)).map Prod.fst).count x.1 = D.count x := fun D => by
    rw [Multiset.count_map, Multiset.filter_filter, Multiset.count_eq_card_filter_eq]
    congr 2; ext y; simp [Prod.ext_iff, eq_comm]
  rw [← w, ← w, v, Multiset.count_add]
  omega

end roots
open roots

theorem s_roots : St_roots := fun p hp d F M c hM => by
  obtain ⟨π, cπ, eπ⟩ := Automorphic.isChar_iff.1 c
  obtain ⟨ρ, hρ, eρ⟩ := FiniteCoverTheory.Completion.exists_isUnitaryRep ⟨π, cπ⟩
  obtain rfl : (fun g => LinearMap.trace ℂ _ (ρ g)) = F := funext fun g => (eρ g).symm.trans (eπ g)
  obtain ⟨θ, hθ⟩ := QuaternionForms.Local.deg_surjective (p := p) 1
  have : CompactSpace (WeilGroup.inertia p) := isCompact_iff_compactSpace.1 isCompact_inertia
  borelize ↥(WeilGroup.inertia p)
  let μ : Measure (WeilGroup.inertia p) := .haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  obtain ⟨A, B, h1, h2, h3⟩ := factor μ hθ hM
  let σ := ρ.toInvariants ((WeilGroup.inertia p).prod (⊥ : Subgroup Lie.S3))
  have hσ : IsUnitaryRep σ := Spins.unitary_sub hρ
  have e : ∀ k q, LinearMap.trace ℂ _ (σ (θ ^ k, q)) = tr k q A - tr k q B := fun k q => by
    rw [← h3, ← Spins.mean_trace hρ μ (j := (MonoidHom.inl _ _).comp (WeilGroup.inertia p).subtype)
      (continuous_subtype_val.prodMk continuous_const) (by ext ⟨a, b⟩; simp [Subgroup.mem_prod, eq_comm])]
    simp
  obtain ⟨le, f⟩ := pos hσ h1 e
  obtain ⟨β, rfl⟩ := Multiset.le_iff_exists_add.1 le
  have small : ∀ x ∈ B + β, rt p x ≠ 0 ∧ ‖rt p x‖ ≤ 1 := fun x hx => by
    rw [← norm_pos_iff, rt, norm_mul, h1 x (by simp [hx]), one_mul, norm_natCast_cpow_of_pos hp.out.pos]
    exact ⟨Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _,
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.out.one_le) (by simp; positivity)⟩
  refine ⟨β.map (rt p), ?_, Multiset.forall_mem_map_iff.2 fun a h => small a (by simp [h]), fun s hs => ?_⟩
  · rw [show tr 0 1 (B + β) - tr 0 1 B = ((β.map (·.2 + 1)).sum : ℕ) by simp [tr, spinChar_at_one], Nat.cast_inj] at f
    have := f.ge.trans (Submodule.finrank_le _)
    simp at this ⊢
    omega
  · obtain ⟨l, -, hl⟩ := log_eul (A := B.map (rt p)) (Multiset.forall_mem_map_iff.2 fun a h => (small a (by simp [h])).2) (norm_cpow_lt hp.out hs)
    rw [h2, Multiset.map_add, eul_add, div_mul_cancel_left₀ (hl ▸ exp_ne_zero _)]

end GeneralLinearForms.B
