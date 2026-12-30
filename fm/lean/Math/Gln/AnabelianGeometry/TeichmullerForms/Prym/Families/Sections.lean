import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Families.Etale
open Polynomial Topology Filter TensorProduct
open scoped ContDiff

variable {R B : Type} [CommRing R] [CommRing B] {f : R →+* B}

theorem mem_of_leibniz (hf : f.Etale) {S : Type} [CommRing S] (g : B →+* S) (M : AddSubgroup S)
    (hM : ∀ b, ∀ m ∈ M, g b * m ∈ M) (d : B →+ S) (hd : ∀ a b, d (a * b) = d a * g b + g a * d b)
    (h : ∀ r, d (f r) ∈ M) (b : B) : d b ∈ M := by
  algebraize [f, g, g.comp f]
  let N : Submodule B S := { M with smul_mem' := fun b m hm => hM b m hm }
  let D : Derivation R B (S ⧸ N) := .mk'
    { toFun := fun b => Submodule.Quotient.mk (d b)
      map_add' := by simp
      map_smul' := fun r b => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
        change d (f r * b) - g (f r) * d b ∈ M
        rw [hd, add_sub_cancel_right, mul_comm]
        exact hM _ _ (h r) }
    fun a b => by
      change Submodule.Quotient.mk (d (a * b)) = Submodule.Quotient.mk (g a * d b + g b * d a)
      rw [hd, add_comm, mul_comm (d a)]
  have := D.liftKaehlerDifferential_comp_D b
  rw [Subsingleton.elim (KaehlerDifferential.D R B b) 0, map_zero] at this
  exact (Submodule.Quotient.mk_eq_zero N).1 this.symm

variable (f) in
structure Separator where
  terms : Finset (B × B)
  self : ∀ φ : B →+* ℂ, ∑ e ∈ terms, φ e.1 * φ e.2 = 1
  eq : ∀ φ ψ : B →+* ℂ, φ.comp f = ψ.comp f → ∑ e ∈ terms, φ e.1 * ψ e.2 ≠ 0 → φ = ψ

theorem nonempty_separator (hf : f.Etale) : Nonempty (Separator f) := by
  algebraize [f]
  obtain ⟨e, h₁, h₂⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := R) (S := B)).1 inferInstance
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset e
  refine ⟨s, fun φ => by simpa using congrArg φ h₂, fun φ ψ h hs => RingHom.ext fun b => ?_⟩
  let _ := (ψ.comp f).toAlgebra
  let φ' : B →ₐ[R] ℂ := ⟨φ, fun r => RingHom.congr_fun h r⟩
  let ψ' : B →ₐ[R] ℂ := ⟨ψ, fun _ => rfl⟩
  have := congrArg (Algebra.TensorProduct.productMap φ' ψ') (h₁ b)
  simp only [map_mul, map_sub, map_sum, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, mul_one,
    map_zero] at this
  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hs)).symm

def Separator.pair (S : Separator f) (φ ψ : B →+* ℂ) : ℂ := ∑ e ∈ S.terms, φ e.1 * ψ e.2

@[simp] theorem Separator.pair_self (S : Separator f) (φ : B →+* ℂ) : S.pair φ φ = 1 := S.self φ

variable {ι : Type} {l : Filter ι} {φ ψ : ι → B →+* ℂ} {φ₀ ψ₀ : B →+* ℂ}

def Converges (φ : ι → B →+* ℂ) (l : Filter ι) (φ₀ : B →+* ℂ) : Prop := ∀ b, Tendsto (φ · b) l (𝓝 (φ₀ b))

theorem Separator.tendsto (S : Separator f) (h : Converges φ l φ₀) (h' : Converges ψ l ψ₀) :
    Tendsto (fun i => S.pair (φ i) (ψ i)) l (𝓝 (S.pair φ₀ ψ₀)) :=
  tendsto_finsetSum _ fun _ _ => (h _).mul (h' _)

theorem Converges.eventually_eq (hf : f.Etale) (h : Converges φ l φ₀) (h' : Converges ψ l φ₀)
    (e : ∀ᶠ i in l, (φ i).comp f = (ψ i).comp f) : ∀ᶠ i in l, φ i = ψ i := by
  obtain ⟨S⟩ := nonempty_separator hf
  filter_upwards [e, (S.tendsto h h').eventually_ne (b₂ := 0) (by simp)] with i using S.eq _ _

theorem exists_converges {Δ : R} (hΔ : ∀ b, ∃ m : ℕ, f.IsIntegralElem (f Δ ^ m * b)) {U : Ultrafilter ι}
    {t : R →+* ℂ} (ht : t Δ ≠ 0) (h : Converges (fun i => (φ i).comp f) U t) :
    ∃ φ₀, φ₀.comp f = t ∧ Converges φ U φ₀ := by
  have h₁ : ∀ b, f.IsIntegralElem b → ∃ c, Tendsto (φ · b) U (𝓝 c) := by
    rintro b ⟨q, hq, e⟩
    have := (Tendsto.finset_sup_nhds_apply (s := Finset.range q.natDegree)
      fun j _ => (h (q.coeff j)).nnnorm).add_const 1
    obtain ⟨C, hC⟩ := this.isBoundedUnder_le
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds' (U.map (φ · b)) (by
      refine Ultrafilter.mem_map.2 (Ultrafilter.mem_coe.1 ?_)
      filter_upwards [eventually_map.1 hC] with i hi
      have r : (q.map ((φ i).comp f)).IsRoot (φ i b) := by rw [IsRoot, eval_map, ← hom_eval₂, e, map_zero]
      have := r.norm_lt_cauchyBound (hq.map _).ne_zero
      simp only [cauchyBound, (hq.map _).leadingCoeff, nnnorm_one, div_one, hq.natDegree_map, coeff_map] at this
      exact mem_closedBall_zero_iff.2 (NNReal.coe_le_coe.2 (this.le.trans hi)))
    exact ⟨c, hc⟩
  have h₂ (b) : ∃ c, Tendsto (φ · b) U (𝓝 c) := by
    obtain ⟨m, hm⟩ := hΔ b
    obtain ⟨c, hc⟩ := h₁ _ hm
    refine ⟨_, (hc.div ((h Δ).pow m) (pow_ne_zero _ ht)).congr' ?_⟩
    filter_upwards [(h Δ).eventually_ne ht] with i (hi : φ i (f Δ) ≠ 0)
    simp [hi]
  choose c hc using h₂
  exact ⟨⟨⟨⟨c, tendsto_nhds_unique (hc 1) (by simp)⟩,
    fun a b => tendsto_nhds_unique (hc _) (by simpa using (hc a).mul (hc b))⟩, tendsto_nhds_unique (hc 0) (by simp),
    fun a b => tendsto_nhds_unique (hc _) (by simpa using (hc a).add (hc b))⟩,
    RingHom.ext fun r => tendsto_nhds_unique (hc _) (h r), hc⟩

theorem finite_fibre (hf : f.Etale) {Δ : R} (hΔ : ∀ b, ∃ m : ℕ, f.IsIntegralElem (f Δ ^ m * b)) {t : R →+* ℂ}
    (ht : t Δ ≠ 0) : Finite {φ : B →+* ℂ // φ.comp f = t} := by
  by_contra! h
  obtain ⟨φ₀, h₁, h₂⟩ := exists_converges (φ := Subtype.val) (U := hyperfilter {φ : B →+* ℂ // φ.comp f = t}) hΔ ht
    fun r => tendsto_const_nhds.congr fun i => (RingHom.congr_fun i.2 r).symm
  obtain ⟨i, hi, hi'⟩ := ((h₂.eventually_eq hf (fun _ => tendsto_const_nhds)
    (.of_forall fun i => i.2.trans h₁.symm)).and
    ((eventually_cofinite_ne ⟨φ₀, h₁⟩).filter_mono hyperfilter_le_cofinite)).exists
  exact hi' (Subtype.ext hi)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : E → R →+* ℂ} {z₀ : E}

theorem analyticAt_eval₂ (hT : ∀ r, AnalyticAt ℂ (T · r) z₀) {y : E → ℂ} (hy : AnalyticAt ℂ y z₀) (q : R[X]) :
    AnalyticAt ℂ (fun z => q.eval₂ (T z) (y z)) z₀ := by
  simp only [eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun j _ => (hT _).mul (hy.pow j)

theorem analyticAt_eval₂_snd (hT : ∀ r, AnalyticAt ℂ (T · r) z₀) (c : ℂ) (q : R[X]) :
    AnalyticAt ℂ (fun z : E × ℂ => q.eval₂ (T z.1) z.2) (z₀, c) :=
  analyticAt_eval₂ (T := fun z : E × ℂ => T z.1) (fun r => (hT r).comp_of_eq analyticAt_fst rfl) analyticAt_snd q

variable [CompleteSpace E]

theorem exists_analytic_root (hT : ∀ r, AnalyticAt ℂ (T · r) z₀) {q : R[X]} {c : ℂ} (h : q.eval₂ (T z₀) c = 0)
    (h' : q.derivative.eval₂ (T z₀) c ≠ 0) :
    ∃ y : E → ℂ, AnalyticAt ℂ y z₀ ∧ y z₀ = c ∧ ∀ᶠ z in 𝓝 z₀, q.eval₂ (T z) (y z) = 0 := by
  have a := analyticAt_eval₂_snd hT c q
  have d := (q.map (T z₀)).hasDerivAt c
  simp only [derivative_map, eval_map] at d
  have i : (fderiv ℂ (fun z : E × ℂ => q.eval₂ (T z.1) z.2) (z₀, c) ∘L .inr ℂ E ℂ).IsInvertible :=
    ⟨_, (d.hasFDerivAt_equiv h').unique (a.differentiableAt.hasFDerivAt.comp c (hasFDerivAt_prodMk_right z₀ c))⟩
  have s := a.contDiffAt (n := ω)
  exact ⟨_, (s.contDiffAt_implicitFunction (by simp) i).analyticAt, s.implicitFunction_apply_self _ i,
    (s.eventually_apply_implicitFunction (by simp) i).mono fun _ hz => hz.trans h⟩

private theorem exists_section_of_standard [Algebra R B] (P : StandardEtalePresentation R B)
    (hT : ∀ r, AnalyticAt ℂ (T · r) z₀) (h : φ₀.comp (algebraMap R B) = T z₀) :
    ∃ σ : E → B →+* ℂ, σ z₀ = φ₀ ∧ (∀ b, AnalyticAt ℂ (σ · b) z₀) ∧
      ∀ᶠ z in 𝓝 z₀, (σ z).comp (algebraMap R B) = T z := by
  have ev (φ : B →+* ℂ) (q : R[X]) : φ (aeval P.x q) = q.eval₂ (φ.comp (algebraMap R B)) (φ P.x) := hom_eval₂ ..
  have hg := (P.hasMap.2.map φ₀).ne_zero
  obtain ⟨y, hy, hy₀, e⟩ := exists_analytic_root hT (q := P.f) (c := φ₀ P.x)
    (by rw [← h, ← ev, P.hasMap.1, map_zero]) (by rw [← h, ← ev]; exact (P.hasMap.isUnit_derivative_f.map φ₀).ne_zero)
  rw [ev, h, ← hy₀] at hg
  have : ∀ᶠ z in 𝓝 z₀, ∃ φ : B →+* ℂ, φ.comp (algebraMap R B) = T z ∧ φ P.x = y z := by
    filter_upwards [e, (analyticAt_eval₂ hT hy P.g).continuousAt.eventually_ne hg] with z h₁ h₂
    let _ := (T z).toAlgebra
    have hm : P.HasMap (y z) := ⟨h₁, Ne.isUnit h₂⟩
    exact ⟨((P.lift _ hm).comp P.equivRing.toAlgHom : B →ₐ[R] ℂ), AlgHom.comp_algebraMap _, by simp⟩
  obtain ⟨σ, hσ⟩ := this.choice
  have key (b : B) : ∃ F : E → ℂ, AnalyticAt ℂ F z₀ ∧
      ∀ z (φ : B →+* ℂ), φ.comp (algebraMap R B) = T z ∧ φ P.x = y z → F z = φ b := by
    obtain ⟨q, m, hq⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x b
    refine ⟨_, (analyticAt_eval₂ hT hy q).fun_div ((analyticAt_eval₂ hT hy P.g).fun_pow m) (pow_ne_zero _ hg),
      fun z φ hφ => ?_⟩
    rw [← hφ.1, ← hφ.2, ← ev, ← ev, ← hq, map_mul, map_pow,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (P.hasMap.2.map φ).ne_zero)]
  choose F hF hF' using key
  exact ⟨σ, RingHom.ext fun b => (hF' b _ _ hσ.self_of_nhds).symm.trans (hF' b _ _ ⟨h, hy₀.symm⟩),
    fun b => (hF b).congr (hσ.mono fun z => hF' b z _), hσ.mono fun _ => And.left⟩

theorem exists_section (hf : f.Etale) (hT : ∀ r, AnalyticAt ℂ (T · r) z₀) (h : φ₀.comp f = T z₀) :
    ∃ σ : E → B →+* ℂ, σ z₀ = φ₀ ∧ (∀ b, AnalyticAt ℂ (σ · b) z₀) ∧ ∀ᶠ z in 𝓝 z₀, (σ z).comp f = T z := by
  algebraize [f]
  have := RingHom.ker_isPrime φ₀
  obtain ⟨s, hs, ⟨⟨P⟩⟩⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) (RingHom.ker φ₀)
  have hu : IsUnit (φ₀ s) := Ne.isUnit hs
  have e := IsLocalization.Away.lift_comp (S := Localization.Away s) s hu
  obtain ⟨σ, h₁, h₂, h₃⟩ := exists_section_of_standard P hT (φ₀ := IsLocalization.Away.lift s hu)
    (by rw [IsScalarTower.algebraMap_eq R B, ← RingHom.comp_assoc, e]; exact h)
  exact ⟨fun z => (σ z).comp (algebraMap B _), by simp only [h₁, e], fun b => h₂ _, h₃⟩

theorem exists_trivialization (hf : f.Etale) {Δ : R} (hΔ : ∀ b, ∃ m : ℕ, f.IsIntegralElem (f Δ ^ m * b))
    (hT : ∀ r, AnalyticAt ℂ (T · r) z₀) (ht : T z₀ Δ ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (σ : ι → E → B →+* ℂ), (∀ i b, AnalyticAt ℂ (σ i · b) z₀) ∧
      ∀ᶠ z in 𝓝 z₀, Function.Injective (σ · z) ∧ ∀ φ : B →+* ℂ, φ.comp f = T z ↔ ∃ i, σ i z = φ := by
  have := finite_fibre hf hΔ ht
  choose σ h₁ h₂ h₃ using fun i : {φ : B →+* ℂ // φ.comp f = T z₀} => exists_section hf hT i.2
  have hc (i) : Converges (σ i) (𝓝 z₀) i.1 := fun b => h₁ i ▸ (h₂ i b).continuousAt
  refine ⟨_, .ofFinite _, σ, h₂, .and ?_ ?_⟩
  · refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : i = j
    · exact .of_forall fun _ _ => h
    obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 (Subtype.coe_ne_coe.2 h)
    filter_upwards [((hc i b).sub (hc j b)).eventually_ne (sub_ne_zero.2 hb)] with z hz (e : σ i z = σ j z)
    simp [e] at hz
  suffices ∀ᶠ z in 𝓝 z₀, ∀ φ : B →+* ℂ, φ.comp f = T z → ∃ i, σ i z = φ by
    filter_upwards [this, eventually_all.2 h₃] with z h h' φ using ⟨h φ, fun ⟨i, hi⟩ => hi ▸ h' i⟩
  refine Filter.mem_iff_ultrafilter.2 fun U hU => by_contra fun h => ?_
  have h : ∀ᶠ z in U, ∃ φ : B →+* ℂ, φ.comp f = T z ∧ ∀ i, σ i z ≠ φ :=
    (Ultrafilter.eventually_not.2 h).mono fun z hz => by push Not at hz; exact hz
  obtain ⟨φ, hφ⟩ := h.choice
  obtain ⟨φ₀, e, hφ₀⟩ := exists_converges (φ := φ) (U := U) hΔ ht fun r =>
    ((hT r).continuousAt.tendsto.mono_left hU).congr' (hφ.mono fun z hz => (RingHom.congr_fun hz.1 r).symm)
  obtain ⟨z, hz, hz'⟩ := (hφ.and (hφ₀.eventually_eq hf (fun b => (hc ⟨φ₀, e⟩ b).mono_left hU)
    ((hφ.and (hU (h₃ ⟨φ₀, e⟩))).mono fun z hz => hz.1.1.trans (Eq.symm hz.2)))).exists
  exact hz.2 _ hz'.symm

end MainClauses.AnabelianReciprocity.Forms.Prym.Families.Etale
