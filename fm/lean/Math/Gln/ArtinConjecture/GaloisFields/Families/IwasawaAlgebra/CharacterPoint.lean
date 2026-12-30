import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.LimitMap
set_option autoImplicit false
open Filter Topology ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8R_S
variable {B : Base} {c : Coef B} {G : Type} [CommGroup G] [TopologicalSpace G]

variable (c) in
def EvC (θ : G →* (Ql B.p)ˣ) (f : ArtinSoluble.Iwasawa c.O G →+* Ql B.p) : Prop :=
  (∀ o : c.O, f (algebraMap c.O _ o) = o) ∧ (∀ g, f (ArtinSoluble.Iwasawa.of c.O g) = θ g) ∧
    ∀ k : ℕ, ∃ U : OpenSubgroup G, ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → ‖f x‖ ≤ ((B.p : ℝ)⁻¹) ^ k

theorem inv_p_pow_tendsto {r : ℝ} (h : ∀ k : ℕ, r ≤ ((B.p : ℝ)⁻¹) ^ k) : r ≤ 0 := by
  by_contra hr
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_of_not_ge hr)
    (inv_lt_one_of_one_lt₀ (show (1 : ℝ) < B.p by exact_mod_cast B.fp.out.one_lt))
  exact absurd (h k) (not_le.2 hk)

theorem characterEvaluation_unique {θ : G →* (Ql B.p)ˣ} {f f' : ArtinSoluble.Iwasawa c.O G →+* Ql B.p} (h : EvC c θ f) (h' : EvC c θ f') :
    f = f' := by
  refine RingHom.ext fun x => sub_eq_zero.1 (norm_le_zero_iff.1 (inv_p_pow_tendsto (B := B) fun k => ?_))
  obtain ⟨U, hU⟩ := h.2.2 k
  obtain ⟨U', hU'⟩ := h'.2.2 k
  obtain ⟨y, (hy : f y = f' y), e⟩ := ArtinSoluble.Iwasawa.exists_proj_eq (U ⊓ U') (f.eqLocus f') (fun a => (h.1 a).trans (h'.1 a).symm)
    (fun g => (h.2.1 g).trans (h'.2.1 g).symm) (ArtinSoluble.Iwasawa.proj (U ⊓ U') x)
  have z : ∀ V, U ⊓ U' ≤ V → ArtinSoluble.Iwasawa.proj V (x - y) = 0 := fun V hV => by
    rw [← ArtinSoluble.Iwasawa.transition_proj hV, map_sub, e, sub_self, map_zero]
  rw [show f x - f' x = f (x - y) - f' (x - y) by rw [map_sub, map_sub, hy]; ring, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hU _ (z U inf_le_left)) ?_)
  rw [norm_neg]; exact hU' _ (z U' inf_le_right)

variable [ArtinSoluble.IsFiniteZpModule B.p G]

theorem norm_char {θ : G →* (Ql B.p)ˣ} (hθ : Continuous fun g => (θ g : Ql B.p)) (g : G) : ‖(θ g : Ql B.p)‖ = 1 := by
  obtain ⟨M, hM⟩ := ((isCompact_range hθ.norm).bddAbove)
  have le1 : ∀ g, ‖(θ g : Ql B.p)‖ ≤ 1 := fun g => by
    by_contra hg
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (not_le.1 hg)
    have := hM ⟨g ^ n, rfl⟩
    simp only [map_pow, Units.val_pow_eq_pow_val, norm_pow] at this
    linarith
  refine le_antisymm (le1 g) ?_
  have h := le1 g⁻¹
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at h
  exact (inv_le_one₀ (norm_pos_iff.2 (θ g).ne_zero)).1 h

theorem exists_field (c : Coef B) {θ : G →* (Ql B.p)ˣ} (hθ : Continuous fun g => (θ g : Ql B.p)) :
    ∃ c' : Coef B, c.Ep ≤ c'.Ep ∧ ∀ g, (θ g : Ql B.p) ∈ c'.Ep := by
  obtain ⟨s, hs⟩ := ArtinSoluble.IsFiniteZpModule.fg (p := B.p) (G := G)
  let T : Set (Ql B.p) := (fun g => (θ g : Ql B.p)) '' (s : Set G)
  have hT : Finite T := (s.finite_toSet.image _).to_subtype
  have := c.fin
  have : FiniteDimensional ℚ_[B.p] (IntermediateField.adjoin ℚ_[B.p] T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let L := c.Ep ⊔ IntermediateField.adjoin ℚ_[B.p] T
  have hL : FiniteDimensional ℚ_[B.p] L := IntermediateField.finiteDimensional_sup _ _
  have hcl : IsClosed (L : Set (Ql B.p)) := by
    have : FiniteDimensional ℚ_[B.p] L.toSubalgebra.toSubmodule := hL
    exact Submodule.closed_of_finiteDimensional L.toSubalgebra.toSubmodule
  refine ⟨⟨L, hL⟩, le_sup_left, fun g => ?_⟩
  have : g ∈ {g | (θ g : Ql B.p) ∈ L} := by
    refine closure_minimal (fun a ha => ?_) (hcl.preimage hθ) (hs g)
    induction ha using Subgroup.closure_induction with
    | mem x hx => exact (le_sup_right : _ ≤ L) (IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩)
    | one => simp
    | mul x y _ _ hx hy => simp only [Set.mem_preimage, map_mul, Units.val_mul]; exact mul_mem hx hy
    | inv x _ hx => simp only [Set.mem_preimage, map_inv, Units.val_inv_eq_inv_val]; exact inv_mem hx
  exact this

theorem norm_sub_one_lt {x : Ql B.p} (hx : ‖x‖ ≤ 1) (n : ℕ) (h : ‖x ^ B.p ^ n - 1‖ < 1) : ‖x - 1‖ < 1 := by
  by_contra hc
  let R : Subring (Ql B.p) := (Valued.v : Valuation (Ql B.p) NNReal).valuationSubring.toSubring
  have mem : ∀ y, y ∈ R ↔ ‖y‖ ≤ 1 := fun y => (Valuation.mem_valuationSubring_iff _ _).trans NNReal.coe_le_coe.symm
  let a : R := ⟨x, (mem x).2 hx⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq B.fp.out (a - 1) 1 n
  rw [sub_add_cancel, one_pow] at hr
  have e := congrArg (Subring.subtype R) hr
  simp only [map_pow, map_add, map_mul, map_sub, map_one, map_natCast, Subring.subtype_apply] at e
  have hlt : ‖(x - 1) ^ B.p ^ n‖ < 1 := by
    rw [show (x - 1) ^ B.p ^ n = (x ^ B.p ^ n - 1) + -((x ^ B.p ^ n - 1) - (x - 1) ^ B.p ^ n) by ring]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h ?_)
    rw [norm_neg, show x ^ B.p ^ n - 1 - (x - 1) ^ B.p ^ n = (B.p : Ql B.p) * (x - 1) * r by linear_combination e,
      norm_mul, norm_mul, norm_p, sub_eq_add_neg]
    have h1 : (B.p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast B.fp.out.one_lt)
    have h2 : ‖(r : Ql B.p)‖ ≤ 1 := (mem _).1 r.2
    have h3 : ‖x + -1‖ ≤ 1 := by
      simpa [max_le_iff, hx] using IsUltrametricDist.norm_add_le_max x (-1)
    rw [mul_assoc]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (mul_le_one₀ h3 (norm_nonneg _) h2)) h1
  rw [norm_pow] at hlt
  exact not_lt.2 (one_le_pow₀ (not_lt.1 hc)) hlt

theorem existsUnique_characterEvaluation (hok : ∀ c : Coef B, CoefficientRingFacts c) (c : Coef B) {θ : G →* (Ql B.p)ˣ}
    (hθ : Continuous fun g => (θ g : Ql B.p)) : ∃! f, EvC c θ f := by
  suffices h : ∃ f, EvC c θ f by
    obtain ⟨f, hf⟩ := h
    exact ⟨f, hf, fun f' h' => characterEvaluation_unique h' hf⟩
  obtain ⟨c', hle, hmem⟩ := exists_field c hθ
  obtain ⟨-, J, hJ, hpJ, hsm, e, he⟩ := hok c'
  let θ' : G →* c'.O :=
    { toFun := fun g => ⟨θ g, mem_Oof.2 ⟨hmem g, (norm_char hθ g).le⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp) }
  have hsub : ∀ g, θ' g - 1 ∈ J := by
    intro g
    obtain ⟨V, hV⟩ := ArtinSoluble.IsFiniteZpModule.exists_openSubgroup (p := B.p) (s := {g : G | ‖(θ g : Ql B.p) - 1‖ < 1})
      ((isOpen_lt (hθ.sub continuous_const).norm continuous_const).mem_nhds (by simp))
    obtain ⟨n, hn⟩ := ArtinSoluble.IsFiniteZpModule.pow_mem (p := B.p) V g
    refine hsm _ (norm_sub_one_lt (norm_char hθ g).le n ?_)
    simpa [θ'] using hV hn
  have hχ : ArtinSoluble.Iwasawa.AdicCont J θ'.toHomUnits := ArtinSoluble.Iwasawa.AdicCont.of_sub_one_mem hpJ hsub
  refine ⟨(Subring.subtype _).comp (ArtinSoluble.Iwasawa.eval (Coef.inc hle) J _ hχ), fun o => ?_, fun g => ?_, fun k => ?_⟩
  · rw [RingHom.comp_apply, ArtinSoluble.Iwasawa.eval_algebraMap]; rfl
  · rw [RingHom.comp_apply, ArtinSoluble.Iwasawa.eval_of]; rfl
  · obtain ⟨U, hU⟩ := hχ (e * k)
    refine ⟨U, fun x hx => ?_⟩
    have hm : ArtinSoluble.Iwasawa.eval (Coef.inc hle) J _ hχ x ∈ J ^ (e * k) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ArtinSoluble.Iwasawa.mk_eval _ _ _ hχ _ U hU, hx, map_zero]
    rw [pow_mul] at hm
    have := Ideal.pow_right_mono he k hm
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
    obtain ⟨z, hz⟩ := this
    rw [RingHom.comp_apply, hz, map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_p]
    exact mul_le_of_le_one_right (by positivity) (mem_Oof.1 z.2).2

theorem finOrder_cont {m : ℕ} (b : G ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) (θ : G →* (Ql B.p)ˣ) (hθ : IsOfFinOrder θ) :
    Continuous (fun g => (θ g : Ql B.p)) ∧ ∃ a, ∀ g, θ (g ^ B.p ^ a) = 1 := by
  obtain ⟨N, hN, hN1⟩ := isOfFinOrder_iff_pow_eq_one.1 hθ
  obtain ⟨a, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' B.p B.fp.out.ne_one
  have hu : IsUnit (m' : ℤ_[B.p]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hlt => hm' ?_)
    exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd (m' : ℤ)).1 (by simpa using hlt)
  have hk : ∀ g, θ (g ^ B.p ^ a) = 1 := by
    intro g
    obtain ⟨g', rfl⟩ : ∃ g', g = g' ^ m' := by
      refine ⟨b.symm (Multiplicative.ofAdd ((↑hu.unit⁻¹ : ℤ_[B.p]) • Multiplicative.toAdd (b g))), b.injective ?_⟩
      rw [map_pow, ContinuousMulEquiv.apply_symm_apply]
      refine Multiplicative.toAdd.injective ?_
      rw [toAdd_pow, toAdd_ofAdd]
      ext i
      simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
      rw [IsUnit.mul_val_inv hu, one_mul]
    rw [← pow_mul, mul_comm, map_pow]
    exact DFunLike.congr_fun hN1 g'
  refine ⟨?_, a, hk⟩
  have hop : IsOpen ({g | ∀ i, ‖Multiplicative.toAdd (b g) i‖ ≤ ((B.p : ℝ) ^ (-(a : ℤ)))} : Set G) := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    simp only [← mem_closedBall_zero_iff]
    exact ((IsUltrametricDist.isOpen_closedBall _ (zpow_pos (by exact_mod_cast B.fp.out.pos) _).ne').preimage
      ((continuous_apply i).comp (continuous_toAdd.comp b.continuous)))
  have hker : IsOpen (θ.ker : Set G) := by
    refine θ.ker.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (hop.mem_nhds fun i => by simp [zpow_nonneg]) fun g hg => ?_)
    choose z hz using fun i => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ a).1 (hg i))
    have : g = (b.symm (Multiplicative.ofAdd z)) ^ B.p ^ a := by
      refine b.injective (Multiplicative.toAdd.injective (funext fun i => ?_))
      rw [map_pow, ContinuousMulEquiv.apply_symm_apply, toAdd_pow, toAdd_ofAdd, Pi.smul_apply, hz]
      simp
    rw [SetLike.mem_coe, MonoidHom.mem_ker, this]
    exact hk _
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun g =>
    ⟨(g⁻¹ * ·) ⁻¹' (θ.ker : Set G), hker.preimage (continuous_const_mul _), by simp, fun g' hg' => ?_⟩)
  simp only [Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hg'
  rw [hg']

end ArtinGaloisProofs.F8R_S
