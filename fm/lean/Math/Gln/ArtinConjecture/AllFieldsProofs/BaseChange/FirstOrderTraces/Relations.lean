import Mathlib
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Cone
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraceCharacterZeroPairing
open ArtinAllFields.EisensteinLadder

variable {Ω Γ ι : Type} [Field Ω] [Fintype ι] [DecidableEq ι]

theorem rel_eq_cramer (c : Γ → ι → Ω) (g : Option ι → Γ) (i : Option ι) :
    rel c g i =
      (Matrix.of fun j (a : Option ι) => a.elim 0 (c (g j))).cramer (Pi.single i 1) none := by
  rw [Matrix.cramer_apply, rel]
  congr 1
  ext j a
  cases a <;> simp [Pi.single_apply]

theorem sum_rel_mul (c : Γ → ι → Ω) (g : Option ι → Γ) (a : ι) : ∑ i, rel c g i * c (g i) a = 0 := by
  set A : Matrix (Option ι) (Option ι) Ω := Matrix.of fun j a => a.elim 0 (c (g j))
  have h : A.cramer (fun j => c (g j) a) none = 0 := by
    rw [Matrix.cramer_apply]
    apply Matrix.det_zero_of_column_eq (show (none : Option ι) ≠ some a by simp)
    intro k
    simp [A]
  have e : (fun j => c (g j) a) = ∑ i, c (g i) a • (Pi.single i (1 : Ω) : Option ι → Ω) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [← h, e, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, rel_eq_cramer]

theorem rel_none_ne (c : Γ → ι → Ω) (g : Option ι → Γ)
    (h : frameDet c (fun a => g (some a)) ≠ 0) : rel c g none ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hs : (fun a => v (some a)) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero h (funext fun b => ?_)
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_option] using congrFun hM (some b)
  apply hv
  funext a
  cases a with
  | none =>
    have := congrFun hM none
    have hz : ∀ b, v (some b) = 0 := congrFun hs
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_option, hz] using this
  | some b => exact congrFun hs b

theorem exists_frame (c : Γ → ι → Ω) (h : Submodule.span Ω (Set.range c) = ⊤) :
    ∃ f : ι → Γ, frameDet c f ≠ 0 := by
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent Ω (Set.range c)
  let B : Module.Basis b Ω (ι → Ω) :=
    Module.Basis.mk hli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan, h])
  let σ := B.indexEquiv (Pi.basisFun Ω ι)
  choose f hf using fun a : ι => hb (σ.symm a).2
  refine ⟨f, ?_⟩
  have hl : LinearIndependent Ω fun a => c (f a) := by
    simp_rw [hf]
    exact hli.comp σ.symm σ.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp
      (show LinearIndependent Ω (Matrix.of fun a => c (f a)).row from hl))).ne_zero

theorem bilin_kernel {A : Type} [AddCommGroup A] [Module Ω A] (c : Γ → ι → Ω) (of : Γ → A)
    (hof : Submodule.span Ω (Set.range of) = ⊤) (L : A →ₗ[Ω] (ι → Ω)) (hL : ∀ g, L (of g) = c g)
    (f : ι → Γ) (hf : frameDet c f ≠ 0) (B : A →ₗ[Ω] A →ₗ[Ω] Ω)
    (h : ∀ g g', onRel c (fun g g' => B (of g) (of g')) g g' = 0) :
    ∀ z w, L z = 0 → L w = 0 → B z w = 0 := by
  let W : (Option ι → Γ) → A := fun t => ∑ i, rel c t i • of (t i)
  have hW : ∀ t, L (W t) = 0 := fun t => by
    ext a; simpa [W, hL, Finset.sum_apply, -Fintype.sum_option] using sum_rel_mul c t a
  have hk : ∀ z, L z = 0 → z ∈ Submodule.span Ω (Set.range W) := by
    have hall : ∀ z : A, ∃ v : ι → Ω, z - ∑ a, v a • of (f a) ∈ Submodule.span Ω (Set.range W) := by
      intro z
      have hz : z ∈ Submodule.span Ω (Set.range of) := hof ▸ Submodule.mem_top
      induction hz using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g, rfl⟩ := hy
        let t : Option ι → Γ := fun o => o.elim g f
        have hd : rel c t none ≠ 0 := rel_none_ne c t hf
        refine ⟨fun a => -((rel c t none)⁻¹ * rel c t (some a)), ?_⟩
        have : of g - ∑ a, (-((rel c t none)⁻¹ * rel c t (some a))) • of (f a) =
            (rel c t none)⁻¹ • W t := by
          simp [W, t, Fintype.sum_option, smul_add, smul_smul, Finset.smul_sum, hd]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
      | zero => exact ⟨0, by simp⟩
      | add y y' _ _ hy hy' =>
        obtain ⟨v, hv⟩ := hy
        obtain ⟨v', hv'⟩ := hy'
        refine ⟨v + v', ?_⟩
        convert Submodule.add_mem _ hv hv' using 1
        simp [add_smul, Finset.sum_add_distrib]; abel
      | smul r y _ hy =>
        obtain ⟨v, hv⟩ := hy
        refine ⟨r • v, ?_⟩
        convert Submodule.smul_mem _ r hv using 1
        simp [smul_sub, Finset.smul_sum, smul_smul]
    intro z hz
    obtain ⟨v, hv⟩ := hall z
    have hLv : L (z - ∑ a, v a • of (f a)) = 0 := by
      have : Submodule.span Ω (Set.range W) ≤ L.ker :=
        Submodule.span_le.mpr (by rintro _ ⟨t, rfl⟩; exact hW t)
      exact this hv
    have hv0 : v = 0 := by
      refine Matrix.eq_zero_of_vecMul_eq_zero hf (funext fun a => ?_)
      have := congrFun hLv a
      simpa [hz, hL, Matrix.vecMul, dotProduct, Finset.sum_apply] using this
    simpa [hv0] using hv
  intro z w hz hw
  have h1 : ∀ t t', B (W t) (W t') = 0 := fun t t' => by
    rw [← h t t']
    simp [W, onRel, Finset.mul_sum, -Fintype.sum_option]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∀ t, B (W t) w = 0 := fun t => by
    have : Submodule.span Ω (Set.range W) ≤ (B (W t)).ker :=
      Submodule.span_le.mpr (by rintro _ ⟨t', rfl⟩; exact h1 t t')
    exact this (hk w hw)
  have : Submodule.span Ω (Set.range W) ≤ (B.flip w).ker :=
    Submodule.span_le.mpr (by rintro _ ⟨t, rfl⟩; exact h2 t)
  exact this (hk z hz)

theorem vecMul_frame (c : Γ → ι → Ω) (f : ι → Γ) (hf : frameDet c f ≠ 0) (t : ι → Ω) :
    ∃ v : ι → Ω, ∑ a, v a • c (f a) = t := by
  refine ⟨Matrix.vecMul t (Matrix.of fun a => c (f a))⁻¹, ?_⟩
  have : Matrix.vecMul (Matrix.vecMul t (Matrix.of fun a => c (f a))⁻¹) (Matrix.of fun a => c (f a)) = t := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hf), Matrix.vecMul_one]
  refine Eq.trans ?_ this
  funext b
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

theorem isNilpotent_of_trace [CharZero Ω] (M : Matrix ι ι Ω) (h : ∀ k, (M ^ (k+1)).trace = 0) :
    IsNilpotent M := by
  obtain ⟨q, hq, hq0⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd M.charpoly M.charpoly_monic.ne_zero 0
  rw [map_zero, sub_zero] at hq hq0
  set a := Polynomial.rootMultiplicity 0 M.charpoly
  obtain ⟨u, v, huv⟩ := ((Polynomial.irreducible_X.coprime_iff_not_dvd).mpr hq0).pow_left (m := a+1)
  have hp : Polynomial.aeval M (Polynomial.X ^ a * q) = 0 := by rw [← hq]; exact M.aeval_self_charpoly
  set e := Polynomial.aeval M (u * Polynomial.X ^ (a+1)) with he
  have hee : e * e = e := by
    have : (u * Polynomial.X ^ (a+1)) * (u * Polynomial.X ^ (a+1)) =
        u * Polynomial.X ^ (a+1) - (u * v * Polynomial.X) * (Polynomial.X ^ a * q) := by
      linear_combination (u * Polynomial.X ^ (a+1)) * huv
    rw [he, ← map_mul, this, map_sub, map_mul _ (u * v * Polynomial.X), hp, mul_zero, sub_zero]
  have htr : e.trace = 0 := by
    have : ∀ r : Polynomial Ω, (Polynomial.aeval M (Polynomial.X * r)).trace = 0 := by
      intro r
      induction r using Polynomial.induction_on' with
      | add p p' hp hp' => rw [mul_add, map_add, Matrix.trace_add, hp, hp', add_zero]
      | monomial k x =>
        rw [Polynomial.X_mul_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.trace_smul, h k,
          smul_zero]
    have hX : u * Polynomial.X ^ (a+1) = Polynomial.X * (u * Polynomial.X ^ a) := by ring
    rw [he, hX]
    exact this _
  have he0 : e = 0 := by
    let g := Matrix.toLin' e
    have hproj : LinearMap.IsProj g.range g := ⟨fun x => g.mem_range_self x, fun x hx => by
      obtain ⟨y, rfl⟩ := hx
      simp [g, Matrix.mulVec_mulVec, hee]⟩
    have := hproj.trace
    rw [show LinearMap.trace Ω _ g = e.trace from Matrix.trace_toLin_eq e (Pi.basisFun Ω ι), htr] at this
    have hr : g.range = ⊥ := Submodule.finrank_eq_zero.mp (by exact_mod_cast this.symm)
    exact Matrix.toLin'.injective ((LinearMap.range_eq_bot.mp hr).trans (map_zero _).symm)
  refine ⟨a, ?_⟩
  have := congrArg (fun p => Polynomial.aeval M (Polynomial.X ^ a * p)) huv
  simp only [mul_add, map_add] at this
  rw [map_mul, ← he, he0, mul_zero, zero_add, mul_left_comm, map_mul _ v, hp, mul_zero, mul_one, map_pow,
    Polynomial.aeval_X] at this
  exact this.symm

end ArtinAllFieldsProofs.TraceCharacterZeroPairing
