import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.AxSenTate
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Duality
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.MultiplierForm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.ProTwo
open Filter Topology Matrix DeRham DeRham.Multiplier
open AbsoluteGrothendieck.SecondMomentDistributions (SurfSys IsHom)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem det_sq {N : ℕ} {A Ω : Matrix (Fin N) (Fin N) ℚ_[p]} {z : ℚ_[p]} (hΩ : Ω.det ≠ 0)
    (h : Aᵀ * Ω * A = z • Ω) : A.det ^ 2 = z ^ N := by
  replace h := congrArg det h
  simp only [det_mul, det_transpose, det_smul, Fintype.card_fin] at h
  exact mul_right_cancel₀ hΩ (by linear_combination h)

theorem not_eventually_line {N : ℕ} {ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[p]} (D : Duality ρ)
    {e : AlgebraicClosure K →+* PadicAlgCl p}
    (h : HodgeTateZeroOne ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp e)) {v : Fin N → ℚ_[p]}
    (hv : v ≠ 0) :
    ¬ ∀ᶠ σ in 𝓝 1, ∃ α : ℚ_[p], (ρ σ).val *ᵥ v = α • v ∧ (ρ σ).val.det ^ 2 = (α ^ 2) ^ N := by
  intro line
  have hle := hodgeTatePart_le ρ e
  have hHT : IsHodgeTate (localRep ρ e) := top_unique (h.1.ge.trans (sup_le_sup (hle 0) (hle 1)))
  obtain ⟨u, hu, hμ⟩ := D.hasWeight_one (axSenTate p) hHT fun w hw => by
    interval_cases w
    exacts [ne_bot_of_le_ne_bot h.2.1 (hle 0), ne_bot_of_le_ne_bot h.2.2 (hle 1)]
  let v' := algebraMap ℚ_[p] ℂ_[p] ∘ v
  obtain ⟨w, x, hx, hvx⟩ : ∃ (w : ℕ) (x : _),
      (∀ᶠ g in 𝓝 1, action (localRep ρ e) g x = cyclotomic g ^ w • x) ∧ D.form _ v' x ≠ 0 := by
    by_contra! h0
    have key (w) : weightPart (localRep ρ e) w ≤ LinearMap.ker (D.form _ v') :=
      Submodule.span_le.2 (h0 w)
    have := (D.nondegenerate_form _).1 v' fun y =>
      sup_le (key 0) (key 1) (Submodule.eq_top_iff'.1 hHT y)
    exact hv (funext fun i => by simpa [v'] using congrFun this i)
  have one : HasWeight (D.μ · ^ N) e N := ⟨u ^ N, pow_ne_zero _ hu, hμ.mono fun g hg σ hσ => by
    simpa [smul_pow] using congrArg (· ^ N) (hg σ hσ)⟩
  suffices even : HasWeight (D.μ · ^ N) e (w * (2 * N)) by
    have := one.unique (axSenTate p) even
    obtain ⟨i, -⟩ := Function.ne_iff.1 hv
    have := i.pos
    obtain rfl | hw := w.eq_zero_or_pos <;> nlinarith
  obtain ⟨G, res, hres, -⟩ := exists_decomposition e
  refine ⟨_, pow_ne_zero (2 * N) hvx, ?_⟩
  filter_upwards [hx, G.isOpen.isOpenMap_subtype_val.image_mem_nhds
    ((map_continuous res).tendsto' 1 1 (map_one res) line)]
  rintro g hx ⟨g', ⟨α, hα, hdet⟩, hg⟩ σ hσ
  rw [show res g' = σ from AlgEquiv.ext fun x => e.injective (by rw [hres, hσ, ← hg])] at hα hdet
  have hμ := (det_sq D.det_ne_zero (D.similitude σ)).symm
  have haction : matrixOver ρ ℂ_[p] σ *ᵥ (act g ∘ x) = action (localRep ρ e) g x :=
    funext fun i => by
      simp [action, localRep_eq ρ hσ, matrixOver, mulVec, dotProduct, Algebra.smul_def]
  have hv' : matrixOver ρ ℂ_[p] σ *ᵥ v' = α • v' := funext fun i =>
    (RingHom.map_mulVec _ _ _ _).symm.trans (by simp [hα, v', Algebra.smul_def])
  have key : D.μ σ • act g (D.form _ v' x) = (cyclotomic g ^ w * α) • D.form _ v' x := by
    rw [show act g (D.form _ v' x) = D.form _ v' (act g ∘ x) by
      simp [Multiplier.Duality.form, toBilin'_apply, v'], ← D.form_mulVec, haction, hx, hv',
      LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, LinearMap.smul_apply, smul_smul]
  apply smul_right_injective _ (hμ.trans_ne (pow_ne_zero 2 (ρ σ).det_ne_zero))
  have := congrArg (· ^ (2 * N)) key
  simp only [smul_pow, smul_smul, map_pow] at this ⊢
  convert this using 2
  · ring
  · rw [hμ, hdet]
    ring

variable {X : Extension K} (V : X.topLevel.Layer p)

theorem exists_integral_cls (i) : ∃ (d : ℚ_[p]) (l : X.Δ → ℤ_[p]), IsHom p ⊤ l ∧
    ∀ x : X.Δ, V.cls x i = d * l x :=
  have h (y : X.Δ) : y.1 ∈ X.topLevel.geom := ⟨trivial, y.2⟩
  DeRham.Duality.exists_integral p
    ((continuous_apply i).comp (V.continuousOn_cls.comp_continuous continuous_subtype_val h))
    fun y z => congrFun (V.cls_mul (h y) (h z)) i

theorem exists_form (hcusp : X.cuspGroups = ∅) {g : ℕ} {a b : Fin g → (⊤ : Subgroup X.Δ)}
    (hS : SurfSys p ⊤ g a b) : ∃ Ω : Matrix (Fin V.N) (Fin V.N) ℚ_[p], Ω.det ≠ 0 ∧
      ∀ (r : X.topLevel.R) (z : ℤ_[p]), ActsOnSecondHomologyBy p a b (MulAut.conjNormal r.1) z →
        (V.ρ (X.topLevel.proj r)).valᵀ * Ω * (V.ρ (X.topLevel.proj r)).val = (z : ℚ_[p]) • Ω := by
  obtain ⟨π, hπ, hdual⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_dual p hS
  let x (j) : X.Δ := (Sum.elim a b j).1
  let A : Matrix (Fin V.N) (Fin g ⊕ Fin g) ℚ_[p] := of fun i j => V.cls (x j) i
  choose d l hl hd using exists_integral_cls V
  have hA (y : X.Δ) : V.cls y = A *ᵥ fun j => (π j y : ℚ_[p]) := funext fun i => by
    rw [hd, AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_rep p hS hπ hdual (hl i) y trivial]
    simp [mulVec, dotProduct, A, hd, x, PadicInt.coe_sum, mul_add, Finset.mul_sum, mul_assoc]
  obtain ⟨B, hB⟩ : ∃ B : Matrix _ (Fin V.N) ℚ_[p],
      ∀ y : X.Δ, (fun j => (π j y : ℚ_[p])) = B *ᵥ V.cls y := by
    let e (y : X.topLevel.proj.ker) : X.Δ := ⟨y.1.1, y.2⟩
    let f (i) : X.topLevel.H1 p := ⟨fun y => π i (e y),
      continuous_subtype_val.comp ((continuousOn_univ.1 (hπ i).1).comp (f := e) (by fun_prop)),
      fun y z => congrArg Subtype.val ((hπ i).2 (e y) trivial (e z) trivial),
      by simp [Extension.cuspidal, hcusp]⟩
    exact ⟨of fun i => V.basis.repr (f i), fun y => funext fun i =>
      Layers.Classes.apply_eq_dotProduct_cls V (f i) ⟨⟨y, trivial⟩, y.2⟩⟩
  have hBA : B * A = 1 := Matrix.ext fun i j => (congrFun (hB (x j)) i).symm.trans <| by
    obtain rfl | hij := eq_or_ne i j
    · simp [x, hdual]
    · simp [x, hdual, hij, hij.symm]
  have hAB : A * B = 1 := toLin'.injective <| LinearMap.ext_on V.span_cls <| by
    rintro _ ⟨y, hy, rfl⟩
    simpa [hB] using (hA ⟨y, hy.2⟩).symm
  have hW : A * J (Fin g) ℚ_[p] * Aᵀ * -(Bᵀ * J (Fin g) ℚ_[p] * B) = 1 :=
    calc _ = -(A * (J (Fin g) ℚ_[p] * (B * A)ᵀ * J (Fin g) ℚ_[p]) * B) := by simp [Matrix.mul_assoc]
      _ = 1 := by simp [hBA, J_squared, hAB]
  have form (T : X.Δ → X.Δ) (i j) : (of (fun i j => V.cls (T (x j)) i) * J (Fin g) ℚ_[p] *
      (of fun i j => V.cls (T (x j)) i)ᵀ) i j =
      -(d i * d j * (AbsoluteGrothendieck.SecondMomentModules.om p a b (fun y => l i (T y)) (fun y => l j (T y)) : ℤ_[p])) := by
    simp [mul_apply, J, one_apply, hd, AbsoluteGrothendieck.SecondMomentModules.om, PadicInt.coe_sum, x, mul_mul_mul_comm (d i) _ (d j),
      ← Finset.mul_sum]
    ring
  refine ⟨_, det_ne_zero_of_left_inverse hW, fun r z hz =>
    DeRham.Duality.transpose_mul_inverse_mul _ hW ?_⟩
  have hr : (V.ρ (X.topLevel.proj r)).val * A = of fun i j => V.cls (MulAut.conjNormal r.1 (x j)) i :=
    Matrix.ext fun i j => congrFun (V.cls_conj r (x j)).symm i
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Aᵀ, ← transpose_mul, hr]
  ext i j
  rw [form, Matrix.smul_apply, form fun y => y, hz _ _ (hl i) (hl j), smul_eq_mul, PadicInt.coe_mul]
  ring

theorem not_eventually_sq (hcusp : X.cuspGroups = ∅) (hW : ∀ v, X.WeightsAt v) {g : ℕ}
    {a b : Fin g → (⊤ : Subgroup X.Δ)} (hS : SurfSys p ⊤ g a b) {y : X.Δ} (hy : V.cls y ≠ 0) :
    ¬ ∀ᶠ σ in 𝓝 1, ∃ (e : X.E) (α : ℤ_[p]), X.proj e = σ ∧ ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) (α ^ 2) ∧
      ∀ l, IsHom p ⊤ l → l (MulAut.conjNormal e y) = α * l y := by
  intro h
  have : NeZero V.N := (Function.ne_iff.1 hy).elim fun i _ => i.neZero
  obtain ⟨Ω, hΩ, form⟩ := exists_form V hcusp hS
  obtain ⟨D⟩ := nonempty_duality (ρ := V.ρ) ⟨Ω, hΩ, X.topLevel.surjective.forall.2 fun r =>
    (AbsoluteGrothendieck.CharacterOnH2FromWeights.SecondHomologyWeight.wt_by p hS _).elim fun z hz => ⟨_, form r z hz⟩⟩
  let _ : Algebra K (PadicAlgCl p) := (IsAlgClosed.lift (R := ℚ)).toRingHom.toAlgebra
  let ι : AlgebraicClosure K →+* PadicAlgCl p := (IsAlgClosed.lift (R := K)).toRingHom
  obtain ⟨v, -, hv⟩ := exists_place ι
  refine not_eventually_line D (e := ι) (hW v p _ V _
    (fun x hx => (PadicComplex.norm_extends p _).trans_lt (hv x hx)) this.out) hy (h.mono ?_)
  rintro _ ⟨e, α, rfl, hμ, hα⟩
  refine ⟨α, (V.cls_conj ⟨e, trivial⟩ y).symm.trans (funext fun i => ?_),
    det_sq hΩ (form ⟨e, trivial⟩ _ hμ)⟩
  obtain ⟨d, l, hl, hd⟩ := exists_integral_cls V i
  exact (hd (MulAut.conjNormal e y)).trans (by simp [hα l hl, hd, mul_left_comm])

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.ProTwo
