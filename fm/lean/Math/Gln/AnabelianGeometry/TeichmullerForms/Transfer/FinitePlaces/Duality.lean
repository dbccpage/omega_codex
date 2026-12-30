import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Gauss
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Diagonal
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Taylor
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.TopForms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch

variable {W : Type} [Field W] [Algebra Qbar W] {d : ℕ} (C : Coordinates W d)

namespace Duality
open scoped TensorProduct

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem mem_adjoin_of_mem_regular {b : W} (h : b ∈ IntermediateField.adjoin Qbar (Set.range C.x))
    (hb : b ∈ regular C.x) : b ∈ Algebra.adjoin Qbar (Set.range C.x) := by
  have := Different.factorial_adjoin C
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := Algebra.adjoin Qbar (Set.range C.x))
    (K := IntermediateField.adjoin Qbar (Set.range C.x)) (x := ⟨b, h⟩) (.tower_bot_of_field (B := W) hb)
  exact (show a.1 = b from congrArg Subtype.val ha) ▸ a.2

theorem isFractionRing : IsFractionRing (regular C.x) W := .of_field _ _ fun b => by
  obtain ⟨a, h₀, ha⟩ := (C.isAlgebraic_adjoin.isAlgebraic b).exists_integral_multiple
  exact ⟨⟨_, ha⟩, ⟨a, Different.adjoin_le_regular a.2⟩, (mul_div_cancel_left₀ b (by simpa using h₀)).symm⟩

theorem exists_parameters (C : Coordinates W d) (B : Type) [CommRing B] [IsDomain B] [Algebra Qbar B]
    [Algebra B W] [IsScalarTower Qbar B W] [IsFractionRing B W] [Algebra.Smooth Qbar B] (m : Ideal B)
    [m.IsPrime] : ∃ y : Fin d → B, ∀ b, ∃ h ∉ m, ∃ a : Fin d → B,
      h • KaehlerDifferential.D Qbar B b = ∑ j, a j • KaehlerDifferential.D Qbar B (y j) := by
  let R := Localization.subalgebra.ofField W _ m.primeCompl_le_nonZeroDivisors
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R m
  have : Algebra.IsAlgebraic R W := IsLocalization.isAlgebraic W (nonZeroDivisors R)
  obtain ⟨C', hy, hD⟩ := FirstKind.exists_coordinates_of_span C R m.primeCompl (u := .univ)
    (by rw [Set.image_univ, KaehlerDifferential.span_range_derivation])
  choose y _ hy using hy
  refine ⟨y, fun b => ?_⟩
  choose r hr using fun i => hD i (algebraMap B R b)
  obtain ⟨h, ha⟩ := IsLocalization.exist_integer_multiples_of_finite m.primeCompl r
  choose a ha using ha
  simp only [← IsScalarTower.algebraMap_apply] at hy hr
  have e : KaehlerDifferential.map Qbar Qbar B W (h.1 • KaehlerDifferential.D Qbar B b) =
      KaehlerDifferential.map Qbar Qbar B W (∑ j, a j • KaehlerDifferential.D Qbar B (y j)) := by
    refine Module.eval_apply_injective W (LinearMap.ext fun φ => ?_)
    rw [Module.Dual.eval_apply, Module.Dual.eval_apply]
    simp only [map_sum, LinearMap.map_smul_of_tower, KaehlerDifferential.map_D, hy]
    rw [show φ (KaehlerDifferential.D Qbar W (algebraMap B W b)) = _ from
      C'.derivation_apply (φ.compDer (KaehlerDifferential.D Qbar W)) _, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def (a j), IsScalarTower.algebraMap_apply B R W (a j), ha, hr, mul_comm, ← smul_mul_assoc]
    rfl
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors B) e
  exact ⟨h, h.2, a, Module.Flat.isSMulRegular_of_nonZeroDivisors c.2 hc⟩

open Algebra.TensorProduct in
theorem exists_mul_mem_span {k B : Type} [CommRing k] [CommRing B] [Algebra k B] [Algebra.EssFiniteType k B]
    {m : Ideal B} [m.IsPrime] {y : Fin d → B} (hy : ∀ b, ∃ h ∉ m, ∃ a : Fin d → B,
      h • KaehlerDifferential.D k B b = ∑ j, a j • KaehlerDifferential.D k B (y j)) :
    ∃ u : B ⊗[k] B, lmul' k u ∉ m ∧
      ∀ b, ∃ a : Fin d → B ⊗[k] B, ∑ j, a j * (1 ⊗ₜ y j - y j ⊗ₜ 1) = u * (1 ⊗ₜ b - b ⊗ₜ 1) := by
  let I := KaehlerDifferential.ideal k B
  let N : Ideal (B ⊗[k] B) := .span (Set.range fun j => 1 ⊗ₜ y j - y j ⊗ₜ 1)
  let M := m.comap (lmul' k (S := B))
  let φ := algebraMap (B ⊗[k] B) (Localization.AtPrime M)
  have mem : ∀ (J : Ideal (B ⊗[k] B)) x, φ x ∈ J.map φ ↔ ∃ u ∈ M.primeCompl, u * x ∈ J :=
    IsLocalization.algebraMap_mem_map_algebraMap_iff M.primeCompl _
  have le : I.map φ ≤ N.map φ := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := I.map φ) ((KaehlerDifferential.ideal_fg k B).map φ)
      (le_trans ?_ (IsLocalRing.maximalIdeal_le_jacobson _)) ?_
    · rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono (Ideal.ker_le_comap _)
    rw [smul_eq_mul, ← Ideal.map_mul, ← Ideal.map_sup, ← sq, Ideal.map_le_iff_le_comap]
    refine (KaehlerDifferential.span_range_eq_ideal k B).ge.trans
      (Ideal.span_le.2 (Set.forall_mem_range.2 fun b => ?_))
    obtain ⟨h, hh, a, e⟩ := hy b
    let δ (b : B) : I := ⟨_, KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k b⟩
    have : I.toCotangent (h • δ b) = I.toCotangent (∑ j, a j • δ (y j)) := by
      rw [map_sum]; exact e
    refine (mem _ _).2 ⟨algebraMap B _ h, by simpa [M] using hh, Submodule.mem_sup.2
      ⟨_, ?_, _, I.toCotangent_eq.1 this, (add_sub_cancel _ _).trans (Algebra.smul_def h _)⟩⟩
    rw [Submodule.coe_sum]
    exact sum_mem fun j _ => N.smul_of_tower_mem (a j) (Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨s, hs⟩ := KaehlerDifferential.ideal_fg k B
  choose! u hu huN using fun x (hx : x ∈ s) =>
    (mem N x).1 (le (Ideal.mem_map_of_mem φ (hs.le (Ideal.subset_span hx))))
  have : I ≤ N.colon {∏ x ∈ s, u x} := hs.ge.trans <| Ideal.span_le.2 fun x hx =>
    Submodule.mem_colon_singleton.2 (N.mem_of_dvd (mul_dvd_mul_left x (Finset.dvd_prod_of_mem u hx))
      (mul_comm (u x) x ▸ huN x hx))
  refine ⟨∏ x ∈ s, u x, M.primeCompl.prod_mem hu, fun b => Ideal.mem_span_range_iff_exists_fun.1 ?_⟩
  rw [mul_comm]
  exact Submodule.mem_colon_singleton.1 (this (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k b))

open Algebra.TensorProduct in
theorem exists_bezoutian (B Ω : Type) [CommRing B] [IsDomain B] [Algebra Qbar B] [Algebra B W]
    [IsScalarTower Qbar B W] [IsFractionRing B W] [Algebra.Smooth Qbar B] [Field Ω] [Algebra Qbar Ω]
    {x : Fin d → B} (hx : ∀ i, algebraMap B W (x i) = C.x i) (m : Ideal B) [hm : m.IsPrime] :
    ∃ (y : Fin d → B) (n : ℕ) (f g : Fin n → B), (∃ c ∉ m,
      algebraMap B W (∑ k, f k * g k) * C.jacobian (algebraMap B W ∘ y) = algebraMap B W c) ∧
      ∀ σ τ : B →ₐ[Qbar] Ω, (∀ i, τ (x i) = σ (x i)) → ∑ k, σ (f k) * τ (g k) ≠ 0 → ∀ b, τ b = σ b := by
  obtain ⟨y, hy⟩ := exists_parameters C B m
  obtain ⟨u, hu, ha⟩ := exists_mul_mem_span hy
  choose a ha using ha
  let M := Matrix.of fun i => a (x i)
  obtain ⟨n, f, g, e⟩ := TensorProduct.exists_sum_tmul_eq (u * M.det)
  refine ⟨y, n, f, g, ⟨lmul' Qbar u ^ (d + 1), mt (hm.mem_of_pow_mem _) hu, ?_⟩, fun σ τ h h₀ b => ?_⟩
  · let ι := IsScalarTower.toAlgHom Qbar B W
    let μ := ι.comp (lmul' Qbar)
    have : μ.mapMatrix M * (Matrix.of fun i j => C.D i (algebraMap B W (y j))).transpose = μ u • 1 := by
      ext i k
      let D := TensorProduct.lift ((LinearMap.mul Qbar W).compl₁₂ ι.toLinearMap
        ((C.D k).toLinearMap ∘ₗ ι.toLinearMap))
      have hD : ∀ t b, D (t * (1 ⊗ₜ b - b ⊗ₜ 1)) = μ t * C.D k (algebraMap B W b) := fun t b => by
        induction t with
        | add t t' h h' => simp only [add_mul, map_add, h, h']
        | tmul f g => simp [D, μ, ι, mul_sub]; ring
      have := congrArg D (ha (x i))
      simp only [map_sum, hD, hx, C.D_x, eq_comm (a := k)] at this
      exact this
    have := congrArg Matrix.det this
    rw [Matrix.det_mul, ← μ.map_det, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at this
    rw [show algebraMap B W (∑ k, f k * g k) = μ (u * M.det) by rw [e]; simp [μ, ι], map_mul, mul_assoc,
      map_pow, pow_succ']
    exact congrArg (μ u * ·) this
  · let μ := productMap σ τ
    have hμ : ∀ b, ∑ j, μ (a b j) * (τ (y j) - σ (y j)) = μ u * (τ b - σ b) := fun b => by
      simpa [μ] using congrArg μ (ha b)
    rw [show ∑ k, σ (f k) * τ (g k) = μ (u * M.det) by rw [e]; simp [μ], map_mul, mul_ne_zero_iff,
      μ.map_det] at h₀
    have : ∀ j, τ (y j) - σ (y j) = 0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero h₀.2
      (funext fun i => (hμ (x i)).trans (by simp [h])))
    simpa [this, h₀.1, sub_eq_zero] using (hμ b).symm

variable [Algebra.EssFiniteType Qbar W]

theorem exists_embeddings (Ω : Type) [Field Ω] [Algebra Qbar Ω] [Algebra W Ω] [IsScalarTower Qbar W Ω]
    [IsAlgClosed Ω] : ∃ S : Finset (W →ₐ[Qbar] Ω), IsScalarTower.toAlgHom Qbar W Ω ∈ S ∧
      (∀ σ ∈ S, ∀ i, σ (C.x i) = algebraMap W Ω (C.x i)) ∧
      ∀ b, algebraMap W Ω (trace C.x b) = ∑ σ ∈ S, σ b := by
  have := finiteDimensional C
  have := Different.isSeparable_adjoin C
  let K := IntermediateField.adjoin Qbar (Set.range C.x)
  refine ⟨Finset.univ.map ⟨fun σ : W →ₐ[K] Ω => σ.restrictScalars Qbar, AlgHom.restrictScalars_injective _⟩,
    Finset.mem_map.2 ⟨IsScalarTower.toAlgHom K W Ω, Finset.mem_univ _, rfl⟩,
    Finset.forall_mem_map.2 fun σ _ i => σ.commutes ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩,
    fun b => ?_⟩
  rw [Finset.sum_map]
  exact trace_eq_sum_embeddings (K := K) Ω

theorem jacobian_mem_traceDual {y : Fin d → W} (hy : ∀ i, y i ∈ regular C.x) :
    C.jacobian y ∈ traceDual C.x := by
  refine Different.traceDual_iff.2 fun b hb => ?_
  let Ω := AlgebraicClosure W
  obtain ⟨C', hx, -⟩ := exists_coordinates_extend C Ω
  obtain ⟨S, h₁, hS, htr⟩ := exists_embeddings C Ω
  replace hS : ∀ σ ∈ S, ∀ i, σ (C.x i) = C'.x i := hx ▸ hS
  have hr : ∀ σ ∈ S, σ '' Set.range C.x = Set.range C'.x := fun σ hσ =>
    (Set.range_comp _ _).symm.trans (congrArg _ (funext (hS σ hσ)))
  suffices algebraMap W Ω (trace C.x (b * C.jacobian y)) ∈ Algebra.adjoin Qbar (Set.range C'.x) by
    rw [← hr _ h₁, Algebra.adjoin_image] at this
    obtain ⟨a, ha, e⟩ := this
    exact (algebraMap W Ω).injective e ▸ ha
  refine FirstKind.mem_of_forall_valuation C' (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
    (fun i => Algebra.subset_adjoin ⟨i, rfl⟩) (fun i a ha => ?_) (fun a ha => ?_) fun V hV => ?_
  · obtain ⟨Q, rfl⟩ := Different.mem_adjoin_iff.1 ha
    exact Different.mem_adjoin_iff.2 ⟨_, (derivation_aeval C'.D_x i Q).symm⟩
  · refine mem_adjoin_of_mem_regular C' (mul_mem (IntermediateField.algebra_adjoin_le_adjoin _ _ ha) ?_)
    rw [← hr _ h₁, ← IntermediateField.adjoin_map]
    exact ⟨_, Different.trace_mem, rfl⟩
  have mem : ∀ σ ∈ S, ∀ b ∈ regular C.x, σ b ∈ V := fun σ hσ b hb =>
    FirstKind.mem_of_isIntegral (V := V.comap (σ : W →+* Ω)) (A := Algebra.adjoin Qbar (Set.range C.x))
      (fun a ha => hV _ (by rw [← hr σ hσ, Algebra.adjoin_image]; exact ⟨a, ha, rfl⟩)) hb
  obtain ⟨σ, hσ, max⟩ := S.exists_max_image (fun σ => V.valuation (σ (C.jacobian y))) ⟨_, h₁⟩
  obtain ⟨h, e⟩ := (V.valuation_le_iff _ _).1 (V.valuation.map_sum_le fun τ hτ =>
    (FirstKind.valuation_mul_le _ (mem τ hτ b hb)).trans (max τ hτ))
  refine ⟨σ ∘ y, fun i => mem σ hσ _ (hy i), h, h.2, ?_⟩
  simp only [htr, mul_comm b, map_mul]
  rw [← e, mul_comm, Coordinates.jacobian, σ.map_det]
  refine congrArg (Matrix.det · * _) (Matrix.ext fun i j => ?_)
  simpa [taylorCoeff_single] using (taylorCoeff_map C C' σ (hS σ hσ) (.single i 1) (y j)).symm

theorem mem_traceDual_of_mem_span {δ : W}
    (h : δ ∈ Submodule.span (regular C.x) (C.jacobian '' {y | ∀ i, y i ∈ regular C.x})) :
    δ ∈ traceDual C.x := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨y, hy, rfl⟩ := h; exact jacobian_mem_traceDual C hy
  | zero => exact zero_mem _
  | add _ _ _ _ h h' => exact add_mem h h'
  | smul a δ _ h =>
    rw [Different.traceDual_iff] at h ⊢
    exact fun b hb => (mul_assoc b a δ ▸ h _ (mul_mem hb a.2) :)

theorem mem_of_trace_mul_jacobian_mem (h : Algebra.Smooth Qbar (regular C.x)) {M : Submodule (regular C.x) W}
    {δ : W} (hM : ∀ y : Fin d → W, (∀ i, y i ∈ regular C.x) → ∀ g ∈ regular C.x,
      trace C.x (g * δ) * C.jacobian y ∈ M) : δ ∈ M := by
  by_contra hδ
  obtain ⟨m, hm, le⟩ := (M.colon {δ}).exists_le_maximal (by simpa using hδ)
  have := isFractionRing C
  let Ω := AlgebraicClosure W
  obtain ⟨y, n, f, g, ⟨c, hc, e⟩, off⟩ := exists_bezoutian C (regular C.x) Ω
    (x := fun i => ⟨_, Different.x_mem_regular i⟩) (fun _ => rfl) m
  obtain ⟨S, h₁, hS, htr⟩ := exists_embeddings C Ω
  have key : ∑ k, f k * trace C.x (g k * δ) = algebraMap _ W (∑ k, f k * g k) * δ := by
    apply (algebraMap W Ω).injective
    simp only [map_sum, map_mul, htr, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem _ h₁, Finset.sum_mul]
    · rfl
    intro σ hσ ne
    rw [← Finset.sum_mul]
    exact mul_eq_zero_of_left (not_not.1 fun h₀ => ne (AlgHom.coe_ringHom_injective
      (IsFractionRing.ringHom_ext (A := regular C.x) (off ((IsScalarTower.toAlgHom Qbar W Ω).comp (regular C.x).val)
        (σ.comp (regular C.x).val) (hS σ hσ) h₀)))) _
  refine hc (le (Submodule.mem_colon_singleton.2 ?_))
  rw [Algebra.smul_def, ← e, mul_right_comm, ← key, Finset.sum_mul]
  refine sum_mem fun k _ => ?_
  rw [mul_assoc]
  exact M.smul_mem (f k) (hM _ (fun i => (y i).2) _ (g k).2)

end Duality

variable [Algebra.EssFiniteType Qbar W]

theorem mem_traceDual_iff_mem_span (h : Algebra.Smooth Qbar (regular C.x)) {δ : W} : δ ∈ traceDual C.x ↔
    δ ∈ Submodule.span (regular C.x) (C.jacobian '' {y | ∀ i, y i ∈ regular C.x}) :=
  ⟨fun hδ => Duality.mem_of_trace_mul_jacobian_mem C h fun y hy g hg =>
    Submodule.smul_mem _ (⟨_, Different.adjoin_le_regular (Different.traceDual_iff.1 hδ g hg)⟩ : regular C.x)
      (Submodule.subset_span (Set.mem_image_of_mem C.jacobian (x := y) hy)), Duality.mem_traceDual_of_mem_span C⟩

theorem exists_eq_sum_of_residue_eq_zero (h : Algebra.Smooth Qbar (regular C.x)) {z : Point W}
    (hz : ∀ i, C.x i ∈ z.ring ∧ z (C.x i) = 0) {δ : W} (hδ : δ ∈ traceDual C.x)
    (h₀ : ∀ b ∈ regular C.x, z (trace C.x (b * δ)) = 0) :
    ∃ η : Fin d → W, (∀ i, η i ∈ traceDual C.x) ∧ δ = ∑ i, C.x i * η i := by
  let x : Fin d → regular C.x := fun i => ⟨_, Different.x_mem_regular i⟩
  let J := Submodule.span (regular C.x) (C.jacobian '' {y | ∀ i, y i ∈ regular C.x})
  let M := (Submodule.pi .univ fun _ => J).map (∑ i, x i • LinearMap.proj (R := regular C.x) (φ := fun _ => W) i)
  have hM : ∀ δ, δ ∈ M ↔ ∃ η : Fin d → W, (∀ i, η i ∈ traceDual C.x) ∧ δ = ∑ i, C.x i * η i := fun δ => by
    simp [M, J, x, mem_traceDual_iff_mem_span C h, eq_comm, Algebra.smul_def]
  refine (hM δ).1 (Duality.mem_of_trace_mul_jacobian_mem C h fun y hy g hg => ?_)
  have : ∀ Q : MvPolynomial (Fin d) Qbar,
      (MvPolynomial.aeval C.x Q - algebraMap Qbar W (Q.eval fun i => z (C.x i))) * C.jacobian y ∈ M := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add Q R hQ hR => simpa only [map_add, add_sub_add_comm, add_mul] using add_mem hQ hR
    | mul_X Q i _ =>
      rw [map_mul, map_mul, MvPolynomial.eval_X, (hz i).2, mul_zero, map_zero, sub_zero, mul_assoc]
      refine M.smul_mem ⟨_, Different.adjoin_le_regular (Different.mem_adjoin_iff.2 ⟨Q, rfl⟩)⟩
        ((hM _).2 ⟨fun j => if j = i then C.jacobian y else 0, fun j => ?_, by simp⟩)
      by_cases e : j = i <;> simp [e, Duality.jacobian_mem_traceDual C hy]
  obtain ⟨Q, hQ⟩ := Different.mem_adjoin_iff.1 (Different.traceDual_iff.1 hδ g hg)
  simpa only [← z.value_aeval fun i => (hz i).1, hQ, h₀ g hg, map_zero, sub_zero] using this Q

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
