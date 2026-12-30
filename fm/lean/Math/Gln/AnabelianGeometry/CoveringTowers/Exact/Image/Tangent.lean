import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Adjoint
import Gln.AnabelianGeometry.CoveringTowers.First.ScalarLevel

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open Matrix PowerSeries First.ScalarLevel

section Generation

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Field L] (hι : (Fintype.card ι : L) ≠ 0)

def lieAdjoint : Matrix ι ι L →ₗ[L] Module.End L (traceless ι L) := (sandwich hι).flip 1 - sandwich hι 1

theorem coe_lieAdjoint (x : Matrix ι ι L) (y : traceless ι L) :
    (lieAdjoint hι x y : Matrix ι ι L) = x * y - y * x := by
  simp [lieAdjoint, sandwich_apply, coe_tracelessProjection, trace_mul_comm x]

theorem lieAdjoint_tracelessProjection (x : Matrix ι ι L) :
    lieAdjoint hι (tracelessProjection hι x) = lieAdjoint hι x := by
  simp [coe_tracelessProjection, lieAdjoint]

theorem card_smul_sandwich (x : Matrix ι ι L) : (Fintype.card ι : L) • sandwich hι x 1 =
    ∑ i, ∑ j, lieAdjoint hι (x * single i j 1) * lieAdjoint hι (single j i 1) - x.trace • 1 := by
  have h (z : Matrix ι ι L) : ∑ i, ∑ j, single i j (1 : L) * z * single j i 1 = z.trace • 1 := by
    ext a b
    simp [Matrix.sum_apply, single_apply, ite_and, trace, one_apply]
  have h' (z : Matrix ι ι L) := Finset.sum_comm.trans (h z)
  have hy (y : traceless ι L) (u w : Matrix ι ι L) :
      (lieAdjoint hι (x * u) (lieAdjoint hι w y) : Matrix ι ι L) =
        x * (u * 1 * w) * y - x * (u * y * w) - w * (y * x) * u + y * (w * x * u) := by
    simp only [coe_lieAdjoint]
    noncomm_ring
  refine LinearMap.ext fun y => Subtype.ext ?_
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, Submodule.coe_sub,
    Submodule.coe_sum, hy, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, h, h']
  simp [sandwich_apply, coe_tracelessProjection, mem_traceless.1 y.2, smul_sub, smul_smul, hι,
    trace_mul_comm x]

theorem mem_of_lieAdjoint_mem {A : Subalgebra L (Module.End L (traceless ι L))}
    (h : ∀ x, lieAdjoint hι x ∈ A) (f : Module.End L (traceless ι L)) : f ∈ A := by
  have h₁ (x : Matrix ι ι L) : sandwich hι x 1 ∈ A := by
    rw [← inv_smul_smul₀ hι (sandwich hι x 1), card_smul_sandwich]
    exact A.smul_mem (sub_mem (sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (h _) (h _))
      (A.smul_mem A.one_mem _)) _
  have h₂ (x : traceless ι L) (w : Matrix ι ι L) : ∃ a ∈ A, ∀ y, a y = (w * y).trace • x :=
    ⟨_, A.smul_mem (sub_mem (h₁ (x * w)) (mul_mem (h₁ x) (h₁ w))) (Fintype.card ι : L), fun y => by
      simp [sandwich_apply, coe_tracelessProjection, mul_sub, mul_assoc, tracelessProjection_coe,
        smul_smul, hι]⟩
  choose a ha hy using fun i j => h₂ (f (tracelessProjection hι (single i j 1))) (single j i 1)
  convert A.sum_mem (t := .univ) fun i _ => A.sum_mem (t := .univ) fun j _ => ha i j
  refine LinearMap.ext fun y => ?_
  simp only [LinearMap.sum_apply, hy, trace_single_mul, one_smul, ← map_smul, ← map_sum]
  simp only [smul_single, smul_eq_mul, mul_one, ← matrix_eq_sum_single, tracelessProjection_coe]

private theorem exists_equations {A : Submodule L (Module.End L (traceless ι L))}
    (h : A.comap (lieAdjoint hι ∘ₗ (traceless ι L).subtype) = ⊥) :
    ∃ β : Matrix ι ι L →ₗ[L] Matrix ι ι L →ₗ[L] Matrix ι ι L, (∀ u w, sandwich hι u w ∈ A → β u w = 0) ∧
      ∀ x, β x 1 - β 1 x = Fintype.card ι • x - x.trace • 1 := by
  obtain ⟨P, h₀, h₁⟩ : ∃ P : Module.End L (traceless ι L) →ₗ[L] traceless ι L, (∀ a ∈ A, P a = 0) ∧
      ∀ x : traceless ι L, P (lieAdjoint hι x) = x := by
    rw [← A.ker_mkQ, ← LinearMap.ker_comp] at h
    obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective _ h
    exact ⟨P ∘ₗ A.mkQ, fun a ha => (congrArg P (A.ker_mkQ.ge ha)).trans P.map_zero, LinearMap.congr_fun hP⟩
  refine ⟨(sandwich hι).compr₂ ((Fintype.card ι : L) • (traceless ι L).subtype ∘ₗ P), fun u w h => ?_,
    fun x => ?_⟩
  · simp [h₀ _ h]
  have := congrArg Subtype.val (h₁ (tracelessProjection hι x))
  rw [lieAdjoint_tracelessProjection] at this
  simpa [lieAdjoint, coe_tracelessProjection, smul_sub, smul_smul, hι, ← Nat.cast_smul_eq_nsmul L]
    using congrArg ((Fintype.card ι : L) • ·) this

variable {H : Type} [Group H] (r : H →* Matrix ι ι L) (D : Subgroup H)

theorem span_eq_top_of_lieAdjoint_mem
    (h : (Submodule.span L (adjoint r '' D)).comap (lieAdjoint hι ∘ₗ (traceless ι L).subtype) = ⊤) :
    Submodule.span L (adjoint r '' D) = ⊤ := by
  have hA := Algebra.adjoin_eq_span L (D.toSubmonoid.map (adjoint r) : Set (Module.End L (traceless ι L)))
  rw [Submonoid.closure_eq, Submonoid.coe_map, Subgroup.coe_toSubmonoid] at hA
  rw [← hA, Submodule.eq_top_iff'] at h ⊢
  generalize Algebra.adjoin L (adjoint r '' D) = A at h ⊢
  refine mem_of_lieAdjoint_mem hι (A := A) fun x => ?_
  rw [← lieAdjoint_tracelessProjection]
  exact h (tracelessProjection hι x)

theorem lieAdjoint_adjoint_mem [hD : D.Normal] (e : H) {x : traceless ι L}
    (hx : lieAdjoint hι x ∈ Submodule.span L (adjoint r '' D)) :
    lieAdjoint hι (adjoint r e x) ∈ Submodule.span L (adjoint r '' D) := by
  have h₁ : r e * r e⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h₂ (z : Matrix ι ι L) : r e * (r e⁻¹ * z) = z := by rw [← mul_assoc, h₁, one_mul]
  have hc : lieAdjoint hι (adjoint r e x) =
      LinearMap.mulLeftRight L (adjoint r e, adjoint r e⁻¹) (lieAdjoint hι x) :=
    LinearMap.ext fun y => Subtype.ext (by simp [coe_lieAdjoint, mul_sub, sub_mul, mul_assoc, h₁, h₂])
  rw [hc]
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span _ hx)
  rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
  exact ⟨_, hD.conj_mem n hn e, by simp⟩

end Generation

variable {l F H : Type} [Fintype l] [DecidableEq l] [Field F] [Group H] {L : Type} [Field L]
  [Algebra F⟦X⟧ L] [IsFractionRing F⟦X⟧ L]

omit [DecidableEq l] in
private theorem eventually_pow_smul_eq (z : Matrix l l L) :
    ∀ᶠ a : ℕ in Filter.atTop, ∃ y : Matrix l l F⟦X⟧, y.map (algebraMap _ L) = (X ^ a : F⟦X⟧) • z := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors F⟦X⟧)
    fun i : l × l => z i.1 i.2
  choose y hy using hd
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.coe_ne_zero d)
    X_irreducible
  filter_upwards [Filter.eventually_ge_atTop m] with a ha
  obtain ⟨k, hk⟩ := hm.dvd.trans (pow_dvd_pow X ha)
  exact ⟨.of fun i j => y (i, j) * k, Matrix.ext fun i j => by
    simp only [map_apply, of_apply, map_mul, hy, hk, Matrix.smul_apply, Algebra.smul_def]; ring⟩

private theorem smul_differential_eq {R A V : Type} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup V]
    [Module R V] (β : A →ₗ[R] A →ₗ[R] V) (h₁ : β 1 1 = 0) {c π : R} {u w B : A} (hu : u = c • 1 + π • B)
    (hw : u * w = 1) (h0 : β u w = 0) :
    π • (β B 1 - β 1 B) = π • π • (β B (B * w) - β 1 (B * (B * w))) := by
  have e₁ := congrArg (β 1) hw
  have e₂ := congrArg (β B) hw
  have e₃ := congrArg (fun y => β 1 (B * y)) hw
  simp only [hu, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, h₁] at e₁ e₂ e₃ h0
  linear_combination (norm := module) c • h0 - c • e₁ - π • (e₂ - e₃)

private theorem eventually_mem_level_succ (hl : (Fintype.card l : F) ≠ 0) (σ : H →* Matrix l l F⟦X⟧)
    (β : Matrix l l F⟦X⟧ →ₗ[F⟦X⟧] Matrix l l F⟦X⟧ →ₗ[F⟦X⟧] Matrix l l L) (h₁ : β 1 1 = 0)
    (hβ : ∀ B, β B 1 - β 1 B = (Fintype.card l • B - B.trace • 1).map (algebraMap _ L)) :
    ∀ᶠ a in Filter.atTop, ∀ e ∈ level σ (a + 1), β (σ e) (σ e⁻¹) = 0 → e ∈ level σ (a + 2) := by
  let i : Matrix l l F⟦X⟧ →ₗ[F⟦X⟧] Matrix l l L := (Algebra.linearMap _ L).mapMatrix
  let b := stdBasis F⟦X⟧ l l
  filter_upwards [Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun k =>
    eventually_pow_smul_eq (F := F) (β (b j) (b k))] with a ha
  have hi (u w : Matrix l l F⟦X⟧) : (X ^ a : F⟦X⟧) • β u w ∈ LinearMap.range i :=
    (Submodule.Quotient.mk_eq_zero _).1 <| LinearMap.congr_fun₂
      (LinearMap.ext_basis (B := ((X ^ a : F⟦X⟧) • β).compr₂ (LinearMap.range i).mkQ) (B' := 0) b b
        fun j k => (Submodule.Quotient.mk_eq_zero _).2 (ha j k)) u w
  rintro e ⟨c, B, he⟩ h0
  obtain ⟨z, hz⟩ := sub_mem (hi B (B * σ e⁻¹)) (hi 1 (B * (B * σ e⁻¹)))
  have hB : i (Fintype.card l • B - B.trace • 1) = i ((X : F⟦X⟧) • z) := by
    have := smul_differential_eq β h₁ he (by rw [← map_mul, mul_inv_cancel, map_one]) h0
    rw [map_smul i, hz, ← smul_sub, smul_smul, ← pow_succ']
    refine (hβ B).symm.trans (smul_right_injective _ (IsFractionRing.to_map_eq_zero_iff (K := L) |>.not.2
      (pow_ne_zero (a + 1) (X_ne_zero (R := F)))) ?_)
    simpa only [algebraMap_smul] using this
  have := congrArg reduce (Matrix.map_injective (IsFractionRing.injective F⟦X⟧ L) hB)
  simp only [map_sub, map_nsmul, reduce_smul, map_one, constantCoeff_X, zero_smul, sub_eq_zero] at this
  refine mem_level_succ he (d := (Fintype.card l : F)⁻¹ * constantCoeff B.trace) ?_
  rw [mul_smul, ← this, ← Nat.cast_smul_eq_nsmul F, inv_smul_smul₀ hl]

variable {σ : H →* Matrix (l ⊕ l) (l ⊕ l) F⟦X⟧}

theorem exists_lieAdjoint_mem (hl : (Fintype.card (l ⊕ l) : F) ≠ 0)
    (hfull : ∀ v a, ∃ (e : H) (c : F), reduce (σ e) = c • Symplectic.transvection v a)
    (hL : (Fintype.card (l ⊕ l) : L) ≠ 0) {D : Subgroup H} (hD : IsNonscalar σ D)
    {A : Submodule L (Module.End L (traceless (l ⊕ l) L))} (hA : ∀ e ∈ D, adjoint (baseChange L σ) e ∈ A) :
    A.comap (lieAdjoint hL ∘ₗ (traceless _ L).subtype) ≠ ⊥ := by
  intro h
  obtain ⟨b, hb₀, hb₁⟩ := exists_equations hL h
  let i := (Algebra.ofId F⟦X⟧ L).mapMatrix (m := l ⊕ l)
  let β := (b.restrictScalars₁₂ F⟦X⟧ F⟦X⟧).compl₁₂ i.toLinearMap i.toLinearMap
  have h0 (e : H) (he : e ∈ D) : β (σ e) (σ e⁻¹) = 0 :=
    hb₀ (baseChange L σ e) (baseChange L σ e⁻¹) (by rw [sandwich_eq_adjoint]; exact hA e he)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 <|
    eventually_mem_level_succ hl σ β (by simpa using h0 1 D.one_mem) fun B => by
      change b (i B) (i 1) - b (i 1) (i B) = i _
      rw [map_sub i, map_nsmul i, map_smul i, map_one i, hb₁, ← algebraMap_smul L B.trace,
        AddMonoidHom.map_trace]
      rfl
  have hdeep (a : ℕ) : ∃ D' ≤ D, IsNonscalar σ D' ∧ D' ≤ level σ (a + 1) := by
    induction a with
    | zero => exact ⟨D, le_rfl, hD, hD.le_level⟩
    | succ a ih =>
      obtain ⟨D', h₁, h₂, h₃⟩ := ih
      exact ⟨_, D'.commutator_le_self.trans h₁, h₂.commutator hl hfull,
        (commutator_le_level h₃).trans (level_antitone (by omega))⟩
  obtain ⟨D', h₁, h₂, h₃⟩ := hdeep m
  obtain ⟨_ | a, ha, h₄, h₅⟩ := h₂.exists_level
  · exact ha rfl
  obtain hma | hma := le_or_gt m a
  · exact h₅ fun e he => hm a hma e (h₄ he) (h0 e (h₁ he))
  · exact h₅ (h₃.trans (level_antitone (by omega)))

theorem span_adjoint_eq_top (hl : (Fintype.card (l ⊕ l) : F) ≠ 0)
    (hfull : ∀ v a, ∃ (e : H) (c : F), reduce (σ e) = c • Symplectic.transvection v a)
    (h : ∀ W : Submodule L (traceless (l ⊕ l) L),
      (∀ e, ∀ x ∈ W, adjoint (baseChange L σ) e x ∈ W) → W = ⊥ ∨ W = ⊤)
    {D : Subgroup H} (hD : IsNonscalar σ D) : Submodule.span L (adjoint (baseChange L σ) '' D) = ⊤ := by
  have hL : (Fintype.card (l ⊕ l) : L) ≠ 0 := by
    rwa [← map_natCast ((algebraMap F⟦X⟧ L).comp C), map_ne_zero]
  have := hD.normal
  exact span_eq_top_of_lieAdjoint_mem hL _ D <| (h _ fun e _ => lieAdjoint_adjoint_mem hL _ D e).resolve_left <|
    exists_lieAdjoint_mem hl hfull hL hD fun e he => Submodule.subset_span ⟨e, he, rfl⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
