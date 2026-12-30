import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Admissible

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Covers

variable {A B G : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Group G] [Fintype G] {n g : ℕ}
  {W : Cover G n A} {Δ : Polynomial A} (φ : A →+* B) {M : Submodule A (Series G n A)}

namespace Nodal

variable (W) in
theorem dualizing_pow_map (m : ℕ) : (W.map φ).dualizing ^ m = .span B (Series.map φ '' ↑(W.dualizing ^ m)) := by
  rw [(W.dualizing_map φ).eq_span, Submodule.span_pow, ← Set.image_pow, Submodule.pow_eq_span_pow_set]
  exact le_antisymm (Submodule.span_mono (Set.image_mono Submodule.subset_span))
    (Submodule.span_le.2 (Submodule.image_span_subset_span (Series.mapₛₗ φ) _))

theorem mul_mem_dualizing_pow {m : ℕ} (hm : 1 ≤ m) {f w : Series G n A} (hf : f ∈ W.dualizing ^ m) (hw : w ∈ W.ring) :
    f * w ∈ W.dualizing ^ m := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pow_succ] at hf ⊢
  exact Submodule.mul_induction_on hf (fun a ha b hb => mul_assoc a b w ▸ Submodule.mul_mem_mul ha (dualizing_mul hb hw))
    fun a b ha hb => add_mul a b w ▸ add_mem ha hb

theorem smul_mem_differentials (γ : G) {m : ℕ} {f : Series G n A} (hf : f ∈ W.differentials m) :
    γ • f ∈ W.differentials m := by
  refine ⟨?_, fun _ => hf.2 _⟩
  have : W.dualizing.map (MulSemiringAction.toAlgHom A (Series G n A) γ).toLinearMap ≤ W.dualizing :=
    Submodule.map_le_iff_le_comap.2 fun _ => smul_dualizing γ
  exact (Submodule.map_pow ..).trans_le (pow_le_pow_left' this m) ⟨f, hf.1, rfl⟩

theorem average_mem_differentials {m : ℕ} {f : Series G n A} (hf : f ∈ W.differentials m) : average f ∈ W.differentials m := by
  rw [average_apply]; exact Submodule.smul_mem _ _ (sum_mem fun γ _ => smul_mem_differentials γ hf)

theorem hasProjection_dualizing_pow (h : W.IsAdmissible Δ) {m : ℕ} (hm : 1 ≤ m) : HasProjection (W.dualizing ^ m) := by
  obtain ⟨ρ, l, hρ, hl⟩ := hasProjection_ring W
  have e : W.dualizing ^ m * (W.ring.toSubmodule / W.dualizing) ^ m = W.ring.toSubmodule := by
    rw [← mul_pow, h.dualizing_mul_div, W.ring.isIdempotentElem_toSubmodule.pow_eq (by omega)]
  suffices ∀ u ∈ W.ring, ∃ (σ : Series G n A →ₗ[A] Series G n A) (l : ℤ), (∀ f, σ f ∈ W.dualizing ^ m) ∧
      (∀ f ∈ W.dualizing ^ m, σ f = u * f) ∧ ∀ f ∈ degreeLE G n A l, σ f = 0 from
    let ⟨σ, l, a, b, c⟩ := this 1 W.ring.one_mem; ⟨σ, l, ⟨a, by simpa using b⟩, c⟩
  refine fun u hu => Submodule.mul_induction_on (e.ge hu) (fun a ha b hb => ?_) ?_
  · obtain ⟨d, hd⟩ := exists_mem_degreeLE b
    refine ⟨.mulLeft A a ∘ₗ ρ ∘ₗ .mulRight A b, l - d, fun f => mul_mem_dualizing_pow hm ha (hρ.map_mem _),
      fun f hf => ?_, fun f hf => ?_⟩ <;> change a * ρ (f * b) = _
    · rw [hρ.map_id _ (e.le (Submodule.mul_mem_mul hf hb))]; ring
    · rw [hl _ (by simpa using mul_mem_degreeLE hf hd), mul_zero]
  · rintro u v ⟨σ, l, a, b, c⟩ ⟨σ', l', a', b', c'⟩
    exact ⟨σ + σ', min l l', fun f => add_mem (a f) (a' f), fun f hf => by simp [b f hf, b' f hf, add_mul],
      fun f hf => by simp [c f (degreeLE_mono (min_le_left ..) hf), c' f (degreeLE_mono (min_le_right ..) hf)]⟩

theorem hasProjection_inf {N : Submodule A (Series G n A)} {N' : Submodule B (Series G n B)} (h : HasProjection M)
    (hN : ∀ f ∈ N, Series.map φ f ∈ N') (σ : Series G n A →ₗ[A] Series G n A) (σ' : Series G n B →ₗ[B] Series G n B)
    (h₁ : ∀ f ∈ M, σ f ∈ M ⊓ N) (h₂ : ∀ f ∈ N, σ f = f) (h₃ : ∀ f ∈ N', σ' f = f)
    (h₄ : ∀ f, σ' (Series.map φ f) = Series.map φ (σ f)) :
    HasProjection (M ⊓ N) ∧ .span B (Series.map φ '' M) ⊓ N' = .span B (Series.map φ '' ↑(M ⊓ N)) := by
  have ⟨ρ, l, hρ, hl⟩ := h
  refine ⟨⟨σ ∘ₗ ρ, l, ⟨fun f => h₁ _ (hρ.map_mem f), fun f hf => by simp [hρ.map_id f hf.1, h₂ f hf.2]⟩,
    fun f hf => by simp [hl f hf]⟩, le_antisymm (fun f hf => ?_) (Submodule.span_le.2 <| Set.forall_mem_image.2 fun f hf =>
      ⟨Submodule.subset_span ⟨f, hf.1, rfl⟩, hN f hf.2⟩)⟩
  rw [← h₃ f hf.2]
  refine Covers.apply_mem (h.isBaseChangeOf rfl) σ' _ (fun f hf => ?_) hf.1
  exact Submodule.subset_span ⟨_, h₁ f hf, (h₄ f).symm⟩

theorem hasProjection_inf_degreeLE (h : HasProjection M) {l : ℤ} (hl : M ⊔ degreeLE G n A l = ⊤) :
    HasProjection (M ⊓ degreeLE G n A l) ∧
      .span B (Series.map φ '' M) ⊓ degreeLE G n B l = .span B (Series.map φ '' ↑(M ⊓ degreeLE G n A l)) := by
  have (i : G × Fin n) (j : ℤ) : ∃ v : M, (-l ≤ j → v = 0) ∧ monomialAt i j - v.1 ∈ degreeLE G n A l := by
    by_cases e : -l ≤ j
    · exact ⟨0, by simp [monomialAt_mem_degreeLE i e]⟩
    obtain ⟨v, hv, w, hw, H⟩ := Submodule.mem_sup.1 (hl.ge (Submodule.mem_top (x := monomialAt i j)))
    exact ⟨⟨v, hv⟩, by simp [e, ← H, hw]⟩
  choose v h₀ hv using this
  obtain ⟨σ, a, b⟩ := exists_linearMap (B := A) v h₀
  obtain ⟨σ', a', b'⟩ := exists_linearMap_map ((Series.mapₛₗ φ).comp (M.subtype ∘ₗ σ)) (m := l) fun f hf => by simp [a f hf]
  refine hasProjection_inf φ h (fun _ => map_mem_degreeLE φ) (.id - M.subtype ∘ₗ σ) (.id - σ')
    (fun f hf => ⟨sub_mem hf (σ f).2, ?_⟩) (by simpa) (by simpa) (by simp [b'])
  exact mem_of_monomialAt_mem (M := (degreeLE G n A l).comap (.id - M.subtype ∘ₗ σ)) (m := l)
    (fun f hf => by simpa [a f hf]) (fun i j => by simpa [b] using hv i j) f

open Point Gluing in
theorem eq_zero_of_mul_dualizing_pow {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {W : Cover G n k} {Δ : Polynomial k}
    (h : W.IsStable g Δ) {m r : ℕ} (hm : r * (Fintype.card G * n) < m) {f : Series G n k}
    (hd : f ∈ degreeLE G n k (2 * m + r)) (hf : ∀ η ∈ W.dualizing, f * η ^ m ∈ W.ring) : f = 0 := by
  classical
  obtain ⟨E, _, _, _, _, _, j, hj⟩ := exists_functionRing W
  obtain ⟨X, H, hX⟩ := h.exists_models j hj
  obtain ⟨f, rfl⟩ := H.exists_of_mem_ring (w := f) (by simpa using hf 1 (W.ring_le_dualizing W.ring.one_mem))
  rw [eq_zero_of_degree_neg (f := f) (fun c => ∑ v ∈ c.part (Finset.univ.map j.pole), .single v r - m • X.divisor j.x c)
    (fun c => ?_) fun P => ?_, map_zero]
  · have : (c.part (Finset.univ.map j.pole)).card ≤ Fintype.card G * n :=
      (Finset.card_preimage ..).trans_le ((Finset.card_filter_le ..).trans (by simp))
    simp only [map_sub, map_sum, Finsupp.degree_single, Finset.sum_const, map_nsmul, degree_divisor j.isNonconstant, nsmul_eq_mul]
    zify at this hm
    nlinarith [hX.degree_pos c]
  suffices f ∈ P.stalk ((if P ∈ Finset.univ.map j.pole then r else 0) - m * X.canonical j.x P) by
    simpa [Finsupp.single_apply] using this
  obtain fin | ⟨i, rfl⟩ := j.finite_or_pole P
  · obtain ⟨η, a, b, -⟩ := H.exists_generator_at fin
    exact mem_of_le ((mul_mem_iff (valuation_pow b m)).1 (j.mem_stalk_of_mem_ring (by simpa using hf _ a) fin))
      (by split_ifs <;> omega)
  · exact mem_of_le (j.expand_mem_degreeLE.1 hd i) (by simp [H.canonical_pole]; omega)

open TensorProduct in
theorem finrank_of_isBaseChangeOf {K : Type} [Field K] [Algebra A K] {N : Submodule K (Series G n K)}
    (h : IsBaseChangeOf N (algebraMap A K) M) : Module.finrank K (K ⊗[A] M) = Module.finrank K N := by
  let := Module.compHom (Series G n K) (algebraMap A K)
  have : IsScalarTower A K (Series G n K) := .of_compHom ..
  let F : M →ₗ[A] Series G n K := ⟨⟨fun f => Series.map (algebraMap A K) f, by simp⟩, fun a f => map_const_smul _ a f.1⟩
  have range : LinearMap.range (F.liftBaseChange K) = N := by
    rw [LinearMap.range_liftBaseChange, h.eq_span, Set.image_eq_range]; rfl
  suffices Function.Injective (F.liftBaseChange K) by rw [← range, LinearMap.finrank_range_of_inj this]
  refine (injective_iff_map_eq_zero _).2 fun y hy => (Module.forall_dual_apply_eq_zero_iff K y).1 fun l => ?_
  obtain ⟨l', hl⟩ := h.exists_extension ⟨⟨fun f => l (1 ⊗ₜ f), by simp [tmul_add]⟩, by simp [Algebra.smul_def]⟩
  obtain ⟨l', rfl⟩ := LinearMap.exists_extend l'
  have : l' ∘ₗ F.liftBaseChange K = l := by
    ext f; simpa [F] using hl f (h.eq_span.ge (Submodule.subset_span ⟨f, f.2, rfl⟩))
  simp [← this, hy]

end Nodal

namespace Cover.IsStable
open Nodal

theorem dualizing_pow_sup (h : W.IsStable g Δ) {m r : ℕ} (hm : r * (Fintype.card G * n) + 2 ≤ m) :
    W.dualizing ^ m ⊔ degreeLE G n A (-2 * m - r) = ⊤ := by
  obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  refine Submodule.eq_top_iff'.2 fun f => by_contra fun hf => ?_
  obtain ⟨p, _, hp⟩ := Ideal.exists_le_maximal
    ((W.dualizing ^ (m + 1) ⊔ degreeLE G n A (-2 * ↑(m + 1) - r)).comap (LinearMap.toSpanSingleton A _ f))
    (by rwa [Ideal.ne_top_iff_one, Submodule.mem_comap, LinearMap.toSpanSingleton_apply_one])
  obtain ⟨k, _, _, t, ht⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (t : A →+* k), ∀ a ∈ p, t a = 0 :=
    ⟨AlgebraicClosure p.ResidueField, _, inferInstance, (algebraMap p.ResidueField _).comp (algebraMap ..), by simp⟩
  have := charZero_of_injective_ringHom (t.comp (algebraMap ℚ A)).injective
  refine (exists_of_orthogonal_eq_bot W (t := t) ?_ fun w hw => ?_).elim fun a ha => ha.1 (ht a (hp (ha.2 f)))
  · rw [orthogonal_sup, orthogonal_degreeLE (m := 2 * m + r) (by omega), Submodule.eq_bot_iff]
    refine fun f hf => eq_zero_of_mul_dualizing_pow (h.map t) (by omega) hf.2 fun η hη => (mem_ring_iff _).2 fun a ha => ?_
    rw [mul_rotate']
    exact (dualizing_pow_map W t (m + 1)).trans_le (c := LinearMap.ker (Series.residue ∘ₗ LinearMap.mulLeft k f))
      (Submodule.span_le.2 (Set.forall_mem_image.2 hf.1)) (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ hη m) ha)
  · simpa using mul_mem_dualizing_pow m.succ_pos (Submodule.pow_mem_pow _ (W.ring_le_dualizing W.ring.one_mem) _) hw

open Polynomial in
theorem dualizing_pow_eq (h : W.IsStable g Δ) {m r : ℕ} (hm : (r + 1) * (Fintype.card G * n) + 2 ≤ m) :
    (poly : A[X] →ₐ[A] Series G n A).range.toSubmodule * (W.dualizing ^ m ⊓ Series.degreeLE G n A (-2 * m - r)) =
      W.dualizing ^ m := by
  have mem (p : A[X]) {f} (hf : f ∈ W.dualizing ^ m) : poly p * f ∈ W.dualizing ^ m :=
    mul_comm f _ ▸ mul_mem_dualizing_pow (by omega) hf (W.poly_mem p)
  refine le_antisymm (Submodule.mul_le.2 fun _ ⟨p, hp⟩ f hf => hp ▸ mem p hf.1) fun f hf => ?_
  obtain ⟨d, hd⟩ : ∃ d : ℕ, f ∈ Series.degreeLE G n A (-2 * m - r + d) :=
    let ⟨d, hd⟩ := exists_mem_degreeLE f; ⟨d + 2 * m + r, Series.degreeLE_mono (by omega) hd⟩
  induction d generalizing f with
  | zero => exact one_mul f ▸ Submodule.mul_mem_mul (Subalgebra.one_mem _) ⟨hf, by simpa using hd⟩
  | succ d ih =>
    obtain ⟨f, rfl⟩ := (isUnit_coord.pow (d + 1)).dvd (a := f)
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 ((h.dualizing_pow_sup hm).ge (Submodule.mem_top (x := f)))
    rw [coord_pow_mul_mem_degreeLE, add_sub_cancel_right, Submodule.add_mem_iff_left _ (Series.degreeLE_mono (by omega) hw)] at hd
    rw [mul_add, Submodule.add_mem_iff_right _ (by simpa using mem (X ^ (d + 1)) hv)] at hf
    rw [mul_add]
    exact add_mem (Submodule.mul_mem_mul ⟨X ^ (d + 1), by simp⟩ ⟨hv, hd⟩)
      (ih _ hf (coord_pow_mul_mem_degreeLE.2 (Series.degreeLE_mono (by omega) hw)))

theorem hasProjection_differentials (h : W.IsStable g Δ) {m : ℕ} (hm : 2 ≤ m) :
    HasProjection (W.differentials m) ∧ (W.map φ).differentials m = .span B (Series.map φ '' W.differentials m) := by
  simp only [differentials, dualizing_pow_map]
  exact hasProjection_inf_degreeLE φ (hasProjection_dualizing_pow h.toIsAdmissible (by omega))
    (by simpa using h.dualizing_pow_sup (m := m) (r := 0) (by omega))

theorem hasProjection_quadratic (h : W.IsStable g Δ) :
    HasProjection W.quadratic ∧ (W.map φ).quadratic = .span B (Series.map φ '' W.quadratic) := by
  let := (φ.comp (algebraMap ℚ A)).toAlgebra
  obtain ⟨a, b⟩ := h.hasProjection_differentials φ le_rfl
  simp only [quadratic, b]
  exact hasProjection_inf φ a (fun _ => map_mem_invariants φ) average average
    (fun f hf => ⟨average_mem_differentials hf, average_mem_invariants f⟩) (fun _ => average_eq) (fun _ => average_eq)
    fun f => (map_average φ f).symm

theorem differentials_map (h : W.IsStable g Δ) {m : ℕ} (hm : 2 ≤ m) :
    Module.Finite A (W.differentials m) ∧ Module.Projective A (W.differentials m) ∧
      IsBaseChangeOf ((W.map φ).differentials m) φ (W.differentials m) :=
  let ⟨a, b⟩ := h.hasProjection_differentials φ hm
  and_assoc.1 ⟨a.finite_projective inf_le_right, a.isBaseChangeOf b⟩

theorem quadratic_map (h : W.IsStable g Δ) :
    Module.Finite A W.quadratic ∧ Module.Projective A W.quadratic ∧
      IsBaseChangeOf (W.map φ).quadratic φ W.quadratic :=
  let ⟨a, b⟩ := h.hasProjection_quadratic φ
  and_assoc.1 ⟨a.finite_projective (inf_le_left.trans inf_le_right), a.isBaseChangeOf b⟩

end Cover.IsStable
end MainClauses.AnabelianReciprocity.Forms.Moduli
