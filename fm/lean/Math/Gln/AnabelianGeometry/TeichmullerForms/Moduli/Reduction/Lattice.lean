import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Laurent
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.CoverBasic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
open Series
open Polynomial hiding coeff map map_mul map_add map_sub map_zero map_one map_pow map_sum map_smul coeff_map map_map

variable {G : Type} [Group G] [Fintype G] {n : ℕ}

section ring
variable {A B : Type} [CommRing A] [CommRing B]

omit [Fintype G] in
theorem eq_zero_of_mem_degreeLE {W : Cover G n A} {f : Series G n A} (hf : f ∈ W.ring)
    (h : f ∈ degreeLE G n A (-1)) : f = 0 :=
  let ⟨_, _, hρ, h₀, _⟩ := W.exists_projection
  (hρ.map_id f hf).symm.trans (h₀ f h)

theorem exists_universal_projection (W : Cover G n A) (u : Series G n A) : ∃ w ∈ W.ring,
    ∀ (B : Type) [CommRing B] (φ : A →+* B), ∀ f ∈ (W.map φ).ring, map φ u - f ∈ degreeLE G n B (-1) → map φ w = f := by
  obtain ⟨ρ, _, hρ, h₀, -⟩ := W.exists_projection
  refine ⟨ρ u, hρ.map_mem u, fun B _ φ f hf h => ?_⟩
  obtain ⟨ρ', hρ', h₀', e, -⟩ := exists_isProj_map hρ h₀ φ
  rw [← sub_eq_zero, ← h₀' _ h, map_sub, e, hρ'.map_id f ((W.ring_map φ).eq_span ▸ hf)]

theorem idempotent_mem [IsDomain A] [IsNoetherianRing A] [Nontrivial B] {W : Cover G n A} {φ : A →+* B}
    {e : Series G n A} (he : e * e = e) (h : map φ e ∈ (W.map φ).ring) : e ∈ W.ring := by
  obtain ⟨w, hw, H⟩ := exists_universal_projection W e
  let J : Ideal A := .span {a | ∃ i l, coeff i l (w - e) = a}
  have mem (i l) : coeff i l (w - e) ∈ J := Ideal.subset_span ⟨i, l, rfl⟩
  have key (B : Type) [CommRing B] (φ : A →+* B) (h : map φ e ∈ (W.map φ).ring) : J ≤ RingHom.ker φ :=
    Ideal.span_le.2 fun _ ⟨i, l, ha⟩ => by
      simpa [← ha, sub_eq_zero] using congrArg (coeff i l) (H B φ _ h (by simp))
  have h₂ : map (Ideal.Quotient.mk (J * J)) ((w - e) * (w - e)) = 0 := Series.ext fun i l => by
    obtain ⟨m, hm⟩ := exists_coeff_eq_zero (w - e) i
    rw [coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem, coeff_mul_eq_sum hm hm]
    exact sum_mem fun _ _ => Ideal.mul_mem_mul (mem _ _) (mem _ _)
  have : J ≤ J * J := by
    refine (key _ (Ideal.Quotient.mk (J * J)) ?_).trans Ideal.mk_ker.le
    have : e = (3 • w ^ 2 - 2 • w ^ 3) + (w - e) * (w - e) * (2 * w + 4 * e - 3) := by
      simp only [nsmul_eq_mul]; push_cast
      linear_combination (6 * w - 4 * e - 1) * he
    rw [congrArg (map _) this, map_add, map_mul, h₂, zero_mul, add_zero]
    exact W.map_mem _ (sub_mem (nsmul_mem (pow_mem hw _) _) (nsmul_mem (pow_mem hw _) _))
  rcases (J.isIdempotentElem_iff_eq_bot_or_top (IsNoetherian.noetherian _)).1
    (le_antisymm Ideal.mul_le_left this) with hJ | hJ
  · rwa [← show w = e from Series.ext fun i l => by simpa [hJ, sub_eq_zero] using mem i l]
  · exact (RingHom.ker_ne_top φ (top_unique (hJ ▸ key B φ h))).elim

omit [Group G] [Fintype G] in
theorem coeff_algebraMap_eq (i l) (a : A) : coeff i l (algebraMap A (Series G n A) a) = if l = 0 then a else 0 := by
  simp [Algebra.algebraMap_eq_smul_one, coeff_one_eq]

omit [Group G] [Fintype G] in
theorem algebraMap_mem_degreeLE (a : A) : algebraMap A _ a ∈ degreeLE G n A 0 := fun i l hl => by
  rw [coeff_algebraMap_eq, ite_eq_right (by omega)]

omit [Group G] [Fintype G] in
theorem mem_degreeLE_sub_one {f : Series G n A} {m : ℤ} (hf : f ∈ degreeLE G n A m) (h : ∀ i, coeff i (-m) f = 0) :
    f ∈ degreeLE G n A (m - 1) := fun i l hl =>
  (eq_or_ne (-m) l).elim (· ▸ h i) fun _ => hf i l (by omega)

theorem connected_map (k : Type) [Field k] [CharZero k] [Algebra k A] [IsDomain A] [Nontrivial B] {W : Cover G n A}
    {η : A →+* B} (h : (W.map η).ring.toSubmodule ⊓ degreeLE G n B 0 = 1) (K : Type) [Field K] (t : A →+* K) :
    (W.map t).ring.toSubmodule ⊓ degreeLE G n K 0 = 1 := by
  classical
  refine le_antisymm (fun f ⟨hf, h₀⟩ => ?_)
    (Submodule.one_le.2 ⟨(W.map t).ring.one_mem, by simpa using algebraMap_mem_degreeLE (G := G) (n := n) (1 : K)⟩)
  rcases isEmpty_or_nonempty (G × Fin n) with _ | ⟨⟨i₀⟩⟩
  · exact Submodule.mem_one.2 ⟨0, ext_sheet isEmptyElim⟩
  have ev (p : K[X]) : aeval f p ∈ degreeLE G n K 0 ∧ ∀ i, coeff i 0 (aeval f p) = p.eval (coeff i 0 f) := by
    induction p using Polynomial.induction_on with
    | C a => simp [algebraMap_mem_degreeLE, coeff_algebraMap_eq]
    | add p q hp hq => simp [add_mem hp.1 hq.1, hp.2, hq.2]
    | monomial m a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
      exact ⟨mul_mem_degreeLE ih.1 h₀, fun i => (coeff_mul_of_mem_degreeLE ih.1 h₀ i).trans (by
        rw [neg_zero, ih.2, eval_mul_X])⟩
  have mem (p : K[X]) : aeval f p ∈ (W.map t).ring :=
    Algebra.adjoin_singleton_le hf (aeval_mem_adjoin_singleton K f)
  have zero (p : K[X]) (hp : ∀ i, p.eval (coeff i 0 f) = 0) : aeval f p = 0 :=
    eq_zero_of_mem_degreeLE (mem p) (mem_degreeLE_sub_one (ev p).1 fun i => ((ev p).2 i).trans (hp i))
  obtain ⟨p, hp⟩ := (exists_eval_eq_iff (fun i => coeff i 0 f)
    fun i => if coeff i 0 f = coeff i₀ 0 f then 1 else 0).2 fun i j e => by simp only [e]
  obtain ⟨R, W, hR, rfl⟩ := W.exists_fg k
  have := isNoetherianRing_of_fg hR
  let e : Series G n R := Series.mk fun i => if coeff i 0 f = coeff i₀ 0 f then 1 else 0
  have ce (i l) : coeff i l e = if coeff i 0 f = coeff i₀ 0 f ∧ l = 0 then 1 else 0 := by
    rw [coeff_apply, sheet_mk]; split_ifs <;> simp_all
  have : e ∈ W.ring := idempotent_mem (φ := t.comp (algebraMap R A)) (ext_sheet fun i => by simp +contextual [e]) <| by
    rw [← W.map_map]
    convert mem p
    ext i l
    have h₁ := congrArg (sheet i) (zero (p * (p - 1)) fun i => by rw [eval_mul, eval_sub, hp]; split_ifs <;> simp)
    have h₂ := ((ev p).2 i).trans (hp i)
    simp only [map_mul, map_sub, map_one, map_zero, mul_eq_zero, sub_eq_zero] at h₁
    rw [coeff_apply] at h₂
    rw [coeff_map, ce, coeff_apply i l]
    rcases h₁ with h₁ | h₁ <;> rw [h₁] at h₂ ⊢ <;> split_ifs at h₂ with h₃ <;> simp [h₃] at h₂ ⊢
  obtain ⟨c, hc⟩ := Submodule.mem_one.1 (h.le ⟨Cover.map_mem _ _ (W.map_mem _ this), fun i l hl => by
    simp [ce, show l ≠ 0 by omega]⟩)
  refine Submodule.mem_one.2 ⟨coeff i₀ 0 f, ?_⟩
  have := zero (C (coeff i₀ 0 f) - X) fun i => by
    have := (coeff_algebraMap_eq i 0 c).trans (coeff_algebraMap_eq i₀ 0 c).symm
    by_cases e : coeff i 0 f = coeff i₀ 0 f
    · simp [e]
    · simp [hc, ce, e] at this
  simpa [sub_eq_zero] using this

omit [Group G] in
theorem exists_isProj [IsDomain A] [ValuationRing A] {M : Submodule A (Series G n A)} {m : ℕ}
    (h₀ : Disjoint M (degreeLE G n A (-1))) (h₁ : ∀ f, f ∈ M ⊔ degreeLE G n A m)
    (h₂ : ∀ c : A, c ≠ 0 → ∀ f, c • f ∈ M ⊔ degreeLE G n A (-1) → f ∈ M ⊔ degreeLE G n A (-1)) :
    ∃ ρ : Series G n A →ₗ[A] Series G n A,
      LinearMap.IsProj M ρ ∧ (∀ f ∈ degreeLE G n A (-1), ρ f = 0) ∧ ∀ f, f - ρ f ∈ degreeLE G n A m := by
  set N := M ⊔ degreeLE G n A (-1)
  have z {f} : N.mkQ f = 0 ↔ f ∈ N := Submodule.Quotient.mk_eq_zero N
  have surj : ∀ y, ∃ f ∈ degreeLE G n A m, N.mkQ f = y := N.mkQ_surjective.forall.2 fun f => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h₁ f)
    exact ⟨b, hb, by rw [map_add, z.2 (Submodule.mem_sup_left ha), zero_add]⟩
  have := Covers.finite_of_degreeLE N.mkQ (fun f hf => z.2 (Submodule.mem_sup_right hf)) surj
  have : Module.Flat A (_ ⧸ N) := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 <|
    (Submodule.eq_bot_iff _).2 <| N.mkQ_surjective.forall.2 fun f ⟨c, hc⟩ =>
      z.2 (h₂ c (nonZeroDivisors.coe_ne_zero c) f (z.1 hc))
  have : Module.Free A (_ ⧸ N) := Module.free_of_flat_of_isLocalRing
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (N.mkQ ∘ₗ (degreeLE G n A m).subtype) .id fun y =>
    let ⟨f, hf, e⟩ := surj y; ⟨⟨f, hf⟩, e⟩
  replace hs (y) : N.mkQ (s y) = y := congr($hs y)
  let S := LinearMap.range ((degreeLE G n A m).subtype ∘ₗ s)
  have hc : IsCompl M (degreeLE G n A (-1) ⊔ S) := h₀.isCompl_sup_right_of_isCompl_sup_left
    ⟨Submodule.disjoint_def.2 (by rintro _ h ⟨y, rfl⟩; rw [(hs y).symm.trans (z.2 h), map_zero]),
      codisjoint_iff_le_sup.2 fun f _ => Submodule.mem_sup.2 ⟨f - s (N.mkQ f), z.1 (by rw [map_sub, hs, sub_self]),
        _, ⟨N.mkQ f, rfl⟩, sub_add_cancel _ _⟩⟩
  refine ⟨M.projection _ hc, ⟨fun f => by simp, fun f hf => by simpa⟩,
    fun f hf => by simpa using Submodule.mem_sup_left hf, fun f => ?_⟩
  refine sup_le (a := degreeLE G n A (-1)) (b := S) (degreeLE_mono (by omega)) (fun _ ⟨y, e⟩ => e ▸ (s y).2) ?_
  exact Submodule.sub_projection_mem hc f

end ring

variable {k : Type} [Field k] {T : Trait k} {f : Series G n T.K} {f₀ : Series G n k}

section series
omit [Group G] [Fintype G]

variable (T) in
theorem map_generic_injective : Function.Injective (map (algebraMap T.O T.K) : Series G n T.O → _) :=
  injective_map (IsFractionRing.injective _ _)

theorem specializes_map (w : Series G n T.O) (i) :
    T.Specializes (sheet i (map (algebraMap T.O T.K) w)) (sheet i (map (T.special : T.O →+* k) w)) :=
  ⟨sheet i w, rfl, rfl⟩

theorem specializes_poly (p : T.O[X]) (i : G × Fin n) :
    T.Specializes (sheet i (poly (p.map (algebraMap T.O T.K)))) (sheet i (poly (p.map (T.special : T.O →+* k)))) := by
  simpa only [map_poly] using specializes_map (poly p) i

theorem exists_map_eq_of_specializes (h : ∀ i, T.Specializes (sheet i f) (sheet i f₀)) :
    ∃ w, map (algebraMap T.O T.K) w = f ∧ map (T.special : T.O →+* k) w = f₀ := by
  choose w h₁ h₂ using h
  exact ⟨Series.mk w, ext_sheet h₁, ext_sheet h₂⟩

theorem gauss_smul (c : T.K) (f : Series G n T.K) (i) : T.gauss (sheet i (c • f)) = T.abs c * T.gauss (sheet i f) := by
  rw [Algebra.smul_def, map_mul, map_mul, sheet_algebraMap, T.gauss_C]

theorem exists_smul_eq_of_one_le {w : Series G n T.O} {c : T.K} (hw : map (algebraMap T.O T.K) w = c • f)
    (hc : 1 ≤ T.abs c) : ∃ d : T.O, map (algebraMap T.O T.K) (d • w) = f := by
  obtain ⟨d, hd⟩ := T.abs_le_one_iff (a := c⁻¹).1 (by simpa using inv_le_one_of_one_le₀ hc)
  exact ⟨d, by rw [map_const_smul, hw, hd, inv_smul_smul₀ (by rintro rfl; simp at hc)]⟩

theorem exists_smul_eq_of_gauss_le {w : Series G n T.O} {c : T.K} (hw : map (algebraMap T.O T.K) w = c • f)
    (h₀ : map (T.special : T.O →+* k) w ≠ 0) (h : ∀ i, T.gauss (sheet i f) ≤ 1) :
    ∃ d : T.O, map (algebraMap T.O T.K) (d • w) = f :=
  exists_smul_eq_of_one_le hw <| not_lt.1 fun hc => h₀ <| ext_sheet fun i => (specializes_map w i).gauss_lt_iff.1 <| by
    rw [hw, gauss_smul]; exact (mul_le_of_le_one_right' (h i)).trans_lt hc

variable (T) in
theorem exists_scale {ι : Type} (a : ι → T.K) (hs : a.support.Finite) (h : ∃ i, a i ≠ 0) :
    ∃ c, (∀ i, T.abs (c * a i) ≤ 1) ∧ ∃ i, c * a i = 1 := by
  obtain ⟨i, hi, hm⟩ := Set.exists_max_image _ (fun i => T.abs (a i)) hs h
  refine ⟨(a i)⁻¹, fun j => ?_, i, inv_mul_cancel₀ hi⟩
  by_cases hj : a j = 0
  · simp [hj]
  · simpa using inv_mul_le_one_of_le₀ (hm j hj) zero_le

theorem exists_primitive_polynomial {p : T.K[X]} (hp : p ≠ 0) :
    ∃ (c : T.K) (q : T.O[X]), q.map (algebraMap T.O T.K) = c • p ∧ q.map (T.special : T.O →+* k) ≠ 0 := by
  obtain ⟨c, hc, i, hi⟩ := exists_scale T p.coeff (p.support.finite_toSet.subset fun _ => by simp)
    ⟨_, leadingCoeff_ne_zero.2 hp⟩
  obtain ⟨q, hq⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap T.O T.K) (c • p)).2 fun i =>
    T.abs_le_one_iff.1 (hc i))
  have : q.coeff i = 1 := by simpa [hi] using congr(($hq).coeff i)
  exact ⟨c, q, hq, fun e => by simpa [this] using congr(($e).coeff i)⟩

theorem isUnit_poly_of_ne_zero {p : k[X]} (hp : p ≠ 0) : IsUnit (poly p : Series G n k) :=
  isUnit_of_isUnit_coeff (poly_mem_degreeLE p) fun i => by simpa [coeff_poly_neg]

theorem exists_polynomial_of_gauss_le {p : T.K[X]} {i : G × Fin n} (h : T.gauss (sheet i (poly p)) ≤ 1) :
    ∃ q : T.O[X], q.map (algebraMap T.O T.K) = p := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨0, by simp⟩
  obtain ⟨c, q, h₁, h₂⟩ := exists_primitive_polynomial hp
  have := (sheet (A := k) i).domain_nontrivial
  obtain ⟨d, hd⟩ := exists_smul_eq_of_gauss_le (G := G) (n := n) (w := poly q) (c := c) (f := poly p)
    (by rw [map_poly, h₁, map_smul]) (by rw [map_poly]; exact (isUnit_poly_of_ne_zero h₂).ne_zero)
    fun j => by rwa [sheet_poly] at h ⊢
  exact ⟨d • q, Polynomial.ext fun l => by simpa [coeff_poly_neg, -Polynomial.map_smul] using congrArg (coeff i (-l)) hd⟩

end series

omit [Fintype G] in
theorem mem_fractions_of_ne_zero {V : Cover G n k} {p : k[X]} (hp : p ≠ 0) (h : poly p * f₀ ∈ V.ring) :
    f₀ ∈ V.fractions :=
  ⟨_, monic_mul_leadingCoeff_inv hp, by rw [map_mul, mul_right_comm]; exact mul_mem h (V.poly_mem _)⟩

omit [Group G] in
theorem exists_mem_sup_degreeLE {R : Subalgebra T.O (Series G n T.O)} (hx : coord ∈ R)
    (hl : ∀ i, ∃ m, ∃ w ∈ degreeLE G n T.O m, w ∈ R ∧ ∀ j, T.special (coeff j (-m) w) ≠ 0 ↔ j = i) :
    ∃ m : ℕ, ∀ f, f ∈ R.toSubmodule ⊔ degreeLE G n T.O m := by
  classical
  let lead (m : ℤ) : Submodule T.O (G × Fin n → T.O) :=
    (R.toSubmodule ⊓ degreeLE G n T.O m).map (LinearMap.pi fun i => coeff i (-m))
  have mono : Monotone lead := monotone_int_of_le_succ fun m => by
    rintro _ ⟨w, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨coord * w, ⟨R.mul_mem hx h₁, fun i l hl => by rw [coeff_coord_mul, h₂ _ _ (by omega)]⟩,
      funext fun i => by simp [coeff_coord_mul]⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ c, c ∈ lead m := by
    choose d w h₁ h₂ h₃ using hl
    obtain ⟨m, hm⟩ := Finite.exists_le d
    let M : Matrix _ _ T.O := .of fun i j => coeff j (-d i) (w i)
    have : IsUnit M := by
      rw [Matrix.isUnit_iff_isUnit_det, T.isUnit_iff_special, AlgHom.map_det,
        ← Matrix.IsDiag.diagonal_diag (A := T.special.mapMatrix M) fun i j e => not_not.1 (mt (h₃ i j).1 e.symm),
        Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => (h₃ i i).2 rfl
    refine ⟨m.toNat, fun c => ?_⟩
    obtain ⟨c, rfl⟩ := Matrix.vecMul_surjective_iff_isUnit.2 this c
    simp only [Matrix.vecMul_eq_sum]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (mono ((hm i).trans m.self_le_toNat) ⟨w i, ⟨h₂ i, h₁ i⟩, rfl⟩)
  refine ⟨m, fun f => ?_⟩
  obtain ⟨l, hf⟩ := exists_mem_degreeLE f
  induction l using Nat.strong_induction_on generalizing f with | _ l ih
  rcases le_or_gt l m with e | e
  · exact Submodule.mem_sup_right (degreeLE_mono (Nat.cast_le.2 e) hf)
  obtain ⟨w, ⟨h₁, h₂⟩, hc⟩ := mono (Nat.cast_le.2 e.le) (hm fun i => coeff i (-l) f)
  have := mem_degreeLE_sub_one (sub_mem hf h₂) fun i => by rw [map_sub, sub_eq_zero]; exact (congrFun hc i).symm
  rw [← sub_add_cancel f w]
  exact add_mem (ih (l - 1) (by omega) _ (degreeLE_mono (by omega) this)) (Submodule.mem_sup_left h₁)

def integralPart (V : Cover G n T.K) : Subalgebra T.O (Series G n T.O) :=
  ⟨V.ring.toSubsemiring.comap (map (algebraMap T.O T.K)), fun c => by simp⟩

omit [Fintype G] in
theorem mem_integralPart {V : Cover G n T.K} {w : Series G n T.O} :
    w ∈ integralPart V ↔ map (algebraMap T.O T.K) w ∈ V.ring := .rfl

def IsPolarBounded (V : Cover G n T.K) : Prop :=
  ∀ f ∈ V.ring, (∀ i, ∀ l ≤ 0, T.abs (coeff i l f) ≤ 1) → ∃ w, map (algebraMap T.O T.K) w = f

namespace IsPolarBounded
variable {V : Cover G n T.K}

omit [Fintype G] in
theorem of_primitive (h : ∀ f ∈ V.ring, f ≠ 0 → ∃ (c : T.K) (w : Series G n T.O),
    map (algebraMap T.O T.K) w = c • f ∧ map (T.special : T.O →+* k) w ∉ degreeLE G n k (-1)) :
    IsPolarBounded V := fun f hf H => by
  rcases eq_or_ne f 0 with rfl | h₀
  · exact ⟨0, map_zero _⟩
  obtain ⟨c, w, h₁, h₂⟩ := h f hf h₀
  refine (exists_smul_eq_of_one_le h₁ (not_lt.1 fun hc => h₂ fun i l hl => T.abs_lt_one_iff.1 ?_)).elim fun _ e => ⟨_, e⟩
  change T.abs (coeff i l (map (algebraMap T.O T.K) w)) < 1
  rw [h₁, map_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_right' (H i l (by omega))).trans_lt hc

theorem exists_coeff_eq_one (h : IsPolarBounded V) (hf : f ∈ V.ring) (h₀ : f ≠ 0) :
    ∃ (c : T.K) (w : Series G n T.O), map (algebraMap T.O T.K) w = c • f ∧ ∃ i, ∃ l ≤ 0, coeff i l w = 1 := by
  obtain ⟨m, hm⟩ := exists_mem_degreeLE f
  obtain ⟨c, hc, ⟨i, l⟩, e⟩ := exists_scale T (fun p : (G × Fin n) × ℕ => coeff p.1 (-p.2) f)
    ((Set.finite_univ.prod (Set.finite_Iic m)).subset fun p hp =>
      ⟨trivial, Nat.le_of_not_lt fun h => hp (hm _ _ (by omega))⟩) (by
      contrapose! h₀
      refine eq_zero_of_mem_degreeLE hf fun i l hl => ?_
      obtain ⟨l, rfl⟩ := Int.exists_eq_neg_ofNat (show l ≤ 0 by omega)
      exact h₀ (i, l))
  obtain ⟨w, hw⟩ := h _ (V.ring.smul_mem hf c) fun i l hl => by
    obtain ⟨l, rfl⟩ := Int.exists_eq_neg_ofNat hl
    exact hc (i, l)
  exact ⟨c, w, hw, i, -l, by omega, by simpa [e] using congrArg (coeff i (-l)) hw⟩

omit [Fintype G] in
theorem saturated (h : IsPolarBounded V) (c : T.O) (hc : c ≠ 0) (f : Series G n T.O)
    (hf : c • f ∈ (integralPart V).toSubmodule ⊔ degreeLE G n T.O (-1)) :
    f ∈ (integralPart V).toSubmodule ⊔ degreeLE G n T.O (-1) := by
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 hf
  have ha' := V.ring.smul_mem (mem_integralPart.1 ha) (algebraMap T.O T.K c)⁻¹
  have (i l) (hl : l ≤ 0) : coeff i l ((algebraMap T.O T.K c)⁻¹ • map (algebraMap T.O T.K) a) =
      algebraMap T.O T.K (coeff i l f) := by
    simp [eq_sub_of_add_eq e, hb i l (by omega), hc]
  obtain ⟨w, hw⟩ := h _ ha' fun i l hl => by rw [this i l hl]; exact T.abs_le_one _
  rw [← hw] at ha' this
  refine Submodule.mem_sup.2 ⟨w, mem_integralPart.2 ha', f - w, fun i l hl => ?_, by ring⟩
  simpa [sub_eq_zero] using (this i l (by omega)).symm

theorem exists_cover (h : IsPolarBounded V) (hl : ∀ i, ∃ m, ∃ w ∈ degreeLE G n T.O m,
    map (algebraMap T.O T.K) w ∈ V.ring ∧ ∀ j, T.special (coeff j (-m) w) ≠ 0 ↔ j = i) :
    ∃ W : Cover G n T.O, W.map (algebraMap T.O T.K) = V := by
  have hx : coord ∈ integralPart V := by simp [mem_integralPart, V.coord_mem]
  obtain ⟨m, hm⟩ := exists_mem_sup_degreeLE hx hl
  obtain ⟨ρ, hρ⟩ := exists_isProj (M := (integralPart V).toSubmodule) (Submodule.disjoint_def.2 fun w h₁ h₂ => map_generic_injective T <| by
    rw [map_zero]; exact eq_zero_of_mem_degreeLE (mem_integralPart.1 h₁) (map_mem_degreeLE _ h₂)) hm h.saturated
  obtain ⟨W, hW⟩ : ∃ W : Cover G n T.O, ∀ {w}, w ∈ W.ring ↔ map (algebraMap T.O T.K) w ∈ V.ring :=
    ⟨⟨integralPart V, hx, fun γ w => by simpa only [mem_integralPart, map_group_smul] using V.smul_mem γ _, ρ, m, hρ⟩,
      mem_integralPart⟩
  refine ⟨W, Cover.ext (le_antisymm (Algebra.adjoin_le (by rintro _ ⟨w, hw, rfl⟩; exact hW.1 hw)) fun f hf => ?_)⟩
  rcases eq_or_ne f 0 with rfl | h₀
  · exact zero_mem _
  obtain ⟨c, w, hw, i, l, -, e⟩ := h.exists_coeff_eq_one hf h₀
  have hc : c ≠ 0 := by rintro rfl; simpa [e] using congrArg (coeff i l) hw
  rw [← inv_smul_smul₀ hc f, ← hw]
  exact Subalgebra.smul_mem _ (W.map_mem _ (hW.2 (by rw [hw]; exact V.ring.smul_mem hf c))) _

end IsPolarBounded

variable (W : Cover G n T.O)

theorem map_generic_mem {w : Series G n T.O} :
    map (algebraMap T.O T.K) w ∈ (W.map (algebraMap T.O T.K)).ring ↔ w ∈ W.ring :=
  W.map_mem_iff _ (IsFractionRing.injective _ _)

theorem isPolarBounded_map : IsPolarBounded (W.map (algebraMap T.O T.K)) := fun f hf h => by
  obtain ⟨m, hm⟩ := exists_mem_degreeLE f
  obtain ⟨u, hu⟩ := exists_coeff_eq (fun i l => if l ≤ 0 then coeff i l f else 0) (-m) fun i l hl => by simp [hm i l hl]
  obtain ⟨u, rfl⟩ := exists_map_eq (algebraMap T.O T.K) u fun i l => T.abs_le_one_iff.1 <| by
    rw [hu]; split_ifs with e <;> simp [h, e]
  obtain ⟨w, -, H⟩ := exists_universal_projection W u
  exact ⟨w, H _ _ f hf fun i l hl => by rw [map_sub, hu, ite_eq_left (by omega), sub_self]⟩

theorem exists_primitive (hf : f ∈ (W.map (algebraMap T.O T.K)).ring) (h : f ≠ 0) :
    ∃ c : T.K, ∃ w ∈ W.ring, map (algebraMap T.O T.K) w = c • f ∧ map (T.special : T.O →+* k) w ≠ 0 := by
  obtain ⟨c, w, hw, i, l, -, e⟩ := (isPolarBounded_map W).exists_coeff_eq_one hf h
  exact ⟨c, w, (map_generic_mem W).1 (hw ▸ Subalgebra.smul_mem _ hf c), hw,
    fun h => by simpa [e] using congrArg (coeff i l) h⟩

theorem exists_map_eq_of_gauss_le (hf : f ∈ (W.map (algebraMap T.O T.K)).ring)
    (h : ∀ i, T.gauss (sheet i f) ≤ 1) : ∃ w ∈ W.ring, map (algebraMap T.O T.K) w = f := by
  rcases eq_or_ne f 0 with rfl | h₀
  · exact ⟨0, zero_mem _, map_zero _⟩
  obtain ⟨c, w, hw, h₁, h₂⟩ := exists_primitive W hf h₀
  obtain ⟨d, hd⟩ := exists_smul_eq_of_gauss_le h₁ h₂ h
  exact ⟨_, W.ring.smul_mem hw d, hd⟩

omit [Fintype G] in
theorem exists_primitive_denominator {V : Cover G n T.K} (hf : f ∈ V.fractions) :
    ∃ q : T.O[X], q.map (T.special : T.O →+* k) ≠ 0 ∧ poly (q.map (algebraMap T.O T.K)) * f ∈ V.ring := by
  obtain ⟨p, hp, h⟩ := hf
  obtain ⟨c, q, h₁, h₂⟩ := exists_primitive_polynomial hp.ne_zero
  exact ⟨q, h₂, by simpa [h₁] using V.ring.smul_mem h c⟩

theorem exists_reduces (hf : f ∈ (W.map (algebraMap T.O T.K)).fractions) (h : ∀ i, T.gauss (sheet i f) ≤ 1) :
    ∃ f₀ ∈ (W.map (T.special : T.O →+* k)).fractions, ∀ i, T.Reduces (sheet i f) (sheet i f₀) := by
  obtain ⟨q, hq, hf⟩ := exists_primitive_denominator hf
  obtain ⟨w, hw, e⟩ := exists_map_eq_of_gauss_le W hf fun i => by
    simpa only [map_mul] using mul_le_one' (specializes_poly q i).gauss_le (h i)
  have hu := isUnit_poly_of_ne_zero (G := G) (n := n) hq
  obtain ⟨f₀, e₀⟩ := hu.dvd (a := map (T.special : T.O →+* k) w)
  refine ⟨f₀, mem_fractions_of_ne_zero hq (e₀ ▸ W.map_mem _ hw), fun i => ?_⟩
  have h₀ := (hu.map (sheet i)).ne_zero
  have hr := (specializes_poly q i).reduces
  have := (hr.inv h₀).mul (specializes_map w i).reduces
  rwa [e, e₀, map_mul, map_mul, inv_mul_cancel_left₀ h₀,
    inv_mul_cancel_left₀ (T.gauss.ne_zero_iff.1 (hr.gauss_eq h₀ ▸ one_ne_zero))] at this

theorem exists_map_special_eq (hf : f₀ ∈ (W.map (T.special : T.O →+* k)).ring) :
    ∃ w ∈ W.ring, map (T.special : T.O →+* k) w = f₀ := by
  obtain ⟨w, hw, H⟩ := exists_universal_projection W (map (algebraMap k T.O) f₀)
  exact ⟨w, hw, H _ _ _ hf fun i l _ => by simp⟩

theorem exists_cover_of_specializes (V : Cover G n T.K) (W₀ : Cover G n k)
    (h₁ : ∀ f ∈ V.ring, f ≠ 0 → ∃ (c : T.K), ∃ f₀ ∈ W₀.ring, f₀ ≠ 0 ∧
      ∀ i, T.Specializes (sheet i (c • f)) (sheet i f₀))
    (h₂ : ∀ᶠ m : ℕ in .atTop, ∀ f₀ ∈ W₀.ring, f₀ ∈ degreeLE G n k m → ∃ f ∈ V.ring, f ∈ degreeLE G n T.K m ∧
      ∀ i, T.Specializes (sheet i f) (sheet i f₀)) :
    ∃ W : Cover G n T.O, W.map (algebraMap T.O T.K) = V ∧ W.map (T.special : T.O →+* k) = W₀ := by
  have hV : IsPolarBounded V := .of_primitive fun f hf h₀ => by
    obtain ⟨c, f₀, hf₀, h₀, H⟩ := h₁ f hf h₀
    obtain ⟨w, hw, rfl⟩ := exists_map_eq_of_specializes H
    exact ⟨c, w, hw, mt (eq_zero_of_mem_degreeLE hf₀) h₀⟩
  obtain ⟨W, rfl⟩ := hV.exists_cover fun i => by
    obtain ⟨ρ, l, hρ, -, hl⟩ := W₀.exists_projection
    obtain ⟨m, hm, H⟩ := ((Filter.eventually_gt_atTop l.toNat).and h₂).exists
    specialize hl (monomialAt i (-m))
    obtain ⟨f, hf, hd, H⟩ := H _ (hρ.map_mem (monomialAt i (-m))) <| by
      simpa using sub_mem (monomialAt_mem_degreeLE (m := m) i le_rfl) (degreeLE_mono (by omega) hl)
    obtain ⟨w, rfl, hw⟩ := exists_map_eq_of_specializes H
    refine ⟨m, w, fun i l hl => by simpa using hd i l hl, hf, fun j => ?_⟩
    have := hl j (-m) (by omega)
    rw [map_sub, sub_eq_zero, ← hw, coeff_map, RingHom.coe_coe] at this
    simp [← this, coeff_monomialAt]
  refine ⟨W, rfl, Cover.ext (le_antisymm (fun f₀ hf => ?_) fun f₀ hf => ?_)⟩
  · obtain ⟨w, hw, rfl⟩ := exists_map_special_eq W hf
    rcases eq_or_ne w 0 with rfl | h₀
    · simp
    obtain ⟨c, f₀, hf₀, h₀, H⟩ := h₁ _ (W.map_mem _ hw) ((map_ne_zero_iff _ (map_generic_injective T)).2 h₀)
    obtain ⟨u, hu, rfl⟩ := exists_map_eq_of_specializes H
    obtain ⟨d, hd⟩ := exists_smul_eq_of_gauss_le hu h₀ fun i => (specializes_map w i).gauss_le
    rw [← map_generic_injective T hd, map_const_smul]
    exact W₀.ring.smul_mem hf₀ _
  · obtain ⟨l, hl⟩ := exists_mem_degreeLE f₀
    obtain ⟨m, hm, H⟩ := ((Filter.eventually_gt_atTop l).and h₂).exists
    obtain ⟨f, hw, -, H⟩ := H f₀ hf (degreeLE_mono (by omega) hl)
    obtain ⟨w, rfl, rfl⟩ := exists_map_eq_of_specializes H
    exact W.map_mem _ ((map_generic_mem W).1 hw)

theorem residue_eq_zero_of_reduces {V : Cover G n T.K} (hf : f ∈ V.dualizing)
    (h : ∀ i, T.Reduces (sheet i f) (sheet i f₀)) : residue f₀ = 0 := by
  rcases isEmpty_or_nonempty (G × Fin n) with _ | ⟨⟨i⟩⟩
  · simp [residue_apply]
  have H := Trait.Reduces.sum (s := .univ) fun i _ => h i
  rw [← sheet_sheetTrace i, ← sheet_sheetTrace i, Covers.sheetTrace_dualizing hf] at H
  obtain ⟨q, hq⟩ := exists_polynomial_of_gauss_le H.gauss_le
  rw [residue_apply, ← coeff_sheetTrace i, coeff_apply, H.unique (hq ▸ (specializes_poly q i).reduces)]
  exact coeff_poly_pos i one_pos _

theorem connected_special [CharZero k] (h : (W.map (algebraMap T.O T.K)).ring.toSubmodule ⊓ degreeLE G n T.K 0 = 1) :
    (W.map (T.special : T.O →+* k)).ring.toSubmodule ⊓ degreeLE G n k 0 = 1 := connected_map k h _ _

end MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
