import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Hurwitz.Universal

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Hurwitz
open Series Polynomial

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {k R S : Type} [Field k] [CommRing R] [CommRing S]

omit [Group G] in
theorem eq_zero_of_le_jacobson {M : Type} [AddCommGroup M] [Module R M] (F : Series G n R →ₗ[R] M) {π : R →+* S}
    (hπ : RingHom.ker π ≤ Ideal.jacobson ⊥) {l m : ℤ} (h0 : ∀ f ∈ degreeLE G n R l, F f = 0)
    (h1 : ∀ f, ∃ h ∈ degreeLE G n R m, F h = F f) (h2 : ∀ f, ∃ h, Series.map π h = 0 ∧ F h = F f) : F = 0 := by
  refine LinearMap.range_eq_bot.1 (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ ?_ ?_ hπ)
  · refine Submodule.fg_def.2 ⟨_, Set.finite_univ.image2 (fun i j => F (monomialAt i j))
      (Finset.Ico (-m) (-l)).finite_toSet, le_antisymm (Submodule.span_le.2 (by simp)) ?_⟩
    rintro _ ⟨f, rfl⟩
    obtain ⟨h, hh, e⟩ := h1 f
    rw [← e, apply_eq_sum F h0 hh]
    exact sum_mem fun i _ => sum_mem fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, trivial, j, hj, rfl⟩)
  · rintro _ ⟨f, rfl⟩
    obtain ⟨h, hh, e⟩ := h2 f
    rw [← e, apply_eq_sum F h0 (exists_mem_degreeLE h).choose_spec]
    exact sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem_smul (congrArg (Series.coeff i j) hh) ⟨_, rfl⟩

variable [Algebra k R] [Algebra k S] (W₀ : Cover G n k)

theorem exists_projections : ∃ P : ∀ (R : Type) [CommRing R] [Algebra k R], Series G n R →ₗ[R] Series G n R,
    ∃ m, ∀ (R : Type) [CommRing R] [Algebra k R], LinearMap.IsProj (W₀.map (algebraMap k R)).ring.toSubmodule (P R) ∧
      (∀ f ∈ degreeLE G n R (-1), P R f = 0) ∧ (∀ f, f - P R f ∈ degreeLE G n R m) ∧
      ∀ (S : Type) [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (f),
        Series.map (φ : R →+* S) (P R f) = P S (Series.map (φ : R →+* S) f) := by
  obtain ⟨ρ, m, hρ, h0, hm⟩ := W₀.exists_projection
  choose P h1 h2 h3 h4 using fun (R : Type) [CommRing R] [Algebra k R] => exists_isProj_map hρ h0 (algebraMap k R)
  refine ⟨P, m, fun R _ _ => ⟨(W₀.ring_map (algebraMap k R)).eq_span ▸ h1 R, h2 R, h4 R m hm, fun S _ _ φ => ?_⟩⟩
  refine eq_of_monomialAt (m := -1) ((mapₛₗ (φ : R →+* S)).comp (P R)) ((P S).comp (mapₛₗ (φ : R →+* S)))
    (fun f hf => by simp [h2 R f hf, h2 S _ (map_mem_degreeLE _ hf)]) fun i j => ?_
  rw [← map_monomialAt (algebraMap k R)]
  simp only [LinearMap.comp_apply, mapₛₗ_apply, h3, Series.map_map, φ.comp_algebraMap]

@[irreducible] def proj : Series G n R →ₗ[R] Series G n R := (exists_projections W₀).choose R

def bound : ℤ := (exists_projections W₀).choose_spec.choose

theorem isProj_proj : LinearMap.IsProj (W₀.map (algebraMap k R)).ring.toSubmodule (proj (R := R) W₀) := by
  unfold proj; exact ((exists_projections W₀).choose_spec.choose_spec R).1

@[simp] theorem proj_proj (f : Series G n R) : proj W₀ (proj W₀ f) = proj W₀ f :=
  (isProj_proj W₀).map_id _ ((isProj_proj W₀).map_mem f)

theorem proj_eq_zero {f} (hf : f ∈ degreeLE G n R (-1)) : proj W₀ f = 0 := by
  unfold proj; exact ((exists_projections W₀).choose_spec.choose_spec R).2.1 f hf

theorem mem_degreeLE_bound {f} (hf : proj W₀ f = 0) : f ∈ degreeLE G n R (bound W₀) := by
  unfold proj at hf
  have := ((exists_projections W₀).choose_spec.choose_spec R).2.2.1 f
  rwa [hf, sub_zero] at this

theorem map_proj (φ : R →ₐ[k] S) (f) :
    Series.map (φ : R →+* S) (proj W₀ f) = proj W₀ (Series.map (φ : R →+* S) f) := by
  unfold proj; exact ((exists_projections W₀).choose_spec.choose_spec R).2.2.2 S φ f

structure Transversal (W : Cover G n R) : Prop where
  surjective : ∀ f, ∃ w ∈ W.ring, proj W₀ w = proj W₀ f
  injective : ∀ w ∈ W.ring, proj W₀ w = 0 → w = 0

theorem transversal_self : Transversal W₀ W₀ := by
  have h := isProj_proj (R := k) W₀
  rw [Algebra.algebraMap_self, Cover.map_id] at h
  exact ⟨fun f => ⟨_, h.map_mem f, proj_proj ..⟩, fun w hw => (h.map_id w hw).symm.trans⟩

variable {W₀} {W : Cover G n R}

theorem exists_linear_section (h : ∀ f, ∃ w ∈ W.ring, proj W₀ w = proj W₀ f) :
    ∃ s : Series G n R →ₗ[R] Series G n R, (∀ f, s f ∈ W.ring) ∧ ∀ f, proj W₀ (s f) = proj W₀ f := by
  choose w h1 h2 using h
  obtain ⟨s, h3, h4⟩ := exists_linearMap (B := R) (m := -1)
    (fun i j => if - -1 ≤ j then 0 else w (monomialAt i j)) fun i j h => by simp_all
  refine ⟨s, fun f => ?_, fun f => eq_of_monomialAt (m := -1) (proj W₀ ∘ₗ s) (proj W₀)
    (fun f hf => by simp [h3 f hf, proj_eq_zero W₀ hf]) (fun i j => ?_) f⟩
  · refine (Submodule.mem_comap (p := W.ring.toSubmodule) (f := s)).1
      (mem_of_monomialAt_mem (m := -1) (fun f hf => by simp [h3 f hf]) (fun i j => ?_) f)
    rw [Submodule.mem_comap, h4]; split_ifs <;> simp [h1]
  · rw [LinearMap.comp_apply, h4]
    split_ifs with hj
    · rw [map_zero, proj_eq_zero W₀ (monomialAt_mem_degreeLE i hj)]
    · exact h2 _

namespace Transversal
variable (h : Transversal W₀ W)

def lift : Series G n R →ₗ[R] Series G n R := (exists_linear_section h.1).choose

theorem lift_mem (f) : h.lift f ∈ W.ring := (exists_linear_section h.1).choose_spec.1 f

@[simp] theorem proj_lift (f) : proj W₀ (h.lift f) = proj W₀ f := (exists_linear_section h.1).choose_spec.2 f

theorem lift_eq {f w} (hw : w ∈ W.ring) (e : proj W₀ w = proj W₀ f) : h.lift f = w :=
  sub_eq_zero.1 (h.2 _ (sub_mem (h.lift_mem f) hw) (by simp [e]))

theorem lift_eq_zero (f) (hf : f ∈ degreeLE G n R (-1)) : h.lift f = 0 :=
  h.lift_eq (zero_mem _) (by simp [proj_eq_zero W₀ hf])

theorem map_lift {W' : Cover G n S} (h' : Transversal W₀ W') {φ : R →ₐ[k] S} (e : W.map (φ : R →+* S) = W') (f) :
    Series.map (φ : R →+* S) (h.lift f) = h'.lift (Series.map (φ : R →+* S) f) :=
  (h'.lift_eq (e ▸ W.map_mem _ (h.lift_mem f)) (by simp [← map_proj])).symm

include h in
theorem map (φ : R →ₐ[k] S) : Transversal W₀ (W.map (φ : R →+* S)) := by
  obtain ⟨ρ, h1, h2, h3, -⟩ := exists_isProj_map (M := W.ring.toSubmodule)
    ⟨h.lift_mem, fun w hw => h.lift_eq hw rfl⟩ h.lift_eq_zero (φ : R →+* S)
  rw [← (W.ring_map _).eq_span] at h1
  refine ⟨fun f => ⟨ρ f, h1.map_mem f, eq_of_monomialAt (m := -1) (proj W₀ ∘ₗ ρ) (proj W₀)
    (fun f hf => by simp [h2 f hf, proj_eq_zero W₀ hf]) (fun i j => ?_) f⟩, fun w hw => ?_⟩
  · rw [← map_monomialAt (φ : R →+* S), LinearMap.comp_apply, h3, ← map_proj, proj_lift, map_proj]
  suffices ρ (proj W₀ w) = w from fun e => by rw [← this, e, map_zero]
  induction hw using ring_induction with
  | add f h _ _ hf hh => simp [hf, hh]
  | smul b f _ hf => simp [hf]
  | base w hw => rw [← map_proj, h3, h.lift_eq hw (by simp)]

theorem of_map {π : R →ₐ[k] S} (hs : Function.Surjective π) (hπ : RingHom.ker (π : R →+* S) ≤ Ideal.jacobson ⊥)
    (h : Transversal W₀ (W.map (π : R →+* S))) : Transversal W₀ W := by
  obtain ⟨ρ, m, hρ, h0, hm⟩ := W.exists_projection
  have h1 (f) : ∃ w ∈ W.ring, proj W₀ w = proj W₀ f := by
    let M := W.ring.toSubmodule.map (proj W₀)
    have hM {w} (hw : w ∈ W.ring) : M.mkQ (proj W₀ w) = 0 := (Submodule.Quotient.mk_eq_zero M).2 ⟨w, hw, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero M).1 (LinearMap.congr_fun (eq_zero_of_le_jacobson (M.mkQ ∘ₗ proj W₀) hπ
      (l := -1) (fun f hf => by simp [proj_eq_zero W₀ hf])
      (fun f => ⟨_, hm f, by simp [-Submodule.mkQ_apply, hM (hρ.map_mem f)]⟩) fun f => ?_) f)
    obtain ⟨v, hv, e⟩ := h.1 (Series.map (π : R →+* S) f)
    obtain ⟨u, rfl⟩ := exists_map_eq (π : R →+* S) v fun _ _ => hs _
    obtain ⟨σ, hσ, -, hσρ, -⟩ := exists_isProj_map hρ h0 (π : R →+* S)
    refine ⟨proj W₀ (f - ρ u), ?_, by simp [-Submodule.mkQ_apply, hM (hρ.map_mem u)]⟩
    rw [map_proj, map_sub, ← hσρ, hσ.map_id _ ((W.ring_map _).eq_span.le hv), map_sub, e, sub_self]
  obtain ⟨s, h2, h3⟩ := exists_linear_section h1
  let F := ρ - s ∘ₗ proj W₀ ∘ₗ ρ
  have h4 (f) : F f ∈ W.ring := sub_mem (hρ.map_mem f) (h2 _)
  have h5 (f) : proj W₀ (F f) = 0 := by simp [F, h3]
  have h6 {w} (hw : w ∈ W.ring) (e : proj W₀ w = 0) : F w = w := by simp [F, hρ.map_id w hw, e]
  have := eq_zero_of_le_jacobson F hπ (l := -1) (fun f hf => by simp [F, h0 f hf])
    (fun f => ⟨F f, mem_degreeLE_bound W₀ (h5 f), h6 (h4 f) (h5 f)⟩)
    fun f => ⟨F f, h.2 _ (W.map_mem _ (h4 f)) (by rw [← map_proj, h5, map_zero]), h6 (h4 f) (h5 f)⟩
  exact ⟨h1, fun w hw e => (h6 hw e).symm.trans (LinearMap.congr_fun this w)⟩

def entry (p : ((G × Fin n) × ℤ) × (G × Fin n) × ℤ) : R := coeff p.2.1 p.2.2 (h.lift (monomialAt p.1.1 p.1.2))

theorem map_entry {W' : Cover G n S} (h' : Transversal W₀ W') {φ : R →ₐ[k] S} (e : W.map (φ : R →+* S) = W') (p) :
    φ (h.entry p) = h'.entry p := by
  rw [entry, entry, ← map_monomialAt (φ : R →+* S), ← h.map_lift h' e]; rfl

theorem exists_entry_mem {A : Type} [CommRing A] [Algebra A R] (V : Cover G n A) (hV : V.map (algebraMap A R) = W) :
    ∃ s : Finset R, ∀ p, h.entry p ∈ Algebra.adjoin A (s : Set R) := by
  classical
  subst hV
  have (w : Series G n R) (hw : w ∈ (V.map (algebraMap A R)).ring) :
      ∃ s : Finset R, ∀ i j, Series.coeff i j w ∈ Algebra.adjoin A (s : Set R) := by
    induction hw using ring_induction with
    | base w hw => exact ⟨∅, fun i j => by rw [Series.coeff_map]; exact Subalgebra.algebraMap_mem _ _⟩
    | add f h _ _ hf hh =>
      obtain ⟨s, hs⟩ := hf
      obtain ⟨t, ht⟩ := hh
      refine ⟨s ∪ t, fun i j => ?_⟩
      rw [map_add]
      exact add_mem (Algebra.adjoin_mono (by simp) (hs i j)) (Algebra.adjoin_mono (by simp) (ht i j))
    | smul b f _ hf =>
      obtain ⟨s, hs⟩ := hf
      refine ⟨insert b s, fun i j => ?_⟩
      rw [map_smul, smul_eq_mul]
      exact mul_mem (Algebra.subset_adjoin (by simp)) (Algebra.adjoin_mono (by simp) (hs i j))
  choose s hs using fun i j => this _ (h.lift_mem (monomialAt i j))
  obtain ⟨ρ, m, hρ, -, hm⟩ := V.exists_projection
  refine ⟨Finset.univ.biUnion fun i => (Finset.Ico (-m) (- -1)).biUnion (s i), fun p => ?_⟩
  obtain ⟨w, hw, f, hf, e⟩ : ∃ w ∈ V.ring, ∃ f ∈ degreeLE G n A m, f + w = monomialAt p.1.1 p.1.2 :=
    ⟨_, hρ.map_mem _, _, hm _, sub_add_cancel ..⟩
  rw [entry, ← map_monomialAt (algebraMap A R), ← e, map_add, map_add, h.lift_eq (V.map_mem _ hw) rfl,
    apply_eq_sum h.lift h.lift_eq_zero (map_mem_degreeLE _ hf), map_add, Series.coeff_map, map_sum]
  refine add_mem (sum_mem fun i hi => ?_) (Subalgebra.algebraMap_mem _ _)
  rw [map_sum]
  refine sum_mem fun j hj => ?_
  rw [map_smul, smul_eq_mul, RingHom.id_apply, Series.coeff_map]
  exact mul_mem (Subalgebra.algebraMap_mem _ _)
    (Algebra.adjoin_mono (fun a ha => Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_biUnion.2 ⟨j, hj, ha⟩⟩) (hs i j _ _))

theorem finiteType [CharZero k] (e : Algebra.adjoin k (Set.range h.entry) = ⊤) : Algebra.FiniteType k R := by
  obtain ⟨A, V, hA, hV⟩ := W.exists_fg k
  obtain ⟨s, hs⟩ := h.exists_entry_mem V hV
  refine .trans (S := A) (A.fg_iff_finiteType.1 hA) ⟨s, Subalgebra.restrictScalars_injective k ?_⟩
  rw [Subalgebra.restrictScalars_top, eq_top_iff, ← e]
  exact Algebra.adjoin_le (Set.range_subset_iff.2 hs)

end Transversal

variable (W₀) in
structure TransversalFamily where
  R : Type
  [commRing : CommRing R]
  [algebra : Algebra k R]
  cover : Cover G n R
  transversal : Transversal W₀ cover

attribute [instance] TransversalFamily.commRing TransversalFamily.algebra

theorem exists_transversal (ψ : ∀ x : TransversalFamily W₀, R →ₐ[k] x.R)
    (hψ : ∀ a b, (∀ x, ψ x a = ψ x b) → a = b) (c : _ → R) (hc : ∀ x p, ψ x (c p) = x.transversal.entry p) :
    ∃ W : Cover G n R, Transversal W₀ W ∧ ∀ x, W.map (ψ x : R →+* x.R) = x.cover := by
  have ext {f h : Series G n R} (e : ∀ x, Series.map (ψ x : R →+* x.R) f = Series.map (ψ x : R →+* x.R) h) : f = h :=
    Series.ext fun i j => hψ _ _ fun x => congrArg (Series.coeff i j) (e x)
  have (i : G × Fin n) (j : ℤ) : ∃ v, ∀ x, Series.map (ψ x : R →+* x.R) v = x.transversal.lift (monomialAt i j) := by
    refine (exists_coeff_eq (fun i' j' => c ((i, j), i', j')) (min j (-bound W₀)) fun i' j' hj => hψ _ _ fun x => ?_).imp
      fun v hv x => Series.ext fun i' j' => by rw [Series.coeff_map, hv]; exact hc x _
    have := mem_degreeLE_bound W₀ (f := x.transversal.lift (monomialAt i j) - monomialAt i j) (by simp) i' j' (by omega)
    simpa [hc, Transversal.entry, coeff_monomialAt, show j' ≠ j by omega] using this
  choose v hv using this
  obtain ⟨ρ, h0, h1⟩ := exists_linearMap (B := R) (m := -1) v fun i j hj => ext fun x => by
    rw [hv, map_zero, x.transversal.lift_eq_zero _ (monomialAt_mem_degreeLE i hj)]
  have h2 (x f) : Series.map (ψ x : R →+* x.R) (ρ f) = x.transversal.lift (Series.map (ψ x : R →+* x.R) f) :=
    eq_of_monomialAt (m := -1) ((mapₛₗ (ψ x : R →+* x.R)).comp ρ) (x.transversal.lift.comp (mapₛₗ (ψ x : R →+* x.R)))
      (fun f hf => by simp [h0 f hf, x.transversal.lift_eq_zero _ (map_mem_degreeLE _ hf)]) (by simp [h1, hv]) f
  have h3 (f) : proj W₀ (ρ f) = proj W₀ f := ext (by simp [map_proj, h2])
  obtain ⟨V, hV⟩ : ∃ V : Subalgebra R (Series G n R), ∀ f, f ∈ V ↔ ∀ x, Series.map (ψ x : R →+* x.R) f ∈ x.cover.ring :=
    ⟨⟨⨅ x : TransversalFamily W₀, x.cover.ring.toSubsemiring.comap (Series.map (ψ x : R →+* x.R)),
      fun a => Subsemiring.mem_iInf.2 (by simp)⟩, fun f => Subsemiring.mem_iInf⟩
  have h4 (f) : ρ f ∈ V := (hV _).2 fun x => h2 x f ▸ x.transversal.lift_mem _
  let W : Cover G n R := ⟨V, by simp [hV, Cover.coord_mem], fun γ w hw => (hV _).2 fun x => x.cover.smul_mem γ _ ((hV _).1 hw x),
    ρ, bound W₀, ⟨h4, fun w hw => ext fun x => (h2 x w).trans (x.transversal.lift_eq ((hV _).1 hw x) rfl)⟩, h0,
    fun f => mem_degreeLE_bound W₀ (by simp [h3])⟩
  have h : Transversal W₀ W := ⟨fun f => ⟨_, h4 f, h3 f⟩, fun w hw e => ext fun x => by
    rw [map_zero]; exact x.transversal.2 _ ((hV _).1 hw x) (by rw [← map_proj, e, map_zero])⟩
  refine ⟨W, h, fun x => ?_⟩
  have le : (W.map (ψ x : R →+* x.R)).ring ≤ x.cover.ring := ring_map_le fun w hw => (hV _).1 hw x
  refine Cover.ext (le.antisymm fun w hw => ?_)
  obtain ⟨u, hu, e⟩ := (h.map (ψ x)).1 w
  rwa [← x.transversal.lift_eq hw rfl, x.transversal.lift_eq (le hu) e]

variable (W₀)

theorem exists_universal_transversal [CharZero k] : ∃ x : TransversalFamily W₀, Algebra.FiniteType k x.R ∧
    ∀ (R : Type) [CommRing R] [Algebra k R] (W : Cover G n R), Transversal W₀ W →
      ∃! ψ : x.R →ₐ[k] R, x.cover.map (ψ : x.R →+* R) = W := by
  obtain ⟨H, _, _, ψ, c, h1, h2, h3⟩ : ∃ (H : Type) (_ : CommRing H) (_ : Algebra k H)
      (ψ : ∀ x : TransversalFamily W₀, H →ₐ[k] x.R) (c : _ → H), (∀ a b, (∀ x, ψ x a = ψ x b) → a = b) ∧
      (∀ x p, ψ x (c p) = x.transversal.entry p) ∧ Algebra.adjoin k (Set.range c) = ⊤ := by
    let e := MvPolynomial.aeval (R := k) fun p (x : TransversalFamily W₀) => x.transversal.entry p
    refine ⟨_ ⧸ RingHom.ker e, inferInstance, inferInstance, fun x => (Pi.evalAlgHom k _ x).comp (Ideal.kerLiftAlg e),
      Ideal.Quotient.mkₐ k _ ∘ MvPolynomial.X, fun a b h => Ideal.kerLiftAlg_injective e (_root_.funext h), by simp [e], ?_⟩
    rw [Set.range_comp, Algebra.adjoin_image, MvPolynomial.adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mk_surjective
  obtain ⟨W, h, h4⟩ := exists_transversal ψ h1 c h2
  obtain rfl : h.entry = c := _root_.funext fun p => h1 _ _ fun x => by rw [h2, h.map_entry x.transversal (h4 x)]
  refine ⟨⟨H, W, h⟩, h.finiteType h3, fun R _ _ W' h' => ⟨ψ ⟨R, W', h'⟩, h4 ⟨R, W', h'⟩, fun φ hφ =>
    AlgHom.ext_of_adjoin_eq_top h3 ?_⟩⟩
  rintro _ ⟨p, rfl⟩
  exact (h.map_entry h' hφ p).trans (h2 ⟨R, W', h'⟩ p).symm

theorem exists_isUniversal [CharZero k] : ∃ (H : Type) (_ : CommRing H) (_ : Algebra k H) (W : Cover G n H),
    Algebra.FiniteType k H ∧ W.IsUniversal k ∧ ∀ (R : Type) [CommRing R] [Algebra k R] [IsLocalRing R] (t : R →ₐ[k] k)
      (W' : Cover G n R), W'.map (t : R →+* k) = W₀ → ∃ ψ : H →ₐ[k] R, W.map (ψ : H →+* R) = W' := by
  obtain ⟨⟨H, W, h⟩, h1, h2⟩ := exists_universal_transversal W₀
  refine ⟨H, _, _, W, h1, fun R _ _ I hI W' φ e => ?_, fun R _ _ _ t W' e => (h2 R W' (.of_map (π := t)
    (fun c => ⟨_, t.commutes c⟩) ?_ (e.symm ▸ transversal_self W₀))).exists⟩
  · have h3 := e ▸ h.map φ
    obtain ⟨ψ, rfl, h4⟩ := h2 R W' (.of_map (π := Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
      (fun a ha => Ideal.radical_le_jacobson ⟨2, hI ▸ Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.1 ha) 2⟩) h3)
    refine ⟨ψ, ⟨(h2 _ _ h3).unique ?_ e, rfl⟩, fun χ hχ => h4 χ hχ.2⟩
    rw [Cover.map_map, AlgHom.comp_toRingHom]; rfl
  · exact (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)).trans (IsLocalRing.maximalIdeal_le_jacobson _)

end MainClauses.AnabelianReciprocity.Forms.Moduli.Hurwitz
