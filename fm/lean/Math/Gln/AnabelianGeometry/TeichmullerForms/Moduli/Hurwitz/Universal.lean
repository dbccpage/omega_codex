import Gln.AnabelianGeometry.TeichmullerForms.Moduli.CoverBasic
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Deformation
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Hurwitz.Branch

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {k A B R S : Type} [Field k] [CommRing A] [CommRing B]
  [CommRing R] [CommRing S] {W : Cover G n A}

namespace Hurwitz

@[elab_as_elim]
theorem ring_induction {t : A →+* B} {P : ∀ f, f ∈ (W.map t).ring → Prop}
    (base : ∀ w (hw : w ∈ W.ring), P (Series.map t w) (W.map_mem t hw))
    (add : ∀ f h hf hh, P f hf → P h hh → P (f + h) (add_mem hf hh))
    (smul : ∀ (b : B) f hf, P f hf → P (b • f) (Subalgebra.smul_mem _ hf b)) {f} (hf : f ∈ (W.map t).ring) :
    P f hf := by
  refine Submodule.span_induction (p := fun f hf => P f ((W.adjoin_image_eq_span t).ge hf)) ?_ ?_
    (fun _ _ _ _ => add _ _ _ _) (fun _ _ _ => smul _ _ _) ((W.adjoin_image_eq_span t).le hf)
  · rintro _ ⟨w, hw, rfl⟩
    exact base w hw
  · simpa using base 0 (zero_mem _)

theorem ring_map_le {t : A →+* B} {V : Subalgebra B (Series G n B)} (h : ∀ w ∈ W.ring, Series.map t w ∈ V) :
    (W.map t).ring ≤ V := Algebra.adjoin_le (Set.image_subset_iff.2 h)

structure IsVectorField (t : A →+* B) (D : Series G n A → Series G n B) : Prop where
  map_add : ∀ f h, D (f + h) = D f + D h
  leibniz : ∀ f h, D (f * h) = D f * Series.map t h + Series.map t f * D h
  equivariant : ∀ (γ : G) f, D (γ • f) = γ • D f
  exists_poly : ∀ p, ∃ r, D (poly p) = poly r
  trace : ∀ f, D (sheetTrace f) = sheetTrace (D f)

theorem isVectorField_mapCoeff {t : A →+* B} {δ : A →+ B} (hδ : ∀ a b, δ (a * b) = δ a * t b + t a * δ b) :
    IsVectorField t (mapCoeff δ : Series G n A → _) :=
  ⟨map_add _, mapCoeff_mul t δ hδ, fun _ _ => rfl, fun p => ⟨_, mapCoeff_poly δ p⟩,
    fun f => by ext; simp [coeff_sheetTrace]⟩

theorem isVectorField_deriv (t : A →+* B) : IsVectorField t fun f : Series G n A => deriv (Series.map t f) :=
  ⟨by simp, by simp [Series.deriv_mul], fun _ _ => rfl, fun p => ⟨_, by rw [map_poly, deriv_poly]⟩,
    by simp [map_sheetTrace, deriv_sheetTrace]⟩

namespace IsVectorField
variable {t : A →+* B} {D D' : Series G n A → Series G n B} (hD : IsVectorField t D)
include hD

theorem add (h : IsVectorField t D') : IsVectorField t fun f => D f + D' f where
  map_add _ _ := by rw [hD.map_add, h.map_add]; ring
  leibniz _ _ := by rw [hD.leibniz, h.leibniz]; ring
  equivariant _ _ := by rw [hD.equivariant, h.equivariant, smul_add]
  exists_poly p := by
    obtain ⟨r, hr⟩ := hD.exists_poly p
    obtain ⟨s, hs⟩ := h.exists_poly p
    exact ⟨r + s, by simp [hr, hs]⟩
  trace _ := by simp [hD.trace, h.trace]

theorem mul (q : B[X]) : IsVectorField t fun f => poly q * D f where
  map_add _ _ := by rw [hD.map_add]; ring
  leibniz _ _ := by rw [hD.leibniz]; ring
  equivariant _ _ := by rw [hD.equivariant, smul_mul', smul_poly]
  exists_poly p := (hD.exists_poly p).elim fun r hr => ⟨q * r, by simp [hr]⟩
  trace _ := by rw [hD.trace, sheetTrace_poly_mul]

variable (W) in
theorem exists_isDeformation :
    ∃ c, (W.map t).IsDeformation c ∧ ∀ w ∈ W.ring, D w - c (Series.map t w) ∈ (W.map t).ring := by
  obtain ⟨ρ, -, hρ, hρ0, -⟩ := W.exists_projection
  obtain ⟨σ, -, hσ, -⟩ := (W.map t).exists_projection
  have hp (p) : D (poly p) ∈ (W.map t).ring := (hD.exists_poly p).elim fun r hr => hr ▸ Cover.poly_mem _ r
  let F : Series G n A →ₛₗ[t] Series G n B := ⟨⟨fun f => D (ρ f) - σ (D (ρ f)), fun f h => by
    simp only [_root_.map_add, hD.map_add]; ring⟩, fun a f => by
      have := hσ.map_id _ ((W.map t).ring.mul_mem (hp (C a)) (W.map_mem t (hρ.map_mem f)))
      rw [aeval_C] at this
      dsimp only
      rw [map_smul, Algebra.smul_def a, hD.leibniz, _root_.map_add, this, Series.map_algebraMap,
        ← Algebra.smul_def, map_smul, smul_sub]
      ring⟩
  have h0 : D 0 = 0 := by simpa using hD.map_add 0 0
  obtain ⟨c, -, hc⟩ := exists_linearMap_map F (m := -1) fun f hf => by simp [F, hρ0 f hf, h0]
  have key (w) (hw : w ∈ W.ring) : D w - c (Series.map t w) ∈ (W.map t).ring := by
    simpa [hc, F, hρ.map_id w hw] using hσ.map_mem (D w)
  clear hc
  refine ⟨c, ⟨by simpa using sub_mem (hp X) (key _ W.coord_mem), fun v hv w hw => ?_, fun γ w hw => ?_⟩, key⟩
  · induction hv using ring_induction with
    | add f h _ _ hf hh => convert add_mem hf hh using 1; simp only [add_mul, _root_.map_add]; ring
    | smul b f _ hf => simpa [smul_sub] using Subalgebra.smul_mem _ hf b
    | base v hv =>
      induction hw using ring_induction with
      | add f h _ _ hf hh => convert add_mem hf hh using 1; simp only [mul_add, _root_.map_add]; ring
      | smul b f _ hf => simpa [smul_sub] using Subalgebra.smul_mem _ hf b
      | base w hw =>
        convert sub_mem (add_mem (mul_mem (W.map_mem t hv) (key w hw)) (mul_mem (W.map_mem t hw) (key v hv)))
          (key _ (mul_mem hv hw)) using 1
        rw [hD.leibniz, map_mul (Series.map t)]; ring
  · induction hw using ring_induction with
    | add f h _ _ hf hh => convert add_mem hf hh using 1; simp only [smul_add, _root_.map_add]; ring
    | smul b f _ hf => simpa [smul_sub, smul_comm γ b] using Subalgebra.smul_mem _ hf b
    | base w hw =>
      simpa [hD.equivariant, smul_sub] using sub_mem ((W.map t).smul_mem γ _ (key w hw)) (key _ (W.smul_mem γ w hw))

theorem mem_dualizing (h : ∀ w ∈ W.ring, D w ∈ (W.map t).ring) {f} (hf : f ∈ W.dualizing) :
    D f ∈ (W.map t).dualizing := fun w hw => by
  induction hw using ring_induction with
  | add f h _ _ hf hh => simp [mul_add, hf, hh]
  | smul b f _ hf => simp [hf]
  | base w hw =>
    obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (G × Fin n)
    · simp [residue_apply]
    obtain ⟨r, hr⟩ := hD.exists_poly (tracePoly (f * w))
    rw [← sheetTrace_eq_poly fun j => mul_left_comm f _ w ▸ hf _ (mul_mem (pow_mem W.coord_mem j) hw), hD.trace] at hr
    have := congrArg (Series.coeff i 1) hr
    rwa [coeff_sheetTrace, coeff_poly_pos i one_pos, ← residue_apply, hD.leibniz, _root_.map_add,
      (W.dualizing_map t).eq_span.ge (Submodule.subset_span ⟨f, hf, rfl⟩) _ (h w hw), add_zero] at this

theorem dvd [Algebra ℚ A] {Δ : A[X]} (hΔ : W.IsAdmissible Δ) (h : ∀ w ∈ W.ring, D w ∈ (W.map t).ring) {r}
    (hr : D (poly Δ) = poly r) : Δ.map t ∣ r := by
  have ann {A : Type} [CommRing A] {W : Cover G n A} {Δ} (hΔ : W.IsAdmissible Δ) {f} (hf : f ∈ W.dualizing) :
      poly Δ * f ∈ W.ring := by
    obtain ⟨e, -, -, h1, -, h2⟩ := hΔ.exists_generator
    obtain ⟨w, hw, h3⟩ := h2 f hf
    convert add_mem (mul_mem (W.poly_mem Δ) h3) (mul_mem hw ((h1 Δ).2 dvd_rfl)) using 1
    ring
  obtain ⟨e, he, -, h1, -⟩ := (hΔ.map t).exists_generator
  refine (h1 r).1 ((Submodule.span_le (p := (W.map t).ring.toSubmodule.comap (LinearMap.mulLeft B (poly r)))).2 ?_
    ((W.dualizing_map t).eq_span.le he))
  rintro _ ⟨f, hf, rfl⟩
  have := sub_mem (h _ (ann hΔ hf)) (ann (hΔ.map t) (hD.mem_dualizing h hf))
  rwa [hD.leibniz, map_poly, hr, add_sub_cancel_right] at this

end IsVectorField

open DualNumber TrivSqZeroExt in
theorem exists_cover_dualNumber {c} (hc : W.IsDeformation c) : ∃ W' : Cover G n A[ε],
    W'.map (fstHom A A A).toRingHom = W ∧ ∀ f ∈ W'.ring,
      mapCoeff (sndHom A A).toAddMonoidHom f - c (Series.map (fstHom A A A).toRingHom f) ∈ W.ring := by
  set p : Series G n A[ε] →+* Series G n A := Series.map (fstHom A A A).toRingHom
  set q : Series G n A[ε] →+ Series G n A := mapCoeff (sndHom A A).toAddMonoidHom
  have ext {f h} (h1 : p f = p h) (h2 : q f = q h) : f = h :=
    Series.ext fun i j => TrivSqZeroExt.ext (congrArg (Series.coeff i j) h1) (congrArg (Series.coeff i j) h2)
  have (f h : Series G n A) : ∃ e, p e = f ∧ q e = h := ⟨mapCoeff (inlHom A A).toAddMonoidHom f + mapCoeff (inrHom A A).toAddMonoidHom h,
    by ext; simp [p], by ext; simp [q]⟩
  choose e hp hq using this
  have ps (a : A[ε]) (f) : p (a • f) = a.fst • p f := map_const_smul ..
  have qs (a : A[ε]) (f) : q (a • f) = a.fst • q f + a.snd • p f := by ext; simp [p, q]
  have qm (f h) : q (f * h) = q f * p h + p f * q h := mapCoeff_mul _ _ (fun a b => by simp [add_comm]) f h
  have qp (r) : q (poly r) ∈ W.ring := by rw [mapCoeff_poly]; exact W.poly_mem _
  have c1 : c 1 ∈ W.ring := by simpa using hc.leibniz 1 (one_mem _) 1 (one_mem _)
  let V : Subalgebra A[ε] (Series G n A[ε]) :=
    { carrier := {f | p f ∈ W.ring ∧ q f - c (p f) ∈ W.ring}
      add_mem' := fun hf hh => ⟨by simpa using add_mem hf.1 hh.1, by simpa [add_sub_add_comm] using add_mem hf.2 hh.2⟩
      mul_mem' := fun hf hh => ⟨by simpa using mul_mem hf.1 hh.1, by
        convert sub_mem (add_mem (mul_mem hf.1 hh.2) (mul_mem hf.2 hh.1)) (hc.leibniz _ hf.1 _ hh.1) using 1
        rw [qm, map_mul p]; ring⟩
      algebraMap_mem' := fun a => ⟨by simp [p], sub_mem (by simpa using qp (C a))
        (by simpa [Algebra.algebraMap_eq_smul_one, ps] using W.ring.smul_mem c1 a.fst)⟩ }
  have hV (f) : f ∈ V ↔ p f ∈ W.ring ∧ q f - c (p f) ∈ W.ring := .rfl
  refine ⟨⟨V, ⟨by simp [p, W.coord_mem], by simpa [p] using sub_mem (qp X) hc.coord_mem⟩,
    fun γ f hf => ⟨W.smul_mem γ _ hf.1, ?_⟩, ?_⟩, Cover.ext (le_antisymm (ring_map_le fun f hf => hf.1) fun w hw =>
      Algebra.subset_adjoin ⟨e w (c w), (hV _).2 (by simp [hp, hq, hw]), hp _ _⟩), fun f hf => hf.2⟩
  · change γ • q f - c (γ • p f) ∈ _
    simpa [smul_sub] using sub_mem (W.smul_mem γ _ hf.2) (hc.equivariant γ _ hf.1)
  obtain ⟨ρ, m, hρ, h0, hm⟩ := W.exists_projection
  refine ⟨⟨⟨fun f => e (ρ (p f)) (c (ρ (p f)) + ρ (q f - c (ρ (p f)))), fun f h => ext ?_ ?_⟩, fun a f => ext ?_ ?_⟩, m,
    ⟨fun f => (hV _).2 ?_, fun f hf => ext ?_ ?_⟩, fun f hf => ?_, fun f i j hj => ?_⟩
  · simp only [hp, map_add]
  · simp only [hq, map_add, map_sub]; ring
  · simp only [hp, ps, map_smul, RingHom.id_apply]
  · simp only [hp, hq, ps, qs, map_smul, map_add, map_sub, RingHom.id_apply]; module
  all_goals simp only [LinearMap.coe_mk, AddHom.coe_mk]
  · rw [hp, hq, add_sub_cancel_left]; exact ⟨hρ.map_mem _, hρ.map_mem _⟩
  · rw [hp, hρ.map_id _ hf.1]
  · rw [hq, hρ.map_id _ hf.1, hρ.map_id _ hf.2, add_sub_cancel]
  · apply ext <;> simp [hp, hq, h0 (p f) (map_mem_degreeLE _ hf), h0 (q f) (mapCoeff_mem_degreeLE _ hf)]
  · refine (show ∀ f, Series.coeff i j (p f) = 0 → Series.coeff i j (q f) = 0 → Series.coeff i j f = 0 from
      fun _ => TrivSqZeroExt.ext (y := 0)) _ ?_ ?_
    · rw [map_sub p, hp]; exact hm _ i j hj
    · rw [map_sub q, hq, ← sub_sub]; exact hm _ i j hj

end Hurwitz

namespace Cover
open Hurwitz

variable (W) in
theorem exists_isDeformation {t : A →+* B} {δ : A →+ B} (hδ : ∀ a b, δ (a * b) = δ a * t b + t a * δ b) :
    ∃ c, (W.map t).IsDeformation c ∧ ∀ w ∈ W.ring, mapCoeff δ w - c (Series.map t w) ∈ (W.map t).ring :=
  (isVectorField_mapCoeff hδ).exists_isDeformation W

theorem Lifts.dvd [Algebra ℚ A] {Δ : A[X]}
    (h : W.IsAdmissible Δ) {t : A →+* B} {δ : A →+ B} (hδ : ∀ a b, δ (a * b) = δ a * t b + t a * δ b)
    {p : B[X]} (hp : W.Lifts t δ (poly p)) :
    Δ.map t ∣ (Δ.sum fun j a => monomial j (δ a)) + p * (Δ.map t).derivative :=
  ((isVectorField_mapCoeff hδ).add ((isVectorField_deriv t).mul p)).dvd h hp
    (by rw [mapCoeff_poly, map_poly, deriv_poly, map_add, map_mul])

namespace IsUniversal
variable [Algebra k A] [Algebra k B] [Algebra k R] [Algebra k S] (hW : W.IsUniversal k)
include hW

theorem existsUnique (π : R →ₐ[k] S) (hπ : Function.Surjective π) (h : RingHom.ker π ^ 2 = ⊥) (W' : Cover G n R)
    (φ : A →ₐ[k] S) (hφ : W.map (φ : A →+* S) = W'.map (π : R →+* S)) :
    ∃! ψ : A →ₐ[k] R, π.comp ψ = φ ∧ W.map (ψ : A →+* R) = W' := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  refine (existsUnique_congr fun ψ => and_congr_left' ?_).1 (hW R _ h W' (e.symm.toAlgHom.comp φ) ?_)
  · simp only [AlgHom.ext_iff]
    exact forall_congr' fun a => e.eq_symm_apply
  · rw [AlgHom.comp_toRingHom, ← map_map, hφ, map_map]
    exact congrArg _ (RingHom.ext fun r => e.symm_apply_eq.2 rfl)

theorem etale {φ : A →ₐ[k] B} (hφ : (φ : A →+* B).Etale) : (W.map (φ : A →+* B)).IsUniversal k := by
  intro R _ _ I hI W' θ h
  simp only [map_map] at h ⊢
  obtain ⟨ψ, ⟨h1, h2⟩, h3⟩ := hW R I hI W' (θ.comp φ) h
  algebraize [φ.toRingHom, ψ.toRingHom]
  have : Algebra.Etale A B := hφ
  obtain ⟨χ, h4, h5⟩ := (Algebra.FormallyEtale.comp_bijective A B I hI).existsUnique
    ⟨θ.toRingHom, DFunLike.congr_fun h1.symm⟩
  refine ⟨χ.restrictScalars k, ⟨AlgHom.ext (DFunLike.congr_fun h4 :), (congrArg _ (RingHom.ext χ.commutes)).trans h2⟩,
    fun χ' ⟨h6, h7⟩ => ?_⟩
  exact AlgHom.ext (DFunLike.congr_fun (h5 ⟨χ'.toRingHom, DFunLike.congr_fun (h3 (χ'.comp φ) ⟨h6 ▸ rfl, h7⟩)⟩
    (AlgHom.ext (DFunLike.congr_fun h6 :))) :)

open DualNumber TrivSqZeroExt

theorem existsUnique_dualNumber (W' : Cover G n B[ε]) (t : A →ₐ[k] B)
    (h : W'.map (fstHom B B B).toRingHom = W.map (t : A →+* B)) :
    ∃! ψ : A →ₐ[k] B[ε], (fstHom k B B).comp ψ = t ∧ W.map (ψ : A →+* B[ε]) = W' :=
  hW.existsUnique (fstHom k B B) fst_surjective (kerIdeal_sq B B) W' t h.symm

theorem exists_tangent (t : A →ₐ[k] B) {c} (hc : (W.map (t : A →+* B)).IsDeformation c) : ∃ δ ∈ tangent t,
    ∀ w ∈ W.ring, mapCoeff δ.toAddMonoidHom w - c (Series.map (t : A →+* B) w) ∈ (W.map (t : A →+* B)).ring := by
  obtain ⟨W', h1, h2⟩ := exists_cover_dualNumber hc
  obtain ⟨ψ, ⟨rfl, rfl⟩, -⟩ := hW.existsUnique_dualNumber W' t h1
  exact ⟨(sndHom B B).restrictScalars k ∘ₗ ψ.toLinearMap, fun a b => by simp [add_comm],
    fun w hw => h2 _ (W.map_mem _ hw)⟩

theorem tangent_eq_zero {t : A →ₐ[k] B} {δ} (hδ : δ ∈ tangent t)
    (h : ∀ w ∈ W.ring, mapCoeff δ.toAddMonoidHom w ∈ (W.map (t : A →+* B)).ring) : δ = 0 := by
  have (δ : tangent t) : ∃ ψ : A →ₐ[k] B[ε], (∀ a, (ψ a).fst = t a) ∧ ∀ a, (ψ a).snd = δ.1 a :=
    ⟨.ofLinearMap (t.toLinearMap.prod δ.1) (TrivSqZeroExt.ext (map_one t) (tangent_one δ.2))
      fun a b => TrivSqZeroExt.ext (map_mul t a b) ((δ.2 a b).trans (add_comm ..)), fun _ => rfl, fun _ => rfl⟩
  choose ψ h1 h2 using this
  let e : Series G n B →+ Series G n B[ε] := mapCoeff (inrHom B B).toAddMonoidHom
  have he (δ) {f} (hf : f ∈ (W.map (t : A →+* B)).ring) : e f ∈ (W.map (ψ δ : A →+* B[ε])).ring := by
    induction hf using ring_induction with
    | add f h _ _ hf hh => simpa using add_mem hf hh
    | smul b f _ hf => convert Subalgebra.smul_mem _ hf (inl b : B[ε]) using 1; ext <;> simp [e, mul_comm]
    | base w hw =>
      convert Subalgebra.smul_mem _ (W.map_mem (ψ δ : A →+* B[ε]) hw) (ε : B[ε]) using 1
      ext <;> simp [e, h1]
  have h3 (w) : Series.map (ψ ⟨δ, hδ⟩ : A →+* B[ε]) w =
      Series.map (ψ 0 : A →+* B[ε]) w + e (mapCoeff δ.toAddMonoidHom w) := by ext <;> simp [e, h1, h2]
  have : ψ ⟨δ, hδ⟩ = ψ 0 := by
    refine (hW.existsUnique_dualNumber (W.map (ψ 0 : A →+* B[ε])) t ?_).unique
      ⟨AlgHom.ext (h1 _), Cover.ext (le_antisymm (ring_map_le fun w hw => ?_) (ring_map_le fun w hw => ?_))⟩
      ⟨AlgHom.ext (h1 _), rfl⟩
    · rw [map_map]; exact congrArg _ (RingHom.ext (h1 0))
    · rw [h3]; exact add_mem (W.map_mem _ hw) (he _ (h w hw))
    · rw [← sub_eq_of_eq_add (h3 w)]; exact sub_mem (W.map_mem _ hw) (he _ (h w hw))
  ext a
  exact (h2 ⟨δ, hδ⟩ a).symm.trans (this ▸ h2 0 a)

theorem exists_derivation [CharZero k] {Δ : A[X]} (hΔ : W.IsAdmissible Δ) (q) (D : Derivation k A A) (p) :
    ∃ D' : Derivation k A A, Keeps Δ D' q D p ∧ ∀ w ∈ W.ring, mapCoeff D'.toLinearMap.toAddMonoidHom w +
      (poly q * mapCoeff D.toLinearMap.toAddMonoidHom w + poly p * deriv w) ∈ W.ring := by
  let _ := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  have h1 (D : Derivation k A A) : IsVectorField (.id A) (mapCoeff D.toLinearMap.toAddMonoidHom : Series G n A → _) :=
    isVectorField_mapCoeff (comp_mem_tangent (.id k A) D)
  have h2 := ((h1 D).mul q).add ((isVectorField_deriv _).mul p)
  obtain ⟨c, hc, h3⟩ := h2.exists_isDeformation W
  obtain ⟨δ, hδ, h4⟩ := hW.exists_tangent (.id k A) hc
  let D' : Derivation k A A := -.mk' δ fun a b => by simp [hδ a b]; ring
  have h5 (w) (hw : w ∈ W.ring) : mapCoeff D'.toLinearMap.toAddMonoidHom w +
      (poly q * mapCoeff D.toLinearMap.toAddMonoidHom w + poly p * deriv w) ∈ (W.map (.id A)).ring := by
    convert sub_mem (h3 w hw) (h4 w hw) using 1
    ext; simp [D']; ring
  have h6 (D : Derivation k A A) :
      mapCoeff D.toLinearMap.toAddMonoidHom (poly Δ : Series G n A) = poly (onCoeff D Δ) :=
    eq_poly (by simp [coeff_poly_neg]) fun i j hj => by simp [coeff_poly_pos i hj]
  refine ⟨D', (dvd_of_eq Polynomial.map_id.symm).trans (((h1 D').add h2).dvd hΔ h5 ?_), by simpa only [map_id] using h5⟩
  simp only [h6, Series.map_id, deriv_poly, map_add, map_mul, add_assoc]

theorem movable [CharZero k] {Δ : A[X]} (hΔ : W.IsAdmissible Δ) : Movable k Δ :=
  fun q D p => (hW.exists_derivation hΔ q D p).imp fun _ => And.left

end IsUniversal
end Cover

end MainClauses.AnabelianReciprocity.Forms.Moduli
