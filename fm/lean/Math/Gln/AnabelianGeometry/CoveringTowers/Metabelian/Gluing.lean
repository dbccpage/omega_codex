import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Birkhoff
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Gauge

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle

open MvPowerSeries

variable {p n : ℕ} [Fact p.Prime] {O : Type} [Monoid O]

theorem one_map_constantCoeff : (1 : Square n (Plane p)).map constantCoeff = 1 :=
  Matrix.map_one _ rfl constantCoeff_one

variable (p n) in
structure VariableChange where
  hom : Ambient p n →+* Ambient p n
  base : Plane p →+* Plane p
  mem : ∀ f F, (∀ d, coeff d F ∈ away f) → ∀ d, coeff d (hom F) ∈ away (base f)
  const : ∀ F a, constantCoeff F = algebraMap _ _ a → constantCoeff (hom F) = algebraMap _ _ (base a)
  hom_ofPlane : ∀ a, hom (ofPlane a) = ofPlane (base a)
  origin : ∀ a, constantCoeff (base a) = constantCoeff a

namespace VariableChange

def plane (α : Plane p ≃+* Plane p) (h : ∀ a, constantCoeff (α a) = constantCoeff a) :
    VariableChange p n where
  hom := map (extend α)
  base := α
  mem _ _ hF d := extend_mem_away α (hF d)
  const _ _ hF := by simp [hF]
  hom_ofPlane _ := by simp [ofPlane]
  origin := h

theorem plane_hom_map (α : Plane p ≃+* Plane p) (h) (F : Total p n) :
    (plane α h).hom (F.map (algebraMap _ _)) = (F.map (α : Plane p →+* Plane p)).map (algebraMap _ _) := by
  ext d
  simp [plane]

theorem exists_transverse {s : Index n → Transverse p n} (hs : ∀ j, constantCoeff (s j) = 0) :
    ∃ t : VariableChange p n, t.base = .id _ ∧
      ⇑t.hom = subst fun j => (map (algebraMap ℤ_[p] (PlaneField p)) (s j) : Ambient p n) := by
  have h₀ (j) : constantCoeff (map (algebraMap ℤ_[p] (PlaneField p)) (s j)) = 0 := by simp [hs]
  have h := hasSubst_of_constantCoeff_zero h₀
  obtain ⟨β, hβ⟩ : ∃ β : Ambient p n →+* Ambient p n,
      ⇑β = subst fun j => (map (algebraMap ℤ_[p] (PlaneField p)) (s j) : Ambient p n) :=
    ⟨(substAlgHom h).toRingHom, coe_substAlgHom h⟩
  have hC (c) : β (C c) = C c := by rw [hβ, subst_C]
  refine ⟨⟨β, .id _, fun f F hF d => ?_, fun F a hF => ?_, fun _ => hC _, fun _ => rfl⟩, rfl, hβ⟩
  · rw [hβ, coeff_subst h]
    refine finsum_induction (· ∈ away f) (zero_mem _) (fun _ _ => add_mem) fun e => mul_mem (hF e) ?_
    simp only [← map_pow, ← map_finsuppProd, coeff_map]
    rw [IsScalarTower.algebraMap_apply ℤ_[p] (Plane p)]
    exact Subalgebra.algebraMap_mem _ _
  · have := constantCoeff_subst_eq_zero h h₀ (f := F - C (constantCoeff F)) (by simp)
    rwa [← hβ, map_sub, hC, map_sub, constantCoeff_C, sub_eq_zero, hF] at this

variable (t : VariableChange p n) {f : Plane p} {u : Square n (Plane p)} {g : Square n (Ambient p n)}

theorem map_origin (u : Square n (Plane p)) : (u.map t.base).map constantCoeff = u.map constantCoeff :=
  Matrix.ext fun _ _ => t.origin _

theorem isGauge (h : IsGauge f u g) : IsGauge (t.base f) (u.map t.base) (g.map t.hom) :=
  ⟨fun i j => t.mem _ _ (h.mem i j), Matrix.ext fun i j => t.const _ _ (congrFun₂ h.const i j)⟩

omit [Monoid O] in
theorem intertwines {r r' : O → Square n (Ambient p n)} (h : Intertwines f r r' u g) :
    Intertwines (t.base f) (fun z => (r z).map t.hom) (fun z => (r' z).map t.hom) (u.map t.base)
      (g.map t.hom) where
  isGauge := t.isGauge h.isGauge
  det := by simp only [← RingHom.mapMatrix_apply, ← RingHom.map_det, h.det, t.hom_ofPlane]
  comm z := by rw [← Matrix.map_mul, h.comm, Matrix.map_mul]

def Refines (f : Fin 2 → Plane p) : Prop := ∀ k, f k ≠ 0 ∧ X k ∣ f k ∧ t.base (X k) ∣ f k

structure Induces (τ : O → Total p n) (σ : O → Square n (Plane p)) (θ : O ≃* O)
    (u : Square n (Plane p)) : Prop where
  trace : ∀ z, (τ (θ z)).map (algebraMap _ _) = t.hom ((τ z).map (algebraMap _ _))
  comm : ∀ z, σ (θ z) * u = u * (σ z).map t.base
  isUnit : IsUnit u.det

end VariableChange

variable {τ : O → Total p n} {σ : O →* Square n (Plane p)} {Θ Θ' : Square n (Ambient p n)}

variable (τ σ Θ) in
structure IsBundle : Prop where
  isGauge : IsGauge (X 0 * X 1) 1 Θ
  exists_rep : ∃ r : Fin 2 → O →* Square n (Ambient p n), (∀ k z, ∃ u, IsGauge (X k) u (r k z)) ∧
    (∀ k z, (r k z).trace = (τ z).map (algebraMap (Plane p) (PlaneField p))) ∧ ∀ z, r 1 z * Θ = Θ * r 0 z
  symmetry : ∀ (t : VariableChange p n) f θ u, t.Refines f → t.Induces τ σ θ u →
    ∃ (u' : Square n (Plane p)) (g : Fin 2 → Square n (Ambient p n)),
      u'.map constantCoeff = u.map constantCoeff ∧ (∀ k, IsGauge (f k) u' (g k)) ∧
        Θ * g 0 = g 1 * Θ.map t.hom

theorem IsBundle.change (h : IsBundle τ σ Θ) {v : Square n (Plane p)} {c : ℤ_[p]} (hc : IsUnit c)
    (hv : v.map constantCoeff = c • 1) {a : Fin 2 → Square n (Ambient p n)}
    (ha : ∀ k, IsGauge (X k) v (a k)) (e : Θ * a 0 = a 1 * Θ') : IsBundle τ σ Θ' := by
  have hu : IsUnit v.det := isUnit_det_of_constantCoeff (by simpa [hv] using hc.pow _)
  choose b hb hba hab using fun k => (ha k).exists_inverse hu
  have e₁ : Θ' = b 1 * Θ * a 0 := by rw [mul_assoc, e, ← mul_assoc, hba, one_mul]
  have e₂ : Θ' * b 0 = b 1 * Θ := by rw [e₁, mul_assoc, hab, mul_one]
  refine ⟨?_, ?_, fun t f θ u hf ht => ?_⟩
  · have := (((hb 1).mono (dvd_mul_left ..)).mul h.isGauge).mul ((ha 0).mono (dvd_mul_right ..))
    rwa [mul_one, Matrix.nonsing_inv_mul _ hu, ← e₁] at this
  · obtain ⟨r, hr, ht, hΘ⟩ := h.exists_rep
    choose r' hr' ht' using fun k => exists_conjugate (r k) (hab k)
    refine ⟨r', fun k z => ?_, fun k z => (ht' k z).trans (ht k z), fun z => ?_⟩
    · obtain ⟨u, hu⟩ := hr k z
      exact ⟨_, hr' k z ▸ ((hb k).mul hu).mul (ha k)⟩
    · rw [hr', hr', mul_assoc _ (a 1), ← e]
      simp only [← mul_assoc, e₂]
      rw [mul_assoc (b 1), hΘ, ← mul_assoc]
  · obtain ⟨u', g, hu', hg, hΘ⟩ := h.symmetry t f θ u hf ht
    refine ⟨v⁻¹ * u' * v.map t.base, fun k => b k * g k * (a k).map t.hom, ?_,
      fun k => (((hb k).mono (hf k).2.1).mul (hg k)).mul ((t.isGauge (ha k)).mono (hf k).2.2), ?_⟩
    · have : u'.map constantCoeff * v.map constantCoeff = v.map constantCoeff * u'.map constantCoeff := by
        simp [hv]
      rw [Matrix.map_mul, Matrix.map_mul, t.map_origin, mul_assoc, this, ← Matrix.map_mul,
        ← Matrix.map_mul, Matrix.nonsing_inv_mul_cancel_left _ _ hu, hu']
    · rw [mul_assoc (b 1 * g 1), ← Matrix.map_mul, ← e, Matrix.map_mul]
      simp only [← mul_assoc, e₂]
      rw [mul_assoc (b 1), hΘ, ← mul_assoc]

theorem isUnit_natCast_of_pos_of_lt {m : ℕ} (h : 0 < m) (hm : m < p) : IsUnit (m : ℤ_[p]) :=
  PadicInt.isUnit_iff.2 <| PadicInt.norm_natCast_eq_one_iff.2 <|
    (Nat.Prime.coprime_iff_not_dvd Fact.out).2 (Nat.not_dvd_of_pos_of_lt h hm)

theorem isUnit_card_index (h : IsDatum τ σ) : IsUnit (Fintype.card (Index n) : ℤ_[p]) := by
  have := h.genus
  have := h.prime
  apply isUnit_natCast_of_pos_of_lt <;> simp <;> omega

variable (τ σ Θ) in
structure IsGluing (r : Fin 2 → O →* Square n (Ambient p n)) : Prop where
  isDatum : IsDatum τ σ
  isGauge : ∀ k z, IsGauge (X k) (σ z) (r k z)
  trace : ∀ k z, (r k z).trace = (τ z).map (algebraMap (Plane p) (PlaneField p))
  intertwines : Intertwines (X 0 * X 1) (r 1) (r 0) 1 Θ

theorem exists_isGluing (h : IsDatum τ σ) : ∃ Θ r, IsGluing τ σ Θ r := by
  choose r hr ht using fun k => exists_chart_representation h (planeVariable_ne_zero k) (constantCoeff_X k)
  obtain ⟨Θ, hΘ⟩ := exists_intertwines (u := 1) (isUnit_card_index h) h.spans
    (mul_ne_zero (planeVariable_ne_zero 0) (planeVariable_ne_zero 1)) (by simp) (r 1) (r 0)
    (fun z => (hr 1 z).mono (dvd_mul_left ..)) (fun z => (hr 0 z).mono (dvd_mul_right ..))
    (fun z => by rw [ht, ht]) (by simp) (by simp)
  exact ⟨Θ, r, h, hr, ht, hΘ⟩

namespace IsGluing

variable {r : Fin 2 → O →* Square n (Ambient p n)} (h : IsGluing τ σ Θ r)
include h

theorem exists_symmetry {t : VariableChange p n} {f θ u} (hf : t.Refines f) (ht : t.Induces τ σ θ u) :
    ∃ g : Fin 2 → Square n (Ambient p n),
      (∀ k, Intertwines (f k) (fun z => r k (θ z)) (fun z => (r k z).map t.hom) u (g k)) ∧
        Θ * g 0 = g 1 * Θ.map t.hom := by
  have hσ := SpansOffOrigin.comp h.isDatum.spans θ
  have H (k) : ∃ g, Intertwines (f k) (fun z => r k (θ z)) (fun z => (r k z).map t.hom) u g :=
    exists_intertwines (isUnit_card_index h.isDatum) hσ (hf k).1
      (by obtain ⟨c, hc⟩ := (hf k).2.1; simp [hc]) ((r k).comp θ.toMonoidHom)
      (t.hom.mapMatrix.toMonoidHom.comp (r k)) (fun z => (h.isGauge k _).mono (hf k).2.1)
      (fun z => (t.isGauge (h.isGauge k z)).mono (hf k).2.2)
      (fun z => (h.trace k _).trans <| (ht.trace z).trans <| by
        rw [← h.trace k, AddMonoidHom.map_trace]; rfl) ht.isUnit ht.comm
  choose g hg using H
  have hΘ : Intertwines (X 0 * X 1) (fun z => r 1 (θ z)) (fun z => r 0 (θ z)) 1 Θ :=
    ⟨h.intertwines.isGauge, h.intertwines.det, fun _ => h.intertwines.comm _⟩
  exact ⟨g, hg, ((hg 1).mul (t.intertwines h.intertwines)).unique (hΘ.mul (hg 0)) h.isDatum.genus
    (hσ.span_eq_top fun _ => h.isGauge 1 _) (by simpa using ht.isUnit) (by simp) (by simp)⟩

theorem isBundle : IsBundle τ σ Θ where
  isGauge := h.intertwines.isGauge
  exists_rep := ⟨r, fun k z => ⟨_, h.isGauge k z⟩, h.trace, h.intertwines.comm⟩
  symmetry _ _ _ u hf ht :=
    let ⟨g, hg, e⟩ := h.exists_symmetry hf ht
    ⟨u, g, rfl, fun k => (hg k).isGauge, e⟩

theorem exists_involution : ∃ (u : Square n (Plane p)) (g : Fin 2 → Square n (Ambient p n)),
    u.map constantCoeff = 1 ∧ (∀ k, IsGauge (X k) u (g k)) ∧
      (∀ k, g k * (g k).map (map (extend (negation p))) = 1) ∧
      Θ * g 0 = g 1 * Θ.map (map (extend (negation p))) := by
  let t : VariableChange p n := .plane (negation p) fun a => by
    rw [negation_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
    simp
  obtain ⟨θ, hθ, hτ, v, hv₀, hv⟩ := h.isDatum.involution
  obtain ⟨c, hu₀, hdet⟩ := exists_det_smul_eq_one (isUnit_card_index h.isDatum) hv₀
  have ht : t.Induces τ σ θ (c • v) := ⟨fun z => by rw [VariableChange.plane_hom_map, hτ]; rfl,
    fun z => by rw [Matrix.mul_smul, Matrix.smul_mul, hv]; rfl, hdet ▸ isUnit_one⟩
  generalize c • v = u at hu₀ hdet ht
  obtain ⟨g, hg, e⟩ := h.exists_symmetry (f := X)
    (fun k => ⟨planeVariable_ne_zero k, dvd_rfl, by simp [t, VariableChange.plane]⟩) ht
  refine ⟨u, g, hu₀, fun k => (hg k).isGauge, fun k => ?_, e⟩
  have hr := SpansOffOrigin.span_eq_top h.isDatum.spans (h.isGauge k)
  have hθθ (z) : r k (θ (θ z)) = r k z := Burnside.eq_of_trace_mul_eq hr fun z' => by
    rw [← map_mul, ← map_mul, h.trace, h.trace, hθ]
  have htt (B : Square n (Ambient p n)) : (B.map t.hom).map t.hom = B := by
    ext i j d
    simp [t, VariableChange.plane]
  have h₁ : Intertwines (X k) (r k) (fun z => (r k (θ z)).map t.hom) u (g k) :=
    ⟨(hg k).isGauge, (hg k).det, fun z => by rw [← hθθ z]; exact (hg k).comm _⟩
  refine Intertwines.unique (f := 1) ⟨.one, by simp, fun z => by rw [htt, mul_one, one_mul]⟩
    (h₁.mul (t.intertwines (hg k))) h.isDatum.genus hr (by simp) ?_ ?_
  · rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet]
    simp
  · rw [Matrix.map_mul, t.map_origin, hu₀, one_map_constantCoeff, mul_one]

end IsGluing

theorem exists_even_isBundle (h : IsDatum τ σ) :
    ∃ Θ, IsBundle τ σ Θ ∧ Θ.map (map (extend (negation p))) = Θ := by
  obtain ⟨Θ, r, hr⟩ := exists_isGluing h
  obtain ⟨u, g, hu, hg, hgg, e⟩ := hr.exists_involution
  generalize map (σ := Index n) (extend (negation p)) = β at hgg e ⊢
  have hp : 2 < p := by have := h.prime; omega
  have h2 : IsUnit (2 : ℤ_[p]) := isUnit_natCast_of_pos_of_lt two_pos hp
  have hv : (1 + u).map constantCoeff = (2 : ℤ_[p]) • 1 := by
    rw [Matrix.map_add _ (map_add _), hu, two_smul, one_map_constantCoeff]
  have ha (k) := IsGauge.one.add (hg k)
  have hβ (k) : g k * (1 + g k).map β = 1 + g k := by
    rw [Matrix.map_add _ (map_add _), mul_add, hgg, add_comm]
    simp
  obtain ⟨b, -, hba, hab⟩ := (ha 1).exists_inverse
    (isUnit_det_of_constantCoeff (by simpa [hv] using h2.pow _))
  obtain ⟨Θ', e'⟩ : ∃ Θ', Θ * (1 + g 0) = (1 + g 1) * Θ' :=
    ⟨b * (Θ * (1 + g 0)), by rw [← mul_assoc _ b, hab, one_mul]⟩
  refine ⟨Θ', hr.isBundle.change h2 hv ha e', (IsUnit.of_mul_eq_one _ hab).mul_left_cancel ?_⟩
  conv_lhs => rw [← hβ 1, mul_assoc, ← Matrix.map_mul, ← e', Matrix.map_mul, ← mul_assoc, ← e,
    mul_assoc, hβ, e']

theorem constantCoeff_algEquiv_apply {α : Plane p ≃ₐ[ℤ_[p]] Plane p}
    (h : ∀ j, constantCoeff (α (X j)) = 0) (a : Plane p) : constantCoeff (α a) = constantCoeff a := by
  have hle : RingHom.ker (constantCoeff : Plane p →+* ℤ_[p]) ≤
      RingHom.ker (constantCoeff.comp (α : Plane p →+* Plane p)) := by
    rw [← RegularLocal.span_X_eq_ker_constantCoeff]
    exact Ideal.span_le.2 (Set.range_subset_iff.2 h)
  have hC (c) : α (C c) = C c := α.commutes c
  have e : constantCoeff (α (a - C (constantCoeff a))) = 0 := @hle (a - C (constantCoeff a)) (by simp)
  rwa [map_sub α, hC, map_sub, constantCoeff_C, sub_eq_zero] at e

theorem IsBundle.isSymmetric (hΘ : IsBundle τ σ Θ) (h : IsDatum τ σ) : IsSymmetric Θ where
  isGauge := hΘ.isGauge
  transverse A hA := by
    obtain ⟨θ, s, hs, hτ, u, hu, hσ⟩ := h.transverse A hA
    obtain ⟨t, hb, ht⟩ := VariableChange.exists_transverse fun j => (hs j).1
    obtain ⟨u', g, hu', hg, e⟩ := hΘ.symmetry t X θ u
      (fun k => ⟨planeVariable_ne_zero k, dvd_rfl, by simp [hb]⟩)
      ⟨fun z => by
        rw [hτ, ht, map_subst (hasSubst_of_constantCoeff_zero fun j => by simp [(hs j).1])]
        simp only [map_map, ← IsScalarTower.algebraMap_eq],
        hb ▸ hσ, isUnit_det_of_constantCoeff (hu ▸ SymplecticGroup.symplectic_det hA)⟩
    exact ⟨s, u', g, hs, hu'.trans hu, hg, ht ▸ e⟩
  plane B hB := by
    obtain ⟨θ, α, hα, hX, hτ, u, hu, hσ⟩ := h.plane B hB
    obtain ⟨u', g, hu', hg, e⟩ := hΘ.symmetry
      (.plane α.toRingEquiv (constantCoeff_algEquiv_apply fun j => (hα j).1)) (fun k => X k * α (X k)) θ u
      (fun k => ⟨by simp [planeVariable_ne_zero], dvd_mul_right .., dvd_mul_left ..⟩)
      ⟨fun z => by rw [VariableChange.plane_hom_map, hτ]; rfl, hσ,
        isUnit_det_of_constantCoeff (by simp [hu])⟩
    exact ⟨α, u', g, hα, hX, hu'.trans hu, hg, e⟩

theorem exists_bundle (h : IsDatum τ σ) :
    ∃ (Θ : Matrix (Index n) (Index n) (Ambient p n))
      (r : Fin 2 → O →* Matrix (Index n) (Index n) (Ambient p n)),
      IsSymmetric Θ ∧ IsPolar Θ ∧ (∀ k z i j, InChart (X k) (r k z i j)) ∧
      (∀ k z, (r k z).trace = (τ z).map (algebraMap (Plane p) (PlaneField p))) ∧
      ∀ z, r 1 z * Θ = Θ * r 0 z := by
  obtain ⟨Θ, hΘ, he⟩ := exists_even_isBundle h
  obtain ⟨Θ', g, -, hp, hg, e⟩ := exists_isPolar (by have := h.prime; omega) hΘ.isGauge he
  have hΘ' := hΘ.change isUnit_one (one_map_constantCoeff.trans (one_smul ..).symm) hg e
  obtain ⟨r, hr, ht⟩ := hΘ'.exists_rep
  exact ⟨Θ', r, hΘ'.isSymmetric h, hp, fun k z => (hr k z).choose_spec.mem, ht⟩

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle
