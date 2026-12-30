import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Basic
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Rado

namespace ArtinSoluble.Charts
open Matrix Function

variable {ι R S : Type} [CommRing R] [CommRing S] [Fintype ι] {c : ι → ι}

lemma form_smul (r : R) (v v' : ι ⊕ ι → R) : form c (r • v) (r • v') = r * r * form c v v' := by
  simp only [form, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma form_map (f : R →+* S) (v v' : ι ⊕ ι → R) : form c (f ∘ v) (f ∘ v') = f (form c v v') := by
  simp [form]

lemma form_comm (v v' : ι ⊕ ι → R) : form c v v' = form c v' v :=
  Finset.sum_congr rfl fun _ _ => by ring

lemma form_mulVec (M : Matrix (ι ⊕ ι) ι R) (x : ι → R) (v : ι ⊕ ι → R) :
    form c v (M *ᵥ x) = ∑ j, form c v (fun k => M k j) * x j := by
  simp only [form, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableEq ι] {w : (ι → ι ⊕ ι) → R}

lemma IsSkew.form_eq_zero {G : Matrix ι ι R} (h : IsSkew c G) (hc : Involutive c) {v v' : ι ⊕ ι → R}
    (hv : v ∈ graph ∅ G) (hv' : v' ∈ graph ∅ G) : form c v v' = 0 := by
  simp only [mem_graph', chartCoordinate_empty, complementCoordinate_empty] at hv hv'
  simp only [form, hv, hv', Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have := h (c i) j
  rw [hc i] at this
  rw [this]; ring

theorem isLagr_graph {G : Matrix ι ι R} (hc : Involutive c) (h : IsSkew c G)
    (inv : ∀ i, ∃ g : Equiv.Perm ι, g i = c i ∧ ∀ a b, G (g a) (g b) = G a b) :
    IsLagrangianPlucker c (pluckerVector₂ (frame ∅ G)) where
  isPlucker := isPlucker_pluckerVector₂ _
  invol := hc
  iso a i j := by
    rw [cols_pluckerVector₂]
    exact h.form_eq_zero hc (frame_mulVec_mem ∅ G _) (frame_mulVec_mem ∅ G _)
  inv i := by
    obtain ⟨g, hg, hG⟩ := inv i
    refine ⟨g, hg, fun a => ?_⟩
    unfold pluckerVector₂
    rw [← det_submatrix_equiv_self g]
    congr 1
    ext k l
    rcases h : a k with x | x <;> simp [h, hG, Matrix.one_apply]

namespace IsLagrangianPlucker

lemma smul (h : IsLagrangianPlucker c w) (r : R) : IsLagrangianPlucker c (r • w) where
  isPlucker := h.isPlucker.smul r
  invol := h.invol
  iso a i j := (form_smul r (fun k => cols w a k i) (fun k => cols w a k j)).trans (by
    rw [h.iso, mul_zero])
  inv i := (h.inv i).imp fun _ hg => ⟨hg.1, fun a => congrArg (r * ·) (hg.2 a)⟩

lemma of_smul {r : R} (h : IsLagrangianPlucker c (r • w)) (hr : IsLeftRegular r) : IsLagrangianPlucker c w where
  isPlucker := h.isPlucker.of_smul hr
  invol := h.invol
  iso a i j := hr.mul hr <|
    ((form_smul r (fun k => cols w a k i) (fun k => cols w a k j)).symm.trans (h.iso a i j)).trans
      (mul_zero _).symm
  inv i := (h.inv i).imp fun _ hg => ⟨hg.1, fun a => hr (hg.2 a)⟩

lemma map (h : IsLagrangianPlucker c w) (f : R →+* S) : IsLagrangianPlucker c (f ∘ w) where
  isPlucker := h.isPlucker.map f
  invol := h.invol
  iso a i j := (form_map f (fun k => cols w a k i) (fun k => cols w a k j)).trans (by
    rw [h.iso, map_zero])
  inv i := (h.inv i).imp fun _ hg => ⟨hg.1, fun a => congrArg f (hg.2 a)⟩

lemma of_map {f : R →+* S} (h : IsLagrangianPlucker c (f ∘ w)) (hf : Injective f) : IsLagrangianPlucker c w where
  isPlucker := h.isPlucker.of_map hf
  invol := h.invol
  iso a i j := hf <|
    ((form_map f (fun k => cols w a k i) (fun k => cols w a k j)).symm.trans (h.iso a i j)).trans
      (map_zero f).symm
  inv i := (h.inv i).imp fun _ hg => ⟨hg.1, fun a => hf (hg.2 a)⟩

theorem exists_ne_zero_field {k : Type} [Field k] {w : (ι → ι ⊕ ι) → k} (h : IsLagrangianPlucker c w)
    {a : ι → ι ⊕ ι} (ha : w a ≠ 0) : ∃ J, w (sel J) ≠ 0 := by
  have hw := h.isPlucker.eq_smul_pluckerVector₂ ha.isUnit
  have h1 := h.isPlucker.inverse_cols_submatrix ha.isUnit
  generalize Ring.inverse (w a) • cols w a = M at hw h1
  generalize w a = r at hw ha
  subst hw
  replace h := h.of_smul ha.isUnit.isRegular.left
  have hM : cols (pluckerVector₂ M) a = M := by simp [cols_pluckerVector₂, h1]
  refine (exists_principal_of_frame M (fun x hx => ?_) h.invol (fun x y => ?_) fun i => ?_).imp
    fun J => mul_ne_zero ha
  · rw [← one_mulVec x, ← h1]; exact funext fun i => congrFun hx (a i)
  · have := h.iso a
    rw [hM] at this
    rw [form_mulVec]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [form_comm, form_mulVec]; simp [this]
  · obtain ⟨g, hg, hw⟩ := h.inv i
    let b := Sum.map g.symm g.symm ∘ a ∘ g
    refine ⟨g, hg, (M.submatrix b id).adjugate.submatrix id g.symm, ?_⟩
    ext x j
    change _ = (M * (M.submatrix b id).adjugate) x (g.symm j)
    rw [← cols_pluckerVector₂]
    conv_lhs => rw [← hM]
    refine Eq.trans (congrArg (pluckerVector₂ M) (funext fun l => ?_)) (hw _)
    by_cases hl : l = j <;> simp [hl, b]

theorem exists_isUnit [IsLocalRing R] (h : IsLagrangianPlucker c w) {a : ι → ι ⊕ ι} (ha : IsUnit (w a)) :
    ∃ J, IsUnit (w (sel J)) :=
  ((h.map (IsLocalRing.residue R)).exists_ne_zero_field (a := a) (ha.map _).ne_zero).imp
    fun _ => (IsLocalRing.residue_ne_zero_iff_isUnit _).1

theorem eq_zero [IsDomain R] (h : IsLagrangianPlucker c w) (h0 : ∀ J, w (sel J) = 0) (a : ι → ι ⊕ ι) : w a = 0 := by
  by_contra ha
  obtain ⟨J, hJ⟩ := (h.map (algebraMap R (FractionRing R))).exists_ne_zero_field (a := a) (by simpa)
  simp [h0] at hJ

theorem exists_dvd [IsDomain R] [ValuationRing R] (h : IsLagrangianPlucker c w) : ∃ J, ∀ a, w (sel J) ∣ w a := by
  classical
  have : Nonempty (ι → ι ⊕ ι) := ⟨Sum.inl⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun a => Ideal.span {w a}
  replace hb (a) : w b ∣ w a := Ideal.span_singleton_le_span_singleton.1 (hb a)
  by_cases h0 : w b = 0
  · exact ⟨∅, fun a => (dvd_zero _).trans (h0 ▸ hb a)⟩
  choose v hv using hb
  have h' : IsLagrangianPlucker c (w b • v) := by convert h; exact (funext hv).symm
  obtain ⟨J, hJ⟩ := (h'.of_smul (mul_right_injective₀ h0)).exists_isUnit (a := b)
    (by rw [(mul_eq_left₀ h0).1 (hv b).symm]; exact isUnit_one)
  exact ⟨J, fun a => by rw [hv a, hv (sel J)]; exact mul_dvd_mul_left _ hJ.dvd⟩

theorem dvd [IsDomain R] [IsIntegrallyClosed R] (h : IsLagrangianPlucker c w) {e : R} (he : ∀ J, e ∣ w (sel J))
    (a : ι → ι ⊕ ι) : e ∣ w a := by
  obtain rfl | h0 := eq_or_ne e 0
  · simpa using h.eq_zero (by simpa using he) a
  let K := FractionRing R
  let f := algebraMap R K
  have hf : Injective f := IsFractionRing.injective R K
  have h0' : f e ≠ 0 := (map_ne_zero_iff f hf).2 h0
  by_contra hn
  have hx : f (w a) / f e ∉ (integralClosure R K).toSubring := fun hx => by
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral R _ from hx)
    exact hn ⟨r, hf (by rw [map_mul, show f r = _ from hr, mul_div_cancel₀ _ h0'])⟩
  have : IsIntegrallyClosedIn (integralClosure R K).toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure R K) K)
  obtain ⟨V, hV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
  let g : R →+* V := f.codRestrict V fun r => hV ((integralClosure R K).algebraMap_mem r)
  obtain ⟨J, hJ⟩ := (h.map g).exists_dvd
  obtain ⟨t, ht⟩ := (map_dvd g (he J)).trans (hJ a)
  have : f (w a) = f e * t := congrArg Subtype.val ht
  exact hxV (by rw [this, mul_div_cancel_left₀ _ h0']; exact t.2)

theorem exists_div [IsDomain R] [IsIntegrallyClosed R] (h : IsLagrangianPlucker c w) {e : R} (h0 : e ≠ 0)
    {D : Finset ι → R} (hD : ∀ J, w (sel J) = e * D J) :
    ∃ v, w = e • v ∧ IsLagrangianPlucker c v ∧ ∀ J, v (sel J) = D J := by
  choose v hv using h.dvd fun J => ⟨_, hD J⟩
  obtain rfl : w = e • v := funext hv
  exact ⟨v, rfl, h.of_smul (mul_right_injective₀ h0), fun J => mul_left_cancel₀ h0 (hD J)⟩

end IsLagrangianPlucker

end ArtinSoluble.Charts
