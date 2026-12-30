import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.PolynomialBounds
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence ArtinGalois.Aut

section temp
variable {F : Type} [Field F] [NumberField F]

theorem mem_lsum {z : ℂ} (L : List (RamanujanSelberg.Form F)) (g : RamanujanSelberg.Form F → Multiset ℂ) :
    z ∈ (L.map g).sum ↔ ∃ f ∈ L, z ∈ g f := by
  induction L with
  | nil => simp
  | cons f L ih => simp [Multiset.mem_add, ih]

theorem ps_add (s t : Multiset ℂ) (m : ℕ) : ps (s + t) m = ps s m + ps t m := by simp [ps]

theorem ps_lsum (L : List (RamanujanSelberg.Form F)) (g : RamanujanSelberg.Form F → Multiset ℂ) (m : ℕ) :
    ps (L.map g).sum m = (L.map fun f => ps (g f) m).sum := by
  induction L with
  | nil => simp [ps]
  | cons f L ih => simp [ps_add, ih]

theorem temperedAE_of_dL_eq_ps_of_norm_one {L : List (RamanujanSelberg.Form F)} (h : AllSpherical L) (M : RamanujanSelberg.Pl F → Multiset ℂ)
    (hM : ∀ᶠ v in cofinite, (∀ z ∈ M v, ‖z‖ = 1) ∧ ∀ m, 0 < m → dL L v m = ps (M v) m) :
    ∀ f ∈ L, f.IsTemperedAtAlmostAllPlaces := by
  intro f hf
  have hsph : ∀ᶠ v in cofinite, ∀ g ∈ L.toFinset, ∃ a, RamanujanSelberg.Sat v g.φ a :=
    (eventually_all_finset _).2 fun g hg => h g (List.mem_toFinset.1 hg)
  filter_upwards [hM, hsph] with v hv hs
  have hs' : ∀ g ∈ L, ∃ a, RamanujanSelberg.Sat v g.φ a := fun g hg => hs g (List.mem_toFinset.2 hg)
  refine ⟨sat f.φ v, ArtinGaloisProofs.WeakTransferDataEquality.sat_spec (hs' f hf), fun z hz => ?_⟩
  have hA0 : (0 : ℂ) ∉ (L.map fun g => sat g.φ v).sum := by
    intro h0
    obtain ⟨g, hg, h0'⟩ := (mem_lsum L _).1 h0
    exact ArtinGaloisProofs.WeakTransferDataEquality.sat_zero g.cusp.ne (ArtinGaloisProofs.WeakTransferDataEquality.sat_spec (hs' g hg)) h0'
  have hM0 : (0 : ℂ) ∉ M v := fun h0 => by have := hv.1 0 h0; simp at this
  have hps : ∀ m, 0 < m → ps (L.map fun g => sat g.φ v).sum m = ps (M v) m := fun m hm => by
    rw [← hv.2 m hm, listDatum_apply, ps_lsum]; rfl
  have hAM := ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps hA0 hM0 hps
  have hz' : z ∈ (L.map fun g => sat g.φ v).sum := (mem_lsum L _).2 ⟨f, hf, hz⟩
  rw [hAM] at hz'
  exact hv.1 z hz'

theorem char_unit (hR1 : ArtinGalois.EL.R1) {χ : RamanujanSelberg.Form F} (hχ : χ.n = 1) {v : RamanujanSelberg.Pl F} {z : ℂ} (hz : z ∈ sat χ.φ v) :
    ‖z‖ = 1 := by
  unfold sat at hz
  split_ifs at hz with h
  · have ha := h.choose_spec
    have hcard : h.choose.card = 1 := ha.1.trans hχ
    obtain ⟨α, hα⟩ := Multiset.card_eq_one.1 hcard
    obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.WeakTransferDataEquality.exists_unif v
    have e1 := ha.2.2 ϖ hϖ χ.n le_rfl 1
    rw [ArtinGaloisProofs.WeakTransferDataEquality.hecke_top ha.2.1, one_mul, Nat.sub_self, mul_zero, pow_zero, one_mul] at e1
    have hloc := ((hR1 F F).1 χ v hχ).2.2.1 ϖ
    unfold ArtinGalois.EL.loc at hloc
    rw [e1] at hloc
    have h1 : χ.φ 1 ≠ 0 := by
      intro h0; rw [h0] at hloc; simp at hloc
    rw [mul_div_assoc, div_self h1, mul_one, hα, hχ] at hloc
    have hα1 : ‖α‖ = 1 := by simpa [Multiset.esymm, Multiset.powersetCard_one] using hloc
    rw [hα, Multiset.mem_singleton] at hz
    rw [hz, hα1]
  · simp at hz

theorem temperedAE_of_ae_star {f g : RamanujanSelberg.Form F} (hg : Sph g.φ) (hf : f.IsTemperedAtAlmostAllPlaces) (hae : EqAtAlmostAllPlaces (cuspFormDatum g) (star (cuspFormDatum f))) :
    g.IsTemperedAtAlmostAllPlaces := by
  have := temperedAE_of_dL_eq_ps_of_norm_one (L := [g]) (fun h hh => by rw [List.mem_singleton.1 hh]; exact hg)
    (fun v => (sat f.φ v).map (starRingEnd ℂ)) ?_ g (List.mem_singleton_self g)
  · exact this
  filter_upwards [hf, hae] with v ⟨a, ha, hu⟩ hv
  rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha]
  refine ⟨fun z hz => ?_, fun m hm => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [Complex.norm_conj]; exact hu y hy
  · rw [listDatum_cons, listDatum_nil, add_zero, hv m hm, Pi.star_apply, Pi.star_apply]
    simp only [cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha, ps, Multiset.map_map, Function.comp_def]
    rw [Complex.star_def, map_multiset_sum, Multiset.map_map]
    simp [map_pow]

theorem ps_prod (s t : Multiset ℂ) (m : ℕ) : ps (s.bind fun x => t.map (x * ·)) m = ps s m * ps t m := by
  simp only [ps, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, mul_pow]
  simp_rw [Multiset.sum_map_mul_left]
  rw [Multiset.sum_map_mul_right]

theorem temperedAE_of_ae_dL_mul {f g : RamanujanSelberg.Form F} (hf : f.IsTemperedAtAlmostAllPlaces) (hg : g.IsTemperedAtAlmostAllPlaces) {L : List (RamanujanSelberg.Form F)} (hL : AllSpherical L)
    (hae : EqAtAlmostAllPlaces (dL L) (cuspFormDatum f * cuspFormDatum g)) : ∀ h ∈ L, h.IsTemperedAtAlmostAllPlaces := by
  refine temperedAE_of_dL_eq_ps_of_norm_one hL (fun v => (sat f.φ v).bind fun x => (sat g.φ v).map (x * ·)) ?_
  filter_upwards [hf, hg, hae] with v ⟨a, ha, hu⟩ ⟨b, hb, hu'⟩ hv
  rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq g hb]
  refine ⟨fun z hz => ?_, fun m hm => ?_⟩
  · obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, hu x hx, hu' y hy, one_mul]
  · rw [hv m hm, ps_prod, Pi.mul_apply, Pi.mul_apply]
    simp only [cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq g hb]

end temp

section ind
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem temperedAE_of_ae_dL_ind (hR1 : ArtinGalois.EL.R1) {c : RamanujanSelberg.Form K} (hc : c.n = 1) {L : List (RamanujanSelberg.Form F)} (hL : AllSpherical L)
    (hae : EqAtAlmostAllPlaces (dL L) (ind F (cuspFormDatum c))) : ∀ f ∈ L, f.IsTemperedAtAlmostAllPlaces := by
  refine temperedAE_of_dL_eq_ps_of_norm_one hL (fun v => ArtinGaloisProofs.WeakTransferDataEquality.inducedSatakeParameter (sat c.φ) v) (hae.mono fun v hv => ⟨fun z hz => ?_, fun m hm => ?_⟩)
  · rw [ArtinGaloisProofs.WeakTransferDataEquality.inducedSatakeParameter] at hz
    obtain ⟨w, _, hz⟩ := Multiset.mem_sum.1 hz
    obtain ⟨α, hα, hz⟩ := Multiset.mem_bind.1 hz
    have hf := ArtinGaloisProofs.WeakTransferDataEquality.deg_pos (F := F) w
    rw [Polynomial.mem_nthRoots hf] at hz
    have h1 := char_unit hR1 hc hα
    rw [← hz, norm_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hf.ne').1 h1
  · rw [hv m hm, ArtinGaloisProofs.WeakTransferDataEquality.ind_eq]

end ind

section chars
variable {F : Type} [Field F] [NumberField F]

theorem exists_finChar_ae_mul (hTw : ArtinGalois.InducedDatumApproximation.Tw) {χ η : RamanujanSelberg.Form F} (hχ : ArtinGalois.InducedDatumApproximation.FinChar χ) (hη : ArtinGalois.InducedDatumApproximation.FinChar η) :
    ∃ c : RamanujanSelberg.Form F, ArtinGalois.InducedDatumApproximation.FinChar c ∧ EqAtAlmostAllPlaces (cuspFormDatum c) (cuspFormDatum χ * cuspFormDatum η) := by
  obtain ⟨g, hg, hgn, hgae⟩ := (hTw F).1 χ η hχ.2.1 hη.2.1 hη.1
  obtain ⟨a, ha, hae⟩ := hχ.2.2
  obtain ⟨b, hb, hbe⟩ := hη.2.2
  refine ⟨g, ⟨hgn.trans hχ.1, hg, a * b, Nat.mul_pos ha hb, ?_⟩, hgae⟩
  filter_upwards [hgae, hae, hbe] with v h1 h2 h3 m hm
  have e1 := h2 m hm; have e2 := h3 m hm
  simp only [Pi.pow_apply, Pi.one_apply] at e1 e2 ⊢
  rw [h1 m hm]; simp only [Pi.mul_apply]
  rw [mul_pow, pow_mul, pow_mul', e1, e2]; simp

theorem exists_finChar_ae_star (hTw : ArtinGalois.InducedDatumApproximation.Tw) {χ : RamanujanSelberg.Form F} (hχ : ArtinGalois.InducedDatumApproximation.FinChar χ) :
    ∃ c : RamanujanSelberg.Form F, ArtinGalois.InducedDatumApproximation.FinChar c ∧ EqAtAlmostAllPlaces (cuspFormDatum c) (star (cuspFormDatum χ)) := by
  obtain ⟨g, hg, hgn, hgae⟩ := (hTw F).2.1 χ hχ.2.1
  obtain ⟨a, ha, hae⟩ := hχ.2.2
  refine ⟨g, ⟨hgn.trans hχ.1, hg, a, ha, ?_⟩, hgae⟩
  filter_upwards [hgae, hae] with v h1 h2 m hm
  have e1 := h2 m hm
  simp only [Pi.pow_apply, Pi.one_apply] at e1 ⊢
  rw [h1 m hm]; simp only [Pi.star_apply]
  rw [← star_pow, e1, star_one]

theorem star_of_sq {x : ℂ} (h : x ^ 2 = 1) : star x = x := by
  rcases sq_eq_one_iff.1 h with h | h <;> simp [h]

theorem real_AE {η : RamanujanSelberg.Form F} (h : EqAtAlmostAllPlaces (cuspFormDatum η ^ 2) 1) : EqAtAlmostAllPlaces (star (cuspFormDatum η)) (cuspFormDatum η) :=
  h.mono fun v hv m hm => by
    have := hv m hm
    simp only [Pi.pow_apply, Pi.one_apply] at this
    simp only [Pi.star_apply]; exact star_of_sq this
end chars
end ArtinGaloisProofs.e_core
