import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.FormsNearBranchPoint

namespace AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.TowerFormsPoints.S8
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem exists_fin_ne_and_ne {N : ℕ} (hN : 3 ≤ N) (i0 i1 : Fin N) : ∃ i2 : Fin N, i2 ≠ i0 ∧ i2 ≠ i1 := by
  by_contra hcon
  push Not at hcon
  have hs : (Finset.univ : Finset (Fin N)) ⊆ {i0, i1} := fun i _ => by
    by_cases hi : i = i0
    · simp [hi]
    · simp [hcon i hi]
  have hc := Finset.card_le_card hs
  rw [Finset.card_univ, Fintype.card_fin] at hc
  have h2 := Finset.card_insert_le i0 ({i1} : Finset (Fin N))
  rw [Finset.card_singleton] at h2
  omega

def fxR {N : ℕ} (a b : Fin N) : Fin N → ℤ_[p] := Pi.single a 1 - Pi.single b 1

theorem sum_cusp_values_eq {N : ℕ} (a b : Fin N) : ∑ i, fxR (p := p) a b i = 0 := by
  simp [fxR, Finset.sum_sub_distrib]

theorem ratioStabiliser_residueValue {N : ℕ} (a b i : Fin N) (hb : i ≠ b) : fxR (p := p) a b i = if i = a then 1 else 0 := by
  by_cases ha : i = a
  · subst ha; simp [fxR, hb]
  · simp [fxR, ha, hb]

theorem exists_cusp_data_of_isOpen (h : TowerFormsPoints.In p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    ∃ (N : ℕ) (ci : Fin N → Fin X.n) (ti : Fin N → X.F) (y : Fin N → X.F), RepresentsCusps X V ci ti ∧
      (∀ i, Cyc (y i) = Cyc (ti i * X.x (ci i) * (ti i)⁻¹) ⊓ V) ∧
      ∀ r : Fin N → ℤ_[p], ∑ i, r i = 0 → ∃ w ∈ WeightOneHomomorphisms A V, ∀ i, w (y i) = GaussFieldAbelConverse.zc p (r i) := by
  obtain ⟨-, N, ci, ti, hD, hY⟩ := h.cuspCondition₂ X A V hV
  obtain ⟨y, hy⟩ : ∃ y : Fin N → X.F, ∀ i, y i = (ti i * X.x (ci i) * (ti i)⁻¹) ^
      V.relIndex (Cyc (ti i * X.x (ci i) * (ti i)⁻¹)) := ⟨_, fun _ => rfl⟩
  obtain ⟨hcy, -, hr⟩ := hY y hy
  exact ⟨N, ci, ti, y, hD, hcy, fun r hr0 => (hr r hr0).2⟩

theorem exists_place_generator_eq_zero_iff (h : TowerFormsPoints.In p) (T : Pre A) (hF : T.Full) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (c : Fin X.n) (ti y : X.F) (hy : Cyc y = Cyc (ti * X.x c * ti⁻¹) ⊓ V) :
    ∃ (O : Place (Qb p) T.KK) (ν : X.F), T.Gen V O ν ∧ ∀ w ∈ WeightOneHomomorphisms A V, (w ν = 0 ↔ w y = 0) := by
  obtain ⟨O, hO, -⟩ := hF.2.2.1 c ti
  obtain ⟨ν, hν, -⟩ := ((h.gal X A T.toPre0 V hV).2.2.2.2.2.1 O).2
  exact ⟨O, ν, hν, fun w hw => generator_eq_zero_iff_of_cyc_eq T hV hO hν V.one_mem (Cyc _).one_mem (by group) hy hw⟩

theorem zc_one_ne_zero : GaussFieldAbelConverse.zc p 1 ≠ 0 := by rw [map_one]; exact one_ne_zero

theorem two_forms_of_three_cusps (h : TowerFormsPoints.In p) (T : Pre A) (hF : T.Full) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (h3 : T3 X V) : Two T.toPre0 V := by
  obtain ⟨N, ci, ti, y, hD, hcy, hr⟩ := exists_cusp_data_of_isOpen (A := A) h hV
  have hN := t3_card X V h3 N ci ti hD
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  obtain ⟨w, hw, hwv⟩ := hr (fxR i0 i2) (sum_cusp_values_eq i0 i2)
  obtain ⟨w', hw', hwv'⟩ := hr (fxR i1 i2) (sum_cusp_values_eq i1 i2)
  obtain ⟨g, hg⟩ := exists_characterDifferential h.gal h.om T hV hw
  obtain ⟨g', hg'⟩ := exists_characterDifferential h.gal h.om T hV hw'
  refine ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, LinearIndependent.pair_iff.2 fun s t hst => ?_⟩
  obtain ⟨hs1, hs2⟩ := characterDifferential_smul h.gal h.om T hV hw hg s
  obtain ⟨hu1, hu2⟩ := characterDifferential_add_smul h.gal h.om T hV hs1 hw' hs2 hg' t
  rw [← Algebra.smul_def, ← Algebra.smul_def, hst] at hu2
  have hz : ∀ i, ¬ (algebraMap (Qb p) ℂ_[p] s * w (y i) + algebraMap (Qb p) ℂ_[p] t * w' (y i) ≠ 0) := by
    intro i hne
    obtain ⟨O, ν, hν, hcl⟩ := exists_place_generator_eq_zero_iff h T hF hV (ci i) (ti i) (y i) (hcy i)
    exact form_ne_zero_of_generator_ne_zero h T hV hν hu1 hu2 (fun h0 => hne ((hcl _ hu1).1 h0)) rfl
  have e0 := not_not.1 (hz i0)
  have e1 := not_not.1 (hz i1)
  rw [hwv, hwv', ratioStabiliser_residueValue _ _ _ h02, ratioStabiliser_residueValue _ _ _ h02] at e0
  rw [hwv, hwv', ratioStabiliser_residueValue _ _ _ h12, ratioStabiliser_residueValue _ _ _ h12] at e1
  simp [h01, h01.symm] at e0 e1
  exact ⟨e0, e1⟩

theorem exists_form_top_ne_zero (h : TowerFormsPoints.In p) (T : Pre A) (hF : T.Full) (h2 : 2 ≤ X.n) :
    ∃ g0 ∈ T.Frm ⊤, g0 ≠ 0 := by
  obtain ⟨N, ci, ti, y, hD, hcy, hr⟩ := exists_cusp_data_of_isOpen (A := A) h (top_open (X := X))
  obtain ⟨j0, ⟨hc0, -⟩, -⟩ := hD ⟨0, by omega⟩ 1
  obtain ⟨j1, ⟨hc1, -⟩, -⟩ := hD ⟨1, by omega⟩ 1
  have h01 : j0 ≠ j1 := by
    intro he; rw [he, hc1] at hc0; simp [Fin.ext_iff] at hc0
  obtain ⟨w, hw, hwv⟩ := hr (fxR j0 j1) (sum_cusp_values_eq j0 j1)
  obtain ⟨g, hg⟩ := exists_characterDifferential h.gal h.om T top_open hw
  obtain ⟨O, ν, hν, hcl⟩ := exists_place_generator_eq_zero_iff h T hF top_open (ci j0) (ti j0) (y j0) (hcy j0)
  refine ⟨g, ⟨w, hw, hg⟩, form_ne_zero_of_generator_ne_zero h T top_open hν hw hg fun h0 => ?_⟩
  have := (hcl w hw).1 h0
  rw [hwv, ratioStabiliser_residueValue _ _ _ h01, if_pos rfl] at this
  exact zc_one_ne_zero this

theorem action_form_eq_of_mem_fix (h : TowerFormsPoints.In p) (T : Pre A) (hF : T.Full) (h2 : 2 ≤ X.n) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {m : X.F} (hm : m ∈ Fix T.toPre0 V) (g : T.KK) (hg : g ∈ T.Frm V) :
    T.a m g = g := by
  obtain ⟨g0, hg0, hne⟩ := exists_form_top_ne_zero h T hF h2
  have hg0V := forms_subset_of_le₂ h.gal h.om T top_open hV le_top hg0
  have hq : g / g0 ∈ T.CoverFunctionField V := IntermediateField.subset_adjoin _ _ ⟨g, hg, g0, hg0V, rfl⟩
  obtain ⟨w0, hw0, hO0⟩ := hg0
  have hM : T.a m g0 = g0 := characterDifferential_mem h.gal h.om T top_open hw0 hO0 m ⟨mem_D_of_full₂ T hF m, Subgroup.mem_top m⟩
  have e : g = g / g0 * g0 := by field_simp
  rw [e, geometricAction_eq_act_inl T.toPre0 (mem_D_of_full₂ T hF m), map_mul, ← geometricAction_eq_act_inl T.toPre0 (mem_D_of_full₂ T hF m),
    ← geometricAction_eq_act_inl T.toPre0 (mem_D_of_full₂ T hF m), hm _ hq, hM]

end
end AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
