import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.TestVectors.NormalVectorLemmas

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Normal
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix IsLocalWhittakerFunction Eq1At)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff spn InCuspidalClass)
open GeneralLinearForms.ConverseTheoremPreliminaries (wl IsTrivialOffPlaces)
variable {n r : ℕ} {v : Pl ℚ}

variable (v) in
def IsKirillovNormalForm (Ψ : Fn (r + 1)) : Prop := IsSphericalForBlock v Ψ ∧ ∀ g (x : AdicGeneralLinear v r), gv v g = 1 → loc v Ψ g (up r.le_succ x) ≠ 0 → ∃ y κ, Uni y ∧ κ ∈ KO v r ∧ x = y * κ
theorem nf_iff (L : St_local) {ϖ : (v.adicCompletion ℚ)ˣ} (hϖ : Unif v ϖ) {Ψ : Fn (r + 1)} (h : Au Ψ) : LocalLevelBound.IsWhittakerNormalForm v ϖ (1 : ℚ) Ψ ↔ IsKirillovNormalForm v Ψ := by
  have e : EigenvectorFromZeros.IsSmallerCompactInvariant v Ψ ↔ IsSphericalForBlock v Ψ := by
    simp only [EigenvectorFromZeros.IsSmallerCompactInvariant, EigenvectorFromZeros.uh, blockEmbedding_localEmbedding_comm₂, IsSphericalForBlock]
  refine ⟨fun ⟨h1, h2⟩ => ⟨e.1 h1, fun g x hg hx => ?_⟩, fun ⟨h1, h2⟩ => ⟨e.2 h1, fun g l hg hl => ?_⟩⟩
  · obtain ⟨l, ⟨y, κ, hy, hκ, rfl⟩, -⟩ := everyPlace_iwa_holds ℚ v r ϖ hϖ x
    by_cases hl : l = 0
    · exact ⟨y, κ, hy, hκ, by rw [hl, diagonal_zpow_zero₂, mul_one]⟩
    · obtain ⟨c, hc⟩ := loc_up L h (e.1 h1) hg hy hκ (dg fun j => ϖ ^ l j)
      have := h2 g l hg hl
      rw [blockEmbedding_localEmbedding_comm₂] at this
      exact absurd (hc.trans (mul_eq_zero_of_right c this)) hx
  · rw [blockEmbedding_localEmbedding_comm₂]
    by_contra hx
    obtain ⟨y, κ, hy, hκ, e⟩ := h2 g _ hg hx
    exact hl ((everyPlace_iwa_holds ℚ v r ϖ hϖ (dg fun j => ϖ ^ l j)).unique ⟨1, 1, uni_one, one_mem _, by simp⟩ ⟨y, κ, hy, hκ, by rw [diagonal_zpow_zero₂, mul_one]; exact e⟩)

variable {π : Class (r + 1)}
theorem has_lin (A : CuspidalClassProperties π) (c : ℂ) {f f' : Fn (r + 1)} (h : π.Has f) (h' : π.Has f') : π.Has (c • f + f') :=
  let ⟨V, hV⟩ := A.sub
  (hV _).1 (V.add_mem (V.smul_mem c ((hV _).2 h)) ((hV _).2 h'))
theorem inj (A : CuspidalClassProperties π) {Θ : Fn (r + 1)} (h : π.Has Θ) (h0 : ∀ g (x : AdicGeneralLinear v r), gv v g = 1 → loc v Θ g (up r.le_succ x) = 0) : Θ = 0 := by
  by_contra ne
  obtain ⟨pos, hc, H⟩ := A.form Θ ne h
  refine ne (s_LocalLevelBound_St_inj ℚ v r 1 pos Θ hc Θ one_ne_zero ((H Θ).2 ⟨ne, h⟩) Θ
    (Submodule.subset_span ⟨1, ⟨map_one _, fun _ _ => map_one _⟩, by simp⟩) fun y x hy => ?_)
  rw [blockEmbedding_localEmbedding_comm₂]
  exact h0 y x hy
theorem apart (hr : 1 ≤ r) (L : St_local) (Ap : St_apart) (A : CuspidalClassProperties π) {φ Ψ : Fn (r + 1)} (h : π.Has φ) (h' : π.Has Ψ) (hs : IsSphericalForBlock v φ)
    (h0 : ∀ g, gv v g = 1 → whittakerFunction φ g = 0) (hN : IsKirillovNormalForm v Ψ) : ip φ Ψ = 0 := by
  obtain ⟨η, hη⟩ := A.cen
  refine Ap r hr v η φ Ψ (fun f hf => ?_) fun g g' x hg hg' => ?_
  · have : π.Has f := by
      rcases List.mem_pair.1 hf with rfl | rfl
      exacts [h, h']
    exact ⟨this.toFa, this.cu, this.lvl, hη f this⟩
  · by_contra ne
    obtain ⟨y, κ, hy, hκ, rfl⟩ := hN.2 g' x hg' (right_ne_zero_of_mul ne)
    obtain ⟨c, hc⟩ := loc_up L h.toAu hs hg hy hκ 1
    rw [mul_one, map_one, loc_one, h0 g hg, mul_zero] at hc
    exact left_ne_zero_of_mul ne hc
theorem isSph (L : St_local) (A : CuspidalClassProperties π) (hv : π.sat v ≠ 0) {χ : Fn (r + 1)} (h : π.Has χ) (hs : Sph v χ) {g : G ℚ (r + 1)} (hg : gv v g = 1) :
    IsSph v (π.sat v) (loc v χ g) := by
  refine (L.wh v r χ g h.toAu hg).2 _ ?_
  by_cases e : χ = 0
  · subst e
    exact ⟨(A.unit v).2 hv, hs, fun ϖ _ i _ g => by simp [hecke]⟩
  · exact π.sph v χ e h hs
theorem scalar (L : St_local) (A : CuspidalClassProperties π) (hv : π.sat v ≠ 0) {T : Fn (r + 1) → Fn (r + 1)} (hT : IsTranslationCombination v T) :
    ∃ c : ℂ, ∀ χ, π.Has χ → Sph v χ → ∀ g, gv v g = 1 → whittakerFunction (T χ) g = c * whittakerFunction χ g := by
  have ha : (π.sat v).prod ≠ 0 := Multiset.prod_ne_zero fun h => by simpa using (A.unit v).1 0 h
  have hc := (A.unit v).2 hv
  have key : ∃ w : AdicGeneralLinear v (r + 1) → ℂ, ∀ W, IsSph v (π.sat v) W → ∀ x, W x = w x * W 1 := by
    by_cases e : ∃ W₀, IsSph (r := r) v (π.sat v) W₀ ∧ W₀ 1 ≠ 0
    · obtain ⟨W₀, h₀, ne⟩ := e
      refine ⟨fun x => W₀ x / W₀ 1, fun W h x => ?_⟩
      have := shintani L hc ha h h₀ (mul_comm (W₀ 1) (W 1)) x
      field_simp
      linear_combination this
    · refine ⟨0, fun W h x => ?_⟩
      push Not at e
      simpa using shintani L hc ha h h (c := 1) (c' := 0) (by simp [e W h]) x
  obtain ⟨w, hw⟩ := key
  obtain ⟨ι, _, c, x, e⟩ := id hT
  refine ⟨∑ i, c i * w (x i), fun χ h hs g hg => ?_⟩
  rw [hT.whittaker_comm h.cont, e, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← loc_one (v := v) χ g, ← hw _ (isSph L A hv h hs hg), loc]
theorem sph_zero (L : St_local) (A : CuspidalClassProperties π) (hv : π.sat v ≠ 0) {χ : Fn (r + 1)} (h : π.Has χ) (hs : Sph v χ) (h0 : ∀ g, gv v g = 1 → whittakerFunction χ g = 0) : χ = 0 := by
  refine inj (v := v) A h fun g x hg => ?_
  obtain ⟨c, hc⟩ := scalar L A hv (isTranslationCombination_rightTranslate 1 (up r.le_succ x))
  have := hc χ h hs g hg
  simp only [one_mul] at this
  rw [whittakerFunction_rightTranslate₂, h0 g hg, mul_zero] at this
  exact this

theorem normal_zero (hr : 1 ≤ r) (L : St_local) (H : HilbertSpaceProperties (r + 1)) (Ap : St_apart) (A : CuspidalClassProperties π) (hv : π.sat v ≠ 0) {Ψ : Fn (r + 1)} (h : π.Has Ψ) (hN : IsKirillovNormalForm v Ψ)
    (h0 : ∀ χ, π.Has χ → Sph v χ → ip χ Ψ = 0) : Ψ = 0 := by
  have step : ∀ χ, π.Has χ → Sph v χ → ∀ x : AdicGeneralLinear v (r + 1), ip (fun g => χ (g * finitePlaceEmbedding v x)) Ψ = 0 := fun χ hχ hs x => by
    have hx : π.Has fun g => χ (g * finitePlaceEmbedding v x) := (A.keep χ hχ).1 _
    obtain ⟨M, hM⟩ := lvl_lev (v := v) hx.lvl
    obtain ⟨ι, _, κ, ne, hκ, hm⟩ := mean ((finitePlaceEmbedding v).comp (up r.le_succ)) (KO v r) (maximalCompact_isCompact L v r) (Lev {v} M)
      ((cont_up.tendsto' (1 : AdicGeneralLinear v r) 1 (map_one _)).eventually (Smo_Lev_holds M))
    have hT : IsTranslationCombination v fun (f : Fn (r + 1)) g => ∑ i, 1 * f (g * finitePlaceEmbedding v (up r.le_succ (κ i)) * finitePlaceEmbedding v x) :=
      ⟨ι, inferInstance, fun _ => 1, fun i => up r.le_succ (κ i) * x, fun f g => by simp only [map_mul, mul_assoc]⟩
    obtain ⟨c, hc⟩ := scalar L A hv hT
    have h1 := hT.has A hχ
    have h2 := apart hr L Ap A (has_lin A (-c) hχ h1) h (fun k hk g => ?_) (fun g hg => ?_) hN
    · rw [petersson_smul_add_left H _ hχ.toFa h1.toFa h.toFa, h0 χ hχ hs, mul_zero, zero_add,
        petersson_sum_left₃ H (fun _ => 1) (F := fun i g => χ (g * finitePlaceEmbedding v (up r.le_succ (κ i)) * finitePlaceEmbedding v x)) (fun i => ((A.keep _ hx).1 _).toFa) h.toFa,
        Finset.sum_congr rfl fun i _ => congrArg (1 * ·) (petersson_rightTranslate_left_of_fixed H hx.toFa h.toFa (hN.1 _ (hκ i)))] at h2
      simpa using h2
    · have := hm _ hM k hk g
      simp only [Pi.add_apply, Pi.smul_apply, one_mul, isSphericalForBlock_of_spherical hs k hk g]
      exact congrArg _ this
    · rw [whittaker_smul_add _ hχ.toBc h1.toBc, Pi.add_apply, Pi.smul_apply, hc χ hχ hs g hg]
      simp
  by_contra ne
  obtain ⟨pos, hc, C⟩ := A.form Ψ ne h
  obtain ⟨χ, hne, hχ, hs⟩ := π.ram v hv
  have one : ∀ f : Fn (r + 1), act (Finsupp.single 1 1) f = f := fun f => funext fun g => by simp [act]
  have := s_LocalLevelBound_St_adm ℚ v ⟨r + 1, pos, Ψ, hc⟩ Ψ χ 1 (Finsupp.single 1 1) ((C Ψ).2 ⟨ne, h⟩) ((C χ).2 ⟨hne, hχ⟩)
    (fun y hy => by rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hy)]; exact ⟨map_one _, fun _ _ => map_one _⟩) (fun φ hφ => ?_) (sph_lev hs 1)
  · exact hne ((one χ).symm.trans this)
  · refine (one φ).trans ?_
    obtain ⟨m, c, F, e⟩ := Submodule.mem_span_set'.1 hφ.1
    choose y hy hF using fun i => (F i).2
    have e' : φ = fun g => ∑ i, c i * Ψ (g * finitePlaceEmbedding v (gv v (y i))) := by
      funext g
      rw [← e, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [hF i, on_eq' (hy i)]; rfl
    have hT : IsTranslationCombination v fun (f : Fn (r + 1)) g => ∑ i, c i * f (g * finitePlaceEmbedding v (gv v (y i))) := ⟨_, _, _, _, fun _ _ => rfl⟩
    have hφ' : π.Has φ := e' ▸ hT.has A h
    refine eq_zero_of_petersson_self H hφ'.toFa ?_
    have := petersson_sum_left₃ H c (F := fun i g => Ψ (g * finitePlaceEmbedding v (gv v (y i)))) (fun i => ((A.keep _ h).1 _).toFa) hφ'.toFa
    rw [← e'] at this
    rw [this]
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
    have s := step φ hφ' (lev_sph hφ.2) (gv v (y i))⁻¹
    rw [← petersson_rightTranslate₂ H ((A.keep _ hφ').1 _).toFa h.toFa (finitePlaceEmbedding v (gv v (y i)))] at s
    simp only [map_inv, mul_inv_cancel_right] at s
    rw [petersson_conj_symm₃, s, map_zero]

theorem spherical (hr : 1 ≤ r) (L : St_local) (H : HilbertSpaceProperties (r + 1)) (Ap : St_apart) (A : CuspidalClassProperties π) (hv : π.sat v ≠ 0) {Φ : Fn (r + 1)} (h : π.Has Φ) :
    ∃ T, IsTranslationCombination v T ∧ Sph v (T Φ) ∧ ∀ g, gv v g = 1 → whittakerFunction (T Φ) g = whittakerFunction Φ g := by
  obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility ℚ 1 v).1
  obtain ⟨M, hM⟩ := lvl_lev (v := v) h.lvl
  obtain ⟨ν, hν, hN⟩ := s_LocalLevelBound_St_nf ℚ v r 1 M ϖ (L.un _) hϖ
  have hA := op_act hν
  obtain ⟨ι, _, κ, ne, hκ, hm⟩ := mean (finitePlaceEmbedding v) (KO v (r + 1)) (maximalCompact_isCompact L v _) _ (hA.isUniformlySmoothAt_image (Smo_Lev_holds M))
  have hE : IsTranslationCombination v fun (f : Fn (r + 1)) g => ∑ i, 1 * f (g * finitePlaceEmbedding v (κ i)) := ⟨_, _, _, _, fun _ _ => rfl⟩
  obtain ⟨T, hT, eT⟩ : ∃ T : Fn (r + 1) → Fn (r + 1), IsTranslationCombination v T ∧ ∀ f, T f = fun g => ∑ i, 1 * act ν f (g * finitePlaceEmbedding v (κ i)) := ⟨_, hE.comp hA, fun _ => rfl⟩
  have sT : ∀ f, Lev {v} M f → Sph v (T f) := fun f hf k hk g => by
    simp only [eT, one_mul]
    exact hm _ ⟨f, hf, rfl⟩ k hk g
  have ker : ∀ f, π.Has f → Lev {v} M f → T f = 0 → ∀ g, gv v g = 1 → whittakerFunction f g = 0 := fun f hf hl h0 g hg => by
    have h1 := hA.has A hf
    obtain ⟨n1, n2⟩ := hN f hf.cont hf.inv hl
    have z := normal_zero hr L H Ap A hv h1 ((nf_iff L hϖ h1.toAu).1 n1) fun χ hχ hs => by
      have := petersson_sum_left₃ H (fun _ => 1) (F := fun i g => act ν f (g * finitePlaceEmbedding v (κ i))) (fun i => ((A.keep _ h1).1 _).toFa) hχ.toFa
      rw [← eT, h0, Finset.sum_congr rfl fun i _ => congrArg (1 * ·) (petersson_rightTranslate_left_of_fixed H h1.toFa hχ.toFa (hs _ (hκ i)))] at this
      have e : ip (act ν f) χ = 0 := by simpa [show ip 0 χ = 0 by simp [ip]] using this
      rw [petersson_conj_symm₃, e, map_zero]
    have := n2 g hg
    rw [z] at this
    exact this.symm.trans (congrFun whittakerFunction_zero_eq_zero g)
  obtain ⟨c, hc⟩ := scalar L A hv hT
  have eig : ∀ χ, π.Has χ → Sph v χ → (-c) • χ + T χ = 0 := fun χ hχ hs =>
    sph_zero L A hv (has_lin A _ hχ (hT.has A hχ)) (fun k hk g => by simp only [Pi.add_apply, Pi.smul_apply, hs k hk g, sT χ (sph_lev hs M) k hk g]) fun g hg => by
      rw [whittaker_smul_add _ hχ.toBc (hT.has A hχ).toBc, Pi.add_apply, Pi.smul_apply, hc χ hχ hs g hg]
      simp
  have c0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨χ, hne, hχ, hs⟩ := π.ram v hv
    exact hne (sph_zero L A hv hχ hs (ker χ hχ (sph_lev hs M) (by simpa using eig χ hχ hs)))
  have h1 := hT.has A h
  have s1 := sT Φ hM
  have k1 := ker ((-c) • Φ + T Φ) (has_lin A _ h h1) (fun y g hy => by simp only [Pi.add_apply, Pi.smul_apply, hM y g hy, sph_lev s1 M y g hy])
    (by rw [hT.lin, eig _ h1 s1])
  refine ⟨_, (isTranslationCombination_rightTranslate c⁻¹ 1).comp hT, fun k hk g => by simp only [map_one, mul_one, s1 k hk g], fun g hg => ?_⟩
  have := k1 g hg
  rw [whittaker_smul_add _ h.toBc h1.toBc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [(isTranslationCombination_rightTranslate c⁻¹ (1 : AdicGeneralLinear v (r + 1))).whittaker_comm h1.cont]
  simp only [map_one, mul_one]
  field_simp
  linear_combination this

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Normal
