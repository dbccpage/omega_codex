import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.BasicCocycle
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.SolutionFrame
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Descent.Basic
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem binomialSeries_natCast_mul (c : ℤ_[p]) (k : ℕ) :
    PowerSeries.binomialSeries ℤ_[p] ((k : ℤ_[p]) * c) = PowerSeries.binomialSeries ℤ_[p] c ^ k := by
  induction k with
  | zero => simp [PowerSeries.binomialSeries_zero]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, PowerSeries.binomialSeries_add, ih, pow_succ]

theorem chr_nat_mul {τ : Type} (c : ℤ_[p]) (k : ℕ) (f : MvPowerSeries τ (ResidueField O))
    (hf : MvPowerSeries.constantCoeff f = 0) : chr O ((k : ℤ_[p]) * c) f = chr O c f ^ k := by
  unfold chr
  rw [binomialSeries_natCast_mul, map_pow, ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero hf), map_pow]

theorem cc_chr {τ : Type} (c : ℤ_[p]) (f : MvPowerSeries τ (ResidueField O)) (hf : MvPowerSeries.constantCoeff f = 0) :
    MvPowerSeries.constantCoeff (chr O c f) = 1 := by
  unfold chr
  rw [PowerSeries.constantCoeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hf),
    finsum_eq_single _ 0 (fun d hd => by simp [map_pow, hf, zero_pow hd])]
  simp

theorem chr_sub_one_mem {n : ℕ} (c : ℤ_[p]) (f : R0 O n) (hf : MvPowerSeries.constantCoeff f = 0) :
    chr O c f - 1 ∈ maximalIdeal (R0 O n) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, map_sub, cc_chr c f hf, map_one, sub_self]
  simp

theorem chr_near {n : ℕ} (f : R0 O n) (hf : MvPowerSeries.constantCoeff f = 0) (K : ℕ) (d : ℤ_[p])
    (hd : d ∈ Ideal.span {(p : ℤ_[p]) ^ K}) :
    (MvPowerSeries.C (chr O d f) : RootPowerSeriesRing O n) - 1 ∈ maximalIdeal (RootPowerSeriesRing O n) ^ (p ^ K) := by
  have : CharP (ResidueField O) p := BaseChange₃.FormalExpansion.charP_residue O
  have : CharP (R0 O n) p := charP_of_injective_algebraMap (MvPowerSeries.C_injective) p
  have : CharP (RootPowerSeriesRing O n) p := charP_of_injective_algebraMap (MvPowerSeries.C_injective) p
  obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.mp hd
  have hK : e * (p : ℤ_[p]) ^ K = ((p ^ K : ℕ) : ℤ_[p]) * e := by push_cast; ring
  have e2 : (MvPowerSeries.C (chr O e f) : RootPowerSeriesRing O n) ^ (p ^ K) - 1 = ((MvPowerSeries.C (chr O e f) : RootPowerSeriesRing O n) - 1) ^ (p ^ K) := by
    rw [sub_pow_char_pow, one_pow]
  rw [hK, chr_nat_mul _ _ _ hf, map_pow, e2]
  refine Ideal.pow_mem_pow ?_ _
  have m := chr_sub_one_mem e f hf
  rw [mem_maximalIdeal, mem_nonunits_iff] at m ⊢
  rwa [← map_one (MvPowerSeries.C (σ := Fin (n + 1) × Fin (n + 1)) (R := R0 O n)), ← map_sub,
    MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_C]

theorem kind_cont (s : Seeds D) (m : ℕ) {T : Type} [TopologicalSpace T] (j : T → 𝔾 p) (hj : Continuous j)
    (mem : ∀ t, j t ∈ D.F ⊓ D.E.E) : Continuous fun t => kindOf s m (j t) := by
  unfold kindOf
  split_ifs
  · exact s.anti'.cont.comp_continuous hj fun t => mem_inf_of_mem_F_inf_E s (mem t)
  · exact s.anti.cont.comp_continuous hj fun t => mem_inf_of_mem_F_inf_E s (mem t)

theorem chi_isCont (s : Seeds D) (a n M : ℕ) (x : Fin (n + 1)) {T : Type} [TopologicalSpace T] (j : T → 𝔾 p)
    (hj : Continuous j) (mem : ∀ t, j t ∈ D.F ⊓ D.E.E) : IsCont (RootPowerSeriesRing O n) fun t => rootChi O s a n M x (j t) := by
  refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun k t => ?_⟩
  have hc := (kind_cont s (a + x.1) j hj mem).continuousAt (x := t)
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.tendsto_nhds.mp hc _ hpos] with t' ht'
  have hd : kindOf s (a + x.1) (j t') - kindOf s (a + x.1) (j t) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow]
    rw [dist_eq_norm] at ht'
    exact ht'.le
  have e : rootChi O s a n M x (j t') - rootChi O s a n M x (j t) =
      rootChi O s a n M x (j t) * ((MvPowerSeries.C (chr O (kindOf s (a + x.1) (j t') - kindOf s (a + x.1) (j t))
        (fv D a n M x)) : RootPowerSeriesRing O n) - 1) := by
    unfold rootChi
    rw [mul_sub, mul_one, ← map_mul, ← chr_add' _ _ _ (constantCoeff_fv_cocycle a n M x), add_sub_cancel]
  have hm : rootChi O s a n M x (j t') - rootChi O s a n M x (j t) ∈ Ring.jacobson (RootPowerSeriesRing O n) ^ k := by
    rw [ringJacobson_eq_maximalIdeal, e]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
      (chr_near _ (constantCoeff_fv_cocycle a n M x) k _ hd))
  simpa using Submodule.smul_mem_smul hm (Submodule.mem_top : (1 : RootPowerSeriesRing O n) ∈ ⊤)

theorem isCont_rootChi (s : Seeds D) (a n M : ℕ) :
    ∀ (v : WildPrime D.K) x, IsCont (RootPowerSeriesRing O n) fun g : Dec v.1 => rootChi O s a n M x g.1.1 := fun _ x =>
  chi_isCont s a n M x _ (continuous_subtype_val.comp continuous_subtype_val) fun g => mem_inf_subgroups g.1

section LC
variable {n : ℕ} {T : Type} [TopologicalSpace T]

def LC (h : T → RootPowerSeriesRing O n) (t : T) : Prop := ∀ k, ∀ᶠ t' in nhds t, h t' - h t ∈ maximalIdeal (RootPowerSeriesRing O n) ^ k

theorem isCont_of_LC (h : T → RootPowerSeriesRing O n) (H : ∀ t, LC h t) : IsCont (RootPowerSeriesRing O n) h := by
  refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun k t => (H t k).mono fun t' ht' => ?_⟩
  have hm : h t' - h t ∈ Ring.jacobson (RootPowerSeriesRing O n) ^ k := by rw [ringJacobson_eq_maximalIdeal]; exact ht'
  simpa using Submodule.smul_mem_smul hm (Submodule.mem_top : (1 : RootPowerSeriesRing O n) ∈ ⊤)

theorem LC.const (c : RootPowerSeriesRing O n) (t : T) : LC (fun _ => c) t := fun _ => Filter.Eventually.of_forall fun _ => by simp

theorem LC.sub {h₁ h₂ : T → RootPowerSeriesRing O n} {t : T} (a : LC h₁ t) (b : LC h₂ t) : LC (fun t => h₁ t - h₂ t) t := fun k =>
  ((a k).and (b k)).mono fun t' ⟨x, y⟩ => by
    have := Ideal.sub_mem _ x y
    convert this using 1
    ring

theorem LC.mul {h₁ h₂ : T → RootPowerSeriesRing O n} {t : T} (a : LC h₁ t) (b : LC h₂ t) : LC (fun t => h₁ t * h₂ t) t := fun k =>
  ((a k).and (b k)).mono fun t' ⟨x, y⟩ => by
    have := Ideal.add_mem _ (Ideal.mul_mem_right (h₂ t') _ x) (Ideal.mul_mem_left _ (h₁ t) y)
    convert this using 1
    ring

theorem LC.comp {T' : Type} [TopologicalSpace T'] {h : T' → RootPowerSeriesRing O n} {j : T → T'} {t : T} (a : LC h (j t))
    (hj : ContinuousAt j t) : LC (fun t => h (j t)) t := fun k =>
  Filter.Tendsto.eventually (p := fun y => h y - h (j t) ∈ maximalIdeal (RootPowerSeriesRing O n) ^ k) hj (a k)

theorem LC.congr {h₁ h₂ : T → RootPowerSeriesRing O n} {t : T} (a : LC h₁ t) (e : h₁ =ᶠ[nhds t] h₂) : LC h₂ t := fun k =>
  ((a k).and e).mono fun t' ⟨x, y⟩ => by rwa [← y, ← e.eq_of_nhds]

end LC

theorem LC.chi (s : Seeds D) (a n M : ℕ) (x : Fin (n + 1)) {T : Type} [TopologicalSpace T] {j : T → 𝔾 p} {t : T}
    (hj : ContinuousAt j t) (m0 : j t ∈ D.F ⊓ D.E.E) (m : ∀ᶠ t' in nhds t, j t' ∈ D.F ⊓ D.E.E) :
    LC (fun t => rootChi O s a n M x (j t)) t := by
  have hk : ContinuousAt (fun t => kindOf s (a + x.1) (j t)) t := by
    unfold kindOf
    split_ifs
    · exact (s.anti'.cont.continuousWithinAt (mem_inf_of_mem_F_inf_E s m0)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hj, m.mono fun _ h => mem_inf_of_mem_F_inf_E s h⟩)
    · exact (s.anti.cont.continuousWithinAt (mem_inf_of_mem_F_inf_E s m0)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hj, m.mono fun _ h => mem_inf_of_mem_F_inf_E s h⟩)
  intro k
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.tendsto_nhds.mp hk _ hpos] with t' ht'
  have hd : kindOf s (a + x.1) (j t') - kindOf s (a + x.1) (j t) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow]
    rw [dist_eq_norm] at ht'
    exact ht'.le
  have e : rootChi O s a n M x (j t') - rootChi O s a n M x (j t) =
      rootChi O s a n M x (j t) * ((MvPowerSeries.C (chr O (kindOf s (a + x.1) (j t') - kindOf s (a + x.1) (j t))
        (fv D a n M x)) : RootPowerSeriesRing O n) - 1) := by
    unfold rootChi
    rw [mul_sub, mul_one, ← map_mul, ← chr_add' _ _ _ (constantCoeff_fv_cocycle a n M x), add_sub_cancel]
  rw [e]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    (chr_near _ (constantCoeff_fv_cocycle a n M x) k _ hd))

theorem cc_sub2 {n : ℕ} {u v : R0 O n} (hu : MvPowerSeries.constantCoeff u = 0) (hv : MvPowerSeries.constantCoeff v = 0)
    (z : MvPowerSeries (Fin 2) (ResidueField O)) : MvPowerSeries.constantCoeff (sub2 u v z) = MvPowerSeries.constantCoeff z := by
  unfold sub2
  rw [MvPowerSeries.constantCoeff_subst (sub2_has hu hv), finsum_eq_single _ 0]
  · simp
  · intro d hd
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hd
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
    rw [smul_eq_mul]
    apply mul_eq_zero_of_right
    unfold Finsupp.prod
    rw [map_prod]
    refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) ?_
    dsimp only
    rw [map_pow]
    split_ifs <;> simp [hu, hv, zero_pow hi]

theorem LC.eu (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O))
    (hc : ∀ k₁ k₂, IsCont (MvPowerSeries (Fin 2) (ResidueField O)) (fun g : D.F.toSubgroup => Eu k₁ k₂ g.1)) (k₁ k₂ : Bool)
    {n : ℕ} {u v : R0 O n} (hu : MvPowerSeries.constantCoeff u = 0) (hv : MvPowerSeries.constantCoeff v = 0)
    (t : D.F.toSubgroup) : LC (fun g : D.F.toSubgroup => (MvPowerSeries.C (sub2 u v (Eu k₁ k₂ g.1)) : RootPowerSeriesRing O n)) t := by
  let φ : MvPowerSeries (Fin 2) (ResidueField O) →+* RootPowerSeriesRing O n :=
    (MvPowerSeries.C).comp (MvPowerSeries.substAlgHom (sub2_has hu hv)).toRingHom
  have hφ : ∀ z, φ z = MvPowerSeries.C (sub2 u v z) := fun z => by
    simp [φ, sub2, MvPowerSeries.coe_substAlgHom]
  have hm : (Ring.jacobson (MvPowerSeries (Fin 2) (ResidueField O))).map φ ≤ maximalIdeal (RootPowerSeriesRing O n) := by
    rw [ringJacobson_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap, hφ, mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      MvPowerSeries.constantCoeff_C, MvPowerSeries.isUnit_iff_constantCoeff, cc_sub2 hu hv]
    rwa [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff] at hz
  obtain ⟨N, -, -, hl⟩ := hc k₁ k₂
  intro k
  filter_upwards [hl k t] with t' ht'
  rw [← map_sub, ← sub2_sub hu hv]
  refine Submodule.smul_induction_on ht' (fun a ha b _ => ?_) (fun x y hx hy => ?_)
  · rw [smul_eq_mul, sub2_mul hu hv, map_mul, ← hφ]
    refine Ideal.mul_mem_right _ _ (Ideal.pow_right_mono hm k ?_)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem φ ha
  · rw [sub2_add' hu hv, map_add]
    exact Ideal.add_mem _ hx hy

theorem lc_rootEntry (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O))
    (hc : ∀ k₁ k₂, IsCont (MvPowerSeries (Fin 2) (ResidueField O)) (fun g : D.F.toSubgroup => Eu k₁ k₂ g.1)) (a n M : ℕ)
    (x y : Fin (n + 1)) {t : D.F.toSubgroup} (j : D.F.toSubgroup → D.F.toSubgroup) (hj : Continuous j)
    (hE : ∀ᶠ g in nhds t, (j g).1 ∈ D.F ⊓ D.E.E) (hE0 : (j t).1 ∈ D.F ⊓ D.E.E) :
    LC (fun g : D.F.toSubgroup => rootEntry O s Eu a n M x y (j g).1) t := by
  have hv : Continuous fun g => (j g).1 := continuous_subtype_val.comp hj
  have cF : ∀ g : D.F.toSubgroup, complexConjugation p * g.1 * (complexConjugation p)⁻¹ ∈ D.F.toSubgroup := fun g =>
    D.F.toSubgroup.mul_mem (D.F.toSubgroup.mul_mem complexConjugation_mem_F g.2) (D.F.toSubgroup.inv_mem complexConjugation_mem_F)
  let jc : D.F.toSubgroup → D.F.toSubgroup := fun g => ⟨complexConjugation p * g.1 * (complexConjugation p)⁻¹, cF g⟩
  have hjc : Continuous jc := Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  have h1 : LC (fun g : D.F.toSubgroup => (MvPowerSeries.C (sub2 (fv D a n M x) (fv D a n M y)
      (Eu (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N)) (j g).1)) : RootPowerSeriesRing O n)) t :=
    LC.comp (h := fun g : D.F.toSubgroup => (MvPowerSeries.C (sub2 (fv D a n M x) (fv D a n M y)
      (Eu (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N)) g.1)) : RootPowerSeriesRing O n)) (j := j)
      (LC.eu Eu hc _ _ (constantCoeff_fv_cocycle a n M x) (constantCoeff_fv_cocycle a n M y) (j t)) hj.continuousAt
  have h2 : LC (fun g : D.F.toSubgroup => (MvPowerSeries.C (sub2 (fv D a n M y) (fv D a n M x)
      (Eu (decide (a + y.1 < 3 * D.N)) (decide (a + x.1 < 3 * D.N)) (complexConjugation p * (j g).1 * (complexConjugation p)⁻¹))) : RootPowerSeriesRing O n)) t :=
    LC.comp (h := fun g : D.F.toSubgroup => (MvPowerSeries.C (sub2 (fv D a n M y) (fv D a n M x)
      (Eu (decide (a + y.1 < 3 * D.N)) (decide (a + x.1 < 3 * D.N)) g.1)) : RootPowerSeriesRing O n)) (j := fun g => jc (j g))
      (LC.eu Eu hc _ _ (constantCoeff_fv_cocycle a n M y) (constantCoeff_fv_cocycle a n M x) (jc (j t))) (hjc.comp hj).continuousAt
  have h3 : LC (fun g : D.F.toSubgroup => rootChi O s a n M x (j g).1) t := LC.chi s a n M x hv.continuousAt hE0 hE
  have h4 : LC (fun g : D.F.toSubgroup => rootChi O s a n M y (j g).1) t := LC.chi s a n M y hv.continuousAt hE0 hE
  exact LC.sub (LC.mul (LC.const _ t) h1) (LC.mul (LC.mul (LC.mul (LC.const _ t) h2) h3) h4)

theorem lc_mkR_root (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O))
    (hc : ∀ k₁ k₂, IsCont (MvPowerSeries (Fin 2) (ResidueField O)) (fun g : D.F.toSubgroup => Eu k₁ k₂ g.1)) (a n M : ℕ)
    (x y : Fin (n + 1)) {t : D.F.toSubgroup} (j : D.F.toSubgroup → D.F.toSubgroup) (hj : Continuous j)
    (hE : ∀ᶠ g in nhds t, (j g).1 ∈ D.F ⊓ D.E.E) (hE0 : (j t).1 ∈ D.F ⊓ D.E.E) :
    LC (fun g : D.F.toSubgroup => mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) (j g).1 x y) t := by
  by_cases hxy : x = y
  · subst hxy
    refine LC.congr (LC.chi s a n M x (continuous_subtype_val.comp hj).continuousAt hE0 hE) ?_
    filter_upwards [hE] with g hg
    exact (mkR_root_diag_eq_rootChi s Eu a n M x hg).symm
  · refine LC.congr (lc_rootEntry s Eu hc a n M x y j hj hE hE0) ?_
    filter_upwards [hE] with g hg
    exact (mkR_root_offDiag_eq_rootEntry s Eu a n M hxy hg).symm

theorem root_cont (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O))
    (hc : ∀ k₁ k₂, IsCont (MvPowerSeries (Fin 2) (ResidueField O)) (fun g : D.F.toSubgroup => Eu k₁ k₂ g.1)) (a n M : ℕ) :
    ∀ x y, IsCont (RootPowerSeriesRing O n) fun g : D.F.toSubgroup => mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) g.1 x y := by
  intro x y
  apply isCont_of_LC
  intro t
  have rF : ∀ g : D.F.toSubgroup, g.1 * (complexConjugation p)⁻¹ ∈ D.F.toSubgroup := fun g =>
    D.F.toSubgroup.mul_mem g.2 (D.F.toSubgroup.inv_mem complexConjugation_mem_F)
  let jr : D.F.toSubgroup → D.F.toSubgroup := fun g => ⟨g.1 * (complexConjugation p)⁻¹, rF g⟩
  have hjr : Continuous jr := Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
  have oE : IsOpen ((fun g : D.F.toSubgroup => g.1) ⁻¹' (D.E.E : Set (𝔾 p))) :=
    (OpenSubgroup.isOpen D.E.E).preimage continuous_subtype_val
  have oE' : IsOpen ((fun g : D.F.toSubgroup => g.1) ⁻¹' (D.E.E : Set (𝔾 p))ᶜ) :=
    (OpenSubgroup.isClosed D.E.E).isOpen_compl.preimage continuous_subtype_val
  by_cases ht : t.1 ∈ D.E.E
  · have ev : ∀ᶠ g in nhds t, g.1 ∈ D.E.E := oE.mem_nhds ht
    exact lc_mkR_root s Eu hc a n M x y id continuous_id (ev.mono fun g h => ⟨g.2, h⟩) ⟨t.2, ht⟩
  · have ev : ∀ᶠ g in nhds t, g.1 ∉ D.E.E := oE'.mem_nhds ht
    refine LC.congr (lc_mkR_root s Eu hc a n M x y jr hjr (ev.mono fun g h => mul_complexConjugation_inv_mem_inf g.2 h) (mul_complexConjugation_inv_mem_inf t.2 ht)) ?_
    filter_upwards [ev] with g hg
    have hF : g.1 ∈ D.F := g.2
    have m := mul_complexConjugation_inv_mem_inf g.2 hg
    have hF' : g.1 * (complexConjugation p)⁻¹ ∈ D.F := m.1
    have hE' : g.1 * (complexConjugation p)⁻¹ ∈ D.E.E := m.2
    simp only [jr, mkR, hF, hg, hF', hE', if_true, if_false]

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem kind_tors (s : Seeds D) (m : ℕ) (v : WildPrime D.K) (g : Dec v.1) (hg : ↑g ∈ Tors v.1) : kindOf s m g.1.1 = 0 := by
  obtain ⟨-, ho⟩ := hg
  have mul : ∀ a b : v.1.D, kindOf s m (a * b).1 = kindOf s m a.1 + kindOf s m b.1 := fun a b =>
    kind_add s m (mem_inf_subgroups (D := D) ⟨a.1, a.2.2⟩) (mem_inf_subgroups (D := D) ⟨b.1, b.2.2⟩)
  have cc : Continuous fun a : v.1.D => kindOf s m a.1 := by
    unfold kindOf
    split_ifs
    · exact s.anti'.cont.comp_continuous continuous_subtype_val fun a => mem_inf_of_mem_F_inf_E s (mem_inf_subgroups (D := D) ⟨a.1, a.2.2⟩)
    · exact s.anti.cont.comp_continuous continuous_subtype_val fun a => mem_inf_of_mem_F_inf_E s (mem_inf_subgroups (D := D) ⟨a.1, a.2.2⟩)
  have mem : g.1.1 ∈ v.1.D := ⟨Subgroup.mem_subgroupOf.mp g.2, g.1.2⟩
  have := ArtinAllFields.EF.EveryFieldAutomorphy.FixedFieldDescent.hom_tors (H := v.1.D) ⟨.mk' (fun a => .ofAdd (kindOf s m a.1)) mul, cc⟩ (g := ⟨g.1.1, mem⟩) ho
  exact ofAdd_eq_one.mp this

theorem root_tors (s : Seeds D) (a n M : ℕ) :
    ∀ (v : WildPrime D.K) (g : Dec v.1) x, ↑g ∈ Tors v.1 → rootChi O s a n M x g.1.1 = 1 := by
  intro v g x hg
  unfold rootChi
  rw [kind_tors s _ v g hg, chr_zero' _ (constantCoeff_fv_cocycle a n M x), map_one]

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem kind_unr (s : Seeds D) (m : ℕ) (g : D.K.G) (hg : g ∈ inertiaOff D.K.G s.S.set) : kindOf s m g = 0 := by
  obtain ⟨w, hw, hI⟩ := hg
  have hp : w ∉ pPlaces p := fun h => hw (s.S.isLevel.pPlaces_subset h)
  unfold kindOf
  split_ifs
  · exact s.anti'.unr w (by simp [hp, hw]) _ (mem_inf_of_mem_F_inf_E s (mem_inf_subgroups g)) hI
  · exact s.anti.unr w (by simp [hp]) _ (mem_inf_of_mem_F_inf_E s (mem_inf_subgroups g)) hI

theorem root_unr' (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O))
    (h0 : ∀ k₁ k₂, ∀ g ∈ inertiaOff D.K.G s.S.set, Eu k₁ k₂ g = 0)
    (h0c : ∀ k₁ k₂, ∀ g ∈ inertiaOff D.K.G s.S.set, Eu k₁ k₂ (complexConjugation p * g * (complexConjugation p)⁻¹) = 0) (a n M : ℕ) :
    ∀ g ∈ inertiaOff D.K.G s.S.set, mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) g = 1 := by
  intro g hg
  have mg := mem_inf_subgroups (D := D) g
  have hc : ∀ x, rootChi O s a n M x g = 1 := fun x => by
    unfold rootChi
    rw [kind_unr s _ g hg, chr_zero' _ (constantCoeff_fv_cocycle a n M x), map_one]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    rw [mkR_root_diag_eq_rootChi s Eu a n M x mg, hc, Matrix.one_apply_eq]
  · rw [mkR_root_offDiag_eq_rootEntry s Eu a n M hxy mg, Matrix.one_apply_ne hxy]
    unfold rootEntry
    rw [h0 _ _ g hg, h0c _ _ g hg, sub2_zero' (constantCoeff_fv_cocycle a n M x) (constantCoeff_fv_cocycle a n M y), sub2_zero' (constantCoeff_fv_cocycle a n M y) (constantCoeff_fv_cocycle a n M x)]
    simp

end ArtinAllFieldsProofs.GrowthAtP
end
end
