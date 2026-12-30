import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.ZelevinskyTheorems
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.MultiplicityOne
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.JacquetModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ZelevinskyClassification
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open CM (good_iso)
variable {x : Pt} {n m : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
theorem tr {H : Type} [Group H] {a b c : Rp H} (h : IsIsomorphicRep a b) (h' : IsIsomorphicRep b c) : IsIsomorphicRep a c :=
  let ⟨e, h⟩ := h; let ⟨e', h'⟩ := h'; ⟨e.trans e', fun g y => by simp [h, h']⟩
theorem sy {H : Type} [Group H] {a b : Rp H} (h : IsIsomorphicRep a b) : IsIsomorphicRep b a := Lc.RIso.symm h
theorem iso_reidx_of_iso (e : ι' ≃ ι) {ρ ρ' : Rp (GLv ι x.v)} : IsIsomorphicRep ρ ρ' → IsIsomorphicRep (reidx e ρ) (reidx e ρ') :=
  fun ⟨f, h⟩ => ⟨f, fun g y => h _ y⟩
theorem iso_charTwist_of_iso {H : Type} [Group H] {ρ ρ' : Rp H} (c) : IsIsomorphicRep ρ ρ' → IsIsomorphicRep (twC ρ c) (twC ρ' c) :=
  fun ⟨f, h⟩ => ⟨f, fun g y => by show f ((c g : ℂ) • ρ.π g y) = (c g : ℂ) • ρ'.π g (f y); rw [map_smul, h]⟩
theorem iso_tw {ρ ρ' : Rp (GLv ι x.v)} (z) (h : IsIsomorphicRep ρ ρ') : IsIsomorphicRep (ρ.tw z) (ρ'.tw z) := by
  rw [tw_eq, tw_eq]; exact iso_charTwist_of_iso _ h
theorem iso_of {H : Type} [Group H] {Y : Type} [AddCommGroup Y] [Module ℂ Y] {a b : Representation ℂ H Y}
    (h : ∀ g, a g = b g) : IsIsomorphicRep ⟨Y, a⟩ ⟨Y, b⟩ := ⟨.refl _ _, fun g y => congrArg (· y) (h g)⟩
theorem reidx_perm_iso (s : ι ≃ ι) (ρ : Rp (GLv ι x.v)) : IsIsomorphicRep (reidx s ρ) ρ := by
  let w : GLv ι x.v := ⟨(1 : Matrix ι ι _).submatrix s id, (1 : Matrix ι ι _).submatrix id s, by
    have := submatrix_mul_equiv (1 : Matrix ι ι x.K) 1 s (Equiv.refl _) s
    simpa using this, by rw [submatrix_mul_equiv]; simp⟩
  have k : ∀ g, w * rx s g = g * w := fun g => Units.ext (Matrix.ext fun a b => by
    simp [w, mul_apply, one_apply, reindexGL_val₅, ← Equiv.eq_symm_apply, Equiv.symm_apply_eq, eq_comm (a := a)])
  exact ⟨LinearEquiv.ofLinear (ρ.π w) (ρ.π w⁻¹) (LinearMap.ext fun y => pi_inv' w y) (LinearMap.ext fun y => pi_inv w y),
    fun g y => by show ρ.π w (ρ.π (rx s g) y) = ρ.π g (ρ.π w y); rw [← pi_mul, k, pi_mul]⟩
theorem reidx_iso_reidx (e e' : ι' ≃ ι) (ρ : Rp (GLv ι x.v)) : IsIsomorphicRep (reidx e ρ) (reidx e' ρ) :=
  tr (b := reidx (e.trans e'.symm) (reidx e' ρ)) (iso_of fun g => congrArg ρ.π (Units.ext (Matrix.ext fun a b => by simp [reindexGL_val₅]) :
    rx e g = rx e' (rx (e.trans e'.symm) g))) (reidx_perm_iso (e.trans e'.symm) (reidx e' ρ))
theorem rx2 {ι'' : Type} [Fintype ι''] [DecidableEq ι''] (e : ι' ≃ ι) (f : ι'' ≃ ι') (f' : ι'' ≃ ι) (ρ : Rp (GLv ι x.v)) :
    IsIsomorphicRep (reidx f (reidx e ρ)) (reidx f' ρ) := tr (iso_of fun _ => rfl) (reidx_iso_reidx (f.trans e) f' ρ)
theorem reidx_reidx_iso (e : ι' ≃ ι) (f : ι ≃ ι') (ρ : Rp (GLv ι x.v)) : IsIsomorphicRep (reidx f (reidx e ρ)) ρ :=
  tr (iso_of fun _ => rfl) (reidx_perm_iso (f.trans e) ρ)
theorem reidx_charTwist_iso (e : ι' ≃ ι) (ρ : Rp (GLv ι x.v)) (χ : x.Kˣ →* ℂˣ) : IsIsomorphicRep (reidx e (twC ρ (χ.comp GeneralLinearGroup.det)))
    (twC (reidx e ρ) (χ.comp GeneralLinearGroup.det)) := iso_of fun g =>
  congrArg (fun u => (χ u : ℂ) • ρ.π (rx e g)) (Units.ext (det_reindexGL₂ e g))
theorem reidx_twist_iso (e : ι' ≃ ι) (ρ : Rp (GLv ι x.v)) (z) : IsIsomorphicRep (reidx e (ρ.tw z)) ((reidx e ρ).tw z) := by
  rw [tw_eq, tw_eq]; exact reidx_charTwist_iso ..
theorem chi_nhds {χ : x.Kˣ →* ℂˣ} (h : Continuous χ) : ∀ᶠ g : GLv ι x.v in 𝓝 1, χ (GeneralLinearGroup.det g) = 1 :=
  (Loc.char_open (χ.comp GeneralLinearGroup.det) (h.comp det_cont)).mono fun _ hg => Units.ext hg
theorem good_charTwist {ρ : Rp (GLv ι x.v)} (h : ρ.Good) {χ : x.Kˣ →* ℂˣ} (c : Continuous χ) :
    (twC ρ (χ.comp GeneralLinearGroup.det)).Good := by
  refine ⟨smooth_iff.2 fun y => ?_, irr_tw h.2⟩
  filter_upwards [smooth_iff.1 h.1 y, chi_nhds c] with g a b
  show ((χ (GeneralLinearGroup.det g) : ℂ) • ρ.π g) y = y
  rw [b]; simpa using a
theorem supercuspidal_reidx [LinearOrder ι] [LinearOrder ι'] (e : ι' ≃ ι) {ρ : Rp (GLv ι x.v)} (h : SCusp ρ) : SCusp (reidx e ρ) :=
  fun c ⟨b, hb⟩ y => by
  have := (cv_reidx_radGL e ρ fun a => if e.symm a ≤ c then 1 else 0).ge ((cusp_of h _ trivial fun k => by
    simpa [hb.not_ge] using k (e c) (e b) trivial).ge (Submodule.mem_top (x := y)))
  rw [show ((fun a => if e.symm a ≤ c then (1 : ℤ) else 0) ∘ e) = fun a => if a ≤ c then 1 else 0 from
    funext fun a => by simp] at this
  exact this
theorem sc_iso [LinearOrder ι] {ρ ρ' : Rp (GLv ι x.v)} : IsIsomorphicRep ρ ρ' → SCusp ρ → SCusp ρ' := fun ⟨e, he⟩ h c hc y => by
  obtain ⟨y, rfl⟩ := e.surjective y
  refine (Submodule.span_le (p := (Submodule.span ℂ _).comap e.toLinearMap)).2 ?_ (h c hc y)
  rintro _ ⟨u, hu, y', rfl⟩
  exact Submodule.subset_span ⟨u, hu, e y', by simp [he]⟩
theorem Supercuspidal₂.iso {ρ ρ' : Rp (GLv (Fin n) x.v)} (h : SC ρ) (e : IsIsomorphicRep ρ ρ') : SC ρ' :=
  ⟨h.1, good_iso (sy e) h.2.1, sc_iso e h.2.2⟩
theorem supercuspidal_charTwist {ρ : Rp (GLv (Fin n) x.v)} (h : SC ρ) {χ : x.Kˣ →* ℂˣ} (c : Continuous χ) :
    SC (twC ρ (χ.comp GeneralLinearGroup.det)) := ⟨h.1, good_charTwist h.2.1 c, fun c hc y => by
  refine Submodule.span_mono ?_ (h.2.2 c hc y)
  rintro _ ⟨u, hu, y', rfl⟩
  refine ⟨u, hu, y', ?_⟩
  show _ = ((χ (GeneralLinearGroup.det u) : ℂ) • ρ.π u) y' - y'
  rw [show GeneralLinearGroup.det u = 1 from Units.ext (mem_unipotentRadicalGL.1 hu).det]; simp⟩
theorem sc_tw {ρ : Rp (GLv (Fin n) x.v)} (h : SC ρ) (z) : SC (ρ.tw z) := tw_eq ρ z ▸ supercuspidal_charTwist h (E.continuous_normQuasicharacter z)
theorem dual_uniq {ρ σ τ : Rp (GLv ι x.v)} (g : ρ.Good) (g1 : σ.Good) (g2 : τ.Good) (h1 : IsDual ρ σ) (h2 : IsDual ρ τ) :
    IsIsomorphicRep σ τ := by
  have i := sd_irr LocalHarmonicAnalysis.GelfandKazhdan.small_GL (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL _ ρ.π g.1 g.2) g.2
  have k : ∀ σ : Rp (GLv ι x.v), σ.Good → IsDual ρ σ → IsIsomorphicRep σ ⟨_, sub ρ.π.dual _ (sd_inv ρ.π)⟩ := fun σ gσ ⟨B, h0, inv⟩ => by
    have e : ∀ g y', ρ.π.dual g (B.flip y') = B.flip (σ.π g y') := fun g y' => LinearMap.ext fun y => by
      simpa [pi_inv', Module.Dual.transpose_apply] using (inv g (ρ.π g⁻¹ y) y').symm
    let T : σ.Y →ₗ[ℂ] sd ρ.π := B.flip.codRestrict _ fun y' => (smooth_iff.1 gσ.1 y').mono fun g h => by rw [e, h]
    exact Red.repIso_of_intertwiner_ne_zero gσ ⟨sd_smooth _, i⟩ (T := T) (fun g y _ => Subtype.ext (e g y).symm) fun z =>
      h0 (LinearMap.ext₂ fun y y' => LinearMap.congr_fun (congrArg Subtype.val (LinearMap.congr_fun z y')) y)
  exact tr (k σ g1 h1) (sy (k τ g2 h2))
variable {β : Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) x.v)} {z : Fin β.r → ℂ} {χ : x.Kˣ →* ℂˣ}
def mp (χ : x.Kˣ →* ℂˣ) {Y Y' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Y'] [Module ℂ Y'] (e : Y →ₗ[ℂ] Y') :
    (GLv (Fin n) x.v → Y) →ₗ[ℂ] (GLv (Fin n) x.v → Y') :=
  LinearMap.pi fun g => (χ (GeneralLinearGroup.det g) : ℂ) • e ∘ₗ LinearMap.proj g
theorem mp_mem (c : Continuous χ) (e : ∀ i, (π i).Y ≃ₗ[ℂ] (π' i).Y)
    (he : ∀ i g y, (χ (GeneralLinearGroup.det g) : ℂ) • e i ((π i).π g y) = (π' i).π g (e i y)) {f} (hf : f ∈ ParabolicInducedSpace β π z) :
    mp χ (congr e).toLinearMap f ∈ ParabolicInducedSpace β π' z := mem_I.2 ⟨smooth_of_eventually_rightTranslate_eq (by
      filter_upwards [(mem_I.1 hf).1.mem_nhds (show rt 1 f = f from funext fun g => by simp [rt]), chi_nhds (ι := Fin n) c] with g a b
      funext h
      simp [mp, rt, b, show f (h * g) = f h from congrFun a h]), fun l p g k => by
    have d : GeneralLinearGroup.det p = ∏ i, GeneralLinearGroup.det (l i) := Units.ext (by simpa using k.det)
    simp only [mp, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, (mem_I.1 hf).2 l p g k,
      map_mul, d, map_smul, Units.val_mul, mul_comm _ (χ (GeneralLinearGroup.det g) : ℂ), mul_smul]
    congr 1
    induction f g using PiTensorProduct.induction_on with
    | smul_tprod c y => simp [act, ← he, MultilinearMap.map_smul_univ, smul_smul, mul_comm]; congr 1; ring
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]⟩
theorem quotient_induced_charTwist (c : Continuous χ) (h : ∀ i, IsIsomorphicRep (twC (π i) (χ.comp GeneralLinearGroup.det)) (π' i)) {ρ} :
    Quo (ParabolicInducedSpace β π z) ρ → Quo (ParabolicInducedSpace β π' z) (twC ρ (χ.comp GeneralLinearGroup.det)) := fun ⟨T, a, b⟩ => by
  choose e he using h
  have he : ∀ i g y, (χ (GeneralLinearGroup.det g) : ℂ) • e i ((π i).π g y) = (π' i).π g (e i y) := fun i g y =>
    (map_smul (e i) _ _).symm.trans (he i g y)
  have m' := fun f => mp_mem (π := π') (π' := π) (z := z) (χ := χ⁻¹) c.inv (fun i => (e i).symm) (fun i g y => by
    obtain ⟨y, rfl⟩ := (e i).surjective y
    simp [← he, smul_smul]; exact ((e i).symm_apply_apply _).trans (congrArg _ ((e i).symm_apply_apply _).symm)) (f := f)
  refine ⟨T ∘ₗ mp χ⁻¹ (congr (s := fun i => (π' i).Y) (t := fun i => (π i).Y) fun i => (e i).symm).toLinearMap,
    eq_top_iff.2 fun y _ => ?_, fun g f hf => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := a.ge (Submodule.mem_top (x := y))
    refine ⟨_, mp_mem (π := π) c e he hf, congrArg T (funext fun g => ?_)⟩
    simp only [mp, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_smul, smul_smul]
    exact (congrArg₂ (· • ·) (by simp : _ = (1 : ℂ)) ((congr (s := fun i => (π i).Y) e).symm_apply_apply _)).trans (one_smul _ _)
  · show T _ = (χ (GeneralLinearGroup.det g) : ℂ) • ρ.π g (T _)
    rw [← b g _ (m' f hf), ← map_smul]
    exact congrArg T (funext fun h => by simp [mp, rt, smul_smul])
theorem quo_congr (h : ∀ i, IsIsomorphicRep (π i) (π' i)) {ρ} (q : Quo (ParabolicInducedSpace β π z) ρ) : Quo (ParabolicInducedSpace β π' z) ρ :=
  quo_iso (quotient_induced_charTwist (χ := 1) continuous_const (fun i => tr (iso_of fun _ => one_smul _ _) (h i)) q) (iso_of fun _ => one_smul _ _)
theorem rho_sum (β : Blocks n) : ∑ i, (Fintype.card (β.B i) : ℂ) * β.rho i = 0 := by
  have : ∑ i, (Fintype.card (β.B i) : ℂ) * β.rho i = ∑ b, β.rho (β.blk b) := by
    rw [← Finset.sum_fiberwise Finset.univ β.blk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => β.rho i) fun b hb => by rw [(Finset.mem_filter.1 hb).2]]
    simp [Fintype.card_subtype]
  rw [this]
  simp only [Blocks.rho, Finset.card_filter, Nat.cast_sum, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, sub_self, zero_div]
theorem cpow_sum {α : Type} [Fintype α] {c : ℂ} (h : c ≠ 0) (f : α → ℂ) : c ^ (∑ i, f i) = ∏ i, c ^ f i := by
  simp only [Complex.cpow_def_of_ne_zero h, Finset.mul_sum, Complex.exp_sum]
theorem cc_quo {ρ : Rp (GLv (Fin n) x.v)} (q : Quo (ParabolicInducedSpace β π 0) ρ) {ω : Fin β.r → x.Kˣ →* ℂˣ} (h : ∀ i, IsLocalCentralCharacter (π i) (ω i)) :
    IsLocalCentralCharacter ρ (∏ i, ω i) := fun a => by
  have k : ∀ f ∈ ParabolicInducedSpace β π 0, rt (GeneralLinearGroup.scalar _ a) f = (∏ i, (ω i a : ℂ)) • f := fun f hf => funext fun g => by
    have iq : β.HasLeviComponent (fun _ => GeneralLinearGroup.scalar _ a) (GeneralLinearGroup.scalar _ a) := ⟨fun a b l => by
      have : a ≠ b := by rintro rfl; exact lt_irrefl _ l
      simp [GeneralLinearGroup.scalar, this], fun i a b => by
        simp [GeneralLinearGroup.scalar, diagonal_apply, Subtype.ext_iff]⟩
    rw [rt, ← Ld.sc_comm, (mem_I.1 hf).2 _ _ _ iq, act]
    have hh : ∀ i, (π i).π (GeneralLinearGroup.scalar _ a) = (ω i a : ℂ) • 1 := fun i => h i a
    have n0 : (‖a.val‖ : ℂ) ≠ 0 := by simp
    have : ∏ i, (‖(GeneralLinearGroup.scalar (β.B i) a).val.det‖ : ℂ) ^ ((0 : Fin β.r → ℂ) i + β.rho i) = 1 := by
      rw [← Complex.cpow_zero (‖a.val‖ : ℂ), ← rho_sum β, cpow_sum n0]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Pi.zero_apply, zero_add, ← Int.cast_natCast, ← zpow_cpow (norm_pos_iff.2 a.ne_zero)]
      simp [GeneralLinearGroup.scalar]
    simp only [hh, Lc.map_smul', PiTensorProduct.map_one, this]
    simp
  obtain ⟨T, a', b⟩ := q
  refine LinearMap.ext fun y => ?_
  obtain ⟨f, hf, rfl⟩ := a'.ge (Submodule.mem_top (x := y))
  rw [← b _ f hf, k f hf]; simp
theorem quo_dual (g : ∀ i, (π i).Good) (g' : ∀ i, (π' i).Good) (d : ∀ i, IsDual (π i) (π' i)) {ρ : Rp (GLv (Fin n) x.v)}
    (h : ρ.Good) (q : Quo (ParabolicInducedSpace β π 0) ρ) : ∃ ρ', Rp.Good ρ' ∧ IsDual ρ ρ' ∧ Emb (ParabolicInducedSpace β π' 0) ρ' := by
  obtain ⟨B, inv, nd, nd'⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.ind_pair g g' d
  obtain ⟨T0, a0, b0⟩ := q
  let T : ParabolicInducedSpace β π 0 →ₗ[ℂ] ρ.Y := T0.domRestrict _
  have hT : ∀ k f, T (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.BlockInducedRepresentation π k f) = ρ.π k (T f) := fun k f => b0 k f.1 f.2
  have sT : Function.Surjective T := fun y => let ⟨f, hf, e⟩ := a0.ge (Submodule.mem_top (x := y)); ⟨⟨f, hf⟩, e⟩
  have hI : Inv (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.BlockInducedRepresentation π) (LinearMap.ker T) := fun k f hf => by rw [LinearMap.mem_ker] at hf ⊢; rw [hT, hf, map_zero]
  let A : Submodule ℂ (ParabolicInducedSpace β π' 0) := ⨅ c : LinearMap.ker T, LinearMap.ker (B c.1)
  have mA : ∀ y, y ∈ A ↔ ∀ c ∈ LinearMap.ker T, B c y = 0 := by simp [A]
  obtain ⟨ρ', a, S, b, c, e⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sub_irr (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.admissible_IX_of_good g') (A := A) (fun k y hy => (mA _).2 fun c hc => by
    rw [← pi_inv' (π := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.BlockInducedRepresentation π) k c, inv, (mA _).1 hy _ (hI _ c hc)]) fun z => by
      have := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.perf LocalHarmonicAnalysis.GelfandKazhdan.small_GL smooth_induced_rep (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.admissible_IX_of_good g') inv nd hI fun y hy => z.le ((mA y).2 hy)
      obtain ⟨y, hy⟩ := @exists_ne _ h.2.1 0
      obtain ⟨f, rfl⟩ := sT y
      exact hy (this.ge Submodule.mem_top)
  obtain ⟨C, hC⟩ : ∃ C : ρ.Y →ₗ[ℂ] ρ'.Y →ₗ[ℂ] ℂ, ∀ f y, C (T f) y = B f (S y) :=
    ⟨(LinearMap.ker T).liftQ (B.compl₂ S) (fun f hf => LinearMap.ext fun y => (mA _).1 (e y) f hf) ∘ₗ
      (T.quotKerEquivOfSurjective sT).symm.toLinearMap, fun f y => by simp⟩
  refine ⟨ρ', a, ⟨C, fun z => ?_, fun k y y' => ?_⟩, (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.emb_of _).2 ⟨S, b, c⟩⟩
  · obtain ⟨y, hy⟩ := @exists_ne _ a.2.1 0
    exact hy (c ((nd' _ (LinearMap.ext fun f => by simp [← hC, z])).trans (map_zero S).symm))
  · obtain ⟨f, rfl⟩ := sT y
    rw [← hT, hC, hC, b k y' trivial, inv]
end AutomorphicRepresentationsGL.ZelevinskyClassification
