import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.Determinants
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.DegreeOneTowers
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.InfinitePlaces
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SmallnessUnderOperations
set_option backward.isDefEq.respectTransparency false
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem nrm_mul {x : LocalCorrespondence.LF} (s t : ℂ) (w : x.W) : LocalCorrespondence.LF.nrm s w * LocalCorrespondence.LF.nrm t w = LocalCorrespondence.LF.nrm (s + t) w := by
  have hq : (x.q : ℂ) ≠ 0 := by
    have := ArtinGaloisProofs.DegreeOneTowerBaseChange.q_gt x
    exact_mod_cast (zero_lt_one.trans this).ne'
  simp only [LocalCorrespondence.LF.nrm]
  rw [← Complex.cpow_add _ _ hq]
  congr 1; ring

theorem nrm_pow {x : LocalCorrespondence.LF} (s : ℂ) (n : ℕ) (w : x.W) : LocalCorrespondence.LF.nrm s w ^ n = LocalCorrespondence.LF.nrm (n * s) w := by
  simp only [LocalCorrespondence.LF.nrm]
  rw [← Complex.cpow_nat_mul]
  congr 1; ring

theorem nrm_inv {x : LocalCorrespondence.LF} (s : ℂ) (w : x.W) : (LocalCorrespondence.LF.nrm s w)⁻¹ = LocalCorrespondence.LF.nrm (-s) w := by
  simp only [LocalCorrespondence.LF.nrm]
  rw [← Complex.cpow_neg]
  congr 1; ring

theorem pow_n1 (z : ℂ) {n : ℕ} (h : n = 1) : z ^ n = z := by rw [h, pow_one]

def Chr (r : LocalCorrespondence.Rec) (θ : Fam F) : Prop := ∃ g : RamanujanSelberg.Form F, g.n = 1 ∧ OfForm r g θ

def DD (φ θ : Fam F) (x : ℝ) : Prop :=
  (∀ v w, ((φ.fin v).ρ w).det = LocalCorrespondence.LF.nrm (x : ℂ) w * ((θ.fin v).ρ w).det) ∧
  (∀ w hw, detReal (φ.re w hw) = mu (detReal (θ.re w hw)) (1, (x : ℂ))) ∧
  ∀ w hw, detComplex (φ.co w hw) = detComplex (θ.co w hw) + ((0 : ℤ), (x : ℂ))

theorem chr_n {r : LocalCorrespondence.Rec} {θ : Fam F} (h : Chr r θ) : θ.n = 1 := by
  obtain ⟨g, hg, e, -⟩ := h
  exact e.symm.trans hg

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem chr_shape (hM : Main) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {θ : Fam F} (h : Chr r θ) :
    (∀ w hw, ∃ e t, θ.re w hw = {(.inl (e, t), 0)}) ∧ ∀ w hw, ∃ (k : ℤ) (t : ℝ), θ.co w hw = {(k, t * Complex.I)} := by
  obtain ⟨g, hg, hθ⟩ := h
  obtain ⟨-, h1, h2⟩ := hM.compOne a ε r hL F g θ hg hθ
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨e, t, he, -⟩ := h1 w hw
    exact ⟨e, t, he⟩
  · obtain ⟨k, t, he, -⟩ := h2 w hw
    exact ⟨k, t, he⟩

theorem exists_ofSum_single_rank_one (hM : Main) (hk : HeckeCharacterRankOneForm) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (g : RamanujanSelberg.Form F) (hg : g.n = 1) (x : ℝ) {θ : Fam F}
    (hθ : OfForm r g θ) : ∃ ω, OfSum r ⟨1, fun _ => g, fun _ => x⟩ ω := by
  exact (hM.comp a ε r hL F _ (fun _ => ArtinGaloisProofs.e_r1.sph_one hk g hg)).1

theorem form_uniq (hM : Main) (hO : OpsEx) (hk : HeckeCharacterRankOneForm) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {g : RamanujanSelberg.Form F} (hg : g.n = 1)
    {θ θ' : Fam F} (h : OfForm r g θ) (h' : OfForm r g θ') : IsLocallyIsomorphicFamily θ θ' :=
  ((hM.comp a ε r hL F (single g) (fun _ => ArtinGaloisProofs.e_r1.sph_one hk g hg)).2 θ
    (((hO a ε r hL F F).2.2.2.2.2 g θ).2 h)).2.2.2 θ' (((hO a ε r hL F F).2.2.2.2.2 g θ').2 h')

theorem det_eq_of_family_iso₃ {θ θ' : Fam F} (h : IsLocallyIsomorphicFamily θ θ') (v : RamanujanSelberg.Pl F) (w : (lf v).W) :
    ((θ'.fin v).ρ w).det = ((θ.fin v).ρ w).det := by
  obtain ⟨-, e, hv⟩ := h
  exact (det_iso (hv v) w).trans (ArtinGaloisProofs.e_r1.cast_det e _ w)

theorem dd_of_ofSum_rank_one {S : RamanujanSelberg.RealIsobaricSum F} {ω θ : Fam F} {f : RamanujanSelberg.Form F} {x : ℝ} (hS : S = ⟨1, fun _ => f, fun _ => x⟩)
    (h : OfSum r S ω) (hn : f.n = 1) (hM : Main) (hO : OpsEx) (hk : HeckeCharacterRankOneForm) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hθ : OfForm r f θ) :
    DD ω θ x := by
  subst hS
  obtain ⟨θs, hs, hv, hre, hco⟩ := h
  have hi := form_uniq hM hO hk hL hn (hs 0) hθ
  have hθ1 : Chr r θ := ⟨f, hn, hθ⟩
  have h0 : (θs 0).n = 1 := chr_n ⟨f, hn, hs 0⟩
  obtain ⟨sR, sC⟩ := chr_shape hM hL hθ1
  refine ⟨fun v w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [det_sum (hv v) w]
    refine (Fin.prod_univ_one _).trans ?_
    show LocalCorrespondence.LF.nrm (x : ℂ) w ^ (θs 0).n * _ = _
    rw [pow_n1 _ h0, det_eq_of_family_iso₃ hi]
  · obtain ⟨e, t, he⟩ := sR w hw
    rw [hre]
    refine (congrArg detReal (Fin.sum_univ_one _)).trans ?_
    rw [hi.1.1, he]
    cases e <;> simp [detReal, mu] <;> ring
  · obtain ⟨k, t, he⟩ := sC w hw
    rw [hco]
    refine (congrArg detComplex (Fin.sum_univ_one _)).trans ?_
    rw [hi.1.2, he]
    simp [detComplex, Prod.ext_iff]

theorem detOK_iff_exists_chr_dd (hM : Main) (hO : OpsEx) (hk : HeckeCharacterRankOneForm) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {φ : Fam F} :
    HasAutomorphicDeterminant r φ ↔ ∃ θ x, Chr r θ ∧ DD φ θ x := by
  constructor
  · rintro ⟨⟨k, f, x⟩, ω, hr, hω, hd, hR, hC⟩
    have hr' : ∑ i, (f i).n = 1 := hr
    have hk1 : k = 1 := by
      have h1 : ∀ i, 1 ≤ (f i).n := fun i => (f i).pos
      have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => h1 i
      rw [hr'] at this
      simp at this
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hr'
      · omega
    subst hk1
    have hn : (f 0).n = 1 := by simpa using hr'
    have hS : (⟨1, f, x⟩ : RamanujanSelberg.RealIsobaricSum F) = ⟨1, fun _ => f 0, fun _ => x 0⟩ := by
      congr 1 <;> funext i <;> rw [Subsingleton.elim i 0]
    obtain ⟨θs, hs, -⟩ := id hω
    obtain ⟨d1, d2, d3⟩ := dd_of_ofSum_rank_one hS hω hn hM hO hk hL (hs 0)
    exact ⟨θs 0, x 0, ⟨f 0, hn, hs 0⟩, fun v w => (hd v w).trans (d1 v w), fun w hw => (hR w hw).trans (d2 w hw),
      fun w hw => (hC w hw).trans (d3 w hw)⟩
  · rintro ⟨θ, x, ⟨g, hg, hθ⟩, d1, d2, d3⟩
    obtain ⟨ω, hω⟩ := exists_ofSum_single_rank_one hM hk hL g hg x hθ
    obtain ⟨e1, e2, e3⟩ := dd_of_ofSum_rank_one rfl hω hg hM hO hk hL hθ
    exact ⟨_, ω, by simp [RamanujanSelberg.RealIsobaricSum.rank, hg], hω, fun v w => (d1 v w).trans (e1 v w).symm,
      fun w hw => (d2 w hw).trans (e2 w hw).symm, fun w hw => (d3 w hw).trans (e3 w hw).symm⟩

def IsMul (θ θ₁ θ₂ : Fam F) : Prop :=
  (∀ v w, ((θ.fin v).ρ w).det = ((θ₁.fin v).ρ w).det * ((θ₂.fin v).ρ w).det) ∧
  (∀ w hw, detReal (θ.re w hw) = mu (detReal (θ₁.re w hw)) (detReal (θ₂.re w hw))) ∧
  ∀ w hw, detComplex (θ.co w hw) = detComplex (θ₁.co w hw) + detComplex (θ₂.co w hw)

def IsPow (θ θ₁ : Fam F) (n : ℕ) : Prop :=
  (∀ v w, ((θ.fin v).ρ w).det = ((θ₁.fin v).ρ w).det ^ n) ∧
  (∀ w hw, detReal (θ.re w hw) = pw (detReal (θ₁.re w hw)) n) ∧
  ∀ w hw, detComplex (θ.co w hw) = n • detComplex (θ₁.co w hw)

theorem chr_mul (hM : Main) (hO : OpsEx) (hT : ArtinGalois.InducedDatumApproximation.Tw) (hk : HeckeCharacterRankOneForm) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {θ₁ θ₂ : Fam F}
    (h1 : Chr r θ₁) (h2 : Chr r θ₂) : ∃ θ, Chr r θ ∧ IsMul θ θ₁ θ₂ := by
  have n1 := chr_n h1
  have n2 := chr_n h2
  obtain ⟨g1, hg1, hf1⟩ := h1
  obtain ⟨g2, hg2, hf2⟩ := h2
  obtain ⟨η, hη⟩ := ((hO a ε r hL F F).1 θ₁ θ₂).1
  obtain ⟨h, hs, hn, hd⟩ := (hT F).1 g1 g2 (ArtinGaloisProofs.e_r1.sph_one hk g1 hg1) (ArtinGaloisProofs.e_r1.sph_one hk g2 hg2) hg2
  refine ⟨η, ⟨h, hn.trans hg1, (hM.compTw a ε r hL F g1 h θ₁ η hf1 hs).2 g2 θ₂ hg2 hf2 hη hd⟩, fun v w => ?_,
    fun w hw => ?_, fun w hw => ?_⟩
  · rw [det_of_isTensor (hη.1 v) w, pow_n1 _ n1, pow_n1 _ n2]
  · rw [hη.2.1, detR_real_tensor_parameter, θ₁.dimR, θ₂.dimR, n1, n2]
    simp [mu, pw]
  · rw [hη.2.2, detC_complex_tensor_parameter, θ₁.dimC, θ₂.dimC, n1, n2, one_nsmul, one_nsmul]

theorem chr_inv (hM : Main) (hO : OpsEx) (hT : ArtinGalois.InducedDatumApproximation.Tw) (hk : HeckeCharacterRankOneForm) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {θ₁ : Fam F}
    (h1 : Chr r θ₁) : ∃ θ, Chr r θ ∧ (∀ v w, ((θ.fin v).ρ w).det = (((θ₁.fin v).ρ w).det)⁻¹) ∧
      (∀ w hw, detReal (θ.re w hw) = ((detReal (θ₁.re w hw)).1, -(detReal (θ₁.re w hw)).2)) ∧
      ∀ w hw, detComplex (θ.co w hw) = -detComplex (θ₁.co w hw) := by
  obtain ⟨g1, hg1, hf1⟩ := h1
  obtain ⟨η, hη⟩ := ((hO a ε r hL F F).1 θ₁ θ₁).2.1
  obtain ⟨h, hs, hn, hd⟩ := (hT F).2.1 g1 (ArtinGaloisProofs.e_r1.sph_one hk g1 hg1)
  refine ⟨η, ⟨h, hn.trans hg1, (hM.compTw a ε r hL F g1 h θ₁ η hf1 hs).1 hη hd⟩, ?_⟩
  obtain ⟨e, h1, h2, h3⟩ := hη
  exact ⟨fun v w => by rw [det_dual (h1 v) w, ArtinGaloisProofs.e_r1.cast_det], fun w hw => by rw [h2, det_dual_real],
    fun w hw => by rw [h3, det_dual_complex]⟩

theorem chr_pow (hM : Main) (hO : OpsEx) (hT : ArtinGalois.InducedDatumApproximation.Tw) (hk : HeckeCharacterRankOneForm) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {θ₁ : Fam F}
    (h1 : Chr r θ₁) : ∀ n : ℕ, ∃ θ, Chr r θ ∧ IsPow θ θ₁ n := by
  intro n
  induction n with
  | zero =>
    obtain ⟨θ', h', i1, i2, i3⟩ := chr_inv hM hO hT hk hL h1
    obtain ⟨θ, hθ, m1, m2, m3⟩ := chr_mul hM hO hT hk hL h1 h'
    obtain ⟨sR, -⟩ := chr_shape hM hL h1
    refine ⟨θ, hθ, fun v w => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · rw [m1, i1, pow_zero, mul_inv_cancel₀ (det_ne _ _)]
    · obtain ⟨e, t, he⟩ := sR w hw
      rw [m2, i2, he]
      cases e <;> simp [detReal, mu, pw]
    · rw [m3, i3]; simp
  | succ n ih =>
    obtain ⟨θ', h', p1, p2, p3⟩ := ih
    obtain ⟨θ, hθ, m1, m2, m3⟩ := chr_mul hM hO hT hk hL h' h1
    refine ⟨θ, hθ, fun v w => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · rw [m1, p1, pow_succ]
    · rw [m2, p2]
      simp [mu, pw, pow_succ, add_mul]
    · rw [m3, p3, succ_nsmul]

theorem detOK_tensor_family (hM : Main) (hO : OpsEx) (hT : ArtinGalois.InducedDatumApproximation.Tw) (hk : HeckeCharacterRankOneForm) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {φ ψ η : Fam F}
    (h : IsTensorFamily₃ φ ψ η) (hφ : HasAutomorphicDeterminant r φ) (hψ : HasAutomorphicDeterminant r ψ) : HasAutomorphicDeterminant r η := by
  obtain ⟨θ₁, x₁, c1, a1, a2, a3⟩ := (detOK_iff_exists_chr_dd hM hO hk hL).1 hφ
  obtain ⟨θ₂, x₂, c2, b1, b2, b3⟩ := (detOK_iff_exists_chr_dd hM hO hk hL).1 hψ
  obtain ⟨p, cp, p1, p2, p3⟩ := chr_pow hM hO hT hk hL c1 ψ.n
  obtain ⟨q, cq, q1, q2, q3⟩ := chr_pow hM hO hT hk hL c2 φ.n
  obtain ⟨θ, cθ, m1, m2, m3⟩ := chr_mul hM hO hT hk hL cp cq
  refine (detOK_iff_exists_chr_dd hM hO hk hL).2 ⟨θ, ψ.n * x₁ + φ.n * x₂, cθ, fun v w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [det_of_isTensor (h.1 v) w, a1, b1, mul_pow, mul_pow, m1, p1, q1, nrm_pow, nrm_pow]
    push_cast
    rw [← nrm_mul]
    ring
  · rw [h.2.1, detR_real_tensor_parameter, φ.dimR, ψ.dimR, a2, b2, m2, p2, q2]
    refine Prod.ext ?_ ?_ <;> simp [mu, pw, mul_pow] <;> ring
  · rw [h.2.2, detC_complex_tensor_parameter, φ.dimC, ψ.dimC, a3, b3, m3, p3, q3]
    refine Prod.ext ?_ ?_ <;> simp <;> ring

theorem det_character_add (hM : Main) (hO : OpsEx) (hT : ArtinGalois.InducedDatumApproximation.Tw) (hk : HeckeCharacterRankOneForm) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {φ ψ η : Fam F}
    (h : Add φ ψ η) (hφ : HasAutomorphicDeterminant r φ) (hψ : HasAutomorphicDeterminant r ψ) : HasAutomorphicDeterminant r η := by
  obtain ⟨θ₁, x₁, c1, a1, a2, a3⟩ := (detOK_iff_exists_chr_dd hM hO hk hL).1 hφ
  obtain ⟨θ₂, x₂, c2, b1, b2, b3⟩ := (detOK_iff_exists_chr_dd hM hO hk hL).1 hψ
  obtain ⟨θ, cθ, m1, m2, m3⟩ := chr_mul hM hO hT hk hL c1 c2
  refine (detOK_iff_exists_chr_dd hM hO hk hL).2 ⟨θ, x₁ + x₂, cθ, fun v w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [det_sum (h.1 v) w, Fintype.prod_bool]
    have : LocalCorrespondence.LF.nrm (0 : ℂ) w = 1 := by simp [LocalCorrespondence.LF.nrm]
    simp only [Pi.zero_apply, this, one_pow, one_mul, cond_true, cond_false]
    rw [a1, b1, m1]
    push_cast
    rw [← nrm_mul]
    ring
  · rw [h.2.1, det_real_add, a2, b2, m2]
    refine Prod.ext ?_ ?_ <;> simp [mu] <;> ring
  · rw [h.2.2, det_complex_add, a3, b3, m3]
    refine Prod.ext ?_ ?_ <;> simp <;> ring

theorem det_character_dual (hM : Main) (hO : OpsEx) (hT : ArtinGalois.InducedDatumApproximation.Tw) (hk : HeckeCharacterRankOneForm) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {φ η : Fam F}
    (h : Dual φ η) (hφ : HasAutomorphicDeterminant r φ) : HasAutomorphicDeterminant r η := by
  obtain ⟨θ₁, x₁, c1, a1, a2, a3⟩ := (detOK_iff_exists_chr_dd hM hO hk hL).1 hφ
  obtain ⟨θ, cθ, i1, i2, i3⟩ := chr_inv hM hO hT hk hL c1
  obtain ⟨e, h1, h2, h3⟩ := h
  refine (detOK_iff_exists_chr_dd hM hO hk hL).2 ⟨θ, -x₁, cθ, fun v w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [det_dual (h1 v) w, ArtinGaloisProofs.e_r1.cast_det, a1, mul_inv, i1, nrm_inv]
    push_cast
    rfl
  · rw [h2, det_dual_real, a2, i2]
    refine Prod.ext ?_ ?_ <;> simp [mu] <;> ring
  · rw [h3, det_dual_complex, a3, i3]
    refine Prod.ext ?_ ?_ <;> simp <;> ring

theorem det_character_restrict (hM : Main) (hO : OpsEx) (hk : HeckeCharacterRankOneForm) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {φ : Fam F}
    {φ' : Fam K} (h : Res φ φ') (hφ : HasAutomorphicDeterminant r φ) : HasAutomorphicDeterminant r φ' := by
  obtain ⟨θ, x, c, a1, a2, a3⟩ := (detOK_iff_exists_chr_dd hM hO hk hL).1 hφ
  obtain ⟨g, hg, hθ⟩ := c
  obtain ⟨g', hwb, hex⟩ := hM.norm F K g hg (ArtinGaloisProofs.e_r1.sph_one hk g hg)
  obtain ⟨θ₀, θ', h0, hres, hsum⟩ := hex a ε r hL
  have hi := form_uniq hM hO hk hL hg h0 hθ
  have hgn : g'.n = 1 := by
    have h1 : (single g').rank = g.n := hwb.2.2.1
    change ∑ _i : Fin 1, g'.n = g.n at h1
    simp at h1
    rw [h1, hg]
  refine (detOK_iff_exists_chr_dd hM hO hk hL).2 ⟨θ', x, ⟨g', hgn, ((hO a ε r hL K K).2.2.2.2.2 g' θ').1 hsum⟩, ?_⟩
  obtain ⟨e, f1, f2, f3, f4⟩ := h
  obtain ⟨e', t1, t2, t3, t4⟩ := hres
  have hR : ∀ (v : InfinitePlace F) hv, detReal (φ.re v hv) = mu (detReal (θ₀.re v hv)) (1, (x : ℂ)) := fun v hv => by
    rw [a2, hi.1.1]
  have hC : ∀ (v : InfinitePlace F) hv, detComplex (φ.co v hv) = detComplex (θ₀.co v hv) + ((0 : ℤ), (x : ℂ)) := fun v hv => by
    rw [a3, hi.1.2]
  refine ⟨fun v w' => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨ee, heo⟩ := hM.llc.2.1.2.2 F K v
    obtain ⟨w0, hw0, -⟩ := hM.llc.2.1.2.1 _ _ ee w'
    rw [ArtinGaloisProofs.e_r1.res_det (f1 v ee heo) hw0, ArtinGaloisProofs.e_r1.res_det (t1 v ee heo) hw0, ArtinGaloisProofs.e_r1.cast_det,
      ArtinGaloisProofs.e_r1.cast_det, a1, det_eq_of_family_iso₃ hi, nrm_im ee hw0]
  · rw [f2 w hw (hw.comap _), t2 w hw (hw.comap _), hR]
  · rcases (w.comap (algebraMap F K)).isReal_or_isComplex with hv | hv
    · rw [f3 w hw hv, t3 w hw hv, det_restrict_real_complex, det_restrict_real_complex, hR]
      simp [mu, Prod.ext_iff]
    · rw [f4 w hw hv, t4 w hw hv]
      unfold ArtinGalois.Aut.orient
      split_ifs
      · exact hC _ hv
      · have key : ∀ R : ComplexParameter₅, detComplex (R.map fun a => (-a.1, a.2)) = (-(detComplex R).1, (detComplex R).2) := by
          intro R
          induction R using Multiset.induction_on with
          | empty => simp [detComplex]; rfl
          | cons c R ih =>
            rw [Multiset.map_cons]
            simp only [detComplex, Multiset.sum_cons] at *
            rw [ih]
            simp [Prod.ext_iff]
            ring
        rw [key, key, hC _ hv]
        simp [Prod.ext_iff]

end ArtinGaloisProofs.SmallnessUnderOperations
