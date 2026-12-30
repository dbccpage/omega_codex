import Gln.ArtinConjecture.GaloisFields.Families.ConjugateForm.MovedPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise WithZeroTopology
noncomputable section
namespace ArtinGaloisProofs.ConjugateFormBlocks
open ArtinGalois.Fam ArtinGalois.Fam.ConjugateForm ArtinGaloisProofs.F8f_blk
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt)
open LocalCorrespondence (lf)

set_option maxHeartbeats 800000 in
theorem blk_at [CanP] {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f)
    (hI : AutomorphicInputs) {n : ℕ} (hn : n ≠ 0)
    (hov : ∀ i', PlaceLiesAbove (D'.q i' n) (D.q (Y.L.ρ i') n) ∧ PlaceLiesAbove (D'.qt i' n) (D.qt (Y.L.ρ i') n))
    (hall : ∀ i v', PlaceLiesAbove v' (D.q i n) → ∃ i', Y.L.ρ i' = i ∧ v' = D'.q i' n)
    (hspl : ∀ i P, Lies P (D.q i n) → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D'.F)
    (hunif : ∀ i' (e : LocalCorrespondence.Ext (lf (D.q (Y.L.ρ i') n)) (lf (D'.q i' n))),
      EOv Y.L.hF e → e.f (D.unif (Y.L.ρ i') n) = D'.unif i' n)
    (hlg : ∀ (i' : Fin D'.r) (y : 𝓞 D.F) (y' : 𝓞 D'.F) (t : (𝓞 D.F ⧸ (D.q (Y.L.ρ i') n).asIdeal)ˣ)
      (t' : (𝓞 D'.F ⧸ (D'.q i' n).asIdeal)ˣ), ((y' : D'.F) : Qb) = ((y : D.F) : Qb) →
      (t : 𝓞 D.F ⧸ (D.q (Y.L.ρ i') n).asIdeal) = Ideal.Quotient.mk _ y →
      (t' : 𝓞 D'.F ⧸ (D'.q i' n).asIdeal) = Ideal.Quotient.mk _ y' → D'.lg i' n t' = D.lg (Y.L.ρ i') n t)
    {χ χ' : Arith D'} {φ φ' : RamanujanSelberg.G D'.K D'.N → ℂ} (hS : IsConjugateToralFormPair Y n χ χ' φ φ') (π : Fin D'.r → Fin D'.r)
    (hπ : ∀ i, MvP Y.γ (D'.q i n) (D'.q (π i) n)) (hdl : ∀ i m, χ'.dl i n m = χ.dl (π i) n m)
    (i : Fin D'.r) (w : RamanujanSelberg.Pl D'.K) (hw : PlaceLiesAbove w (D'.q i n)) : Blk χ' i n w φ' := by
  obtain ⟨-, -, hform, hSph, htor, hCu', hCj, ⟨s, hs⟩, -, -, -⟩ := hS
  have hblk := hform.2.2.2.2.2.2
  have hCu : IsAlmostSphericalCuspForm φ := ⟨hform.1, hSph⟩
  have npos := ArtinGaloisProofs.F13_zero.n_pos B D'
  have hγK : Y.γ ∈ Gal D.K := Y.hγ.1
  have hγF : Y.γ ∈ Gal D.F := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le D.hFK hγK
  have hγF' : ∀ x ∈ D'.F, Y.γ x ∈ D'.F := Y.cF.2.2.2.1 Y.γ hγF
  have hγF'' : ∀ x ∈ D'.F, Y.γ⁻¹ x ∈ D'.F := Y.cF.2.2.2.1 _ (inv_mem hγF)
  have hK : D.K ≤ D'.K := ArtinGaloisProofs.F8T_form.reach_le Y.L.reach
  obtain ⟨P', hP', hP'w, hP'q⟩ := hw
  haveI := hP'
  obtain ⟨w0, hPmax, hPw0⟩ := ArtinGaloisProofs.InvariantCyclicDescent.lies_ex (L := D'.K) Y.γ hP'
  obtain ⟨v0, -, hv0⟩ := ArtinGaloisProofs.InvariantCyclicDescent.lies_ex (L := D'.F) Y.γ hP'
  haveI := hPmax
  have hP'F : P'.under (𝓞 D.F) = (D.q (Y.L.ρ i) n).asIdeal := ArtinGaloisProofs.F13_zero.under_eq_of_over Y.L.hF (hov i).1 P' hP' hP'q
  have hPF : (Y.γ • P').under (𝓞 D.F) = (D.q (Y.L.ρ i) n).asIdeal := by rw [under_fix hγF, hP'F]
  obtain ⟨j, hj, rfl⟩ := hall _ v0 ⟨_, hPmax, hv0, hPF⟩
  have hmv : MvP Y.γ (D'.q i n) (D'.q j n) := ⟨P', ⟨hP', hP'q⟩, ⟨hPmax, hv0⟩⟩
  have hjπ : j = π i := by
    have := movedPlace_unique₂ hγF' hγF'' hmv (hπ i)
    exact congrArg Prod.fst (D'.hq (a₁ := (j, n)) (a₂ := (π i, n)) this)
  subst hjπ
  have hD1' : DecompositionGroupAt P' ⊓ Gal D.F ≤ Gal D'.F := hspl _ P' ⟨hP', hP'F⟩
  have hD1 : DecompositionGroupAt (Y.γ • P') ⊓ Gal D.F ≤ Gal D'.F := hspl _ _ ⟨hPmax, hPF⟩
  have hDl' : DecompositionGroupAt P' ⊓ Gal D'.F ≤ Gal D'.K := D'.q_splitsCompletely i n P' hP' hP'q
  have hDl : DecompositionGroupAt (Y.γ • P') ⊓ Gal D'.F ≤ Gal D'.K := D'.q_splitsCompletely _ n _ hPmax hv0
  have hD' : DecompositionGroupAt P' ⊓ Gal D.F ≤ Gal D'.K := fun g hg =>
    hDl' (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hD1' hg⟩)
  have hD : DecompositionGroupAt (Y.γ • P') ⊓ Gal D.F ≤ Gal D'.K := fun g hg =>
    hDl (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hD1 hg⟩)
  obtain ⟨wK, hwK⟩ := down hK w P' hP'w
  have hPK : (Y.γ • P').under (𝓞 D.K) = wK.asIdeal := by rw [under_fix hγK, hwK]
  have hl : B.E ⊔ D.F ≤ D.K := sup_le D.hEK D.hFK
  have hl' : B.E ⊔ D'.F ≤ D'.K := sup_le D'.hEK D'.hFK
  have hi1 : PlaceLiesAbove w (D'.qt i n) ↔ PlaceLiesAbove wK (D.qt (Y.L.ρ i) n) :=
    liesOver_iff_of_decomposition_le Y.L.hF hK hl hl' (hov i).2 (D'.hqt i n) P' hwK hP'w hP'q hD'
  have hi2 : PlaceLiesAbove w0 (D'.qt (π i) n) ↔ PlaceLiesAbove wK (D.qt (Y.L.ρ (π i)) n) :=
    liesOver_iff_of_decomposition_le Y.L.hF hK hl hl' (hov (π i)).2 (D'.hqt (π i) n) _ hPK hPw0 hv0 hD
  rw [hj] at hi2
  have hiff : PlaceLiesAbove w (D'.qt i n) ↔ PlaceLiesAbove w0 (D'.qt (π i) n) := hi1.trans hi2.symm
  intro a ε r hL V V' hV hsame hdual
  have hLLC := hI.llc
  have hSan : LocalCorrespondence.LocalDataNonempty := hLLC.2.1
  obtain ⟨⟨V0, hV0⟩, -⟩ := (hI.smo D'.K D'.N φ npos hCu).1 a ε r hL w0
  obtain ⟨e0, R, hd0, hs0, hR0, hres0⟩ := ((hI.tw D'.K D'.N φ hCu).2.2.2.2.2 Y.γ⁻¹ s φ' hs hCu' hCj).2 a ε r hL
    w0 w _ V0 ⟨hPmax, hPw0⟩ (by rw [inv_smul_smul]; exact ⟨hP', hP'w⟩) hV0
  have hnat := ((hLLC.2.2.2.2.2.2 a ε r hL).2 _ _ e0).1
  have hres : LocalCorrespondence.WD.IsRes e0 V0 V := res_iso hres0 (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.finiteParameter_unique npos φ' hCu'.1 hL w R V hR0 hV)
  obtain ⟨u0, hu0⟩ := htor w0 a ε r hL V0 hV0
  have hN0 : V0.N = 0 := by
    obtain ⟨J, hJ, hJN, -⟩ := ArtinGaloisProofs.F13_zero.sum_mat hu0
    have h1 : ∀ k, (u0 k).N 0 0 = 0 := fun k => by
      have := (Matrix.isNilpotent_trace_of_isNilpotent (u0 k).nil).eq_zero
      rwa [Matrix.trace_fin_one] at this
    exact hJ.mul_left_eq_zero.1 (by rw [hJN]; simp [h1])
  obtain ⟨A0, hA1, hA2, hAV⟩ : ∃ A0 : LocalCorrespondence.WD (lf w0) D'.N, (PlaceLiesAbove w0 (D'.qt (π i) n) → A0 = V0) ∧
      (¬ PlaceLiesAbove w0 (D'.qt (π i) n) → LocalCorrespondence.WD.IsDual V0 A0) ∧ LocalCorrespondence.WD.IsRes e0 A0 V' := by
    by_cases hc : PlaceLiesAbove w0 (D'.qt (π i) n)
    · exact ⟨V0, fun _ => rfl, fun h => absurd hc h, by rw [hsame (hiff.2 hc)]; exact hres⟩
    · obtain ⟨A0, hA⟩ := ArtinGaloisProofs.F13_zero.ex_dual hN0
      exact ⟨A0, fun h => absurd h hc, fun _ => hA, res_dual hN0 hres hA (hdual fun h => hc (hiff.1 h))⟩
  obtain ⟨U, hU, hUb⟩ := hblk (π i) w0 hn ⟨_, hPmax, hPw0, hv0⟩ a ε r hL V0 A0 hV0 hA1 hA2
  choose U' hU' using fun k => ArtinGaloisProofs.LocalParameterResInd.res_ex e0 (U k)
  have hex : ∀ g', ∃ g, e0.Im g' g := fun g' => (hSan.2.1 _ _ e0 g').exists
  refine ⟨U', ArtinGaloisProofs.DegreeOneInductionRestriction.isSum_res e0 hex (fun _ => rfl) hU hU' hAV, fun e' he' k => ?_⟩
  obtain ⟨hnq', ⟨eFi, heFi⟩, hvFi⟩ := ArtinGaloisProofs.F13_zero.deg_one Y.L.hF P' hP'q hP'F hD1'
  obtain ⟨hnq, ⟨eFj, heFj⟩, hvFj⟩ := ArtinGaloisProofs.F13_zero.deg_one Y.L.hF _ hv0 hPF hD1
  obtain ⟨hdi, -, -⟩ := deg1 Y.L.hF P' hP'q hP'F hD1' eFi heFi
  obtain ⟨-, ⟨e, he⟩, -⟩ := ArtinGaloisProofs.F13_zero.deg_one D'.hFK _ hPw0 hv0 hDl
  obtain ⟨hde, hqe, hve⟩ := deg1 D'.hFK _ hPw0 hv0 hDl e he
  obtain ⟨hd', hq', hv'⟩ := deg1 D'.hFK P' hP'w hP'q hDl' e' he'
  have hqq : (lf w).q = (lf w0).q := by
    rw [hq', hqe]
    show Ideal.absNorm _ = Ideal.absNorm _
    rw [hnq', hnq]
  have hsF : ∀ x : D'.K, ((x : Qb) ∈ D.F) → s x = x := fun x hx =>
    Subtype.ext (by rw [hs]; exact (inv_mem hγF) ⟨_, hx⟩)
  have hsq : ∀ z, e0.f (e.f (eFj.f z)) = e'.f (eFi.f z) := sq2 Y.L.hF D'.hFK heFj heFi he he' e0 s hs0 hsF
  have hkey : ∀ x : (lf w).K, e.nm (e0.nm x) = eFj.f (eFi.nm (e'.nm x)) := by
    intro x
    apply e.f.injective
    apply e0.f.injective
    rw [embedding_localNorm_of_deg_one e hde, embedding_localNorm_of_deg_one e0 hd0, hsq, embedding_localNorm_of_deg_one eFi hdi, embedding_localNorm_of_deg_one e' hd']
  have hvw0 : ∀ x : (lf w).K, Valued.v (e0.nm x) = Valued.v x := by
    intro x
    calc Valued.v (e0.nm x) = Valued.v (e.f (e.nm (e0.nm x))) := by rw [embedding_localNorm_of_deg_one e hde]
      _ = Valued.v (e.nm (e0.nm x)) := hve _
      _ = Valued.v (eFj.f (eFi.nm (e'.nm x))) := by rw [hkey]
      _ = Valued.v (eFi.nm (e'.nm x)) := hvFj eFj heFj _
      _ = Valued.v (eFi.f (eFi.nm (e'.nm x))) := (hvFi eFi heFi _).symm
      _ = Valued.v (e'.nm x) := by rw [embedding_localNorm_of_deg_one eFi hdi]
      _ = Valued.v (e'.f (e'.nm x)) := (hv' _).symm
      _ = Valued.v x := by rw [embedding_localNorm_of_deg_one e' hd']
  have hcv : ∀ (x' : (lf w).Kˣ) (x : (lf w0).Kˣ), (x' : (lf w).K) = e0.f (x : (lf w0).K) →
      ∀ g' g, e0.Im g' g → (a (lf w) g' = x' ↔ a (lf w0) g = x) := by
    intro x' x hx g' g hg
    have h1 := hnat g' g hg
    constructor
    · intro h2
      exact Units.ext (by rw [h1, h2, hx, localNorm_embedding_of_deg_one e0 hd0])
    · intro h2
      refine Units.ext ((embedding_localNorm_of_deg_one e0 hd0 _).symm.trans ?_)
      rw [← h1, h2, hx]
  have hdown : ∀ (x' : (lf w).Kˣ) (x : (lf w0).Kˣ) (z : ℂ), (x' : (lf w).K) = e0.f (x : (lf w0).K) →
      ChV a (U' k) x' z → ChV a (U k) x z := by
    intro x' x z hx hz g hg
    obtain ⟨g', hg'⟩ := ArtinGaloisProofs.InducedCharacterIsobaricSum.im_surj e0 hd0 hqq g
    rw [← res_val (hU' k) hg']
    exact hz g' ((hcv x' x hx g' g hg').2 hg)
  have hunj : ∀ ee : LocalCorrespondence.Ext (lf (D.q (Y.L.ρ i) n)) (lf (D'.q (π i) n)), EOv Y.L.hF ee →
      ee.f (D.unif (Y.L.ρ i) n) = D'.unif (π i) n := by
    have := hunif (π i)
    rw [hj] at this
    exact this
  have hx0 : ∀ x : (lf w).Kˣ, (x : (lf w).K) = e'.f (D'.unif i n) →
      (dn e0 hd0 x : (lf w0).K) = e.f (D'.unif (π i) n) := by
    intro x hx
    refine e0.f.injective ?_
    rw [f_dn, hx, ← hunif i eFi heFi, ← hunj eFj heFj, hsq]
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨hu, hb⟩ := (hUb e he k).1 hk
    exact ⟨ArtinGaloisProofs.LocalParameterResInd.unr_res (hU' k) hu,
      fun x z hx hz => hb (dn e0 hd0 x) z (hx0 x hx) (hdown x _ z (f_dn e0 hd0 x).symm hz)⟩
  · obtain ⟨hb1, hb2⟩ := (hUb e he k).2 hk
    refine ⟨fun u y t hu ht hy g' hg' => ?_,
      fun x z hx hz => hb2 (dn e0 hd0 x) z (hx0 x hx) (hdown x _ z (f_dn e0 hd0 x).symm hz)⟩
    obtain ⟨g, hg⟩ := hex g'
    obtain ⟨b, b', hbb, hyb, hbn⟩ := res_lift Y.L.hF (hov i).1 hnq' y
    have hyn : y ∉ (D'.q i n).asIdeal := fun h => t.ne_zero (ht.trans (Ideal.Quotient.eq_zero_iff_mem.2 h))
    have hbn' := hbn hyn
    have hzb : b' ∈ (D'.q (π i) n).asIdeal → b ∈ (D.q (Y.L.ρ i) n).asIdeal := by
      intro hm
      rw [← hPF, Ideal.under, Ideal.mem_comap]
      rw [← hv0, Ideal.under, Ideal.mem_comap] at hm
      have : algebraMap (𝓞 D'.F) Zb b' = algebraMap (𝓞 D.F) Zb b := RingOfIntegers.ext hbb
      rwa [this] at hm
    letI := Ideal.Quotient.field (D.q (Y.L.ρ i) n).asIdeal
    letI := Ideal.Quotient.field (D'.q (π i) n).asIdeal
    have hb0 : Ideal.Quotient.mk (D.q (Y.L.ρ i) n).asIdeal b ≠ 0 := fun h =>
      hbn' (Ideal.Quotient.eq_zero_iff_mem.1 h)
    have hb1' : Ideal.Quotient.mk (D'.q (π i) n).asIdeal b' ≠ 0 := fun h =>
      hbn' (hzb (Ideal.Quotient.eq_zero_iff_mem.1 h))
    let t0 : (𝓞 D.F ⧸ (D.q (Y.L.ρ i) n).asIdeal)ˣ := Units.mk0 _ hb0
    let t1 : (𝓞 D'.F ⧸ (D'.q (π i) n).asIdeal)ˣ := Units.mk0 _ hb1'
    have hlg0 : D'.lg i n t = D.lg (Y.L.ρ i) n t0 :=
      hlg i b b' t0 t hbb rfl (ht.trans (Ideal.Quotient.eq.2 hyb))
    have hlgj : D'.lg (π i) n t1 = D.lg (Y.L.ρ i) n t0 := by
      have := hlg (π i)
      rw [hj] at this
      exact this b b' t0 t1 hbb rfl rfl
    have hbi : eFi.f (algebraMap D.F _ (b : D.F)) = algebraMap D'.F _ (b' : D'.F) := by
      rw [heFi]; congr 1; exact (Subtype.ext hbb).symm
    have hbj : eFj.f (algebraMap D.F _ (b : D.F)) = algebraMap D'.F _ (b' : D'.F) := by
      rw [heFj]; congr 1; exact (Subtype.ext hbb).symm
    have hzv : Valued.v (eFi.nm (e'.nm (u : (lf w).K)) - algebraMap D.F _ (b : D.F)) < 1 := by
      rw [← hvFi eFi heFi, map_sub, embedding_localNorm_of_deg_one eFi hdi, hbi]
      rw [show e'.nm (u : (lf w).K) - algebraMap D'.F ((D'.q i n).adicCompletion D'.F) (b' : D'.F) =
          (e'.nm (u : (lf w).K) - algebraMap D'.F ((D'.q i n).adicCompletion D'.F) (y : D'.F)) +
          algebraMap D'.F ((D'.q i n).adicCompletion D'.F) ((y - b' : 𝓞 D'.F) : D'.F) from ?_]
      · refine (Valuation.map_add _ _ _).trans_lt (max_lt hy ?_)
        rw [WeilDeligneTheory.F.val_alg, HeightOneSpectrum.valuation_lt_one_iff_mem]
        exact hyb
      · rw [show ((y - b' : 𝓞 D'.F) : D'.F) = (y : D'.F) - (b' : D'.F) from
          map_sub (algebraMap (𝓞 D'.F) D'.F) y b', map_sub]
        exact (sub_add_sub_cancel _ _ _).symm
    have hy0 : Valued.v (e.nm (dn e0 hd0 u : (lf w0).K) -
        algebraMap D'.F ((D'.q (π i) n).adicCompletion D'.F) (b' : D'.F)) < 1 := by
      show Valued.v (e.nm (e0.nm (u : (lf w).K)) - _) < 1
      rw [hkey, ← hbj, ← map_sub, hvFj eFj heFj]
      exact hzv
    have hu0' : Valued.v (dn e0 hd0 u : (lf w0).K) = 1 := by
      show Valued.v (e0.nm (u : (lf w).K)) = 1
      rw [hvw0, hu]
    have key := hb1 (dn e0 hd0 u) b' t1 hu0' rfl hy0 g ((hcv u _ (f_dn e0 hd0 u).symm g' g hg).1 hg')
    rw [res_val (hU' k) hg, key, hlgj, hdl, hlg0]

end ArtinGaloisProofs.ConjugateFormBlocks
