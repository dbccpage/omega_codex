import Gln.ArtinConjecture.GaloisFields.Families.RamifiedDescent.InertialCharacters
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.TotallyRamifiedTowerDescent
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine)
open ArtinGalois.Fam
open LocalCorrespondence (lf WD)
open LocalCorrespondence.LF (deg)
open ArtinGaloisProofs.F8T_tower

variable {f n : ℕ} {K K' : Fld} [NumberField K] [NumberField K']

theorem step (hI : AutomorphicInputs) (hn : 0 < n) (hf : 0 < f) (hc : ArtinGalois.Data.CycExt f K K') {w' : RamanujanSelberg.Pl K'}
    (hin : ∀ P, Lies P (pu hc.1 w') → ∀ s ∈ Gal K, ∃ s' ∈ Ine P ⊓ Gal K, s'⁻¹ * s ∈ Gal K')
    {φ' : RamanujanSelberg.G K' n → ℂ} (hφ' : IsAlmostSphericalCuspForm φ') (hu : ∃ a, SatAt w' φ' a) {A C : Fld} [NumberField A] [NumberField C]
    (hK : K ≤ A) (hC : C ≤ K') {l : ℕ} (hl : l.Prime) (hs : ArtinGalois.Data.CycExt l A C) {φA : RamanujanSelberg.G A n → ℂ}
    {φC : RamanujanSelberg.G C n → ℂ} (hb : IsCuspidalBaseChange₃ φA φC) (hQ : Q w' φ' C hC φC) : Q w' φ' A (hs.1.trans hC) φA := by
  obtain ⟨cA, cC⟩ := cu_and_cu_of_baseChange hb
  refine ⟨?_, t3_trans hI.smo hn hs.1 hC cC (t3_step hI hn hl hs hb) hQ.2⟩
  obtain ⟨hfd, hgal, hdeg⟩ := step_gal hs
  have hW : letI := alg hs.1
      ArtinGalois.Aut.WeakBC (mkF hn φA hb.1) ⟨1, fun _ => mkF hn φC hb.2.1, fun _ => 0⟩ := by
    refine ⟨cA.2, fun _ => rfl, by simp [RamanujanSelberg.RealIsobaricSum.rank, mkF], ?_⟩
    filter_upwards [eventually_satake_pow_of_baseChange hs.1 hb] with w hw a ha
    exact ⟨fun _ => a.map (· ^ dg hs.1 w), fun _ => hw a ha, by simp [dg]⟩
  rw [← (pu_pu_and_dg_mul_dg hs.1 hC w').1]
  obtain ⟨e, he⟩ := exists_over_ext hs.1 (pu hC w')
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.e_loc3.over_ex (pu hC w')
  have hi0 := pull_over hs.1 e he hj
  have key := hI.l3a A C hs.1 n hn φA φC hb.1 hb.2.1 hfd hgal (hdeg.symm ▸ hl) hW (pu hC w') e he
  have hT : IsToralAt (pu hs.1 (pu hC w')) φA := by
    refine key.1.2 ⟨hI.tor C n φC _ cC hQ.1, fun ar ε r hL V hV => ?_⟩
    obtain ⟨U, hU, hk⟩ := struct hI hn hf hc hin hφ' hu (hK.trans hs.1) hC hQ hL V hV
    refine ⟨U, hU, fun k => ?_⟩
    obtain ⟨θ, hθ, hθU⟩ := hk k
    let θA : Gal A →* ℂˣ := θ.comp (Subgroup.inclusion (gal_anti hK))
    let θC : Gal C →* ℂˣ := θ.comp (Subgroup.inclusion (gal_anti (hK.trans hs.1)))
    let d : (lf (pu hC w')).W →* ℂˣ := cval (U k) * (θC.comp (weilToGaloisHom hj))⁻¹
    have hd0 : ∀ u, deg u = 0 → d u = 1 := fun u hu => by
      show cval (U k) u * (θC (img hj u))⁻¹ = 1
      rw [mul_inv_eq_one]
      refine Units.ext ((hθU j u _ hj hu (img_spec hj u)).trans ?_)
      rw [galoisCharacterValue, dif_pos (gal_anti (hK.trans hs.1) (img hj u).2)]
      rfl
    obtain ⟨Φ, hΦ⟩ := (hI.llc.2.1.1 (lf (pu hC w'))).2.2
    have hd : ∀ u, d u = d Φ ^ (-deg u) := fun u => by
      have h := hd0 (u * Φ ^ deg u) (by
        simp only [LocalCorrespondence.LF.deg, Subgroup.coe_mul, SubgroupClass.coe_zpow, Prod.snd_mul, Prod.pow_snd, toAdd_mul, toAdd_zpow, smul_eq_mul] at hΦ ⊢
        rw [hΦ]
        ring)
      rw [map_mul, map_zpow, ← eq_inv_iff_mul_eq_one] at h
      rw [h, _root_.zpow_neg]
    obtain ⟨w0, hw0, -⟩ := hI.llc.2.1.2.1 _ _ e Φ
    set c := deg w0 with hc0d
    have hc0 : c ≠ 0 := ArtinGaloisProofs.QuadraticDescentOffP.deg_ne e (liesOverWithResidueDegree_pu hs.1 (pu hC w')).2 (residueDegree_pos₄ hs.1 _) hΦ hw0
    obtain ⟨r0, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((d Φ : ℂˣ) : ℂ) (Int.natAbs_pos.2 hc0)
    have hr0 : r0 ≠ 0 := fun h => (d Φ).ne_zero (by rw [← hr, h, zero_pow (Int.natAbs_ne_zero.2 hc0)])
    obtain ⟨s, hss⟩ : ∃ s : ℂˣ, s ^ (-c) = d Φ := by
      have hu : Units.mk0 r0 hr0 ^ c.natAbs = d Φ := Units.ext (by simpa using hr)
      rcases Int.natAbs_eq c with h | h
      · exact ⟨(Units.mk0 r0 hr0)⁻¹, by rw [h, _root_.zpow_neg, zpow_natCast, _root_.inv_pow, _root_.inv_inv, hu]⟩
      · exact ⟨Units.mk0 r0 hr0, by rw [h, neg_neg, zpow_natCast, hu]⟩
    let ch : (lf (pu hs.1 (pu hC w'))).W →* ℂˣ := ArtinGaloisProofs.BaseChangeFibres.unramifiedCharacter s * θA.comp (weilToGaloisHom hi0)
    obtain ⟨S, hS, h1, hS2⟩ := img_open hi0 K'
    have hchS : ∀ u ∈ S, ch u = 1 := fun u hu => by
      show ArtinGaloisProofs.BaseChangeFibres.unramifiedCharacter s u * θA (img hi0 u) = 1
      rw [ArtinGaloisProofs.BaseChangeFibres.unramifiedCharacter_zero s u (hS2 u hu).1, one_mul]
      exact hθ _ (hS2 u hu).2
    refine ⟨chD ch S hS h1 hchS, 1, by rw [ArtinGaloisProofs.F8T_tower.n_one (U k)]; simp [chD], fun g' g him => ?_⟩
    rw [Units.val_one]
    refine (Matrix.mul_one _).trans (Eq.trans ?_ (Matrix.one_mul _).symm)
    show _ = ((ch g : ℂˣ) : ℂ) • (1 : LocalCorrespondence.Mat 1)
    refine (ArtinGaloisProofs.CyclicTowerPrimeRefinement.one_mat ((U k).ρ g')).trans (congrArg (fun z : ℂ => z • (1 : LocalCorrespondence.Mat 1)) ?_)
    show ((cval (U k) g' : ℂˣ) : ℂ) = _
    refine congrArg Units.val ?_
    have e1 : (img hj g').1 = (img hi0 g).1 := ArtinGaloisProofs.e_loc3.img_uniq (img_spec hj g') fun z => by
      have h := congrArg e.b (img_spec hi0 g z)
      exact ((e.b.apply_symm_apply _).symm.trans h).trans ((him _).trans (congrArg g'.1.1 (e.b.apply_symm_apply _)))
    have e2 : θC (img hj g') = θA (img hi0 g) := congrArg θ (Subtype.ext e1)
    have e3 : cval (U k) g' = d g' * θC (img hj g') := by
      show _ = cval (U k) g' * (θC (img hj g'))⁻¹ * θC (img hj g')
      rw [inv_mul_cancel_right]
    refine e3.trans (congrArg₂ (fun a b : ℂˣ => a * b) ((hd g').trans ?_) e2)
    show d Φ ^ (-deg g') = s ^ (-deg g)
    rw [← hss, ← _root_.zpow_mul]
    refine congrArg (fun m : ℤ => s ^ m) ?_
    have hlin := ArtinGaloisProofs.QuadraticDescentOffP.deg_lin hI.llc e hΦ hw0 g' g him
    refine Eq.trans ?_ (congrArg (fun m : ℤ => -m) hlin).symm
    show -c * -deg g' = -_
    rw [← hc0d]
    ring
  intro ar ε r hL V hV
  obtain ⟨U, hU, -⟩ := hT ar ε r hL V hV
  exact ⟨U, hU⟩

theorem baseChange_refl₂ {φ : RamanujanSelberg.G K' n → ℂ} (h : IsAlmostSphericalCuspForm φ) : IsCuspidalBaseChange₃ φ φ :=
  baseChange_of_eventually_satake_pow le_rfl h h (Filter.Eventually.of_forall fun w a ha => by
    rw [(placeUnder_refl_and_residueDegree_refl w).1] at ha
    rw [(placeUnder_refl_and_residueDegree_refl w).2]
    simpa using ha)

theorem descend (hI : AutomorphicInputs) [IsTotallyComplex K] (hn : 0 < n) (hf : 0 < f) (hc : ArtinGalois.Data.CycExt f K K') {w' : RamanujanSelberg.Pl K'}
    (hin : ∀ P, Lies P (pu hc.1 w') → ∀ s ∈ Gal K, ∃ s' ∈ Ine P ⊓ Gal K, s'⁻¹ * s ∈ Gal K')
    {φ' : RamanujanSelberg.G K' n → ℂ} (hφ' : IsAlmostSphericalCuspForm φ') (hu : ∃ a, SatAt w' φ' a) (φ : RamanujanSelberg.G K n → ℂ) {C : Fld} (ht : PrimeDegreeTower K C) :
    ∀ [NumberField C], ∀ (hC : C ≤ K') (φC : RamanujanSelberg.G C n → ℂ), IsCuspidalBaseChange₃ φ φC → Q w' φ' C hC φC →
      Q w' φ' K (ht.le.trans hC) φ := by
  induction ht with
  | refl =>
    intro _ hC φC hb hQ
    obtain ⟨c1, c2⟩ := cu_and_cu_of_baseChange hb
    refine ⟨fun ar ε r hL V hV => hQ.1 ar ε r hL V (localParameter_of_sameSatakeAE (sameSatakeAE_of_baseChange hb) c2.2 hV),
      t3_trans hI.smo hn le_rfl hC c2 (t3_refl hI.smo hn hb) hQ.2⟩
  | @tail A C hA hs ih =>
    intro _ hC φC hb hQ
    haveI := numberField_of hA.fd
    obtain ⟨l, hl, hcl⟩ := hs
    haveI := isTotallyComplex_of_le₉ hA.le
    obtain ⟨φ1, hb1, hb2⟩ := exists_baseChange_factorization hI.iso hI.js hl hA hcl hn hb
    exact ih (hcl.1.trans hC) φ1 hb1 (step hI hn hf hc hin hφ' hu hA.le hC hl hcl hb2 hQ)

theorem tw_pow {p : ℕ} (hp : p.Prime) {K0 : Fld} [NumberField K0] : ∀ (k : ℕ) {A C : Fld}, PrimeDegreeTower K0 A →
    ArtinGalois.Data.CycExt (p ^ k) A C → PrimeDegreeTower K0 C
  | 0, A, C, ht, hc => by
    haveI := hc.2.1
    have h2 := hc.2.2.1
    rw [pow_zero, one_mul] at h2
    rwa [← IntermediateField.eq_of_le_of_finrank_eq hc.1 h2.symm]
  | k + 1, A, C, ht, hc => by
    haveI := numberField_of ht.fd
    rw [pow_succ'] at hc
    obtain ⟨A1, h1, h2⟩ := cyc_split hp.pos (pow_pos hp.pos k) hc
    exact tw_pow hp k (ht.tail ⟨p, hp, h1⟩) h2

end ArtinGaloisProofs.TotallyRamifiedTowerDescent
