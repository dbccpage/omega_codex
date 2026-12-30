import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.Main
namespace ArtinSoluble.L.Multivectors.Germ
open ArtinGalois.Fam ArtinGaloisProofs.F9_germ Iwasawa Filter
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000
variable {B : ArtinGalois.Fam.Base} {D : Datum B} {c : Coef B} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}

theorem exists_lift_eval_eq_quotientFamily [PComplete B.p c.O] [IsFiniteZpModule B.p (WeightGroup D)] (e : DatumChange D) (n) (t : AbstractLevelHeckeAlgebra D c n) :
    ∃ s, ∀ (χ : Arith D) φ f, χ.μ = 1 → EvF n χ φ f → f (iT e c n s) = f t := by
  let I := {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p // ∃ (χ : Arith D) (φ : _), χ.μ = 1 ∧ EvF n χ φ f}
  let F := RingHom.pi fun f : I => f.1
  let R := (F.comp (iT e c n)).range.comap F
  suffices t ∈ R from this.imp fun s h χ φ f a b => congrFun h ⟨f, χ, φ, a, b⟩
  obtain ⟨P, rfl⟩ : ∃ P, AbstractLevelHeckeAlgebra.mk D c P = t := Ideal.Quotient.mk_surjective t
  induction P using MvPolynomial.induction_on with
  | add _ _ a b => exact R.add_mem a b
  | mul_X _ i a => exact R.mul_mem (y := AbstractLevelHeckeAlgebra.mk D c (.X i)) a ⟨AbstractLevelHeckeAlgebra.mk (d2 D e) c (.X i), congrArg F (MvPolynomial.eval₂Hom_X' _ _ _)⟩
  | C s =>
    let R' := R.comap (algebraMap (LevelWeightDiamondAlgebra D c n) _)
    refine MonoidAlgebra.induction_on (motive := fun s : LevelWeightDiamondAlgebra D c n => s ∈ R') s (fun d => ?_) (fun _ _ => R'.add_mem) fun r (s : LevelWeightDiamondAlgebra D c n) h => ?_
    · exact ⟨algebraMap _ _ (LevelWeightDiamondAlgebra.of (d2 D e) c d), congrArg F (by rw [iT_algebraMap, iS_of]; rfl)⟩
    refine Set.mem_of_eq_of_mem (s := (R' : Set (LevelWeightDiamondAlgebra D c n))) (Algebra.smul_def r s) (R'.mul_mem ⟨algebraMap (LevelWeightDiamondAlgebra (d2 D e) c n) _
      (algebraMap (WeightIwasawaAlgebra (d2 D e) c) _ (algebraMap c.O _ (aug c.O _ r))), funext fun ⟨f, χ, φ, μ, k⟩ => ?_⟩ h)
    have z : RingHom.ker (aug c.O (WeightGroup D)) ≤ RingHom.ker ((f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) _)).comp (algebraMap (WeightIwasawaAlgebra D c) _)) :=
      ker_aug.trans_le (augIdeal_le.2 fun g _ => (RingHom.sub_mem_ker_iff _).2 ((k.1.1.2.1 g).trans (by simp [μ])))
    have := (RingHom.sub_mem_ker_iff _).1 (@z (algebraMap c.O _ (aug c.O _ r) - r) (by simp))
    refine Eq.trans (congrArg f ((iT_algebraMap e c n _).trans (congrArg (algebraMap (LevelWeightDiamondAlgebra D c n) _) ?_))) this
    exact (MonoidAlgebra.mapRingHom_single (iwasawaPushforward e c) 1 _).trans (congrArg (MonoidAlgebra.single 1) (AlgHom.commutes _ _))

variable [CanP] (hU : Up) (hI : AutomorphicInputs) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hd : FinOrderCharsZariskiDense) (hF : FamilyThroughAnchorTheorems) (hR : ApiRec) {𝔊 : Loci D c} (𝓕 : FamilyThroughAnchor 𝔊 φ0)

include hU hF in
theorem exists_good : ∃ a, 𝓕.x0 a ≠ 0 ∧ ∀ x : 𝓕.A →+* Ql B.p, x a ≠ 0 → 𝔊.good _ (x.comp 𝓕.π) := by
  obtain ⟨H, C, rfl, h, -⟩ := hU.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨⟨-, -, -, -, _, -, ⟨J, -, -, hJ, -⟩, -⟩, -, -, -, good, -⟩ := (hF B D c H C 𝓕.can h).2 φ0 𝓕
  obtain ⟨a, m, n⟩ := (hJ _ 𝓕.x0).1 good
  exact ⟨a, n, fun x n => (hJ _ x).2 ⟨a, m, n⟩⟩

include hU hF in
theorem exists_approximants_and_eventually_spherical_toral {χ : Arith D} {x : 𝓕.A →+* Ql B.p} (cl : 𝔊.good _ (x.comp 𝓕.π) ∧ IsOfFinOrder χ.μ ∧ EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) _))) :
    (∃ Fs, 𝓕.IsApproximantSequence χ x Fs) ∧ ∀ Fs, 𝓕.IsApproximantSequence χ x Fs → ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ArtinGalois.Aut.Sph (Fs n) ∧ ∀ v, Toral v (Fs n) := by
  obtain ⟨H, C, rfl, h, -⟩ := hU.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨⟨-, -, -, -, _, -, -, -, a, b⟩, -⟩ := (hF B D c H C 𝓕.can h).2 φ0 𝓕
  exact ⟨(a χ x cl).1, fun Fs h => (h.2.and (b χ x Fs cl h)).mono fun _ h => ⟨h.1.1, h.2.2.2⟩⟩

include hU hO hS hd hF

theorem germ_dense {g : 𝓕.A →+* Germ D c} (hg : ToGerm 𝓕.x0 g) (r : g.range) (hr : r ≠ 0) : ∃ (y : g.range →+* Ql B.p) (χ : Arith D) (Fs : _),
    y r ≠ 0 ∧ χ.μ = 1 ∧ LimOf χ ((y.comp g.rangeRestrict).comp 𝓕.π) Fs ∧ ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ArtinGalois.Aut.Sph (Fs n) ∧ ∀ v, Toral v (Fs n) := by
  have := coefficientRing_padicComplete hO c
  have := zW hS D c
  obtain ⟨a, n, good⟩ := exists_good hU hF 𝓕
  have hsig := RingHom.congr_fun (toGerm_sig hg)
  let ps := (push c.O (ContinuousMonoidHom.snd (WeightGroup D) (Dg D))).toRingHom
  let ι := g.rangeRestrict.comp ((algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A).comp (push c.O (ContinuousMonoidHom.inr (WeightGroup D) (Dg D))).toRingHom)
  let _ := ι.toAlgebra
  have hι (z) : (ι z : Germ D c) = iwasawaToGerm D c z := (hsig _).trans (congrArg (iwasawaToGerm D c) ((push_push ..).trans (push_id z)))
  have hps : ι.comp ps = g.rangeRestrict.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A) := RingHom.ext fun z => Subtype.ext ((hι _).trans (hsig z).symm)
  have int : Algebra.IsIntegral (Iwasawa c.O (Dg D)) g.range := ⟨RingHom.Finite.to_isIntegral <| .of_comp_finite (f := ps) (g := ι) <| by
    rw [hps]; exact .comp (.of_surjective _ g.rangeRestrict_surjective) (RingHom.finite_algebraMap.2 𝓕.fin)⟩
  have hr' : r * g.rangeRestrict a ≠ 0 := mul_ne_zero hr fun h => n (by rw [← hg.2.2.2 a, show g a = 0 from congrArg Subtype.val h]; rfl)
  obtain ⟨h, h0, dvd⟩ := (int.1 _).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hr')
  obtain ⟨χ, ev, μ, ne, hev⟩ := char_pt hO hS hd h0
  obtain ⟨y, rfl⟩ := ArtinGaloisProofs.F9_germ.extend (R := g.range) ev fun z (hz : ι z = 0) => by
    rw [iwasawaToGerm_injective (D := D) (a₁ := z) (a₂ := 0) (by rw [← hι, hz, map_zero]; rfl)]; exact zero_mem _
  have ne := ne_zero_of_dvd_ne_zero ne (map_dvd y dvd)
  rw [map_mul, mul_ne_zero_iff] at ne
  obtain ⟨⟨Fs, k⟩, s⟩ := exists_approximants_and_eventually_spherical_toral hU hF 𝓕 (χ := χ) ⟨good (y.comp g.rangeRestrict) ne.2, μ ▸ .one, by rw [RingHom.comp_assoc, ← hps]; exact hev⟩
  exact ⟨y, χ, Fs, ne.1, μ, k.1, s _ k⟩

variable (e : DatumChange D)

noncomputable def pG : (WeightGroup D × Dg D) →ₜ* (WeightGroup (d2 D e) × Dg (d2 D e)) := (ContinuousMonoidHom.inr _ _).comp (.snd _ _)

include hI hR in
theorem exists_onto (ho : 𝓕.χ0.IsOrigin) {𝔊2 : Loci (d2 D e) c} (𝓕2 : FamilyThroughAnchor 𝔊2 φ0) (ho2 : 𝓕2.χ0.IsOrigin) :
    ∃ q : 𝓕.A →+* 𝓕2.A, (∀ t, q (𝓕.π (iBT e c t)) = 𝓕2.π t) ∧ 𝓕2.x0.comp q = 𝓕.x0 ∧
      ∀ s, q (algebraMap (WeightDiamondIwasawaAlgebra D c) _ s) = algebraMap (WeightDiamondIwasawaAlgebra (d2 D e) c) _ (push c.O (pG e) s) := by
  have := coefficientRing_padicComplete hO c
  have := zW hS D c
  have := zW hS (d2 D e) c
  have := wg2 e
  obtain ⟨g, hg, -⟩ := existsUnique_toGerm₂ (data_of 𝓕 hU hO hS hF) ho
  have hsig := RingHom.congr_fun (toGerm_sig hg)
  have dense := germ_dense hU hO hS hd hF 𝓕 hg
  let φ := g.rangeRestrict.comp (𝓕.π.comp (iBT e c))
  let σ := g.rangeRestrict.comp ((algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A).comp (iR e c))
  have compat (s x) (hs : IsLimS (d2 D e) c s x) : φ (levelwiseAlgebraMap (d2 D e) c s) = σ x :=
    congrArg g.rangeRestrict ((congrArg 𝓕.π (heckeProductMap_levelwiseAlgebraMap e c s)).trans (𝓕.compat _ _ (isLimS_map_iR e c hs)))
  let y0 : g.range →+* Ql B.p := c.Ep.subtype.comp (MvPowerSeries.constantCoeff.comp g.range.subtype)
  have hy0 : y0.comp φ = 𝓕2.x0.comp 𝓕2.π := by
    refine ArtinGaloisProofs.FamilyInductionBase.isOldFormLimitPoint_unique hS (φ := φ0) (χ := 𝓕2.χ0) ⟨𝓕2.hx0.1.1, ?_⟩ 𝓕2.hx0.1
    rw [show y0.comp φ = (𝓕.x0.comp 𝓕.π).comp (iBT e c) from RingHom.ext fun t => hg.2.2.2 _]
    exact lim_d2 hI hS 𝓕.ok.1 ho.1 ho2.1 (ho2.2.trans ho.2.symm) (.of_forall fun _ => ⟨sph_anchor 𝓕.anc, 𝓕.anc.2.2.2.2.2⟩) 𝓕.hx0.1.2
  obtain ⟨occ, lift⟩ := hR B (d2 D e) c 𝔊2 φ0 𝓕2
  obtain ⟨⟨f, hf⟩, -⟩ := lift g.range φ σ compat (fun r hr => by
    obtain ⟨y, χ, Fs, n, μ, l, s⟩ := dense r hr
    obtain ⟨χ2, μ2, δ, -⟩ := (hS B (d2 D e) c).2.2.2.1 1 χ.δ .one χ.fδ
    exact ⟨_, _, y, n, occ χ2 _ Fs (μ2 ▸ .one) (lim_d2 hI hS 𝓕.ok.1 μ μ2 δ s l)⟩) ⟨_, _, y0, by
      rw [hy0]; exact ⟨(exists_good hU hF 𝓕2).elim fun _ h => h.2 _ h.1, fun t (h : _ = _) => by simp [h]⟩⟩
  have hf (t) : f (𝓕2.π t) = φ t := RingHom.congr_fun hf t
  have fS (z) : f (algebraMap (WeightDiamondIwasawaAlgebra (d2 D e) c) _ z) = σ z := by
    obtain ⟨l, sur, hl⟩ := (hS B (d2 D e) c).2.1
    obtain ⟨s, h⟩ := sur z
    rw [← 𝓕2.compat s _ ((hl _ _).2 h), hf, compat s _ ((hl _ _).2 h)]
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a z => by_contra fun n => by
    have := 𝓕2.fin
    obtain ⟨s, s0, b, k⟩ := (IsIntegral.of_finite (WeightDiamondIwasawaAlgebra (d2 D e) c) a).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero n)
    have k : σ s = 0 := by rw [← fS, k, map_mul, z, zero_mul]
    have k : push c.O (.snd _ _) s = 0 := (map_eq_zero_iff _ (iwasawaToGerm_injective (D := d2 D e))).1
      ((RingHom.congr_fun (germMap_comp_datumChange e) s).symm.trans ((hsig _).symm.trans (congrArg Subtype.val k)))
    refine s0 ?_
    rw [← push_id s, show ContinuousMonoidHom.id (WeightGroup (d2 D e) × Dg (d2 D e)) = .comp (.inr _ _) (.snd _ _) from
      ContinuousMonoidHom.ext fun _ => Prod.ext (Subsingleton.elim _ _) rfl, ← push_push, k, map_zero]
  have sur : Function.Surjective f := g.rangeRestrict_surjective.forall.2 <| 𝓕.surj.forall.2 fun t => by
    choose s hs using fun n => exists_lift_eval_eq_quotientFamily e n (t n)
    refine ⟨𝓕2.π s, (hf _).trans (sub_eq_zero.1 (by_contra fun n => ?_))⟩
    obtain ⟨y, χ, Fs, n, μ, ⟨f, k, l⟩, -⟩ := dense _ n
    rw [map_sub, sub_ne_zero] at n
    exact n (tendsto_nhds_unique ((l (iBT e c s)).congr' (k.mono fun n k => hs n χ _ _ μ k.2)) (l t))
  obtain ⟨q, hq⟩ : ∃ q : 𝓕.A →+* 𝓕2.A, ∀ a, f (q a) = g.rangeRestrict a :=
    ⟨(RingEquiv.ofBijective f ⟨inj, sur⟩).symm.toRingHom.comp g.rangeRestrict, fun _ => (RingEquiv.ofBijective f ⟨inj, sur⟩).apply_symm_apply _⟩
  refine ⟨q, fun t => inj ((hq _).trans (hf t).symm), RingHom.ext fun a => ?_, fun s => inj ?_⟩
  · obtain ⟨t, k⟩ := 𝓕2.surj (q a)
    have := RingHom.congr_fun hy0 t
    simp only [RingHom.comp_apply, ← hf, k, hq] at this
    exact this.symm.trans (hg.2.2.2 a)
  rw [hq, fS]
  refine Subtype.ext ((hsig _).trans (.trans (congrArg (iwasawaToGerm D c) ?_) (hsig _).symm))
  show push c.O _ s = push c.O _ (push c.O _ (push c.O _ s))
  rw [push_push, push_push]; rfl

end ArtinSoluble.L.Multivectors.Germ
