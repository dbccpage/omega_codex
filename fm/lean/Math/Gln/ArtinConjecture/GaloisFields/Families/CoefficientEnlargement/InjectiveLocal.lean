import Gln.ArtinConjecture.GaloisFields.Families.CoefficientEnlargement.EnlargedAxis
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_l4
open ArtinGalois.Fam (Base Datum Coef F0 Loci FamilyThroughAnchor Axis CanP WeightGroup Oof atv Seed)
open ArtinGalois.ReciprocityTheoremAssembly
open DworkFamily.St (Ql)

theorem isUnit_congr {R : Type} [Ring R] {S1 S2 : Subring R} (h : S1 = S2) (a : S1) (b : S2) (hab : (a : R) = b) :
    IsUnit a ↔ IsUnit b := by
  subst h
  rw [Subtype.ext hab]

theorem isCont_map {T T' G : Type} [CommRing T] [IsLocalRing T] [CommRing T'] [IsLocalRing T'] [TopologicalSpace G]
    (f : T →+* T') [IsLocalHom f] (h : G → T) (hc : ArtinSoluble.IsCont T h) : ArtinSoluble.IsCont T' fun g => f (h g) := by
  obtain ⟨N, ⟨s, hs⟩, hm, hcont⟩ := hc
  set N' : Submodule T' T' := Submodule.span T' (f '' (s : Set T))
  have hmap : ∀ y ∈ N, f y ∈ N' := by
    intro y hy
    rw [← hs] at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact N'.add_mem hx hy
    | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact N'.smul_mem (f a) hx
  have hJ : ∀ n, (Ring.jacobson T ^ n).map f ≤ Ring.jacobson T' ^ n := by
    intro n
    rw [Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ n
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro a ha
    exact fun hu => ha (isUnit_of_map_unit f a hu)
  refine ⟨N', ⟨s.image f, by simp [N', Finset.coe_image]⟩, fun t => hmap _ (hm t), fun n t => ?_⟩
  have key : ∀ z ∈ Ring.jacobson T ^ n • N, f z ∈ Ring.jacobson T' ^ n • N' := fun z hz =>
    Submodule.smul_induction_on hz (fun r hr y hy => by
        show f (r * y) ∈ _
        rw [map_mul]
        exact Submodule.smul_mem_smul (hJ n (Ideal.mem_map_of_mem f hr)) (hmap y hy))
      (fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
  filter_upwards [hcont n t] with t' ht'
  rw [← map_sub]
  exact key _ ht'

variable [CanP] {B : Base} {Δ : FamilySystemData B} {D₀ : Datum B} {𝓦 : FamilySystem B.p}

theorem map_incl_inj {m : ℕ} {O O' : Subring (Ql B.p)} (h : O ≤ O') :
    Function.Injective (MvPowerSeries.map (σ := Fin m) (Subring.inclusion h)) := by
  intro a b hab
  ext n
  have := congrArg (MvPowerSeries.coeff n) hab
  simp only [MvPowerSeries.coeff_map] at this
  exact congrArg Subtype.val (Subring.inclusion_injective h this)

theorem enl_injective (hW : IsPadicFamilySystem Δ D₀ 𝓦) (i : 𝓦.I) (k k' : 𝓦.Kf) (h : (𝓦.cf k).O ≤ (𝓦.cf k').O) :
    Function.Injective (𝓦.enl i h) := by
  obtain ⟨hdom, -, -, hfin, -⟩ := (𝓦.Y i k).cover
  obtain ⟨-, -, -, -, hinj'⟩ := (𝓦.Y i k').cover
  haveI := hdom
  haveI := hfin
  refine inj_of_finite (R := WeightAlgebra (𝓦.cf k) (𝓦.m i)) _ ?_
  have e : (𝓦.enl i h).comp (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i)) _) =
      (algebraMap (WeightAlgebra (𝓦.cf k') (𝓦.m i)) _).comp (MvPowerSeries.map (Subring.inclusion h)) :=
    RingHom.ext fun s => (hW.enl i k k' h).1 s
  rw [e]
  exact hinj'.comp (map_incl_inj h)

theorem unit_norm (hF : FIn) (hW : IsPadicFamilySystem Δ D₀ 𝓦) (k0 : 𝓦.Kf) (o : (𝓦.cf k0).O) :
    IsUnit o ↔ ‖(o : Ql B.p)‖ = 1 := by
  obtain ⟨⟨-, -, -, -, hu, -⟩, -⟩ := hF.coefficientRingProperties₂ B (hW.c k0)
  have ho : (o : Ql B.p) ∈ Oof B (hW.c k0).Ep := by rw [← hW.hk k0]; exact o.2
  rw [isUnit_congr (hW.hk k0) o ⟨o.1, ho⟩ rfl]
  exact hu ⟨o.1, ho⟩

theorem isLocalHom_enl (hF : FIn) (hco : K_coord) (hW : IsPadicFamilySystem Δ D₀ 𝓦) (het : FamilySystemLaws.et 𝓦) (i : 𝓦.I) (k k' : 𝓦.Kf)
    (h : (𝓦.cf k).O ≤ (𝓦.cf k').O) : IsLocalHom (𝓦.enl i h) := by
  have hax := ax_comp_enl_eq_map_comp_ax hF hco hW het i k k' h
  refine ⟨fun x hx => ?_⟩
  have h1 : IsUnit ((𝓦.ax i k').ax (𝓦.enl i h x)) := hx.map (𝓦.ax i k').ax
  have h2 : (𝓦.ax i k').ax (𝓦.enl i h x) = MvPowerSeries.map (Subring.inclusion h) ((𝓦.ax i k).ax x) :=
    RingHom.congr_fun hax x
  rw [h2] at h1
  have h3 := h1.map (MvPowerSeries.constantCoeff (σ := Fin (𝓦.D i).d) (R := (𝓦.cf k').O))
  rw [MvPowerSeries.constantCoeff_map] at h3
  set a : (𝓦.cf k).O := MvPowerSeries.constantCoeff ((𝓦.ax i k).ax x) with ha_def
  have h4 : ‖((Subring.inclusion h a : (𝓦.cf k').O) : Ql B.p)‖ = 1 := (unit_norm hF hW k' (Subring.inclusion h a)).1 h3
  have ha : IsUnit a := (unit_norm hF hW k a).2 h4
  have hax' : IsUnit ((𝓦.ax i k).ax x) := MvPowerSeries.isUnit_iff_constantCoeff.2 ha
  haveI := (𝓦.ax i k).loc
  exact isUnit_of_map_unit (𝓦.ax i k).ax x hax'

omit [CanP] in
theorem notMem_pR_of_tame {p : ℕ} [Fact p.Prime] (S : Setting p) {w : Place p} (hw : Tame w) : w ∉ S.pR := by
  rintro (h | h)
  · exact hw.2 h
  · exact (S.R_deep w h).1 hw.1

theorem map_enl_rho_poly (hF : FIn) (hco : K_coord) (hRec : Recip Δ) (hW : IsPadicFamilySystem Δ D₀ 𝓦) (het : FamilySystemLaws.et 𝓦) (i : 𝓦.I)
    (k k' : 𝓦.Kf) (h : (𝓦.cf k).O ≤ (𝓦.cf k').O) (g : (𝓦.D i).GK) :
    ((𝓦.ρ i k).poly g).map (𝓦.enl i h) = (𝓦.ρ i k').poly g := by
  let P : Pt Δ := ⟨hW.D i, hW.A i, hW.gr i, hW.c k', hW.𝔊 i k', hW.φ i, hW.seed i (hW.c k') (hW.big k'), hW.𝓕 i k',
    hW.a i k', 𝓦.D i, hW.fits i, 𝓦.cf k', hW.hk k', 𝓦.m i, hW.bas i, hW.e i k', hW.he i k', 𝓦.Y i k', hW.l₀ i k'⟩
  obtain ⟨ρ0, hR, -⟩ := hRec.ex P
  haveI := isLocalHom_enl hF hco hW het i k k' h
  haveI : IsLocalRing (𝓦.Y i k).T := (𝓦.Y i k).cover.2.2.1
  haveI : IsLocalRing (𝓦.Y i k').T := (𝓦.Y i k').cover.2.2.1
  have r := hW.rho i k
  have hmap : IsRho (𝓦.Y i k') ((𝓦.ρ i k).map (𝓦.enl i h)) := by
    refine ⟨fun n => ?_, fun g h' hh => ?_, fun g g' hg => ?_, fun w hg hd hR' g hf => ?_⟩
    · simp only [Det.map_poly, Polynomial.coeff_map]
      exact isCont_map _ _ (r.cont n)
    · simp only [Det.map_poly]; rw [r.lev g h' hh]
    · simp only [Det.map_poly]; rw [r.pol g g' hg]
    · simp only [Det.map_poly]
      rw [r.deep w hg hd hR' g hf]
      exact (hW.enl i k k' h).2.1 w (by rintro (h1 | h1); exacts [hg.1 h1, hR' h1])
  have e1 : (𝓦.ρ i k').poly g = ρ0.poly g := by rw [hR.uniq _ (hW.rho i k')]
  have e2 : ((𝓦.ρ i k).map (𝓦.enl i h)).poly g = ρ0.poly g := by rw [hR.uniq _ hmap]
  rw [e1, ← e2, Det.map_poly]

theorem law_enl_of_law_et (hF : FIn) (hco : K_coord) (hRec : Recip Δ) (hW : IsPadicFamilySystem Δ D₀ 𝓦) (het : FamilySystemLaws.et 𝓦) : FamilySystemLaws.enl 𝓦 := by
  intro i k k' h
  refine ⟨enl_injective hW i k k' h, (hW.enl i k k' h).1, fun w hw => (hW.enl i k k' h).2.1 w (notMem_pR_of_tame _ hw),
    map_enl_rho_poly hF hco hRec hW het i k k' h, fun t => ?_⟩
  exact RingHom.congr_fun (ax_comp_enl_eq_map_comp_ax hF hco hW het i k k' h) t

end ArtinGaloisProofs.rk_l4
