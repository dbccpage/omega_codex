import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter NumberField
noncomputable section
namespace ArtinGaloisProofs.rk_l1
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Lies Off FamilyThroughAnchor CanP)

theorem finite_over (F : DworkFamily.St.Fld) [NumberField F] {l : ℕ} (hl : l ≠ 0) :
    {s : RamanujanSelberg.Pl F | (l : 𝓞 F) ∈ s.asIdeal}.Finite := by
  have h : Ideal.span {(l : 𝓞 F)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 hl
  refine (Ideal.finite_factors h).subset fun s hs => ?_
  exact Ideal.dvd_span_singleton.2 hs

theorem notMem_SR_of_tame [CanP] {B : Base} {D : Datum B} (h0 : D.S0p) {w : Place B.p} (hw : Tame w) : w ∉ FamilyThroughAnchor.SR D := by
  rintro ⟨g, v, -, rfl, ⟨s, hs, hv⟩ | ⟨i, hv⟩⟩
  · refine hw.2 (Place.smul_mem_pPlaces.2 ?_)
    show (Place.ofSeq B.p v).char = _
    rw [Place.char_ofSeq]
    refine Germ.coe_eq.2 (Eventually.of_forall fun n => ?_)
    have hm : (B.p : 𝓞 D.F) ∈ s.asIdeal := (h0 s).1 hs
    rw [← (hv n).2, Ideal.mem_comap, map_natCast] at hm
    exact QPlace.char_eq_of_mem Fact.out hm
  · obtain ⟨l, hl⟩ := hw.1
    rw [Place.char_smul, Place.char_ofSeq] at hl
    have hc : ∀ᶠ n in NatHyperfilter, (v n).char = l := Germ.coe_eq.1 hl
    obtain ⟨n0, hn0⟩ := hc.exists
    have hl0 : l ≠ 0 := hn0 ▸ (v n0).char_prime.ne_zero
    have hfin : {n | (l : 𝓞 D.F) ∈ (D.q i n).asIdeal}.Finite :=
      (finite_over D.F hl0).preimage fun a _ b _ h =>
        congrArg Prod.snd (D.hq (a₁ := (i, a)) (a₂ := (i, b)) h)
    have hnot : ∀ᶠ n in NatHyperfilter, ¬ (l : 𝓞 D.F) ∈ (D.q i n).asIdeal :=
      Filter.hyperfilter_le_cofinite hfin.compl_mem_cofinite
    obtain ⟨n, ⟨h1, h2⟩, h3⟩ := ((hc.and hv).and hnot).exists
    apply h3
    rw [← h2.2, Ideal.mem_comap, map_natCast, ← h1]
    exact (v n).char_mem

theorem eq_of_powRoots {R : Type} [CommRing R] [IsDomain R] {N : ℕ} {P Q : R[X]}
    (h : ArtinGalois.Fam.PowRoots N 1 P Q) : Q = P := by
  obtain ⟨α, h1, h2⟩ := h (AlgebraicClosure (FractionRing R))
    ((algebraMap (FractionRing R) _).comp (algebraMap R (FractionRing R)))
  refine Polynomial.map_injective _ ?_ (h2.trans (Eq.trans ?_ h1.symm))
  · exact (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).injective.comp
      (IsFractionRing.injective R (FractionRing R))
  · simp

theorem isLocalHom_baseChange {p : ℕ} [Fact p.Prime] {D D' : Setting p} {k : PadicCoefficientRing₂ p} {m m' : ℕ} {X' : Fam D' k m'} {X : Fam D k m}
    {s : WeightAlgebra k m' →ₐ[k.O] WeightAlgebra k m} (β : HeckeBaseChangeHom₃ X' X s) : IsLocalHom β.b := by
  refine ⟨fun a ha => X'.loc.map_nonunit a (β.locW.map_nonunit _ ?_)⟩
  rw [β.hW]
  exact ha.map _

variable [CanP] {B : Base} {Δ : FamilySystemData B} {D₀ : Datum B} {𝓦 : FamilySystem B.p}

def pt (hW : IsPadicFamilySystem Δ D₀ 𝓦) (i : 𝓦.I) (k : 𝓦.Kf) : Pt Δ where
  D := hW.D i
  A := hW.A i
  gr := hW.gr i
  c := hW.c k
  𝔊 := hW.𝔊 i k
  φ := hW.φ i
  seed := hW.seed i _ (hW.big k)
  𝓕 := hW.𝓕 i k
  a := hW.a i k
  S := 𝓦.D i
  fits := hW.fits i
  k := 𝓦.cf k
  hk := hW.hk k
  m := 𝓦.m i
  bas := hW.bas i
  e := hW.e i k
  he := hW.he i k
  X := 𝓦.Y i k
  l := hW.l₀ i k

theorem law_lev (hW : IsPadicFamilySystem Δ D₀ 𝓦) : FamilySystemLaws.lev 𝓦 := fun i k => Set.eq_empty_of_forall_notMem fun w hw =>
  notMem_SR_of_tame (hW.seed i _ (hW.big k)).2.1 (((hW.l₀ i k).lev w).1 hw).1 (((hW.l₀ i k).lev w).1 hw).2

theorem law_r01 (hR : Recip Δ) (hW : IsPadicFamilySystem Δ D₀ 𝓦) : FamilySystemLaws.r01 𝓦 := fun i k => by
  obtain ⟨ρ, hρ, -⟩ := hR.ex (pt hW i k)
  have h : 𝓦.ρ i k = ρ := hρ.uniq _ (hW.rho i k)
  rw [h]
  exact hρ

theorem law_ext (hE : K_ext) (hW : IsPadicFamilySystem Δ D₀ 𝓦) : FamilySystemLaws.ext 𝓦 := fun {i' i} h =>
  hE B Δ (hW.D i) (hW.D i') (hW.A i) (hW.A i') (𝓦.D i) (𝓦.D i') (hW.gr i) (hW.gr i') (hW.L h).hF (hW.fits i) (hW.fits i')

theorem law_baseChange (hW : IsPadicFamilySystem Δ D₀ 𝓦) : FamilySystemLaws.bc 𝓦 := fun {i' i} h k => by
  rw [hW.isBC]
  obtain ⟨u, hu⟩ := hW.levelFamilyMap_seed i k
  rw [hu]
  exact ⟨hW.bcW h k, (hW.bc h k).2.2.2⟩

theorem law_rho (hR : Recip Δ) (hE : K_ext) (hW : IsPadicFamilySystem Δ D₀ 𝓦) : FamilySystemLaws.rho 𝓦 := fun {i' i} h k g' g hg => by
  have hloc : IsLocalHom (((hW.l₀ i k).eT.toRingHom.comp (𝓦.bc h k).b).comp (hW.l₀ i' k).eT.symm.toRingHom) := by
    refine ⟨fun a ha => ?_⟩
    have h1 : IsUnit ((𝓦.bc h k).b ((hW.l₀ i' k).eT.symm a)) := (isUnit_map_iff (hW.l₀ i k).eT _).1 ha
    exact (isUnit_map_iff (hW.l₀ i' k).eT.symm _).1 ((isLocalHom_baseChange (𝓦.bc h k)).map_nonunit _ h1)
  have := hR.bc (pt hW i k) (pt hW i' k) _ (law_ext hE hW h) hloc
    (fun w' w ho' ho hd => eq_of_powRoots ((hW.bc h k).1.2 w' w 1 ho' ho hd))
    (𝓦.ρ i k) (𝓦.ρ i' k) (hW.rho i k) (hW.rho i' k) g' g hg
  refine Polynomial.map_injective (hW.l₀ i k).eT.toRingHom (hW.l₀ i k).eT.injective ?_
  refine Eq.trans ?_ this
  rw [Polynomial.map_map]
  congr 1
  ext x
  exact (congrArg (fun y => (hW.l₀ i k).eT ((𝓦.bc h k).b y)) ((hW.l₀ i' k).eT.symm_apply_apply x)).symm

end ArtinGaloisProofs.rk_l1

theorem ArtinGalois.ReciprocityTheoremAssembly.n_K_l1_holds : ArtinGalois.ReciprocityTheoremAssembly.N_K_l1 := by
  intro _ hF hS hE hC hB B Δ hR D₀ 𝓦 hW
  exact ⟨ArtinGaloisProofs.rk_l1.law_lev hW, ArtinGaloisProofs.rk_l1.law_r01 hR hW, ArtinGaloisProofs.rk_l1.law_ext hE hW, ArtinGaloisProofs.rk_l1.law_baseChange hW,
    ArtinGaloisProofs.rk_l1.law_rho hR hE hW⟩
