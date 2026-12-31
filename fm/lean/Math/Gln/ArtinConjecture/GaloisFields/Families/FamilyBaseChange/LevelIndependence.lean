import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyLevelIndependence
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000
variable {B : Base} {D : Datum B} {c : Coef B}
variable {nn : Ideal (𝓞 D.F)} {hnn : nn ≠ ⊥}

def chL (χ : Arith D) : Arith (D.lv nn hnn) where
  μ := χ.μ
  δ := χ.δ
  cμ := χ.cμ
  cδ := χ.cδ
  fδ := χ.fδ
  χ := χ.χ
  fχ := χ.fχ
  m := χ.m
  m0 := χ.m0
  eq := χ.eq

theorem isForm (_hle : nn ≤ D.nn) (hU : ∀ w, Ucg (D := D.lv nn hnn) w ⊆ Ucg (D := D) w) {n : ℕ} {χ : Arith D}
    {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsForm n χ φ) : IsForm n (chL (nn := nn) (hnn := hnn) χ) φ := by
  obtain ⟨h1, h2, h3, h4, ⟨ψ, hψ, hψ0, h5⟩, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, ⟨ψ, hψ, hψ0, fun w hw k hk => h5 w hw k (hU w hk)⟩, h6, h7⟩

theorem levelSubgroup_le (hle : nn ≤ D.nn) (w : RamanujanSelberg.Pl D.K) : Ucg (D := D.lv nn hnn) w ⊆ Ucg (D := D) w := by
  rintro k ⟨h1, h2, h3⟩
  exact ⟨h1, h2, fun i j => (h3 i j).imp fun x hx => ⟨hle hx.1, hx.2⟩⟩

theorem limOf (hle : nn ≤ D.nn) {χ : Arith D} {y : bT D c →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ}
    (h : LimOf χ y Fs) : LimOf (D := D.lv nn hnn) (c := c) (chL χ) y Fs := by
  obtain ⟨f, hf, hl⟩ := h
  exact ⟨f, hf.mono fun n hn => ⟨isForm hle (levelSubgroup_le hle) hn.1, hn.2⟩, hl⟩

theorem eigensystem_unique_of_isForm [CanP] (hS : WeightRingProperties) {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hφ : IsForm n χ φ)
    {f g : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (hf : EvF n χ φ f) (hg : EvF n χ φ g) : f = g := by
  have hs := (((hS B D c).2.2.1 χ).2 n hφ.2.1).1.unique hf.1 hg.1
  have hT : ∀ j : PlaceOutsideLevel D n × Fin D.N, f (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl j))) =
      g (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl j))) := by
    rintro ⟨w, j⟩
    obtain ⟨_, ψ, h1, h2, a, ha⟩ := hφ.2.2.2.1 w.1 w.2
    have hTe : T D c n w (j.val + 1) = AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j))) := by
      rw [T, dif_pos ⟨Nat.succ_pos _, j.2⟩]
      congr
    rw [← hTe, hf.2 w _ a (Nat.succ_pos _) j.2 ⟨ψ, h1, h2, ha⟩, hg.2 w _ a (Nat.succ_pos _) j.2 ⟨ψ, h1, h2, ha⟩]
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun s => ?_) fun x => ?_)
  · exact RingHom.congr_fun hs s
  · rcases x with j | w
    · exact hT j
    · have h1 : AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) = 1 := by
        rw [AbstractLevelHeckeAlgebra.mk, AbstractLevelHeckeAlgebra.mk]
        refine (map_mul _ _ _).symm.trans ((Ideal.Quotient.eq.2 ?_).trans (map_one _))
        exact Ideal.subset_span ⟨w, rfl⟩
      have hfa := congrArg f h1
      have hga := congrArg g h1
      rw [map_mul, map_one] at hfa hga
      rw [← hT] at hga
      exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hfa) (hfa.trans hga.symm)

theorem lim_unique [CanP] (hS : WeightRingProperties) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {y y' : bT D c →+* Ql B.p}
    (h : LimOf χ y fun _ => φ) (h' : LimOf χ y' fun _ => φ) : y = y' := by
  obtain ⟨f, hf, hl⟩ := h
  obtain ⟨g, hg, hl'⟩ := h'
  refine RingHom.ext fun t => tendsto_nhds_unique (hl t) ((hl' t).congr' ?_)
  filter_upwards [hf, hg] with n hn hn'
  rw [eigensystem_unique_of_isForm hS hn.1 hn.2 hn'.2]

theorem arith_ext [CanP] (hS : WeightRingProperties) (χ χ' : Arith D) (h1 : χ.μ = χ'.μ) (h2 : χ.δ = χ'.δ) : χ = χ' :=
  (hS B D ⟨⊥, inferInstance⟩).2.2.2.2.1 χ χ' h1 h2

theorem ker_eq {R A A' : Type} [CommRing R] [CommRing A] [CommRing A'] [IsDomain A'] [Algebra R A] [Algebra R A']
    [Module.Finite R A'] (f : A' →+* A) (h : ∀ r, f (algebraMap R A' r) = algebraMap R A r)
    (hi : Function.Injective (algebraMap R A)) : Function.Injective f := by
  have : Nontrivial R := (algebraMap R A').domain_nontrivial
  have : Algebra.IsIntegral R A' := Algebra.IsIntegral.of_finite R A'
  refine (RingHom.injective_iff_ker_eq_bot f).2 (Ideal.eq_bot_of_comap_eq_bot (R := R) ?_)
  refine (eq_bot_iff).2 fun r hr => ?_
  rw [Ideal.mem_comap, RingHom.mem_ker, h] at hr
  exact Ideal.mem_bot.2 (hi (hr.trans (map_zero _).symm))

theorem exists' [CanP] (hFk : FamilyThroughAnchorTheorems) {H' : Type} (C' : Cx (D.lv nn hnn) c H') (hle : nn ≤ D.nn)
    (hOK : (D.lv nn hnn).SatisfiesStandingConditions) (hC' : Canon C'.loci) (hH' : C'.FamilyComplexHypotheses) {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    (𝓕 : FamilyThroughAnchor 𝔊 φ0) (hO : ContainsEigenvalues c 𝓕.χ0 φ0) :
    ∃ 𝓕' : FamilyThroughAnchor C'.loci φ0, 𝓕'.χ0 = chL 𝓕.χ0 := by
  obtain ⟨hinv, hold, hfin, hδ, hna, htor⟩ := 𝓕.anc
  exact (hFk B (D.lv nn hnn) c H' C' hC' hH').1 (chL 𝓕.χ0) φ0 hOK 𝓕.ok.2
    ⟨hinv, ⟨isForm hle (levelSubgroup_le hle) hold.1, hold.2.mono fun n hn => isForm hle (levelSubgroup_le hle) hn⟩, hfin, hδ, hna, htor⟩
    hO 𝓕.ico

theorem point_eq [CanP] (hS : WeightRingProperties) (hle : nn ≤ D.nn) {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    (𝓕 : FamilyThroughAnchor 𝔊 φ0) {𝔊' : Loci (D.lv nn hnn) c} (𝓕' : FamilyThroughAnchor 𝔊' φ0) (hμ : ∀ g : WeightGroup D, 𝓕'.χ0.μ g = 𝓕.χ0.μ g)
    (t : bT D c) : 𝓕'.x0 (𝓕'.π t) = 𝓕.x0 (𝓕.π t) := by
  have hδ : 𝓕.χ0.δ = 1 := 𝓕.anc.2.2.2.1
  have hχ : 𝓕'.χ0 = chL 𝓕.χ0 :=
    arith_ext hS _ _ (MonoidHom.ext hμ) (𝓕'.anc.2.2.2.1.trans hδ.symm)
  have hl0 : LimOf (D := D.lv nn hnn) (c := c) (chL 𝓕.χ0) (𝓕.x0.comp 𝓕.π) fun _ => φ0 := limOf hle 𝓕.hx0.1.2
  have hl1 := 𝓕'.hx0.1.2
  rw [hχ] at hl1
  exact (RingHom.congr_fun (lim_unique (D := D.lv nn hnn) hS hl0 hl1) t).symm

theorem dense [CanP] (hRec : ApiRec) (hle : nn ≤ D.nn) {H : Type} (C : Cx D c H) {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    (𝓕 : FamilyThroughAnchor C.loci φ0) (h21 : IsFamilyThroughForm C 𝓕.χ0 φ0 𝓕.toCmp) {𝔊' : Loci (D.lv nn hnn) c} (𝓕' : FamilyThroughAnchor 𝔊' φ0)
    (r : 𝓕.A) (hr : r ≠ 0) :
    ∃ (L : Type) (_ : Field L) (y : 𝓕.A →+* L), y r ≠ 0 ∧ 𝔊'.occ L (y.comp 𝓕.π) := by
  obtain ⟨-, -, -, -, x1, -, -, hden, hApx, -⟩ := h21
  by_contra hcon
  apply hr
  rw [← Ideal.mem_bot, ← hden, Ideal.mem_sInf]
  rintro _ ⟨χ, x, hx, rfl⟩
  by_contra hxr
  obtain ⟨⟨Fs, hFs⟩, -⟩ := hApx χ x hx
  exact hcon ⟨Ql B.p, inferInstance, x, hxr, (hRec B (D.lv nn hnn) c 𝔊' φ0 𝓕').1 (chL χ) _ Fs hx.2.1 (limOf hle hFs.1)⟩

theorem family_structureMap_compat_level [CanP] {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (s : bS (D.lv nn hnn) c)
    (x : WeightDiamondIwasawaAlgebra (D.lv nn hnn) c) (h : IsLimS (D.lv nn hnn) c s x) :
    (𝓕.π : bT (D.lv nn hnn) c →+* 𝓕.A) (levelwiseAlgebraMap (D.lv nn hnn) c s) = algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A x := 𝓕.compat s x h

theorem core [CanP] (hS : WeightRingProperties) (hRec : ApiRec) {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    (𝓕 : FamilyThroughAnchor 𝔊 φ0) (R : Type) [CommRing R] [IsDomain R] (π : bT D c →+* R) (σ : WeightDiamondIwasawaAlgebra D c →+* R)
    (hc : ∀ s x, IsLimS D c s x → π (levelwiseAlgebraMap D c s) = σ x) (hσ : Function.Injective σ)
    (hd : ∀ r : R, r ≠ 0 → ∃ (L : Type) (_ : Field L) (y : R →+* L), y r ≠ 0 ∧ 𝔊.occ L (y.comp π))
    (x0 : R →+* Ql B.p) (hy : 𝓕.x0.comp 𝓕.π = x0.comp π) (hgood : 𝔊.good (Ql B.p) (𝓕.x0.comp 𝓕.π))
    (t : bT D c) : 𝓕.π t = 0 ↔ π t = 0 := by
  rw [hy] at hgood
  obtain ⟨⟨f, hf⟩, -⟩ := (hRec B D c 𝔊 φ0 𝓕).2 R π σ hc hd ⟨Ql B.p, inferInstance, x0, hgood, fun a ha => by
    rw [RingHom.mem_ker] at ha ⊢
    rw [← hy, RingHom.comp_apply, ha, map_zero]⟩
  have hfa : ∀ s : WeightDiamondIwasawaAlgebra D c, f (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A s) = σ s := by
    intro s
    obtain ⟨l, hls, hl⟩ := (hS B D c).2.1
    obtain ⟨s0, rfl⟩ := hls s
    rw [← 𝓕.compat s0 (l s0) ((hl _ _).2 rfl)]
    exact (RingHom.congr_fun hf _).trans (hc s0 (l s0) ((hl _ _).2 rfl))
  have := 𝓕.fin
  let alg : Algebra (WeightDiamondIwasawaAlgebra D c) R := σ.toAlgebra
  have hinj : Function.Injective f := @ker_eq (WeightDiamondIwasawaAlgebra D c) R 𝓕.A _ _ _ _ alg _ _ f hfa hσ
  have ht : f (𝓕.π t) = π t := RingHom.congr_fun hf t
  exact ⟨fun h => by rw [← ht, h, map_zero], fun h => hinj (ht.trans (h.trans (map_zero f).symm))⟩

theorem ker_iff [CanP] (hS : WeightRingProperties) (hRec : ApiRec) (hle : nn ≤ D.nn) {H : Type} (C : Cx D c H) {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    (𝓕 : FamilyThroughAnchor C.loci φ0) (h21 : IsFamilyThroughForm C 𝓕.χ0 φ0 𝓕.toCmp) {𝔊' : Loci (D.lv nn hnn) c} (𝓕' : FamilyThroughAnchor 𝔊' φ0)
    (hμ : ∀ g : WeightGroup D, 𝓕'.χ0.μ g = 𝓕.χ0.μ g) (hgood' : 𝔊'.good (Ql B.p) (𝓕'.x0.comp 𝓕'.π)) (t : bT D c) :
    𝓕'.π t = 0 ↔ 𝓕.π t = 0 :=
  core hS hRec 𝓕' 𝓕.A 𝓕.π (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A) (family_structureMap_compat_level 𝓕) 𝓕.inj
    (fun r hr => dense hRec hle C 𝓕 h21 𝓕' r hr) 𝓕.x0 (RingHom.ext (point_eq hS hle 𝓕 𝓕' hμ)) hgood' t

theorem main [CanP] (hUp : Up) (hS : WeightRingProperties) (hFk : FamilyThroughAnchorTheorems) (hRec : ApiRec) : FamilyLevelIndependence := by
  intro B D c 𝔊 φ0 𝓕 nn hnn hle hOK 𝔊' hC'
  obtain ⟨H', C', rfl, hH', -⟩ := hUp.spec B (D.lv nn hnn) c 𝔊' hOK hC'
  obtain ⟨H, C, rfl, hH, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  have hP := (hFk B D c H C 𝓕.can hH).2 φ0 𝓕
  refine ⟨?_, fun 𝓕' hμ t => ?_⟩
  · obtain ⟨𝓕', h'⟩ := exists' hFk C' hle hOK hC' hH' 𝓕 hP.2.2.2.1
    exact ⟨𝓕', fun g => by rw [h']; rfl⟩
  · exact ker_iff hS hRec hle C 𝓕 hP.1 𝓕' hμ ((hFk B (D.lv nn hnn) c H' C' hC' hH').2 φ0 𝓕').2.2.2.2.1 t

end ArtinGaloisProofs.FamilyLevelIndependence

theorem ArtinGalois.Fam.levelIndependenceImplication_holds : ArtinGalois.Fam.LevelIndependenceImplication := fun hUp hS hFk hRec => ArtinGaloisProofs.FamilyLevelIndependence.main hUp hS hFk hRec
