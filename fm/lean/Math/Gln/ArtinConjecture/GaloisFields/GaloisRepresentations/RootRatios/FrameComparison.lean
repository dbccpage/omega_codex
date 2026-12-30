import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.CoefficientExtension
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.style.haveILetI false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.r15_1
open ArtinGalois.ReciprocityTheoremAssembly ArtinGaloisProofs.FrameExistenceUniqueness

theorem hat_unique (hB : HatBasic) {S T : Type} [CommRing S] [CommRing T] [IsNoetherianRing S]
    [IsNoetherianRing T] {f : S →+* T} {𝔮 : Ideal S} [𝔮.IsPrime] {𝔭 : Ideal T} [𝔭.IsPrime]
    (h : 𝔭.comap f = 𝔮) {F G : Hat 𝔮 →+* Hat 𝔭} (hF : IsHatMap f 𝔮 𝔭 F) (hG : IsHatMap f 𝔮 𝔭 G) :
    F = G := by
  subst h
  exact ((hB T 𝔭).2.2.2.2.2 S f).unique hF hG

theorem pderiv_map {O O' : Type} [CommRing O] [CommRing O'] (ι : O →+* O') {m : ℕ} (i : Fin m)
    (s : MvPowerSeries (Fin m) O) :
    MvPowerSeries.map ι (CompatibilityTheory.MvPowerSeries.pderiv O i s) = CompatibilityTheory.MvPowerSeries.pderiv O' i (MvPowerSeries.map ι s) := by
  ext n
  simp [MvPowerSeries.coeff_pderiv]

theorem noeth {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsO p O] {m : ℕ} {T : Type} [CommRing T]
    [Algebra (MvPowerSeries (Fin m) O) T] (hT : Cover O m T) : IsNoetherianRing T := by
  have := hT.2.2.2.1
  exact Algebra.FiniteType.isNoetherianRing (MvPowerSeries (Fin m) O) T

variable {p : ℕ} [Fact p.Prime] {O O' : Type} [CommRing O] [IsO p O] [CommRing O'] [IsO p O']
  (ι : O →+* O') {m : ℕ} {T T' : Type} [CommRing T] [CommRing T'] [Algebra (MvPowerSeries (Fin m) O) T]
  [Algebra (MvPowerSeries (Fin m) O') T'] {P : Ideal T} [P.IsPrime] {P' : Ideal T'} [P'.IsPrime] (E : T →+* T')

theorem hat_facts (hE : CompletedLocalRingNormal) (hF : HatFinite) (hT : Cover O m T) (hT' : Cover O' m T') (hp : (p : T) ∈ P)
    (hEi : Function.Injective E) (hEs : ∀ s, E (algebraMap (MvPowerSeries (Fin m) O) T s) = algebraMap (MvPowerSeries (Fin m) O') T' (MvPowerSeries.map ι s))
    {F : Hat P →+* Hat P'} (hh : IsHatMap E P P' F) : F.Finite ∧ Function.Injective F := by
  have := noeth hT
  have hd := (hE p O m T P hT hp).1
  obtain ⟨hdom, hic, -, -, -⟩ := hT
  obtain ⟨hdom', -, -, hfin', -⟩ := hT'
  have hc : (E.comp (algebraMap (MvPowerSeries (Fin m) O) T)).Finite := by
    rw [show E.comp (algebraMap _ T) = (algebraMap _ T').comp (MvPowerSeries.map ι) from RingHom.ext hEs]
    exact (RingHom.finite_algebraMap.2 hfin').comp (map_finite m (incl_finite (p := p) ι))
  letI := E.toAlgebra
  have : Module.Finite T T' := hc.of_comp_finite
  have h := (hF T T' P).1 P' F hh
  exact ⟨h.1, h.2.2.1 hdom hic hdom' hEi hd⟩

theorem frame_compare (hE : CompletedLocalRingNormal) (hB : HatBasic) (hF : HatFinite) (hT : Cover O m T) (hT' : Cover O' m T')
    (hp : (p : T) ∈ P) (hP : P'.comap E = P) (hEi : Function.Injective E)
    (hEs : ∀ s, E (algebraMap (MvPowerSeries (Fin m) O) T s) = algebraMap (MvPowerSeries (Fin m) O') T' (MvPowerSeries.map ι s))
    {F : Hat P →+* Hat P'} (hh : IsHatMap E P P' F) (Φ : Frame O m P) (Φ' : Frame O' m P') :
    ∃ j : Φ.𝕂 →+* Φ'.𝕂, j.comp Φ.e = Φ'.e.comp F ∧ ∀ i x, j (Φ.D i x) = Φ'.D i (j x) := by
  have := noeth hT
  have := noeth hT'
  have hp' : (p : T') ∈ P' := by rw [← map_natCast E, ← Ideal.mem_comap, hP]; exact hp
  obtain ⟨σ, -, hσu, hσi, -, hdQ, hdP, htQ⟩ := ArtinGaloisProofs.CompleteFrameUniqueness.sigma_factsC hE hB hF P hT hp
  obtain ⟨σ₁, -, hσu', hσi', -, hdQ', -, -⟩ := ArtinGaloisProofs.CompleteFrameUniqueness.sigma_factsC hE hB hF P' hT' hp'
  have eΦ : Φ.σ = σ := hσu _ Φ.hσ
  have eΦ' : Φ'.σ = σ₁ := hσu' _ Φ'.hσ
  have hφ : Function.Injective (Φ.e.comp Φ.σ) := Φ.inj.comp (eΦ ▸ hσi)
  have hφ' : Function.Injective (Φ'.e.comp Φ'.σ) := Φ'.inj.comp (eΦ' ▸ hσi')
  have : CharZero Φ.𝕂 := charZero_frame (p := p) (toHat (und P O m)) htQ _ hφ
  have hFi := (hat_facts ι E hE hF hT hT' hp hEi hEs hh).2
  have hu : (und P' O' m).comap (MvPowerSeries.map ι) = und P O m := by
    ext s
    show algebraMap _ T' (MvPowerSeries.map ι s) ∈ P' ↔ algebraMap _ T s ∈ P
    rw [← hEs, ← hP]; rfl
  obtain ⟨G, hG⟩ := ArtinGaloisProofs.r14_0.hatMap hB (MvPowerSeries.map ι) (und P O m) (und P' O' m) hu
  have hsq : F.comp Φ.σ = Φ'.σ.comp G := by
    refine hat_unique hB (f := E.comp (algebraMap _ T)) ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [← Ideal.comap_comap, hP]
    · have := hh.1; have := Φ.hσ.1; exact RingHom.isLocalHom_comp _ _
    · intro s; simp [Φ.hσ.2, hh.2]
    · have := hG.1; have := Φ'.hσ.1; exact RingHom.isLocalHom_comp _ _
    · intro s; simp only [RingHom.comp_apply, hG.2, Φ'.hσ.2, hEs]
  obtain ⟨j, hj⟩ : ∃ j : Φ.𝕂 →+* Φ'.𝕂, j.comp Φ.e = Φ'.e.comp F := by
    have halg := fun x => (alg_range _ hφ x).1 (Φ.alg x)
    letI := Φ.σ.toAlgebra
    letI := Φ.e.toAlgebra
    letI := (Φ.e.comp Φ.σ).toAlgebra
    letI := (Φ'.e.comp F).toAlgebra
    have : IsScalarTower (Hat (und P O m)) (Hat P) Φ.𝕂 := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.IsAlgebraic (Hat P) Φ.𝕂 :=
      ⟨fun x => (halg x).extendScalars (show Function.Injective Φ.σ from eΦ ▸ hσi)⟩
    have hi : Function.Injective (algebraMap (Hat P) Φ.𝕂) := Φ.inj
    have hi' : Function.Injective (algebraMap (Hat P) Φ'.𝕂) := Φ'.inj.comp hFi
    have := (faithfulSMul_iff_algebraMap_injective (Hat P) Φ.𝕂).2 hi
    have := (faithfulSMul_iff_algebraMap_injective (Hat P) Φ'.𝕂).2 hi'
    let j : Φ.𝕂 →ₐ[Hat P] Φ'.𝕂 := IsAlgClosed.lift
    exact ⟨j.toRingHom, RingHom.ext j.commutes⟩
  have hje : ∀ z, j (Φ.e z) = Φ'.e (F z) := fun z => RingHom.congr_fun hj z
  refine ⟨j, hj, fun i => ?_⟩
  obtain ⟨δ, hδ, hδa, hδm⟩ := restrict (Φ.e.comp Φ.σ) hφ (Φ.D i) (Φ.pres i)
  obtain ⟨δ', hδ', hδa', hδm'⟩ := restrict (Φ'.e.comp Φ'.σ) hφ' (Φ'.D i) (Φ'.pres i)
  have key : ∀ a, G (δ a) = δ' (G a) := by
    obtain ⟨-, -, hun, -⟩ := hB (MvPowerSeries (Fin m) O') (und P' O' m)
    obtain ⟨-, -, -, -, huniv, -⟩ := hB (MvPowerSeries (Fin m) O) (und P O m)
    let L1 : Hat (und P O m) →+* DualNumber (Hat (und P' O' m)) := dh G (fun a => G (δ a))
      (fun x y => by rw [hδa, map_add]) (fun x y => by rw [hδm, map_add, map_mul, map_mul])
    let L2 : Hat (und P O m) →+* DualNumber (Hat (und P' O' m)) := dh G (fun a => δ' (G a))
      (fun x y => by rw [map_add, hδa']) (fun x y => by rw [map_mul, hδm'])
    let g := L2.comp (toHat (und P O m))
    have hg : ∀ a, IsUnit (g a) ↔ a ∉ und P O m := fun a => by
      simp only [g, L2, RingHom.comp_apply, TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_dh_apply, hG.2, hun]
      rw [← hu]; rfl
    have hA' := (hB (MvPowerSeries (Fin m) O') (und P' O' m)).1
    obtain ⟨H, -, hH⟩ := huniv _ (cnl_dualNumber hB hF hA') g hg
    have h2 : L2 = H := hH L2 ⟨⟨fun a ha => hG.1.map_nonunit a (by
      simpa [L2] using TrivSqZeroExt.isUnit_iff_isUnit_fst.1 ha)⟩, fun a => rfl⟩
    have h1 : L1 = H := hH L1 ⟨⟨fun a ha => hG.1.map_nonunit a (by
      simpa [L1] using TrivSqZeroExt.isUnit_iff_isUnit_fst.1 ha)⟩, fun a => by
        ext
        · simp [g, L1, L2]
        · simp only [g, L1, L2, RingHom.comp_apply, snd_dh_apply]
          have e1 : δ (toHat _ a) = toHat _ (CompatibilityTheory.MvPowerSeries.pderiv O i a) :=
            hφ (by rw [hδ]; exact Φ.ext i a)
          have e2 : δ' (toHat _ (MvPowerSeries.map ι a)) =
              toHat _ (CompatibilityTheory.MvPowerSeries.pderiv O' i (MvPowerSeries.map ι a)) :=
            hφ' (by rw [hδ']; exact Φ'.ext i _)
          rw [e1, hG.2, hG.2, e2, pderiv_map]⟩
    intro a
    have := congrArg (fun L : Hat (und P O m) →+* DualNumber (Hat (und P' O' m)) => (L a).snd) (h1.trans h2.symm)
    simpa [L1, L2] using this
  let M1 : Φ.𝕂 →+* DualNumber Φ'.𝕂 := dh j (fun x => j (Φ.D i x))
    (fun x y => by rw [Derivation.map_add, map_add])
    (fun x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; ring)
  let M2 : Φ.𝕂 →+* DualNumber Φ'.𝕂 := dh j (fun x => Φ'.D i (j x))
    (fun x y => by rw [map_add, Derivation.map_add])
    (fun x y => by rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring)
  have e := uniq_hom (Φ.e.comp Φ.σ) hφ Φ.alg M1 M2 (fun a => by
      have hs : ∀ b, F (Φ.σ b) = Φ'.σ (G b) := fun b => RingHom.congr_fun hsq b
      ext
      · simp [M1, M2]
      · simp only [M1, M2, snd_dh_apply]
        rw [← hδ a]
        simp only [RingHom.comp_apply, hje, hs, key]
        exact hδ' (G a)) (fun x => by simp [M1, M2])
  intro x
  have := congrArg (fun L : Φ.𝕂 →+* DualNumber Φ'.𝕂 => (L x).snd) e
  simpa [M1, M2] using this

theorem descend (hE : CompletedLocalRingNormal) (hB : HatBasic) (hF : HatFinite) (hT : Cover O m T) (hT' : Cover O' m T')
    (hp : (p : T) ∈ P) (hEi : Function.Injective E)
    (hEs : ∀ s, E (algebraMap (MvPowerSeries (Fin m) O) T s) = algebraMap (MvPowerSeries (Fin m) O') T' (MvPowerSeries.map ι s))
    {F : Hat P →+* Hat P'} (hh : IsHatMap E P P' F) (Φ : Frame O m P) (Φ' : Frame O' m P')
    (j : Φ.𝕂 →+* Φ'.𝕂) (hj : j.comp Φ.e = Φ'.e.comp F) (q : Φ.𝕂)
    (hfix : ∀ σ : Φ.𝕂 →+* Φ.𝕂, σ.comp Φ.e = Φ.e → σ q = q) (hq : j q ∈ Φ'.e.range) : q ∈ Φ.e.range := by
  obtain ⟨σ, -, hσu, hσi, -, hdQ, hdP, htQ⟩ := ArtinGaloisProofs.CompleteFrameUniqueness.sigma_factsC hE hB hF P hT hp
  have hic := (hE p O m T P hT hp).2
  have hFf := (hat_facts ι E hE hF hT hT' hp hEi hEs hh).1
  have hσ' : Function.Injective Φ.σ := hσu _ Φ.hσ ▸ hσi
  have hφ : Function.Injective (Φ.e.comp Φ.σ) := Φ.inj.comp hσ'
  have : CharZero Φ.𝕂 := charZero_frame (p := p) (toHat (und P O m)) htQ _ hφ
  have halg := fun x => (alg_range _ hφ x).1 (Φ.alg x)
  letI := Φ.σ.toAlgebra
  letI := Φ.e.toAlgebra
  letI := (Φ.e.comp Φ.σ).toAlgebra
  have : IsScalarTower (Hat (und P O m)) (Hat P) Φ.𝕂 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra (Hat P) K), IsFractionRing (Hat P) K :=
    ⟨FractionRing (Hat P), inferInstance, inferInstance, inferInstance⟩
  letI : Algebra K Φ.𝕂 := (IsFractionRing.lift (K := K) Φ.inj).toAlgebra
  have : IsScalarTower (Hat P) K Φ.𝕂 :=
    IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap Φ.inj a).symm
  have : CharZero K := (algebraMap K Φ.𝕂).charZero
  have : Algebra.IsAlgebraic K Φ.𝕂 :=
    ⟨fun x => ((halg x).extendScalars (show Function.Injective (algebraMap _ (Hat P)) from hσ')).extendScalars
      (IsFractionRing.injective (Hat P) K)⟩
  have : IsAlgClosure K Φ.𝕂 := ⟨Φ.ac, inferInstance⟩
  have : IsGalois K Φ.𝕂 := IsAlgClosure.isGalois K Φ.𝕂
  have hb : q ∈ (⊥ : IntermediateField K Φ.𝕂) :=
    (InfiniteGalois.mem_bot_iff_fixed q).2 fun τ => hfix τ.toRingEquiv.toRingHom (RingHom.ext fun a => by
      show τ (algebraMap (Hat P) Φ.𝕂 a) = algebraMap (Hat P) Φ.𝕂 a
      rw [IsScalarTower.algebraMap_apply (Hat P) K Φ.𝕂, τ.commutes])
  obtain ⟨z, rfl⟩ := IntermediateField.mem_bot.1 hb
  obtain ⟨s, hs⟩ := hq
  letI := F.toAlgebra
  letI := (Φ'.e.comp F).toAlgebra
  letI := Φ'.e.toAlgebra
  have : IsScalarTower (Hat P) (Hat P') Φ'.𝕂 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (Hat P) (Hat P') := hFf
  let ja : Φ.𝕂 →ₐ[Hat P] Φ'.𝕂 := { j with commutes' := fun a => RingHom.congr_fun hj a }
  have h1 : IsIntegral (Hat P) (ja (algebraMap K Φ.𝕂 z)) := by
    show IsIntegral (Hat P) (j _)
    rw [← hs]
    exact (IsIntegral.of_finite (Hat P) s).map (IsScalarTower.toAlgHom (Hat P) (Hat P') Φ'.𝕂)
  have h2 : IsIntegral (Hat P) z := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K Φ.𝕂).injective).1
    ((isIntegral_algHom_iff ja j.injective).1 h1)
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h2
  exact ⟨a, IsScalarTower.algebraMap_apply (Hat P) K Φ.𝕂 a⟩

end ArtinGaloisProofs.r15_1
