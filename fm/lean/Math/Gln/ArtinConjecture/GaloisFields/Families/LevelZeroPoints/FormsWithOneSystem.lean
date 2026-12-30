import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPointImplications
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.CharacterValueField
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RestrictToPlaces
import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.LevelMaps
set_option autoImplicit false
open Filter NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f7_72
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem Npos : 0 < D.N := (lt_of_lt_of_le (by norm_num) B.h7)

theorem eventually_not_in_levelZero_badPlaces : ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w := by
  have h : {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w}.Finite :=
    ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.union (by simp [Datum.AuxiliaryPlaceSet₂]))
  simpa using h.compl_mem_cofinite

theorem in_s0 {n : ℕ} {w : RamanujanSelberg.Pl D.K} (h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w :=
  fun ⟨v, hv, hov⟩ => h ⟨v, Or.inl hv, hov⟩

theorem eventually_level_not_in_badPlaces {w : RamanujanSelberg.Pl D.K} (h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w) : ∀ᶠ n in NatHyperfilter₂, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := by
  have hs : {n | D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}.Subsingleton := by
    rintro n ⟨v, hv, hvw⟩ m ⟨v', hv', hvw'⟩
    simp only [Datum.AuxiliaryPlaceSet₂] at hv hv'
    split at hv
    · exact hv.elim
    split at hv'
    · exact hv'.elim
    obtain ⟨i, rfl⟩ := hv
    obtain ⟨j, rfl⟩ := hv'
    exact congrArg Prod.snd (@D.hq (i, n) (j, m) (ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hvw hvw'))
  refine Filter.Eventually.mono (Filter.hyperfilter_le_cofinite hs.finite.compl_mem_cofinite) ?_
  rintro n hn ⟨v, hv | hv, hov⟩
  · exact h ⟨v, hv, hov⟩
  · exact hn ⟨v, hv, hov⟩

theorem mem_sp_of_cuspidal {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsAlmostSphericalCuspForm φ) : φ ∈ ArtinGalois.Aut.SatakeSpan φ :=
  Submodule.subset_span ⟨h.2, h.1, Eventually.of_forall fun _ _ ha => ha⟩

theorem satAt_self {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsAlmostSphericalCuspForm φ) {w a} (ha : RamanujanSelberg.Sat w φ a) : SatAt w φ a :=
  ⟨φ, mem_sp_of_cuspidal h, h.1.ne, ha⟩

theorem satAt_unique (hS : StrongMultiplicityOneHypothesis) {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsAlmostSphericalCuspForm φ) {w a b} (ha : SatAt w φ a) (hb : SatAt w φ b) :
    a = b := by
  obtain ⟨ψ, -, hψ, hs⟩ := (hS D.K D.N φ Npos h).2.2
  exact ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hψ.1.ne (hs w a ha) (hs w b hb)

theorem sqrt_ne (w : RamanujanSelberg.Pl D.K) (k : ℕ) : ((Real.sqrt (RamanujanSelberg.q w) : ℂ)) ^ k ≠ 0 :=
  pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 (ArtinGaloisProofs.WeakTransferDataEquality.q_pos w)).ne')

theorem eig_inj {w : RamanujanSelberg.Pl D.K} {a b : Multiset ℂ} (ha : a.card = D.N) (hb : b.card = D.N)
    (h : ∀ j, 0 < j → j ≤ D.N → B.iC.symm ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (D.N - j)) * a.esymm j) =
      B.iC.symm ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (D.N - j)) * b.esymm j)) : a = b := by
  refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_esymm ha hb fun j hj => ?_
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · simp [Multiset.esymm]
  · exact mul_left_cancel₀ (sqrt_ne w _) (B.iC.symm.injective (h j h0 hj))

theorem card_satAt {φ : RamanujanSelberg.G D.K D.N → ℂ} {w a} (ha : SatAt w φ a) : a.card = D.N := by
  obtain ⟨ψ, -, -, hψ⟩ := ha
  exact hψ.1

theorem card_eq_rank_of_sat {S : RamanujanSelberg.RealIsobaricSum D.K} {w a} (h : S.HasIsobaricSatakeParameters w a) : a.card = S.rank := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [← Multiset.cardHom_apply, map_sum, RamanujanSelberg.RealIsobaricSum.rank]
  exact Finset.sum_congr rfl fun i _ => by simpa using (hb i).1

theorem r_one (hS : StrongMultiplicityOneHypothesis) (hL : ArtinGalois.CuspidalCohomologyInputs.L1b) {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsAlmostSphericalCuspForm φ) {S : RamanujanSelberg.RealIsobaricSum D.K}
    {s : RamanujanSelberg.Pl D.K → ℕ → Ql B.p} (hφ : IsEigensystemOfCuspForm φ s) (hr : S.rank = D.N) (ha : AlgCen S) (hs : SysIs S s) : S.r = 1 := by
  by_contra hne
  have h2 : 2 ≤ S.r := by
    rcases Nat.lt_or_ge S.r 2 with h' | h'
    · have h0 : S.r = 0 := by omega
      have : S.rank = 0 := by
        rw [RamanujanSelberg.RealIsobaricSum.rank]
        have : IsEmpty (Fin S.r) := by rw [h0]; infer_instance
        simp
      exact absurd (hr.symm.trans this) Npos.ne'
    · exact h'
  refine hL D.K ⟨D.N, Npos, φ, h.1⟩ S h.2 (fun j => (ha j).1) h2 ?_
  filter_upwards [hφ, hs] with w ⟨a0, ha0, hv0⟩ ⟨a1, ha1, hv1⟩ a haw
  obtain rfl := satAt_unique hS h (satAt_self h haw) ha0
  obtain rfl : a = a1 := eig_inj (card_satAt ha0) ((card_eq_rank_of_sat ha1).trans hr) fun j h0 hj => (hv0 j h0 hj).symm.trans (hv1 j h0 hj)
  exact ha1

theorem sp_le_of_strongMultiplicityOne (hS : StrongMultiplicityOneHypothesis) {φ φ' : RamanujanSelberg.G D.K D.N → ℂ} (h : IsAlmostSphericalCuspForm φ) (h' : IsAlmostSphericalCuspForm φ')
    (he : ∀ᶠ w in cofinite, ∃ a, SatAt w φ a ∧ SatAt w φ' a) : ArtinGalois.Aut.SatakeSpan φ ≤ ArtinGalois.Aut.SatakeSpan φ' := by
  refine Submodule.span_mono ?_
  rintro ψ ⟨-, hψ, hsat⟩
  refine ⟨h'.2, hψ, ?_⟩
  filter_upwards [he, hsat, h.2] with w ⟨a, ha, ha'⟩ hw ⟨a0, ha0⟩ b hb
  obtain rfl := satAt_unique hS h' (satAt_self h' hb) ha'
  obtain rfl := satAt_unique hS h (satAt_self h ha0) ha
  exact hw _ ha0

theorem sys_eq (hS : StrongMultiplicityOneHypothesis) {φ φ' : RamanujanSelberg.G D.K D.N → ℂ} (h : IsAlmostSphericalCuspForm φ) (h' : IsAlmostSphericalCuspForm φ') {s : RamanujanSelberg.Pl D.K → ℕ → Ql B.p}
    (hφ : IsEigensystemOfCuspForm φ s) (hφ' : IsEigensystemOfCuspForm φ' s) : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ' := by
  have he : ∀ᶠ w in cofinite, ∃ a, SatAt w φ a ∧ SatAt w φ' a := by
    filter_upwards [hφ, hφ'] with w ⟨a, ha, hv⟩ ⟨a', ha', hv'⟩
    obtain rfl := eig_inj (card_satAt ha) (card_satAt ha') fun j h0 hj => (hv j h0 hj).symm.trans (hv' j h0 hj)
    exact ⟨a, ha, ha'⟩
  exact le_antisymm (sp_le_of_strongMultiplicityOne hS h h' he) (sp_le_of_strongMultiplicityOne hS h' h (he.mono fun w ⟨a, ha, ha'⟩ => ⟨a, ha', ha⟩))

theorem satR_congr_of_sp_eq {φ φ' : RamanujanSelberg.G D.K D.N → ℂ} (h : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') (w : RamanujanSelberg.Pl D.K) (a : Multiset ℂ) :
    HasSatakeParameters₂ w φ a ↔ HasSatakeParameters₂ w φ' a := by
  unfold HasSatakeParameters₂
  rw [h]

theorem isInv_eq {φ φ' : RamanujanSelberg.G D.K D.N → ℂ} (h : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') (hi : IsInv φ) : IsInv φ' :=
  fun g hg => (hi g hg).mono fun w hw w' a hm ha => (satR_congr_of_sp_eq h _ _).1 (hw w' a hm ((satR_congr_of_sp_eq h _ _).2 ha))

theorem evF_of_sp_eq {φ φ' : RamanujanSelberg.G D.K D.N → ℂ} (h : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') {n : ℕ} {χ : Arith D}
    {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (hf : EvF n χ φ f) : EvF n χ φ' f :=
  ⟨hf.1, fun w i a h0 hi ha => hf.2 w i a h0 hi ((satR_congr_of_sp_eq h _ _).2 ha)⟩

theorem evF_unique {φ : RamanujanSelberg.G D.K D.N → ℂ} {n : ℕ} {χ : Arith D} (hu : ∀ w : PlaceOutsideLevel D n, ∃ a, HasSatakeParameters₂ w.1 φ a)
    {f f' : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (hf : EvF n χ φ f) (hf' : EvF n χ φ f') : f = f' := by
  have e := ArtinGaloisProofs.ComplexRankBound.characterEvaluation_unique₂ χ hf.1 hf'.1
  refine hom_ext (fun s => RingHom.congr_fun e s) fun w i h0 hi => ?_
  obtain ⟨a, ha⟩ := hu w
  rw [hf.2 w i a h0 hi ha, hf'.2 w i a h0 hi ha]

theorem sn0_algebraMap (n : ℕ) (s : WeightIwasawaAlgebra D c) : sn0 n (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) s) = algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) s :=
  congrArg (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0)) ((MonoidAlgebra.liftNC_single _ _ _ _).trans (mul_one _))

theorem sn0_of_eq_one (n : ℕ) (d : DiamondGroupModPow D n) : sn0 n (LevelWeightDiamondAlgebra.of D c d) = (1 : LevelWeightDiamondAlgebra D c 0) :=
  (congrArg (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0)) ((MonoidAlgebra.liftNC_single _ _ _ _).trans (by simp))).trans (map_one _)

theorem evF_comp_psi {φ : RamanujanSelberg.G D.K D.N → ℂ} {χ : Arith D} (hδ : χ.δ = 1) {g : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p} (hg : EvF 0 χ φ g)
    (n : ℕ) : EvF n χ φ (g.comp (psi n)) := by
  refine ⟨⟨?_, fun d => ?_⟩, fun w i a h0 hi ha => ?_⟩
  · convert hg.1.1 using 1
    refine RingHom.ext fun s => ?_
    show g (psi n (algebraMap (LevelWeightDiamondAlgebra D c n) _ (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) s))) = _
    rw [psi_alg, sn0_algebraMap]
    rfl
  · rw [hδ]
    show g (psi n (algebraMap (LevelWeightDiamondAlgebra D c n) _ (LevelWeightDiamondAlgebra.of D c d))) = _
    rw [psi_alg, sn0_of_eq_one]
    simp
  · rw [RingHom.comp_apply, psi_T]
    exact hg.2 ⟨w.1, g0 w.2⟩ i a h0 hi ha

end ArtinGaloisProofs.f7_72
