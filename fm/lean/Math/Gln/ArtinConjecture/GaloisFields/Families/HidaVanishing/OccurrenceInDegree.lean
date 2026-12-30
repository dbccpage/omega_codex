import Gln.ArtinConjecture.GaloisFields.Families.HidaVanishing.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaVanishing.LimitLemmas
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.ClassicalDensity
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.Main
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.ExtensionOfPoints
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.OccurrenceByKernel
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.UniqueFamily
import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.BaseMap
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial Topology
noncomputable section
namespace ArtinGaloisProofs.HidaNearRoots
open ArtinGalois.Fam ArtinSoluble
open DworkFamily.St (Ql)

theorem occurs_of_hidaFamily_level_point {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) (h61 : OccurringPointsClosed) (h0 : C.FamilyComplexHypotheses)
    {b : FiniteOrderDiamondBase D c} {n : ℕ} (Zn : Over b (AbstractLevelHeckeAlgebra D c n)) (hn : IsHida C.loci n Zn) (z : Zn.Z →+* Ql B.p) :
    C.OccursInDegree D.β ((z.comp Zn.ρ).comp (prT D c n)) := by
  refine ArtinGaloisProofs.F8F_rec.occ_of_mem_closure C h61 h0 D.β _ (κ := Unit) (fun _ => FractionRing Zn.Z)
    (fun _ => (algebraMap Zn.Z _).comp (Zn.ρ.comp (prT D c n))) (fun _ => ArtinGaloisProofs.f2_21xa.occurs_of_good₂ C hn.2.2.2) ?_
  intro t ht
  have h1 : algebraMap Zn.Z (FractionRing Zn.Z) (Zn.ρ (prT D c n t)) = 0 := ht ()
  have h2 : Zn.ρ (prT D c n t) = 0 :=
    IsFractionRing.injective Zn.Z (FractionRing Zn.Z) (h1.trans (map_zero _).symm)
  show z (Zn.ρ (prT D c n t)) = 0
  rw [h2, map_zero]

end ArtinGaloisProofs.HidaNearRoots

open ArtinGalois.Fam ArtinGaloisProofs.HidaNearRoots ArtinSoluble in
open DworkFamily.St (Ql) in
theorem ArtinGalois.Fam.HidaVanishing.rootsAreHeckeValues_holds : ArtinGalois.Fam.HidaVanishing.RootsAreHeckeValues := by
  unfold ArtinGalois.Fam.HidaVanishing.RootsAreHeckeValues
  intro _ hH hL _ _
  unfold ArtinGalois.Fam.AllF
  intro B D c 𝔊 φ0 𝓕 b Z _ Zn hC1 χ y Fs _ _ s P hS
  obtain ⟨hUp, hO, hSS, -, -, hroots, -⟩ := hH
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  have h61 : OccurringPointsClosed := hUp.occurringPointsClosed₂
  obtain ⟨⟨_, _, -⟩, -⟩ := hO B b.c'
  obtain ⟨⟨_, _, -, -, huO, -, ⟨_, _, hcW, hmW, -, -⟩⟩, -⟩ := hO B c
  have : IsAdicComplete (IsLocalRing.maximalIdeal c.WW) c.WW := hcW
  have : PComplete B.p c.WW := by
    refine PComplete.of_mem (IsLocalRing.maximalIdeal c.WW) ?_
    rw [← hmW, show (B.p : c.WW) = oW c (B.p : c.O) from (map_natCast _ _).symm]
    exact Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 fun hu =>
      (ArtinGaloisProofs.F8_zero.norm_p_lt c).ne ((huO _).1 hu))
  have : PComplete B.p c.O := ArtinGaloisProofs.F9_germ.coefficientRing_padicComplete hO c
  have : PComplete B.p b.c'.O := ArtinGaloisProofs.F9_germ.coefficientRing_padicComplete hO b.c'
  obtain ⟨m, ⟨eW⟩⟩ := (hSS B D c).1
  obtain ⟨eP⟩ : Nonempty ((WeightGroup D × Dg D) ≃ₜ* Multiplicative (Fin (m + D.r) → ℤ_[B.p])) :=
    ArtinGaloisProofs.F8_zero.exists_torusEquiv eW
  have : IsFiniteZpModule B.p (WeightGroup D) := ArtinGaloisProofs.F8_zero.zpFinite eW
  have : IsFiniteZpModule B.p (WeightGroup D × Dg D) := ArtinGaloisProofs.F8_zero.zpFinite eP
  obtain ⟨_, _⟩ := ArtinGaloisProofs.f6_65.weightAlgebra_isDomain_isIntegrallyClosed (D := D) b.c'
  obtain ⟨f, hf, hfu⟩ := (hSS B D c).2.2.2.2.2.1 b
  obtain ⟨d0, hd0⟩ := hC1
  have hHida : ∀ᶠ n in NatHyperfilter₂, IsHida C.loci n (Zn n) := hd0.mono fun n hn => hn.1
  refine ⟨1, one_ne_zero, ?_⟩
  intro x' hx' _ r hr
  obtain ⟨η, U, hU, hη, hηg, hxe⟩ := cont_of_fin eW x' hx'.1 hx'.2
  have hc : ∀ i, Tendsto (fun n => x' ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).coeff i)) NatHyperfilter₂
      (𝓝 (x' (P.coeff i))) := by
    intro i
    rw [hxe]
    exact ArtinGaloisProofs.CharFieldExtFamilyAxis.tendsto_evU_of_isIwasawaUltralimit (norm_p' B) (norm_O' b.c') η hη U hU (hS.2.2.1 i)
  have T := tendsto_eval_var x' (fun n => minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))) P NatHyperfilter₂ hc
    (by filter_upwards [hS.2.2.2.1] with n hn; rw [hn.1, hn.2]) (fun _ => r) r tendsto_const_nhds
  rw [hr.eq_zero] at T
  have hdeg : 0 < P.natDegree := by
    rcases Nat.eq_zero_or_pos P.natDegree with h | h
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hS.1 h, Polynomial.map_one] at hr
      simp at hr
    · exact h
  have hpt : ∀ n, ∃ z : (Zn n).Z →+* Ql B.p, z.comp (algebraMap _ _) = x' ∧
      ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z ∧
        P.natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z →
        ‖r - z ((Zn n).ρ (prT D c n s))‖ ^ P.natDegree ≤
          ‖((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).map x').eval r‖) := by
    intro n
    have : Module.Finite (WeightIwasawaAlgebra D b.c') (Zn n).Z := (Zn n).fin
    by_cases hn : (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z ∧
        P.natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z
    · have : FaithfulSMul (WeightIwasawaAlgebra D b.c') (Zn n).Z := (faithfulSMul_iff_algebraMap_injective _ _).2 (Zn n).inj
      have hmon : (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).Monic :=
        minpoly.monic (Algebra.IsIntegral.isIntegral _)
      have hmd : ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).map x').natDegree = P.natDegree := by
        rw [hmon.natDegree_map, hn.1, hn.2]
      obtain ⟨ρ0, hρ0, hb⟩ := near_root ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).map x') (hmon.map x')
        (hmd ▸ hdeg) r
      have key := hroots (WeightIwasawaAlgebra D b.c') (Zn n).Z (Ql B.p) ((Zn n).ρ (prT D c n s)) x'
      try dsimp only at key
      have e1 : Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z / (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).natDegree = 1 := by
        rw [hn.1]; exact Nat.div_self (by rw [← hn.2]; exact hdeg)
      rw [e1, pow_one] at key
      obtain ⟨z, hz1, hz2⟩ := (key.1 ρ0).1 hρ0
      refine ⟨z, hz1, fun _ => ?_⟩
      rw [hz2, ← hmd]; exact hb
    · obtain ⟨z, hz⟩ := ArtinGaloisProofs.ClassicalPointsDense.exists_lift (algebraMap (WeightIwasawaAlgebra D b.c') (Zn n).Z) (Zn n).inj
        (RingHom.finite_algebraMap.2 (Zn n).fin).to_isIntegral x'
      exact ⟨z, hz, fun h => absurd h hn⟩
  choose z hz hzb using hpt
  let fn : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p := fun n => (z n).comp (Zn n).ρ
  have hrn : Tendsto (fun n => fn n (s n)) NatHyperfilter₂ (𝓝 r) := by
    have T' : Tendsto (fun n => ‖((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).map x').eval r‖) NatHyperfilter₂ (𝓝 0) := by
      simpa using T.norm
    have h1 : Tendsto (fun n => ‖r - fn n (s n)‖ ^ P.natDegree) NatHyperfilter₂ (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ T'
      filter_upwards [hS.2.2.2.1] with n hn
      exact hzb n hn
    have h2 := tendsto_of_pow _ (fun n => norm_nonneg _) hdeg h1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine h2.congr fun n => ?_
    rw [norm_sub_rev]
  let δ : Dg D →* (Ql B.p)ˣ := (Units.map (Oof B b.c'.Ep).subtype.toMonoidHom).comp b.δ
  let θ : WeightGroup D × Dg D →* (Ql B.p)ˣ := η.comp (MonoidHom.fst _ _) * δ.comp (MonoidHom.snd _ _)
  obtain ⟨M₁, hM₁, hμ1⟩ := isOfFinOrder_iff_pow_eq_one.1 hη
  obtain ⟨M₂, hM₂, hδ1⟩ := isOfFinOrder_iff_pow_eq_one.1 b.fin
  have hθM : θ ^ (M₁ * M₂) = 1 := MonoidHom.ext fun g => by
    have x1 : η g.1 ^ M₁ = 1 := DFunLike.congr_fun hμ1 g.1
    have x2 : δ g.2 ^ M₂ = 1 := by
      show Units.map _ (b.δ g.2) ^ M₂ = 1
      rw [← map_pow, show b.δ g.2 ^ M₂ = 1 from DFunLike.congr_fun hδ1 g.2, map_one]
    show (η g.1 * δ g.2) ^ (M₁ * M₂) = 1
    rw [mul_pow, pow_mul, x1, one_pow, mul_comm M₁ M₂, pow_mul, x2, one_pow, mul_one]
  have hθ : IsOfFinOrder θ := isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.mul_pos hM₁ hM₂, hθM⟩
  obtain ⟨χ', hχ', fS, hfS, hfSG⟩ := ArtinGaloisProofs.F8_zero.exists_char_point (c := c) hSS θ hθ
  have hFf : x'.comp f = fS := by
    have hG : ∀ g, x' (f (Iwasawa.of c.O g)) = θ g := fun g => by
      rw [ArtinGaloisProofs.ClassicalPointsDense.isTo_of hf, map_mul, hx'.1]
      show x' (Iwasawa.of b.c'.O g.1) * _ = (η g.1 : Ql B.p) * δ g.2
      rw [show x' (Iwasawa.of b.c'.O g.1) = (η g.1 : Ql B.p) from (hηg g.1).symm]
      rfl
    refine ArtinGaloisProofs.F8_zero.ringHom_ext_open
      (ArtinGaloisProofs.F8_zero.kerOpenSubgroup θ (ArtinGaloisProofs.F8_zero.isOpen_ker_of_pow eP (Nat.mul_pos hM₁ hM₂) θ hθM)) (fun g hg => ?_)
      (fun o => ?_) fun g => (hG g).trans (hfSG g).symm
    · show x' (f _) = 1
      rw [hG g, show θ g = 1 from hg, Units.val_one]
    · show x' (f _) = _
      rw [ArtinGaloisProofs.ClassicalPointsDense.isTo_alg hf, hx'.1]
      exact (hfS.1 o).symm
  have hδχ : ∀ d, χ'.δ d = δ d := fun d => by
    apply Units.ext
    have e1 := hfS.2.1 (1, d)
    simp only [map_one, Units.val_one, one_mul] at e1
    have e2 : fS (Iwasawa.of c.O (1, d)) = (δ d : Ql B.p) := by
      rw [hfSG]
      show ((η 1 * δ d : (Ql B.p)ˣ) : Ql B.p) = _
      rw [map_one, one_mul]
    exact e1.symm.trans e2
  have hLev : ∀ n, IsHida C.loci n (Zn n) → χ'.Lev n := fun n hn e => by
    rw [hδχ]
    show Units.map _ (b.δ _) = 1
    rw [hn.2.1 e, map_one]
  have hEv : ∀ n, IsHida C.loci n (Zn n) → EvS χ' n ((fn n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) := by
    intro n hn
    obtain ⟨⟨g, hg, -⟩, hrel⟩ := ((hSS B D c).2.2.1 χ').2 n (hLev n hn)
    have : (fn n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = g := RingHom.ext fun u => by
      show z n ((Zn n).ρ (algebraMap _ _ u)) = g u
      rw [hn.2.2.1 f hf u]
      have e1 := RingHom.congr_fun (hz n) (f (liftLevelToIwasawa D c u))
      have e2 := RingHom.congr_fun hFf (liftLevelToIwasawa D c u)
      simp only [RingHom.comp_apply] at e1 e2
      rw [e1, e2]
      exact (hrel fS g hfS hg u).symm
    rw [this]; exact hg
  obtain ⟨y'', hy''⟩ := hL B D c H C h0 χ' fn hχ' (by
    filter_upwards [hHida] with n hn
    exact ⟨hEv n hn, occurs_of_hidaFamily_level_point C h61 h0 (Zn n) hn (z n)⟩)
  refine ⟨y'', ?_, ?_, ?_⟩
  · show C.OccursInDegree D.β y''
    refine ArtinGaloisProofs.F8F_rec.occ_of_mem_closure C h61 h0 D.β y'' (κ := {n // IsHida C.loci n (Zn n)}) (fun _ => Ql B.p)
      (fun a => (fn a.1).comp (prT D c a.1)) (fun a => occurs_of_hidaFamily_level_point C h61 h0 (Zn a.1) a.2 (z a.1)) fun t ht => ?_
    refine tendsto_nhds_unique (hy'' t) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hHida] with n hn
    exact (ht ⟨n, hn⟩).symm
  · intro f0 hf0 u z0 hu
    rw [hfu f0 hf0]
    obtain ⟨η2, U2, hU2, hη2, -, hfSe⟩ := cont_of_fin eP fS hfS.1 (fun g => by
      rw [hfSG g]
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
      have e := DFunLike.congr_fun hθM g
      rw [MonoidHom.pow_apply] at e
      rw [← Units.val_pow_eq_pow_val, e]
      rfl)
    have hT := ArtinGaloisProofs.CharFieldExtFamilyAxis.tendsto_evU_of_isIwasawaUltralimit (norm_p' B) (norm_O' c) η2 hη2 U2 hU2 hu
    rw [← hfSe, ← hFf] at hT
    refine tendsto_nhds_unique (hy'' (levelwiseAlgebraMap D c u)) (hT.congr' ?_)
    filter_upwards [hHida] with n hn
    show x' (f (liftLevelToIwasawa D c (u n))) = z n ((Zn n).ρ (algebraMap _ _ (u n)))
    rw [hn.2.2.1 f hf (u n)]
    exact (RingHom.congr_fun (hz n) _).symm
  · exact tendsto_nhds_unique (hy'' s) hrn
