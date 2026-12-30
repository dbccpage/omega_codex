import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.FiniteOrder
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.PowerRootsTransitivity
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.ComponentUniqueness
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.LimitPoint
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.Uniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.ConjugateWeights
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.TwistedPointSystem
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime ArtinGalois.Fam.HeckeAlgebraTwist ArtinGalois.Fam.TwistedPointSystem
open DworkFamily.St (Fld Ql AbsGaloisRat Gal IsFrob Zb)

set_option maxHeartbeats 800000 in
theorem join (hA : TwSys) (hB : TwExact) : PtTw := by
  intro _ hUp hIns hO hS hTow hT hD hF h0 h1 hlim hLS hSP B D c A φ0 hseed K1 K2 _ _ h1' h12 h2 l hl cyc sol
    φ1 φ2 hd1 hd2 hbc hsat hroot L hL τ τT hτ 𝔊2 hcan T2 x2 hT2 hGam H C hC z χ0 hχ0 hov hocc hcl hz η hηo hη hηm
  obtain ⟨φ, hφ, hsys, hbcφ⟩ := hA hUp hIns hO hS hTow hT hD hF h0 h1 hlim hLS hSP B D c A φ0 hseed K1 K2 h1' h12 h2 l hl
    cyc sol φ1 φ2 hd1 hd2 hbc hsat hroot L hL τ τT hτ 𝔊2 hcan T2 x2 hT2 hGam H C hC z χ0 hχ0 hov hocc hcl hz
  have hN : 0 < D.N := (lastIndex₂ D).pos
  obtain ⟨-, -, hold⟩ := h0 B D A c φ0 hseed K1 h1' (h12.trans h2) (ArtinGaloisProofs.FamilyInductionStep.sol_step cyc sol)
  obtain ⟨-, χ1, hχ1, hold1⟩ := hold φ1 hd1
  have e1 : χ1 = χ0 := ArtinGaloisProofs.FamilyInductionBase.origin_unique c hS hχ1 hχ0
  rw [e1] at hold1
  have hcu1 : IsAlmostSphericalCuspForm φ1 := ⟨hbc.1, hbc.2.2.1⟩
  have : IsTotallyComplex K1 := ArtinGaloisProofs.DescendedFormWeight.isTotallyComplex_of_E_le (B := B) (le_trans (le_sup_left : B.E ≤ B.E ⊔ D.F) h1')
  obtain ⟨σ, hσ1, hσ2⟩ := exists_sigma cyc hl
  obtain ⟨i, htw⟩ := (hIns.bc K1 K2 h12 l σ η hl cyc hσ1 hσ2 hη D.N hN).2.2.1 φ1 φ φ2 hbc hbcφ
  have hopen : IsOpen ((η ^ i).ker : Set (Gal K1)) := Subgroup.isOpen_mono (fun g hg => by
      rw [MonoidHom.mem_ker] at hg ⊢; rw [MonoidHom.pow_apply, hg, one_pow]) hηo
  have hl2 : 2 ≤ l := hl.two_le
  have hfin : IsOfFinOrder χ0.μ := by rw [hχ0.1]; exact IsOfFinOrder.one
  obtain ⟨-, hlimz, -⟩ := (hUp.f72 B (D.sub K1 h1' (h12.trans h2)) c H C hC χ0 z hχ0.2 hfin hov hocc).2.2 φ
    hφ.1 hφ.2 hsys
  refine ⟨(l - 1) * i, fun Θ hΘ => ?_⟩
  obtain ⟨-, τ', hat, hτS, hτT⟩ := hΘ
  have hdat : ∀ n (w : PlaceOutsideLevel (D.sub K1 h1' (h12.trans h2)) n), ∃ (P : Ideal Zb) (f : Gal K1) (u : c.O),
      Lies P w.1 ∧ IsFrob K1 P f ∧
      (u : Ql B.p) = B.iC.symm ((((η ^ ((l - 1) * i)) f)⁻¹ : ℂˣ) : ℂ) ∧ u ^ l = 1 ∧
      ∀ j, τ' n (T _ c n w j) = sc _ c n (u ^ j) * T _ c n w j := by
    intro n w
    obtain ⟨P, hP⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies w.1
    obtain ⟨f, hf⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_frob hP
    let fg : Gal K1 := ⟨f, hf.1⟩
    have hv : B.iC.symm ((((η ^ ((l - 1) * i)) fg)⁻¹ : ℂˣ) : ℂ) ∈ Oof B c.Ep := by
      apply hroot
      have e : (((η ^ ((l - 1) * i)) fg)⁻¹) ^ (Gal D.K).relIndex (Gal K1) = 1 := by
        rw [MonoidHom.pow_apply, inv_pow, ← pow_mul, mul_comm, pow_mul, hηm, one_pow, inv_one]
      rw [← map_pow, ← Units.val_pow_eq_pow_val, e, Units.val_one, map_one]
    refine ⟨P, fg, ⟨_, hv⟩, hP, hf, rfl, ?_, fun j => hτT n w j P fg ⟨_, hv⟩ hP hf rfl⟩
    apply Subtype.ext
    have e : (((η ^ ((l - 1) * i)) fg)⁻¹) ^ l = 1 := by
      rw [MonoidHom.pow_apply, inv_pow, ← pow_mul, mul_comm, pow_mul, eta_pow cyc η hη fg, one_pow, inv_one]
    show B.iC.symm ((((η ^ ((l - 1) * i)) fg)⁻¹ : ℂˣ) : ℂ) ^ l = 1
    rw [← map_pow, ← Units.val_pow_eq_pow_val, e, Units.val_one, map_one]
  have hpow : ∀ n, τ' n ^ l = RingHom.id _ := fun n => pow_id (τ' n) l (hτS n) fun w => by
    obtain ⟨P, f, u, -, -, -, hu, hT⟩ := hdat n w
    exact ⟨u, hu, hT⟩
  have hgex : ∀ n, ∃ f : AbstractLevelHeckeAlgebra (D.sub K1 h1' (h12.trans h2)) c n →+* Ql B.p, IsForm n χ0 φ1 → EvF n χ0 φ1 f := by
    intro n
    by_cases hFn : IsForm n χ0 φ1
    · obtain ⟨f, hf⟩ := ArtinGaloisProofs.f2_21pt.exists_evF hIns.smo hS hFn hcu1.2
      exact ⟨f, fun _ => hf⟩
    · exact ⟨(ArtinGaloisProofs.f2_21pt.exists_any n).some, fun h => absurd h hFn⟩
  choose g hg using hgex
  have hev : ∀ᶠ n in NatHyperfilter₂, EvF n χ0 φ ((g n).comp (τ' n ^ (l - 1))) := by
    filter_upwards [hold1.2] with n hFn
    have hgn := hg n hFn
    refine ⟨?_, fun w j a hj hjN ha => ?_⟩
    · have e : ((g n).comp (τ' n ^ (l - 1))).comp (algebraMap (LevelWeightDiamondAlgebra _ c n) (AbstractLevelHeckeAlgebra _ c n)) =
          (g n).comp (algebraMap (LevelWeightDiamondAlgebra _ c n) (AbstractLevelHeckeAlgebra _ c n)) :=
        RingHom.ext fun s => by rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, pow_fix (τ' n) (hτS n)]
      rw [e]; exact hgn.1
    · obtain ⟨P, f, u, hP, hf, hu, -, hT⟩ := hdat n w
      obtain ⟨-, ψ, hψ1, hψ2, a1, ha1⟩ := hFn.2.2.2.1 w.1 w.2
      have hs1 : HasSatakeParameters₂ w.1 φ1 a1 := ⟨ψ, hψ1, hψ2, ha1⟩
      have ea := hB hIns K1 D.N φ1 φ (η ^ i) hN hopen hcu1 hφ htw w.1 P f a1 a hP hf hs1 ha
      have hg1 := hgn.2 w j a1 hj hjN hs1
      have hsc : g n (sc _ c n u) = (u : Ql B.p) := hgn.1.1.1 u
      have hζ : (u : Ql B.p) ^ (l - 1) = B.iC.symm (((η ^ i) f⁻¹ : ℂˣ) : ℂ) := by
        rw [hu, ← map_pow, ← Units.val_pow_eq_pow_val, MonoidHom.pow_apply, MonoidHom.pow_apply, map_inv,
          unit_id i hl2 (eta_pow cyc η hη f)]
      rw [RingHom.comp_apply, pow_T (τ' n) (hτS n) w u hT, map_mul, map_pow, hsc, hg1, ea, esymm_scale, mul_comm j,
        pow_mul, hζ, ← map_pow, ← map_mul]
      congr 1
      ring
  have hlz := hlimz _ hev
  have hlg : IsLim (z.comp Θ) g := by
    intro t
    have h := hlz (Θ t)
    have e : ∀ n, ((g n).comp (τ' n ^ (l - 1))) ((Θ t) n) = g n (t n) := by
      intro n
      have h1 : (Θ t) n = τ' n (t n) := hat t n
      have h2 : τ' n ^ (l - 1) * τ' n = RingHom.id _ := by
        rw [← pow_succ, Nat.sub_add_cancel hl.one_lt.le, hpow]
      rw [RingHom.comp_apply, h1]
      have h3 := congrArg (fun r : AbstractLevelHeckeAlgebra _ c n →+* AbstractLevelHeckeAlgebra _ c n => r (t n)) h2
      simp only [RingHom.coe_mul, Function.comp_apply, RingHom.id_apply] at h3
      rw [h3]
    simpa only [e, RingHom.comp_apply] using h
  exact ⟨χ0, hχ0, hold1, g, hold1.2.mono fun n hFn => ⟨hFn, hg n hFn⟩, hlg⟩

end ArtinGaloisProofs.TwistedPointSystem
