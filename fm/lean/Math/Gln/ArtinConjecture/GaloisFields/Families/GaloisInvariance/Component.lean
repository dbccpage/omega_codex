import Gln.ArtinConjecture.GaloisFields.Parts.Part04
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.DescentGaloisAction
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

theorem part1 [CanP] (hUp : Up) (hIns : AutomorphicInputs) (hS : WeightRingProperties) (hTow : BaseChangeTowerProperties) (h130 : DescendedOldformExists) (h63u : SimplePointUniqueComponent)
    {B : Base} {D : Datum B} {c : Coef B} (A : F0 D) {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (hA : Seed A c φ0)
    {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) {l : ℕ}
    (hcyc : ArtinGalois.Data.CycExt l K1 K2) (hsol : Sol K2 D.K) {φ1 : RamanujanSelberg.G K1 D.N → ℂ} {φ2 : RamanujanSelberg.G K2 D.N → ℂ}
    (hφ1 : A.IsDesc K1 φ1) (hbc : IsCuspidalBaseChange₃ φ1 φ2) (𝔊2 : Loci (D.sub K2 (h1.trans h12) h2) c) (hcan : Canon 𝔊2)
    (T : Cmp (D.sub K2 (h1.trans h12) h2) c) (x : T.A →+* Ql B.p) (hT : ArtinGalois.Fam.SubfieldDescentStep.T2Data 𝔊2 φ2 T x)
    {g : AbsGaloisRat} (hg1 : g ∈ Gal K1) : ∀ t t', ActRel g t t' → T.π t' = T.π t := by
  obtain ⟨hyp456, -, -⟩ := h130 B D A c φ0 hA K2 (h1.trans h12) h2 hsol
  obtain ⟨H, C, rfl, hC, -⟩ := hUp.spec B _ c 𝔊2 hyp456 hcan
  obtain ⟨hcomp, ⟨χ, hor, hpt⟩, -, -, -, hinj, -, -⟩ := hT
  obtain ⟨-, ⟨lm, lsurj, hlm⟩, -⟩ := hS B (D.sub K2 (h1.trans h12) h2) c
  obtain ⟨Φ, hΦa, hΦt⟩ := ArtinGaloisProofs.FamilyInductionStep.lift_cmp lm hlm T
  have hXI : (ArtinGaloisProofs.F8F_rec.base lm hlm).OccurringPointsIdeal C ≤ RingHom.ker Φ := by
    intro u hu
    rw [Bse.OccurringPointsIdeal, Submodule.mem_sInf] at hu
    have := hu (RingHom.ker ((algebraMap T.A (FractionRing T.A)).comp Φ))
      ⟨FractionRing T.A, inferInstance, (algebraMap T.A (FractionRing T.A)).comp Φ, rfl, ?_⟩
    · rw [RingHom.mem_ker, RingHom.comp_apply] at this
      exact RingHom.mem_ker.2 (IsFractionRing.injective T.A (FractionRing T.A) (this.trans (map_zero _).symm))
    · have e : ((algebraMap T.A (FractionRing T.A)).comp Φ).comp (ArtinGaloisProofs.F8F_rec.base lm hlm).incl = T.gen := by
        ext t; simp [Cmp.gen, hΦt]
      rw [e]; exact hcomp.1
  let Φ' : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* T.A := Ideal.Quotient.lift _ Φ (fun u hu => hXI hu)
  have hΦ' : ∀ u, Φ' (Ideal.Quotient.mk _ u) = Φ u := fun u => Ideal.Quotient.lift_mk _ _ _
  let y : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* Ql B.p := x.comp Φ'
  have hQ : (RingHom.ker Φ').IsPrime := RingHom.ker_isPrime Φ'
  obtain ⟨Q', hQ'min, hQ'le⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal _) ≤ RingHom.ker Φ')
  have hpt' : (ArtinGaloisProofs.F8F_rec.base lm hlm).pt C y = x.comp T.π := by
    ext t
    show x (Φ' (Ideal.Quotient.mk _ ((ArtinGaloisProofs.F8F_rec.base lm hlm).incl t))) = x (T.π t)
    rw [hΦ', hΦt]
  have hμ : IsOfFinOrder χ.μ := by rw [hor.1]; exact IsOfFinOrder.one
  have hold : IsOldFormLimitPoint χ (x.comp T.π) φ2 := hpt.1
  have hsimp : C.Simple (D.sub K2 (h1.trans h12) h2).β ((ArtinGaloisProofs.F8F_rec.base lm hlm).pt C y) := by
    rw [hpt']
    have hov := ArtinGaloisProofs.f2_21xa.overS_of_isOldFormLimitPoint hS hold hμ
    have hocc := ArtinGaloisProofs.F8F_rec.occ_beta_of_limOf C hUp.occurringPointsClosed₂ hC χ _ (fun _ => φ2) hμ hold.2
    obtain ⟨-, -, h3⟩ := hUp.f72 B _ c H C hC χ _ hor.2 hμ hov hocc
    exact (h3 φ2 hbc.2.1 hbc.2.2.2.1 (ArtinGaloisProofs.f2_21xa.sysF_of_isOldFormLimitPoint hold)).2.2.1
  have hinv : InvAt g ((ArtinGaloisProofs.F8F_rec.base lm hlm).pt C y) := by
    rw [hpt']; exact invAt_of_isConstantSequenceLimitPoint hIns hTow A hA.2.1 h1 h12 h2 hcyc hφ1 hbc C hC hμ hold hg1
  have hQy : Q' ≤ RingHom.ker y := fun u hu => by
    have h0 : Φ' u = 0 := hQ'le hu
    show x (Φ' u) = 0
    rw [h0, map_zero]
  have hQinj : Function.Injective ((Ideal.Quotient.mk Q').comp
      (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C))) := by
    intro a a' e
    have e3 : ∀ a, Φ' (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a) =
        algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T.A a := fun a => hΦa a
    have e2 : Φ' (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a) =
        Φ' (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a') := by
      have hm : algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a -
          algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a' ∈ Q' := by
        rw [← Ideal.Quotient.eq]; exact e
      have h0 := hQ'le hm
      rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h0
      exact h0
    exact hinj ((e3 a).symm.trans (e2.trans (e3 a')))
  have hgK := galK_sub_of_mem_gal D h1 h12 h2 hcyc hg1
  have hgkF : g ∈ Gal (D.sub K2 (h1.trans h12) h2).kF := gal_le h1 hg1
  obtain ⟨-, -, -, hact⟩ := h63u B _ c H C hC (ArtinGaloisProofs.F8F_rec.base lm hlm) (Ql B.p) y hsimp Q' hQ'min hQy hQinj
  intro t t' hr
  have e := hact g hgkF hgK hinv t t' hr
  let ψ : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ Q' →+* T.A := Ideal.Quotient.lift Q' Φ' (fun u hu => hQ'le hu)
  have e' := congrArg ψ e
  have k : ∀ s, ψ (Ideal.Quotient.mk Q' (Ideal.Quotient.mk _ ((ArtinGaloisProofs.F8F_rec.base lm hlm).incl s))) = T.π s :=
    fun s => (Ideal.Quotient.lift_mk _ _ _).trans ((hΦ' _).trans (hΦt s))
  exact (k t').symm.trans (e'.trans (k t))

end ArtinGaloisProofs.DescentGaloisAction
