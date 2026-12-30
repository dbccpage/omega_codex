import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.ChainsOfFields
set_option autoImplicit false
open NumberField Filter ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open DworkFamily.St (Fld Gal AbsGaloisRat cyc)
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.ModelStandingSituation
open ArtinGalois.Fam (Base Datum Lies PlaceLiesAbove)

variable {B : Base} {Δ : ArtinSoluble.Main.Data B} {c : ArtinGalois.Fam.Coef B} {G : ArtinSoluble.Main.Ground Δ c}

theorem p_mem {F : Fld} [NumberField F] {p : ℕ} {P : Ideal ArtinSoluble.AlgebraicIntegers₃} {s : RamanujanSelberg.Pl F} (hP : Lies P s)
    (h : (p : 𝓞 F) ∈ s.asIdeal) : (p : ArtinSoluble.AlgebraicIntegers₃) ∈ P := by
  rw [← hP.2, Ideal.under_def, Ideal.mem_comap, map_natCast] at h
  exact h

theorem under_place {K : Fld} [NumberField K] (v : ArtinSoluble.QPlace) : ∃ w : RamanujanSelberg.Pl K, Lies v.ideal w := by
  have h : (v.ideal.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) v.ideal
  exact ⟨⟨v.ideal.under (𝓞 K), h.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField h (NumberField.RingOfIntegers.not_isField K)⟩, v.isMaximal, rfl⟩

theorem smul_pPlaces (g : 𝔾 B.p) (w : Place B.p) : g • w ∈ pPlaces B.p ↔ w ∈ pPlaces B.p := by
  have e : (g • w).char = w.char := (Place.char_eq_iff.2 ⟨g, rfl⟩).symm
  show _ = _ ↔ _ = _
  rw [e]

theorem cyc_le (S : ArtinSoluble.R.Setting B.p) {K : Fld} (h : ∀ g, g ∈ S.K ↔ toAbsoluteGalois B.p g ∈ Gal K) : cyc B.p ≤ K := by
  refine IntermediateField.adjoin_le_iff.2 fun z (hz : z ^ B.p = 1) => ?_
  refine (InfiniteGalois.fixedField_fixingSubgroup K).le fun s => ?_
  have h1 := S.eps_K (ofAbsGaloisRat B.p s.1) ((h _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact s.2))
  show (MulSemiringAction.toRingAut GQ Qb s.1) z = z
  rw [cyclotomicCharacter.spec B.p (n := 1) _ z (by rw [pow_one]; exact hz)]
  have h2 : PadicInt.toZModPow 1 (eps B.p (ofAbsGaloisRat B.p s.1) : ℤ_[B.p]) = 1 := by
    have k : (eps B.p (ofAbsGaloisRat B.p s.1) : ℤ_[B.p]) - 1 ∈ RingHom.ker (PadicInt.toZMod (p := B.p)) := by
      rw [RingHom.mem_ker, map_sub, h1, map_one, sub_self]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, ← pow_one (B.p : ℤ_[B.p]),
      ← PadicInt.ker_toZModPow 1, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at k
    exact k
  have h3 : PadicInt.toZModPow 1
      (cyclotomicCharacter Qb B.p (MulSemiringAction.toRingAut GQ Qb s.1) : ℤ_[B.p]) = 1 := by
    have e : eps B.p (ofAbsGaloisRat B.p s.1) = cyclotomicCharacter Qb B.p (MulSemiringAction.toRingAut GQ Qb s.1) := by
      show cyclotomicCharacter Qb B.p (MulSemiringAction.toRingAut GQ Qb (toAbsoluteGalois B.p (ofAbsGaloisRat B.p s.1))) = _
      rw [toAbsGaloisRat_ofAbsGaloisRat]
    rw [← e]; exact h2
  have : Fact (1 < B.p ^ 1) := ⟨by simpa using B.fp.out.one_lt⟩
  rw [h3, ZMod.val_one, pow_one]

theorem setting_primeSet_eq {S : ArtinSoluble.R.Setting B.p} (hseed : G.D.S0p) (f : G.Fits S) : S.pR = ArtinGalois.Fam.FamilyThroughAnchor.SR G.D := by
  ext w
  constructor
  · intro hw
    obtain ⟨a, v, rfl⟩ := w.exists_eq_smul_ofSeq
    obtain ⟨s, hs⟩ := LimitField.exists_ofSeq S.K a⁻¹
    rw [inv_inv] at hs
    let v' : ℕ → QPlace := fun m => s⁻¹ m • v m
    let g : 𝔾 B.p := a * ofSeq B.p s
    have e : a • Place.ofSeq B.p v = g • Place.ofSeq B.p v' := by
      show _ = (a * ofSeq B.p s) • Place.ofSeq B.p fun m => s⁻¹ m • v m
      rw [← Place.ofSeq_smul, smul_smul, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    have hgF : g ∈ S.F := S.K_le_F hs
    have hgK : g ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D := (f.K g).1 hs
    rw [e] at hw ⊢
    rcases hw with hw | hw
    · have hc : Germ.ofFun (fun m => (v' m).char) = (Germ.const B.p : NatHyperfilter.Germ ℕ) :=
        ((Place.char_ofSeq v').symm.trans ((smul_pPlaces g _).1 hw))
      have key : ∀ᶠ n in NatHyperfilter, ∃ s : G.D.S0, Lies (v' n).ideal s.1 := by
        filter_upwards [Germ.coe_eq.1 hc] with n hn
        obtain ⟨w, hl⟩ := under_place (K := G.D.F) (v' n)
        refine ⟨⟨w, (hseed w).2 ?_⟩, hl⟩
        rw [← hl.2, Ideal.under_def, Ideal.mem_comap, map_natCast, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
        exact (ringChar.spec _ _).2 (dvd_of_eq hn)
      obtain ⟨t, ht⟩ := Ultrafilter.eventually_exists_iff.1 key
      obtain ⟨n₀, hn₀⟩ := ht.exists
      classical
      refine ⟨g, fun n => if Lies (v' n).ideal t.1 then v' n else v' n₀, hgK, ?_, .inl ⟨t.1, t.2, fun n => ?_⟩⟩
      · rw [Place.ofSeq_congr (ht.mono fun n hn => (if_pos hn : (if Lies (v' n).ideal t.1 then v' n else v' n₀) = v' n))]
      · dsimp only; split_ifs with h; exacts [h, hn₀]
    · have hw' : Place.ofSeq B.p v' ∈ S.R := by
        simpa using S.R_primeSet.stable g⁻¹ (inv_mem hgF) _ hw
      exact ⟨g, v', hgK, rfl, .inr ((f.R v').1 hw')⟩
  · rintro ⟨g, v, hg, rfl, hv⟩
    have hgF : g ∈ S.F := S.K_le_F ((f.K g).2 hg)
    rcases hv with ⟨s, hs, hl⟩ | hv
    · refine .inl ((smul_pPlaces g _).2 ((Place.char_ofSeq v).trans (Germ.coe_eq.2 (.of_forall fun n => ?_))))
      exact CharP.ringChar_of_prime_eq_zero B.fp.out
        (Ideal.Quotient.eq_zero_iff_mem.2 (p_mem (hl n) ((hseed s).1 hs)))
    · exact .inr (S.R_primeSet.stable g hgF _ ((f.R v).2 hv))

end ArtinGaloisProofs.ModelStandingSituation

open ArtinGaloisProofs.ModelStandingSituation in
theorem ArtinGalois.ReachedChainsBrauerSetting.brSetC_holds : ArtinGalois.ReachedChainsBrauerSetting.BrSetC := by
  unfold ArtinGalois.ReachedChainsBrauerSetting.BrSetC
  intro B Bz Δ c G M
  have f := M.fits
  have hp : M.S.pR = ArtinGalois.Fam.FamilyThroughAnchor.SR G.D := setting_primeSet_eq G.seed.2.1 f
  have hG : ∀ g, g ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D ↔ g ∈ M.S.K := fun g => (f.K g).symm
  refine ⟨cyc_le M.S f.K, rfl, ⟨M.base.ι, M.base.E⟩, SetLike.ext fun g => f.K g, hp, rfl, ?_⟩
  refine ⟨(f.F _).1 M.S.c_mem_F, fun h => M.S.c_notMem_E ((f.E _).2 h), ?_, ?_, fun h hh => ?_⟩
  · simp
  · exact (hG _).2 (M.S.Kω_le_K (proPKer_le M.S.Kω.isOpen M.S.c_sq))
  · have hK := (hG h).1 hh
    refine (hG _).2 ?_
    simpa using mul_mem (M.S.c_central h (M.S.K_le_F hK)) hK
