import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.CharacterTransfer
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime ArtinGalois.Fam.HeckeAlgebraTwist ArtinGalois.Fam.TwistedLimitPoints ArtinGaloisProofs.TwistedLimitPoints
open DworkFamily.St (Fld Ql AbsGaloisRat Gal IsFrob Zb)

theorem ArtinGalois.Fam.TwistedLimitPoints.n_join_holds : ArtinGalois.Fam.TwistedLimitPoints.N_join := by
  intro hTwS hTwF
  unfold ArtinGalois.Fam.HeckeAlgebraTwist.TwistMapsLimitPoints
  intro _ hUp hIns hO hS hTow hHeckeBaseChangeHom hfd hff h0 h1 hlim hls hsp B D c A φ0 hseed K1 K2 _ _ h1' h12 h2 l hl hcyc
    hsol φ1 φ2 hd1 hd2 hbc hsat1 hzO L hLν τ τT hτ 𝔊2 hcan T2 x2 hT2 descentField2 η hηo hηK2 hηr Θ hΘ y hy
  have hF : D.F ≤ K1 := (le_sup_right : D.F ≤ B.E ⊔ D.F).trans h1'
  obtain ⟨-, σ, hσ1, hσ2, hσ3⟩ := hΘ
  obtain ⟨⟨χ, hfo, Fs, ⟨f, hev, hlimf⟩, hunr⟩, x', hx'⟩ := hy
  obtain ⟨hτ1, -, hτ3⟩ := hτ
  have hm : 0 < B.p := B.fp.out.pos
  have hσT : ∀ n (w : PlaceOutsideLevel (D.sub K1 h1' (h12.trans h2)) n) (P : Ideal Zb) (f0 : AbsGaloisRat) (hP : Lies P w.1)
      (hf0 : IsFrob K1 P f0) (g : AbstractLevelHeckeAlgebra (D.sub K1 h1' (h12.trans h2)) c n →+* Ql B.p)
      (χ' : Arith (D.sub K1 h1' (h12.trans h2))),
      EvS χ' n (g.comp (algebraMap (LevelWeightDiamondAlgebra (D.sub K1 h1' (h12.trans h2)) c n) (AbstractLevelHeckeAlgebra (D.sub K1 h1' (h12.trans h2)) c n))) → ∀ i,
      g (σ n (T _ c n w i)) = (B.iC.symm (((η ⟨f0, hf0.1⟩)⁻¹ : ℂˣ) : ℂ)) ^ i * g (T _ c n w i) := by
    intro n w P f0 hP hf0 g χ' hevs i
    have hzm : B.iC.symm (((η ⟨f0, hf0.1⟩)⁻¹ : ℂˣ) : ℂ) ∈ Oof B c.Ep := hzO _ (zeta_pow _ (hηr _))
    rw [hσ3 n w i P ⟨f0, hf0.1⟩ ⟨_, hzm⟩ hP hf0 rfl, map_mul]
    congr 1
    have := hevs.1.1 (⟨_, hzm⟩ ^ i)
    simpa [sc] using this
  have hk : ∀ᶠ n in NatHyperfilter₂, ∀ (χ' : Arith (D.sub K1 h1' (h12.trans h2))) (g : AbstractLevelHeckeAlgebra (D.sub K1 h1' (h12.trans h2)) c n →+* Ql B.p),
      χ'.Lev n → EvS χ' n (g.comp (algebraMap (LevelWeightDiamondAlgebra (D.sub K1 h1' (h12.trans h2)) c n) (AbstractLevelHeckeAlgebra (D.sub K1 h1' (h12.trans h2)) c n))) →
      (g.comp (σ n)).comp (τ n) = g.comp (τ n) := by
    filter_upwards [hτ3] with n hn χ' g hlev hevs
    obtain ⟨hpow, hevf⟩ := hn
    apply hk_eq hO (τ n) (σ n) g
    · intro s
      have e0 : EvF n χ' 0 g := ⟨hevs, fun w i a _ _ h => absurd h (sat_zero hm w.1 a)⟩
      have hcs : (g.comp (σ n)).comp (algebraMap (LevelWeightDiamondAlgebra (D.sub K1 h1' (h12.trans h2)) c n) (AbstractLevelHeckeAlgebra (D.sub K1 h1' (h12.trans h2)) c n)) =
          g.comp (algebraMap (LevelWeightDiamondAlgebra (D.sub K1 h1' (h12.trans h2)) c n) (AbstractLevelHeckeAlgebra (D.sub K1 h1' (h12.trans h2)) c n)) :=
        RingHom.ext fun s => by simp [hσ2 n s]
      have e0σ : EvF n χ' 0 (g.comp (σ n)) := ⟨hcs ▸ hevs, fun w i a _ _ h => absurd h (sat_zero hm w.1 a)⟩
      have hc : ∀ gg, ((arithTr (h2 := h1'.trans h12) (h2' := h2) χ').μ gg.1 : Ql B.p) * (arithTr (h2 := h1'.trans h12) (h2' := h2) χ').δ gg.2 =
          χ'.μ (L.ν gg).1 * χ'.δ (L.ν gg).2 := by
        intro gg; rw [hLν gg]; rfl
      have hsv : ∀ (w' : PlaceOutsideLevel (D.sub K2 (h1'.trans h12) h2) n) (w : PlaceOutsideLevel (D.sub K1 h1' (h12.trans h2)) n) e a',
          LiesOverWithResidueDegree w'.1 w.1 e → SatAt w'.1 (0 : RamanujanSelberg.G K2 B.p → ℂ) a' →
          ∃ a, SatAt w.1 (0 : RamanujanSelberg.G K1 B.p → ℂ) a ∧ a' = a.map (· ^ e) :=
        fun _ _ _ a' _ h => absurd h (sat_zero hm _ a')
      have E1 := hevf χ' (arithTr χ') 0 0 g hlev hc hsv e0
      have E2 := hevf χ' (arithTr χ') 0 0 (g.comp (σ n)) hlev hc hsv e0σ
      have hu := (((hS B (D.sub K2 (h1'.trans h12) h2) c).2.2.1 (arithTr χ')).2 n hlev).1
      have := hu.unique E2.1 E1.1
      exact congrArg (fun h => h s) this
    · intro w'
      obtain ⟨P, hP⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies w'.1
      have := hP.1
      obtain ⟨f0, hf0⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_frob (ArtinGaloisProofs.DescentsExistUnique.lies_place_under (K := K1) P)
      obtain ⟨f2, hf2⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_frob hP
      obtain ⟨d, hq, hηd⟩ := eta_pow A hF h12 h2 η hηK2 hP.1 hf0 hf2
      have hw0 : ¬ (D.sub K1 h1' (h12.trans h2)).LiesAbovePlaceSet₂
          (↑(D.sub K1 h1' (h12.trans h2)).S0 ∪ (D.sub K1 h1' (h12.trans h2)).AuxiliaryPlaceSet₂ n) (ArtinGaloisProofs.DescentsExistUnique.plU K1 P) :=
        not_in_below hF w'.2 hP (ArtinGaloisProofs.DescentsExistUnique.lies_place_under P)
      refine ⟨⟨_, hw0⟩, d, _, hpow w' ⟨_, hw0⟩ d ⟨⟨P, hP.1, hP.2, rfl⟩, ?_⟩, zeta_pow _ hηd,
        hσT n ⟨_, hw0⟩ P f0 (ArtinGaloisProofs.DescentsExistUnique.lies_place_under P) hf0 g χ' hevs⟩
      rw [ArtinGaloisProofs.DescentsExistUnique.norm_lies hP, ArtinGaloisProofs.DescentsExistUnique.norm_lies (ArtinGaloisProofs.DescentsExistUnique.lies_place_under P), hq]
  have hnz : ∀ᶠ n in NatHyperfilter₂, n ≠ 0 :=
    (Filter.eventually_cofinite_ne 0).filter_mono (Filter.hyperfilter_le_cofinite)
  have htw : ∀ᶠ n in NatHyperfilter₂, ∃ φ' : RamanujanSelberg.G K1 B.p → ℂ, IsForm n χ φ' ∧ EvF n χ φ' ((f n).comp (σ n)) ∧
      Off (D.sub K1 h1' (h12.trans h2)) n φ' := by
    filter_upwards [hev, hunr, hnz] with n hn hoff hn0
    obtain ⟨hform, hevF⟩ := hn
    obtain ⟨φ', htw⟩ := hTwS hUp hIns hO hS B D c A φ0 hseed K1 K2 h1' h12 h2 l hl hcyc η hηo hηK2 hηr n χ (Fs n)
      hn0 hfo hform hoff
    refine ⟨φ', hTwF hUp hIns hO hS B D c A φ0 hseed K1 K2 h1' h12 h2 l hl hcyc η hηo hηK2 hηr n χ (Fs n) hn0 hfo
      hform hoff φ' htw, ⟨?_, ?_⟩, ?_⟩
    · have hcs : ((f n).comp (σ n)).comp (algebraMap (LevelWeightDiamondAlgebra (D.sub K1 h1' (h12.trans h2)) c n)
          (AbstractLevelHeckeAlgebra (D.sub K1 h1' (h12.trans h2)) c n)) =
          (f n).comp (algebraMap (LevelWeightDiamondAlgebra (D.sub K1 h1' (h12.trans h2)) c n) (AbstractLevelHeckeAlgebra (D.sub K1 h1' (h12.trans h2)) c n)) :=
        RingHom.ext fun s => by simp [hσ2 n s]
      exact hcs ▸ hevF.1
    · intro w i a' hi hiN hsat'
      have hoffw : ¬ (D.sub K1 h1' (h12.trans h2)).LiesAbovePlaceSet₂
          ((D.sub K1 h1' (h12.trans h2)).P ∪ (D.sub K1 h1' (h12.trans h2)).AuxiliaryPlaceSet₂ n) w.1 :=
        fun ⟨v, hv, hov⟩ => w.2 ⟨v, hv.imp (fun h => ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub h) id, hov⟩
      obtain ⟨P, hP⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies w.1
      obtain ⟨f0, hf0⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_frob hP
      obtain ⟨a, ha, rfl⟩ := (htw.2.2.2 w.1 hoffw P ⟨f0, hf0.1⟩ hP hf0 a').1 hsat'
      rw [RingHom.comp_apply, hσT n w P f0 hP hf0 (f n) χ hevF.1 i, hevF.2 w i a hi hiN ha, esymm_mul]
      simp only [map_mul, map_pow]
      ring
    · intro w hw
      obtain ⟨P, hP⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies w
      obtain ⟨f0, hf0⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_frob hP
      obtain ⟨a, ha⟩ := hoff w hw
      exact ⟨_, (htw.2.2.2 w hw P ⟨f0, hf0.1⟩ hP hf0 _).2 ⟨a, ha, rfl⟩⟩
  classical
  let Fs' : ℕ → RamanujanSelberg.G K1 B.p → ℂ := fun n =>
    if h : ∃ φ' : RamanujanSelberg.G K1 B.p → ℂ, IsForm n χ φ' ∧ EvF n χ φ' ((f n).comp (σ n)) ∧
      Off (D.sub K1 h1' (h12.trans h2)) n φ' then h.choose else Fs n
  have hFs' : ∀ᶠ n in NatHyperfilter₂, IsForm n χ (Fs' n) ∧ EvF n χ (Fs' n) ((f n).comp (σ n)) ∧
      Off (D.sub K1 h1' (h12.trans h2)) n (Fs' n) := by
    filter_upwards [htw] with n h
    simp only [Fs', dif_pos h]
    exact h.choose_spec
  have hbc' : (y.comp Θ).comp τT = y.comp τT := by
    ext t
    have l1 := hlimf (Θ (τT t))
    have l2 := hlimf (τT t)
    refine tendsto_nhds_unique (l1.congr' ?_) l2
    filter_upwards [hk, hev] with n hkn hn
    have e := congrArg (fun g => g (t n)) (hkn χ (f n) hn.1.2.1 hn.2.1)
    simp only [RingHom.comp_apply] at e
    show f n ((Θ (τT t)) n) = f n ((τT t) n)
    rw [show (Θ (τT t)) n = σ n ((τT t) n) from hσ1 _ n, show (τT t) n = τ n (t n) from hτ1 t n]
    exact e
  refine ⟨⟨⟨χ, hfo, Fs', ⟨fun n => (f n).comp (σ n), ?_, ?_⟩, ?_⟩, x', by rw [hbc']; exact hx'⟩, hbc'⟩
  · filter_upwards [hFs'] with n h
    exact ⟨h.1, h.2.1⟩
  · intro t
    refine (hlimf (Θ t)).congr fun n => ?_
    show f n ((Θ t) n) = f n (σ n (t n))
    rw [show (Θ t) n = σ n (t n) from hσ1 t n]
  · filter_upwards [hFs'] with n h
    exact h.2.2
