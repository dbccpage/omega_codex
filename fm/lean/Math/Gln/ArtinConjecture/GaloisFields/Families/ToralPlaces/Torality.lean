import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.BaseChangeConverse
import Gln.ArtinConjecture.GaloisFields.Families.ToralPlaces.Representatives
import Gln.ArtinConjecture.GaloisFields.Families.ToralPlaces.DiamondCongruences
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.PrimeDegreeTower
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor F0 Axis FiniteOrderDiamondBase Slice CanP)
open DworkFamily.St (Fld Gal)
open LocalCorrespondence (lf WD)
namespace ArtinGaloisProofs.PlacewiseTorality

variable [CanP] {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {a : Axis A 𝓕} {b : FiniteOrderDiamondBase D c} {Bz : ArtinSoluble.Z.Base J.p}

theorem ovR {i : Fin D.r} {v : ℕ → QPlace} (h : ∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.Lies (v n).ideal (D.q i n)) :
    ArtinGalois.Fam.OvR D i fun n => wpl D.K (v n) :=
  h.mono fun n hn => ⟨(v n).ideal, (v n).isMaximal, rfl, hn.2⟩

theorem toral_of_isBase (h8 : ArtinGalois.Fam.BlockPolynomialsStatement) (hS : D.S0p) (hN : D.N = J.p) (hB : ArtinGalois.ZW.Fits Bz) (Sl : Slice a b)
    (X : Family Bz (LimitField.ofField _ D.K) Sl.Λ) (hX : ArtinGalois.ZW.IsBase Sl X) :
    ∀ w ∈ X.S₀, w ∉ pPlaces J.p → X.Toral w := by
  intro w hw hp
  obtain ⟨i, v, ⟨g, hg, hgv⟩, hv⟩ := above hS (L := LimitField.ofField _ D.K) le_rfl (hX.level ▸ hw) hp
  obtain ⟨ar, ε, r, hL⟩ := ArtinSoluble.Z.Form.FC.llc.2.2.1
  have hG : IsFieldSeq (LimitField.ofField J.p D.K).toSubgroup fun _ : ℕ => D.K.fixingSubgroup := fun s =>
    toGQ_ofSeq_mem_iff_eventually ⟨D.K.fixingSubgroup, D.K.fixingSubgroup_isOpen⟩ s
  obtain ⟨τ, hτ, htau⟩ := exists_tauSeq hG v
  choose u du hu using fun n => sumAt (K := D.K) (n := D.N) Bz.ι (v n) hL (τ n) (hτ n)
  obtain ⟨δ, hδ, hpt⟩ := core h8 hB Sl X hX i (fun n => wpl D.K (v n)) (ovR hv) hL u du
  let e : Fin D.N ≃ Fin X.N := finCongr (hN.trans hX.rank.symm)
  refine ⟨?_, v, τ, fun j => δ (e.symm j), ⟨g, hg, hgv⟩, .of_forall fun n => (hτ n).1, htau,
    fun j => hδ _, fun y hy => ?_⟩
  · have hp' : Place.ofSeq J.p v ∉ pPlaces J.p := by rw [← hgv, ArtinGaloisProofs.rk5_h.smul_pPlaces]; exact hp
    have := (deep (L := LimitField.ofField _ D.K) le_rfl hp' hv).smul (inv_mem hg)
    rwa [← hgv, inv_smul_smul] at this
  obtain ⟨χ, x, Fs, U, -, hev, hlim⟩ := hpt y hy
  have hne : ∀ n, ∃ γ : Fin X.N → GQ → ℂ_[J.p], (ArtinGalois.ZW.IsOf (X.π y n) (Fs n) ∧
      (∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r (wpl D.K (v n)) (Fs n) V ∧ WD.IsSum (U n) 0 V) ∧ (∀ j, Good Bz.ι (U n j))) →
      ((X.π y n).IsSumAt Bz.ι (v n) γ ∧ ∃ k, ∀ j, ∀ g ∈ (v n).I ⊓ (X.π y n).G, γ j g ^ J.p ^ k = 1) ∧
        ∀ j, γ j (τ n) = Bz.ι ((U n (e.symm j)).ρ (u n) 0 0) := fun n => by
    by_cases hc : ArtinGalois.ZW.IsOf (X.π y n) (Fs n) ∧
      (∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r (wpl D.K (v n)) (Fs n) V ∧ WD.IsSum (U n) 0 V) ∧ (∀ j, Good Bz.ι (U n j))
    · obtain ⟨h1, ⟨V, hV, hs⟩, h3⟩ := hc
      obtain ⟨γ, hγ⟩ := hu n (Fs n) _ h1 (U n) V hV hs h3 X.N e
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose γ hγ using hne
  have hall := hev.mono fun n h => hγ n ⟨h.1, h.2.2.1, h.2.2.2⟩
  exact ⟨γ, hall.mono fun n h => h.1,
    fun j => (hlim (e.symm j)).congr (hall.mono fun n h => (h.2 j).symm)⟩

theorem reach_of (R : ArtinGalois.ZW.Reached D A) {n : ℕ}
    (h : R.F 0 n = D.K ∧ (∀ i < R.m, ArtinGalois.Data.CycExt (R.e i) (R.F i n) (R.F (i + 1) n))) :
    ArtinGalois.Fam.Reach D.K (R.F R.m n) := by
  suffices ∀ k ≤ R.m, ArtinGalois.Fam.Reach D.K (R.F k n) from this _ le_rfl
  intro k
  induction k with
  | zero => intro; rw [h.1]; exact Relation.ReflTransGen.refl
  | succ k ih => exact fun hk => (ih (by omega)).tail ⟨_, h.2 k (by omega)⟩

theorem seq_le {p : ℕ} [Fact p.Prime] {L : LimitField p} {G G' : ℕ → Subgroup GQ} (h : IsFieldSeq L.toSubgroup G)
    (h' : IsFieldSeq L.toSubgroup G') : ∀ᶠ n in NatHyperfilter, G n ≤ G' n := by
  classical
  let s : ℕ → GQ := fun n => if hn : ∃ g ∈ G n, g ∉ G' n then hn.choose else 1
  have hs : ∀ n, s n ∈ G n := fun n => by
    simp only [s]; split_ifs with hn; exacts [hn.choose_spec.1, one_mem _]
  filter_upwards [(h' s).1 ((h s).2 (.of_forall hs))] with n hn g hg
  by_contra hg'
  have hex : ∃ g ∈ G n, g ∉ G' n := ⟨g, hg, hg'⟩
  simp only [s, dif_pos hex] at hn
  exact hex.choose_spec.2 hn

theorem toral_of_isBaseChangeFamily (h8 : ArtinGalois.Fam.BlockPolynomialsStatement) (hA : ArtinGalois.Fam.BaseChangeTowerProperties) (hS : D.S0p) (hN : D.N = J.p) (hB : ArtinGalois.ZW.Fits Bz)
    (Sl : Slice a b) (X : Family Bz (LimitField.ofField _ D.K) Sl.Λ) (hX : ArtinGalois.ZW.IsBase Sl X)
    (R : ArtinGalois.ZW.Reached D A) (Y : Family Bz R.L Sl.Λ) (hY : ArtinGalois.ZW.IsBaseChangeFamily X R Y)
    (hBB : ∀ χ x Fs, 𝓕.Appr χ x Fs → ∀ᶠ n in NatHyperfilter, letI := R.inst n; ∀ π π' : Form, ArtinGalois.ZW.IsOf π (Fs n) →
      π'.G = Gal (R.F R.m n) → π.IsBC π' → ∃ φ' : RamanujanSelberg.G (R.F R.m n) D.N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ (Fs n) φ' ∧ ArtinGalois.ZW.IsOf π' φ') :
    ∀ w ∈ Y.S₀, w ∉ pPlaces J.p → Y.Toral w := by
  intro w hw hp
  have hle : R.L.toSubgroup ≤ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D :=
    le_of_seq R.seq D.K (R.chain.mono fun n hn =>
      IntermediateField.fixingSubgroup_antitone (ArtinGaloisProofs.HeckePolysInterpolate.reach_le (reach_of R ⟨hn.1, hn.2.1⟩)))
  obtain ⟨i, v, ⟨g, hg, hgv⟩, hv⟩ := above hS hle (hY.level ▸ hw) hp
  obtain ⟨ar, ε, r, hL⟩ := ArtinSoluble.Z.Form.FC.llc.2.2.1
  obtain ⟨τ, hτ, htau⟩ := exists_tauSeq R.seq v
  haveI := R.inst
  haveI : IsTotallyComplex D.K := ArtinGaloisProofs.CyclicTowerPrimeRefinement.totCx_of_le D.hEK
  have hn0 : 0 < D.N := by rw [hN]; exact J.fp.out.pos
  have hnu : ∀ n, ∃ u : (lf (wpl D.K (v n))).W, LocalCorrespondence.LF.deg u = 0 ∧ ∀ (_ : ArtinGalois.Fam.Reach D.K (R.F R.m n))
      (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G (R.F R.m n) D.N → ℂ) (π' : Form),
      ArtinGalois.Fam.IsCuspidalBaseChange₃ φ φ' → ArtinGalois.ZW.IsOf π' φ' → ArtinGalois.Fam.Toral (wpl D.K (v n)) φ →
      ∀ (U : Fin D.N → WD (lf (wpl D.K (v n))) 1) (V : WD (lf (wpl D.K (v n))) D.N),
        ArtinGalois.Aut.HasFiniteLocalParameter r (wpl D.K (v n)) φ V → WD.IsSum U 0 V → (∀ j, Good Bz.ι (U j)) →
      ∀ (m : ℕ) (e : Fin D.N ≃ Fin m), ∃ γ : Fin m → GQ → ℂ_[J.p],
        (π'.IsSumAt Bz.ι (v n) γ ∧ ∃ k, ∀ i, ∀ g ∈ (v n).I ⊓ π'.G, γ i g ^ J.p ^ k = 1) ∧
        ∀ i, γ i (τ n) = Bz.ι ((U (e.symm i)).ρ u 0 0) := fun n => by
    by_cases hR : ArtinGalois.Fam.Reach D.K (R.F R.m n)
    · obtain ⟨u, du, H⟩ := sumAtBC hA (B := J) hn0 hR Bz.ι (v n) hL (τ n) (hτ n)
      exact ⟨u, du, fun _ => H⟩
    · exact ⟨1, by simp [LocalCorrespondence.LF.deg], fun h => absurd h hR⟩
  choose u du hu using hnu
  obtain ⟨δ, hδ, hpt⟩ := core h8 hB Sl X hX i (fun n => wpl D.K (v n)) (ovR hv) hL u du
  let e : Fin D.N ≃ Fin Y.N := finCongr (hN.trans hY.rank.symm)
  refine ⟨?_, v, τ, fun j => δ (e.symm j), ⟨g, hg, hgv⟩, .of_forall fun n => (hτ n).1, htau,
    fun j => hδ _, fun y hy => ?_⟩
  · have hp' : Place.ofSeq J.p v ∉ pPlaces J.p := by rw [← hgv, ArtinGaloisProofs.rk5_h.smul_pPlaces]; exact hp
    have := (deep hle hp' hv).smul (inv_mem hg)
    rwa [← hgv, inv_smul_smul] at this
  obtain ⟨d, -, hd⟩ := hY.d
  obtain ⟨χ, x, Fs, U, hAp, hev, hlim⟩ := hpt y ((hd y).1 hy).1
  have hne : ∀ n, ∃ γ : Fin Y.N → GQ → ℂ_[J.p], ((∃ φ', ArtinGalois.Fam.IsCuspidalBaseChange₃ (Fs n) φ' ∧ ArtinGalois.ZW.IsOf (K := R.F R.m n) (Y.π y n) φ') ∧
      ArtinGalois.Fam.Reach D.K (R.F R.m n) ∧ ArtinGalois.Fam.Toral (wpl D.K (v n)) (Fs n) ∧
      (∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r (wpl D.K (v n)) (Fs n) V ∧ WD.IsSum (U n) 0 V) ∧ (∀ j, Good Bz.ι (U n j))) →
      ((Y.π y n).IsSumAt Bz.ι (v n) γ ∧ ∃ k, ∀ j, ∀ g ∈ (v n).I ⊓ (Y.π y n).G, γ j g ^ J.p ^ k = 1) ∧
        ∀ j, γ j (τ n) = Bz.ι ((U n (e.symm j)).ρ (u n) 0 0) := fun n => by
    by_cases hc : (∃ φ', ArtinGalois.Fam.IsCuspidalBaseChange₃ (Fs n) φ' ∧ ArtinGalois.ZW.IsOf (K := R.F R.m n) (Y.π y n) φ') ∧
      ArtinGalois.Fam.Reach D.K (R.F R.m n) ∧ ArtinGalois.Fam.Toral (wpl D.K (v n)) (Fs n) ∧
      (∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r (wpl D.K (v n)) (Fs n) V ∧ WD.IsSum (U n) 0 V) ∧ (∀ j, Good Bz.ι (U n j))
    · obtain ⟨⟨φ', hbc, hof⟩, hR, htor, ⟨V, hV, hs⟩, h3⟩ := hc
      obtain ⟨γ, hγ⟩ := hu n hR (Fs n) φ' _ hbc hof htor (U n) V hV hs h3 Y.N e
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose γ hγ using hne
  have hyY := Y.field y hy
  have hall : ∀ᶠ n in NatHyperfilter, ((Y.π y n).IsSumAt Bz.ι (v n) (γ n) ∧
      ∃ k, ∀ j, ∀ g ∈ (v n).I ⊓ (Y.π y n).G, γ n j g ^ J.p ^ k = 1) ∧
      ∀ j, γ n j (τ n) = Bz.ι ((U n (e.symm j)).ρ (u n) 0 0) := by
    filter_upwards [hev, R.chain, hY.bc y hy, hBB χ x Fs hAp, seq_le hyY R.seq, seq_le R.seq hyY] with n h hc hbc hbb h1 h2
    exact hγ n ⟨hbb _ _ h.1 (le_antisymm h1 h2) hbc, reach_of R ⟨hc.1, hc.2.1⟩, h.2⟩
  exact ⟨γ, hall.mono fun n h => h.1,
    fun j => (hlim (e.symm j)).congr (hall.mono fun n h => (h.2 j).symm)⟩

end ArtinGaloisProofs.PlacewiseTorality

theorem ArtinGalois.BaseChangeFormConverse.torality_holds : ArtinGalois.BaseChangeFormConverse.ToralPlacesOfBaseChangeConverse := by
  unfold ArtinGalois.BaseChangeFormConverse.ToralPlacesOfBaseChangeConverse
  intro _ h8 hA _ _ hBB J D c A 𝔊 φ0 𝓕 a b Sl Bz hS hcy hΩ hN hB X hX
  exact ⟨ArtinGaloisProofs.PlacewiseTorality.toral_of_isBase h8 hS.2.1 hN hB Sl X hX, fun R Y hY =>
    ArtinGaloisProofs.PlacewiseTorality.toral_of_isBaseChangeFamily h8 hA hS.2.1 hN hB Sl X hX R Y hY fun χ x Fs hAp =>
      hBB J D c A 𝔊 φ0 𝓕 a b Sl Bz hS hcy hΩ hN hB χ x Fs hAp R⟩
