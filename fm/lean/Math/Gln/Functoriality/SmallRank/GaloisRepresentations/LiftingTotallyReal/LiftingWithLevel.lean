import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTotallyReal.MonodromyStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.PairedSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.LevelRaising
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.Y.IharaSystemWithLevel
open AutomorphyLifting.X AutomorphyLifting.X.RegularTypeLocalLiftingData
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem setupL (hP : PatchingLocalProducts) (hS : AutomorphyLifting.Y.IharaSystemAnyWeightWithLevel) (hU : TameInertiaUnipotent) (hB : HodgeBoxRingLocalType) (hTD : TameTaylorWilesSystems.T.TameRingSpecialFibreDimension) (hChi : TameTaylorWilesSystems.T.Chi)
    (hTG : TameTaylorWilesSystems.T.TameGal) (hG : E.GaloisRepresentationExistsEveryRank) (a : ℕ) : ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K]
    (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin a → ℤ) (π' : Cusp K (Fin a)) (R' : Rep a (Ol l)) (Y : TameTypeData l a)
    (T₁ : Finset (Ideal Zb)) (lo hi : ℤ) (R₀ : Rep a (Ol l)), C < l → IsParahoricFormOfWeight K ι wt π' R' Y → IsRepresentativesOverEll l K T₁ →
    CongruentFormsCrystallineInBox K ι wt (red R') T₁ lo hi → IsRep (Gal K) R₀ → (∀ g ∈ Gal K, red R₀ g = red R' g) → ExY Y R₀ →
    Cov l K (T₁ ∪ Y.T) (Y.U K) ∧ ∃ p : PatchedData ι wt R' Y T₁ lo hi, ∀ z, ∃ π : Cusp K (Fin a), IsUnitaryConjSelfDual π ∧ π.Wt wt ∧
      IsAttachedHalfExponent π ι (hf a) ((p.M₀ true).r z) ∧ ∀ P ∈ Y.T, HasParahoricFixedVector π P (Y.n P) := by
  obtain ⟨C, hC⟩ := hS a
  refine ⟨C + a + 2, fun l _ K _ ι wt π' R' Y T₁ lo hi R₀ hl hk hRp hBx hr hred hex => ?_⟩
  have hY := hk.ok
  have hla : a < l := by omega
  have h2 : l ≠ 2 := by omega
  have fK : FiniteDimensional ℚ K := hk.rg.fd.1.fd
  obtain ⟨hT1, hT2, hT3⟩ := hRp
  have hTr := representatives_union hY hT1 hT2
  have hCov := covers_union hY hT2 hT3
  refine ⟨hCov, ?_⟩
  have hTm : ∀ P ∈ T₁ ∪ Y.T, P.IsMaximal ∧ (P ∈ Y.U K ∨ (l : Zb) ∈ P) := fun P hP =>
    ⟨hTr.1 P hP, (Finset.mem_union.1 hP).elim (fun h => .inr (hT2 P h)) fun h => .inl (T_U h)⟩
  have hne : (T₁ ∪ Y.T).Nonempty := by
    obtain ⟨P, hP, hlP⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
    obtain ⟨P', h', -⟩ := hT3 P hP hlP
    exact ⟨P', Finset.mem_union_left _ h'⟩
  have hBoxT : CongruentFormsCrystallineInBox K ι wt (red R') (T₁ ∪ Y.T) lo hi := fun π σ a1 a2 a3 a4 a5 P hP hlP => by
    rcases Finset.mem_union.1 hP with h | h
    · exact hBx π σ a1 a2 a3 a4 a5 P h hlP
    · exact (hY.dv.ne P (T_U h) hlP).elim
  obtain ⟨polarization_condition, hunr⟩ := galois_polarisation_and_unramified_of_Kn hG hk
  obtain ⟨E₀, fE₀, hE₀⟩ := hC l K ι wt π' R' Y (T₁ ∪ Y.T) lo hi (by omega) hk Finset.subset_union_right hCov hBoxT
  obtain ⟨E₀', hle, fE₀', hmem⟩ := exists_finiteDimensional_ge_mem E₀ fE₀ (Y.T.biUnion fun P => Finset.univ.image (Y.c P))
  obtain ⟨E, hle1, fE, hE₁⟩ := exists_coefficientField_forall_adequate_large hk.rg.fd hk.rg.one h2 hk.att.1 polarization_condition hunr hk.big hY.dv
    (fun P m h => (hk.bf.ell P m h).1) hTr hCov hTm hne E₀' fE₀'
  obtain ⟨hRes, hAdq, hLar⟩ := hE₁ E le_rfl fE
  obtain ⟨d, M₀, hSys, hKn, hOut⟩ := hE₀ E (hle.trans hle1) hRes
  have lc : ∀ P : ↥(T₁ ∪ Y.T), ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (Jf Jt D : Ideal Rv.R) (g : Rv.R) (e : ℕ)
      (Ex : Pt Rv → Prop), Lc (K := K) ι wt Y lo hi P.1 (red R') Rv ρv Jf Jt D g e Ex := by
    rintro ⟨P, hPT⟩
    have hlK : loc K P ≤ Gal K := inf_le_right
    have ov : Over E (loc K P) (red R') := ⟨hRes.ovr.1.mono hlK, let ⟨N, f, s⟩ := hRes.ovr.2.1;
      ⟨N, f, fun g hg => s g (hlK hg)⟩, fun g hg => hRes.ovr.2.2 g (hlK hg)⟩
    by_cases hlP : (l : Zb) ∈ P
    · obtain ⟨Rv, ρv, Jf, Jt, D, g, Ex, h⟩ := exists_localLiftingData_over_ell hB fE ι wt lo hi fK (Y := Y) (hTm P hPT).1 hlP
        (fun h => hY.dv.ne P (T_U h) hlP) (hLar P hPT hlP) ov
      exact ⟨Rv, ρv, Jf, Jt, D, g, _, Ex, h⟩
    · have hYP : P ∈ Y.T := (Finset.mem_union.1 hPT).resolve_left fun h => hlP (hT2 P h)
      obtain ⟨Rv, ρv, Jf, Jt, D, g, Ex, h⟩ := exists_localLiftingData_of_exact hU hTG hTD hChi fE ι wt lo hi fK hY (hTm P hPT).1 hlP hYP hla ov
        (fun j => ⟨Y.c P j, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hle1 (hmem _ (Finset.mem_biUnion.2
          ⟨P, hYP, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)), by
            have h1 := (hY.root P hYP j).2
            calc ‖Y.c P j‖ = ‖(Y.c P j - 1) + 1‖ := by rw [sub_add_cancel]
              _ ≤ max ‖Y.c P j - 1‖ ‖(1 : Ql l)‖ := IsUltrametricDist.norm_add_le_max _ _
              _ ≤ 1 := max_le h1.le (by rw [norm_one])⟩⟩) (fun j => rfl)
        (R₀ := R₀) ⟨hr.mono inf_le_right, fun g hg => hred g hg.2⟩ (hex P hYP).1 (hex P hYP).2
      exact ⟨Rv, ρv, Jf, Jt, D, g, _, Ex, h⟩
  choose Rv ρv Jf Jt Dd gv e Ex hLc using lc
  obtain ⟨g, h, R, f, x, φ, ψ, hcop, hgh, hMod, hkill, hcong, hpt, hfin⟩ :=
    hP l a E (kp K) K (T₁ ∪ Y.T) (red R') Bool (LocalConditionPoints K ι wt Y lo hi) d M₀ Rv ρv
      (fun b P => if b then Jt P else Jf P) hRes hAdq hSys (fun P => (hLc P).univ) fun b P => (hLc P).cut b
  refine ⟨⟨E, fE, d, M₀, Rv, ρv, Jf, Jt, Dd, gv, e, Ex, hLc, g, h, R, f, x, φ, ψ, hcop,
    le_trans (Nat.add_le_add_left (sum_e fK hTr (fun P hP hl => (hk.bf.ell P (hTm P hP).1 hl).1) e
      fun P => (hLc P).upper_bound₂) g) hgh, fun k => (hMod k).1, by simpa using (hMod false).2,
    by simpa using (hMod true).2, hkill true, fun r i j => hcong true false r i j,
    fun σ hσ => ?_, hKn, fun z => let ⟨π, c1, c2, c3, _⟩ := hOut z; ⟨π, c1, c2, c3⟩⟩, hOut⟩
  obtain ⟨y, h1, h2'⟩ := hpt σ hσ
  exact ⟨y, h1, h2' true⟩

end AutomorphyLifting.Y.IharaSystemWithLevel
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace AutomorphyLifting.Y.IharaSystemWithLevel
open AutomorphyLifting.X AutomorphyLifting.X.IharaSystemAnyWeightLocal
open AutomorphyLifting.E
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.HeckeEigensystems
open AutomorphyLifting.E.UnitaryLevelSystemAllRanks (isAttachedHalfExponent_of_iso_of_unitary inDefiniteUnitaryRange_of_conjSelfDualSphericalInert)
noncomputable section

theorem iharaSystemAnyWeightWithLevel_of_freeBaseChange (hUD : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hAO : AutOfW) (hO : AutomorphyLifting.E.T.Out0) (hG4 : G4W)
    (hF : TameTaylorWilesSystems.T.FinIdx) (hU : TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : TameTaylorWilesSystems.T.Jac) (hPs : TameTaylorWilesSystems.T.Psi) (hAt : AutomorphyLifting.E.At) (hG : BaseChangeAndInduction.Glob)
    (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter) (hLo : PolarisedDeformation.K.Lo) : AutomorphyLifting.Y.IharaSystemAnyWeightWithLevel := by
  intro a
  obtain ⟨C₁, hC₁⟩ := hG4 a
  refine ⟨C₁, ?_⟩
  intro l _ K _ ι wt π' R' Y T lo hi hLg hk hYT hCov hH
  have hBf := hk.bf
  have hOk := hk.ok
  have ha : 0 < a := lt_trans zero_lt_one hk.rg.one
  have hfk : FiniteDimensional ℚ K := inferInstance
  have hu : π'.Unitary := hk.rg.conjSelfDual₂.1
  let Q : Finset (Pl K) := Y.T.attach.image fun P => (PolarisedDeformation.pt K P.1 (hOk.reps.1 P.1 P.2)).v
  have qm : ∀ P ∈ Y.T, ∃ w ∈ Q, Ov w P := fun P hP =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨P, hP⟩), UnitaryFormTowers.liesOver_place₂ _⟩
  have qo : ∀ w ∈ Q, ∃ P ∈ Y.T, Ov w P := fun w hw => by
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨P.1, P.2, UnitaryFormTowers.liesOver_place₂ _⟩
  choose β χ ζ N hζ ht hv hb hfx using fun w : Pl K => loc_data' hk w
  obtain ⟨𝒢, -, -, h𝒢⟩ := hUD l a K ι hk.rg.one hBf
  obtain ⟨𝒟⟩ := h𝒢 wt (AutomorphyLifting.AdmissibleWeightFixedVector.wtOk_of_conjSelfDual hk.rg.conjSelfDual₂ hk.wt)
  obtain ⟨E₁, hE₁, hρ₁⟩ := 𝒢.int
  obtain ⟨E₂, hE₂, hξ₂⟩ := 𝒟.int
  have hE₃ : FiniteDimensional ℚ_[l] (E₁ ⊔ E₂ : Cf l) := IntermediateField.finiteDimensional_sup E₁ E₂
  obtain ⟨E₀, hE₃₀, hE₀, hζE, hE₀'⟩ := exists_field K hfk hk.att.1 (E₁ ⊔ E₂) hE₃ (Q.image ζ) (2 ^ a)
  refine ⟨E₀, hE₀, fun E hE hRes => ?_⟩
  have hfE := hRes.fd
  have up : ∀ {E' : Cf l} {x : Ql l}, E' ≤ E₁ ⊔ E₂ → x ∈ OE E' → x ∈ OE E := fun h hx => by
    have := LocalLiftingRing.mem_coefficientRing_iff.1 hx
    exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE (hE₃₀ (h this.1)), this.2⟩
  have hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E := fun g i j => up le_sup_left (hρ₁ g i j)
  have hξE : ∀ u ∈ 𝒢.U, ∀ i j, 𝒟.ξ u i j ∈ OE E := fun u hu i j => up le_sup_right (hξ₂ u hu i j)
  have hpw : ∀ w j y, (χ w j y) ^ l ^ N w = 1 := fun w j y => by
    obtain ⟨n, e⟩ := hv w j y
    rw [e, ← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have h : P2 ι wt π' R' Y T Q β χ := ⟨hk, hOk, hYT, hCov, qm, qo, ht,
    fun w j y => RootOfUnityCharacter₂.close_one (hpw w j y), fun w j y => ⟨_, hpw w j y⟩, hb, hRes.reps⟩
  have hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E := fun w hw j y => by
    obtain ⟨n, e⟩ := hv w j y
    refine LocalLiftingRing.mem_coefficientRing_iff.2 ⟨?_, (RootOfUnityCharacter₂.norm_root (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) (hpw w j y)).le⟩
    rw [e]
    exact pow_mem (hE (hζE _ (Finset.mem_image_of_mem _ hw))) n
  have hsm := small_par 𝒢 E Q (fun w hw => h.gdQ hw) (BlockParahoricSubgroup β) (fun w _ => h.anyWeight_principalCongruence_le_parahoricLevel hF w) hk.idx
  obtain ⟨D', hDi, hDp, hη⟩ := hAO l a K ι T 𝒢 wt 𝒟 Q (BlockParahoricSubgroup β) E hk.rg.one hk.bf.fd
    (fun P hP ho => (h.placesHypothesis_anyWeight P hP ho).2) hRes.reps.1 hfE hρE hξE hsm fun w hw => h.gdQ hw
  have hAd : ∀ k, Nonempty (PairedModuleDataAnyWeight 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k)) := fun k => by
    obtain ⟨τ, 𝒜, e, hτ, hx⟩ := hη (ηk β χ E k) (h.anyWeight_admissible_parahoricLevel hF hm k (Finset.Subset.refl Q))
    exact ⟨⟨τ, 𝒜, e, hτ, fun x => (hx x).1, fun x => (hx x).2⟩⟩
  let A : ∀ k, PairedModuleDataAnyWeight 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k) := fun k => (hAd k).some
  obtain ⟨y₀, hg₀, hy₀⟩ := 𝒟.desc π' ⟨hk.rg.conjSelfDual₂, hk.wt, fun P hP hn => hk.sph P hP fun e => hn (hOk.dv.spl P e)⟩
  have hglob := 𝒟.glob y₀ Q (BlockParahoricSubgroup β) (fun w g => (ηk β χ E true w g : Ql l)) hg₀ (h.anyWeight_admissible_parahoricLevel hF hm true (Finset.Subset.refl Q))
    (fun w hw => ?_) (fun w hgd hap => ?_)
  rotate_left
  · rw [hy₀]
    obtain ⟨v, hv0, hvf⟩ := hfx w (qo w hw)
    refine UnitaryFormTowers.iso_ne_bot hv0 hvf _ fun g => ?_
    rw [ηk_true]; simp
  · rw [hy₀]
    obtain ⟨P, hP⟩ := S1.exists_liesOver₂ w
    obtain ⟨h1, h2⟩ := hk.sph P hP.1 fun e => e fun P₁ hP₁ s => by
      obtain ⟨w₁, hw₁, o₁⟩ := qm P₁ hP₁
      exact hap w₁ hw₁ P P₁ hP o₁ (UnitaryFormTowers.same_symm s)
    rwa [S1.place_eq_of_over hP h1] at h2
  set x₀ := (A true).e.symm y₀
  have hex : (A true).e x₀ = y₀ := (A true).e.apply_symm_apply y₀
  have hocc : (A true).𝒜.OccursAtLevel ∅ 0 1 x₀ := (pairedModule_occurs_empty_iff hDp (A true) x₀).2 (by rw [hex]; exact hglob)
  have hIrrK : Irr (Gal K) (red R') := hk.big.1.mono inf_le_left
  have hAx : IsAttachedHalfExponent π' ι (hf a) ((A true).𝒜.r x₀) := by
    have := 𝒟.att y₀ hg₀; rw [(A true).hr, hex]; rwa [hy₀] at this
  obtain ⟨-, hgi, hri⟩ := ((hAt l a K ι π' (hf a) R').2 ha hu hk.att).2.2.2.1 _ hAx
  have hIso₀ := hgi (TensorProductLifting.irr_gen hIrrK)
  obtain ⟨X, hX⟩ := hri hIrrK
  have hCg : HasSameResidualTraces K (red R') ((A true).𝒜.r x₀) := cg_conj X hX fun _ _ => rfl
  obtain ⟨hE₀a, hE₀b⟩ := hE₀' E hE hfE
  obtain ⟨d, M₀, hSys, hM⟩ := sysTy l a E (PolarisedDeformation.kp K) K T (red R') 𝒢.Γ (𝒢.D.levelAtPlaces Q (BlockParahoricSubgroup β)) 𝒢.Δ D' _ Bool
    (fun k => (A k).τ) (fun k => (A k).𝒜) (fun k P σ => ((l : Zb) ∈ P → IsCrystallineWeightsIn a lo hi K P σ) ∧
      (P ∈ Y.T → TameTaylorWilesSystems.JordanTypeEquations (Y.n P) (if k then fun _ => 1 else Y.c P) (gen σ (Y.τ P)).val)) hRes hE₀a hE₀b
    (fun k k' u hu' i j => cong_k h hm A k k' hu' i j)
    (fun k x Q' b' χ' hB hocc' σ hσ hi' P hPT =>
      h.localProperty_of_occurs (fun π R P s b τ r1 r2 r3 => hC₁ l K ι π R P s b τ r1 r2 hBf hLg r3)
        hH hAt hAO hF hO hFm hH1 hBlk hfE hρE hξE hm hDp k (A k) hB hocc' hσ hi' hPT)
    ⟨true, x₀, hocc, hCg⟩
  obtain ⟨h1, h2⟩ := hM true
  refine ⟨d, M₀, sys_mono hSys fun k P σ hσ hS => ⟨hS.1.1, hS.1.2, fun e => ?_⟩, ?_, fun z => ?_⟩
  · subst e
    exact h.lv hF hO hU hJ hPs hSg hG hFm hH1 hBlk hAt hLo hm hDi hDp (A true) hσ hS.2
  · obtain ⟨z, hz⟩ := h2 x₀ hocc hCg
    exact ⟨z, iso_trans hIso₀ (iso_symm hz)⟩
  · obtain ⟨x, hxo, hxi⟩ := h1 z
    have hbs := hSys.base true z
    have hg := pairedModule_good_of_irreducible_reduction (A true) (MinimalSystemOccurrence.irr_lift hIrrK hbs.lift) hxi
    have hm' := 𝒟.mem _ hg
    exact ⟨𝒟.π ((A true).e x), hm'.conjSelfDual₂, hm'.wt, isAttachedHalfExponent_of_iso_of_unitary hAt ha hm'.conjSelfDual₂.1 (𝒟.att _ hg) hbs.lift.1
      (iso_symm ((A true).hr x ▸ hxi)), fun P hP => h.parahoricFixed_of_occurs hF hO hm hDp (A true) adm_nil hxo hg hP⟩

end
end AutomorphyLifting.Y.IharaSystemWithLevel
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.Y
open AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.th3 AutomorphyLifting.X.RegularTypeLocalLiftingData

theorem iharaSystemAnyWeightWithLevel_of (hUD : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hAO : AutOfW) (hO : AutomorphyLifting.E.T.Out0) (hG4 : G4W)
    (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hU : _root_.TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : _root_.TameTaylorWilesSystems.T.Jac) (hPs : _root_.TameTaylorWilesSystems.T.Psi) (hAt : AutomorphyLifting.E.At)
    (hG : BaseChangeAndInduction.Glob) (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hFm : _root_.TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : _root_.TameTaylorWilesSystems.T.H1) (hBlk : _root_.TameTaylorWilesSystems.ParahoricCharacters.IwahoriBlockCharacter)
    (hLo : PolarisedDeformation.K.Lo) : IharaSystemAnyWeightWithLevel :=
  IharaSystemWithLevel.iharaSystemAnyWeightWithLevel_of_freeBaseChange hUD hAO hO hG4 hF hU hJ hPs hAt hG hSg hFm hH1 hBlk hLo

theorem firstLiftingUnipotentWithLevel_of (hP : PatchingLocalProducts) (hS : IharaSystemAnyWeightWithLevel) (hU : TameInertiaUnipotent) (hB : HodgeBoxRingLocalType) (hSV : AutomorphyLifting.T.SuppV) (hTD : TameTaylorWilesSystems.T.TameRingSpecialFibreDimension) (hChi : TameTaylorWilesSystems.T.Chi)
    (hTG : TameTaylorWilesSystems.T.TameGal) (hG : E.GaloisRepresentationExistsEveryRank) (hDL : PerfectRingCohomology.T.DimLe) : AutomorphyLifting.Y.FirstLiftingUnipotentWithLevel := by
  intro a
  obtain ⟨C, hC⟩ := IharaSystemWithLevel.setupL hP hS hU hB hTD hChi hTG hG a
  refine ⟨C, fun l _ K _ ι wt π' R' Y T₁ lo hi hl hk hDualResolutionExact hRp hBx R hTg hExR hsim => ?_⟩
  obtain ⟨hCov, ⟨E, fE, d, M₀, Rv, ρv, Jf, Jt, Dd, gv, e, Ex, lc, g, h, R₁, f, x, φ, ψ, cop, sum, mod, loF, loT, kill,
    cong, pts, kn, out₀⟩, out⟩ := hC l K ι wt π' R' Y T₁ lo hi R' hl hk hRp hBx hk.att.1 (fun _ _ => rfl) hDualResolutionExact
  have fK : FiniteDimensional ℚ K := hk.rg.fd.1.fd
  obtain ⟨polarization_condition, hunr⟩ := galois_polarisation_and_unramified_of_Kn hG hk
  obtain ⟨hT1, hT2, hT3⟩ := hRp
  have gR' : GPt (kp K) K (T₁ ∪ Y.T) (red R') (Fin.elim0 : Fin 0 → Ideal Zb) R' :=
    ⟨⟨hk.att.1, fun _ _ => rfl⟩, polarization_condition, fun P hP' hO _ g hg =>
      hunr P hP' ((hCov P hP').1 hO).1 ((hCov P hP').1 hO).2 g hg⟩
  obtain ⟨y', py', ey'⟩ := pts R' gR'
  have yV : y' ∈ V R₁ (RingHom.ker (ψ true)) := ey'.2 kn
  have yJ : ∀ v, y'.comp (f v) ∈ V (Rv v) (Jt v) := fun v r hr =>
    yV (loT ((le_iSup (fun v => (Jt v).map (f v)) v) (Ideal.mem_map_of_mem _ hr)))
  have inT : ∀ v : ↥(T₁ ∪ Y.T), (l : Zb) ∈ v.1 → v.1 ∈ T₁ := fun v hlv =>
    (Finset.mem_union.1 v.2).resolve_right fun h => hk.ok.dv.ne _ (T_U h) hlv
  have inY : ∀ v : ↥(T₁ ∪ Y.T), (l : Zb) ∉ v.1 → v.1 ∈ Y.T := fun v hlv =>
    (Finset.mem_union.1 v.2).resolve_left fun h => hlv (hT2 _ h)
  have hI : ∀ v, ∃ I : Ideal (Rv v).R, (∀ 𝔭 : Ideal (Rv v).R, 𝔭.IsPrime → Jt v ≤ 𝔭 → (l : (Rv v).R) ∉ 𝔭 →
      y'.comp (f v) ∈ V _ 𝔭 → I ≤ 𝔭) ∧ quotientKrullDim _ (I ⊔ lam _) ≤ e v ∧
      ((l : Zb) ∈ v.1 → ∃ h₀, IsQuot (loc K v.1) (Rv v) (ρv v) (PadicHodge.D.S K K v.1 h₀) I) ∧
      (v.1 ∈ Y.T → I = Dd v) := fun v => by
    by_cases hlv : (l : Zb) ∈ v.1
    · obtain ⟨-, he, -, hz⟩ := (lc v).ell hlv
      obtain ⟨h₀, I, q, -, kdI, hp⟩ := hz _ (yJ v)
      exact ⟨I, hp, by rw [he]; exact kdI, fun _ => ⟨h₀, q⟩, fun h => (hk.ok.dv.ne _ (T_U h) hlv).elim⟩
    · have hYv := inY v hlv
      obtain ⟨-, hu, k1, hch⟩ := (lc v).ty hYv
      have hEx := (hch (y'.comp (f v)) R' (py' v)).2.2 (hDualResolutionExact _ hYv).2
      exact ⟨Dd v, fun 𝔭 hp hJ _ hy => ((hu.2.2.2.2.1 _ (yJ v)).2 hEx).2 𝔭 hp hJ hy,
        (ca1.quotientKrullDim_antitone (sup_le_sup_right hu.2.1 _)).trans k1, fun h => (hlv h).elim, fun _ => rfl⟩
  choose I hI1 hI2 hI3 hI4 using hI
  have SL := hSV l E _ Rv g R₁ f x h d φ (ψ true) Jt I e y' fE cop (mod true) sum loT yV
    (fun v 𝔭 hp hJ hl' hy => .inl (hI1 v 𝔭 hp hJ hl' hy)) hI2
  have reg : ∀ v, (l : Zb) ∈ v.1 → ∀ h₀, IsQuot (loc K v.1) (Rv v) (ρv v) (PadicHodge.D.S K K v.1 h₀) (I v) →
      Regular a v.1 h₀ := fun v hlv h₀ q => by
    obtain ⟨-, he, St, -⟩ := (lc v).ell hlv
    have t : At l K v.1 := ⟨fK, hT1.1 _ (inT v hlv), hlv⟩
    have rp : IsRep (loc K v.1) R' := hk.att.1.mono inf_le_right
    have S' := (q.pts (y'.comp (f v)) R' (py' v)).1 (SL.1 v)
    refine regular_of_typeDimension_maximal fK (fun j hj => PolarisedDeformation.kf.card_clause S'.1 j hj) (BreuilKisin.deformationRing_hypotheses_holds.L.dep a l K v.1 R' h₀ t rp S'.1) ?_
    by_contra hlt
    push Not at hlt
    have bad := (hSV l E _ Rv g R₁ f x h d φ (ψ true) Jt (Function.update I v ⊤) e y' fE cop (mod true) sum loT yV
      (fun w 𝔭 hp hJ hl' hy => ?_) (fun w => ?_)).1 v
    · rw [Function.update_self] at bad
      have : (1 : (Rv v).R) ∈ RingHom.ker (y'.comp (f v) : (Rv v).R →+* Ql l) := bad Submodule.mem_top
      exact one_ne_zero ((map_one (y'.comp (f v) : (Rv v).R →+* Ql l)).symm.trans (RingHom.mem_ker.1 this))
    · by_cases hw : w = v
      · subst hw
        refine .inr (lt_of_le_of_lt ((hDL a l K w.1 E (red R') (Rv w) (ρv w) h₀ (I w) St q).2 𝔭 hp
          (hI1 w 𝔭 hp hJ hl' hy) hl').2 ?_)
        rw [he]; exact_mod_cast hlt
      · rw [Function.update_of_ne hw]
        exact .inl (hI1 w 𝔭 hp hJ hl' hy)
    · by_cases hw : w = v
      · subst hw
        rw [Function.update_self, top_sup_eq]
        have : Subsingleton ((Rv w).R ⧸ (⊤ : Ideal (Rv w).R)) := Ideal.Quotient.subsingleton_iff.2 rfl
        rw [quotientKrullDim, ringKrullDim_eq_bot_of_subsingleton]
        exact bot_le
      · rw [Function.update_of_ne hw]
        exact hI2 w
  obtain ⟨γ, hγ⟩ := lift_iso hTg.iso
  have gR := gpt_cj_of_red_eq hTg hCov hγ
  obtain ⟨yt, pyt, eyt⟩ := pts _ gR
  have yV' : yt ∈ V R₁ (RingHom.ker (ψ true)) := SL.2 yt fun v => by
    by_cases hlv : (l : Zb) ∈ v.1
    · obtain ⟨h₀, q⟩ := hI3 v hlv
      have t : At l K v.1 := ⟨fK, hT1.1 _ (inT v hlv), hlv⟩
      have rp : IsRep (loc K v.1) R' := hk.att.1.mono inf_le_right
      have S' := (q.pts (y'.comp (f v)) R' (py' v)).1 (SL.1 v)
      refine ⟨th2.compIrr t fE (lc v).univ q _ (SL.1 v), mem_comp_of_connected_same_type t fE (lc v).univ q (reg v hlv h₀ q)
        ⟨(isRep_conjRep₂ hTg.rep γ).mono inf_le_right, fun g hg => hγ g hg.2⟩ ⟨rp, fun _ _ => rfl⟩ (pyt v) (py' v) S'.2 S'.1 ?_⟩
      exact BreuilKisin.deformationRing_hypotheses_holds.res fK le_rfl ((iso_conjRep₂ γ R).mono inf_le_right) (Iso.refl _ _) (hsim v.1 (inT v hlv))
    · have hYv := inY v hlv
      rw [hI4 v hYv]
      obtain ⟨-, hu, -, hch⟩ := (lc v).ty hYv
      have yD := ((hu.2.2.2.2.1 _ (yJ v)).2 ((hch (y'.comp (f v)) R' (py' v)).2.2 (hDualResolutionExact _ hYv).2)).1
      have c := hch (yt.comp (f v)) (cj γ R) (pyt v)
      have hty := jordanTypeEquations_conj₂ (H := ⊤) γ (Subgroup.mem_top _) (hExR _ hYv).1
      have hex := (exact_conj_iff (H := ⊤) (n := Y.n v.1) γ (Subgroup.mem_top _)).2 (hExR _ hYv).2
      have yD' := ((hu.2.2.2.2.1 _ (c.1.2 hty)).2 (c.2.2 hex)).1
      have gi := hu.2.2.1
      have eq : Comp _ (Dd v) (y'.comp (f v)) = V _ (Dd v) := Set.Subset.antisymm
        (fun z ⟨Z, zI, _, _, hz⟩ => zI hz) (fun z hz => ⟨V _ (Dd v), subset_rfl, gi, yD, hz⟩)
      rw [eq]
      exact ⟨gi, yD'⟩
  obtain ⟨z, hz⟩ := eyt.1 yV'
  obtain ⟨π, c1, c2, c3, c4⟩ := out z
  exact ⟨π, c1, c2, LiftingCoefficientField.isAttachedHalfExponent_congr_iso c3 hTg.rep ((Iso.gen (iso_conjRep₂ γ R)).trans hz).symm, c4⟩

end AutomorphyLifting.Y

end
end
