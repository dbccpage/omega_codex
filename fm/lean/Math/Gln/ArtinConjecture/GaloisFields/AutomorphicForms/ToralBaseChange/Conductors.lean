import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.LevelIdeals
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Matrix
open DworkFamily.St (Fld Qb Ql Zb)
open ArtinGalois.Fam
open LocalCorrespondence (WD LF Ext)
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerPrimeRefinement

theorem sum_one {x : LF} {n : ℕ} {V : WD x n} {U U' : Fin n → WD x 1} (h : WD.IsSum U 0 V) (h' : WD.IsSum U' 0 V)
    {g : x.W} (hg : ∀ j, (U' j).ρ g 0 0 = 1) : ∀ j, (U j).ρ g 0 0 = 1 := by
  obtain ⟨J', hJ', hJw', -⟩ := ArtinGaloisProofs.f42.sum_mat h'
  obtain ⟨J', rfl⟩ := hJ'
  have h1 : V.ρ g = 1 := by
    have e := hJw' g
    rw [show (fun k => (U' k).ρ g 0 0) = fun _ => (1 : ℂ) from funext hg, Matrix.diagonal_one, mul_one] at e
    have := congrArg (· * J'⁻¹.val) e
    simpa [mul_assoc] using this
  obtain ⟨J, hJ, hJw, -⟩ := ArtinGaloisProofs.f42.sum_mat h
  obtain ⟨J, rfl⟩ := hJ
  intro j
  have e := hJw g
  rw [h1, one_mul] at e
  have h2 := congrArg (J⁻¹.val * ·) e
  simp only [← mul_assoc, Units.inv_mul, one_mul] at h2
  have h3 := congrFun (congrFun h2 j) j
  simpa using h3.symm

theorem v_one {x : LF} {b : x.K} (h : Valued.v (b - 1) < 1) : Valued.v b = 1 := by
  have := Valuation.map_one_add_of_lt (Valued.v : Valuation x.K _) h
  rwa [add_sub_cancel] at this

theorem iC_dl_lg_one {B : Base} {D : Datum B} (χ : Arith D) (i : Fin D.r) (n : ℕ) :
    B.iC (χ.dl i n (Multiplicative.toAdd (D.lg i n 1))) = 1 := by
  have : NeZero (B.p ^ n) := ⟨pow_ne_zero n B.fp.out.ne_zero⟩
  simp [Arith.dl]

theorem hasU_withLevel {B : Base} {D : Datum B} {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hf : IsForm n χ φ)
    (J : Ideal (𝓞 D.F)) (hJ : J ≠ ⊥) (hle : ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ x ∈ J, ∃ y ∈ D.nn,
      Valued.v (baseToCompletion w (x : D.F)) ≤ Valued.v (baseToCompletion w (y : D.F))) :
    HasLevelFixedVector (withLevel D J hJ) φ := by
  obtain ⟨ψ, h1, h2, h3⟩ := hf.2.2.2.2.1
  refine ⟨ψ, h1, h2, fun w hw k hk => h3 w hw k ⟨hk.1, hk.2.1, fun i j => ?_⟩⟩
  obtain ⟨x, hx, hle'⟩ := hk.2.2 i j
  obtain ⟨y, hy, hxy⟩ := hle w hw x hx
  exact ⟨y, hy, hle'.trans hxy⟩

theorem toral_of {A : Fld} [NumberField A] {n : ℕ} {φ : RamanujanSelberg.G A n → ℂ} (ht : TorAll φ) : ∀ w, Toral w φ :=
  fun w ar ε r hA V hV => by
    obtain ⟨U, hU, -⟩ := ht w ar ε r hA V hV
    exact ⟨U, hU⟩

theorem toKw_ne_zero {B : Base} {D : Datum B} (w : RamanujanSelberg.Pl D.K) {x : D.F} (hx : x ≠ 0) : baseToCompletion w x ≠ 0 := fun h =>
  hx ((IntermediateField.inclusion D.hFK).injective (((algebraMap D.K (w.adicCompletion D.K)).injective
    (h.trans (map_zero _).symm)).trans (map_zero _).symm))

set_option maxHeartbeats 800000 in
theorem levels (hL : L3a) (hI : BaseChangeIsobaricSum) (hJ : BaseChangeLocallyExact) (hs : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (hB : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) (hC : LocalCorrespondence.LLC)
    (hV : InLev) (B : Base) (D : Datum B) [IsTotallyComplex D.K] (K' : Fld) [NumberField K'] (hK : D.K ≤ K')
    (hT : CycTower D.K K') (R : Finset (RamanujanSelberg.Pl D.F)) (hR : ∀ v ∈ R, v ∉ D.S0) :
    ∃ V : ∀ w : RamanujanSelberg.Pl K', Subgroup (GL (Fin D.N) (w.adicCompletion K')),
      (∀ w, IsOpen (V w : Set (GL (Fin D.N) (w.adicCompletion K'))) ∧ IsCompact (V w : Set (GL (Fin D.N) (w.adicCompletion K')))) ∧
      ∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G K' D.N → ℂ), ↑R ⊆ D.AuxiliaryPlaceSet₂ n → IsForm n χ φ → TorAll φ →
        IsCuspidalWeakBaseChange₂ D K' hK φ φ' → ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ', ψ ≠ 0 ∧ ∀ w : RamanujanSelberg.Pl K', LiesAbovePlaceSet D K' ((↑D.S0 \ D.P) ∪ ↑R) w →
          ∀ k ∈ V w, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g := by
  obtain ⟨x0, hx0, hx00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot D.hnn
  have hx0F : (x0 : D.F) ≠ 0 := by simpa using hx00
  have hfinD : {u : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) u}.Finite := by
    refine ((D.S0.finite_toSet).biUnion fun v _ => finite_places_over₅ D.hFK v).subset ?_
    rintro u ⟨v, hv, ho⟩
    exact Set.mem_biUnion (show v ∈ (D.S0 : Set _) from hv.1) ho
  choose m0 hm0 using fun u : RamanujanSelberg.Pl D.K => exp_small ((map_ne_zero (Valued.v : Valuation (u.adicCompletion D.K) _)).2
    (toKw_ne_zero u hx0F))
  let m := hfinD.toFinset.sup m0
  let J := lvl D D.S0 m
  have hJne : J ≠ ⊥ := lvl_ne D D.S0 m
  have hle : ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ x ∈ J, ∃ y ∈ D.nn,
      Valued.v (baseToCompletion w (x : D.F)) ≤ Valued.v (baseToCompletion w (y : D.F)) := fun w hw x hx => by
    obtain ⟨v, ⟨hvS, hvP⟩, ho⟩ := hw
    refine ⟨x0, hx0, (pow_small D.hFK ho (lvl_mem hx hvS hvP)).trans (le_trans ?_ (hm0 w))⟩
    have := Finset.le_sup (f := m0) (hfinD.mem_toFinset.2 ⟨v, ⟨hvS, hvP⟩, ho⟩)
    rw [WithZero.exp_le_exp]; omega
  obtain ⟨x1, hx1, hx10⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJne
  have hx1F : (x1 : D.F) ≠ 0 := by simpa using hx10
  have loc : ∀ w : RamanujanSelberg.Pl K', LiesAbovePlaceSet D K' ((↑D.S0 \ D.P) ∪ ↑R) w → ∃ k : ℕ, ∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ)
      (φ' : RamanujanSelberg.G K' D.N → ℂ), ↑R ⊆ D.AuxiliaryPlaceSet₂ n → IsForm n χ φ → TorAll φ → IsCuspidalWeakBaseChange₂ D K' hK φ φ' → ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r →
      ∀ V U, ArtinGalois.Aut.HasFiniteLocalParameter r w φ' V → WD.IsSum U 0 V → ∀ g j, LocalCorrespondence.LF.deg g = 0 →
        Valued.v ((a (LocalCorrespondence.lf w) g : (LocalCorrespondence.lf w).K) - 1) ≤ WithZero.exp (-(k : ℤ)) → ((U : Fin D.N → WD (LocalCorrespondence.lf w) 1) j).ρ g 0 0 = 1 := by
    intro w hw
    obtain ⟨v, hvZ, hov⟩ := hw
    obtain ⟨u, f, hu⟩ := exists_liesOverWithResidueDegree hK w
    obtain ⟨v', f', hv'⟩ := exists_liesOverWithResidueDegree D.hFK u
    obtain rfl : v' = v := place_below_unique₂ (D.hFK.trans hK) (place_over_trans₃ D.hFK hv'.1 hu.1) hov
    let _ : Algebra D.F D.K := (IntermediateField.inclusion D.hFK).toRingHom.toAlgebra
    obtain ⟨e0, he0⟩ : ∃ e0 : Ext (LocalCorrespondence.lf v') (LocalCorrespondence.lf u), e0.Over := by
      rw [← under_of_over₂ D.hFK hv'.1]
      exact hC.2.1.2.2 D.F D.K u
    obtain ⟨e, he⟩ : ∃ e : Ext (LocalCorrespondence.lf u) (LocalCorrespondence.lf w), EOv e := by
      let _ : Algebra D.K K' := (IntermediateField.inclusion hK).toRingHom.toAlgebra
      have := hC.2.1.2.2 D.K K' w
      rw [under_of_over₂ hK hu.1] at this
      obtain ⟨e, he⟩ := this
      exact ⟨e, extOver_of_over hK e he⟩
    obtain ⟨cv, hcv⟩ : ∃ c : (LocalCorrespondence.lf v').K, Valued.v c = WithZero.exp (-1 : ℤ) := by
      obtain ⟨π, hπ⟩ := v'.valuation_exists_uniformizer D.F
      exact ⟨(π : v'.adicCompletion D.F), by rw [← hπ]; exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v' π⟩
    have hcv0 : cv ≠ 0 := fun h => by rw [h, map_zero] at hcv; exact WithZero.exp_ne_zero hcv.symm
    have hcv1 : Valued.v cv < 1 := by rw [hcv, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
    obtain ⟨k1, hk1⟩ := exists_valued_nm_sub_one_le e (c := baseToCompletion u (x1 : D.F)) (toKw_ne_zero u hx1F)
    obtain ⟨k2, hk2⟩ := exists_valued_nm_sub_one_le e0 hcv0
    obtain ⟨c2, hc2⟩ : ∃ c2 : (LocalCorrespondence.lf u).K, Valued.v c2 ≤ WithZero.exp (-((k2 + 1 : ℕ) : ℤ)) ∧ c2 ≠ 0 := by
      obtain ⟨π, hπ⟩ := u.valuation_exists_uniformizer D.K
      have hp : Valued.v ((π : u.adicCompletion D.K)) = WithZero.exp (-1 : ℤ) := by
        rw [← hπ]; exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' u π
      refine ⟨(π : u.adicCompletion D.K) ^ (k2 + 1), le_of_eq ?_, fun h => ?_⟩
      · rw [map_pow, hp, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
      · have h' := pow_eq_zero_iff (by omega : k2 + 1 ≠ 0) |>.1 h
        rw [h', map_zero] at hp
        exact WithZero.exp_ne_zero hp.symm
    obtain ⟨k3, hk3⟩ := exists_valued_nm_sub_one_le e hc2.2
    refine ⟨max k1 k3, fun n χ φ φ' hRn hf ht hb a ε r hA V U hVp hU g j hg hga => ?_⟩
    obtain ⟨⟨φ'', hn, hc, hP, hφ⟩, -, -, -⟩ := clause_one hL hI hJ hs hB hC B D K' hK hT n χ φ φ' hf ht hb
    obtain ⟨u0, e1, V0, hou, he1, hV0, hU0⟩ := below_chain hL hC hs hφ ht hc hA w V (hP.symm.parF_of_sameSatakeParametersAE hVp)
    obtain rfl : u = u0 := place_below_unique₂ hK hu.1 hou
    obtain ⟨T, hTs, -⟩ := ht u a ε r hA V0 hV0
    obtain ⟨U', hU', hr⟩ := hU0 T hTs
    refine sum_one hU hU' (fun i => ?_) j
    obtain ⟨g0, hg0, -⟩ := hC.2.1.2.1 _ _ e1 g
    rw [hr i g g0 hg0]
    have hdeg : LocalCorrespondence.LF.deg g0 = 0 := ArtinGaloisProofs.DegreeOneTowerBaseChange.im_deg0 hC e1 hg0 hg
    have hga1 : Valued.v ((a (LocalCorrespondence.lf u) g0 : (LocalCorrespondence.lf u).K) - 1) ≤ Valued.v (baseToCompletion u (x1 : D.F)) := by
      rw [artin_eq_nm_of_im hC hA e1 hg0, extensionNorm_congr (extension_eq_on_completion hK he1 he)]
      refine hk1 _ (hga.trans ?_)
      rw [WithZero.exp_le_exp]; omega
    rcases hvZ with hS | hvR
    · have key := (hV B (withLevel D J hJne) φ hφ (fun v hv => lvl_supp D D.S0 m hv) (toral_of ht)).1
        (hasU_withLevel hf J hJne hle) a ε r hA u ⟨v', hS, hv'.1⟩ V0 T hV0 hTs g0 i
      exact key ⟨x1, hx1, hga1⟩ hdeg
    · have hga3 : Valued.v ((a (LocalCorrespondence.lf u) g0 : (LocalCorrespondence.lf u).K) - 1) ≤ WithZero.exp (-((k2 + 1 : ℕ) : ℤ)) := by
        rw [artin_eq_nm_of_im hC hA e1 hg0, extensionNorm_congr (extension_eq_on_completion hK he1 he)]
        refine le_trans (hk3 _ (hga.trans ?_)) hc2.1
        rw [WithZero.exp_le_exp]; omega
      have hvn := hRn (show v' ∈ (R : Set _) from hvR)
      simp only [Datum.AuxiliaryPlaceSet₂] at hvn
      split_ifs at hvn with hn0
      · exact absurd hvn (Set.notMem_empty _)
      obtain ⟨i0, rfl⟩ := hvn
      have hb1 : Valued.v ((a (LocalCorrespondence.lf u) g0 : (LocalCorrespondence.lf u).K)) = 1 := v_one (hga3.trans_lt (by
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega))
      have hnm : Valued.v (e0.nm (a (LocalCorrespondence.lf u) g0 : (LocalCorrespondence.lf u).K) -
          algebraMap D.F ((D.q i0 n).adicCompletion D.F) ((1 : 𝓞 D.F) : D.F)) < 1 := by
        rw [show (((1 : 𝓞 D.F)) : D.F) = 1 from rfl, map_one]
        refine lt_of_le_of_lt (hk2 _ (hga3.trans ?_)) hcv1
        rw [WithZero.exp_le_exp]; omega
      obtain ⟨V0', hd1, hd2⟩ : ∃ V0', (PlaceLiesAbove u (D.qt i0 n) → V0' = V0) ∧ (¬ PlaceLiesAbove u (D.qt i0 n) → WD.IsDual V0 V0') := by
        by_cases hA' : PlaceLiesAbove u (D.qt i0 n)
        · exact ⟨V0, fun _ => rfl, fun h => absurd hA' h⟩
        · obtain ⟨V1, hd0⟩ := dual_ex hTs
          exact ⟨V1, fun h => absurd h hA', fun _ => hd0⟩
      obtain ⟨W, hW, hWb⟩ := hf.2.2.2.2.2.2 i0 u hn0 hv'.1 a ε r hA V0 V0' hV0 hd1 hd2
      have hW1 : ∀ l, (W l).ρ g0 0 0 = 1 := fun l => by
        by_cases hl : l.val < B.b + 1
        · have := ArtinGaloisProofs.DegreeOneTowerBaseChange.rho_one ((hWb e0 he0 l).1 hl).1.2 hdeg
          simp [this]
        · have := ((hWb e0 he0 l).2 (not_lt.1 hl)).1 (a (LocalCorrespondence.lf u) g0) 1 1 hb1 (by simp) hnm g0 rfl
          rw [this, iC_dl_lg_one]
      by_cases hA' : PlaceLiesAbove u (D.qt i0 n)
      · rw [hd1 hA'] at hW
        exact sum_one hTs hW hW1 i
      · exact sum_one hTs (sum_dual (hd2 hA') hW) (fun l => by rw [weilDeligneCharInv_apply, hW1 l, inv_one]) i
  let S := D.S0 ∪ R
  have hSP : ∀ v, v ∈ (↑D.S0 \ D.P) ∪ (↑R : Set (RamanujanSelberg.Pl D.F)) ↔ v ∈ S ∧ v ∉ D.P := by
    intro v
    simp only [S, Set.mem_union, Set.mem_diff, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨Or.inl h1, h2⟩
      · exact ⟨Or.inr h, fun hp => hR v h (D.hS0 v (P_over_p D hp))⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr h1
  have hfin : {w : RamanujanSelberg.Pl K' | LiesAbovePlaceSet D K' ((↑D.S0 \ D.P) ∪ ↑R) w}.Finite := by
    refine ((S.finite_toSet).biUnion fun v _ => finite_places_over₅ (D.hFK.trans hK) v).subset ?_
    rintro w ⟨v, hv, ho⟩
    exact Set.mem_biUnion (show v ∈ (S : Set _) from ((hSP v).1 hv).1) ho
  choose kk hkk using loc
  let k := hfin.toFinset.attach.sup fun w => kk w.1 (hfin.mem_toFinset.1 w.2)
  let J' := lvl D S k
  have hJ'ne : J' ≠ ⊥ := lvl_ne D S k
  let D' := upper D K' hK S Finset.subset_union_left J' hJ'ne
  obtain ⟨y0, hy0, hy00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ'ne
  have hy0F : (y0 : D.F) ≠ 0 := by simpa using hy00
  refine ⟨fun w => Ball w D.N (Valued.v (algebraMap K' (w.adicCompletion K')
    (IntermediateField.inclusion (D.hFK.trans hK) (y0 : D.F)))),
    fun w => ball_open_compact w D.N (toKw_ne_zero (D := D') w hy0F), ?_⟩
  intro n χ φ φ' hRn hf ht hb
  obtain ⟨⟨φ'', hn, hc, hP, hφ⟩, ht', -, -⟩ := clause_one hL hI hJ hs hB hC B D K' hK hT n χ φ φ' hf ht hb
  have hφ' : IsAlmostSphericalCuspForm φ' := by
    obtain ⟨h1, h2, hw⟩ := hb
    exact ⟨h2, sph_of_weak hK hn h1 h2 hw⟩
  obtain ⟨ψ, hψ, hψ0, hfix⟩ := (hV B D' φ' hφ' (fun v hv => lvl_supp D S k hv) (toral_of ht')).2 (by
    intro a ε r hA w hw V U hVp hU g j ⟨x, hx, hga⟩ hg
    obtain ⟨v, hv, ho⟩ := hw
    have hw' : LiesAbovePlaceSet D K' ((↑D.S0 \ D.P) ∪ ↑R) w := ⟨v, (hSP v).2 hv, ho⟩
    refine hkk w hw' n χ φ φ' hRn hf ht hb a ε r hA V U hVp hU g j hg (hga.trans ?_)
    refine (pow_small (D.hFK.trans hK) ho (lvl_mem (D := D) hx hv.1 hv.2)).trans ?_
    have : kk w hw' ≤ k := Finset.le_sup (f := fun w : hfin.toFinset => kk w.1 (hfin.mem_toFinset.1 w.2))
      (Finset.mem_attach _ ⟨w, hfin.mem_toFinset.2 hw'⟩)
    rw [WithZero.exp_le_exp]; omega)
  refine ⟨ψ, hψ, hψ0, fun w hw l hl g => ?_⟩
  obtain ⟨v, hv, ho⟩ := hw
  refine hfix w ⟨v, (hSP v).1 hv, ho⟩ l ⟨fun i j => hl.1.1 i j, fun i j => hl.1.2 i j, fun i j => ⟨y0, hy0, hl.2 i j⟩⟩ g

end ArtinGaloisProofs.CyclicTowerPrimeRefinement
