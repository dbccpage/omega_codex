import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LiftingDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.IharaAvoidance

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation PolarisedDeformation.th3
set_option linter.unusedSectionVars false

namespace TotallyRealModularity.FontaineLaffaille.c
variable {l : ℕ} [Fact l.Prime]

structure UnramifiedLocalData (K : Fld) (Y : TameTypeData l 2) (P : Ideal Zb) (ρb : Rep 2 (kl l)) {E : Cf l} (Rv : CompleteNoetherianLocalAlgebra E)
    (ρv : Rep 2 Rv.R) (Jf Jt Ix It : Ideal Rv.R) (e : ℕ) : Prop where
  ld : LocalLiftingData₂ K Y P ρb Rv ρv Jf Jt Ix It e
  ptT : ∀ (x : Pt Rv) σ, IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ → Y.S K true P σ → x ∈ V Rv It
  cjT : PointsStableUnderConj (loc K P) Rv ρv (van Rv (V Rv It))
  iaT : ∀ x ∈ V Rv It, _root_.PolarisedDeformation.IharaAvoidanceHypotheses Rv It Ix e x
  neT : (V Rv It).Nonempty → (V Rv Ix).Nonempty

theorem inv_two {M : Multiset ℤ} (h : M.card = 2) : PerfectRingCohomology.inv M ≤ 1 := by
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 h
  unfold PerfectRingCohomology.inv
  rcases lt_trichotomy a b with h | h | h
  · have h' : ¬ b < a := not_lt.2 h.le
    simp [Multiset.insert_eq_cons, h, h']
  · subst h; simp [Multiset.insert_eq_cons, Multiset.filter_singleton]
  · have h' : ¬ a < b := not_lt.2 h.le
    simp [Multiset.insert_eq_cons, h, h']

theorem emb_fin {K : Fld} (fK : FiniteDimensional ℚ K) (P : Ideal Zb) : (PerfectRingCohomology.Emb l K P).Finite := by
  have : Finite (K →+* Ql l) := Finite.of_equiv _ (RingHom.equivRatAlgHom (R := K) (S := Ql l)).symm
  exact Set.toFinite _

theorem dm_two_le_of_card_eq_two {K : Fld} (fK : FiniteDimensional ℚ K) (P : Ideal Zb) (μ : HodgeTateWeightFamily l)
    (h : ∀ j, Induces j P → (μ j).card = 2) :
    PerfectRingCohomology.dm 2 K P μ ≤ 2 ^ 2 + PerfectRingCohomology.deg l K P * (2 * (2 - 1) / 2) := by
  unfold PerfectRingCohomology.dm PerfectRingCohomology.deg
  refine Nat.add_le_add_left ?_ _
  rw [finsum_mem_eq_finite_toFinset_sum _ (emb_fin fK P), Set.ncard_eq_toFinset_card _ (emb_fin fK P)]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun τ hτ => inv_two (h _ ?_)).trans (by simp)
  obtain ⟨j, hj⟩ := (Set.Finite.mem_toFinset (emb_fin fK P)).1 hτ
  exact (Classical.epsilon_spec (p := fun j : Qb →+* Ql l => Induces j P ∧ ∀ a : K, j a = τ a) ⟨j, hj⟩).1

theorem exists_unramifiedLocalData_over_residual_prime (hFL : FontaineLaffailleIrreducibleUnramified) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hDL : PerfectRingCohomology.T.DimLe) (hDE : PerfectRingCohomology.T.DimEq) (hl11 : 11 < l)
    {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) {K : Fld} (fK : FiniteDimensional ℚ K)
    {D : Set (Ideal Zb)} {Y : TameTypeData l 2} {ρb : Rep 2 (kl l)} (hY : Y.Ok K D ρb) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (hPY : P ∉ Y.T) (hdec : Ine P ≤ Gal K) (lar : Large E K P)
    (ov : Over E (loc K P) ρb) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep 2 Rv.R) (Jf Jt Ix It : Ideal Rv.R) (e : ℕ),
      UnramifiedLocalData K Y P ρb Rv ρv Jf Jt Ix It e := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨Rv, ρv, u⟩ := Q.a.univEx l 2 E (loc K P) ρb fE (Q.good fK hP) ov
  have t : At l K P := ⟨fK, hP, hl⟩
  have sit : PerfectRingCohomology.UniversalLiftingRingData K P E ρb Rv ρv := ⟨t, fE, lar, u⟩
  obtain ⟨J, qJ, -, ι, fι, μ, I, hI, hJ, hμ⟩ := hBR 2 l K P E ρb Rv ρv 1 sit
  have hSb : ∀ b σ, Y.S K b P σ ↔ TameTaylorWilesSystems.Box 2 1 K P σ := fun b σ =>
    ⟨fun h => h.1 hl, fun h => ⟨fun _ => h, fun h' => (hPY h').elim⟩⟩
  have hpt : ∀ (x : Pt Rv) σ, IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ →
      (x ∈ V Rv J ↔ TameTaylorWilesSystems.Box 2 1 K P σ) := fun x σ hx => qJ.pts x σ hx
  have hex : ∀ x : Pt Rv, ∃ σ, IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ := fun x =>
    ((Q.a.ptInt l E Rv x fE).2.2 2 _ ρb ρv u.1).1
  have hlift : ∀ (x : Pt Rv) σ, IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ → σ ∈ Lifts (loc K P) ρb :=
    fun x σ hx => ((Q.a.ptInt l E Rv x fE).2.2 2 _ ρb ρv u.1).2 σ hx
  have hV : V Rv (van Rv (V Rv J)) = V Rv J := V_van J
  have key : ∃ e : ℕ, quotientKrullDim Rv (van Rv (V Rv J) ⊔ lam Rv) ≤ e ∧
      e ≤ 2 ^ 2 + PerfectRingCohomology.deg l K P * (2 * (2 - 1) / 2) ∧
      ((V Rv J).Nonempty → IsGeometricallyIrreducibleSet Rv (V Rv J) ∧ quotientKrullDim Rv (van Rv (V Rv J)) = (e + 1 : ℕ)) := by
    by_cases hZ : (V Rv J).Nonempty
    · have hZe : V Rv J = {y : Pt Rv | ∃ σ, IsPt (loc K P) ρv (y : Rv.R →+* Ql l) σ ∧
          TameTaylorWilesSystems.Box 2 1 K P σ} := by
        ext x; obtain ⟨σ, hσ⟩ := hex x
        exact ⟨fun h => ⟨σ, hσ, (hpt x σ hσ).1 h⟩, fun ⟨σ', h1, h2⟩ => (hpt x σ' h1).2 h2⟩
      have hG : IsGeometricallyIrreducibleSet Rv (V Rv J) := hFL 2 1 l E K P ρb Rv ρv _ (by omega) t hdec fE u hZe hZ
      have hPr : (van Rv (V Rv J)).IsPrime := ca1.van_prime hG
      obtain ⟨i, hi⟩ : ∃ i, I i ≤ van Rv (V Rv J) := by
        have := Fintype.ofFinite ι
        have h0 : Finset.univ.inf I ≤ van Rv (V Rv J) := by
          rw [Finset.inf_univ_eq_iInf, ← hJ]; exact ca1.le_van le_rfl
        obtain ⟨i, -, h⟩ := (Ideal.IsPrime.inf_le' hPr).1 h0
        exact ⟨i, h⟩
      have qD : IsQuot (loc K P) Rv ρv (PadicHodge.D.S K K P (μ i)) (van Rv (V Rv J)) := by
        refine ⟨(Ideal.isRadical_iff_quotient_reduced _).1 fun r ⟨n, hn⟩ => ca1.mem_van.2 fun y hy =>
          eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact ca1.mem_van.1 hn y hy), quotientEllTorsionFree_van _, fun x σ hx => ?_⟩
        change x ∈ V Rv (van Rv (V Rv J)) ↔ _
        rw [hV, ← (hI i).pts x σ hx]
        refine ⟨fun hb r hr => ca1.mem_van.1 (hi hr) x hb, fun hb => ?_⟩
        rw [hJ]; exact (iInf_le I i).trans hb
      exact ⟨_, (hDL 2 l K P E ρb Rv ρv _ _ sit qD).1, dm_two_le_of_card_eq_two fK P (μ i) (fun j hj => (hμ i j hj).1), fun _ =>
        ⟨hG, hDE 2 l K P E ρb Rv ρv _ _ sit qD _ ⟨⟨hPr, le_rfl⟩, fun _ h _ => h.2⟩⟩⟩
    · refine ⟨2 ^ 2, ?_, Nat.le_add_right _ _, fun h => (hZ h).elim⟩
      have : van Rv (V Rv J) = ⊤ := by
        rw [Set.not_nonempty_iff_eq_empty.1 hZ]; simp [van]
      rw [this, top_sup_eq, ca1.kd_top_eq_bot]; exact bot_le
  obtain ⟨e, hk, hb, hne⟩ := key
  have hF : ∀ (x : Pt Rv) σ, IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ → TameTaylorWilesSystems.Box 2 1 K P σ →
      x ∈ V Rv (van Rv (V Rv J)) := fun x σ hx hS => by rw [hV]; exact (hpt x σ hx).2 hS
  have hcj : PointsStableUnderConj (loc K P) Rv ρv (van Rv (V Rv J)) := fun x hx x' β hβ => by
    rw [hV] at hx
    obtain ⟨σ, hσ⟩ := hex x
    obtain ⟨σ', hσ'⟩ := hex x'
    refine hF x' σ' hσ' (box_iso t (hlift x σ hσ).1 (hlift x' σ' hσ').1 ⟨β, fun g hg => ?_⟩
      ((hpt x σ hσ).1 hx))
    rw [← hσ' g hg, hβ g hg, cj, hσ g hg]
  have hia : ∀ x ∈ V Rv (van Rv (V Rv J)), _root_.PolarisedDeformation.IharaAvoidanceHypotheses Rv (van Rv (V Rv J)) (van Rv (V Rv J)) e x := fun x hx' => by
    have hn := hne ⟨x, hV ▸ hx'⟩
    have hG : IsGeometricallyIrreducibleSet Rv (V Rv (van Rv (V Rv J))) := by rw [hV]; exact hn.1
    exact iharaAvoidance_self_of_kd_eq (ca1.van_prime hn.1) hG hx' hn.2
  refine ⟨Rv, ρv, J, J, van Rv (V Rv J), van Rv (V Rv J), e, ⟨u,
    cuts_of hY false fK hP fE u.1 fun x σ hx _ hS => (hpt x σ hx).2 ((hSb _ _).1 hS),
    cuts_of hY true fK hP fE u.1 fun x σ hx _ hS => (hpt x σ hx).2 ((hSb _ _).1 hS),
    fun 𝔮 hq hJ hl' => .inl (ca1.van_le fE hq hl' fun x hx => hJ.trans hx),
    fun 𝔮 hq hJ hl' => .inl (ca1.van_le fE hq hl' fun x hx => hJ.trans hx), hk, hk, quotientEllTorsionFree_van _,
    hcj, fun x σ hx hS => hF x σ hx ((hSb _ _).1 hS),
    fun hn => by rw [hV] at hn ⊢; exact (hne hn).1, fun x σ hx hS _ => hia x (hF x σ hx ((hSb _ _).1 hS)),
    by rw [if_pos hl]; exact hb, fun x σ hx hS => ⟨x, hF x σ hx ((hSb _ _).1 hS)⟩⟩,
    fun x σ hx hS => hF x σ hx ((hSb _ _).1 hS), ?_, hia, id⟩
  have e2 : van Rv (V Rv (van Rv (V Rv J))) = van Rv (V Rv J) := by rw [hV]
  rw [e2]; exact hcj

theorem exists_unramifiedLocalData_two_sq (hI : RankTwoModularityLifting.T.IharaAvoidanceRankTwo₂) (hTG : _root_.TameTaylorWilesSystems.T.TameGal) (hTD : _root_.TameTaylorWilesSystems.T.TameRingSpecialFibreDimension) (hChi : _root_.TameTaylorWilesSystems.T.Chi)
    {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) {K : Fld}
    (fK : FiniteDimensional ℚ K) {D : Set (Ideal Zb)} {Y : TameTypeData l 2} {ρb : Rep 2 (kl l)} (hY : Y.Ok K D ρb)
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hT : P ∈ Y.T) (hla : 2 < l)
    (ov : Over E (loc K P) ρb) (c : Fin (Y.s P) → OE E) (hc : ∀ j, (c j : Ql l) = Y.c P j)
    (h1 : ∀ j, Y.n P j = 1) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep 2 Rv.R) (Jf Jt Ix It : Ideal Rv.R),
      UnramifiedLocalData K Y P ρb Rv ρv Jf Jt Ix It (2 ^ 2) := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have : NumberField K := ⟨⟩
  obtain ⟨Rv, ρv, u⟩ := Q.a.univEx l 2 E (loc K P) ρb fE (Q.good fK hP) ov
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob K P
  have hτ := hY.gen P hT
  have hτl : Y.τ P ∈ loc K P := th3.mem_loc_of_mem_inertia₂ hτ.1
  have tu := tame_univ hTG ⟨fK, hP, hl⟩ fE hτ hφ ov (hY.triv P hT) u
  have ts : _root_.TameTaylorWilesSystems.TameRingHypotheses (_root_.TameTaylorWilesSystems.residueFieldCard₃ K P) (1 : OE E) (Y.n P) Rv (ρv φ).val (ρv (Y.τ P)).val :=
    ⟨fE, hla, q_mod fK hP hl (hY.q P hT), isUnit_one, hY.sum P hT, tu⟩
  have rc : _root_.TameTaylorWilesSystems.IsRegularTameRootsOfUnity (_root_.TameTaylorWilesSystems.residueFieldCard₃ K P) c := ⟨fun j j' e => hY.inj P hT (by rw [← hc, ← hc, e]),
    fun j => ⟨Subtype.ext (by rw [SubmonoidClass.coe_pow, hc]; exact (hY.root P hT j).1),
      LocalLiftingRing.mem_lam.2 (by rw [AddSubgroupClass.coe_sub, hc, OneMemClass.coe_one]; exact (hY.root P hT j).2)⟩⟩
  set σ := (ρv (Y.τ P)).val
  set n := Y.n P
  have hm : ∀ (x : Pt Rv) σ', IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ' → σ.map x = (gen σ' (Y.τ P)).val :=
    fun x σ' hx => congrArg Units.val (hx _ hτl)
  have e1 : (fun j => ((1 : OE E) : Ql l)) = fun (_ : Fin (Y.s P)) => (1 : Ql l) := by
    funext j; exact OneMemClass.coe_one _
  have hcc : (fun j => (c j : Ql l)) = Y.c P := funext hc
  have hV : V Rv (van Rv (V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ))) = V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ) := V_van _
  have hV1 : V Rv (van Rv (V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) Rv σ))) = V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) Rv σ) := V_van _
  have hkc := hTD l 2 (Y.s P) _ E 1 n Rv _ σ ts c fun j => (rc.2 j).2
  have hk1 := hTD l 2 (Y.s P) _ E 1 n Rv _ σ ts (fun _ => 1) fun j => by simp
  obtain ⟨hG, -⟩ := hChi l 2 (Y.s P) _ E 1 n Rv _ σ ts c rc
  have hF : ∀ (x : Pt Rv) σ', IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ' → Y.S K false P σ' →
      x ∈ V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ) := fun x σ' hx hS => by
    rw [mem_V_Jc_iff_jordanTypeEquations, hm x σ' hx, hcc]; exact hS.2 hT
  have hTr : ∀ (x : Pt Rv) σ', IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ' → Y.S K true P σ' →
      x ∈ V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) Rv σ) := fun x σ' hx hS => by
    rw [mem_V_Jc_iff_jordanTypeEquations, hm x σ' hx, e1]; exact hS.2 hT
  have hne : (V Rv (van Rv (V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ)))).Nonempty := by rw [hV]; exact hG.1
  refine ⟨Rv, ρv, _root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ, _root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) Rv σ, van Rv (V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ)),
    _root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) Rv σ, ⟨u, cuts_of hY false fK hP fE u.1 fun x σ' hx _ hS => hF x σ' hx hS,
    cuts_of hY true fK hP fE u.1 fun x σ' hx _ hS => hTr x σ' hx hS,
    fun 𝔮 hq hJ hl' => .inl (ca1.van_le fE hq hl' fun x hx => hJ.trans hx),
    fun _ _ hJ _ => .inl hJ,
    (ca1.quotientKrullDim_antitone (sup_le_sup_right (ca1.le_van le_rfl) _)).trans hkc, hk1, quotientEllTorsionFree_van _,
    fun x hx x' β hβ => ?_, fun x σ' hx hS => (show x ∈ V Rv (van Rv (V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ))) by rw [hV]; exact hF x σ' hx hS),
    fun _ => (show IsGeometricallyIrreducibleSet Rv (V Rv (van Rv (V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ)))) by rw [hV]; exact hG),
    fun x σ' hx hS _ => RankTwoModularityLifting.DefiniteUnitaryCore.IA_Jc_van_sq hI rfl ts h1 rc (hTr x σ' hx hS), Nat.le_add_right _ _,
    fun _ _ _ _ => hne⟩, hTr, fun x hx x' β hβ => ?_, fun x hx => RankTwoModularityLifting.DefiniteUnitaryCore.IA_Jc_van_sq hI rfl ts h1 rc hx, fun _ => hne⟩
  · rw [hV] at hx ⊢
    rw [mem_V_Jc_iff_jordanTypeEquations] at hx ⊢
    have e := congrArg Units.val (hβ _ hτl)
    change σ.map x' = (β * Matrix.GeneralLinearGroup.map (x : Rv.R →+* Ql l) (ρv (Y.τ P)) * β⁻¹).val at e
    rw [e, Units.val_mul, Units.val_mul]
    exact jordanTypeEquations_conj β hx
  · rw [hV1] at hx ⊢
    rw [mem_V_Jc_iff_jordanTypeEquations] at hx ⊢
    have e := congrArg Units.val (hβ _ hτl)
    change σ.map x' = (β * Matrix.GeneralLinearGroup.map (x : Rv.R →+* Ql l) (ρv (Y.τ P)) * β⁻¹).val at e
    rw [e, Units.val_mul, Units.val_mul]
    exact jordanTypeEquations_conj β hx

end TotallyRealModularity.FontaineLaffaille.c
