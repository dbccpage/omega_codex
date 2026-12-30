import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Section
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.RepresentationOverModel

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck.L0 (Qb chi)
variable (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G]

theorem weightOne_action_iff_weightOne_tower (T : BranchedGaloisCover (Qb p) G) {G1 : Subgroup (padicAbsGaloisGroup p)} (h1 : IsOpen (G1 : Set (padicAbsGaloisGroup p))) (ρ1 : G1 →* MulAut G)
    (s : G1 →* RingAut T.KK) (B : Finset T.KK) (hs : IsContinuousActionFixing p T ρ1 s B) (w : G → ℂ_[p]) : W1 p ρ1 w ↔ HasWeightOneOn p T ⊤ w := by
  classical
  choose O hO hOs using hs.2
  have ho : ∀ C : Finset T.KK, IsOpen ((⨅ z ∈ C, O z : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := fun C => by
    simp only [Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun z _ => hO z
  have hv : ∀ (C : Finset T.KK) (σ : G1), (σ : padicAbsGaloisGroup p) ∈ ⨅ z ∈ C, O z → T.LiesOverWithActionFixing (σ : padicAbsGaloisGroup p) (s σ) (ρ1 σ) C := fun C σ h => by
    simp only [Subgroup.mem_iInf] at h
    exact ⟨(hs.1 σ).1, (hs.1 σ).2.1, fun z hz => hOs z σ (h z hz)⟩
  constructor
  · rintro ⟨a1, a2, U, hU, a3⟩
    obtain ⟨B0, -, hI⟩ := liftsDifferByInner_holds p (Qb p) G (g := 0) Fin.elim0 Fin.elim0 T
    obtain ⟨c, hc⟩ := (openSubgroupsFiniteConstants_holds p).2 (U ⊓ (G1 ⊓ ⨅ z ∈ B0, O z)) (hU.inter (h1.inter (ho B0)))
    refine ⟨a1.continuousOn, fun v _ v' _ => a2 v v', B0 ∪ c.image (algebraMap (Qb p) _), fun σ τ κ o v _ => ?_⟩
    obtain ⟨b1, b2, b3⟩ := hc σ fun x hx => (algebraMap (Qb p) T.KK).injective
      ((o.1 x).symm.trans (o.2.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))))
    obtain ⟨⟨u, -, hu⟩, -⟩ := hI σ _ τ _ κ (hv B0 ⟨σ, b2⟩ b3) ⟨o.1, o.2.1, fun z hz => o.2.2 z (Finset.mem_union_left _ hz)⟩
    rw [hu, additive_map_conj_eq₂ fun v _ v' _ => a2 v v']
    exact a3 ⟨σ, b2⟩ b1 v
  · rintro ⟨a1, a2, C, a3⟩
    exact ⟨continuousOn_univ.1 a1, fun v v' => a2 v trivial v' trivial, _, ho C, fun σ h v => a3 σ _ _ (hv C σ h) v trivial⟩

theorem exists_action_of_equivariant_quotient (hp : p ≠ 2) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (q : E →* G) (G1 : Subgroup (padicAbsGaloisGroup p)) (H : Subgroup (padicInertiaSubgroup p)) (ρ1' : G1 →* MulAut E)
    (ρ' : H →* MulAut E) (ρ1 : G1 →* MulAut G) (hq : Continuous q) (hs : Function.Surjective q)
    (he : ∀ σ z, q (ρ1' σ z) = ρ1 σ (q z)) (ha : CurveSurfaceGroup.Act p ρ1' ρ') (hT : UniformWeights.HasHodgeTateMetabelianJets p ρ') (hW : OnlyWeightsZeroOne p ρ')
    (hL : ∀ U : Subgroup E, IsOpen (U : Set E) → CurveSurfaceGroup.HasHodgeTateWeightsLeOne p ρ' U) :
    ∃ ρ : H →* MulAut G, CurveSurfaceGroup.Act p ρ1 ρ ∧ openSubgroupHomologyHodgeTate p H G ρ ∧ OnlyWeightsZeroOne p ρ ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ := by
  let i : H →* G1 := ((padicInertiaSubgroup p).subtype.comp H.subtype).codRestrict G1 fun τ => (ha.2.2.1 τ).1 τ.2
  have hQ : Topology.IsQuotientMap (Prod.map id q : G1 × E → G1 × G) :=
    (isProperMap_id.prodMap hq.isProperMap).isClosedMap.isQuotientMap (continuous_id.prodMap hq)
      (Function.surjective_id.prodMap hs)
  have hb : CurveSurfaceGroup.Act p ρ1 (ρ1.comp i) :=
    ⟨ha.1, hQ.continuous_iff.2 ((hq.comp ha.2.1).congr fun x => he x.1 x.2), ha.2.2.1,
      fun τ σ h => congrArg ρ1 (Subtype.ext h)⟩
  have he' : ∀ (τ : H) (z : E), q (ρ' τ z) = (ρ1.comp i) τ (q z) := fun τ z => by
    rw [← ha.2.2.2 τ (i τ) rfl]
    exact he _ z
  obtain ⟨hH, hA⟩ := isOpen_and_action_of_curveSurfaceGroup_act p ha
  exact ⟨ρ1.comp i, hb, GenusZeroAndOpenSubgroups.EquivariantQuotient.g1q_G1 ρ' _ q hq hs he' hp (CurveSurfaceGroup.as_g1 hL), ClosedSurfaceTowers.Cv.weights_zero_one_of_surjective q hq hs he' hW,
    UniformWeights.Jet.metabelianJets_quotient p H E ρ' G _ q hH hA hq hs he' hT⟩

theorem exists_section_in_openSubgroup (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] (hp : p ≠ 2) (hP : ProP p Q) (T : BranchedGaloisCover (Qb p) Q) (B : Finset T.KK) (G2 : Subgroup (padicAbsGaloisGroup p))
    (hSt : T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p)) (hG2 : IsOpen (G2 : Set (padicAbsGaloisGroup p))) :
    ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (ρ1 : G1 →* MulAut Q) (ρ : H0 →* MulAut Q) (r : G1 →* RingAut T.KK),
      G1 ≤ G2 ∧ CurveSurfaceGroup.Act p ρ1 ρ ∧ IsContinuousActionFixing p T ρ1 r B ∧ openSubgroupHomologyHodgeTate p H0 Q ρ ∧ OnlyWeightsZeroOne p ρ ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ := by
  classical
  have hO := openSubgroupsFiniteConstants_holds p
  have hI := liftsDifferByInner_holds p (Qb p) Q (g := 0) Fin.elim0 Fin.elim0
  have hR := rep_of p (Qb p) Q
  have hL := towerMapsRestrictExtend_holds (Qb p) Q
  have hA := sa_main p
  obtain ⟨⟨R⟩, hR⟩ := hR T
  obtain ⟨⟨S, hSπ⟩, -⟩ := hR R hP
  obtain ⟨B0, hB0, -⟩ := hI T
  obtain ⟨c, hc⟩ := hSt B0 B0
  obtain ⟨Gc, hGc, hGc'⟩ := hO.1 c
  have : CharZero R.M := charZero_of_injective_algebraMap (algebraMap (Qb p) R.M).injective
  obtain ⟨S', E, _, _, _, _, _, _, π, G, s, H, ρ1', ρ', hSS, hπ, hG, hact, hsec, hfix, hcj, hHT, hW, hle⟩ :=
    hA hp R.M S ((B ∪ B0).image R.ι) (G2 ⊓ Gc) (hG2.inter hGc)
  have hι := R.ι.injective
  have hfx : ∀ (σ : G), ∀ z ∈ B ∪ B0, s σ (R.ι z) = R.ι z := fun σ z hz => hfix σ _ (Finset.mem_image_of_mem _ hz)
  have hcst : ∀ x, R.ι (algebraMap (Qb p) T.KK x) = algebraMap R.M _ (algebraMap (Qb p) R.M x) := fun x => by
    rw [← R.ovr, AlgHom.commutes]
  have hinv : ∀ (σ : G) w, s σ (s σ⁻¹ w) = w := fun σ w => by
    rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply]
  have hinv' : ∀ (σ : G) w, s σ⁻¹ (s σ w) = w := fun σ w => by simpa using hinv σ⁻¹ w
  have hex : ∀ σ : G, ∃ (τ : RingAut T.KK) (κ : MulAut Q), (∀ z, R.ι (τ z) = s σ (R.ι z)) ∧
      (∀ d z, τ (T.af d z) = T.af (κ d) (τ z)) ∧ ∀ γ γ' : GaM R.M, (∀ w, γ' (s σ w) = s σ (γ w)) → R.π γ' = κ (R.π γ) := by
    intro σ
    obtain ⟨τ, -, κ, hτ, -⟩ := hc (σ : padicAbsGaloisGroup p) ((hGc' _).1 (hG σ.2).2)
    refine (hL T T R R).1 (s σ) (fun w => ⟨?_, ?_⟩) ((hL T T R R).2.1 (s σ) τ κ hτ.2.1 fun m => ?_)
    · rintro ⟨z, hz⟩
      obtain ⟨z', hz'⟩ := hsec.2.1 σ⁻¹ z
      exact ⟨z', by rw [← hz', hz, hinv']⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨z', hz'⟩ := hsec.2.1 σ z
      exact ⟨z', hz'.symm⟩
    · refine sec_adj (k := Qb p) ((s σ).toRingHom.comp R.ι) (R.ι.comp τ.toRingHom) B0 (fun x => ?_) (fun z hz => ?_) _
        (by rw [hB0, ← R.rng]; exact ⟨m, rfl⟩)
      · change s σ (R.ι _) = R.ι (τ _)
        rw [hτ.1, hcst, hcst, hsec.1]
      · change s σ (R.ι _) = R.ι (τ _)
        rw [hτ.2.2 z hz, hfx σ z (Finset.mem_union_right _ hz)]
  choose r0 κ0 h1 h2 h3 using hex
  have hrm : ∀ σ σ' : G, r0 (σ * σ') = r0 σ * r0 σ' := fun σ σ' => RingEquiv.ext fun z => hι (by
    rw [RingAut.mul_apply, h1, h1, h1, map_mul, RingAut.mul_apply])
  have hκm : ∀ σ σ' : G, κ0 (σ * σ') = κ0 σ * κ0 σ' := fun σ σ' => MulEquiv.ext fun d => T.inj (RingEquiv.ext fun z => by
    obtain ⟨y, rfl⟩ := (r0 (σ * σ')).surjective z
    rw [← h2, hrm, RingAut.mul_apply, h2, h2]
    rfl)
  obtain ⟨q, hq, hqπ⟩ := CurveSurfaceGroup.as_lift π R.π hπ.1 hπ.2.1 R.cont fun γ h => hSπ γ fun N k1 k2 k3 k4 =>
    (hπ.2.2 γ).1 h N k1 k2 k3 fun V O δ hV hδ => k4 V O (fun h => hV (hSS h)) hδ.1 δ hδ.2
  have hqs : Function.Surjective q := fun y => by
    obtain ⟨δ, rfl⟩ := R.surj y
    exact ⟨π δ, hqπ δ⟩
  obtain ⟨ρ, k1, k2, k3, k4⟩ := exists_action_of_equivariant_quotient p Q hp E q G H ρ1' ρ' (MonoidHom.mk' κ0 hκm) hq hqs (fun σ w => by
    obtain ⟨δ, rfl⟩ := hπ.2.1 w
    obtain ⟨δ', hδ'⟩ := CurveSurfaceGroup.as_conj (M := R.M) (s σ) (fun z => by
      obtain ⟨z', hz'⟩ := hsec.2.1 σ⁻¹ z
      exact ⟨z', by rw [← hz', hinv]⟩) δ
    rw [← hcj σ δ δ' hδ', hqπ, hqπ]
    exact h3 σ δ δ' hδ') hact hHT hW hle
  refine ⟨G, H, _, ρ, MonoidHom.mk' r0 hrm, fun σ h => (hG h).1, k1, ⟨fun σ => ⟨fun x => hι ?_, h2 σ, fun z hz => hι ?_⟩,
    fun z => ?_⟩, k2, k3, k4⟩
  · change R.ι (r0 σ _) = _
    rw [h1, hcst, hcst, hsec.1]
  · change R.ι (r0 σ _) = _
    rw [h1, hfx σ z (Finset.mem_union_left _ hz)]
  · obtain ⟨U, hU, hU'⟩ := hsec.2.2 (R.ι z)
    exact ⟨U, hU, fun σ hσ => hι ((h1 σ z).trans (hU' σ hσ))⟩

example (r : ℕ) : (∀ T : BranchedGaloisCover (Qb p) G, T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (fun _ _ => True) → ∀ B : Finset T.KK, p ≠ 2 → ProP p G → 2 ≤ r →
    ∀ e, FreeSys p (⊤ : Subgroup G) r e →
    ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (s : G1 →* RingAut T.KK) (ρ1 : G1 →* MulAut G),
      (∀ σ : G1, (∀ c, s σ (algebraMap (Qb p) T.KK c) = algebraMap (Qb p) T.KK ((σ : padicAbsGaloisGroup p) c)) ∧
        (∀ d z, s σ (T.af d z) = T.af (ρ1 σ d) (s σ z)) ∧ ∀ z ∈ B, s σ z = z) ∧
      (∀ z, ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ U → s σ z = z) ∧
      (∀ w : G → ℂ_[p], Continuous w → (∀ x y, w (x * y) = w x + w y) →
        ((∃ C, ∀ (σ : padicAbsGaloisGroup p) τ κ, T.LiesOverWithActionFixing σ τ κ C → ∀ v, w (κ v) = chi p σ * σ • w v) ↔
          ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
            ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ U → ∀ v, w (ρ1 σ v) = chi p σ * (σ : padicAbsGaloisGroup p) • w v)) ∧
      ∃ (H0 : Subgroup (padicInertiaSubgroup p)) (ρ : H0 →* MulAut G), UniformWeights.HasHodgeTateMetabelianJets p ρ ∧ OnlyWeightsZeroOne p ρ ∧ openSubgroupHomologyHodgeTate p H0 G ρ ∧ CurveSurfaceGroup.Act p ρ1 ρ) ↔ FreeTowerSectionProperty p G r := by
  constructor
  · rintro h ⟨a1, a2, a3, e, a4⟩ T B hS
    obtain ⟨G1, s, ρ1, b1, b2, b3, H0, ρ, b4, b5, b6, b7⟩ := h T hS B a1 a2 a3 e a4
    refine ⟨G1, H0, ρ1, ρ, s, b7, ⟨b1, b2⟩, b6, b5, b4, fun w => ⟨fun ⟨c1, c2, c3⟩ => ?_, fun ⟨c1, c2, C, c3⟩ => ?_⟩⟩
    · obtain ⟨C, hC⟩ := (b3 w c1 c2).2 c3
      exact ⟨c1.continuousOn, fun v _ v' _ => c2 v v', C, fun σ τ κ o v _ => hC σ τ κ o v⟩
    · have c1 := continuousOn_univ.1 c1
      have c2 := fun v v' => c2 v trivial v' trivial
      exact ⟨c1, c2, (b3 w c1 c2).1 ⟨C, fun σ τ κ o v => c3 σ τ κ o v trivial⟩⟩
  · intro h T hS B a1 a2 a3 e a4
    obtain ⟨G1, H0, ρ1, ρ, s, b7, ⟨b1, b2⟩, b6, b5, b4, b3⟩ := h ⟨a1, a2, a3, e, a4⟩ T B hS
    refine ⟨G1, s, ρ1, b1, b2, fun w c1 c2 => ⟨fun ⟨C, c3⟩ => ?_, fun c3 => ?_⟩, H0, ρ, b4, b5, b6, b7⟩
    · exact ((b3 w).2 ⟨c1.continuousOn, fun v _ v' _ => c2 v v', C, fun σ τ κ o v _ => c3 σ τ κ o v⟩).2.2
    · obtain ⟨-, -, C, hC⟩ := (b3 w).1 ⟨c1, c2, c3⟩
      exact ⟨C, fun σ τ κ o v => hC σ τ κ o v trivial⟩

theorem allTowerSection_holds : allTowerSection := by
  intro p _ G _ _ _ _ _ _ r hF T B hS
  obtain ⟨G1, H0, ρ1, ρ, s, -, a1, a2, a3, a4, a5⟩ := exists_section_in_openSubgroup p G hF.1 hF.2.1 T B ⊤ hS isOpen_univ
  exact ⟨G1, H0, ρ1, ρ, s, a1, a2, a3, a4, a5, weightOne_action_iff_weightOne_tower p G T a1.1 ρ1 s B a2⟩

end ProPGrothendieck.FreeGroupTowers
