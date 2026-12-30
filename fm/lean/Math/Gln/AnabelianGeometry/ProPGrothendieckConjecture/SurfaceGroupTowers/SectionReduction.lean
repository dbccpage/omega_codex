import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.FiniteExtensionRestriction

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (Q : Type)
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

theorem sec_adj {k K Ω : Type} [Field k] [Field K] [Algebra k K] [Field Ω] (f f' : K →+* Ω) (B : Set K)
    (h1 : ∀ c, f (algebraMap k K c) = f' (algebraMap k K c)) (h2 : ∀ z ∈ B, f z = f' z) :
    ∀ z ∈ IntermediateField.adjoin k B, f z = f' z := by
  intro z hz
  refine (Subfield.closure_le (t := f.eqLocusField f')).2 ?_ hz
  rintro w (⟨c, rfl⟩ | hw)
  exacts [h1 c, h2 w hw]

theorem sec_of (hO : openSubgroupsFiniteConstants p) (hI : liftsDifferByInner p (Qb p) Q a b) (hR : towerRepresentationExists p (Qb p) Q) (hL : towerMapsRestrictExtend (Qb p) Q) (hA : cuspidalSectionExists p)
    (hB : hypothesesPassToEquivariantQuotient p Q a b) : SurfaceTowerSectionProperty p Q a b := by
  classical
  intro hS T B G2 hSt hG2
  obtain ⟨⟨R⟩, hR⟩ := hR T
  obtain ⟨⟨S, hSπ⟩, -⟩ := hR R hS.2.1
  obtain ⟨B0, hB0, -⟩ := hI T
  obtain ⟨c, hc⟩ := hSt B0 B0
  obtain ⟨Gc, hGc, hGc'⟩ := hO.1 c
  have : CharZero R.M := charZero_of_injective_algebraMap (algebraMap (Qb p) R.M).injective
  obtain ⟨S', E, _, _, _, _, _, _, π, G, s, H, ρ1', ρ', hSS, hπ, hG, hact, hsec, hfix, hcj, hHT, hW, hle⟩ :=
    hA hS.1 R.M S ((B ∪ B0).image R.ι) (G2 ⊓ Gc) (hG2.inter hGc)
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
  obtain ⟨ρ, k1, k2, k3, k4⟩ := hB hS E q G H ρ1' ρ' (MonoidHom.mk' κ0 hκm) hq hqs (fun σ w => by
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

end ProPGrothendieck
