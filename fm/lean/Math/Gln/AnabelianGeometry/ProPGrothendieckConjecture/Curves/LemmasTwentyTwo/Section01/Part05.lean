import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part23

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv CentralizerFixesRootsOfUnity)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
theorem inertia_trivial_at_generic_place (auxiliaryFullCondition : T.IsFreeOnPlacesWithGenus Y.g) {V : ValuationSubring T.KK} (pl : IsPlaceTrivialOnConstants (Qb p) V) {d : Y.Q} (k : Kv (T.af d) V) : d = 1 :=
  auxiliaryFullCondition.2 ⟨V, fun c => pl.2 _ (isAlgebraic_algebraMap c), pl.1⟩ d fun z => (k z).symm
theorem exists_disc_ring_special_fibre (fl : CentralizerFixesRootsOfUnity T) (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (xm : x ∈ fx (Qb p) T.af ⊤) (dx : D x = 1) (auxiliaryFullCondition : T.IsFreeOnPlacesWithGenus Y.g) (gd : Gd v D (fx (Qb p) T.af ⊤) x)
    (og : G.HasNoExactRegularForm v D (fx (Qb p) T.af ⊤)) {t : Y.Q →* Y.Q} (ct : Continuous t) (tk : (t.ker : Set Y.Q) = DistinguishedElements T v) {W₀ : ValuationSubring T.KK} {s : T.KK} (pt : IsSpecialFibrePoint₂ p v W₀) (sL : s ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W₀)
    (un : IsParameterAt (fx (Qb p) T.af ⊤) W₀ s) : ∃ A : Subring T.KK, W.d0K T v D ⟨W₀, A⟩ s x t := by
  have ot : A.P.oneBranchPlaceInDisc T v x ⊤ := fun W V V' d d' _ z _ n k => absurd (inertia_trivial_at_generic_place auxiliaryFullCondition z.1 k) n
  have b0 := A.P.b0_of A.P.ds_of
  obtain ⟨-, -, pk, lay⟩ := W.stabilizer_mem_inertia_and_layers_good_ordinary b0 fl na cv xm dx gd og ot
  have iv := W.abv_action_eq_of_oneBranchPlaceInDisc b0 fl na cv xm dx gd ot
  obtain ⟨y, hy, e⟩ : ∃ y ∈ W₀, y = x ∨ y = x⁻¹ := (W₀.mem_or_inv_mem x).elim (⟨_, ·, .inl rfl⟩) (⟨_, ·, .inr rfl⟩)
  obtain ⟨x0, k⟩ := A.P.both_charts_of_level_good_reduction s0_holds p Y T v D x fl na cv xm dx ⊤ gd
  obtain ⟨R, s', hA, dk⟩ := W.exists_discRing_eq_localRing ((k y e).2 W₀ pt hy) (chartLocalRing_eq_Lr x0 xm hy e) ((A.P.ds_of p Y T v D x fl na cv xm dx ⊤ gd).2 W₀ pt)
  have d0 : D s' ≠ 0 := (W.disc_parameter_abv_derivation_eq Y.odd na cv gd.1 dk).1.2.2.2.1
  exact ⟨R, fl, na, cv, xm, dx, iv, fun U h => (lay U h).1, pk, ct, tk,
    B.disc_reparametrization_holds p T.KK v D _ Y.odd na cv s' (B.isAlgebraic_adjoin_branchedGaloisCover T (A.P.k0_tr T d0)) d0 ⟨W₀, R⟩ s (hA.ge sL) dk un, hA⟩
end ProPGrothendieck.CurveTowers.V
