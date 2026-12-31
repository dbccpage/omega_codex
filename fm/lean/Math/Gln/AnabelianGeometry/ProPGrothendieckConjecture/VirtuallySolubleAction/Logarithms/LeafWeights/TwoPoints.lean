import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafWeights.FunctionsOnFlats
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafWeights.WeightsAtPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.UnipotentCommutators

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology PowerSeries Module Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {R : Type} [CommRing R] {h r : ℕ} (i : Fin h ⊕ Fin h)
def intersectionMinor (ξ w : Fin h ⊕ Fin h → R) (a : Fin h ⊕ Fin h) : R := lfM ξ (Pi.single i 1) * w a - lfM w (Pi.single i 1) * ξ a
theorem map_intersectionMinor {S : Type} [CommRing S] (f : R →+* S) (ξ w a) : f (intersectionMinor i ξ w a) = intersectionMinor i (f ∘ ξ) (f ∘ w) a := by simp [intersectionMinor, intersectionForm_comp_single]
variable {i}
theorem sq_mul_entry_eq_intersectionMinor {e : Fin r → Fin h ⊕ Fin h} (he : enumeratesComplementOfPair i e) {κ u : R} {ξ η w} (hξ : η = κ • ξ) (hu : u * lfM ξ (Pi.single i 1) = 1) {M : Matrix (Fin r) (Fin r) R} {j} (o : lfP i e u ξ w = M *ᵥ lfP i e u ξ (lfK i e η j)) (l) :
    lfM η (Pi.single i 1) ^ 2 * M l j = intersectionMinor i η w (e l) := by
  have := congrFun o l
  rw [quotientCoordinates_section u ξ he, quotientCoordinates_apply] at this
  simp only [mulVec_smul, mulVec_single_one, Pi.smul_apply, smul_eq_mul, col_apply, hξ, map_smul, LinearMap.smul_apply, intersectionMinor] at this ⊢
  linear_combination (-κ * lfM ξ (Pi.single i 1)) * this - κ * lfM w (Pi.single i 1) * ξ (e l) * hu
theorem exists_field_amalgam_of_relations [IsDomain R] (P P' : Subring (R × R)) (f : ∀ v, (0, v) ∈ P → v = 0) (f' : ∀ v, (0, v) ∈ P' → v = 0) : ∃ (Ω : Type) (_ : Field Ω) (ι ι' : R →+* Ω), Function.Injective ι ∧ ∀ a b, (a, b) ∈ P → (b, a) ∈ P' → ι a = ι' b := by
  let T := P ⊓ P'.comap RingEquiv.prodComm.toRingHom
  obtain ⟨Ω, _, ι, ι', j, -, q⟩ := exists_field_amalgam_of_ker_eq ((RingHom.fst _ _).comp T.subtype) ((RingHom.snd _ _).comp T.subtype) fun ⟨⟨a, b⟩, m, m'⟩ => ⟨fun (o : a = 0) => f b (o ▸ m), fun (o : b = 0) => f' a (o ▸ m')⟩
  exact ⟨Ω, _, ι, ι', j, fun a b m m' => q ⟨(a, b), m, m'⟩⟩
theorem map_eq_of_sq_mul_eq_intersectionMinor {Ω : Type} [Field Ω] {ι ι' : R →+* Ω} (j : Function.Injective ι) {η η' w w' a} {m m' : R} (n : lfM η (Pi.single i 1) ≠ 0) (o : lfM η (Pi.single i 1) ^ 2 * m = intersectionMinor i η w a) (o' : lfM η' (Pi.single i 1) ^ 2 * m' = intersectionMinor i η' w' a)
    (e : ι ∘ η = ι' ∘ η') (f : ι ∘ w = ι' ∘ w') : ι m = ι' m' := mul_left_cancel₀ (pow_ne_zero 2 ((map_ne_zero_iff _ j).2 n)) (by
  rw [← map_pow, ← map_mul, o, map_intersectionMinor, e, f, ← map_intersectionMinor, ← o', map_mul, map_pow, map_pow, ← intersectionForm_comp_single, ← intersectionForm_comp_single, e])
end
section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {U : Subgroup Q} {h : ℕ} {z : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h}
  (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter z χ)
include hQ u
theorem lfF_comp_continuous_ringHom (p2 : p ≠ 2) {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {ev : SurfacePowerSeriesRing p h →+* R} (k : Continuous ev) : lfF z (ev.toMonoidHom.comp χ) :=
  ⟨le_inj (ub_of_uv hQ u) _, fun w => .trans (by rw [show (ev.toMonoidHom.comp χ) ∘ z - 1 = ev ∘ MvPowerSeries.X from funext fun a => by simp [u.2.2.2]]; simp [intersectionForm_eq_mu, SurfaceGroupOuterActions.mu, leD, dotProduct, sub_eq_neg_add, Finset.sum_add_distrib]) (fox_dotProduct_eq_zero_iff_exists_cocycle p2 hQ u k w)⟩
theorem exists_pow_succ_eq_one_of_finiteOrder {s : U →* ℂ_[p]} (c : s ∈ FiniteOrderCharacters₂ p U) : ∃ N, s ^ (N + 1) = 1 := (le_ord (ub_of_uv hQ u) c c).elim fun n o => ⟨p ^ n - 1, by rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.1.pos), o.1]⟩
theorem exists_field_identifying_two_leaf_points {G : Subgroup (MulAut Q)} {x : Q → ℂ_[p]} (hx : IsZeroExtendedHom U x) (la : ∀ (R : ℝ) (n : ℕ) (c : U → SurfacePowerSeriesRing p h) (y : U), c ∈ ContinuousTwistedCocycles χ → ∀ k ∈ G, ∃ (a b : U →₀ MvPowerSeries Unit ℂ_[p]) (M : ℝ),
    (∀ t d, ‖MvPowerSeries.coeff d (a t)‖ * R ^ d () ≤ M ∧ ‖MvPowerSeries.coeff d (b t)‖ * R ^ d () ≤ M) ∧ ∀ (ev : SurfacePowerSeriesRing p h →+* MvPowerSeries Unit ℂ_[p]) (ψ : U →* ℂ_[p]), Continuous ev → ψ ^ p ^ n = 1 →
    (∀ t d, MvPowerSeries.coeff d (ev (χ t)) = ψ t * x t ^ d () / (d ()).factorial) → ev (c y) = (a.sum fun t g => ev (χ t) * g) ∧ ∀ d, lg k (Function.extend (↑) (fun t => MvPowerSeries.coeff d (ev (c t))) 0) y = MvPowerSeries.coeff d (b.sum fun t g => ev (χ t) * g))
    (ev : (U →* ℂ_[p]) → SurfacePowerSeriesRing p h →+* ℂ_[p]⟦X⟧) (hev : ∀ t ∈ FiniteOrderCharacters₂ p U, Continuous (ev t) ∧ ∀ y, ev t (χ y) = t y • rescale (x y) (exp ℂ_[p])) {e : MulAut Q →₀ ℂ_[p]} (eG : ∀ k ∈ e.support, k ∈ G) {t s} (ct : t ∈ FiniteOrderCharacters₂ p U) (cs : s ∈ FiniteOrderCharacters₂ p U) (sx : ∀ y : U, x y = 0 → s y = 1) :
    ∃ (Ω : Type) (_ : Field Ω) (ι ι' : ℂ_[p]⟦X⟧ →+* Ω), Function.Injective ι ∧ ∀ c ∈ ContinuousTwistedCocycles χ, ∀ y : U, ι (ev t (c y)) = ι' (ev (t * s) (c y)) ∧ ι (leL e (ev t ∘ c) y) = ι' (leL e (ev (t * s) ∘ c) y) := by
  have ub := ub_of_uv hQ u
  have := ub.1
  have k : ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ s ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → s y = 1) → ∃ P : Subalgebra ℂ_[p] (ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧), (∀ v, (0, v) ∈ P → v = 0) ∧ ∀ c ∈ ContinuousTwistedCocycles χ, ∀ y : U, (ev t (c y), ev (t * s) (c y)) ∈ P ∧ (leL e (ev t ∘ c) y, leL e (ev (t * s) ∘ c) y) ∈ P := fun t ct s cs sx => by
    have c' : t * s ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.mul ct cs
    obtain ⟨R, P, fn, -, -, pa⟩ := leaf_translation_ring_map (hx.1.comp continuous_subtype_val) (fun a b : U => hx.2.2 _ a.2 _ b.2) cs sx (Ψ := (ev t).toMonoidHom.comp χ) (Ψ' := (ev (t * s)).toMonoidHom.comp χ) (hev _ ct).2 (hev _ c').2
    obtain ⟨N, n1, n2⟩ := le_ord ub ct c'
    have : ∀ c ∈ ContinuousTwistedCocycles χ, ∀ y : U, ∀ γ ∈ G, (ev t (c y), ev (t * s) (c y)) ∈ P ∧ (mk fun d => lg γ (lec (ev t ∘ c) d) y, mk fun d => lg γ (lec (ev (t * s) ∘ c) d) y) ∈ P := fun c m y γ g => by
      obtain ⟨α, β, M, b1, b2⟩ := la R N c y m γ g
      replace b2 := fun ψ q n => b2 (ev ψ) ψ (hev ψ q).1 n fun t d => by rw [← coeff_def rfl, (hev ψ q).2, coeff_smul_rescale_exp]
      have b3 ψ q n : (mk fun d => lg γ (lec (ev ψ ∘ c) d) y) = β.sum fun t g => ev ψ (χ t) * g := PowerSeries.ext fun d => (coeff_mk ..).trans ((b2 ψ q n).2 (.single () d))
      rw [b3 _ ct n1, b3 _ c' n2, (b2 _ ct n1).1, (b2 _ c' n2).1]
      exact ⟨pa α fun t => ⟨M, fun d => by simpa using (b1 t (.single () d)).1⟩, pa β fun t => ⟨M, fun d => by simpa using (b1 t (.single () d)).2⟩⟩
    refine ⟨P, fn, fun c m y => ⟨(this c m y 1 G.one_mem).1, ?_⟩⟩
    rw [le_sum, le_sum, prod_mk_sum]
    exact sum_mem fun γ g => P.smul_mem (this c m y γ (eG γ g)).2 _
  obtain ⟨n, hn⟩ := exists_pow_succ_eq_one_of_finiteOrder hQ u cs
  obtain ⟨P, f, a⟩ := k t ct s cs sx
  obtain ⟨P', f', a'⟩ := k (t * s) (IsLocallyConstant.mul ct cs) (s ^ n) (cs.comp (· ^ n)) fun y o => by rw [MonoidHom.pow_apply, sx y o, one_pow]
  rw [mul_assoc, ← pow_succ', hn, mul_one] at a'
  obtain ⟨Ω, _, ι, ι', j, q⟩ := exists_field_amalgam_of_relations P.toSubring P'.toSubring f f'
  exact ⟨Ω, _, ι, ι', j, fun c m y => ⟨q _ _ (a c m y).1 (a' c m y).1, q _ _ (a c m y).2 (a' c m y).2⟩⟩
end
end ProPGrothendieck.VirtuallySolubleAction
