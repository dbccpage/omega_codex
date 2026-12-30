import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Translation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.IntegralIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.CocycleTriple

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module PowerSeries Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {V I R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R]
def leI (z : I → V) (Ψ : V →* R) : ContinuousTwistedCocycles Ψ →ₗ[R] I → R := LinearMap.funLeft R R z ∘ₗ (ContinuousTwistedCocycles Ψ).subtype
variable [IsTopologicalRing R]
theorem le_map {S : Type} [CommRing S] [TopologicalSpace S] {Ψ : V →* R} {c} (m : c ∈ ContinuousTwistedCocycles Ψ) {e : R →+* S} (k : Continuous e) : e ∘ c ∈ ContinuousTwistedCocycles (e.toMonoidHom.comp Ψ) :=
  Submodule.subset_span ⟨k.comp (continuous_and_cocycle_of_mem_Zc₂ m).1, fun u v => by simp [(continuous_and_cocycle_of_mem_Zc₂ m).2]⟩
theorem le_inj [T2Space R] {z : I → V} {χ : V →* MvPowerSeries I ℤ_[p]} (u : IsUniversalCharacterBasis z χ) (Ψ : V →* R) : Function.Injective (leI z Ψ) := (injective_iff_map_eq_zero _).2 fun c o =>
  have ⟨k, l⟩ := continuous_and_cocycle_of_mem_Zc₂ c.2
  Subtype.ext (funext (mem_closed_subgroup_of_generators_mem₄ u ⟨⟨⟨{y | c.1 y = 0}, fun {a b} (s : _ = _) (t : _ = _) => by simp [l, s, t]⟩, twistedCocycle_one l⟩, fun {a} (s : _ = _) => by simp [twistedCocycle_inv l, s]⟩ (isClosed_eq k continuous_const) (congrFun o)))
end
def leD (p h : ℕ) [Fact p.Prime] : Fin h ⊕ Fin h → SurfacePowerSeriesRing p h := Sum.elim (fun j => -MvPowerSeries.X (.inr j)) fun j => MvPowerSeries.X (.inl j)
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {U : Subgroup Q} {h : ℕ} {z : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h}
  (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter z χ)
include p2 hQ u
theorem fox_dotProduct_eq_zero_iff_exists_cocycle {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {ev : SurfacePowerSeriesRing p h →+* R} (k : Continuous ev) (w) :
    (ev ∘ leD p h) ⬝ᵥ w = 0 ↔ ∃ a, leI z (ev.toMonoidHom.comp χ) a = w := by
  rw [show (ev ∘ leD p h) ⬝ᵥ w = mu (ev ∘ MvPowerSeries.X) w by simp [mu, leD, dotProduct, sub_eq_neg_add, Finset.sum_add_distrib], (t_conj_range_of_uv foxVectorStatement_holds p2 hQ u).2.1 R ev k]
  exact ⟨fun ⟨c, m, e⟩ => ⟨⟨fun y => c ⟨y, trivial⟩, Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp (continuous_id.subtype_mk _), fun a b => (continuous_and_cocycle_of_mem_Zc₂ m).2 ⟨a, trivial⟩ ⟨b, trivial⟩⟩⟩, e⟩,
    fun ⟨c, e⟩ => ⟨fun y => c.1 y.1, Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ c.2).1.comp continuous_subtype_val, fun a b => (continuous_and_cocycle_of_mem_Zc₂ c.2).2 a.1 b.1⟩, e⟩⟩
theorem exists_universal_cocycles (i) : ∃ (c : _ → U → SurfacePowerSeriesRing p h) (m : ∀ j, c j ∈ ContinuousTwistedCocycles χ), ∀ (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]⟦X⟧) (k : Continuous ev) (a : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)),
    ∑ j, leI z _ a j • (⟨_, le_map (m j) k⟩ : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)) = ev (leD p h i) • a := by
  choose c e using fun j => (fox_dotProduct_eq_zero_iff_exists_cocycle p2 hQ u (ev := .id _) continuous_id (Pi.single j (leD p h i) - Pi.single i (leD p h j))).1 (by simp [mul_comm])
  exact ⟨(c · |>.1), (c · |>.2), fun ev k a => koszul_sum_smul_eq_smul_of_dotProduct_eq_zero _ _ (le_inj (ub_of_uv hQ u) _) (δ := ev ∘ leD p h) (fun j => funext fun l => (congrArg ev (congrFun (e j) l)).trans (by simp [Pi.single_apply, apply_ite ev]))
    ((fox_dotProduct_eq_zero_iff_exists_cocycle p2 hQ u k _).2 ⟨a, rfl⟩)⟩
omit p2 in
theorem le_fr (Ψ : U →* ℂ_[p]⟦X⟧) : Module.Free ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ) ∧ Module.Finite ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ) :=
  have := Module.Finite.of_injective _ (le_inj (ub_of_uv hQ u) Ψ)
  ⟨inferInstance, this⟩
variable {ψ : U →* ℂ_[p]} {x : Q → ℂ_[p]} {ev : SurfacePowerSeriesRing p h →+* ℂ_[p]⟦X⟧} (k : Continuous ev) (q : ∀ t, ev (χ t) = ψ t • rescale (x t) (exp ℂ_[p])) {i} (x0 : x (z i) ≠ 0)
include q x0
omit p2 hQ [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem le_nz : coeff 1 (ev (leD p h i.swap)) ≠ 0 := by
  have := congrArg (coeff 1) (q (z i))
  rw [u.2.2.2, coeff_smul_rescale_exp, map_add, map_one, map_add, coeff_one, if_neg one_ne_zero, zero_add] at this
  cases i <;> simp [leD, this, x0, ((Group.isUnit _).map ψ).ne_zero]
variable {e f : MulAut Q →₀ ℂ_[p]} {E F : End ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles (ev.toMonoidHom.comp χ))} (hE : ∀ c d, lec (E c).1 d = lw e (lec c.1 d)) (hF : ∀ c d, lec (F c).1 d = lw f (lec c.1 d))
include k hE hF
theorem le_fib {E' F' : End ℂ_[p] (ContinuousTwistedCocycles ψ)} (g : ∀ c, zeroExtensionFromSubgroup (E' c).1 = lw e (zeroExtensionFromSubgroup c.1) ∧ zeroExtensionFromSubgroup (F' c).1 = lw f (zeroExtensionFromSubgroup c.1)) : constantCoeff (LinearMap.trace _ _ (leT E F)) = ix e f ψ := by
  obtain ⟨_, _⟩ := le_fr hQ u (ev.toMonoidHom.comp χ)
  obtain ⟨δ, j, a, b⟩ : ∃ (δ : _ → ℂ_[p]⟦X⟧) (j : _), constantCoeff (δ j) ≠ 0 ∧ ∀ w, δ ⬝ᵥ w = 0 ↔ (ev ∘ leD p h) ⬝ᵥ w = 0 := by
    by_cases o : ∀ j, constantCoeff (ev (leD p h j)) = 0
    · choose δ d using fun j => X_dvd_iff.2 (o j)
      exact ⟨δ, i.swap, by simpa [d] using le_nz u q x0, fun w => by rw [show ev ∘ leD p h = (X : ℂ_[p]⟦X⟧) • δ from funext d, smul_dotProduct, smul_eq_zero_iff_right X_ne_zero]⟩
    · exact (not_forall.1 o).elim fun j o => ⟨_, j, o, fun _ => .rfl⟩
  let r (c : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)) : ContinuousTwistedCocycles ψ := ⟨_, (MonoidHom.ext (le_c0 (Ψ := ev.toMonoidHom.comp χ) q) : constantCoeff.toMonoidHom.comp (ev.toMonoidHom.comp χ) = ψ) ▸ le_map c.2 (e := constantCoeff) (le_cc 0 |>.congr coeff_zero_eq_constantCoeff_apply)⟩
  have s c : zeroExtensionFromSubgroup (r c).1 = lec c.1 0 := congrArg lex (funext fun t => (coeff_zero_eq_constantCoeff_apply _).symm)
  have t {c d : ContinuousTwistedCocycles ψ} (o : zeroExtensionFromSubgroup c.1 = zeroExtensionFromSubgroup d.1) : c = d := Subtype.ext (funext fun y => (zeroExtensionFromSubgroup_coe _ y).symm.trans ((congrFun o y).trans (zeroExtensionFromSubgroup_coe _ y)))
  rw [le_red _ constantCoeff _ (le_inj (ub_of_uv hQ u) _) (le_inj (ub_of_uv hQ u) ψ) (fun w => (b w).trans (fox_dotProduct_eq_zero_iff_exists_cocycle p2 hQ u k w)) a r (fun _ => rfl) (E' := E') (F' := F')
    (fun c => t (by rw [(g _).1, s, s, hE])) fun c => t (by rw [(g _).2, s, s, hF])]
  have l : ∀ c y, ((E' * F' - F' * E') c).1 y = br (lw e) (lw f) (zeroExtensionFromSubgroup c.1) y.1 := fun c y => by
    rw [br, ← (g c).1, ← (g c).2, ← (g _).1, ← (g _).2, Pi.sub_apply, zeroExtensionFromSubgroup_coe, zeroExtensionFromSubgroup_coe]; rfl
  exact congrArg (fun A => LinearMap.trace _ _ (A ^ 2)) (LinearMap.ext fun c => Subtype.ext (funext fun y =>
    (l c y).trans (Classical.epsilon_spec (p := fun A : End ℂ_[p] (ContinuousTwistedCocycles ψ) => ∀ c y, (A c).1 y = br (lw e) (lw f) (zeroExtensionFromSubgroup c.1) y.1) ⟨_, l⟩ c y).symm))
omit hE hF in
theorem le_act (ch : ψ ∈ FiniteOrderCharacters₂ p U) (hx : IsZeroExtendedHom U x) {K : Subgroup (MulAut Q)} (ct : ∀ k ∈ K, Continuous k) (H : ∀ s ∈ FiniteOrderCharacters₂ p U, (∀ t : U, x t = 0 → s t = 1) → PreservesCharacter K (ψ * s) ∧ ∃ ρ : K →* End ℂ_[p] (ContinuousTwistedCocycles (ψ * s)),
    (∀ k ∈ commutator K, IsNilpotent (ρ k - 1)) ∧ ∀ k c, zeroExtensionFromSubgroup (ρ k c).1 = zeroExtensionFromSubgroup c.1 ∘ ⇑k.1⁻¹) :
    ∃ ρ : K →* End ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)), (∀ k ∈ commutator K, IsNilpotent (ρ k - 1)) ∧ ∀ k c d, lec (ρ k c).1 d = lec c.1 d ∘ ⇑k.1⁻¹ := by
  have ku (g : K) := apply_mem_of_mem_characterStabilizer (le_characterStabilizer_of_Kp (H 1 (IsLocallyConstant.const 1) fun _ _ => rfl).1 g.2)
  let κ (g : K) (y : U) : U := ⟨_, ku g⁻¹ y⟩
  have dn {F} o := le_den (F := F) (ub_of_uv hQ u) (hx.1.comp continuous_subtype_val) (fun a b => hx.2.2 _ a.2 _ b.2) ch o k q
  have kx g y : ev (χ (κ g y)) = ev (χ y) := sub_eq_zero.1 ((map_sub ..).symm.trans (dn fun s a b v _ o => by
    obtain ⟨w, w1, w2⟩ := (H s a b).1 _ g⁻¹.2 y
    rw [show w = κ g y from Subtype.ext w1, ← o] at w2
    exact (map_sub ..).trans (sub_eq_zero.2 w2)))
  let ρ : K →* End ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)) := ⟨⟨fun g => (LinearMap.funLeft _ _ (κ g)).restrict fun c m => Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp (((ct _ g⁻¹.2).comp continuous_subtype_val).subtype_mk _), fun a b =>
    (congrArg c (Subtype.ext (map_mul g.1⁻¹ a.1 b.1))).trans (((continuous_and_cocycle_of_mem_Zc₂ m).2 (κ g a) (κ g b)).trans (congrArg (_ + · * _) (kx g a)))⟩, rfl⟩, fun _ _ => rfl⟩
  refine ⟨ρ, fun g m => ⟨Fintype.card (Fin h ⊕ Fin h), LinearMap.ext fun a => ?_⟩, fun g c d => lex_ext _ (fun y => lex_in (fun t => coeff d (c.1 t)) (κ g y)) fun y n => lex_out (fun t => coeff d (c.1 t)) (y := g.1⁻¹ y) fun o => n (by simpa using ku g ⟨_, o⟩)⟩
  obtain ⟨c, l, o⟩ := exists_universal_cocycles p2 hQ u i.swap
  have sc {S : Type} [CommRing S] (v : SurfacePowerSeriesRing p h →+* S) n j := Function.Semiconj.iterate_right (f := (v ∘ ·)) (ga := fun d => d ∘ κ g - d) (gb := fun d => d ∘ κ g - d) (fun d => funext fun y => map_sub ..) n (c j)
  refine (smul_eq_zero_iff_right (show ev (leD p h i.swap) ≠ 0 from fun o => le_nz u q x0 (by rw [o, map_zero]))).1 ?_
  rw [← map_smul, ← o ev k, map_sum]
  refine Finset.sum_eq_zero fun j _ => (map_smul ..).trans (smul_eq_zero_of_right _ (Subtype.ext ?_))
  rw [End.pow_apply]
  refine (Function.Semiconj.iterate_right (f := Subtype.val) (ga := ⇑(ρ g - 1)) (gb := fun d => d ∘ κ g - d) (fun d => rfl) _ _).trans ((sc ev _ j).symm.trans (funext fun y => dn fun s a b v w o => ?_))
  obtain ⟨-, r, r1, r2⟩ := H s a b
  have := FiniteDimensional.of_injective _ (le_inj (ub_of_uv hQ u) (ψ * s))
  have n := (r g - 1).aeval_self_charpoly
  rw [(r1 g m).charpoly_eq_X_pow_finrank, Polynomial.aeval_X_pow] at n
  have := congrArg Subtype.val (LinearMap.congr_fun (pow_eq_zero_of_le ((LinearMap.finrank_le_finrank_of_injective (le_inj (ub_of_uv hQ u) (ψ * s))).trans_eq (finrank_fintype_fun_eq_card _)) n) ⟨_, o ▸ le_map (l j) w⟩)
  rw [End.pow_apply, Function.Semiconj.iterate_right (f := Subtype.val) (gb := fun d => d ∘ κ g - d) fun d => funext fun y => congrArg (· - d.1 y) ((zeroExtensionFromSubgroup_coe _ y).symm.trans ((congrFun (r2 g d) y).trans (zeroExtensionFromSubgroup_coe _ (κ g y))))] at this
  exact congrFun ((sc v _ j).trans this) y
end ProPGrothendieck.VirtuallySolubleAction
