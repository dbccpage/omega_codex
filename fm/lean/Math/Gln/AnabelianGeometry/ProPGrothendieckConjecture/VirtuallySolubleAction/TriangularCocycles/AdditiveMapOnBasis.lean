import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.ExponentialSeries
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.BoundedSeriesOnDisc
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.KernelDomain

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Filter Topology Multiplicative
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def additiveMapOfBasisValues (b : Fin n → ℂ_[p]) : (Fin n → ℤ_[p]) →+ ℂ_[p] := .mk' (fun v => ∑ i, zC p (v i) * b i) fun _ _ => by simp [add_mul, Finset.sum_add_distrib]
theorem continuous_additiveMapOfBasisValues (b : Fin n → ℂ_[p]) : Continuous (additiveMapOfBasisValues b) :=
  continuous_finsetSum (f := fun i (v : Fin n → ℤ_[p]) => zC p (v i) * b i) Finset.univ fun i _ => (SurfaceActionWeightCriterion.continuous_zC.comp (continuous_apply i)).mul continuous_const
theorem lnX_smul (b : Fin n → ℂ_[p]) (a : ℤ_[p]) (v) : additiveMapOfBasisValues b (a • v) = zC p a * additiveMapOfBasisValues b v := by simp [additiveMapOfBasisValues, Finset.mul_sum, mul_assoc]
theorem additiveMapOfBasisValues_single (b : Fin n → ℂ_[p]) (i) : additiveMapOfBasisValues b (Pi.single i 1) = b i := by simp [additiveMapOfBasisValues, Pi.single_apply, apply_ite (zC p)]
theorem exists_ringHom_rescaledExpSeries_of_additive {κ : Multiplicative (Fin n → ℤ_[p]) →* krL p n} (c : Continuous κ) (e : ∀ i, κ (ofAdd (Pi.single i 1)) = 1 + X i) (x : (Fin n → ℤ_[p]) →+ ℂ_[p]) (k : Continuous x) :
    ∃ σ : krL p n →+* PowerSeries ℂ_[p], Continuous σ ∧ ∀ v, σ (κ v) = rescaledExpSeries (x v.toAdd) := by
  obtain ⟨s, cs, -, s1⟩ := exists_algHom_one_add_X_eq_rescaledExpSeries fun i => x (Pi.single i 1)
  have cσ : Continuous (s.toRingHom.comp (map (zC p))) := Continuous.comp (g := s) cs (continuous_pi fun d => SurfaceActionWeightCriterion.continuous_zC.comp (WithPiTopology.continuous_coeff _ d))
  let F : Multiplicative (Fin n → ℤ_[p]) →* PowerSeries ℂ_[p] := ⟨⟨fun y => rescaledExpSeries (x y.toAdd), by simp [rescaledExpSeries]⟩, fun y z => by dsimp only; rw [toAdd_mul, map_add, PowerSeries.exp_mul_exp_eq_exp_add]⟩
  refine ⟨_, cσ, mem_closed_submonoid_of_single_mem (((s.toRingHom.comp (map (zC p))).toMonoidHom.comp κ).eqLocusM F) (isClosed_eq (cσ.comp c) (continuous_pi fun d => ?_)) fun i => ?_⟩
  · refine (((k.comp continuous_toAdd).pow (d ())).div_const ((d ()).factorial : ℂ_[p])).congr fun y => ?_
    rw [Finsupp.unique_single d, Finsupp.single_eq_same]
    exact (coeff_rescaledExpSeries _ _).symm
  · show s (map (zC p) (κ (ofAdd (Pi.single i 1)))) = rescaledExpSeries (x (Pi.single i 1))
    rw [e, map_add, map_one, map_X, s1]
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {x₀ : Fin n → V} {χ : V →* krL p n} (u : IsUniversalCharacterBasis x₀ χ)
include u
theorem sum_smul_eq_zero_of_expSeries_hull {x x' : V → ℂ_[p]} (c : Continuous x) (h : ∀ y z, x (y * z) = x y + x z) (c' : Continuous x') (h' : ∀ y z, x' (y * z) = x' y + x' z) (o : ∀ y, x y = 0 → x' y = 0)
    {σ σ' : krL p n →+* PowerSeries ℂ_[p]} (c1 : Continuous σ) (c2 : Continuous σ') (e1 : ∀ y, σ (χ y) = rescaledExpSeries (x y)) (e2 : ∀ y, σ' (χ y) = rescaledExpSeries (x' y)) {J : Type} [Fintype J] {b : J → ℂ_[p]} {g : J → krL p n}
    (z : ∑ j, b j • σ (g j) = 0) : ∑ j, b j • σ' (g j) = 0 := by
  obtain ⟨l, cl, sl, el⟩ := exists_surjective_padicInt_coordinates u
  have ex : ∀ {x : V → ℂ_[p]}, Continuous x → (∀ y z, x (y * z) = x y + x z) → ∀ y, additiveMapOfBasisValues (x ∘ x₀) (l y).toAdd = x y := fun {x} c h =>
    mem_closed_subgroup_of_generators_mem₄ u (((additiveMapOfBasisValues (x ∘ x₀)).toMultiplicative.comp l).eqLocus (.mk' (fun y => ofAdd (x y)) h)) (show IsClosed {y | additiveMapOfBasisValues (x ∘ x₀) (l y).toAdd = x y} from isClosed_eq ((continuous_additiveMapOfBasisValues _).comp cl) c) fun i =>
      show additiveMapOfBasisValues (x ∘ x₀) (l (x₀ i)).toAdd = x (x₀ i) by rw [el]; exact additiveMapOfBasisValues_single _ i
  let B : Submodule ℤ_[p] (Fin n → ℤ_[p]) := ⟨(additiveMapOfBasisValues (x ∘ x₀)).ker.toAddSubmonoid, fun a v m => (lnX_smul _ a v).trans (mul_eq_zero_of_right _ m)⟩
  have : Module.IsTorsionFree ℤ_[p] (_ ⧸ B) := .of_smul_eq_zero fun a v => v.inductionOn' fun v m => (em (a = 0)).imp_right fun a0 => (Submodule.Quotient.mk_eq_zero B).2
    ((mul_eq_zero.1 ((lnX_smul _ a v).symm.trans ((Submodule.Quotient.mk_eq_zero B).1 m))).resolve_left fun q => a0 (norm_eq_zero.1 ((SenTheoryCharts.norm_zC₂ a).symm.trans (norm_eq_zero.2 q))))
  obtain ⟨m, π, s, ps, kπ⟩ : ∃ (m : ℕ) (π : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] Fin m → ℤ_[p]) (s : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] Fin n → ℤ_[p]), π ∘ₗ s = .id ∧ LinearMap.ker π = B := by
    let e := (Module.finBasis ℤ_[p] (_ ⧸ B)).equivFun
    obtain ⟨s, q⟩ := (e.toLinearMap ∘ₗ B.mkQ).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (e.surjective.comp B.mkQ_surjective))
    exact ⟨_, _, s, q, by rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]⟩
  obtain ⟨κ, cκ, eκ⟩ := exists_universal_character_single_eq_one_add_X p (Fin m)
  let ω := (κ.comp π.toAddMonoidHom.toMultiplicative).comp l
  have cω : Continuous ω := cκ.comp (π.continuous_on_pi.comp cl)
  obtain ⟨ρ, cρ, eρ⟩ := exists_continuous_eval_mvPowerSeries (fun i => ω (x₀ i) - 1) fun i => by
    rw [map_sub, map_one, sub_eq_zero]
    exact mem_closed_submonoid_of_single_mem ((constantCoeff.toMonoidHom.comp κ).eqLocusM 1) (isClosed_eq ((WithPiTopology.continuous_constantCoeff ℤ_[p]).comp cκ) continuous_const) (fun i => show constantCoeff (κ _) = 1 by simp [eκ]) _
  have eω : ∀ y, ρ (χ y) = ω y := mem_closed_subgroup_of_generators_mem₄ u ((ρ.toMonoidHom.comp χ).eqLocus ω) (isClosed_eq (cρ.comp u.2.2.2.1) cω) fun i => show ρ (χ _) = _ by simp [u.2.2.2.2.1, eρ]
  obtain ⟨τ, cτ, eτ⟩ := exists_ringHom_rescaledExpSeries_of_additive cκ eκ ((additiveMapOfBasisValues (x' ∘ x₀)).comp s.toAddMonoidHom) ((continuous_additiveMapOfBasisValues _).comp s.continuous_on_pi)
  obtain rfl : σ' = τ.comp ρ := ringHom_ext_of_character u c2 (cτ.comp cρ) fun y => by
    rw [e2, RingHom.comp_apply, eω, ← ex c' h']
    refine .trans (congrArg _ ?_) (eτ _).symm
    obtain ⟨w, q⟩ := sl (ofAdd ((l y).toAdd - s (π (l y).toAdd)))
    have := o w ((ex c h w).symm.trans (kπ.le (by rw [q, LinearMap.mem_ker, toAdd_ofAdd, map_sub, ← LinearMap.comp_apply, ps, LinearMap.id_apply, sub_self])))
    rw [← ex c' h', q, toAdd_ofAdd, map_sub, sub_eq_zero] at this
    exact this
  have := seriesVanishingAtTorsionPoints_holds p _ _ (ρ ∘ g) b fun w cw ⟨N, hN⟩ => by
    let ψ : ContinuousCharacterPoint p V := ⟨w.toMonoidHom.comp ω, cw.comp cω⟩
    have k : ∀ y, ψ.1 y ^ p ^ N = 1 := fun y => mem_closed_submonoid_of_single_mem (((w.toMonoidHom.comp κ) ^ p ^ N).eqLocusM 1) (isClosed_eq ((cw.comp cκ).pow _) continuous_const)
      (fun i => show w (κ _) ^ _ = 1 by rw [eκ, map_add, map_one, hN]) _
    obtain ⟨ev, c0, -, f0, f1⟩ := map_character_eq_smul_rescaledExpSeries u ψ
    obtain ⟨t, ct, t0, t1⟩ := exists_algHom_one_add_X_eq_rescaledExpSeries fun i => x (x₀ i)
    suffices ∑ j, b j • t (ev (g j)) = 0 by
      simpa [t0, f0 (w.comp ρ) (cw.comp cρ) fun y => congrArg w (eω y)] using congrArg PowerSeries.constantCoeff this
    refine (sum_smul_eq_zero_independent_of_point u leafTranslationRingHom_holds c h (t := 1) (IsLocallyConstant.const 1) (fun S => ?_) (fun y q => ?_) (σ' := t.toRingHom.comp ev) c1 (ct.comp c0) (fun y => (e1 y).trans (one_smul _ _).symm) (f1 x t c h ct t1) z :)
    · convert (((Polynomial.nthRootsFinset (p ^ N) (1 : ℂ_[p])).finite_toSet.sdiff (t := S)).isClosed.preimage ψ.2).isOpen_compl using 1
      ext y
      simp [Polynomial.mem_nthRootsFinset (pow_pos (Fact.out : p.Prime).pos N), k]
    · show w (κ (ofAdd (π (l y).toAdd))) = 1
      rw [show π (l y).toAdd = 0 from kπ.ge ((ex c h y).trans q), ofAdd_zero, map_one, map_one]
  refine PowerSeries.ext fun d => (map_sum ..).trans ((mk_hs (ρ ∘ g) b ((PowerSeries.coeff d).toAddMonoidHom.comp τ.toAddMonoidHom) ((continuous_powerSeries_coeff d).comp cτ)).unique ?_)
  simp only [this, zero_mul]
  exact hasSum_zero
theorem exists_family_ringHom_rescaledExpSeries : ∃ e : (V → ℂ_[p]) → krL p n →+* PowerSeries ℂ_[p], (∀ g, Continuous (e g)) ∧ ∀ g, Continuous g → (∀ y z, g (y * z) = g y + g z) → ∀ y, e g (χ y) = rescaledExpSeries (g y) := by
  obtain ⟨ev, c0, -, -, f1⟩ := map_character_eq_smul_rescaledExpSeries u ⟨1, continuous_const⟩
  choose s cs _ s1 using fun g : V → ℂ_[p] => exists_algHom_one_add_X_eq_rescaledExpSeries fun i => g (x₀ i)
  exact ⟨fun g => (s g).toRingHom.comp ev, fun g => Continuous.comp (g := s g) (cs g) c0, fun g a b y => (f1 g (s g) a b (cs g) (s1 g) y).trans (one_smul _ _)⟩
omit u
theorem expSeries_relation_of_ker_le {I : Type} [Fintype I] {x : I → V} {χ : V →* MvPowerSeries I ℤ_[p]} (u : IsUniversalCharacterBasis x χ) : ∃ e : (V → ℂ_[p]) → MvPowerSeries I ℤ_[p] →+* PowerSeries ℂ_[p], ∀ g ∈ ContinuousTwistedCocycles (1 : Pt p V),
    (∀ n, Continuous fun f => PowerSeries.coeff n (e g f)) ∧ (∀ y, e g (χ y) = rescaledExpSeries (g y)) ∧ ∀ g' ∈ ContinuousTwistedCocycles (1 : Pt p V), (∀ y, g y = 0 → g' y = 0) → ∀ f : MvPowerSeries I ℤ_[p] →₀ ℂ_[p],
      (f.sum fun a c => c • e g a) = 0 → (f.sum fun a c => c • e g' a) = 0 := by
  obtain ⟨r, c, q⟩ := exists_continuous_ringHom_rename_one_add_X (p := p) (Fintype.equivFin I)
  have u' : IsUniversalCharacterBasis (x ∘ (Fintype.equivFin I).symm) (r.toMonoidHom.comp χ) :=
    ⟨u.1, u.2.1, u.2.2.1, c.comp u.2.2.2.1, fun i => by simpa [u.2.2.2.2.1] using q ((Fintype.equivFin I).symm i), by simpa using u.2.2.2.2.2⟩
  obtain ⟨e, ce, he⟩ := exists_family_ringHom_rescaledExpSeries u'
  have z : ∀ g ∈ ContinuousTwistedCocycles (1 : Pt p V), Continuous g ∧ ∀ y z, g (y * z) = g y + g z := fun g m => (continuous_and_cocycle_of_mem_Zc₂ m).imp_right fun a y z => by simpa using a y z
  refine ⟨fun g => (e g).comp r, fun g m => ⟨fun n => (continuous_powerSeries_coeff n).comp ((ce g).comp c), he g (z g m).1 (z g m).2, fun g' m' o f k => ?_⟩⟩
  rw [Finsupp.sum, ← Finset.sum_coe_sort] at k ⊢
  exact sum_smul_eq_zero_of_expSeries_hull u' (z g m).1 (z g m).2 (z g' m').1 (z g' m').2 o (ce g) (ce g') (he g (z g m).1 (z g m).2) (he g' (z g' m').1 (z g' m').2) (g := fun j : f.support => r j.1) k
theorem lineDenseInHull_holds : LineDenseInHull := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ _ _ _ _ _ _ _ _ uv => expSeries_relation_of_ker_le (ub_of_uv hQ uv)
end ProPGrothendieck.VirtuallySolubleAction
