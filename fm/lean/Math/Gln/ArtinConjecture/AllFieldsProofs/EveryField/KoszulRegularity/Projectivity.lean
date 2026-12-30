import Gln.ArtinConjecture.AllFieldsProofs.EveryField.KoszulRegularity.TorusGrading
import Gln.ArtinConjecture.AllFields.Assembly.StageAnnihilator.Specialisation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
open ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFieldsProofs.DiamondOperatorTwists Finset Function
variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R}

variable (N g) in
def torusMonomialHom : Multiplicative (ι × Fin N → ℤ) →* (Fin N → (Af K)ˣ) where
  toFun n := ∏ q, xx g q ^ n.toAdd q
  map_one' := by simp
  map_mul' a b := by simp [zpow_add, Finset.prod_mul_distrib]

theorem xpow_single_eq_xx (q : ι × Fin N) : torusMonomialHom N g (.ofAdd (Pi.single q 1)) = xx g q := by
  simp only [torusMonomialHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [Finset.prod_eq_single q] <;> simp +contextual

variable (N R) in
abbrev TorusLaurentRing : Type := AddMonoidAlgebra R (ι × Fin N → ℤ)

variable (p N g) in
abbrev DiamondGroup₂ : Type := Multiplicative (∀ q : ι × Fin N, ZMod (ord p g q.1))

instance ord_neZero (j : ι) : NeZero (ord p g j) := ⟨pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero⟩

theorem sum_pow_ext {A : Type} [Monoid A] {o : ℕ} [NeZero o] {b : A} (hb : b ^ o = 1) (x y : ZMod o) :
    b ^ (x + y).val = b ^ x.val * b ^ y.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hb, pow_add]

section chart
variable (h : IsChart p g η I)
include h

theorem alg_congr {s t : Fin N → (Af K)ˣ} (e : τE p N g s = τE p N g t) :
    alg h (MonoidAlgebra.of R _ s) = alg h (MonoidAlgebra.of R _ t) := T_ext h fun v => by
  rw [alg_T, alg_T]
  exact congrArg _ (funext fun j => by
    rw [tor_congr h j (show (QuotientGroup.mk' (TorusPowerUnitsAtPrime p N g j) fun i => Top.PrincipalSeries₂.cu (wp g j) (s i)) = QuotientGroup.mk' (TorusPowerUnitsAtPrime p N g j) fun i => Top.PrincipalSeries₂.cu (wp g j) (t i) from congrFun e j)])

theorem cu_xpow_eq_cu_uniformiser_zpow (n : Multiplicative (ι × Fin N → ℤ)) (j : ι) (i : Fin N) :
    Top.PrincipalSeries₂.cu (wp g j) (torusMonomialHom N g n i) = Top.PrincipalSeries₂.cu (wp g j) (g j).ϖ ^ n.toAdd (j, i) := by
  simp only [torusMonomialHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Finset.prod_apply, map_prod, Finset.prod_eq_single (j, i)]
  · rw [Pi.pow_apply, map_zpow, xx, cu_mulSingle_apply h (j, i) (h.valid j).ϖ_at, if_pos rfl]
  · intro q _ ne
    rw [Pi.pow_apply, map_zpow, xx, cu_mulSingle_apply h q (h.valid q.1).ϖ_at, if_neg ne.symm, one_zpow]
  · simp

theorem varpi_norm (j : ι) : ‖(Top.PrincipalSeries₂.cu (wp g j) (g j).ϖ : Fld (wp g) j)‖ < 1 := by
  have u : Loc.IsUniformizer (Top.PrincipalSeries₂.cu (wp g j) (unif (wp g j))) := Loc.isUniformizer_of_valued _ <| by
    rw [unif, unitComponent_part_singleton, if_pos rfl]
    refine (ArtinSoluble.Z.K.Ad.val_alg _).trans (Classical.epsilon_spec (p := fun x : Kˣ => (wp g j).valuation K x = WithZero.exp (-1)) ?_)
    obtain ⟨x, hx⟩ := (wp g j).valuation_exists_uniformizer K
    exact ⟨.mk0 x fun e => WithZero.exp_ne_zero (hx.symm.trans (by simp [e])), hx⟩
  have m := (unit_iff (wp g j) _).2 ((h.valid j).ϖ_unif (wp g j) (Set.notMem_empty _))
  rw [map_div, Loc.IwahoriCompletions.mem_units, Units.val_div_eq_div_val, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (Units.ne_zero _))] at m
  rw [m]; exact u.1

theorem exists_diamondGroup_hom_torusGradingGroup : ∃ dE : DiamondGroup₂ p N g →* TorusGradingGroup p N g, ∀ a, dE a = τE p N g (ta g fun q => (a.toAdd q).val) := by
  refine ⟨MonoidHom.mk' (fun a => τE p N g (ta g fun q => (a.toAdd q).val)) fun a b => funext fun j => ?_, fun a => rfl⟩
  rw [Pi.mul_apply, τE_apply, τE_apply, τE_apply, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  simp only [Subgroup.mem_pi, Set.mem_univ, true_implies, Pi.mul_apply, Pi.inv_apply, cu_ta_eq_tauL_pow h, toAdd_mul, Pi.add_apply]
  intro i
  simp only [← zpow_natCast, ← zpow_neg, ← zpow_add]
  refine (tau_mem_iff h j _).2 ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

theorem coprod_injective {dE : DiamondGroup₂ p N g →* TorusGradingGroup p N g} (hd : ∀ a, dE a = τE p N g (ta g fun q => (a.toAdd q).val)) :
    Injective (((τE p N g).comp (torusMonomialHom N g)).coprod dE) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨n, a⟩ e
  rw [MonoidHom.coprod_apply, MonoidHom.comp_apply, hd] at e
  have key : ∀ j i, Top.PrincipalSeries₂.cu (wp g j) (g j).ϖ ^ n.toAdd (j, i) * localTauUnit g j ^ ((a.toAdd (j, i)).val : ℤ) ∈ PowerUnitsAtPrime p g j := fun j i => by
    have := congrFun e j
    rw [Pi.mul_apply, τE_apply, τE_apply, ← map_mul, Pi.one_apply, mk_eq_one] at this
    rw [zpow_natCast]
    simpa [cu_xpow_eq_cu_uniformiser_zpow h, cu_ta_eq_tauL_pow h] using this i
  have n0 : ∀ q, n.toAdd q = 0 := fun q => by
    have m := (tameU (p := p) (g := g) q.1).norm_eq _ (key q.1 q.2)
    have t := tau_unit h q.1
    rw [Loc.IwahoriCompletions.mem_units] at t
    rw [Units.val_mul, norm_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, norm_zpow, norm_zpow, t, one_zpow, mul_one] at m
    exact (zpow_eq_one_iff_right₀ (norm_nonneg _) (varpi_norm h q.1).ne).1 m
  refine Prod.ext (Multiplicative.toAdd.injective (funext fun q => n0 q)) (Multiplicative.toAdd.injective (funext fun q => ?_))
  have m := key q.1 q.2
  rw [n0 (q.1, q.2), zpow_zero, one_mul, tau_mem_iff h, Int.natCast_dvd_natCast] at m
  exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt m (ZMod.val_lt _))

def laurentAction : TorusLaurentRing N R (ι := ι) →ₐ[R] Module.End R (ChartLevelModule p N R g) :=
  (alg h).comp (AddMonoidAlgebra.lift R (Tor (K := K) N R) _ ((MonoidAlgebra.of R _).comp (torusMonomialHom N g)))

theorem exists_proj : (∃ (Z : Type) (s : ChartLevelModule p N R g →ₗ[R] Z →₀ TorusLaurentRing N R (ι := ι)) (π : (Z →₀ TorusLaurentRing N R (ι := ι)) →ₗ[R] ChartLevelModule p N R g),
      (∀ v, π (s v) = v) ∧ (∀ c v, s (laurentAction h c v) = c • s v) ∧ ∀ c f, π (c • f) = laurentAction h c (π f)) ∧
    ∃ ψ : Module.End R (ChartLevelModule p N R g), (∀ c v, ψ (laurentAction h c v) = laurentAction h c (ψ v)) ∧
      ∀ v, ∑ a : DiamondGroup₂ p N g, alg h (MonoidAlgebra.of R _ (ta g fun q => (a.toAdd q).val))
        (ψ (alg h (MonoidAlgebra.of R _ (ta g fun q => (a⁻¹.toAdd q).val)) v)) = v := by
  obtain ⟨gr, g1, g2⟩ := exists_gr (N := N) h
  obtain ⟨dE, hd⟩ := exists_diamondGroup_hom_torusGradingGroup (N := N) h
  choose sec hsec using τE_surjective (p := p) (N := N) (g := g) h.inj
  let top : TorusGradingGroup p N g →* Module.End R (ChartLevelModule p N R g) :=
    { toFun := fun e => alg h (MonoidAlgebra.of R _ (sec e))
      map_one' := by
        rw [alg_congr h (show τE p N g (sec 1) = τE p N g 1 by rw [hsec, map_one]), map_one, map_one]
      map_mul' := fun e f => by
        rw [← map_mul (alg h), ← map_mul (MonoidAlgebra.of R _)]
        exact alg_congr h (by rw [map_mul, hsec, hsec, hsec]) }
  have top_eq : ∀ t, top (τE p N g t) = alg h (MonoidAlgebra.of R _ t) := fun t => alg_congr h (hsec _)
  let Φ := MonoidAlgebra.lift R (Module.End R (ChartLevelModule p N R g)) (TorusGradingGroup p N g) top
  letI : Module (MonoidAlgebra R (TorusGradingGroup p N g)) (ChartLevelModule p N R g) := Module.compHom _ Φ.toRingHom
  haveI : IsScalarTower R (MonoidAlgebra R (TorusGradingGroup p N g)) (ChartLevelModule p N R g) := .of_algebraMap_smul fun c v => by
    show Φ (algebraMap R _ c) v = c • v
    rw [AlgHom.commutes]; rfl
  letI : Module (TorusLaurentRing N R (ι := ι)) (ChartLevelModule p N R g) := Module.compHom _ (laurentAction h).toRingHom
  haveI : IsScalarTower R (TorusLaurentRing N R (ι := ι)) (ChartLevelModule p N R g) := .of_algebraMap_smul fun c v => by
    show laurentAction h (algebraMap R _ c) v = c • v
    rw [AlgHom.commutes]; rfl
  have sm (e : TorusGradingGroup p N g) (v : ChartLevelModule p N R g) : MonoidAlgebra.of R (TorusGradingGroup p N g) e • v = top e v := by
    show Φ _ v = _
    rw [show Φ (MonoidAlgebra.of R _ e) = top e from MonoidAlgebra.lift_of _ _]
  have G : Top.StageAnnihilator.Graded (MonoidAlgebra.of R (TorusGradingGroup p N g)) gr := ⟨g1, fun a v e => by
    rw [sm, sm, ← hsec a, top_eq]; exact g2 _ _ _⟩
  obtain ⟨pr, ψ, hψ⟩ := G.projective (α := ι × Fin N) (coprod_injective h hd) fun n v => by
    rw [sm, MonoidHom.comp_apply, top_eq]
    show laurentAction h (Top.HomotopyCayleyHamilton.mon R n) v = _
    simp only [laurentAction, AlgHom.comp_apply, Top.HomotopyCayleyHamilton.mon]
    exact congrArg (fun x => alg h x v) (by simp [MonoidAlgebra.of])
  refine ⟨?_, ψ.restrictScalars R, fun c v => ψ.map_smul c v, fun v => ?_⟩
  · obtain ⟨s, hs⟩ := Module.projective_def'.1 pr
    refine ⟨ChartLevelModule p N R g, s.restrictScalars R, (Finsupp.linearCombination (TorusLaurentRing N R (ι := ι)) id).restrictScalars R,
      LinearMap.congr_fun hs, fun c v => s.map_smul c v, fun c f => map_smul (Finsupp.linearCombination (TorusLaurentRing N R (ι := ι)) id) c f⟩
  · refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (hψ v)
    simp only [MonoidHom.comp_apply, sm, hd, top_eq]
    rfl

end chart
end ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
