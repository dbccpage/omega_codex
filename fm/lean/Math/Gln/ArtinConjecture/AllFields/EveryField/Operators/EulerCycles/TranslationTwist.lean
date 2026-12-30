import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.LocallyAlgebraicDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.LocalRules
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.FrameLevels
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
noncomputable section
open scoped Classical PowerSeries
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open ArtinSoluble.L.Loc (Curve Model Z2 Weight IsCc ext0 algHom)
open ArtinSoluble.L.Op (Quad Idx AllEmbeddings)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
  {R : Type} [CommRing R] {S T : Set (Pl K)} {𝒱 : Weight N} {w w' : AllEmbeddings 𝒦 → ℤ} {y : Mat K N N} {g : GA K N}
open ArtinSoluble.L.Loc.LocalModelProperties (extendByZeroFromUnits_val extendByZeroFromUnits_of_not_isUnit)
open ArtinSoluble.L.Op.Cl (algebraicIdeleCharacter)

namespace LocallyAlgebraicSpan
theorem mem_wild_iff {u : Pl K} : u ∈ wild p K ↔ ∃ v, 𝔰.X.pl v = u := not_not.symm.trans (Set.ext_iff.1 𝔰.X.range_place u).symm
theorem place_mem_wild (v) : 𝔰.X.pl v ∈ wild p K := (mem_wild_iff 𝔰).2 ⟨v, rfl⟩
theorem π_eq (v) (x : Af K) : 𝔰.X.π v x = 𝔰.X.iso v (ev (𝔰.X.pl v) x) := 𝔰.X.π_eq v x
theorem π_idem (v) : 𝔰.X.π v (idem S) = if 𝔰.X.pl v ∈ S then 1 else 0 := by rw [π_eq, ArtinSoluble.Z.K.Ad.ev_idem, apply_ite (𝔰.X.iso v), map_one, map_zero]

theorem map_rel (le : wild p K ⊆ S) (h : Tr.Rel S y g) (v) : y.map (𝔰.X.π v) = (g.map (𝔰.X.π v)).val := Matrix.ext fun i j => by
  have := congrArg (fun y : Mat K N N => 𝔰.X.π v (y i j)) h
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, π_idem, if_pos (le (place_mem_wild 𝔰 v)), one_mul] at this
  exact this

theorem wildPlacesProduct_eq_prod (le : wild p K ⊆ S) (h : Tr.Rel S y g) (f : ∀ v, GL (Fin N) (𝒦 v) → R) : wildPlacesProduct 𝔰 f y = ∏ v, f v (g.map (𝔰.X.π v)) := by
  simp only [wildPlacesProduct, map_rel 𝔰 le h, extendByZeroFromUnits_val]

theorem algCharacter_part_compl (le : wild p K ⊆ S) (x : (Af K)ˣ) : algebraicIdeleCharacter 𝔰.X w (part Sᶜ x) = 1 := Units.ext <| (ArtinSoluble.L.Op.Cl.algebraicIdeleCharacter_apply ..).trans <|
  Finset.prod_eq_one fun σ _ => by rw [π_eq, ev_part, if_neg (Set.notMem_compl_iff.2 (le (place_mem_wild 𝔰 _))), map_one, map_one, _root_.one_zpow]

theorem algCharacter_part (le : wild p K ⊆ S) (x : (Af K)ˣ) : algebraicIdeleCharacter 𝔰.X w (part S x) = algebraicIdeleCharacter 𝔰.X w x := by
  conv_rhs => rw [← part_mul_compl S x, map_mul, algCharacter_part_compl 𝔰 le, mul_one]

theorem algHom_add {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L] (a b) (u : Lˣ) : (algHom (fun σ => a σ + b σ) u).val = algHom a u * algHom b u := by
  simp only [ArtinSoluble.L.Loc.algHom_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun σ _ => zpow_add₀ ((map_ne_zero _).2 u.ne_zero) ..

theorem mc_add (v C) (g : GL (Fin N) (𝒦 v)) : mc 𝒱 (w' + w) v C g = algHom (w' ⟨v, ·⟩) g⁻¹.det * mc 𝒱 w v C g := by
  have : 𝒱.loc (algHom ((w' + w) ⟨v, ·⟩)) g⁻¹ = (algHom (w' ⟨v, ·⟩) g⁻¹.det).val • 𝒱.loc (algHom (w ⟨v, ·⟩)) g⁻¹ :=
    Matrix.ext fun a b => (congrArg (· * _) (algHom_add (w' ⟨v, ·⟩) (w ⟨v, ·⟩) g⁻¹.det)).trans (mul_assoc ..)
  rw [mc, this, Matrix.mul_smul, trace_smul]; rfl

theorem extendByZero_mul₄ {A : Type} [Monoid A] (f : Aˣ → R) (a b : Aˣ) (y : A) : ext0 f (a * y * b) = ext0 (fun g => f (a * g * b)) y := by
  by_cases u : IsUnit y
  · obtain ⟨y, rfl⟩ := u; simp only [← Units.val_mul, extendByZeroFromUnits_val]
  · rw [extendByZeroFromUnits_of_not_isUnit _ u, extendByZeroFromUnits_of_not_isUnit _ (by simpa)]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mc_scalar (v C) (z : (𝒦 v)ˣ) (g : GL (Fin N) (𝒦 v)) :
    algHom (fun σ => ArtinSoluble.L.Op.ThetaComparison.deg 𝒱 (w ⟨v, σ⟩)) z * mc 𝒱 w v C (GeneralLinearGroup.scalar _ z * g) = mc 𝒱 w v C g := by
  have : 𝒱.loc (algHom (w ⟨v, ·⟩)) (GeneralLinearGroup.scalar _ z) = (algHom (fun σ => ArtinSoluble.L.Op.ThetaComparison.deg 𝒱 (w ⟨v, σ⟩)) z).val • 1 := by
    have e (f : 𝒦 v →+* ℂ_[p]) : 𝒱.rep ((GeneralLinearGroup.scalar (Fin N) z).map f) = f z ^ ArtinSoluble.L.Op.ThetaComparison.deg 𝒱 0 • 1 := by
      have e : ((GeneralLinearGroup.scalar (Fin N) z).map f).val = f z • 1 := (diagonal_map f.map_zero).trans (smul_one_eq_diagonal (f z)).symm
      generalize (GeneralLinearGroup.scalar (Fin N) z).map f = g at e
      simp [Weight.rep, e, 𝒱.ρ_smul, smul_smul, ArtinSoluble.L.Op.ThetaComparison.deg, zpow_add₀ (z.isUnit.map f).ne_zero, _root_.zpow_mul, -Nat.cast_sum]
      rw [mul_comm]
    change (algHom (w ⟨v, ·⟩) (GeneralLinearGroup.scalar (Fin N) z).det).val • 𝒱.tens (fun σ => 𝒱.rep ((GeneralLinearGroup.scalar (Fin N) z).map (ArtinSoluble.L.Loc.embIn ℂ_[p] σ))) = _
    simp only [e]
    rw [ArtinSoluble.L.Op.ThetaComparison.tens_smul, ← Pi.one_def, 𝒱.tens.map_one, smul_smul, ArtinSoluble.L.Loc.algHom_apply, ArtinSoluble.L.Loc.algHom_apply, ← Finset.prod_mul_distrib]
    refine congrArg (fun c : ℂ_[p] => c • _) (Finset.prod_congr rfl fun σ _ => ?_)
    rw [GeneralLinearGroup.det_scalar, Units.val_pow_eq_pow_val, map_pow, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ ((map_ne_zero _).2 z.ne_zero)]
    exact congrArg _ (by simp only [ArtinSoluble.L.Op.ThetaComparison.deg, Fintype.card_fin]; ring)
  have key {nI : Type _} {_ : Fintype nI} {_ : DecidableEq nI} (mC mA mS mB : Matrix nI nI ℂ_[p]) (c : ℂ_[p])
      (hS : mS = c • 1) (hB : mA * mS = mB) : c * Matrix.trace (mC * mA) = Matrix.trace (mC * mB) := by
    rw [← hB, hS, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hg : (GeneralLinearGroup.scalar (Fin N) z * g)⁻¹ * GeneralLinearGroup.scalar (Fin N) z = g⁻¹ := by
    rw [_root_.mul_inv_rev, inv_mul_cancel_right]
  unfold mc
  exact key _ _ _ _ _ this ((map_mul (𝒱.loc (algHom (w ⟨v, ·⟩))) _ _).symm.trans (congrArg (𝒱.loc (algHom (w ⟨v, ·⟩))) hg))

theorem eventually_stable {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    {U : Set Y} (c : IsCompact U) (o : IsOpen U) : ∀ᶠ z : G in 𝓝 1, ∀ y, z • y ∈ U ↔ y ∈ U := by
  have : ∀ᶠ z : G in 𝓝 1, ∀ y ∈ U, z • y ∈ U := c.eventually_forall_of_forall_eventually fun y m => (o.preimage continuous_smul).mem_nhds (by simpa)
  filter_upwards [this, (continuous_inv.tendsto' 1 1 inv_one).eventually this] with z a b y using ⟨fun m => by simpa using b _ m, a y⟩
end LocallyAlgebraicSpan
open LocallyAlgebraicSpan

theorem translate_mem_matrixCoeffs {h} (m : h ∈ auxiliaryInstance 𝔰 𝒱 w) (g g' : GA K N) : (fun y => h (g.val * y * g'.val)) ∈ auxiliaryInstance 𝔰 𝒱 w := by
  obtain ⟨C, rfl⟩ := m
  refine ⟨fun v => 𝒱.loc (algHom (w ⟨v, ·⟩)) (g.map (𝔰.X.π v))⁻¹ * (C v * 𝒱.loc (algHom (w ⟨v, ·⟩)) (g'.map (𝔰.X.π v))⁻¹),
    funext fun y => Finset.prod_congr rfl fun v _ => ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul]
  refine .trans (congrArg (ext0 · _) (funext fun a => ?_)) (extendByZero_mul₄ _ (g.map (𝔰.X.π v)) (g'.map (𝔰.X.π v)) _).symm
  simp only [mc, _root_.mul_inv_rev, map_mul, mul_assoc]
  rw [trace_mul_comm]; simp only [mul_assoc]

theorem translate_mem {h} (m : h ∈ alg 𝔰 S 𝒱 w) (g g' : GA K N) : (fun y => h (g.val * y * g'.val)) ∈ alg 𝔰 S 𝒱 w :=
  translate_mem_locs g g' (fun _ m => translate_mem_matrixCoeffs 𝔰 m g g') m

theorem LocallyAlgebraicSpan.scalar_mul {A : Type} [CommRing A] (z : Aˣ) (y : Matrix (Fin N) (Fin N) A) : (GeneralLinearGroup.scalar (Fin N) z).val * y = z.val • y :=
  (Algebra.smul_def z.val y).symm

theorem central_mem (z : (Af K)ˣ) (h) (m : h ∈ alg 𝔰 S 𝒱 w) : h ∘ (z.val • ·) ∈ alg 𝔰 S 𝒱 w := by
  simpa only [scalar_mul, Units.val_one, mul_one, comp_def] using translate_mem 𝔰 m (GeneralLinearGroup.scalar _ z) 1

variable (lev : IsLev p S) {h : Mat K N N → ℂ_[p]} (m : h ∈ alg 𝔰 S 𝒱 w)
include lev m

theorem continuous_of_mem : Continuous h := by
  refine (Submodule.span_le (p := continuousSubmodule (Mat K N N) ℂ_[p] ℂ_[p])).2 ?_ m
  rintro _ ⟨U, t, _, ⟨C, rfl⟩, rfl⟩
  obtain ⟨L, c, e⟩ := Tr.exists_lift (N := N) lev.1
  refine continuous_indicator (by simp [t.isClopen]) (ContinuousOn.mono (continuousOn_iff_continuous_restrict.2 ?_) (t.isClopen.1.closure_subset.trans t.3))
  refine .congr (continuous_finset_prod _ fun v _ => ?_) fun y => (wildPlacesProduct_eq_prod 𝔰 lev.2 (e y) _).symm
  exact (continuous_const.mul ((𝒱.continuous_loc _).comp ((𝔰.X.cont v).generalLinearGroup_map.comp c).inv)).matrix_trace

theorem twist_mem {χ : (Af K)ˣ →* ℂ_[p]} (e : ∀ᶠ u in 𝓝 1, χ u = algebraicIdeleCharacter 𝔰.X w' u) (x) : (fun y => χ (cl S x y)) * h ∈ alg 𝔰 S 𝒱 (w' + w) := by
  have sm : IsLocallyConstant fun u => χ u / algebraicIdeleCharacter 𝔰.X w' u := (IsLocallyConstant.iff_eventually_eq _).2 fun u => by
    rw [← map_mul_left_nhds_one u, eventually_map]
    exact e.mono fun z e => by rw [map_mul, map_mul, e, Units.val_mul, mul_div_mul_right _ _ (Units.ne_zero _)]
  convert mul_mem_locs_of_locally_constant lev.1 (smooth_cl lev.1 sm x) (mul_mem_of (φ := fun y => (algebraicIdeleCharacter 𝔰.X w' (cl S x y)).val) (𝒜' := auxiliaryInstance 𝔰 𝒱 (w' + w)) ?_ m) using 1
  · ext y; simp only [Pi.mul_apply, ← mul_assoc, div_mul_cancel₀ _ (Units.ne_zero _)]
  rintro _ ⟨C, rfl⟩
  refine ⟨_, ⟨C, rfl⟩, fun y hy => ?_⟩
  obtain ⟨g, r⟩ := exists_rel lev.1 hy
  simp only [Pi.mul_apply, wildPlacesProduct_eq_prod 𝔰 lev.2 r, mc_add, Finset.prod_mul_distrib]
  rw [cl, map_div, detOn_eq r, algCharacter_part_compl 𝔰 lev.2, algCharacter_part 𝔰 lev.2, one_div, ← map_inv, ArtinSoluble.L.Op.Cl.algebraicIdeleCharacter_eq_prod, Units.coe_prod]
  simp only [map_inv, GeneralLinearGroup.map_det]; rfl

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem eventually_central : ∀ᶠ z : (Af K)ˣ in 𝓝 1, ∀ y, algebraicIdeleCharacter 𝔰.X (fun σ => ArtinSoluble.L.Op.ThetaComparison.deg 𝒱 (w σ)) z * h (z.val • y) = h y := by
  induction m using Submodule.span_induction with
  | zero => exact .of_forall fun _ _ => mul_zero _
  | add _ _ _ _ a b => filter_upwards [a, b] with z a b y; simp only [Pi.add_apply, mul_add, a, b]
  | smul c _ _ a => filter_upwards [a] with z a y; simp only [Pi.smul_apply, mul_smul_comm, a]
  | mem _ m =>
    obtain ⟨U, t, _, ⟨C, rfl⟩, rfl⟩ := m
    filter_upwards [eventually_stable (G := (Af K)ˣ) t.1 t.2] with z st y
    have st : z.val • y ∈ U ↔ y ∈ U := st y
    by_cases hy : y ∈ U
    swap; · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt st.1 hy), mul_zero]
    obtain ⟨g, r⟩ := exists_rel lev.1 (t.3 hy)
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem (st.2 hy), ← scalar_mul, wildPlacesProduct_eq_prod 𝔰 lev.2 r, wildPlacesProduct_eq_prod 𝔰 lev.2 (r.left _), ArtinSoluble.L.Op.Cl.algebraicIdeleCharacter_eq_prod, Units.coe_prod,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => by rw [map_mul, GeneralLinearGroup.map_scalar]; exact mc_scalar ..

end ArtinAllFields.EF.Op.EulerCycleRatio
