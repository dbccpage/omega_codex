import Gln.GaussianModel.FormsAsCovers.Boundary.FinitePlaceVanishing.DualBasis
import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.RapidWeights

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.FinitePlaceVanishing
open Grand Grand.𝔸 Set Filter Topology NumberField FormsAsCovers.Tests.Global
open FormsAsCovers.Tube hiding fibre
open FormsAsCovers.Tests.Cusp (rep rep_eq_adelic lattice_frame lattice_global)
open RamanujanBound.Cusp (GA global)
open scoped Matrix Matrix.Norms.Operator
variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {x y : frames n} {g : GA (frank n) (Fld n)}

def toGroup (y : frames n) : GA (frank n) (Fld n) := (resEquiv n).symm ⟨Frame.toGL y.1, y.2⟩

theorem res_toGroup (y : frames n) : resGL n (toGroup y) = Frame.toGL y.1 := by simp [toGroup]

theorem rep_toGroup (y : frames n) : rep n (toGroup y) = adelic y.1 := rep_eq_adelic.2 (res_toGroup y)

variable (n) in
theorem exists_cobasis : ∃ β, ∀ (y : frames n) i, adelicCoordinates n ((global β * (toGroup y)⁻¹).1 i) = dual y.1 i := by
  have (i : Fin (frank n)) : ∃ b : Fin (frank n) → Fld n, adelicCoordinates n (fun k => algebraMap (Fld n) _ (b k)) = dual 1 i := by
    refine ⟨(restrictionCoordinates n).symm ((twistIn n ℚ).1 *ᵥ (Tube.coords n).mat⁻¹.1ᵀ *ᵥ fun k => cov n i k), ?_⟩
    rw [adelicCoordinates_rat, LinearEquiv.apply_symm_apply, ← rationalGL_mulVec, ← twist_eq, dual, turn, mul_inv_rev, inv_inv, twist_inv, map_one, mul_one, Units.val_mul,
      ← Matrix.mulVec_mulVec, diag_eq]
    exact congrArg _ (funext fun k => (algebraMap ℚ 𝔸).map_mulVec ..)
  choose b e using this
  obtain ⟨β, eq⟩ : IsUnit (Matrix.of b) := Matrix.linearIndependent_rows_iff_isUnit.1 <| (LinearIndependent.iff_fractionRing (𝓞 (Fld n)) _).1 <|
    Fintype.linearIndependent_iff.2 fun a (z : ∑ i, a i • b i = 0) => by
      have : ∑ i, multIn n 𝔸 (a i) *ᵥ dual 1 i = 0 := by
        simp only [← e, multIn_adelicCoordinates, ← map_sum, EmbeddingLike.map_eq_zero_iff]
        exact funext fun k => by simpa [Algebra.smul_def] using congrArg (fun v => algebraMap (Fld n) (GaussianFoundations.Ideles.Adele (Fld n)) (v k)) z
      replace := congrArg (fun v => real ((turn (n := n) 1).1 *ᵥ v)) this
      simp only [Matrix.mulVec_sum, turn_mult (one_mem _), ← map_sum, Finset.univ_sum_single] at this
      exact congrFun (show a = 0 by simpa using this)
  refine ⟨β, fun y i => ?_⟩
  obtain ⟨t, tr⟩ := (Matrix.isUnit_transpose _).2 (toGroup y)⁻¹.isUnit
  have k : (turn y.1)⁻¹ = resGL n t * (turn 1)⁻¹ := by
    rw [restrictScalarsGL_dual tr, res_toGroup, inverseTransposeOverField_eq]
    simp only [Frame.toGL, turn, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv, map_one, mul_inv_rev, inv_inv]
    nth_rw 1 [twist_inv]; group
  rw [dual, k, Units.val_mul (resGL n t), ← Matrix.mulVec_mulVec, ← dual, ← e, restrictScalarsGL_adelicCoordinates, tr, Matrix.mulVec_transpose, show b i = β.1 i by rw [eq]; rfl]; rfl

def coframe (y : frames n) : GA (frank n) (Fld n) := global (exists_cobasis n).choose * (toGroup y)⁻¹

theorem acoord_coframe (y : frames n) (i) : adelicCoordinates n ((coframe y).1 i) = dual y.1 i := (exists_cobasis n).choose_spec y i

theorem continuous_toGL : Continuous (Frame.toGL (n := n)) := (continuous_const.mul continuous_adelic).mul continuous_const

theorem continuous_coframe : Continuous (coframe (n := n)) :=
  continuous_const.mul ((resEquiv n).symm.continuous.comp ((continuous_toGL.comp continuous_subtype_val).subtype_mk _)).inv

theorem coframe_injective : Function.Injective (coframe (n := n)) := fun x y e => Subtype.ext <| Tests.Cusp.adelic_injective <| by
  rw [← rep_toGroup, ← rep_toGroup, inv_injective (mul_left_cancel e)]

theorem isCompact_frames {K : Set (GL (Fin n) ℝ)} (k : IsCompact K) : IsCompact {y : frames n | y.1.1 ∈ K} := by
  have : IsClosed (linearGL n : Set (GL (Fin n) 𝔸)) := by
    convert isClosed_iInter fun a => isClosed_eq (continuous_mul_const (multGL n a)) (continuous_const_mul (multGL n a))
    ext; simp [mem_linearGL, commute_iff_eq, eq_comm]
  simpa [prod_univ] using! (this.preimage continuous_toGL).isClosedEmbedding_subtypeVal.isCompact_preimage (k.prod isCompact_univ)

theorem eventually_linear : ∀ᶠ a : GL (Fin n) ℝ in 𝓝 1, ∀ y ∈ frames n, ∀ γ, a = y.1 * intCastGL ℝ γ → (a, 1) ∈ frames n := by
  let T (a : 𝓞 (Fld n)) := toInt (Tube.coords n).vec (a • 1)
  let ρ := (Int.castRingHom ℝ).mapMatrix (m := Fin n)
  have near (a i j) : ∀ᶠ g : GL (Fin n) ℝ in 𝓝 1, |(g⁻¹.1 * ρ (T a) * g.1) i j - T a i j| < 1 :=
    ((((Units.continuous_coe_inv.mul continuous_const).mul Units.continuous_val).matrix_elem i j).sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const (by simp [ρ])
  filter_upwards [eventually_all.2 fun k => eventually_all.2 fun i => eventually_all.2 (near ((Tube.coords n).basis k) i)] with g near y m γ e
  have basis (k) : Commute g.1 (ρ (T ((Tube.coords n).basis k))) := by
    replace near := near k
    obtain ⟨b, o⟩ : IsUnit ((Tube.coords n).basis k : Fld n) := by simpa using (Tube.coords n).basis.ne_zero k
    generalize (Tube.coords n).basis k = a at near o
    have c := ((Commute.map (mem_linearGL.1 (show reframe (adelic y) ∈ linearGL n from m) b) reframe.symm).units_val).map (RingHom.fst ℝ 𝔸f).mapMatrix
    rw [reframe.symm_apply_apply, isInt_mult o] at c
    replace c : Commute y.1.1 (ρ (T a)) := by first | exact c | exact c.symm
    have int : g⁻¹.1 * ρ (T a) * g.1 = ρ (γ⁻¹.1 * T a * γ.1) := by
      simp only [e, mul_inv_rev, Units.val_mul, mul_assoc, ← c.left_comm, Units.inv_mul_cancel_left, map_mul]; rfl
    rw [int] at near
    rw [show γ⁻¹.1 * T a * γ.1 = T a from Matrix.ext fun i j => sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by
      have : |(((γ⁻¹.1 * T a * γ.1) i j : ℤ) : ℝ) - T a i j| < 1 := near i j
      exact mod_cast this)), mul_assoc, Units.inv_mul_eq_iff_eq_mul] at int
    exact int.symm
  refine reframe_mem (g := adelic (g, 1)) fun a => ?_
  have c : Commute g.1 (ρ (T a)) := by
    rw [← (Tube.coords n).basis.sum_repr a]
    simp only [T, Finset.sum_smul, smul_assoc, map_sum, map_zsmul]
    exact .sum_right _ _ _ fun k _ => (basis k).smul_right _
  have one : (RingHom.snd ℝ 𝔸f).mapMatrix (adelic (g, 1)).1 = 1 := map_one Zhat.subtype.mapMatrix
  have fst : (RingHom.fst ℝ 𝔸f).mapMatrix ((adelic (g, 1)).1 * (T a).map Int.cast) = (RingHom.fst ℝ 𝔸f).mapMatrix ((T a).map Int.cast * (adelic (g, 1)).1) := by
    rw [map_mul, map_mul]; exact c
  have snd : (RingHom.snd ℝ 𝔸f).mapMatrix ((adelic (g, 1)).1 * (T a).map Int.cast) = (RingHom.snd ℝ 𝔸f).mapMatrix ((T a).map Int.cast * (adelic (g, 1)).1) := by
    rw [map_mul, map_mul, one, one_mul, mul_one]
  exact Matrix.ext fun i j => Prod.ext (congrFun₂ fst i j) (congrFun₂ snd i j)

variable [NeZero N]

variable (N) in
def lat (g : GA (frank n) (Fld n)) : Lattices n N := Tests.Cusp.lattice N g⁻¹

theorem lat_global (γ) : lat N (global γ * g) = lat N g := by rw [lat, mul_inv_rev, ← map_inv, lattice_global, lat]

theorem lat_coframe : lat N (coframe y) = span N y.1 := by rw [coframe, lat_global, lat, inv_inv, lattice_frame (rep_toGroup y)]

theorem exists_coframe (e : lat N g = span N x.1) : ∃ γ, ∃ y : frames n, y.1.1 = x.1.1 ∧ coframe y = global γ * g := by
  obtain ⟨k, m, γ, eq⟩ := Tests.Cusp.exists_coset ((lattice_frame (rep_toGroup x)).trans e.symm)
  obtain ⟨z, f⟩ := Tests.Cusp.exists_frame (g := k) (Grand.Cusp.mem_unitsOff.2 fun v _ => RamanujanBound.Cusp.Spectrum.comp_mem m v)
  let y : frames n := ⟨z * x, mul_mem (Tests.Cusp.mem_frames.2 ⟨k, f⟩) x.2⟩
  refine ⟨(exists_cobasis n).choose * γ, y, mul_eq_right.2 (congrArg Prod.fst ((Tests.Cusp.mem_principal f).1 m)), ?_⟩
  rw [coframe, show toGroup y = k * toGroup x from Tests.Cusp.rep_injective (by rw [map_mul, f, rep_toGroup, rep_toGroup, ← map_mul]), map_mul, inv_eq_iff_eq_inv.1 eq]
  group

omit [NeZero N] in
theorem coframe_unique [NeZero n] {a : GL (Fin n) ℝ} {γ} (u : ‖(a * x.1.1).1 - 1‖ ≤ 5⁻¹) (v : ‖(a * y.1.1).1 - 1‖ ≤ 5⁻¹) (e : coframe y = global γ * coframe x) :
    γ = 1 := by
  obtain ⟨b, eq, -⟩ := span_eq.1 (show span 1 x.1 = span 1 y.1 by rw [← lat_coframe, ← lat_coframe, e, lat_global])
  obtain rfl : b = 1 := eq_of_near (g := a * x.1.1) (by rwa [mul_assoc, ← eq]) (by rwa [map_one, mul_one])
  have k := congrArg (fun g => realGL (rep n g)) e
  simp only [coframe, map_mul, map_inv, rep_toGroup, Tests.Cusp.realGL_adelic, eq, map_one, mul_one, right_eq_mul] at k
  have : Nontrivial (GaussianFoundations.Ideles.Adele (Fld n)) := (GaussianFoundations.Ideles.arch (K := Fld n)).domain_nontrivial
  have z : rep n (global γ) = 1 := by
    rw [Tests.Cusp.rep_global] at k ⊢
    generalize (Tube.coords n).mat⁻¹ * restrictScalarsRat₂ n γ * (Tube.coords n).mat = q at k
    rw [show q = 1 from Units.ext (Matrix.map_injective (Rat.cast_injective (α := ℝ)) ((congrArg Units.val k).trans (by simp))), map_one]
  exact Units.ext (Matrix.map_injective (algebraMap (Fld n) (GaussianFoundations.Ideles.Adele (Fld n))).injective
    (congrArg Units.val (Tests.Cusp.rep_injective (n := n) (a₂ := global 1) (by rw [z, map_one, map_one]))))

end FormsAsCovers.Boundary.FinitePlaceVanishing
