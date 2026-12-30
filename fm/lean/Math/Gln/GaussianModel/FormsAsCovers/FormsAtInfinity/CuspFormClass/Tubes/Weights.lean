import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.CellLabels
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.PatchRadii
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.ComplexStructure
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.Main
import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.CuspWeights

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Infinity.True.Tubes

open Filter Topology NumberField Patch
open Grand (HasField Fld frank)
open Polar (toReal move complex intOver)
open Tests.Flat (Label std)
open Tests.Global (columns mark span frames intCastGL lattice_eq)
open Near.Copy (Unimodular push about)
open Matrix (of)
open scoped Matrix.Norms.Operator Classical

noncomputable section

variable {n k N : ℕ} [NeZero N] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] {P : Type} [Grand.Limit.Divisors P] {pr : P → Graph.Pair n}
  {K : Complexify n k} {o h : Unimodular n} {γ : Basis k} {x : Point k} {w : Label n → ℝ} {g : GL (Fin k) ℂ}

variable (K) in
def frameOf (o : Unimodular n) (g : GL (Fin k) ℂ) : Tests.Global.Frame n := (realBasis K g, o.1.1.2)

theorem norm_le_dist {a : Matrix (Fin n) (Fin n) ℝ} : ‖a - 1‖ ≤ n * dist (columns a) std := Tests.Global.norm_le dist_nonneg fun i j =>
  le_of_eq_of_le (by simp [columns, std, Real.dist_eq, Pi.single_apply, Matrix.one_apply]) ((dist_le_pi_dist _ _ i).trans (dist_le_pi_dist _ std j))

theorem spot_frameOf : Tests.Global.spot (span N (frameOf K o g)) = -(2 * Real.log ‖g.1.det‖) := by
  have : Matrix.toLin' (toReal K g.1) = K.e.symm ∘ₗ (Matrix.toLin' g.1).restrictScalars ℝ ∘ₗ K.e.symm.symm.toLinearMap :=
    LinearMap.ext fun v => K.e.eq_symm_apply.2 (Polar.e_toReal ..)
  rw [Tests.Global.spot_span, show (frameOf K o g).1.1 = toReal K g.1 from rfl, ← LinearMap.det_toLin', this, LinearMap.det_conj, LinearMap.det_restrictScalars]
  simp [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

theorem Planar.toReal_move (S : Planar K pr) (e : g.1 = of x.1) :
    toReal K (of (move (back K h) (complex γ.1) x).1) = (h.1.1.1⁻¹ * (realBasis K g * intCastGL ℝ (intBasis K γ))).1 := by
  rw [Exact.move_fst, mul_assoc, map_mul, map_mul, S.toReal_back, ← intGL_basis, ← e]; rfl

theorem Planar.push_eq (S : Planar K pr) (narrow : Near.Copy.Narrow w) (e : g.1 = of x.1) (j : Joins N K o h γ) (near : drift K (move (back K h) (complex γ.1) x) ≤ 5⁻¹) :
    push (mark N h.1) w (span N (frameOf K o g)) = w (label K (back K h) (complex γ.1) x.1) := by
  rw [drift, S.toReal_move e] at near
  rw [label_apply, S.toReal_move e, ← narrow.push_eq (h := mark N h.1) near]
  exact congrArg _ (lattice_eq.2 ⟨intBasis K γ, mul_inv_cancel_left .., Units.ext j.symm⟩)

variable (N) in
theorem Planar.eventually_push (S : Planar K pr) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {o h : Unimodular n} {w : Label n → ℝ} {g} {x : Point k}, (∀ y, w y ≠ 0 → n * dist y std ≤ ε) →
    frameOf K o g ∈ frames n → g.1 = of x.1 → push (mark N h.1) w (span N (frameOf K o g)) ≠ 0 →
      ∃ γ, Joins N K o h γ ∧ drift K (move (back K h) (complex γ.1) x) ≤ ε := by
  obtain ⟨r, pos, linear⟩ := Metric.eventually_nhds_iff.1 (Near.Copy.eventually_linear n N)
  filter_upwards [Ioo_mem_nhdsGT pos] with ε small o h w g x supp mem e ne
  obtain ⟨G, same, ne⟩ := Near.Copy.push_ne ne
  have near : ‖G.1 - 1‖ ≤ ε := norm_le_dist.trans (supp _ ne)
  obtain ⟨δ, (a : h.1.1.1 * G = realBasis K g * _), b⟩ := lattice_eq.1 same.symm
  obtain ⟨i, hi, rot⟩ := S.rot
  have comm : Commute K.J ((realBasis K g)⁻¹ * (h.1.1.1 * G)).1 := Near.Copy.commute_frame K hi rot
    (mul_mem (inv_mem mem) (mul_mem h.1.2 (linear ((dist_eq_norm ..).trans_lt (near.trans_lt small.2)) G rfl _ h.1.2 _ mem same)))
  rw [a, inv_mul_cancel_left] at comm
  have comm : Commute δ.1 K.rot := .of_map (f := (Int.castRingHom ℝ).mapMatrix) (Matrix.map_injective Int.cast_injective) comm.symm
  obtain ⟨⟨γ, p⟩, γ', q⟩ := And.intro (Polar.exists_of_commute K comm) (Polar.exists_of_commute K comm.units_inv_left)
  obtain ⟨γ, rfl⟩ : IsUnit γ := .of_mul_eq_one γ' (Matrix.ext_iff_mulVec.2 (K.f.surjective.forall.2 fun v => by rw [← Polar.f_toInt, map_mul, ← p, ← q, δ.mul_inv]; simp))
  obtain rfl : δ = intBasis K γ := Units.ext p
  exact ⟨γ, (congrArg Units.val b).symm, by rwa [drift, S.toReal_move e, ← a, inv_mul_cancel_left]⟩

open Tests.Cusp RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum in
theorem Matches.exists_orbit {K : Complexify n (frank n)} {ι φ μ} (m : Matches K ι) (tame : IsTame N φ)
    (orbits : ∀ x, ∃ f, Capelli.IsOrbit ι φ x f ∧ Capelli.HasCharacter μ f)
    (decays : ∀ D ∈ Capelli.envelope (frank n), ∃ ψ, Capelli.Takes ι D φ ψ ∧ Grand.Cusp.Decays ψ) (o : Unimodular n) :
    ∃ f, (∃ x, compArch x = 1 ∧ Capelli.IsOrbit ι φ x f) ∧ Exact.Cuspidal N μ f ∧ ∀ g, frameOf K o g ∈ frames n ∧ value N φ (span N (frameOf K o g)) = f.on g := by
  have := m.complex
  have : NeZero (frank n) := ⟨(Grand.fieldRank_pos n).ne'⟩
  obtain ⟨a, e⟩ := mem_frames.1 (show (1, o.1.1.2) ∈ frames n by convert mul_mem (inv_mem (Near.Copy.real_mem o.1.2)) o.1.2 using 1; ext1 <;> simp)
  obtain ⟨⟨f, orbit, char⟩, ⟨j, gauss⟩, l, inj, real⟩ := And.intro (orbits a⁻¹) (And.intro m.gauss (exists_real n))
  have fin : compArch a⁻¹ = 1 := by
    rw [map_inv, inv_eq_one, ← map_one compArch]; exact Units.ext (inj (by rw [← real, ← real, e, realGL_adelic, map_one, map_one]))
  have frame g : Tests.Cusp.rep n (archGL (ι g) * a) = Tests.Global.adelic (frameOf K o g) := by rw [map_mul, m.rep, e, ← map_mul]; simp [frameOf]
  have eq g : value N φ (span N (frameOf K o g)) = f.on g := by
    rw [← lattice_frame (frame g), value_lattice tame.left tame.level, orbit, mul_inv_rev, map_inv, map_inv]
  refine ⟨f, ⟨_, fin, orbit⟩, ⟨char, fun γ ⟨A, mem⟩ g => ?_, fun b => (Newton.isModerate_height m.entry (frank n * b)).imp fun _ h =>
    ⟨_, h a⁻¹, fun g => pow_pos (inv_pos.2 (zero_lt_one.trans_le (Newton.one_le_heightOn ι _ g))) _, Newton.boundedBy_height decays orbit _,
      Thom.reduces_height m.entry j gauss (NeZero.ne N) fin b⟩⟩, fun g => ⟨mem_frames.2 ⟨_, frame g⟩, eq g⟩⟩
  by_cases h : (of g).det = 0
  · rw [f.eq_zero h, f.eq_zero (g := Newton.times g _) ((Newton.detAt_right γ (g, 0)).trans h)]
  let G := Matrix.GeneralLinearGroup.mkOfDetNeZero _ h
  have unit : IsUnit (1 + N • A) := (Matrix.isUnit_iff_isUnit_det _).2 (by rw [Polar.det_complex.1 (mem ▸ γ.2)]; exact isUnit_one)
  refine (eq (G * γ)).symm.trans (.trans (congrArg _ (lattice_eq.2 ⟨intBasis K unit.unit, Units.ext ?_, Units.ext ?_⟩).symm) (eq G))
  · rw [Units.val_mul, intGL_basis, unit.unit_spec, ← mem]; exact map_mul (toReal K) G.1 γ.1
  change _ = _ * intOver K (ZMod N) (1 + N • A)
  rw [map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_self, zero_smul, add_zero, map_one, mul_one]; rfl

end

end FormsAsCovers.Infinity.True.Tubes
