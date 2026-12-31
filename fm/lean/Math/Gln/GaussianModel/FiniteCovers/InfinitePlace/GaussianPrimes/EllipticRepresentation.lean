import Gln.GaussianModel.FiniteCovers.AmbientClosure
import Gln.GaussianModel.FiniteCovers.InfinitePlace.GaussianPrimes.TateEllipticMotive
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.FieldOfMotives
import Gln.GaussianModel.Foundations.SlidingFunctions.Assembly.CommonExtension

noncomputable section
namespace FiniteCoverTheory.Stage
open GaussianFoundations Set Function Filter Topology MeasureTheory
open GaussianFoundations.Integers (placesOver)
open GaussianFoundations.Motives (GalQ Qbar)
open GaussianFoundations.SlidingFunctions (Motive IsFrobAt normOf)
open QuaternionForms (frobTrace)
open LemniscatePointCount (exists_motive hasse root_iff)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Stage L Z)

theorem exists_weight_one {ℓ} [Fact ℓ.Prime] {V : SlidingFunctions.System ⊥ ℓ} {ι} (U : Motive V ι) {a : ℕ → ℂ} (small : ∃ᶠ q : ℕ in atTop, q.Prime ∧ ‖a q‖ < q - 1)
    (rel : ∀ᶠ 𝔮 in cofinite, ∀ σ, IsFrobAt 𝔮 σ → (∀ z ∈ (U.ρ σ).charpoly.roots, z ^ 2 - a (normOf 𝔮) * z + normOf 𝔮 = 0) ∧ (U.d = 2 → (U.ρ σ).trace = a (normOf 𝔮))) :
    ∃ π : Z →ₜ* Matrix.unitaryGroup (Fin U.d) ℂ, (∀ t, π (Z.real t) = 1) ∧ ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver S.Θ.primes p,
      (∀ z ∈ (π (S.E.θ (p, v))).1.charpoly.roots, z + z⁻¹ = a p / √p) ∧ (U.d = 2 → (π (S.E.θ (p, v))).1.charpoly.roots.sum = a p / √p) := by
  have := S.ground.large
  have T := S.ground.mainTheorems
  obtain ⟨_, M, k⟩ := T.extensions
  obtain ⟨w, π, R⟩ := ((k Z S.E.toCover (S.absolute.le M.isGaloisExt)).2 S.E rfl).one U
  have big : ∀ᶠ p in atTop, ∀ 𝔮 σ, normOf 𝔮 = p → IsFrobAt 𝔮 σ → ∀ z ∈ (U.ρ σ).charpoly.roots, z * (a p - z) = p ∧ ‖z‖ = (p : ℝ) ^ (w / 2 : ℝ) :=
    (Nat.cofinite_eq_atTop ▸ (Finite.image normOf (rel.and (Fourth.basics.good ⊥ ℓ V).2.1)).eventually_cofinite_notMem).mono fun p n 𝔮 σ e f z m => by
      obtain ⟨r, g⟩ := by_contra fun k => n ⟨𝔮, k, e⟩
      exact e ▸ ⟨by linear_combination -(r σ f).1 z m, R.weight 𝔮 σ g f z m⟩
  have all (σ : GalQ) : σ ∈ (⊥ : IntermediateField ℚ Qbar).fixingSubgroup := by simp
  obtain rfl : w = 1 := by
    obtain ⟨p, ⟨hp, l⟩, big⟩ := (small.and_eventually big).exists
    obtain ⟨𝔮, e, f⟩ := SlidingFunctions.Systems.exists_degree_one hp (Motives.exists_isFrobenius hp).choose_spec (all _)
    obtain ⟨z, m⟩ := (Multiset.card_pos_iff_exists_mem (s := (U.ρ ⟨(Motives.exists_isFrobenius hp).choose, all _⟩).charpoly.roots)).1
      (by simpa [IsAlgClosed.card_roots_eq_natDegree] using U.irreducible.1)
    obtain ⟨x, y⟩ := big 𝔮 _ e f z m
    replace x : ‖z‖ * ‖a p - z‖ = p := by simpa using congrArg norm x
    have one : (1 : ℝ) < p := mod_cast hp.one_lt
    have near := abs_lt.1 (((abs_norm_sub_norm_le z (z - a p)).trans_eq (by simp)).trans_lt l)
    rw [norm_sub_rev] at near
    have lo := (Real.rpow_lt_rpow_left_iff (y := 0) (z := w / 2) one).1 (by rw [← y, Real.rpow_zero]; nlinarith [norm_nonneg (a p - z)])
    have hi := (Real.rpow_lt_rpow_left_iff (y := w / 2) (z := 1) one).1 (by rw [← y, Real.rpow_one]; nlinarith [norm_nonneg (a p - z)])
    exact le_antisymm (Int.le_of_lt_add_one (by rify; linarith)) (show 0 < w by rify; linarith)
  let c : Z →ₜ* S.E.above ⊥ := ⟨Z.phase.codRestrict _ fun z => ⟨Z.pos_phase z, all _⟩, Z.continuous_phase.subtype_mk _⟩
  refine ⟨π.comp c, fun t => (congrArg π (Subtype.ext (show Z.phase _ = 1 by simp [Z.phase_apply, ← Z.real_add]))).trans (map_one π), ?_⟩
  filter_upwards [(T.ideals S.E ⊥).place, (T.ideals S.E ⊥).roots R, Nat.Primes.coe_nat_injective.tendsto_cofinite (Nat.cofinite_eq_atTop ▸ big),
    Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Finite.image normOf rel).eventually_cofinite_notMem] with p place roots big far
  filter_upwards [place, roots] with v ⟨𝔮, g, s⟩ roots
  obtain ⟨n, least, norm, eq, σ, f, -⟩ := id s
  obtain rfl : n = 1 := le_antisymm (least.2 ⟨one_pos, all _⟩) least.1.1
  rw [pow_one] at norm eq
  obtain rfl : g = c (S.E.θ (p, v)) := Subtype.ext eq
  rw [show (π.comp c _).1.charpoly.roots = _ from roots 𝔮 _ σ s f, Multiset.forall_mem_map_iff, norm]
  refine ⟨fun z m => ?_, fun two => ?_⟩; swap
  · rw [Multiset.sum_map_div, Multiset.map_id', ← Matrix.trace_eq_sum_roots_charpoly, ((not_not.1 fun k => far ⟨𝔮, k, norm⟩) σ f).2 two, norm, Int.cast_one, ← Real.sqrt_eq_rpow]
  have e := (big 𝔮 σ norm f z m).1
  have sq : (√p : ℂ) ^ 2 = p := mod_cast Real.sq_sqrt p.1.cast_nonneg
  have : (p : ℂ) ≠ 0 := mod_cast p.2.ne_zero
  rw [Int.cast_one, ← Real.sqrt_eq_rpow]
  generalize (√p : ℂ) = r at sq; generalize (p : ℂ) = q at e sq this; clear * - e sq this; grind

theorem exists_elliptic {W : WeierstrassCurve ℤ} (n : W.Δ ≠ 0) : ∃ π : Z →ₜ* Matrix.unitaryGroup (Fin 2) ℂ, (∀ t, π (Z.real t) = 1) ∧
    ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver S.Θ.primes p, (π (S.T.θ (p, v))).1.det = 1 ∧ (π (S.T.θ (p, v))).1.trace = frobTrace W p / √p := by
  obtain ⟨V, ι, U, le, rel⟩ := exists_motive n
  have k := S.exists_weight_one U (a := (frobTrace W ·)) (((frequently_atTop.2 Nat.exists_infinite_primes).and_eventually (hasse n)).mono fun p ⟨hp, l⟩ =>
    ⟨hp, by simpa using (Int.cast_lt (R := ℝ)).2 (l hp).2⟩) rel
  have pos := U.irreducible.1
  generalize U.d = d at le pos k
  obtain ⟨π, real, f⟩ := k
  obtain ⟨r, e⟩ : ∃ r : Matrix.unitaryGroup (Fin d) ℂ →ₜ* Matrix.unitaryGroup (Fin 2) ℂ, ∀ g t,
      (∀ z ∈ g.1.charpoly.roots, z + z⁻¹ = t) ∧ (d = 2 → g.1.charpoly.roots.sum = t) → (r g).1.det = 1 ∧ (r g).1.trace = t := by
    clear f real π
    interval_cases d
    ·
      have one (g : Matrix.unitaryGroup (Fin 1) ℂ) : g.1 0 0 * starRingEnd ℂ (g.1 0 0) = 1 := by simpa using (Matrix.det_of_mem_unitary g.2).2
      have c := (continuous_subtype_val (p := (· ∈ Matrix.unitaryGroup (Fin 1) ℂ))).matrix_elem 0 0
      refine ⟨⟨.mk' (fun g => ⟨.diagonal ![g.1 0 0, star (g.1 0 0)], Matrix.mem_unitaryGroup_iff.2 ?_⟩) fun _ _ => Subtype.ext ?_,
        .subtype_mk (.matrix_diagonal (c.matrixVecCons (c.star.matrixVecCons continuous_const))) _⟩, fun g t e => ?_⟩
      · simp [Matrix.star_eq_conjTranspose, funext_iff, one, mul_comm (starRingEnd ℂ _)]
      · simp [Matrix.mul_apply (M := (_ : Matrix (Fin 1) (Fin 1) ℂ))]
      · change (Matrix.diagonal _).det = 1 ∧ (Matrix.diagonal _).trace = t
        simpa [one, inv_eq_of_mul_eq_one_right (one g)] using e.1 (g.1 0 0) (by simp [Matrix.charpoly])
    refine ⟨.id _, fun g t e => ?_⟩
    obtain ⟨z, m⟩ := (Multiset.card_pos_iff_exists_mem (s := g.1.charpoly.roots)).1 (by simp [IsAlgClosed.card_roots_eq_natDegree])
    have tr := g.1.trace_eq_sum_roots_charpoly.trans (e.2 rfl)
    exact ⟨(root_iff g m).1 (tr ▸ e.1 z m), tr⟩
  exact ⟨r.comp π, by simp [real], f.mono fun _ h => h.mono fun _ => e _ _⟩

end FiniteCoverTheory.Stage
