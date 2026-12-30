import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.OneSide.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SheetValues.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.WildIndex.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CharacterAndRepresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.ChangeOfCentre

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PowerSeries Topology
open scoped Pointwise
theorem nz_fg {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (p2 : p ≠ 2) (A : CurveWithCusps X) : ∃ (k : ℕ) (b : Fin k → X.Au → ℤ_[p]), (∀ i, V.IsResidueFree A (b i)) ∧ ∀ x, V.IsResidueFree A x → ∃ a : Fin k → ℤ_[p], ∑ i, a i • b i = x := by
  obtain ⟨⟨κ, c, -, sp⟩, -⟩ := smallTowerSecondLemma_holds p X p2 A
  let Z : Submodule ℤ_[p] (X.Au → ℤ_[p]) := ⟨⟨⟨{x | ∀ W ∈ A.C, A.Z0 W x}, fun a b W v s j q => by simp [a W v s j q, b W v s j q]⟩, fun _ _ _ _ _ => rfl⟩, fun _ _ a W v s j q => by simp [a W v s j q]⟩
  have := isNoetherian_span_of_finite ℤ_[p] (Set.finite_range c)
  obtain ⟨k, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (isNoetherian_submodule.1 this (Submodule.span ℤ_[p] (Set.range c) ⊓ Z) inf_le_left)
  have mem : ∀ x, V.IsResidueFree A x ↔ x ∈ Submodule.span ℤ_[p] (Set.range b) := fun x => by
    rw [hb]
    exact and_congr (sp x) Iff.rfl
  exact ⟨k, b, fun i => (mem _).2 (Submodule.subset_span ⟨i, rfl⟩), fun x h => (Submodule.mem_span_range_iff_exists_fun _).1 ((mem x).1 h)⟩
theorem nz_holds : SingleZeroCase := by
  intro p _ X p2 A e d B hy zo on nr wl jr
  have he : A.IsPadicClass p e := (t3_z p2 zo).1.2.2.1
  obtain ⟨k, b1, rb, sp1⟩ := nz_fg p2 A
  obtain ⟨⟨κ, b2, -, sp2⟩, -⟩ := smallTowerSecondLemma_holds p X p2 A
  have hb2 i := (sp2 _).2 (Submodule.subset_span ⟨i, rfl⟩)
  replace sp2 x h := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp2 x).1 h)
  let b : Fin (k + κ) → X.Au → ℤ_[p] := Fin.append b1 b2
  have bl : ∀ j, b (Fin.castAdd κ j) = b1 j := fun j => Fin.append_left _ _ _
  have br : ∀ j, b (Fin.natAdd k j) = b2 j := fun j => Fin.append_right _ _ _
  have hb : ∀ i, A.IsPadicClass p (b i) := Fin.addCases (fun i => (bl i).symm ▸ (rb i).1) fun i => (br i).symm ▸ hb2 i
  have sp : ∀ x, A.IsPadicClass p x → ∃ a : Fin (k + κ) → ℤ_[p], ∑ i, a i • b i = x := fun x h => by
    obtain ⟨a, rfl⟩ := sp2 x h
    exact ⟨Fin.append 0 a, by rw [Fin.sum_univ_add]; simp [bl, br]⟩
  obtain ⟨G, w, -, w0, w2, cG, -, az, -, rG⟩ := t3_sd p2 valuesAtPointsOverPoint_holds zo hb sp fun H q => jr H fun σ s f f' a a' _ _ r r' => q σ s f f' a a' r r'
  let G1 : Fin k → ℂ_[p]⟦X⟧ := fun j => G (Fin.castAdd κ j)
  have az1 : ∀ (a : Fin k → ℤ_[p]) x, HasValueAtPoint₂ A (∑ j, a j • b1 j) d x → x = w * ∑ j, zC p (a j) * coeff 0 (G1 j) := fun a x q => by
    have := az (Fin.append a 0) x (by rw [Fin.sum_univ_add]; simpa [bl, br] using q)
    rw [this, Fin.sum_univ_add]
    simp [G1]
  have rz {σ : padicAbsGaloisGroup p} {u v : ℂ_[p]} (v0 : v ≠ 0) (q : ∀ i, σ • coeff 0 (G1 i) * v = u * coeff 0 (G1 i)) :
      ∀ f f' x x', V.IsResidueFree A f → V.IsResidueFree A f' → HasValueAtPoint₂ A f d x → HasValueAtPoint₂ A f' d x' → σ • x * x' = x * σ • x' := fun f f' x x' hf hf' r r' => by
    obtain ⟨a, rfl⟩ := sp1 f hf
    obtain ⟨a', rfl⟩ := sp1 f' hf'
    have s (a : Fin k → ℤ_[p]) : σ • (∑ i, zC p (a i) * coeff 0 (G1 i)) * v = u * ∑ i, zC p (a i) * coeff 0 (G1 i) := by
      rw [padicAbsGalois_smul_def, map_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← padicAbsGalois_smul_def, padicComplex_galois_smul_mul₂, mul_assoc, q, show σ • zC p (a i) = zC p (a i) from padicAbsGalois_smul_algebraMap σ _]; ring
    rw [az1 a x r, az1 a' x' r', padicComplex_galois_smul_mul₂, padicComplex_galois_smul_mul₂]
    exact mul_right_cancel₀ v0 (by linear_combination σ • w * w * ((∑ i, zC p (a' i) * coeff 0 (G1 i)) * s a - (∑ i, zC p (a i) * coeff 0 (G1 i)) * s a'))
  obtain ⟨i1, g1⟩ : ∃ i, coeff 0 (G1 i) ≠ 0 := not_forall.1 fun q => by
    simpa using jr ⊤ fun σ _ => rz (u := 0) one_ne_zero fun i => by rw [q i, padicAbsGalois_smul_def]; simp
  have io1 : ∀ H : Subgroup (padicAbsGaloisGroup p), (∀ σ ∈ H, ∀ j, σ • (coeff 0 (G1 j) / coeff 0 (G1 i1)) = coeff 0 (G1 j) / coeff 0 (G1 i1)) → H.relIndex B = 0 := fun H q =>
    jr H fun σ s => rz (u := σ • coeff 0 (G1 i1)) g1 fun j => by
      have := q σ s j
      rw [padicAbsGalois_smul_def, map_div₀, div_eq_div_iff ((_root_.map_ne_zero _).2 g1) g1] at this
      exact this.trans (mul_comm _ _)
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (-p : ℂ_[p]) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  choose ϖ hϖ using fun m : ℕ => IsAlgClosed.exists_pow_nat_eq (2 * p ^ (m + 1) * π) two_pos
  have T : Tendsto (fun m => ϖ m / w) atTop (𝓝 0) := zero_div w ▸ (tendsto_zero_iff_norm_tendsto_zero.2 (by
    simpa [← hϖ, -norm_mul] using ((((tendsto_add_atTop_iff_nat 1).2 tendsto_prime_pow_zero).const_mul 2).mul_const π).norm.sqrt)).div_const w
  obtain ⟨M, hM⟩ := eventually_atTop.1 (((faithfulClassesNearZero_holds p X p2 A e d hy zo).and (t3_no ne_holds p2 X.ep X.ep (G := G1) (G' := 0) (fun j => cG _) (fun _ => zero_mem _)
    (MvPolynomial.isHomogeneous_X ℚ_[p] i1) (by simpa using g1) g1 wl io1 T T)).and (nz_ev he nr))
  refine eventually_atTop.2 ⟨M + 1, fun m' hm U e₁ d₁ N le eU q₁ z y sN => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, m' = m + 1 := ⟨m' - 1, by omega⟩
  obtain ⟨⟨f1, t⟩, cu⟩ := hM m (by omega)
  have ϖ0 : ϖ m ≠ 0 := fun q => by simpa [q, NeZero.ne p, show π ≠ 0 from fun z => by simp [z, Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt, NeZero.ne p] at hπ] using hϖ m
  obtain ⟨s, es⟩ := on (p ^ m)
  have sj : s ∈ A.J := by_contra fun u => pow_ne_zero m (NeZero.ne (p : ℤ_[p])) (es ▸ he.2.1 s u)
  obtain ⟨a1, x, ε, a, f, n⟩ := f1 U e₁ d₁ (ϖ m / w) π s sj le eU z y es hπ (by rw [← w2, ← hϖ, ← mul_pow, mul_div_cancel₀ _ w0])
  obtain ⟨φ, l, r⟩ := rG U e₁ d₁ (m + 1) (ϖ m) le z y q₁ ϖ0
  have rx : V.IsResidueFree U x := ⟨a.2.2.1, fun W c => by
    obtain ⟨t, tj, tv, nd⟩ := cu W (le.2 ▸ c)
    exact residue_zero_of_norm_kills p2 he le eU a.2.2.1 sj es f (le.2 ▸ c) tj tv nd⟩
  have ri : ∀ j, V.IsResidueFree U (Set.indicator U.J (b (Fin.castAdd κ j))) := fun j => ⟨hom_indicator_of_le (hb _) le, fun W c u uj uv => by
    rw [Set.indicator_of_mem uj, bl]
    exact (rb j).2 W (le.2 ▸ c) u (le.1.1 uj) uv⟩
  have nz {ρ : ℂ_[p]} (h : ρ ≠ 0) {f : ℕ → ℂ_[p]} (n : f ≠ 0) : C ρ * rescale ρ (mk f) ≠ 0 := fun q => n (funext fun i => by simpa [h] using congrArg (coeff i) q)
  have c0 := div_ne_zero (pow_ne_zero (m + 1) (NeZero.ne (p : ℂ_[p]))) ϖ0
  have ew := a1 _ _ a f
  by_contra no
  push_neg at no
  refine t _ π _ 0 N c0 hπ (isSumOfExpSquareSeries_C_mul ew (ϖ m / w)) (by simpa using isSumOfExpSquareSeries_C_mul ew 0) (nz (div_ne_zero ϖ0 w0) n) sN fun σ hσ => ⟨1, fun j ι => ?_⟩
  have h1 := no σ hσ j (Fin.cons x fun t => Set.indicator U.J (b (Fin.castAdd κ (ι t)))) (Fin.cons ε (φ ∘ fun t => Fin.castAdd κ (ι t))) (Fin.cases ⟨rx, a⟩ fun t => ⟨ri (ι t), l _⟩)
  rw [r ε j] at h1
  rw [mul_zero, map_zero]
  exact h1
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
