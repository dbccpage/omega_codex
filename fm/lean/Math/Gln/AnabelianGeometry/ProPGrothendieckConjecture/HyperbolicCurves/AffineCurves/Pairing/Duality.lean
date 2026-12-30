import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.DualityLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.LinearConstancy

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Module ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles
open scoped Matrix
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q}
  {g n : ℕ} {a b : Fin g → Q} {y : Fin (n + 1 + 1) → Q} (hE : CharactersCocyclesFromValues) (hp : p ≠ 2) (g1 : 1 ≤ g) (mk : IsSurfaceMarking p O a b y)
include hE hp g1 mk
theorem exists_character_ne_one_at_cusps : ∃ ψ : CharacterSpace₂ p O, ∀ k, ψ.1 (y k) ≠ 1 := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨ψ, e⟩ := ((hE p Q O (g + g + n) _ hp (by omega) mk.1).1 fun _ => 1 + p).1 fun _ => by
    rw [add_sub_cancel_left, NodalCurveReduction.norm_prime_padicComplex₁₃]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
  have s : ∀ k : Fin (n + 1), ψ.1 (y k.succ) = 1 + p := fun k => by
    simpa only [Function.comp, Fin.append_right] using congrFun e (Fin.natAdd (g + g) k)
  have r := (prod_cusp_values_eq_one_of_relation ψ.2.1.2.2.1 (fun u h v k => (ψ.2.1.2.2.2 u h v k).1) (isFreeProPOn_generator_mem mk.1) mk.2).2
  refine ⟨ψ, Fin.cases (fun h => ?_) fun k h => p0 (by simpa [s] using h)⟩
  simp only [Fin.prod_univ_succ (n := n + 1), h, s, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at r
  norm_cast at r
  exact (Fact.out : p.Prime).ne_zero (by simpa using r)
theorem cocycle_eqOn_of_symplectic_sums_eq {c l : Q → ℂ_[p]} (hc : NodalCurveWithGroup.IsCharacterCocyclePair O 1 c) (hl : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) (cy : c ∘ y = 0) (ly : l ∘ y = 0)
    (h : ∀ c', NodalCurveWithGroup.IsCharacterCocyclePair O 1 c' → c' ∘ y = 0 → ∑ i, (c (a i) * c' (b i) - c (b i) * c' (a i)) = ∑ i, (l (a i) * c' (b i) - l (b i) * c' (a i))) : Set.EqOn c l O := by
  have E := fun w => (hE p Q O (g + g + n) _ hp (by omega) mk.1).2.2.2.1 1 w duality_isCocycle_aux
  have k : ∀ α β : Fin g → ℂ_[p], ∑ i, (c (a i) * β i - c (b i) * α i) = ∑ i, (l (a i) * β i - l (b i) * α i) := fun α β => by
    obtain ⟨z, e, -⟩ := E (Fin.append (m := g + g) (n := n + 1) (Fin.append α β) 0)
    generalize ec (p := p) O _ _ _ = c' at z e
    have e1 : ∀ i, c' (a i) = α i := fun i => by simpa only [Function.comp, Fin.append_left] using congrFun e (.castAdd (n + 1) (.castAdd g i))
    have e2 : ∀ i, c' (b i) = β i := fun i => by simpa only [Function.comp, Fin.append_left, Fin.append_right] using congrFun e (.castAdd (n + 1) (.natAdd g i))
    have e3 : ∀ i : Fin (n + 1), c' (y i.succ) = 0 := fun i => by simpa only [Function.comp, Fin.append_right, Pi.zero_apply] using congrFun e (.natAdd (g + g) i)
    have m : ∀ u ∈ O, ∀ v ∈ O, c' (u * v) = c' u + c' v := fun u h v k => by simpa using (z.2.2.2 u h v k).2
    have r := (prod_cusp_values_eq_one_of_relation (f := fun u => Multiplicative.ofAdd (c' u)) (by simpa using m 1 O.one_mem 1 O.one_mem) (fun u h v k => congrArg _ (m u h v k)) (isFreeProPOn_generator_mem mk.1) mk.2).2
    simp only [Fin.prod_univ_succ (n := n + 1), e3, ofAdd_zero, Finset.prod_const_one, mul_one, ofAdd_eq_one] at r
    simpa only [e1, e2] using h c' z (funext (Fin.cases r e3))
  have e : c ∘ Fin.append (Fin.append a b) (y ∘ .succ) = l ∘ Fin.append (Fin.append a b) (y ∘ .succ) := by
    funext i
    refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) (fun i => ?_) i <;> simp only [Function.comp, Fin.append_left, Fin.append_right]
    · exact (congrFun cy _).trans (congrFun ly _).symm
    · simpa [Pi.single_apply] using k 0 (Pi.single i 1)
    · simpa [Pi.single_apply] using k (Pi.single i 1) 0
  exact (((E _).2.2.2 1 c hc rfl e).2).trans ((E _).2.2.2 1 l hl rfl rfl).2.symm
end
theorem exists_exponents_root_of_unity_add_eq {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) {m : ℕ} {z : ℂ_[p]} (h : z ^ p ^ m = 1) (o : z ≠ 1) : ∃ e : ℕ × ℕ, (e.1 < p ^ m ∧ z * (X.ζ m : ℂ_[p]) ^ e.1 = 1) ∧
    (e.2 < p ^ m ∧ z⁻¹ * (X.ζ m : ℂ_[p]) ^ e.2 = 1) ∧ e.1 + e.2 = p ^ m := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have r : IsPrimitiveRoot (X.ζ m : ℂ_[p]) (p ^ m) := (X.ep m).1.map_of_injective (f := algebraMap (Qb p) ℂ_[p]) (RingHom.injective _)
  obtain ⟨e, l, rfl⟩ := r.eq_pow_of_pow_eq_one h
  have : e ≠ 0 := by rintro rfl; exact o (pow_zero _)
  exact ⟨(p ^ m - e, e), ⟨by dsimp only; omega, by rw [← pow_add, Nat.add_sub_cancel' l.le, r.pow_eq_one]⟩, ⟨l, inv_mul_cancel₀ (pow_ne_zero _ (r.ne_zero (NeZero.ne _)))⟩, Nat.sub_add_cancel l.le⟩
theorem curveDuality_of (hP : CharactersCocyclesFromValues ∧ RingLawsAndGerms ∧ FX ∧ SmallGrowthVanishing ∧ FreeLineConnected ∧ TT ∧ SL ∧ RestrictionCompositionFormRules ∧ InfiniteZerosVanishing ∧ OrderOfZeroOfForms ∧ F1 ∧ F3 ∧ FZ ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) (ri : RowsStatement) (mk : MarkingStatement) (cw : KernelDimension) (is : IsotropyStatement₂) (nj : PairingInverse) : CurveDuality := by
  obtain ⟨hE, wa, -, -, cn, -⟩ := hP
  intro p _ X hp Q _ _ _ _ _ _ A tg na cs
  obtain ⟨N, hN⟩ := mk p X hp Q A tg na cs
  refine ⟨N, fun O le r x ch r1 fr => ?_⟩
  obtain ⟨g, n, a, b, y, g3, gn, n4, mc⟩ := hN O le r x ch r1 fr
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have nr : O.Normal := ⟨fun u h q => (ch (MulAut.conj q) (show Continuous fun u => q * u * q⁻¹ by fun_prop) u).2 h⟩
  obtain ⟨M, δ, hM⟩ := nj p Q O r x hp r1 fr g _ a b y mc.1
  obtain ⟨E1, -, -, E4, -, E6⟩ := hE p Q O r x hp r1 fr
  obtain ⟨I1, I2⟩ := is p X hp Q A O g _ a b y tg nr mc
  have R2 := (ri p X hp Q A O r x r1 fr).2.1
  obtain ⟨hy, -⟩ := prod_cusp_values_eq_one_of_relation (R := Unit) (f := fun _ => 1) rfl (fun _ _ _ _ => rfl) (isFreeProPOn_generator_mem mc.1.1) mc.1.2
  have b1 : ∀ ψ w, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → (A.bz ψ (ec O x ψ w) = 0 ↔ ∀ V, A.yv O x ψ V ⬝ᵥ w = 0) := fun ψ w z => by
    simp only [funext_iff, R2 ψ _ _ (E4 ψ w z).1, (E4 ψ w z).2.1, Pi.zero_apply]
  have b2 : ∀ ψ w, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → (w ∈ A.Fi O x ψ ↔ A.bz ψ (ec O x ψ w) = 0) := fun ψ w z => by
    refine ⟨fun h => (b1 ψ w z).2 fun V => ?_, fun h => Submodule.subset_span h⟩
    exact (Submodule.span_le (p := LinearMap.ker (dotProductBilin ℂ_[p] ℂ_[p] (A.yv O x ψ V)))).2 (fun w h => (b1 ψ w z).1 h V) h
  refine ⟨M, ?_, fun ψ h1 w hw => ?_⟩
  · have := (cn p Q O r x hp r1 fr).1
    let P : AnalyticFunctionAlgebra₂ p O := ∏ k, (⟨_, (wa p Q O r x hp r1 fr).1 (y k)⟩ - 1)
    have eP : ∀ ζ, P.1 ζ = ∏ k, (ζ.1 (y k) - 1) := fun ζ => by simp [P]
    refine ⟨(δ * P).1, (δ * P).2, fun h => mul_ne_zero ?_ ?_ (Subtype.ext h : δ * P = 0), fun ζ ⟨m, t⟩ h V => ?_⟩
    · obtain ⟨ψ, e⟩ := (E1 1).1 (by simp)
      rintro rfl
      exact zero_ne_one ((hM ψ).1 ((E4 1 0 duality_isCocycle_aux).2.2.2 ψ.1 0 ψ.2.1 e rfl).1)
    · obtain ⟨ψ, e⟩ := exists_character_ne_one_at_cusps hE hp (by omega) mc.1
      exact fun o => Finset.prod_ne_zero_iff.2 (fun k _ => sub_ne_zero.2 (e k)) ((eP ψ).symm.trans (by rw [o]; rfl))
    have h0 : δ.1 ζ ≠ 0 := left_ne_zero_of_mul h
    have h1 : ∀ k, ζ.1 (y k) ≠ 1 := fun k => sub_ne_zero.1 (Finset.prod_ne_zero_iff.1 (eP ζ ▸ right_ne_zero_of_mul h) k (Finset.mem_univ k))
    obtain ⟨ξ, eξ⟩ := exists_character_inv ζ
    have zξ : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1⁻¹ 0 := eξ ▸ ξ.2.1
    choose e e1 e2 e3 using fun k => exists_exponents_root_of_unity_add_eq X (t _ (hy k)) (h1 k)
    have c1 := cw p X hp Q A O r x r1 fr g _ a b y ζ m _ tg nr mc ⟨m, t⟩ ⟨_, hy 0, h1 0⟩ e1
    have c2 := cw p X hp Q A O r x r1 fr g _ a b y ξ m (fun k => (e k).2) tg nr mc ⟨m, fun u o => by simp [eξ, t u o]⟩ ⟨_, hy 0, by simp [eξ, h1]⟩ (eξ ▸ e2)
    rw [eξ] at c2
    refine mulVec_mem_of_orthogonal_of_finrank _ (ζ.1⁻¹ ∘ x - 1) _ (A.Fi O x ζ.1⁻¹) (Nat.le_of_mul_le_mul_left (le_of_eq ?_) (pow_pos (Fact.out : p.Prime).pos m)) (fun v o f w f' => ?_)
      fun w o => (b1 _ w zξ).1 ((b2 _ w zξ).1 o) V
    · rw [mul_add _ (finrank _ _), c1, c2, add_add_add_comm, ← Finset.sum_add_distrib, ← gn]
      simp only [e3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    obtain ⟨⟨u, he⟩, k, -⟩ := (hM ζ).2 v _ rfl o _ (E4 _ w zξ).1
    have := (k h1 u he).symm.trans (I1 ζ _ _ u ⟨m, t⟩ h1 he ((b2 _ _ ζ.2.1).1 f) ((b2 _ _ zξ).1 f'))
    rw [(E4 _ w zξ).2.1] at this
    exact (mul_eq_zero.1 this).resolve_left h0
  obtain ⟨zl, el, -⟩ := E4 1 w duality_isCocycle_aux
  obtain ⟨ly, lo⟩ := (I2 _ zl).1 ((b2 1 w duality_isCocycle_aux).1 hw)
  generalize ec O x 1 w = l at zl el ly lo
  choose α hα using fun i => E6 (a i) (by simpa only [Fin.append_left] using isFreeProPOn_generator_mem mc.1.1 (.castAdd (n + 1) (.castAdd g i)))
  choose β hβ using fun i => E6 (b i) (by simpa only [Fin.append_left, Fin.append_right] using isFreeProPOn_generator_mem mc.1.1 (.castAdd (n + 1) (.natAdd g i)))
  obtain ⟨v, hv⟩ : ∃ v : Fin (r + 1) → ℂ_[p], ∀ c', NodalCurveWithGroup.IsCharacterCocyclePair O 1 c' → v ⬝ᵥ (c' ∘ x) = ∑ i, (l (a i) * c' (b i) - l (b i) * c' (a i)) :=
    ⟨fun j => ∑ i, (l (a i) * zC p (β i j) - l (b i) * zC p (α i j)), fun c' z => by
      simp only [dotProduct, Finset.sum_mul, hα _ c' z, hβ _ c' z, Finset.mul_sum, ← Finset.sum_sub_distrib, Function.comp]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring⟩
  have k := fun c' (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 c') => ((hM ψ).2 v _ rfl (by
    rw [show ψ.1⁻¹ ∘ x - 1 = 0 from funext fun i => by simp [h1 _ (isFreeProPOn_generator_mem fr i)], dotProduct_zero]) c' (cocycle_congr_character z fun u o => by simp [h1 u o])).2.2 h1
  obtain ⟨zc, ec', -⟩ := E4 ψ.1 (M.map (·.1 ψ) *ᵥ v) ψ.2.1
  have q := cocycle_eqOn_of_symplectic_sums_eq hE hp (by omega) mc.1 (cocycle_congr_character zc fun u o => (h1 u o).symm) zl (k 0 duality_isCocycle_aux).1 ly fun c' z o => ((k c' z).2 o).trans (hv c' z)
  have s : v ∈ Submodule.span ℂ_[p] (Set.range (A.yv O x 1)) := mem_span_of_dotProduct_eq_zero _ fun w' o => by
    rw [← (E4 1 w' duality_isCocycle_aux).2.1, hv _ (E4 1 w' duality_isCocycle_aux).1]
    exact lo _ (E4 1 w' duality_isCocycle_aux).1 ((b1 1 w' duality_isCocycle_aux).2 o)
  have := Submodule.apply_mem_span_image_of_mem_span (M.map (·.1 ψ)).mulVecLin s
  rwa [← Set.range_comp, Matrix.mulVecLin_apply, ← ec', show _ ∘ x = w from el ▸ funext fun i => q (isFreeProPOn_generator_mem fr i)] at this
end ProPGrothendieck.HyperbolicCurves
