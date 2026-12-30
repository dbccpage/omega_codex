import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.UniversalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LongWordsKillCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.PolynomialFunctionOperators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.EchelonForm

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology
attribute [local instance 2000] tR
theorem exists_smul_mem_span_of_dotProduct {R I T : Type} [CommRing R] [IsDomain R] [Fintype I] (ω : T → I → R) {y} (h : ∀ x, (∀ ν, ω ν ⬝ᵥ x = 0) → y ⬝ᵥ x = 0) : ∃ f ≠ (0 : R), f • y ∈ Submodule.span R (Set.range ω) := by
  by_contra! o
  obtain ⟨x, a, b⟩ := dp o
  exact b ((dotProduct_comm _ _).trans (h x fun ν => (dotProduct_comm _ _).trans (a _ (Submodule.subset_span ⟨ν, rfl⟩))))
theorem l2_f {A R T I J : Type} [CommRing A] [CommRing R] [IsDomain R] [Fintype I] [Fintype J] [DecidableEq J] (φ : A →+* R) (i : Function.Injective φ) {S : Submodule A (I → A)} {ω : T → I → A} (e : ∀ x, x ∈ S ↔ ∀ ν, ω ν ⬝ᵥ x = 0) {q : Matrix J I A} {L : Matrix I J A} {ϖ : A}
    (u : IsUnit (φ ϖ)) (q1 : ∀ x, x ∈ S ↔ q *ᵥ x = 0) (q2 : q * L = ϖ • 1) (q3 : ∀ b, ∃ f ≠ (0 : A), f • q b ∈ Submodule.span A (Set.range ω)) (x) : x ∈ Submodule.span R ((φ ∘ ·) '' (S : Set _)) ↔ ∀ ν, (φ ∘ ω ν) ⬝ᵥ x = 0 := by
  refine ⟨fun m ν => Submodule.span_le (p := LinearMap.ker (dotProductBilin R R (φ ∘ ω ν))).2 (by rintro _ ⟨y, m, rfl⟩; exact (φ.map_dotProduct _ _).symm.trans (by rw [(e y).1 m ν, map_zero])) m, fun o => ?_⟩
  have : q.map φ *ᵥ x = 0 := funext fun b => (q3 b).elim fun f w => (mul_eq_zero.1 (show φ f * (φ ∘ q b) ⬝ᵥ x = 0 from by
    have : ∀ y ∈ Submodule.span A (Set.range ω), (φ ∘ y) ⬝ᵥ x = 0 := fun y m => Submodule.span_induction (by rintro _ ⟨ν, rfl⟩; exact o ν) (by simp [dotProduct]) (fun y z _ _ a b => by simpa [dotProduct, add_mul, Finset.sum_add_distrib] using congrArg₂ (· + ·) a b)
      (fun c y _ a => by simpa [dotProduct, Finset.mul_sum, mul_assoc, -mul_eq_zero] using congrArg (φ c * ·) a) m
    simpa [dotProduct, Finset.mul_sum, mul_assoc, -mul_eq_zero] using this _ w.2)).resolve_left ((map_ne_zero_iff φ i).2 w.1)
  refine (Submodule.smul_mem_iff_of_isUnit _ u).1 (Set.mem_of_eq_of_mem (show _ = (ϖ • 1 - L * q).map φ *ᵥ x by
    rw [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, sub_mulVec, ← mulVec_mulVec, this, smul_one_eq_diagonal, diagonal_map (map_zero _), ← smul_one_eq_diagonal, smul_mulVec]; simp) ?_)
  have w : q * (ϖ • 1 - L * q) = 0 := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, q2]
  generalize ϖ • 1 - L * q = W at w
  rw [show W.map φ *ᵥ x = ∑ b, x b • φ ∘ (W *ᵥ Pi.single b 1) from funext fun a => by simp [mulVec, dotProduct, mul_comm, Pi.single_apply]]
  exact sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (q1 _).2 (by rw [mulVec_mulVec, w, zero_mulVec]), rfl⟩)
section
variable {k T : Type} [Field k] [CharZero k] [IsAlgClosed k] {α β : k} (a0 : α ≠ 0) {r : ℕ} {μ : Fin r → k} {S} (h : IsSaturatedStable α β μ S) (ω : T → Fin r → PolynomialPowerSeries k⟦X⟧) (e : ∀ x, x ∈ S ↔ ∀ ν, ω ν ⬝ᵥ x = 0)
include a0 h e
theorem l2_st : ∃ (t N : ℕ) (q : Matrix (Fin t) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (L : Matrix (Fin r) (Fin t) (PolynomialPowerSeries k⟦X⟧)), (q.map ev).map io = q ∧ (∀ x, x ∈ S ↔ q *ᵥ x = 0) ∧ q * L = (C (.C (X ^ N)) : PolynomialPowerSeries k⟦X⟧) • 1 ∧ (∀ ν, ∃ y, ω ν = y ᵥ* q) ∧ ∀ b, ∃ f ≠ (0 : PolynomialPowerSeries k⟦X⟧), f • q b ∈ Submodule.span (PolynomialPowerSeries k⟦X⟧) (Set.range ω) := by
  obtain ⟨s, t, N, ν, _, p, q, -, q1, -, p1, q2, q3, q4, -⟩ := st_of saturatedStableFree_holds k α β r a0 μ S h
  choose L hL using fun b => q3 ((C (.C (X ^ N)) : PolynomialPowerSeries k⟦X⟧) • Pi.single b 1) fun a => hasOrderAtLeast_C_X_pow_mul
  exact ⟨t, N, q, (of L)ᵀ, q1.io, SetLike.ext_iff.1 q2, Matrix.ext fun a b => (congrFun (hL b) a).trans (by simp [one_apply, Pi.single_apply]), fun ν => q4 _ (funext fun b => (e _).1 (p1.ge ⟨_, mulVec_single_one p b⟩) ν),
    fun b => exists_smul_mem_span_of_dotProduct ω fun x o => congrFun (q2.le ((e x).2 o)) b⟩
theorem mem_span_image_iff_dotProduct_eq_zero {R : Type} [CommRing R] [IsDomain R] (J : PolynomialPowerSeries k⟦X⟧ →+* R) (i : Function.Injective J) (u : IsUnit (J (C (.C X)))) (x) : x ∈ Submodule.span R ((J ∘ ·) '' (S : Set _)) ↔ ∀ ν, (J ∘ ω ν) ⬝ᵥ x = 0 := by
  obtain ⟨t, N, q, L, -, q1, q2, -, q3⟩ := l2_st a0 h ω e
  exact l2_f J i e (by simpa only [map_pow] using u.pow N) q1 q2 q3 x
end
section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {K G : Subgroup (MulAut Q)} (le : K ≤ HomologyTrivialStabilizer p G U)
include le
theorem l2_w (n : ℕ) : ∃ T : Set (U →₀ ℤ), ∀ (E c : U → PolynomialPowerSeries ℂ_[p]⟦X⟧), c ∈ WordKilledCocycles K E n ↔ c ∈ PlaneCocycles E ∧ ∀ ν : T, Finsupp.linearCombination ℤ c ν = 0 := by
  choose ν hν using fun l : List (U → U) => show ∀ y, ∃ ν : U →₀ ℤ, ∀ c : U → PolynomialPowerSeries ℂ_[p]⟦X⟧, l.foldr (fun k b => b ∘ k - b) c y = Finsupp.linearCombination ℤ c ν from l.rec (fun y => ⟨.single y 1, by simp⟩)
    fun k l ih y => (ih (k y)).elim fun a u => (ih y).elim fun b v => ⟨a - b, fun c => by rw [map_sub, ← u, ← v]; rfl⟩
  have h := fun k m => (preserves_and_fixes_forms_of_trivial_on_homology (le (x := k) m)).1
  exact ⟨{w | ∃ l y, l.length = n ∧ (∀ k' ∈ l, ∃ k ∈ K, ∀ y : U, (k' y : Q) = k y) ∧ ν l y = w}, fun E c => (mem_Fk_iff h).trans (and_congr_right' ((words_kill_iff_extendByZero_mem h n).symm.trans
    ⟨fun o ⟨_, l, y, a, b, e⟩ => e ▸ (hν l y c).symm.trans (congrFun (o l a b) y), fun o l a b => funext fun y => (hν l y c).trans (o ⟨_, l, y, a, b, rfl⟩)⟩))⟩
omit le [TopologicalSpace Q] in
theorem l2_l {R : Type} [CommRing R] {r : ℕ} (b : Fin r → U → R) (ν : U →₀ ℤ) (x) : Finsupp.linearCombination ℤ (Fintype.linearCombination R b x) ν = (fun i => Finsupp.linearCombination ℤ (b i) ν) ⬝ᵥ x := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Fintype.linearCombination_apply, dotProduct, Finset.sum_apply, Finset.smul_sum, Finset.sum_mul, Pi.smul_apply, smul_eq_mul, smul_mul_assoc, mul_comm (x _)]
  exact Finset.sum_comm
theorem l2_sd [IsTopologicalGroup Q] (H : AdK p G) (pw : ∀ k ∈ G, ∀ (φ : Q → ℂ_[p]) (m : ℕ), IsPolynomialAlongLayer φ → lg (k ^ m) φ = (m : ℂ_[p]) • lg k φ) (o : IsOpen (U : Set Q)) {θ d : MulAut Q →₀ ℂ_[p]} (m : ∀ k ∈ θ.support ∪ d.support, k ∈ G)
    (nm : ∃ G' ≤ G, G'.relIndex G ≠ 0 ∧ G' ≤ Subgroup.normalizer (K : Set _)) {α β E r μ B} {b : Fin r → U → PolynomialPowerSeries ℂ_[p]⟦X⟧} (q : ∀ c ∈ PlaneCocycles E, ∀ i n j, IsPolynomialAlongLayer (xt i n j c)) (s : Ba θ d α β E b μ B) {n} {T : Set (U →₀ ℤ)}
    (hT : ∀ E c : U → PolynomialPowerSeries ℂ_[p]⟦X⟧, c ∈ WordKilledCocycles K E n ↔ c ∈ PlaneCocycles E ∧ ∀ ν : T, Finsupp.linearCombination ℤ c ν = 0) : IsSaturatedStable α β μ ((WordKilledCocycles K E n).comap (Fintype.linearCombination _ b)) ∧
      ∀ x, x ∈ (WordKilledCocycles K E n).comap (Fintype.linearCombination _ b) ↔ ∀ ν : T, (fun i => Finsupp.linearCombination ℤ (b i) ν) ⬝ᵥ x = 0 := by
  obtain ⟨G', -, i, nm⟩ := nm
  have z : ∀ x, Fintype.linearCombination _ b x ∈ PlaneCocycles E := fun x => ((Fintype.range_linearCombination _ b).trans s.2.1).le ⟨x, rfl⟩
  have e := fun x => (hT E _).trans ((and_iff_right (z x)).trans (forall_congr' fun ν => by rw [l2_l]))
  have h := fun k m => (preserves_and_fixes_forms_of_trivial_on_homology (le (x := k) m)).1
  refine ⟨fun x => ⟨fun f f0 a => (e x).2 fun ν => by simpa [f0] using (e _).1 a ν, fun a => (mem_Fk_iff h).2 ⟨z _, fun i' n' j => ?_⟩⟩, e⟩
  replace a := ((mem_Fk_iff h).1 a).2
  obtain ⟨u, v⟩ := (ax_ad_eq_de H o m q s _ rfl).1 x i' n' j
  rw [map_sub, (xt_D0_and_xt_aw ..).1, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at v
  refine v ▸ sub_mem (add_mem (Submodule.smul_mem _ _ (a ..)) (Submodule.smul_mem _ _ (a ..))) (sum_mem fun k w => Submodule.smul_mem _ _ ?_)
  have g := m k (Finset.mem_union_left _ w)
  obtain ⟨l, l0, -, w⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero i g
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 l0.ne')).1 (pw k g _ l u ▸ log_mem_of_isClosed H w.2 u (isClosed_differenceFiltration n) fun t => sub_mem (normality_property (nm (pow_mem w.1 t)) (a ..)) (a ..))
end
theorem l2_i {A A' : Type} [CommRing A] [CommRing A'] {j : A →+* A'} (i : Function.Injective j) : Function.Injective (mp j) := PowerSeries.map_injective _ (Polynomial.map_injective j i)
theorem l2_x {p : ℕ} [Fact p.Prime] {Q I : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {x : Q → ℂ_[p]} {z : I → U} {χ} (u : IsUniversalCharacterBasis (p := p) z χ) (hx : IsZeroExtendedHom U x) (x0 : x ≠ 0) : ∃ i, ∀ t : U →* ℂ_[p], t (z i) • rescale (x (z i)) (exp ℂ_[p]) - 1 ≠ 0 := by
  obtain ⟨i, o⟩ := not_forall.1 fun o => x0 (funext fun y => (em _).elim (fun m => congrFun (congrArg Subtype.val (le_inj u (1 : U →* ℂ_[p]) (a₁ := ⟨_, Submodule.subset_span ⟨hx.1.comp continuous_subtype_val, fun a b => by simpa using hx.2.2 _ a.2 _ b.2⟩⟩) (a₂ := 0) (funext o))) ⟨y, m⟩) (hx.2.1 y))
  exact ⟨i, fun t e => o (show x (z i) = 0 by simpa [coeff_one, ((Group.isUnit _).map t).ne_zero] using (coeff_smul_rescale_exp _ _ 1).symm.trans (congrArg (coeff 1) (sub_eq_zero.1 e)))⟩
theorem l2_b {R U I : Type} [CommRing R] [Fintype I] {r : ℕ} {b : Fin r → U → R} {Z} (i : LinearIndependent R b) (s : Submodule.span R (Set.range b) = Z) {c : I → U → R} (m : ∀ e, c e ∈ Z) {z : I → U} {δ : R} (h : ∀ b ∈ Z, ∑ e, b (z e) • c e = δ • b) :
    ∃ M : Matrix (Fin r) I R, (∀ e, Fintype.linearCombination R b (Mᵀ e) = c e) ∧ M * (of fun e a => b a (z e)) = δ • 1 := by
  choose M hM using fun e => ((Fintype.range_linearCombination _ b).trans s).ge (m e)
  refine ⟨(of M)ᵀ, hM, transpose_injective (funext fun a => i.fintypeLinearCombination_injective ?_)⟩
  rw [show ((of M)ᵀ * of fun e a => b a (z e))ᵀ a = ∑ e, b a (z e) • M e from funext fun x => by simp [mul_apply, mul_comm], show (δ • (1 : Matrix (Fin r) (Fin r) R))ᵀ a = Pi.single a δ from funext fun x => by simp [one_apply, Pi.single_apply]]
  simp [hM, h _ (s.le (Submodule.subset_span ⟨a, rfl⟩))]
end ProPGrothendieck.SO.P
