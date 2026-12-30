import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.BoundedDegreeCoordinates
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.FramesAndShears
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.MapsOfJetRows
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.SingleMatrix

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open JetModuleSystems.S MumfordTateTateForms.LG Rc JetModuleSystems.Vl MvPolynomial
open MumfordTateTateForms.AW (Fil FD)
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
theorem exists_fun_eventually_of_eventually_exists₃ {l : Filter ℕ} {P : ℕ → Type} [∀ j, Nonempty (P j)] {r : ∀ j, P j → Prop} (h : ∀ᶠ j in l, ∃ y, r j y) : ∃ f : ∀ j, P j, ∀ᶠ j in l, r j (f j) :=
  ⟨fun j => epsilon (r j), h.mono fun _ => epsilon_spec⟩
theorem scaling_complement_at_point {b : Base} {k G : ℕ → Type} [∀ j, Field (k j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b k G} {β : ExponentialSizeIndexSets b} {V : Type} [Fintype V] [DecidableEq V] {e : BoxSides b V}
    (s : ∀ j, V → k j) {θ : PM k V β β} (l : e.HasLittleODegrees θ) (p : S.AsymptoticMatrixCondition (ι := β) (κ := β) fun j => (θ j).map (aeval (s j))) :
    S.AsymptoticMatrixCondition (ι := β.mul e.ix) (κ := β.mul e.ix) fun j => truncatedMulMatrix _ _ (θ j) :=
  UltrafilterModuleSystem.quasiIso_mul_matrix (ν := one b) (ψ := fun j => pts fun _ => s j) l ((Lf.qi1 p (one b)).nr (.of_eq (.of_forall fun j => by ext; simp [atM, pts])))
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
namespace Cx
variable {c : Cx A Φ K l k δ Ax} {ι κ : ExponentialSizeIndexSets c.b} {e : BoxSides c.b c.V} {t t' : Mat c.cov.S ι ι} {m m' : ℕ → ℕ} {v : Win c.F}
theorem co_O (c : Cx A Φ K l k δ Ax) : ∃ N, ∀ (ι : ExponentialSizeIndexSets c.b) (e : BoxSides c.b c.V) (t : Mat c.cov.S ι ι) (m : ℕ → ℕ), (∀ u, Lil c.b (m · + 1) (e.e · u)) → (∀ᶠ j in c.UU, ∀ y x, t j y x ∈ c.CoverDegreeSubgroup j (m j)) →
    ∃ θ : c.ChartMatrixType ι ι, e.HasLittleODegrees θ ∧ ∀ᶠ j in c.UU, Co (c.Bd j ^ (N * m j) • t j) ((θ j).map c.mapIntegerCoefficients) := by
  obtain ⟨N, C, h⟩ := c.pow_mul_mem_boundedDegree_of_degreeFiltration
  refine ⟨N, fun ι e t m s a => ?_⟩
  obtain ⟨θ, b⟩ := exists_fun_eventually_of_eventually_exists₃ (r := fun j (θ : Matrix ((ι.mul c.β).ι j) ((ι.mul c.β).ι j) _) => (∀ y x, (θ y x).totalDegree ≤ C * m j) ∧ Co (c.Bd j ^ (N * m j) • t j) (θ.map c.mapIntegerCoefficients))
    (a.mono fun j a => by
      choose θ p q using fun y x => h j _ _ (a y x)
      exact ⟨fun y x => θ y.1 x.1 y.2 x.2, fun _ _ => p _ _ _ _, q⟩)
  refine ⟨θ, fun ε p => ?_, b.mono fun _ a => a.2⟩
  filter_upwards [b, eventually_all.2 fun u => (s u).eventually_le_const (show 0 < ε / (C + 1) by positivity)] with j b s y x u
  have := (div_le_div_iff₀ (Nat.cast_pos.2 (e.pos j u)) (by positivity)).1 (s u)
  refine (Nat.cast_le.2 ((degreeOf_le_totalDegree _ _).trans (b.1 y x))).trans (le_trans ?_ this)
  exact_mod_cast (by nlinarith : C * m j ≤ (m j + 1) * (C + 1))
theorem small_map_ringHom {R : ℕ → Type} [∀ j, CommRing (R j)] (ρ : ∀ j, 𝓞 K →+* R j) {θ : PM (fun _ => 𝓞 K) c.V κ ι} (s : e.HasLittleODegrees θ) :
    e.HasLittleODegrees (R := R) (ι := ι) (κ := κ) fun j => (θ j).map (MvPolynomial.map (ρ j)) := fun ε p => (s ε p).mono fun _ s y x i =>
  (Nat.cast_le.2 (degreeOf_le_iff.2 fun _ o => monomial_le_degreeOf i (support_map_subset _ _ o))).trans (s y x i)
theorem exists_rep_of_det_ne_zero (G : c.cov.Good e) (s : SmD e t) (d : ∀ᶠ j in c.UU, (t j).det ≠ 0) : ∃ θ, Rep e t θ := by
  obtain ⟨N, h⟩ := c.co_O
  obtain ⟨m, s, a⟩ := s
  obtain ⟨θ, s, h⟩ := h _ _ _ _ s a
  have := c.dom
  obtain ⟨Ψ, -, w⟩ := full_ex G (fun j => if (c.Bd j ^ (N * m j) • t j).det = 0 then 1 else (c.Bd j ^ (N * m j) • t j).det) fun j => by
    split_ifs with z; exacts [one_ne_zero, z]
  refine ⟨_, (co_val (Ψ := Ψ) G (small_map_ringHom _ s) h (UltrafilterModuleSystem.AsymptoticMatrixCondition.left (.refl _) (d.mono fun j d => ?_))).1⟩
  have u := w j
  rw [if_neg (by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (c.Bd_ne j))) d)] at u
  obtain ⟨φ, z⟩ := ((isUnit_one (M := Matrix (ι.ι j) (ι.ι j) K)).kronecker u).exists_left_inv
  rw [← via_smul, ← adjugate_mul, via_mul, ← Matrix.mul_assoc] at z
  exact ⟨_, z⟩
theorem co_inv (G : c.cov.Good e) {j} {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (c.cov.S j)} {θ θ' : Matrix _ _ (MvPolynomial c.V (𝓞 K))} {D}
    (h : Co t (θ.map c.mapIntegerCoefficients)) (h' : Co t' (θ'.map c.mapIntegerCoefficients)) (z : t * t' = c.yO j D • 1) : θ * θ' = D • 1 := by
  ext1 ⟨a, y⟩ ⟨i, x⟩
  refine map_injective _ (FaithfulSMul.algebraMap_injective _ K) (sub_eq_zero.1 (congrFun ((G.2 j).2.2.2.1
    (fun y => c.mapIntegerCoefficients ((θ * θ') (a, y) (i, x)) - c.mapIntegerCoefficients ((D • (1 : Matrix _ _ (MvPolynomial c.V (𝓞 K)))) (a, y) (i, x))) ?_) y))
  have : (t * t') a i * c.cov.fr j x = ∑ y, c.cov.y j (c.mapIntegerCoefficients ((θ * θ') (a, y) (i, x))) * c.cov.fr j y := by
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc, h' _ _ _, Finset.mul_sum, mul_left_comm (t a _), h _ _ _, sum_prod_type, map_sum, map_mul, map_apply]
    refine .trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm) (Finset.sum_comm.trans ?_)
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← this, z, sub_eq_zero]
  by_cases p : a = i <;> simp [one_apply, p, apply_ite c.mapIntegerCoefficients, apply_ite (c.cov.y j), yO]
theorem exists_representsInCoordinates_of_inverse (i : c.WindowInRange v) (G : c.cov.Good e) (s : SmD e t) (s' : SmD e t') (d : ∀ᶠ j in c.UU, t j * t' j = 1) : ∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) e 1 t θ := by
  obtain ⟨N, h⟩ := c.co_O
  obtain ⟨m, s, a⟩ := s
  obtain ⟨m', s', a'⟩ := s'
  obtain ⟨θ', -, h'⟩ := h _ _ _ _ s' a'
  obtain ⟨θ₁, s₁, h₁⟩ := h ι _ (fun _ => 1) _ s (.of_forall fun j y x => by
    rw [one_apply]; split_ifs; exacts [(c.degreeFiltration_filtration_and_mem_iff j).1.1 (Nat.zero_le _) (c.degreeFiltration_filtration_and_mem_iff j).1.2.1, zero_mem _])
  obtain ⟨θ, s, h⟩ := h _ _ _ _ s a
  obtain ⟨D, -, b⟩ := c.ex_D
  obtain ⟨x, o⟩ : ∃ x, eval x D ≠ 0 := not_forall.1 fun z => c.Bd_ne 0 (by rw [← b, MvPolynomial.funext (p := D) (q := 0) (by simpa using z), map_zero])
  obtain ⟨M, o⟩ := far_ne o
  have q : ∀ θ θ' : c.ChartMatrixType ι ι, e.HasLittleODegrees θ → (∀ᶠ j in c.UU, ∃ r : ℕ, θ j * θ' j = D ^ r • 1) → (NodeModuleSystem v).AsymptoticMatrixCondition (mo (ρq v) e θ) := fun θ θ' s h =>
    scaling_complement_at_point (fun j u => ρq v j (x u)) (small_map_ringHom _ s) (UltrafilterModuleSystem.AsymptoticMatrixCondition.left (.refl _) ((h.and (i.top.eventually_gt_atTop M)).mono fun j ⟨⟨r, h⟩, p⟩ => by
      have u : ∀ P, aeval (fun u => ρq v j (x u)) (MvPolynomial.map (ρq v j) P) = ((ρq v j).comp (eval x)) P := fun P => by
        rw [aeval_eq_eval]; exact (map_eval _ _ _).symm
      have := congrArg (((ρq v j).comp (eval x)).mapMatrix ·) h
      refine ⟨(ρq v j (eval x D) ^ r)⁻¹ • (θ' j).map ((ρq v j).comp (eval x)), mul_eq_one_comm.1 ?_⟩
      simp only [map_mul, RingHom.mapMatrix_apply] at this
      rw [Matrix.mul_smul, Matrix.map_map, show (_ ∘ _ : MvPolynomial c.V (𝓞 K) → _) = _ from funext u, this]
      rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _), smul_smul, map_pow, RingHom.comp_apply, inv_mul_cancel₀ (pow_ne_zero r (o _ p)), one_smul]))
  refine ⟨(θ₁, θ), s₁, s, q _ θ₁ s₁ (h₁.mono fun j h => ⟨_, co_inv G h h (by rw [smul_mul_smul_comm, ← pow_add, one_mul, map_pow, b])⟩),
    q _ θ' s ((h.and (h'.and d)).mono fun j h => ⟨_, co_inv G h.1 h.2.1 (by rw [smul_mul_smul_comm, ← pow_add, h.2.2, map_pow, b])⟩),
    (h₁.and h).mono fun j h => ⟨c.Bd j ^ (N * m j), fun a x => ⟨fun i => .trans (by simp [one_apply]) (h.1 a i x), fun i => .trans (by simp) (h.2 a i x)⟩⟩⟩
variable {a a₀ q : BoxSides c.b c.V}
theorem good_and_forall_boundedDegree_matrix (i : c.WindowInRange v) (H : IsPowerMultipleOfSide v a a₀ q) (s : Lil c.b (m · + 1) (c.κ · ^ c.E)) : c.cov.Good a ∧ ∀ T : Mat c.cov.S (P v) (P v),
    (∀ᶠ j in c.UU, ∀ y x, T j y x ∈ c.CoverDegreeSubgroup j (m j * c.wt (fun j => (v j).p.1) j)) → SmD a (onP v T) := by
  have k₁ : ∀ j, 0 < qK v j := fun j => pow_pos (v j).p.2.pos _
  refine ⟨c.good a ((H.and ((c.τ_sc 3 (i := 1) (by omega)).le 1)).mono fun j h u => ?_), fun T h => ⟨fun j => m j * c.wt (fun j => (v j).p.1) j, fun u => squeeze_zero' (.of_forall fun _ => by positivity) ?_ s, h.mono fun j h y x => ?_⟩⟩
  · rw [(h.1 _).2.1]; exact ((one_mul _).ge.trans (h.2.trans (h.1 _).2.2.1)).trans (Nat.le_mul_of_pos_left _ (k₁ j))
  · filter_upwards [H, i.wt, c.κ_pos, (c.sc_top (i := 2) (by omega)).eventually_gt_atTop 0] with j h w p p'
    have z : c.κ j ^ c.E * c.sc 2 j ≤ c.sc 1 j := by
      rw [Rc.sc, Rc.sc, two_mul c.E, pow_add, ← Nat.div_div_eq_div_mul, one_mul]; exact Nat.mul_div_le _ _
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (a.pos j u)) (by positivity), w.2, (h u).2.1]
    have := Nat.mul_le_mul (show m j * (qK v j * c.sc 2 j) + 1 ≤ (m j + 1) * (qK v j * c.sc 2 j) by have := Nat.mul_pos (k₁ j) p'; nlinarith) (le_refl (c.κ j ^ c.E))
    have := Nat.mul_le_mul_left ((m j + 1) * qK v j) (z.trans (h u).2.2.1)
    exact_mod_cast (by nlinarith : (m j * (qK v j * c.sc 2 j) + 1) * c.κ j ^ c.E ≤ (m j + 1) * (qK v j * a₀.e j u))
  · rw [onP, kronecker_apply, one_apply]; split_ifs; exacts [(one_mul (T j y.2 x.2)).symm ▸ h _ _, (zero_mul (T j y.2 x.2)).symm ▸ zero_mem _]

section
variable {j : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (y : Lt)
def Rin (r : c.LevelRowIndex j) : Prop := y.Has r.1 ∧ r.2 = Fin.ofNat _ y.c
theorem onL_a (t : LetterRow g δ → LetterRow g δ → S) (r r' : c.LevelRowIndex j) : (onL j y t).a r r' = if Rin y r ∧ Rin y r' then t r.1 r'.1 else if r = r' then 1 else 0 := by
  show (1 : Matrix _ _ S) r r' + arr y y _ r r' = _
  rw [arr]
  by_cases h : Rin y r ∧ Rin y r'
  · rw [if_pos ⟨h.1.1, h.2.1, h.1.2, h.2.2⟩, if_pos h, one_apply]; simp [Prod.ext_iff (x := r), h.1.2.trans h.2.2.symm]
  · rw [if_neg fun a => h ⟨⟨a.1, a.2.2.1⟩, a.2.1, a.2.2.2⟩, if_neg h, add_zero, one_apply]
theorem thin_map_level_lemma (u : S) : (onL (c := c) j y fun s s' => if s = s' then u else 0) = .lin (diagonal fun r => if Rin y r then u else 1) := Aff.ext (by
  ext r r'
  rw [onL_a]
  show _ = diagonal _ r r'
  by_cases h : r = r'
  · simp [h]
  · rw [diagonal_apply_ne _ h, if_neg h, ite_eq_right_iff]
    exact fun a => if_neg fun b => h (Prod.ext b (a.1.2.trans a.2.2.symm))) rfl
theorem onL_map (f : S →+* S') (t) : Aff.map f (onL (c := c) j y t) = onL j y fun r r' => f (t r r') := Aff.ext (by
  ext r r'; exact (congrArg f (onL_a y t r r')).trans (by rw [onL_a]; simp [apply_ite f])) (Matrix.map_zero _ f.map_zero)
theorem onL_smul (u : S) (t) : (onL (c := c) j y fun s s' => if s = s' then u else 0) * onL j y t = onL j y fun r r' => u * t r r' := Aff.ext (by
  ext r r'
  rw [thin_map_level_lemma]
  refine (diagonal_mul _ _ _ _).trans ?_
  rw [onL_a, onL_a]
  by_cases h : r = r' <;> by_cases a : Rin y r <;> by_cases b : Rin y r' <;> simp_all) (by simp [onL, Aff.lin])
theorem onL_tens (t : Mx g S) {E : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) S} (e : E = diagonal fun r => if Rin y r then 1 else 0) :
    (onL j y (tensorPowerEntry₂ t)).a = 1 - E + (tens (C := Unit) t 1).a * E ∧ (tens (C := Unit) t 1).a * E = E * (tens (C := Unit) t 1).a := by
  have z : ∀ r r' : c.LevelRowIndex j, ¬(Rin y r ↔ Rin y r') → (tens (C := Unit) t 1).a r r' = 0 := fun r r' => not_imp_comm.1 fun h => by
    rw [tens_a, ← Ne, ite_ne_right_iff] at h
    exact and_congr ((has_iff_of_piMatrix_ne_zero y r.1.2 (right_ne_zero_of_mul h.2)).trans (by rw [h.1.2])) (by rw [h.1.1])
  subst e
  constructor <;> ext r r' <;> have := z r r'
  · rw [onL_a, Matrix.add_apply, Matrix.sub_apply, mul_diagonal, one_apply, diagonal_apply]
    by_cases a : Rin y r ∧ Rin y r'
    · rw [if_pos a, if_pos a.1, if_pos a.2, sub_self, zero_add, tens_a, if_pos ⟨a.1.2.trans a.2.2.symm, Fin.ext (a.1.1.1.trans a.2.1.1.symm)⟩, one_pow, one_mul, mul_one]; rfl
    · by_cases h : r = r' <;> by_cases b : Rin y r' <;> simp_all
  · rw [mul_diagonal, diagonal_mul]
    by_cases a : Rin y r <;> by_cases b : Rin y r' <;> simp_all
theorem onL_unit {t : Mx g S} (u : IsUnit t) : IsUnit (onL (c := c) j y (tensorPowerEntry₂ t)) := by
  obtain ⟨t, rfl⟩ := u
  obtain ⟨E, e⟩ : ∃ E : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) S, E = diagonal fun r => if Rin y r then 1 else 0 := ⟨_, rfl⟩
  have i : E * E = E := by rw [e, diagonal_mul_diagonal]; congr 1; ext r; split_ifs <;> simp
  have p : (tens (C := Unit) (J := c.J j) (δ := δ) t.1 1).a * (tens (C := Unit) t⁻¹.1 1).a = 1 := by
    rw [← Aff.mul_a, ← tens_mul, t.mul_inv, one_mul, tens_one]; rfl
  refine IsUnit.map Aff.lin (.of_mul_eq_one (onL (c := c) j y (tensorPowerEntry₂ t⁻¹.1)).a ?_)
  show (onL j y (tensorPowerEntry₂ t.1)).a * _ = _
  rw [(onL_tens y _ e).1, (onL_tens y _ e).1, (onL_tens y t⁻¹.1 e).2]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, i, ← mul_assoc E E]
  rw [← (onL_tens y t⁻¹.1 e).2, ← mul_assoc, p]; simp
theorem map_row_pair_entry (f : S →+* S') (t : Mx g S) (r r' : LetterRow g δ) : f (tensorPowerEntry₂ t r r') = tensorPowerEntry₂ (t.map f) r r' := by
  rw [tensorPowerEntry₂, map_prod]; exact Finset.prod_congr rfl fun s _ => by cases r.1 s <;> cases r'.1 s <;> simp
theorem affineMatrix_diagonal (d : ℕ → c.LevelRowIndex j → S) : affM v j (fun r => .lin (diagonal (d r))) = diagonal fun e => ∏ x, d x.2 x.1.1 ^ (e.1 x : ℕ) := by
  ext e' e
  have : ∀ x : c.LevelEntryIndex j × Fin (2 * k), ∑ z, .C (E.big (.lin (diagonal (d x.2)) : c.LevelAffineMap j S) x.1 z) * .X (z, x.2) + .C 0 = (.C (d x.2 x.1.1) * .X x : MumfordTateTateForms.AW.Pu _ _ S) := fun x => by
    rw [show E.big (.lin (diagonal (d x.2)) : c.LevelAffineMap j S) = _ from diagonal_kronecker_diagonal (d x.2) fun _ => 1, map_zero, add_zero,
      Finset.sum_eq_single x.1 (fun _ _ h => by rw [diagonal_apply_ne' _ h, map_zero, zero_mul]) (by simp), diagonal_apply_eq, mul_one]
  rw [affM, matP, MumfordTateTateForms.AW.aff, aeval_monomial, map_one, one_mul, Finsupp.prod_pow, diagonal_apply]
  refine (congrArg (·.coeff e'.mo) ((Finset.prod_congr rfl fun x _ => congrArg (· ^ e.mo x) (this x)).trans (c := monomial e.mo (∏ x, d x.2 x.1.1 ^ (e.1 x : ℕ))) ?_)).trans ?_
  · rw [monomial_eq, Finsupp.prod_pow, map_prod, ← Finset.prod_mul_distrib]; simp [mul_pow, Pm.mo]
  · rw [coeff_monomial, if_congr (monomialExponent_injective.eq_iff.trans eq_comm) rfl rfl]; split_ifs with h; exacts [h ▸ rfl, rfl]
theorem affineMatrix_entry_mem_filtration {d : ℕ → AddSubgroup S} (F : MumfordTateTateForms.AW.Fil d) {h : ℕ → Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) S} {C : ℕ} (a : ∀ r < 2 * k, ∀ y y', h r y y' ∈ d (C * pw v r j)) (y z) :
    affM v j (fun r => .lin (h r)) y z ∈ d (C * c.wt (fun j => (v j).p.1) j) := by
  have G := MumfordTateTateForms.AW.isFiltration_coeffFiltrationSubgroup (c.LevelEntryIndex j × Fin (2 * k)) F
  rw [affM, matP, MumfordTateTateForms.AW.aff, aeval_monomial, map_one, one_mul]
  refine F.1 (Nat.mul_le_mul_left _ (weight_monomialIndex_le z)) (G.mono _ (MumfordTateTateForms.AW.wt _ _) C (fun u =>
    add_mem (sum_mem fun u' _ => G.2.2 _ 0 _ (MumfordTateTateForms.AW.monomial_mem_coeffFiltrationSubgroup ?_ 0) _ (MumfordTateTateForms.AW.monomial_mem_coeffFiltrationSubgroup F.2.1 _)) (MumfordTateTateForms.AW.monomial_mem_coeffFiltrationSubgroup (zero_mem _) 0)) _ _)
  exact F.2.2 _ 0 _ (a _ u.2.2 _ _) _ (by rw [one_apply]; split_ifs; exacts [F.2.1, zero_mem _])
theorem ex_cmp (u : ℕ → S) : ∃ (i : ℕ → ℕ) (D : (P v).ι j → S), diagonal D * affM v j (fun r => onL j y fun s s' => if s = s' then u r else 0) =
    (∏ r ∈ Finset.range (2 * k), u r ^ i r) • 1 ∧ ∀ (d : ℕ → AddSubgroup S) C, MumfordTateTateForms.AW.Fil d → (∀ r < 2 * k, u r ∈ d (C * pw v r j)) → ∀ e, D e ∈ d (2 * k * C * c.wt (fun j => (v j).p.1) j) := by
  let s : (P v).ι j → Fin (2 * k) → ℕ := fun e r => ∑ x : c.LevelEntryIndex j, if Rin y x.1 then (e.1 (x, r) : ℕ) else 0
  refine ⟨fun r => c.wt (fun j => (v j).p.1) j / pw v r j, fun e => ∏ r : Fin (2 * k), u r ^ (c.wt (fun j => (v j).p.1) j / pw v r j - s e r), ?_, fun d C F h e => ?_⟩
  · simp only [thin_map_level_lemma]
    rw [affineMatrix_diagonal, diagonal_mul_diagonal, smul_one_eq_diagonal, Finset.prod_range]
    refine congrArg _ (funext fun e => ?_)
    rw [prod_prod_type_right, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Finset.prod_congr rfl fun x _ => show _ = u r ^ (if Rin y x.1 then (e.1 (x, r) : ℕ) else 0) by split_ifs <;> simp, Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel]
    refine (Nat.le_div_iff_mul_le (pow_pos (v j).p.2.pos _)).2 (le_trans ?_ e.2)
    rw [sum_prod_type_right, mul_comm, Finset.mul_sum]
    exact (Finset.sum_le_sum fun x _ => Nat.mul_le_mul_left _ (by split_ifs <;> simp)).trans
      (Finset.single_le_sum (f := fun r : Fin (2 * k) => ∑ x, (v j).p.1 ^ (r : ℕ) * (e.1 (x, r) : ℕ)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  · refine F.1 ((Finset.sum_le_card_nsmul _ _ (C * c.wt (fun j => (v j).p.1) j) fun r _ => ?_).trans_eq (by simp [mul_assoc])) (F.prod _ fun r _ => F.pow (h r r.2) _)
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.div_mul_le_self _ _))
theorem fraction_field_affine_matrix_identity {F : Type} [Field F] [CharZero F] (f : S →+* F) (i : Function.Injective f) {T : Matrix ((P v).ι j) ((P v).ι j) S} {φ : ℕ → Mx g S} {u : ℕ → S} {w : S}
    (o : w ≠ 0) (h : ∀ r < 2 * k, u r ≠ 0 ∧ (φ r).det ≠ 0) (e : T * affM v j (fun r => onL j y fun s s' => if s = s' then u r else 0) = w • (gamM v j _ * affM v j fun r => onL j y (tensorPowerEntry₂ (φ r)))) :
    T.det ≠ 0 ∧ ∃ (w : F) (m : ℕ → LetterRow g δ → LetterRow g δ → F), w ≠ 0 ∧ (∀ r, IsUnit (1 + arr (J := c.J j) y y (m r))) ∧
      T.map f = w • (gamM v j F * affM v j fun r => .lin (1 + arr y y (m r))) := by
  have n : ∀ {x}, x ≠ 0 → f x ≠ 0 := (map_ne_zero_iff f i).2
  let t : ℕ → LetterRow g δ → LetterRow g δ → F := fun r s s' => if r < 2 * k then (f (u r))⁻¹ * tensorPowerEntry₂ ((φ r).map f) s s' else if s = s' then 1 else 0
  have dg : ∀ x : F, x ≠ 0 → IsUnit (onL (c := c) j y fun s s' => if s = s' then x else 0) := fun x z => by
    rw [thin_map_level_lemma]; exact .map _ (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun r => by split_ifs; exacts [z.isUnit, isUnit_one]))
  have U : ∀ r, IsUnit (onL (c := c) j y (t r)) := fun r => by
    by_cases a : r < 2 * k <;> simp only [t, a, if_true, if_false]
    · rw [← onL_smul]
      exact (dg _ (inv_ne_zero (n (h r a).1))).mul (onL_unit y ((isUnit_iff_isUnit_det _).2 ((congrArg IsUnit (f.map_det (φ r))).mp (n (h r a).2).isUnit)))
    · exact dg _ one_ne_zero
  have E : T.map f = f w • (gamM v j F * affM v j fun r => onL j y (t r)) := by
    have := congrArg (Matrix.map · f * affM v j fun r => onL j y fun s s' => if s = s' then (f (u r))⁻¹ else 0) e
    dsimp only at this
    rw [Matrix.map_mul, Matrix.map_smul' f _ _ (map_mul f), Matrix.map_mul, Rc.affM_map, Rc.affM_map, Rc.gamM_map, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Rc.affM_mul, ← Rc.affM_mul] at this
    simp only [onL_map, map_row_pair_entry] at this
    rwa [affM_congr (g' := 1) v j fun r a => by
      rw [Pi.mul_apply, onL_smul]; simp only [apply_ite f, map_zero, mul_ite, mul_zero, inv_mul_cancel₀ (n (h r a).1), thin_map_level_lemma]; simp, affM_one, Matrix.mul_one,
      affM_congr (g' := fun r => onL j y (t r)) v j fun r a => by rw [Pi.mul_apply, onL_smul]; simp only [t, a, if_true]] at this
  refine ⟨fun z => ?_, f w, _, n o, fun r => let ⟨b, hb⟩ := (U r).exists_right_inv; .of_mul_eq_one b.a (congrArg Aff.a hb), E⟩
  have := f.map_det T
  rw [z, map_zero, RingHom.mapMatrix_apply, E, det_smul] at this
  exact mul_ne_zero (pow_ne_zero _ (n o)) ((isUnit_iff_isUnit_det _).1 (gam_unit.mul (affM_unit v j (Pi.isUnit_iff.2 U)))).ne_zero this.symm
end
theorem boundedDegreeFiltration (c : Cx A Φ K l k δ Ax) : c.Dcs where
  fil j := ⟨(c.degreeFiltration_filtration_and_mem_iff j).1, c.coordinate_X_mem_degree_one j, c.mem_of_mem_boundedDegree_coordinates j, c.exists_injective_hom_preserving_degree j⟩
  rep _ _ _ := exists_rep_of_det_ne_zero
  exists_representsInCoordinates _ i _ _ _ _ := exists_representsInCoordinates_of_inverse i
  wit v i a a₀ q h h' m H s z := have ⟨G, S⟩ := good_and_forall_boundedDegree_matrix i H s
    exists_representsInCoordinates_of_inverse (t' := tw' v h') i G (S _ (z.mono fun j z => NodeJetData.tauM_fil _ (c.degreeFiltration_filtration_and_mem_iff j).1 (z.2 _ (by simp)))) (S _ (z.mono fun j z => NodeJetData.tauM_fil _ (c.degreeFiltration_filtration_and_mem_iff j).1 (z.2 _ (by simp))))
      (z.mono fun j z => mul_eq_one_comm.1 (by rw [← mul_kronecker_mul, ← tauM_mul, z.1, tauM_one, one_mul, one_kronecker_one]))
  ch v i a a₀ q y C φ u H z := by
    choose r D e d using fun j => ex_cmp (v := v) (j := j) y (u j)
    obtain ⟨G, S⟩ := good_and_forall_boundedDegree_matrix (m := fun _ => (2 * δ + 1) * C + 2 * k * C) i H (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop c.E_pos.ne').comp (tendsto_natCast_atTop_atTop.comp c.κ_top)))
    have := c.dom
    have e' := fun j => congrArg ((gamM v j _ * affM v j fun r => onL j y (tensorPowerEntry₂ (φ j r))) * ·) (e j)
    simp only [← Matrix.mul_assoc _ (diagonal _), Matrix.mul_smul, Matrix.mul_one] at e'
    have f := z.mono fun j z => have : CharZero (FractionRing (c.cov.S j)) := ((algebraMap _ _).comp (c.oK j)).charZero_iff (RingHom.injective _) |>.1 inferInstance
      fraction_field_affine_matrix_identity y _ (IsFractionRing.injective _ (FractionRing (c.cov.S j))) (Finset.prod_ne_zero_iff.2 fun r a => pow_ne_zero _ (z r (Finset.mem_range.1 a)).1)
        (fun r a => ⟨(z r a).1, (z r a).2.1⟩) (e' j)
    refine ⟨_, ⟨exists_rep_of_det_ne_zero G (S _ (z.mono fun j z x x' => ?_)) (f.mono fun j f => ?_), f.mono fun _ f => f.2⟩, .of_forall fun j => ⟨_, e' j⟩⟩
    · have F := (c.degreeFiltration_filtration_and_mem_iff j).1
      rw [mul_diagonal, add_mul]
      refine F.2.2 _ _ _ (sum_mem fun x'' _ => ?_) _ (d j _ C F (fun r a => (z r a).2.2.1) _)
      beta_reduce
      rw [← gamM_map v j (Int.castRingHom _), map_apply, eq_intCast, ← zsmul_eq_mul]
      refine zsmul_mem (affineMatrix_entry_mem_filtration F (fun r a s s' => ?_) _ _) _
      have o : ∀ m, 1 ∈ c.CoverDegreeSubgroup j m := fun m => F.1 (Nat.zero_le _) F.2.1
      show (onL j y (tensorPowerEntry₂ (φ j r))).a s s' ∈ _
      rw [onL_a]
      split_ifs
      exacts [F.1 (by simp [mul_assoc]) (F.prod (a := fun _ => C * pw v r j) _ fun b _ => by
        cases s.1.1 b <;> cases s'.1.1 b; exacts [o _, zero_mem _, zero_mem _, (z r a).2.2.2 _ _]), o _, zero_mem _]
    · rw [det_kronecker, det_one, one_pow, one_mul]; exact pow_ne_zero _ f.1
end Cx
theorem scaling_complement_statement_holds : CoverDegreeLemma := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ c _ _ _ _ _ => c.boundedDegreeFiltration
end TranscendenceDegreeOne.E
