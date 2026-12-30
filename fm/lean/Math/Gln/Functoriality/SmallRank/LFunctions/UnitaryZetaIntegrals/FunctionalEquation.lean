import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements
import Gln.Functoriality.SmallRank.LFunctions.Unfolding.FunctionalEquationOnLine
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E}
def Lne (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (ℒ : LT E n) : Prop := ∀ (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (p : UnitaryLift.CuspLocalWhittakerData ψ π) σ 𝒲 z
  (S : Finset (V E)), AutomorphicRepresentationsGL.Cen π.1 0 → InT m σ0 σ 𝒲 z → Off ℒ p σ S 𝒲 →
  ∃ X : ℝ, ∀ s : ℂ, X < s.re → PartialLFunctionProduct ℒ p σ S s ≠ 0 ∧ LSd ℒ p σ S s ≠ 0
def PartialLFunctionNonvanishing : Prop := ForallUnitaryZetaData fun _ _ _ _ _ _ _ m σ0 ℒ => Lne m σ0 ℒ
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology LocalFactorsTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryFunctionalEquation
open UnitaryLift SymplecticTransfer.LocalZetaIntegrals
open SymplecticTransfer (NonzeroOnDiagonalLines rt IsRightInvariantSpace)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ : ℝ}
theorem hq (v : V E) : 1 < residueCardAbove v := SymplecticTransfer.one_lt_residueCard₇ _
theorem sgn_sgn (du : Bool) (z : ZZ 𝔉) : sgn 𝔉 du (sgn 𝔉 du z) = z := by cases du <;> simp [sgn]
theorem laurent_comp_sgn (du : Bool) {G : ZZ 𝔉 → ℂ} (h : Laurent (residueCardAbove v) G) : Laurent (residueCardAbove v) fun z => G (sgn 𝔉 du z) := by
  cases du
  · simpa [sgn] using h
  · simpa [sgn] using SymplecticTransfer.LC.laurent_comp_neg₂ (hq v) h
theorem far {σ : Type} [Fintype σ] (z : σ → ℂ) (Y : ℝ) : ∃ X : ℝ, ∀ s : ℂ,
    (X < s.re → ∀ i, Y < (z i + s).re) ∧ (X < -1 * s.re → ∀ i, Y < (-(z i + s)).re) := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => |(z i).re|).bddAbove
  refine ⟨C + Y, fun s => ⟨fun h i => ?_, fun h i => ?_⟩⟩ <;>
  · have := abs_le.1 (hC ⟨i, rfl⟩)
    simp only [Complex.add_re, Complex.neg_re]
    linarith [this.1, this.2]
def LocalZetaRationality₂ (𝔉 : FamilyOverPlaces n v) (Λ : FunctionalsOverPlaces 𝔉) (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) (θ : ℝ) : Prop :=
  ∀ du, ∀ W ∈ 𝒲, ∀ f, FlatSec 𝔉 Λ du f → ∃ P Q : ZZ 𝔉 → ℂ, Laurent (residueCardAbove v) P ∧ Laurent (residueCardAbove v) Q ∧
    ∀ z ∈ shiftedOrthantTubeDomain _ θ, Q z ≠ 0 ∧ EvenUnitaryZetaIntegral W (f (sgn 𝔉 du z)) * Q z = P z
theorem localZetaRationality_of_exponent_bound (h : LocalZetaRationality ψ 𝔉 𝒲) (h0 : 0 ≤ θ) (hW : IsUnitaryWhittakerModel ψ 𝒲) (hE : OddUnitaryExponentBound 𝒲 θ) (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ)
    (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) : LocalZetaRationality₂ 𝔉 Λ 𝒲 θ := fun du W hW' f hf => (h θ h0 hW hE Λ hΛ hA du W hW' f hf).2.2
section
variable (Z : LocalZetaRationality₂ 𝔉 Λ 𝒲 θ)
include Z
theorem pqT {du f} (h : FlatSec 𝔉 Λ du f) {W} (hW : W ∈ 𝒲) : ∃ P Q, Laurent (residueCardAbove v) P ∧ Laurent (residueCardAbove v) Q ∧
    ∀ z, sgn 𝔉 du z ∈ shiftedOrthantTubeDomain _ θ → Q z ≠ 0 ∧ EvenUnitaryZetaIntegral W (f z) * Q z = P z := by
  obtain ⟨P, Q, hP, hQ, e⟩ := Z du W hW f h
  exact ⟨_, _, laurent_comp_sgn du hP, laurent_comp_sgn du hQ, fun z hz => by have := e _ hz; simpa only [sgn_sgn] using this⟩
theorem exists_laurent_zetaIntegral_ratio {du} {κ : Type} (s : Finset κ) {ρ : κ → ZZ 𝔉 → ℂ} {g : κ → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (h : ∀ l, Laurent (residueCardAbove v) (ρ l) ∧ FlatSec 𝔉 Λ du (g l)) {W} (hW : W ∈ 𝒲) :
    ∃ P Q, Laurent (residueCardAbove v) P ∧ Laurent (residueCardAbove v) Q ∧ ∀ z, sgn 𝔉 du z ∈ shiftedOrthantTubeDomain _ θ → Q z ≠ 0 ∧
      (∑ l ∈ s, ρ l z * EvenUnitaryZetaIntegral W (g l z)) * Q z = P z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, _, Laurent.const 0, Laurent.const 1, fun _ _ => by simp⟩
  | insert i s hi ih =>
    obtain ⟨P, Q, hP, hQ, e⟩ := ih
    obtain ⟨P', Q', hP', hQ', e'⟩ := pqT Z (h i).2 hW
    refine ⟨_, _, (((h i).1.mul hP').mul hQ).add (hP.mul hQ'), hQ.mul hQ',
      fun z hz => ⟨mul_ne_zero (e z hz).1 (e' z hz).1, ?_⟩⟩
    rw [Finset.sum_insert hi, ← (e z hz).2, ← (e' z hz).2]; ring
theorem gamma_identity_along_line (hlt : θ < 1 / 2) {a b} (hG : IsGamma 𝔉 Λ 𝒲 a b) {f D m} {ρ : Fin m → ZZ 𝔉 → ℂ} {g}
    (hf : FlatSec 𝔉 Λ true f) (hM : IsIntertwiningExpansion₂ 𝔉 Λ true f D ρ g) {W} (hW : W ∈ 𝒲) {z : ZZ 𝔉} {c}
    (hc : ∀ s : ℂ, EvenUnitaryZetaIntegral W (f fun i => z i + s) = c) : ∃ X : ℝ, ∀ s : ℂ, X < s.re →
      b (fun i => z i + s) * ∑ l, ρ l (fun i => z i + s) * EvenUnitaryZetaIntegral W (g l fun i => z i + s) =
        a (fun i => z i + s) * D (fun i => z i + s) * c := by
  have hq := hq v
  obtain ⟨la, lb, -, η, hη, fe⟩ := hG
  obtain ⟨P, Q, lP, lQ, E⟩ := pqT Z hf hW
  obtain ⟨R, S, lR, lS, E'⟩ := exists_laurent_zetaIntegral_ratio Z Finset.univ (du := false) hM.2.2.1 hW
  have key := laurent_eq_of_eqOn_open hq ((lb.mul lR).mul lQ) (((la.mul hM.1).mul lP).mul lS) (strip_open _)
    (strip_ne (lt_min hη (by linarith : 0 < 1 / 2 - θ))) fun y hy => by
      have h2 : y ∈ shiftedOrthantTubeDomain _ θ ∩ -shiftedOrthantTubeDomain _ θ := strip_eq (σ := FamilyBlockIndex 𝔉) θ ▸ strip_mono (min_le_right _ _) hy
      have h3 := fe W hW f D m ρ g hf hM y (strip_mono (min_le_left _ _) hy)
      have h4 := (E y (by simpa [sgn] using h2.2)).2
      have h5 := (E' y (by simpa [sgn] using h2.1)).2
      rw [← h4, ← h5]
      linear_combination S y * Q y * h3
  obtain ⟨X, hX⟩ := far z (-1 / 2 + θ)
  have pq := SymplecticTransfer.LF.eq_of_half (ldiff hq lP z) ((ldiff hq lQ z).const_mul c) (-1) X (by norm_num) fun s hs => by
    rw [← hc s]; exact ((E (fun i => z i + s) fun i => by simpa [sgn] using (hX s).2 hs i).2).symm
  have k2 := SymplecticTransfer.E1.cancel1 (ldiff hq lQ z) ⟨(-(X + 1) : ℝ), (E (fun i => z i + ((-(X + 1) : ℝ) : ℂ)) fun i => by
      simpa [sgn] using (hX ((-(X + 1) : ℝ) : ℂ)).2 (by simp) i).1⟩ (ldiff hq (lb.mul lR) z)
    (ldiff hq (((la.mul hM.1).mul (Laurent.const c)).mul lS) z) fun s => by
      have h1 := key fun i => z i + s
      have h2 := congrFun pq s
      rw [h2] at h1
      linear_combination h1
  refine ⟨X, fun s hs => ?_⟩
  have ht := E' (fun i => z i + s) fun i => by simpa [sgn] using (hX s).1 hs i
  refine mul_right_cancel₀ ht.1 ?_
  have := k2 s
  rw [mul_assoc, ht.2, this]
end
end UnitaryWhittaker.UnitaryFunctionalEquation
end
end
section
open NumberField Matrix Filter Topology LocalFactorsTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryFunctionalEquation
open UnitaryLift SymplecticTransfer.LocalZetaIntegrals
open SymplecticTransfer (NonzeroOnDiagonalLines rt IsRightInvariantSpace)
section uv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem starInvolution_mul {A : Type} [CommRing A] [StarRing A] (a b : GL (Fin n) A) : stU (a * b) = stU a * stU b := by
  simp only [stU, SymplecticTransfer.starGL_mul, map_mul]
theorem rightInvariant_dualSpace {P : Submodule ℂ (FnL n v)} (h : IsRightInvariantSpace P) : IsRightInvariantSpace (dualWhittakerSpace P) := by
  intro x f hf
  obtain ⟨W, hW, rfl⟩ := Submodule.mem_map.1 hf
  refine Submodule.mem_map.2 ⟨rt (stU x) W, h _ _ hW, funext fun a => ?_⟩
  simp [LinearMap.funLeft, rt, starInvolution_mul, mul_assoc]
theorem rt_tensorOverPlaces (W : ∀ w : Ov v, GL (Fin n) (AdelicSymplecticBasics.Fv E w.1) → ℂ) (a : LocalSiegelLevi n v) :
    rt a (tensorOverPlaces W) = tensorOverPlaces fun w => rt (gw w a) (W w) := funext fun b => by simp [tensorOverPlaces, rt, map_mul]
theorem rinv_PV_of_forall {P : ∀ w : Ov v, Submodule ℂ (GL (Fin n) (AdelicSymplecticBasics.Fv E w.1) → ℂ)} (h : ∀ w, IsRightInvariantSpace (P w)) : IsRightInvariantSpace (PlaceTensorSpan P) :=
  SymplecticTransfer.isRightInvariantSpace_span fun a f hf => by
    obtain ⟨X, hX, rfl⟩ := hf
    rw [rt_tensorOverPlaces]; exact Submodule.subset_span ⟨_, fun w => h w _ _ (hX w), rfl⟩
theorem rightInvariant_span_whittaker {w : AdelicSymplecticBasics.Pl E} (ρ : AutomorphicComparison.Rp (GL (Fin n) (AdelicSymplecticBasics.Fv E w))) (χ : AddChar (AdelicSymplecticBasics.Fv E w) Circle) :
    IsRightInvariantSpace (Submodule.span ℂ (AutomorphicRepresentationsGL.Wh ρ χ)) := SymplecticTransfer.isRightInvariantSpace_span fun a f hf => by
  obtain ⟨Λ, hΛ, y, rfl⟩ := hf
  exact Submodule.subset_span ⟨Λ, hΛ, ρ.π a y, funext fun g => by simp [rt, map_mul]⟩
def mk' (x : (w : Ov v) → AdelicSymplecticBasics.Fv E w.1) : SemilocalCompletion v := x
@[simp] theorem evO_mk' (x : (w : Ov v) → AdelicSymplecticBasics.Fv E w.1) (w : Ov v) : evO w (mk' x) = x w := rfl
theorem semilocal_ext {x y : SemilocalCompletion v} (h : ∀ w, evO w x = evO w y) : x = y := funext h
theorem glPi_aux' (b c : ∀ w : Ov v, GL (Fin n) (AdelicSymplecticBasics.Fv E w.1)) (h : ∀ w, (b w).val * (c w).val = 1) :
    (Matrix.of fun i j => mk' fun w => (b w).val i j) * (Matrix.of fun i j => mk' fun w => (c w).val i j) = 1 :=
  Matrix.ext fun i j => semilocal_ext fun w => by
    have := congrFun (congrFun (h w) i) j
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.of_apply, evO_mk'] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
def glPi' (b : ∀ w : Ov v, GL (Fin n) (AdelicSymplecticBasics.Fv E w.1)) : LocalSiegelLevi n v where
  val := Matrix.of fun i j => mk' fun w => (b w).val i j
  inv := Matrix.of fun i j => mk' fun w => (b w)⁻¹.val i j
  val_inv := glPi_aux' _ _ fun w => Units.mul_inv _
  inv_val := glPi_aux' _ _ fun w => Units.inv_mul _
theorem gw_glPi_apply (b : ∀ w : Ov v, GL (Fin n) (AdelicSymplecticBasics.Fv E w.1)) (w : Ov v) : gw w (glPi' b) = b w :=
  Units.ext (Matrix.ext fun i j => rfl)
theorem tensorOverPlaces_ne' {W : ∀ w : Ov v, GL (Fin n) (AdelicSymplecticBasics.Fv E w.1) → ℂ} (h : ∀ w, W w ≠ 0) : tensorOverPlaces W ≠ 0 := by
  choose b hb using fun w => Function.ne_iff.1 (h w)
  intro e
  have := congrFun e (glPi' b)
  simp only [tensorOverPlaces, gw_glPi_apply, Pi.zero_apply, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at this
  obtain ⟨w, hw⟩ := this
  exact hb w hw
theorem conj_conj' (x : LocalSiegelLevi n v) : GeneralLinearGroup.map (starRingEnd (SemilocalCompletion v))
    (GeneralLinearGroup.map (starRingEnd (SemilocalCompletion v)) x) = x :=
  Units.ext (Matrix.ext fun i j => by simp [GeneralLinearGroup.map])
theorem dualFunction_ne_zero {F : FnL n v} (h : F ≠ 0) : dualWhittakerFunction₂ F ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 h
  intro e
  refine hb ?_
  have := congrFun e (SymplecticTransfer.starGL (GeneralLinearGroup.map (starRingEnd (SemilocalCompletion v)) ((SymplecticTransfer.dSign n _)⁻¹ * b)))
  simpa [dualWhittakerFunction₂, stU, conj_conj'] using this
variable {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
theorem localWhittakerSpace_le_whittakerModelOverPlaces (p : CuspLocalWhittakerData ψ π) (v : V E) : UV ψ π true v ≤ WhittakerModelOverPlaces (p.F v) (ψ.at v) true (p.Z v) := by
  simp only [UV, WhittakerModelOverPlaces, ↓reduceIte]
  refine Submodule.map_mono (Submodule.span_mono (Set.image_mono fun W hW w => ?_))
  exact Submodule.span_le.2 (p.le w.1) (hW w)
theorem rightInvariant_localWhittakerSpace₂ (v : V E) : IsRightInvariantSpace (UV ψ π true v) := by
  simp only [UV, ↓reduceIte]
  exact rightInvariant_dualSpace (rinv_PV_of_forall fun w => rightInvariant_span_whittaker _ _)
theorem localWhittakerSpace_ne_bot (h : ∀ w, AutomorphicRepresentationsGL.Generic (π.loc w) (ψ.loc w)) (v : V E) : UV ψ π true v ≠ ⊥ := by
  choose W hW h0 using fun w : Ov v => h w.1
  rw [Submodule.ne_bot_iff]
  simp only [UV, ↓reduceIte]
  exact ⟨dualWhittakerFunction₂ (tensorOverPlaces W), Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => SymplecticTransfer.dSign n (SemilocalCompletion v) * stU a)
    (Submodule.subset_span (Set.mem_image_of_mem tensorOverPlaces (show W ∈ {W : ∀ w : Ov v, GL (Fin n) (AdelicSymplecticBasics.Fv E w.1) → ℂ |
      ∀ w, W w ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.Wh (π.loc w.1) (ψ.loc w.1))} from fun w => Submodule.subset_span (hW w)))),
    dualFunction_ne_zero (tensorOverPlaces_ne' h0)⟩
end uv
theorem eq_off {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (c X : ℝ) (hc : c ≠ 0) {B : Set ℂ}
    (hB : B.Countable) (h : ∀ s : ℂ, X < c * s.re → s ∉ B → f s = g s) : f = g := by
  by_contra hs
  have h0 : f - g ≠ 0 := fun e => hs (funext fun s => sub_eq_zero.1 (congrFun e s))
  have o : IsOpen {s : ℂ | X < c * s.re} := isOpen_lt continuous_const (by fun_prop)
  have ne : ({s : ℂ | X < c * s.re}).Nonempty := ⟨(((X + 1) / c : ℝ) : ℂ), by
    simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; rw [mul_div_cancel₀ _ hc]; linarith⟩
  obtain ⟨t, h1, h2⟩ := ((hB.union (SymplecticTransfer.GlobalIntertwining.zeros_count (hf.sub hg) h0)).dense_compl ℝ).inter_open_nonempty _ o ne
  exact h2 (by_contra fun c' => c' (Or.inr (sub_eq_zero.2 (h t h1 fun b => c' (Or.inl b)))))
def Side (Z Zs gn gd a b N G : ℂ → ℂ) : Prop := ∃ (II D A B R : ℂ → ℂ) (c : ℂ) (X : ℝ) (Bad : Set ℂ),
  Differentiable ℂ II ∧ Differentiable ℂ D ∧ Differentiable ℂ A ∧ Differentiable ℂ B ∧ Differentiable ℂ R ∧
  D ≠ 0 ∧ B ≠ 0 ∧ c ≠ 0 ∧ Bad.Countable ∧ (∀ s : ℂ, s.re < -X → II s * R s = D s * Z s * c * B s) ∧
  (∀ s : ℂ, X < s.re → s ∉ Bad → II s * R s * b s = D s * Zs s * A s * a s * c) ∧
  ∀ s, A s * (gd s * G s) = B s * (gn s * N s)
theorem cross {Z Zs gn gd a b N G a' b' N' G' : ℂ → ℂ} (h : Side Z Zs gn gd a b N G)
    (h' : Side Z Zs gn gd a' b' N' G') (hZ : ∀ K : ℂ → ℂ, Differentiable ℂ K → K ≠ 0 → ∀ Y, ∃ s : ℂ,
      s.re < -Y ∧ Z s ≠ 0 ∧ K s ≠ 0)
    (dg : Differentiable ℂ gn) (g0 : gn ≠ 0) (da : Differentiable ℂ a) (db : Differentiable ℂ b)
    (dN : Differentiable ℂ N) (dG : Differentiable ℂ G) (da' : Differentiable ℂ a') (db' : Differentiable ℂ b')
    (dN' : Differentiable ℂ N') (dG' : Differentiable ℂ G') (s) :
    a s * N s * (b' s * G' s) = a' s * N' s * (b s * G s) := by
  obtain ⟨II, D, A, B, R, c, X, Bad, d1, d2, d3, d4, d5, n1, n2, n3, hB, e1, e2, e3⟩ := h
  obtain ⟨II', D', A', B', R', c', X', Bad', d1', d2', d3', d4', d5', n1', n2', n3', hB', e1', e2', e3'⟩ := h'
  have ne : ∀ {f : ℂ → ℂ}, f ≠ 0 → ∃ s, f s ≠ 0 := fun h => Function.ne_iff.1 h
  have E := eq_off (f := fun s => II s * R s * (D' s * c' * B' s)) (g := fun s => II' s * R' s * (D s * c * B s))
    (by fun_prop) (by fun_prop) (-1) (max X X') (by norm_num) Set.countable_empty fun s hs _ => by
      have a1 : s.re < -X := by linarith [le_max_left X X']
      have a2 : s.re < -X' := by linarith [le_max_right X X']
      rw [e1 s a1, e1' s a2]; ring
  have F := eq_off (f := fun s => II s * R s * b s * (D' s * A' s * a' s * c'))
    (g := fun s => II' s * R' s * b' s * (D s * A s * a s * c)) (by fun_prop) (by fun_prop) 1 (max X X') one_ne_zero
    (hB.union hB') fun s hs hb => by
      rw [one_mul, max_lt_iff] at hs
      rw [e2 s hs.1 fun h => hb (Or.inl h), e2' s hs.2 fun h => hb (Or.inr h)]; ring
  obtain ⟨t, t1, t2, t3⟩ := hZ (fun s => D s * B s * (D' s * B' s) * gn s) (by fun_prop)
    (SymplecticTransfer.LF.mul_ne (by fun_prop) dg (ne (SymplecticTransfer.LF.mul_ne (by fun_prop) (by fun_prop)
      (ne (SymplecticTransfer.LF.mul_ne d2 d4 (ne n1) (ne n2))) (ne (SymplecticTransfer.LF.mul_ne d2' d4' (ne n1') (ne n2'))))) (ne g0)) (max X X')
  have t1' : t.re < -X' := by linarith [le_max_right X X']
  refine SymplecticTransfer.E1.cancel1 (A := fun s => II' s * R' s * (D s * c * B s) * gn s)
    (f := fun s => a s * N s * (b' s * G' s)) (g := fun s => a' s * N' s * (b s * G s)) (by fun_prop) ⟨t, ?_⟩
    (by fun_prop) (by fun_prop) (fun s => ?_) s
  · simp only [mul_ne_zero_iff] at t3
    have : II' t * R' t ≠ 0 := by
      rw [e1' t t1']; exact mul_ne_zero (mul_ne_zero (mul_ne_zero t3.1.2.1 t2) n3') t3.1.2.2
    exact mul_ne_zero (mul_ne_zero this (mul_ne_zero (mul_ne_zero t3.1.1.1 n3) t3.1.1.2)) t3.2
  · have E := congrFun E s
    have F := congrFun F s
    linear_combination (-(gd s * G s * G' s)) * F - II' s * R' s * b' s * D s * a s * c * G' s * e3 s +
      II s * R s * D' s * c' * b s * a' s * G s * e3' s + gn s * b s * a' s * N' s * G s * E
theorem exists_re_lt_ZR_mul_sy_ne_zero_and_ne_zero {ZR sy : ℂ → ℂ} {X0 Xs : ℝ} (hZ : DifferentiableOn ℂ ZR {s | X0 < s.re}) {s₀ : ℂ} (h0 : X0 < s₀.re)
    (h1 : ZR s₀ ≠ 0) (hsy : ∀ s : ℂ, s.re < -Xs → sy s ≠ 0) : ∀ K : ℂ → ℂ, Differentiable ℂ K → K ≠ 0 → ∀ Y,
      ∃ s : ℂ, s.re < -Y ∧ ZR (-s) * sy s ≠ 0 ∧ K s ≠ 0 := by
  intro K dK K0 Y
  have dK' : Differentiable ℂ fun s => K (-s) := dK.comp differentiable_neg
  have K0' : (fun s => K (-s)) ≠ 0 := fun e => K0 (funext fun s => by simpa using congrFun e (-s))
  obtain ⟨s, s1, s2, s3⟩ := SymplecticTransfer.E8.exists_pt (Y := max Y Xs) hZ h0 h1 dK' K0'
  rw [max_lt_iff] at s1
  refine ⟨-s, by simp; linarith, mul_ne_zero (by simpa using s2) (hsy _ (by simp; linarith)), s3⟩
end UnitaryWhittaker.UnitaryFunctionalEquation
end
end
section
open NumberField Matrix Filter Topology LocalFactorsTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryFunctionalEquation
open UnitaryLift SymplecticTransfer.LocalZetaIntegrals
open SymplecticTransfer (NonzeroOnDiagonalLines rt IsRightInvariantSpace)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem δG_nonneg' {v : V E} (μ : LocalCocharacter n v) : 0 ≤ δG μ :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => zpow_nonneg (zero_le_one.trans (SymplecticTransfer.one_lt_residueCard₇ _).le) _
theorem exponent_bound_mono {v : V E} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ θ' : ℝ} (h : OddUnitaryExponentBound 𝒲 θ) (hθ : θ ≤ θ') :
    OddUnitaryExponentBound 𝒲 θ' := fun w i lam h1 h2 hJ =>
  (h w i lam h1 h2 hJ).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (SymplecticTransfer.one_lt_residueCard₇ _).le (mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg _))) (δG_nonneg' _))
theorem differentiable_residueCard_cpow {v : V E} (w : Ov v) (u c : ℂ) : Differentiable ℂ fun s : ℂ => ((SymplecticTransfer.qv w.1 : ℝ) : ℂ) ^ (u + c * s) :=
  Differentiable.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast (zero_lt_one.trans (SymplecticTransfer.one_lt_residueCard₇ w.1)).ne'))
theorem dgN {v : V E} (𝔉 : FamilyOverPlaces n v) (ℓ : LTv n v) (z : ZZ 𝔉) : Differentiable ℂ fun s : ℂ => gN 𝔉 ℓ fun j => z j + s := by
  simp only [gN, eps, iL]
  refine Differentiable.mul (Differentiable.fun_finsetProd fun j _ => (differentiable_const _).mul ?_)
    (Differentiable.fun_finsetProd fun j _ => ?_)
  · simpa [mul_add, add_comm, add_left_comm, add_assoc] using differentiable_residueCard_cpow j.1 (-((lf 𝔉 ℓ j).k * (z j + 1 / 2))) (-(lf 𝔉 ℓ j).k)
  · show Differentiable ℂ ((fun x => (lf 𝔉 ℓ j).P.eval x) ∘ fun s : ℂ => ((SymplecticTransfer.qv j.1.1 : ℝ) : ℂ) ^ (-(z j + s + 1 / 2)))
    refine (Polynomial.differentiable _).comp ?_
    simpa [add_comm, add_left_comm, add_assoc] using differentiable_residueCard_cpow j.1 (-(z j + 1 / 2)) (-1)
theorem dgD {v : V E} (𝔉 : FamilyOverPlaces n v) (ℓ : LTv n v) (z : ZZ 𝔉) : Differentiable ℂ fun s : ℂ => gD 𝔉 ℓ fun j => z j + s := by
  simp only [gD, iLd]
  refine Differentiable.fun_finsetProd fun j _ => ?_
  show Differentiable ℂ ((fun x => (lf 𝔉 ℓ j).Pd.eval x) ∘ fun s : ℂ => ((SymplecticTransfer.qv j.1.1 : ℝ) : ℂ) ^ (-(1 / 2 - (z j + s))))
  refine (Polynomial.differentiable _).comp ?_
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using differentiable_residueCard_cpow j.1 (-(1 / 2 - z j)) 1
end UnitaryWhittaker.UnitaryFunctionalEquation
end
end
section
open NumberField Matrix Filter Topology LocalFactorsTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryFunctionalEquation
open UnitaryLift SymplecticTransfer.LocalZetaIntegrals
open SymplecticTransfer (NonzeroOnDiagonalLines rt IsRightInvariantSpace)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem differentiable_prod_laurent {S : Finset (V E)} {F : ∀ v : V E, FamilyOverPlaces n v} {a : ∀ v, ZZ (F v) → ℂ}
    (h : ∀ v ∈ S, Laurent (residueCardAbove v) (a v)) (z : ∀ v, ZZ (F v)) :
    Differentiable ℂ fun s : ℂ => ∏ v ∈ S, a v fun j => z v j + s :=
  Differentiable.fun_finsetProd fun v hv => ldiff (hq v) (h v hv) (z v)
theorem gammaRatioProductOne_of_lift (hn : 1 ≤ n) (hL : Loc) (hG : Glob ψ m) (hLf : Lift m σ0 ℒ) (hII : DualZetaIntegralTwoExpressions m σ0 ℒ)
    (hne : Lne m σ0 ℒ) : GammaRatioProductOne m σ0 ℒ := by
  classical
  obtain ⟨-, -, -, -, hF, -, hS, hR, -, h22a, h22b, -⟩ := hL
  obtain ⟨hPl, -, -, -, -, hWhR, hGS, -, -, -, hcv, hnv, -⟩ := hG
  intro σ 𝒲 z σ' 𝒲' z' π h1 h1' hπ p S hu hu' Λ a b a' b' H
  have hok : ∀ v : V E, IsUnramifiedAdditiveDatum (ψ.at v) := hPl.2.2.2.2.2.2.1
  have gen : ∀ w, AutomorphicRepresentationsGL.Generic (π.loc w) (ψ.loc w) := fun w => ((hGS.2.2 π hπ true).1 w).2.2
  obtain ⟨XR, hcv⟩ := hcv
  obtain ⟨WR, FR, s₀, hW, hFR, hs₀, hZ0⟩ := hnv σ π true h1.1 h1.2.1 hπ XR
  have hW' : ArchimedeanWhittakerOccurs ψ m σ' WR := hWhR σ0.re σ' σ h1'.1 h1.1 h1'.2.1 h1.2.1 h1'.2.2.2.1 h1.2.2.2.1 WR hW
  obtain ⟨sy, Zs, ⟨Xs, hsy⟩, hII⟩ := hII π hπ p S WR FR hFR
  obtain ⟨gn, gd, dn, dd, n0, d0, hRS⟩ := hLf.rs π hπ
  have hZ := exists_re_lt_ZR_mul_sy_ne_zero_and_ne_zero ((hcv σ π true WR FR h1.1 hπ hW hFR).2) hs₀ hZ0 hsy
  have side : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → Off ℒ p σ S 𝒲 → ArchimedeanWhittakerOccurs ψ m σ WR → ∀ a b : ∀ v, ZZ (p.F v) → ℂ,
      (∀ v ∈ S, IsJacquetFunctionalOverPlaces (p.F v) (ψ.at v) (Λ v) ∧ UnitaryLift.IsGamma (p.F v) (Λ v) (𝒲 v) (a v) (b v)) →
      Side (fun s => ArchimedeanZetaIntegral₂ WR FR (-s) * sy s) Zs gn gd (fun s => ∏ v ∈ S, a v fun j => p.Z v j + s)
        (fun s => ∏ v ∈ S, b v fun j => p.Z v j + s)
        (fun s => ∏ v ∈ S, gN (p.F v) (ℒ.at σ v) fun j => p.Z v j + s)
        (fun s => ∏ v ∈ S, gD (p.F v) (ℒ.at σ v) fun j => p.Z v j + s) ∧
      ∀ v ∈ S, ∃ s : ℂ, a v (fun j => p.Z v j + s) ≠ 0 := by
    intro σ 𝒲 z h1 hu hW a b hG
    have : ∀ v, ∃ (W : LocalOddUnitary n v → ℂ) (f' : ZZ (p.F v) → LocalEvenUnitary n v → FnL n v) (Dv : ZZ (p.F v) → ℂ) (k : ℕ)
        (r : Fin k → ZZ (p.F v) → ℂ) (f : Fin k → ZZ (p.F v) → LocalEvenUnitary n v → FnL n v) (c : ℂ) (X : ℝ), v ∈ S →
        (IsJacquetFunctionalOverPlaces (p.F v) (ψ.at v) (Λ v) ∧ W ∈ 𝒲 v ∧ FlatSec (p.F v) (Λ v) true f' ∧
          (∀ x, f' (p.Z v) x ∈ UV ψ π true v) ∧ IsIntertwiningExpansion₂ (p.F v) (Λ v) true f' Dv r f) ∧ c ≠ 0 ∧
        (∀ s : ℂ, EvenUnitaryZetaIntegral W (f' fun j => p.Z v j + s) = c) ∧
        ∀ s : ℂ, X < s.re → b v (fun j => p.Z v j + s) * ∑ l, r l (fun j => p.Z v j + s) *
          EvenUnitaryZetaIntegral W (f l fun j => p.Z v j + s) = a v (fun j => p.Z v j + s) * Dv (fun j => p.Z v j + s) * c := fun v => by
      by_cases hv : v ∈ S
      · have hΛ := (hG v hv).1
        have fl := fun du => (hF E n v (ψ.at v) hn (hok v) (p.F v) (𝒲 v)).2 (Λ v) hΛ du
        have api : FlatFamilyAndSectionProperties (ψ.at v) (p.F v) (Λ v) := fun du =>
          ⟨fl du, hS E n v (ψ.at v) hn (hok v) (p.F v) (𝒲 v) (Λ v) fl du⟩
        have wm := h1.2.2.1.1 v
        obtain ⟨W, hW, f', c, hf', hP, c0, hc⟩ := h22b E n v (ψ.at v) hn (hok v) (p.F v) (𝒲 v) wm (Λ v) api true
          (p.Z v) (UV ψ π true v) (localWhittakerSpace_le_whittakerModelOverPlaces p v) (localWhittakerSpace_ne_bot gen v) (rightInvariant_localWhittakerSpace₂ v)
        obtain ⟨Dv, k, r, f, hM⟩ := hR E n v (ψ.at v) hn (hok v) (p.F v) (𝒲 v) (Λ v) api true f' hf'
        obtain ⟨θ, hθ, hE⟩ := hLf.exp σ 𝒲 z h1 v
        have Z := localZetaRationality_of_exponent_bound (h22a E n v (ψ.at v) hn (hok v) (p.F v) (𝒲 v)) (le_max_right θ 0) wm
          (exponent_bound_mono hE (le_max_left θ 0)) hΛ api
        obtain ⟨X, hX⟩ := gamma_identity_along_line Z (max_lt hθ (by norm_num)) (hG v hv).2 hf' hM hW fun s => (hc s).2
        exact ⟨W, f', Dv, k, r, f, c, X, fun _ => ⟨⟨hΛ, hW, hf', hP, hM⟩, c0, fun s => (hc s).2, hX⟩⟩
      · exact ⟨0, 0, 0, 0, 0, 0, 0, 0, fun h => absurd h hv⟩
    choose W f' Dv k r f c X hd using this
    obtain ⟨D, II, X1, Bad, dD, D0, dII, hB, e1, e2⟩ := hII σ 𝒲 z h1 hu hW Λ W f' Dv k r f fun v hv => (hd v hv).1
    obtain ⟨R, A, B, X2, dR, R0, dA, dB, e3, e4⟩ := hRS σ 𝒲 z h1 p S hu
    obtain ⟨X3, hX3⟩ := hne π p σ 𝒲 z S hπ h1 hu
    obtain ⟨X4, hX4⟩ := (S.finite_toSet.image X).bddAbove
    have hb : (⋃ v ∈ S, {s : ℂ | Dv v (fun j => p.Z v j + s) = 0}).Countable :=
      S.countable_toSet.biUnion fun v hv => SymplecticTransfer.GlobalIntertwining.zeros_count (ldiff (hq v) (hd v hv).1.2.2.2.2.1 _)
        (Function.ne_iff.2 ((hd v hv).1.2.2.2.2.2.1 _))
    have B0 : B ≠ 0 := fun hB0 => R0 (SymplecticTransfer.LF.eq_of_half dR (differentiable_const 0) (-1) (max X2 X3) (by norm_num)
      fun t ht => by
        have h2 : X2 < (-t).re := by simp only [Complex.neg_re]; linarith [le_max_left X2 X3]
        have h3 : X3 < (-t).re := by simp only [Complex.neg_re]; linarith [le_max_right X2 X3]
        have e := (e3 (-t) h2).2
        rw [neg_neg, hB0, Pi.zero_apply] at e
        exact (mul_eq_zero.1 e.symm).resolve_right (hX3 (-t) h3).2)
    set Xa := max X1 (max X2 (max X3 X4)) with hXa
    have m1 : X1 ≤ Xa := le_max_left _ _
    have m2 : X2 ≤ Xa := (le_max_left _ _).trans (le_max_right _ _)
    have m4 : X4 ≤ Xa := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hl : ∀ s : ℂ, s.re < -Xa → II s * R s = D s * (ArchimedeanZetaIntegral₂ WR FR (-s) * sy s) * (∏ v ∈ S, c v) * B s := by
      intro s hs
      have e := (e3 (-s) (by simp only [Complex.neg_re]; linarith)).2
      rw [neg_neg] at e
      rw [e1 s (by linarith), Finset.prod_congr rfl fun v hv => (hd v hv).2.2.1 s, e]
      unfold LSd; ring
    have hr : ∀ s : ℂ, Xa < s.re → s ∉ Bad ∪ ⋃ v ∈ S, {s : ℂ | Dv v (fun j => p.Z v j + s) = 0} →
        II s * R s * (∏ v ∈ S, b v fun j => p.Z v j + s) =
          D s * Zs s * A s * (∏ v ∈ S, a v fun j => p.Z v j + s) * ∏ v ∈ S, c v := by
      intro s hs hb'
      have a1 := e2 s (by linarith) fun h => hb' (Or.inl h)
      have a2 := (e3 s (by linarith)).1
      have a3 := Finset.prod_congr (s₁ := S) rfl fun v hv => (hd v hv).2.2.2 s (by linarith [hX4 ⟨v, hv, rfl⟩])
      simp only [Finset.prod_mul_distrib] at a3
      refine mul_left_cancel₀ (a := ∏ v ∈ S, Dv v fun j => p.Z v j + s) (Finset.prod_ne_zero_iff.2
        fun v hv h => hb' (Or.inr (Set.mem_biUnion hv h))) ?_
      rw [a2]
      unfold PartialLFunctionProduct at a1
      linear_combination (R s * ∏ v ∈ S, b v fun j => p.Z v j + s) * a1 +
        R s * D s * Zs s * (∏' v : {v // v ∉ S}, (iL (p.F v.1) (ℒ.at σ v.1) fun j => s + 1 / 2 + p.Z v.1 j)⁻¹) * a3
    refine ⟨⟨II, D, A, B, R, ∏ v ∈ S, c v, Xa, _, dII, dD, dA, dB, dR, D0, B0,
      Finset.prod_ne_zero_iff.2 fun v hv => (hd v hv).2.1, hB.union hb, fun s hs => hl s hs,
      fun s hs hb' => hr s hs hb', e4⟩, fun v0 hv0 => ?_⟩
    by_contra ha
    push Not at ha
    obtain ⟨t, t1, t2, t3⟩ := hZ (fun s => D s * B s) (dD.mul dB)
      (SymplecticTransfer.LF.mul_ne dD dB (Function.ne_iff.1 D0) (Function.ne_iff.1 B0)) Xa
    have UniformWeightSurfaceGroups : II t ≠ 0 := fun h0 => by
      have e := hl t t1
      rw [h0, zero_mul] at e
      have hc0 : ∏ v ∈ S, c v ≠ 0 := Finset.prod_ne_zero_iff.2 fun v hv => (hd v hv).2.1
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul t3) t2) hc0) (right_ne_zero_of_mul t3) e.symm
    have lb := (hG v0 hv0).2
    have hzb : {s : ℂ | b v0 (fun j => p.Z v0 j + s) = 0}.Countable :=
      SymplecticTransfer.GlobalIntertwining.zeros_count (ldiff (hq v0) lb.2.1 _) (Function.ne_iff.2 (lb.2.2.1 _))
    obtain ⟨s1, hs1⟩ := ((hb.union hzb).dense_compl ℝ).nonempty
    have dP : Differentiable ℂ fun s : ℂ => (∏ v ∈ S, Dv v fun j => p.Z v j + s) * b v0 (fun j => p.Z v0 j + s) :=
      (Differentiable.fun_finsetProd fun v hv => ldiff (hq v) (hd v hv).1.2.2.2.2.1 (p.Z v)).mul (ldiff (hq v0) lb.2.1 _)
    refine SymplecticTransfer.LF.mul_ne dII dP ⟨t, UniformWeightSurfaceGroups⟩ ⟨s1, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v hv h =>
      hs1 (Or.inl (Set.mem_biUnion hv h))) fun h => hs1 (Or.inr h)⟩
      (eq_off (dII.mul dP) (differentiable_const 0) 1 Xa one_ne_zero (hB.union hb) fun s hs hb' => ?_)
    rw [one_mul] at hs
    have a1 := e2 s (by linarith) fun h => hb' (Or.inl h)
    have g := (hd v0 hv0).2.2.2 s (by linarith [hX4 ⟨v0, hv0, rfl⟩])
    rw [ha s, zero_mul, zero_mul] at g
    rw [← Finset.mul_prod_erase S (fun v => ∑ l, r v l (fun j => p.Z v j + s) * EvenUnitaryZetaIntegral (W v) (f v l fun j => p.Z v j + s)) hv0] at a1
    show II s * ((∏ v ∈ S, Dv v fun j => p.Z v j + s) * b v0 (fun j => p.Z v0 j + s)) = 0
    linear_combination b v0 (fun j => p.Z v0 j + s) * a1 + D s * Zs s * PartialLFunctionProduct ℒ p σ S s *
      (∏ v ∈ S.erase v0, ∑ l, r v l (fun j => p.Z v j + s) * EvenUnitaryZetaIntegral (W v) (f v l fun j => p.Z v j + s)) * g
  obtain ⟨s1, a1⟩ := side σ 𝒲 z h1 hu hW a b fun v hv => ⟨(H v hv).1, (H v hv).2.1⟩
  obtain ⟨s2, a2⟩ := side σ' 𝒲' z' h1' hu' hW' a' b' fun v hv => ⟨(H v hv).1, (H v hv).2.2⟩
  refine ⟨fun v hv => ⟨a1 v hv, a2 v hv⟩, fun s => ?_⟩
  have := cross s1 s2 hZ dn n0 (differentiable_prod_laurent (fun v hv => (H v hv).2.1.1) _) (differentiable_prod_laurent (fun v hv => (H v hv).2.1.2.1) _)
    (Differentiable.fun_finsetProd fun v _ => dgN _ _ _) (Differentiable.fun_finsetProd fun v _ => dgD _ _ _)
    (differentiable_prod_laurent (fun v hv => (H v hv).2.2.1) _) (differentiable_prod_laurent (fun v hv => (H v hv).2.2.2.1) _)
    (Differentiable.fun_finsetProd fun v _ => dgN _ _ _) (Differentiable.fun_finsetProd fun v _ => dgD _ _ _) s
  simpa only [Finset.prod_mul_distrib] using this
end UnitaryWhittaker.UnitaryFunctionalEquation
end
end
section
set_option linter.unusedVariables false
namespace UnitaryWhittaker
theorem t32 (hLne : PartialLFunctionNonvanishing) : GammaRatioProductOneAll := fun hB hL hJS E _ _ _ n κ ψ m σ0 ℒ hU hn hG hLf hII =>
  UnitaryFunctionalEquation.gammaRatioProductOne_of_lift hn hL hG hLf hII (hLne hB hL hJS E n κ ψ m σ0 ℒ hU hn hG hLf)
end UnitaryWhittaker
end
