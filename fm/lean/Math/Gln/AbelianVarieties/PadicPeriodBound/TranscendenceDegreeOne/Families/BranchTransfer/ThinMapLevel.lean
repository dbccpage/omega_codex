import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.BranchTransfer.BlockMatrices
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.OnCover
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.MatricesOfFunctions

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Tf
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx)
open JetTheory (NameSampleSpace Ren nm)
open MumfordTateTateForms.AW (VI)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {v : Win c.F} {j : ℕ} {y : Lt}
section
variable {R R' : Type} [CommRing R] [CommRing R']
theorem at_eq {α α' : y.σ g δ} : y.at (c.J j) α = y.at _ α' ↔ α = α' := ⟨fun h => Subtype.ext (congrArg Prod.fst h), congrArg _⟩
theorem aff_id {L C : Type} [Fintype L] [DecidableEq L] (f : R' →+* R) (a a' : Matrix L L R) (b : Matrix L C R') (t) :
    .lin a * .lin a' * Aff.map f ⟨1, b⟩ = (⟨1, (.lin a * .lin a' : Aff L C R).a * b.map f - t⟩ * ⟨1, t⟩ * (.lin a * .lin a') : Aff L C R) :=
  Aff.ext (by simp [Aff.map]) (by simp [Aff.map, Aff.lin])
theorem can {P : Type} [Fintype P] [DecidableEq P] {t m m' m₁ : Matrix P P R} {s : R} (z : t * m = s • m') (u : m * m₁ = 1) (y x) : t y x = s * (m' * m₁) y x := by
  rw [← Matrix.mul_one t, ← u, ← Matrix.mul_assoc, z, Matrix.smul_mul]; rfl
theorem onL_map (f : R →+* R') (t) : Aff.map f (onL (c := c) j y t) = onL j y fun x x' => f (t x x') :=
  Aff.ext (Matrix.ext fun _ _ => by simp [onL, Aff.map, Aff.lin, arr, Matrix.one_apply, apply_ite f]) (Matrix.map_zero _ f.map_zero)
theorem thin_map_level_lemma (u : R) : onL (c := c) j y (fun x x' => if x = x' then u else 0) = .lin (diagonal fun x => if yR c y j x then u else 1) := by
  refine congrArg Aff.lin (Matrix.ext fun x x' => ?_)
  by_cases h : x = x'
  · subst h; by_cases e : yR c y j x
    · simp [arr, e, e.1, e.2]
    · simp only [Matrix.add_apply, one_apply_eq, arr, diagonal_apply_eq, if_neg e]; rw [if_neg fun a => e ⟨a.1, a.2.2.1⟩, add_zero]
  · rw [Matrix.add_apply, one_apply_ne h, diagonal_apply_ne _ h, arr, zero_add]
    split_ifs with a b
    · exact (h (Prod.ext b (a.2.2.1.trans a.2.2.2.symm))).elim
    all_goals simp [*]
theorem onL_inv {u u' : R} (h : u' * u = 1) : .lin (diagonal fun x => if yR c y j x then u' else 1) * onL (c := c) j y (fun x x' => if x = x' then u else 0) = 1 := by
  rw [thin_map_level_lemma, ← Aff.lin.map_mul, diagonal_mul_diagonal, ← Aff.lin.map_one, ← diagonal_one]
  exact congrArg (fun f => Aff.lin (diagonal f)) (funext fun x => by split_ifs; exacts [h, one_mul _])
theorem onL_row (t) (α : y.σ g δ) (w : c.LevelRowIndex j → R) : ∑ x, (onL (c := c) j y t).a (y.at _ α) x * w x = ∑ α' : y.σ g δ, t α.1 α'.1 * w (y.at _ α') := by
  refine (Fintype.sum_of_injective _ (fun _ _ => at_eq.1) _ _ (fun x h => ?_) fun α' => ?_).symm
  · have : ¬yR c y j x := fun a => let ⟨α, e⟩ := a.ex; h ⟨α, e.symm⟩
    exact (congrArg (· * _) (isBlock_one_add_arrowMatrix _ _ _ fun e => this (e ▸ blockRelation_at α))).trans (zero_mul _)
  · simp [onL, Aff.lin, arr, Matrix.one_apply, Lt.at, α.2, α'.2]
end
variable {s : c.NodeClassWithJet} {W : Set Ax} {m m' h : ℕ → ℕ} {r : s.JetGridPresentation W m m' h} {N : c.PartialDegreeName c.V c.σU} {i : ℕ} {D₀ : NodeJetData Φ K s.z} {𝒥 : BranchDataOverField r i D₀}
abbrev kB {P : Type} [DecidableEq P] (B : Matrix (c.β.ι j) (c.β.ι j) (PS n K)) : Matrix (P × c.β.ι j) (P × c.β.ι j) (Aj Ax n K) := (1 : Matrix P P _) ⊗ₖ B.map MvPolynomial.C
theorem oneKroneckerConst_mul_apply {P α : Type} [Fintype P] [DecidableEq P] (B) (t : Matrix (P × c.β.ι j) α _) (y x) : (kB B * t : Matrix _ _ _) y x = ∑ b, .C (B y.2 b) * t (y.1, b) x := by
  simp [Matrix.mul_apply, sum_prod_type, Matrix.one_apply]
theorem mul_oneKroneckerConst_apply {P α : Type} [Fintype P] [DecidableEq P] (B) (t : Matrix α (P × c.β.ι j) _) (y x) : (t * kB (P := P) B : Matrix _ _ _) y x = ∑ b, t y (x.1, b) * .C (B b x.2) := by
  simp [Matrix.mul_apply, sum_prod_type, Matrix.one_apply]
variable (s i j) in
abbrev th : c.LevelAffineMap j (Aj Ax n K) := ⟨1, ∑ α, single ((Uz δ).at _ α) ((), Fin.ofNat _ i) (.C (s.f α))⟩
section
variable {L : Lcl (K := K) (v j)} {E : JetsIntegralAt L D₀} (o : IntegralFormWithFrobenius 𝒥 j E) {P : Type} [Fintype P]
theorem isUnit_oneKroneckerConst [DecidableEq P] : IsUnit (kB (P := P) o.B) := let ⟨u, e⟩ := o.up.2.2.2.1.exists_right_inv
  .of_mul_eq_one (kB u) (by rw [← mul_kronecker_mul, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, one_kronecker_one])
theorem oneKroneckerConst_mul_eq_integral [DecidableEq P] (e t) : kB o.B * xI (𝒥.D j) P e t = xI (o.D.map L.O.subtype) P e t := by
  ext1 y x
  rw [oneKroneckerConst_mul_apply, xI, o.up.1, show (o.D.map L.O.subtype).U = _ from o.up.2.2.2.2.2.1, Matrix.mul_apply, map_sum, Finset.sum_mul]
  simp only [xI]; split_ifs <;> simp [mul_assoc]
theorem oneKroneckerConst_intertwines [DecidableEq (c.Fx.ι j × P)] (τ : Matrix P P _) : sI (o.D.map L.O.subtype) τ * kB o.B = kB o.B * sI (𝒥.D j) τ := by
  ext1 y x
  have := congrArg (fun t => MvPolynomial.C (σ := Ax) (t y.2 x.2) * (if br x.2 then τ else 1) y.1.2 x.1.2) (o.up.2.2.2.2.2.2.1 ((c.eF j x.1.1)⁻¹ * c.eF j y.1.1))
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul] at this
  rw [oneKroneckerConst_mul_apply, mul_oneKroneckerConst_apply]
  simp only [sI, ← mul_assoc]
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) this
  by_cases u : br b ↔ br x.2
  · rw [u, mul_right_comm]; rfl
  · simp [o.up.2.2.2.2.1 _ _ u]
end
theorem datumMatrix_one_commute_via {P : Type} [Fintype P] (t) (T : Matrix P P (c.cov.S j)) :
    sI (𝒥.D j) 1 * via (𝒥.Ψ j t) ((1 : Matrix (c.Fx.ι j) _ _) ⊗ₖ T) = via (𝒥.Ψ j t) ((1 : Matrix (c.Fx.ι j) _ _) ⊗ₖ T) * sI (𝒥.D j) 1 := by
  ext1 y x
  have := congrFun₂ (((𝒥.is j).2.2.2.2.1.idm.2 ((c.eF j x.1.1)⁻¹ * c.eF j y.1.1)).2.1 t ⟨T y.1.2 x.1.2, trivial⟩).eq y.2 x.2
  rw [Matrix.mul_apply, sum_prod_type, Finset.sum_eq_single (x.1.1, y.1.2) (fun z _ e => Finset.sum_eq_zero fun b _ => ?_) (by simp),
    Matrix.mul_apply, sum_prod_type, Finset.sum_eq_single (y.1.1, x.1.2) (fun z _ e => Finset.sum_eq_zero fun b _ => ?_) (by simp)]
  · simpa [sI, via, Matrix.mul_apply] using this
  · by_cases u : y.1.1 = z.1
    · simp [sI, one_apply_ne fun a : z.2 = x.1.2 => e (Prod.ext u.symm a)]
    · simp [via, one_apply_ne u]
  · by_cases u : z.1 = x.1.1
    · simp [sI, one_apply_ne fun a : y.1.2 = z.2 => e (Prod.ext u a.symm)]
    · simp [via, one_apply_ne u]
theorem branch_entry_mul {ε : RegK Φ K →+* c.cov.S j} (e : ∀ x, ε x = c.em j x) (t F x b) {b'} (u : br b') : 𝒥.Ψ j t (F * ε x) b b' = 𝒥.Ψ j t F b b' * .C (D₀.s x) := by
  have I := (𝒥.is j).2.2.2.2.1
  rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single b' (fun z _ a => ?_) (by simp), e]
  · exact congrArg _ ((I.reg t x trivial _ _ u).trans (if_pos rfl))
  · rw [e]; by_cases w : br z
    · exact (congrArg _ ((I.reg t x trivial _ _ w).trans (if_neg a))).trans (mul_zero _)
    · exact (congrArg _ (I.blk t ⟨_, trivial⟩ _ _ (by simp [u, w]))).trans (mul_zero _)
theorem branch_map_mul_eq_smul {ε : RegK Φ K →+* c.cov.S j} (e : ∀ x, ε x = c.em j x) (t b) {b'} (u : br b') {P : Type} [Fintype P] {T : Matrix P P _} {M M' : Matrix P P _} {f : c.cov.S j}
    (q : T * M.map ε = f • M'.map ε) : T.map (𝒥.Ψ j t · b b') * M.map (MvPolynomial.C.comp D₀.s) = 𝒥.Ψ j t f b b' • M'.map (MvPolynomial.C.comp D₀.s) := Matrix.ext fun y x => by
  have := congrArg (fun M => 𝒥.Ψ j t (M y x) b b') q
  simp only [Matrix.mul_apply (M := T), map_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, branch_entry_mul e _ _ _ _ u] at this
  exact this
theorem thru₀ {ε : RegK Φ K →+* c.cov.S j} (e : ∀ x, ε x = c.em j x) (t) {P : Type} [Fintype P] [d : DecidableEq P] {T : Matrix P P _} {M M' : Matrix P P _} {f : c.cov.S j}
    (q : T * M.map ε = f • M'.map ε) {M₁ τ τ' τ'' : Matrix P P _} (u : M.map (MvPolynomial.C.comp D₀.s) * M₁ = 1)
    (w : τ * (M'.map (MvPolynomial.C.comp D₀.s) * M₁) = M'.map (MvPolynomial.C.comp D₀.s) * M₁ * (τ' * τ'')) : sI (𝒥.D j) τ * via (𝒥.Ψ j t) ((1 : Matrix (c.Fx.ι j) _ _) ⊗ₖ T) =
      via (𝒥.Ψ j t) ((1 : Matrix (c.Fx.ι j) _ _) ⊗ₖ T) * (sI (𝒥.D j) τ' * dE br ((1 : Matrix (c.Fx.ι j) _ _) ⊗ₖ τ'') 1) := by
  obtain rfl : d = Classical.decEq _ := Subsingleton.elim _ _
  rw [sheetInclusion_mul_piecewiseDiagonal, ← Matrix.one_mul τ, ← Matrix.one_mul (τ' * _), ← sheetInclusion_mul_piecewiseDiagonal, ← sheetInclusion_mul_piecewiseDiagonal, ← Matrix.mul_assoc, ← datumMatrix_one_commute_via, Matrix.mul_assoc, Matrix.mul_assoc]
  refine congrArg _ (piecewiseDiagonal_comm _ (G := (1 : Matrix (c.Fx.ι j) _ _) ⊗ₖ (M'.map (MvPolynomial.C.comp D₀.s) * M₁)) (f := 𝒥.Ψ j t f)
    (fun y x a => (𝒥.is j).2.2.2.2.1.blk t ⟨_, trivial⟩ _ _ a) (fun y x a => ?_) (by rw [← mul_kronecker_mul, ← mul_kronecker_mul, w]))
  have z := can (branch_map_mul_eq_smul (𝒥 := 𝒥) e t y.2 a q) u y.1.2 x.1.2
  generalize M'.map (MvPolynomial.C.comp D₀.s) * M₁ = G at z ⊢
  by_cases w : y.1.1 = x.1.1
  · rw [via, kroneckerMap_apply, kroneckerMap_apply, w, one_apply_eq, one_apply_eq, one_mul, one_mul]; exact z
  · simp only [via, kroneckerMap_apply, one_apply_ne w, zero_mul, mul_zero, map_zero, Matrix.zero_apply]
theorem tau_thru {R : Type} [CommRing R] {h : c.LevelAffineMap j (Rc.Wt v j R)} {G G' w : ℕ → c.LevelAffineMap j R} {t} (e : ∀ a, G' a * G a * Aff.map (WittVector.ghostComponent a) h = w a * t * (G' a * G a)) :
    tauM v j h * (gamM v j R * affM v j G * affM v j G') = gamM v j R * affM v j G * affM v j G' * (tq v j t * affM v j w) := by
  rw [Matrix.mul_assoc (gamM v j R), ← affM_mul, ← Matrix.mul_assoc, tauM_gamM, tq, ← affM_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← affM_mul, ← affM_mul]
  exact congrArg (fun z => _ * affM v j z) (funext e)
theorem thru {ε : RegK Φ K →+* c.cov.S j} (e : ∀ x, ε x = c.em j x) {T} {φ : ℕ → LetterRow g δ → LetterRow g δ → RegK Φ K} {u : ℕ → RegK Φ K} {f : c.cov.S j} (U : ∀ a < 2 * k, IsUnit (D₀.s (u a)))
    (q : T * affM v j (fun a => onL j (Uz δ) fun x x' => if x = x' then ε (u a) else 0) = f • (gamM v j _ * affM v j fun a => onL j (Uz δ) fun x x' => ε (φ a x x'))) (t b) :
    ∃ w : ℕ → Matrix (c.LevelRowIndex j) (c.toRc.Co j) (Aj Ax n K), sI (𝒥.D j) (tauM v j ⟨1, b⟩) * via (𝒥.Ψ j t) ((1 : Matrix (c.Fx.ι j) _ _) ⊗ₖ T) =
      via (𝒥.Ψ j t) ((1 : Matrix (c.Fx.ι j) _ _) ⊗ₖ T) * (sI (𝒥.D j) (tq v j (th j s i)) * dE br ((1 : Matrix (c.Fx.ι j) _ _) ⊗ₖ affM v j fun a => ⟨1, w a⟩) 1) ∧
      ∀ a < 2 * k, ∀ (α : c.σU) (x : c.toRc.Co j), ∃ z, w a ((Uz δ).at _ α) x = z * (∑ α' : c.σU, .C (D₀.s (φ a α.1 α'.1)) * WittVector.ghostComponent a (b ((Uz δ).at _ α') x) -
        if x = ((), Fin.ofNat _ i) then .C (D₀.s (u a) * s.f α) else 0) := by
  let χ : RegK Φ K →+* Aj Ax n K := MvPolynomial.C.comp D₀.s
  let ui : ℕ → Aj Ax n K := fun a => .C (Ring.inverse (D₀.s (u a)))
  have I : ∀ a < 2 * k, ui a * χ (u a) = 1 := fun a l => (map_mul _ _ _).symm.trans (by rw [Ring.inverse_mul_cancel _ (U a l), map_one])
  let Ui : ℕ → c.LevelAffineMap j _ := fun a => .lin (diagonal fun x => if yR c (Uz δ) j x then ui a else 1)
  let Ph : ℕ → c.LevelAffineMap j _ := fun a => onL j (Uz δ) fun x x' => χ (φ a x x')
  refine ⟨fun a => (Ui a * Ph a).a * b.map (WittVector.ghostComponent a) - (th j s i).b, ?_, fun a l α x => ⟨ui a, ?_⟩⟩
  · have m₁ : ∀ {R : Type} [CommRing R] (f : RegK Φ K →+* R), (affM v j fun a => onL (c := c) j (Uz δ) fun x x' => if x = x' then u a else 0).map f =
        affM v j fun a => onL j (Uz δ) fun x x' => if x = x' then f (u a) else 0 := fun f => (affM_map v j f _).trans (by simp only [onL_map, apply_ite f, map_zero])
    have m₂ : ∀ {R : Type} [CommRing R] (f : RegK Φ K →+* R), (gamM v j _ * affM v j fun a => onL (c := c) j (Uz δ) (φ a)).map f =
        gamM v j _ * affM v j fun a => onL j (Uz δ) fun x x' => f (φ a x x') := fun f => by rw [Matrix.map_mul, gamM_map, affM_map]; simp only [onL_map]
    refine thru₀ e t ((congrArg (T * ·) (m₁ ε)).trans (q.trans (congrArg (f • ·) (m₂ ε).symm))) (M₁ := affM v j Ui) ?_ ?_
    · rw [m₁, ← affM_mul]; exact (affM_congr v j (g' := 1) fun a l => onL_inv (I a l)).trans (affM_one v j)
    · rw [m₂]; exact tau_thru fun a => aff_id _ _ _ _ _
  · beta_reduce
    rw [Matrix.sub_apply, Aff.mul_a, Matrix.mul_assoc, show (Ui a).a = diagonal _ from rfl, diagonal_mul, if_pos (blockRelation_at α), Matrix.mul_apply, onL_row, mul_sub]
    refine congrArg₂ _ rfl ?_
    split_ifs with w
    · rw [map_mul, ← mul_assoc, show ui a * .C _ = 1 from I a l]; simp [Matrix.sum_apply, single, at_eq, w]
    · dsimp only; rw [mul_zero, Matrix.sum_apply]; exact Finset.sum_eq_zero fun _ _ => if_neg fun a : _ ∧ _ => w (Eq.symm a.2)
theorem rw_z {z} (e : ∀ u, (z u : ℕ) = 0) (α : c.σU) : rw 0 j (α, z) = (Uz δ).at _ α := by simp [rw, lex, finPiFinEquiv_apply, e, Lt.at]
variable {T D a a₀ q} (ς : Sc 𝒥 v T D a a₀ q)
def Lvl (j : ℕ) (x : c.NodeFrameData j K × Matrix (c.β.ι j) (c.β.ι j) (PS n K) × ((Ax → ℕ) → Matrix ((P v).ι j) ((P v).ι j) (Aj Ax n K) × (ℕ → Matrix (c.LevelRowIndex j) (c.toRc.Co j) (Aj Ax n K)))) : Prop :=
  (∀ z, ReducesProjectivelyTo v j (xv (ς.p.e j) (r.a.e j) (ς.o.e j) z (xI x.1 ((FrameProductIndex v).ι j) (a.e j))) (xv _ _ _ z (xI (ς.Dk j) _ _))) ∧
  ReducesProjectivelyTo v j (bm (ς.p.e j) (r.a.e j) (ς.o.e j) fun t => sI x.1 (x.2.2 t).1) (bm _ _ _ fun t => sI (ς.Dk j) (ς.τ j t)) ∧ IsUnit (kB (P := (FrameProductIndex v).ι j) x.2.1) ∧ ∀ t,
    kB x.2.1 * xI (𝒥.D j) ((FrameProductIndex v).ι j) (a.e j) t = xI x.1 _ _ t ∧ sI x.1 (x.2.2 t).1 * (kB x.2.1 * via (𝒥.Ψ j t) (onP v T j)) =
      kB x.2.1 * via (𝒥.Ψ j t) (onP v T j) * (sI (𝒥.D j) (tq v j (th j s i)) * dE br ((1 : Matrix (c.Fx.ι j) _ _) ⊗ₖ affM v j fun b => ⟨1, (x.2.2 t).2 b⟩) 1) ∧
    ∀ b < 2 * k, ∀ (α : c.σU) y, (x.2.2 t).2 b ((Uz δ).at _ α) y ∈ Ideal.span (Set.range fun u => auxiliaryJetCoordinate (c := c) K (m j / 2) u ^ pw v b j)
theorem lv : ∀ᶠ j in c.UU, ∃ x, Lvl ς j x := by
  filter_upwards [ς.ok.2.2.2.2.2.2.2.2.2] with j ⟨π, L, E, o, d, ε, _, φ, u, f, e, _, U, q, w⟩
  have z := fun t => (w t (fun _ => ⟨0, by have := c.pos; omega⟩) fun _ => rfl).2
  choose B b b' using z
  let β : (Ax → ℕ) → Matrix (c.LevelRowIndex j) (c.toRc.Co j) (Wt v j (Aj Ax n L.O)) := fun t x y => if y = ((), Fin.ofNat _ i) then
    if h : yR c (Uz δ) j x then B t ⟨_, h.1⟩ else (ς.π j x).elim 0 (bW r v o.D t) else 0
  choose w₁ w₂ w₃ using fun t => thru (𝒥 := 𝒥) e U q t ((β t).map (WittVector.map (mA L.O.subtype)))
  have k' : ∀ {R : Type} [CommRing R] (f : L.O →+* R) t, (tauM v j ⟨1, β t⟩).map (mA f) = tauM v j ⟨1, (β t).map (WittVector.map (mA f))⟩ := fun f t =>
    (tauM_map v j _ _).trans (congrArg _ (Aff.ext (Matrix.map_one _ (map_zero _) (map_one _)) rfl))
  refine ⟨(o.D.map L.O.subtype, o.B, fun t => (tauM v j ⟨1, (β t).map (WittVector.map (mA L.O.subtype))⟩, w₁ t)), fun z => ?_, ?_, isUnit_oneKroneckerConst o, fun t => ⟨oneKroneckerConst_mul_eq_integral o _ _, by
    rw [← Matrix.mul_assoc, oneKroneckerConst_intertwines, Matrix.mul_assoc, Matrix.mul_assoc]; exact congrArg _ (w₂ t), fun a l α y => ?_⟩⟩
  · simpa only [localColumnMatrix_map, xI_map, d] using reducesProjectivelyTo_of_local L (xv (ς.p.e j) (r.a.e j) (ς.o.e j) z (xI o.D ((FrameProductIndex v).ι j) (a.e j)))
  · suffices z : ∀ t, tauM v j ⟨1, (β t).map (WittVector.map (mA L.ρ))⟩ = ς.τ j t by
      have := reducesProjectivelyTo_of_local L (bm (ς.p.e j) (r.a.e j) (ς.o.e j) fun t => sI o.D (tauM v j ⟨1, β t⟩))
      simp only [localBlockMatrix_map, sheetInclusion_map, k', ← d, z] at this
      exact this
    intro t
    refine tauM_congr v j (fun _ _ => by rw [sub_self]; exact zero_mem _) fun x y => ?_
    simp only [Matrix.map_apply, β]
    split_ifs with _ h
    · obtain ⟨α, rfl⟩ := h.ex
      rw [(congrArg _ (rw_z (z := fun _ => ⟨0, by have := c.pos; omega⟩) (fun _ => rfl) α).symm).trans (π _), d]; exact b t α
    · cases ς.π j x <;> simp [map_wittJet, d]
    · simp
  · obtain ⟨z, e⟩ := w₃ t a l α y
    refine (congrArg (· ∈ _) e).mpr (Ideal.mul_mem_left _ _ ?_)
    by_cases h : y = ((), Fin.ofNat _ i)
    · have : ∀ α' : c.σU, β t ((Uz δ).at _ α') y = B t α' := fun α' => (if_pos h).trans (dif_pos (blockRelation_at α'))
      simp only [Matrix.map_apply, this, if_pos h, MumfordTateTateForms.AW.gh_map]
      exact b' t a l α
    · have : ∀ x, β t x y = 0 := fun _ => if_neg h
      simp only [Matrix.map_apply, this, if_neg h, map_zero, mul_zero, Finset.sum_const_zero, sub_zero, zero_mem]

end TranscendenceDegreeOne.E.Tf
