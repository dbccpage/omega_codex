import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.JetsToModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.ComplexPlace.ComplexModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodesLiftCharts

open Filter Topology Matrix Fintype NumberField MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.De
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx Tri)
open JetTheory (NameSampleSpace Ren coord iv nm)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
section
variable {b : Base} {R G 𝔞 : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] [∀ j, CommRing (𝔞 j)] {S : UltrafilterModuleSystem b R G} {ι κ ν μ : ExponentialSizeIndexSets b} {r : MatrixRingHomFamily 𝔞 R ν}
theorem kroneckerOne_indexMatrix (e : ∀ j, ι.ι j ≃ κ.ι j) : k1 ν (fun j => mx (R j) (e j) : Mat R κ ι) = fun j => mx _ ((e j).prodCongr (.refl _)) := funext fun _ => JetModuleSystems.S.functionMatrix_kronecker _
theorem copy_op_reindex (e : ∀ j, ι.ι j ≃ κ.ι j) (ρ : Rg G ν) (x : S.X ι) : S.cp ρ (S.op (fun j => mx _ (e j)) x) =
    S.op (ι := ι.mul ν) (κ := κ.mul ν) (fun j => mx _ ((e j).prodCongr (.refl _))) (S.cp ρ x) := by rw [← op_kroneckerOne_copies (quasiInvertible_of_equiv e), kroneckerOne_indexMatrix]
theorem moduleEmbedding_copy (ρ : Rg G ν) (x : S.X ι) : wV S μ (S.cp ρ x) = S.cp ρ (S.cp 1 x) := by
  have a := lw.copies_operator_compat (S := S) (ν := ν.mul μ) (ν' := μ.mul ν) (fun j q => 1 * ρ j q.1) (fun j q => ρ j q.2 * 1) _ _ (q1 (ι := ι)) (quasiInvertible_of_equiv fun _ => Equiv.prodComm _ _)
    (.of_forall fun j q' q h => by
      obtain rfl : q' = _ := by_contra fun z => h (if_neg z)
      exact (mul_one _).trans (one_mul _).symm) x
  rw [lw.op_one] at a
  refine inj (quasiInvertible_of_equiv (ι := (ι.mul μ).mul ν) (κ := ι.mul (μ.mul ν)) fun _ => Equiv.prodAssoc _ _ _) (.trans ?_ (a.trans (lw.cp_cp 1 ρ x).symm))
  simp only [Lg.one_kronecker_mapMatrix]
  exact (mm _ _ _).trans ((mm (ι := (ι.mul ν).mul μ) (κ := ι.mul (ν.mul μ)) (μ := ι.mul (μ.mul ν)) (fun _ => Equiv.prodAssoc _ _ _)
    (fun _ => (Equiv.refl _).prodCongr (Equiv.prodComm _ _)) _).symm.trans (congrArg _ (lw.cp_cp ρ 1 x)))
theorem into_hom {H : ℕ → Type} [∀ j, Group (H j)] (f : ∀ j, H j →* Matrix (ι.ι j) (ι.ι j) (R j)) {x : S.X ι} (h : ∀ γ : ∀ j, H j, S.op (fun j => f j (γ j)) x = x) :
    S.Into (RenamingMatrixPairSets.of fun j => Set.range (f j)) x x :=
  il.mono _ _ _ _ (il.stab (fun j => ((MonoidHom.inr _ _).comp (f j).toHomUnits).range) x fun γ => by
    choose s e using fun j => (γ j).2
    simp only [← e]
    exact (congrArg _ (renaming_one_apply x)).trans (h s)) (.of_forall fun j p ⟨e, s, z⟩ => Submodule.subset_span ⟨_, ⟨s, rfl⟩, Prod.ext e z.symm⟩)
abbrev sg (R : ℕ → Type) [∀ j, CommRing (R j)] (d : ∀ j, ι.ι j → ℕ) (s : ℕ → ℕ → ℤˣ) : Mat R ι ι := fun j => diagonal fun y => ((s j (d j y) : ℤ) : R j)
theorem isUnit_diagonal_signs {T α : Type} [CommRing T] [Fintype α] [DecidableEq α] (s : α → ℤˣ) : IsUnit (diagonal fun y => ((s y : ℤ) : T)) :=
  isUnit_diagonal.2 (Pi.isUnit_iff.2 fun _ => (s _).isUnit.map (Int.castRingHom _))
theorem gr_iff (u : ∀ j, IsUnit (2 : R j)) {d} {x : S.X ι} : S.gr d 1 x = x ↔ ∀ s, S.op (sg R d s) x = x := by
  refine (il.split x d).trans ⟨fun h s => fix_of h (qU (.of_forall fun _ => isUnit_diagonal_signs _)) (.of_forall fun j => ⟨rfl, fun i => (s j i : ℤ), rfl⟩), fun h => ?_⟩
  let f : ∀ j, (ℕ → ℤˣ) →* Matrix (ι.ι j) (ι.ι j) (R j) := fun j => ⟨⟨fun s => diagonal fun z => (s (d j z) : ℤ), by simp⟩, fun s t => by simp⟩
  refine il.mono _ _ _ _ (into_hom f h) (.of_forall fun j p ⟨e, t, z⟩ => ?_)
  have m : ∀ s, f j s ∈ Submodule.span (R j) {θ | (p.1, θ) ∈ (RenamingMatrixPairSets.of fun j => Set.range (f j) : RenamingMatrixPairSets R G ι ι) j} := fun s => Submodule.subset_span ⟨e, s, rfl⟩
  obtain ⟨w, hw⟩ := (u j).exists_left_inv
  change _ ∈ Submodule.span _ _
  convert sum_mem (t := Finset.univ.image (d j)) fun i _ => Submodule.smul_mem _ (t i * w) (sub_mem (m 1) (m fun i' => if i' = i then -1 else 1))
  rw [← z]
  ext y y'
  by_cases e : y = y'
  · rw [← e, Matrix.sum_apply, Finset.sum_eq_single (d j y) (fun i _ k => by simp [f, k.symm]) fun k => (k (Finset.mem_image_of_mem _ (Finset.mem_univ y))).elim]
    simp [f, mul_assoc, one_add_one_eq_two, hw]
  · simp [f, e, Matrix.sum_apply]
end
section
variable {n : ℕ} {Γ T T' V ι : Type} [Fintype Γ] [DecidableEq Γ] [CommRing T] [CommRing T'] (e : Fin n → ℕ)
variable (Γ T) in
def rN : (Γ → PS n T) →ₐ[T] Matrix (Γ × ExponentBox₅ e) (Γ × ExponentBox₅ e) T := { (blockMatrixHom (jH e) Γ).comp (diagonalRingHom Γ _) with
  commutes' := fun a => by
    change via (jH e) (diagonal fun _ => MvPowerSeries.C a) = _
    rw [← smul_one_eq_diagonal, via_smul, jetHom_C, kronecker_smul, one_kronecker_one, Algebra.algebraMap_eq_smul_one] }
theorem jetBlockDiagonal_apply (F : Γ → PS n T) (y x) : rN Γ T e F y x = if y.1 = x.1 then jm e (F y.1) y.2 x.2 else 0 := by
  change jH e (diagonal F y.1 x.1) y.2 x.2 = _
  rw [diagonal_apply]; split_ifs; exacts [rfl, by rw [map_zero]; rfl]
abbrev pmap (f : T →+* T') : (Γ → PS n T) →+* Γ → PS n T' := (MvPowerSeries.map f).compLeft Γ
theorem jetBlockDiagonal_map (f : T →+* T') (F : Γ → PS n T) : (rN Γ T e F).map f = rN Γ T' e (pmap f F) := by
  ext y x; rw [Matrix.map_apply, jetBlockDiagonal_apply, jetBlockDiagonal_apply]
  split_ifs; exacts [by rw [jm, jm, ← MvPowerSeries.coeff_map, map_mul, MvPowerSeries.map_monomial, map_one]; rfl, map_zero _]
theorem jetBlockDiagonal_eq_sum_monomial (F : Γ → PS n T) : rN Γ T e F = ∑ a : Γ × ExponentBox₅ e, MvPowerSeries.coeff (mon a.2) (F a.1) • rN Γ T e (Pi.single a.1 (.monomial (mon a.2) 1)) := by
  ext y x
  simp only [Matrix.sum_apply, Matrix.smul_apply, jetBlockDiagonal_apply, sum_prod_type]
  split_ifs
  · rw [Finset.sum_eq_single y.1 (fun σ _ h => by simp [jm, h.symm]) (by simp), jm, mul_comm, cut_ser e]
    simp [jm, mul_comm]
  · simp
theorem isUnit_of_isUnit_jetBlockDiagonal {K : Type} [Field K] (p : ∀ i, 0 < e i) {F : Γ → PS n K} (h : IsUnit (rN Γ K e F)) : IsUnit F := Pi.isUnit_iff.2 fun σ =>
  MvPowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 h).ne_zero (det_eq_zero_of_row_eq_zero (σ, fun i => ⟨0, p i⟩) fun x => by
    rw [jetBlockDiagonal_apply, jm, show mon (fun i => ⟨0, p i⟩ : ExponentBox₅ e) = 0 from Finsupp.ext fun _ => rfl, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, z, zero_mul, ite_self]))
theorem near {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] (p : ∀ i, 0 < e i) (i : Complex.I ∈ σ.range) (a : V → Γ → PS n ℂ)
    (θ : Matrix ι ι (MvPolynomial V K)) (c : ℝ) {d : MvPolynomial V K} (u : IsUnit (aeval a (d.map σ))) : ∃ a' : V → Γ → PS n K, (∀ v F, a v = pmap σ F → a' v = F) ∧ IsUnit (aeval a' d) ∧
      MumfordTateTateForms.N.Up 0 c (via (rN Γ ℂ e).toRingHom (θ.map ((aeval a).toRingHom.comp (MvPolynomial.map σ))) - (via (rN Γ K e).toRingHom (θ.map (aeval a').toRingHom)).map σ) := by
  suffices m : ∀ v, rN Γ ℂ e (a v) ∈ closure {s | ∃ F, (∀ F', a v = pmap σ F' → F = F') ∧ s = (rN Γ K e F).map σ} by
    have k := (near_unit (σ := σ) ((rN Γ ℂ e).comp (aeval a)) (d := d) (u.map (rN Γ ℂ e))).and (near_ev (σ := σ) ((rN Γ ℂ e).comp (aeval a)) θ c)
    simp only [AlgHom.comp_apply, aeval_X] at k
    obtain ⟨w, l, m⟩ := mem_closure_iff_nhds.1 (mem_closure_pi.2 fun v (_ : v ∈ Set.univ) => m v) _ k
    choose a' a₁ a₂ using fun v => m v trivial
    have e' : (fun v => ((rN Γ K e).comp (aeval a') (X v)).map σ) = w := funext fun v => by rw [a₂, AlgHom.comp_apply, aeval_X]
    refine ⟨a', a₁, isUnit_of_isUnit_jetBlockDiagonal e p (F := aeval a' d) (l.1 _ e'), ?_⟩
    convert l.2 _ e' using 2 <;> exact Matrix.ext fun _ _ => rfl
  intro v
  by_cases h : ∃ F, a v = pmap σ F
  · obtain ⟨F, h⟩ := h
    exact subset_closure ⟨F, fun F' h' => funext fun g => MvPowerSeries.ext fun β => σ.injective (congrArg (MvPowerSeries.coeff β) (congrFun (h.symm.trans h') g)), by rw [h, jetBlockDiagonal_map]⟩
  refine closure_mono ?_ (mem_cl i (rN Γ K e).range.toSubmodule (jetBlockDiagonal_eq_sum_monomial e (a v) ▸ sum_mem fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, ⟨Pi.single x.1 (.monomial (mon x.2) 1), rfl⟩, ((jetBlockDiagonal_map e σ _).trans (congrArg _ (funext fun g => ?_))).symm⟩)))
  · rintro _ ⟨_, ⟨F, rfl⟩, rfl⟩; exact ⟨F, fun F' h' => (h ⟨F', h'⟩).elim, rfl⟩
  · by_cases q : g = x.1 <;> simp [q]
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
section
variable {R 𝔞 : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, CommRing (𝔞 j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} {ι κ ν μ M : ExponentialSizeIndexSets c.b} {r : MatrixRingHomFamily 𝔞 R ν}
def eI (α β γ : Type) : (α × β) × γ ≃ (β × γ) × α := ((Equiv.prodComm _ _).prodCongr (.refl _)).trans (eV _ _ _)
theorem op_copy_induced (w : S.X M) : S.op (ι := (c.Fx.mul M).mul ν) (κ := (M.mul ν).mul c.Fx) (fun _ => mx _ (eI _ _ _)) (S.cp 1 (ind S w)) = S.cp (fun j x => c.π j (c.eF j x)) (S.cp 1 w) :=
  (congrArg _ (copy_op_reindex (ι := M.mul c.Fx) (κ := c.Fx.mul M) (fun _ => Equiv.prodComm _ _) _ _)).trans ((mm _ _ _).trans (moduleEmbedding_copy _ w))
theorem viaRepresentation_induced_iff_and_op {t : Mat 𝔞 M M} (q : S.AsymptoticMatrixCondition (vi r (o1 c.Fx t)) ∨ S.AsymptoticMatrixCondition (vi r t)) : (S.AsymptoticMatrixCondition (vi r (o1 c.Fx t)) ∧ S.AsymptoticMatrixCondition (vi r t)) ∧ ∀ w, S.op (ι := (c.Fx.mul M).mul ν) (κ := (M.mul ν).mul c.Fx)
    (fun _ => mx _ (eI _ _ _)) (S.op (vi r (o1 c.Fx t)) (S.cp 1 (ind S w))) = S.cp (fun j x => c.π j (c.eF j x)) (S.op (vi r t) (S.cp 1 w)) := by
  obtain ⟨a, f⟩ := sub (S := S) (s := vi r (o1 c.Fx t)) (t := k1 c.Fx (vi r t)) (fun _ => eI _ _ _) (fun _ => eI _ _ _)
    (fun j y x => by by_cases h : y.1.1 = x.1.1 <;> simp [via, eI, eV, one_apply, h]) (q.imp_right qk)
  exact ⟨⟨a.1, a.2.of_kron1⟩, fun w => by rw [f, op_copy_induced, op_kroneckerOne_copies a.2.of_kron1]⟩
theorem op_induced_eq_of_op_eq {t t' : Mat 𝔞 M M} (q : S.AsymptoticMatrixCondition (vi r (o1 c.Fx t))) (q' : S.AsymptoticMatrixCondition (vi r (o1 c.Fx t'))) {w w'}
    (h : S.AsymptoticMatrixCondition (vi r t) → S.AsymptoticMatrixCondition (vi r t') → S.op (vi r t) (S.cp 1 w) = S.op (vi r t') (S.cp 1 w')) :
    S.op (vi r (o1 c.Fx t)) (S.cp 1 (ind S w)) = S.op (vi r (o1 c.Fx t')) (S.cp 1 (ind S w')) :=
  inj (quasiInvertible_of_equiv (ι := (c.Fx.mul M).mul ν) (κ := (M.mul ν).mul c.Fx) fun _ => eI _ _ _) (by
    rw [(viaRepresentation_induced_iff_and_op (.inl q)).2, (viaRepresentation_induced_iff_and_op (.inl q')).2, h (viaRepresentation_induced_iff_and_op (.inl q)).1.2 (viaRepresentation_induced_iff_and_op (.inl q')).1.2])
theorem gr_ind (w : S.X M) (d : ∀ j, c.Fx.ι j → ℕ) : S.gr (ι := c.Fx.mul M) (fun j y => d j y.1) 1 (ind S w) = ind S w := by
  rw [ind, lw.gr_op (ι := M.mul c.Fx) (fun j y => d j y.2) _ 1 1 _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (quasiInvertible_of_equiv fun _ => Equiv.prodComm _ _)
    (.of_forall fun j => ⟨fun y x => ?_, fun _ _ _ => rfl⟩), lw.grading_copies_compat 0 _ 1 1 _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (by simp) fun _ _ _ => (one_mul _).trans (mul_one _).symm, lw.gr_zero]
  · rfl
  by_cases h : y = x.swap
  · subst h; simp [mx]
  · simp [mx, h]
def eA (α β γ μ : Type) : ((α × β) × γ) × μ ≃ ((α × μ) × β) × γ := (eV _ _ _).trans ((eV _ _ _).prodCongr (.refl _))
variable (S μ) in
def wA {e : BoxSides c.b c.V} (x : S.X ((ι.mul c.β).mul e.ix)) : S.X (((ι.mul μ).mul c.β).mul e.ix) :=
  S.op (ι := ((ι.mul c.β).mul e.ix).mul μ) (κ := ((ι.mul μ).mul c.β).mul e.ix) (fun _ => mx _ (eA _ _ _ _)) (S.cp 1 x)
end
theorem exists_highOrderJetData {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (e : ∀ j, V j → ℕ) (i : ℕ) (a : IsSmallAgainst c.UU (fun j => card (V j)) c.τ) (h : ∀ᶠ j in c.UU, ∀ y, e j y < c.Q j ^ i) :
    ∃ t : HighOrderJetData c.b e, ∀ j y, t.n j y = (c.τ j + 1) * (e j y + 1) := by
  refine ⟨⟨_, fun j y => by positivity, ⟨(i + 1 : ℕ) * 2, ?_⟩, squeeze_zero' (.of_forall fun j => by positivity) (c.τ_pos.mono fun j z => ?_) a.lim⟩, fun _ _ => rfl⟩
  · filter_upwards [a.lt, h, (c.τ_Q 1).lt, c.eventually_logScale_le₂, c.H₀_ge] with j a w y g e
    rw [card_pi, Nat.cast_prod, Real.log_prod fun y _ => Nat.cast_ne_zero.2 (by simp)]
    refine (Finset.sum_le_card_nsmul _ _ ((i + 1 : ℕ) * c.lg j) fun x _ => ?_).trans ?_
    · rw [Rc.lg, ← Real.log_pow, Fintype.card_fin]
      exact Real.log_le_log (by positivity) (by exact_mod_cast (Nat.mul_le_mul (show c.τ j + 1 ≤ c.Q j by simpa using Nat.succ_le_of_lt y) (show _ + 1 ≤ _ from w x)).trans_eq (pow_succ' _ _).symm)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by positivity))
      rw [nsmul_eq_mul, Finset.card_univ]
      exact (mul_le_mul (Nat.cast_le.2 a.le) (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)).trans_eq (by ring)
  · refine (Finset.sum_le_card_nsmul _ _ ((1 : ℝ) / c.τ j) fun y _ => ?_).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ]; ring)
    rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 z)]
    norm_cast; nlinarith

end TranscendenceDegreeOne.E.De
