import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.BranchTransfer
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.BranchTransfer.AdaptedFrame
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.Sheets
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.ScalarProjector
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.HurwitzSeries
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.IndexMap.BoundedSums

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc MumfordTateTateForms.LU Cx DegreeOnePointIndex
open MumfordTateTateForms (slotwiseTensorAction)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
namespace CD
theorem branchJet_isInvariantOnSheets (s : c.NodeClassWithJet) (i j) : IsInvariantOnSheets (c.X j) s.z fun σ => s.tr (true, i, 1) j ((c.eG j).symm σ) := fun r a σ => by
  have := (decomposition_group_keeps_class K₀ n g l Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1 _ (c.X j) s.z).1 δ s.e s.cls r a
  simp only [NodeClassWithJet.tr, E.Cx.θ, Equiv.apply_symm_apply, Pi.one_apply, Nat.cast_one, one_mul]
  refine Aff.ext rfl ((tens_col _ _ _ _).trans (.trans ?_ (tens_col _ _ _ _).symm))
  rw [map_mul, mul_comm ((c.X j).χ r), mul_pow, mul_smul, ← tensorProdAction_smul, ← this, ← tensorPower_mul₃, ← map_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
omit [Fact l.Prime]
def io (j : ℕ) : c.Gx.ι j ↪ c.β.ι j := ⟨fun a => (c.eβ j).symm (c.eG j a, ⟨0, (c.eβ j (Classical.arbitrary _)).2.pos⟩), fun a b e => by simpa using e⟩
theorem branchEquiv_inclusion_eq (j a) : c.eβ j (io j a) = (c.eG j a, ⟨0, (c.eβ j (Classical.arbitrary _)).2.pos⟩) := Equiv.apply_symm_apply ..
theorem branch_iff_mem_range {j} (x : c.β.ι j) : br x ↔ x ∈ Set.range (io j) :=
  ⟨fun h => ⟨(c.eG j).symm (c.eβ j x).1, (Equiv.symm_apply_eq _).2 (Prod.ext (Equiv.apply_symm_apply ..) (Fin.ext h.symm))⟩, fun ⟨_, e⟩ => by
    rw [← e, br, branchEquiv_inclusion_eq]⟩
variable {z : Φ.T} (J : JetsOnAllBranches c z 0) (j : ℕ)
theorem s_inc : J.s j * inc (io (c := c) j) (PS n K) = 1 := by ext1 a b; simp [mul_inc, J.s_eq, branchEquiv_inclusion_eq, one_apply]
include J in
theorem sh_eq {E E' : Matrix (c.Gx.ι j) (c.Gx.ι j) (PS n K)} (h : c.SheetFrameMatrix z j * E.map toC = c.SheetFrameMatrix z j * E'.map toC) : E = E' := map_inj ((J.unit j).mul_left_cancel h)
theorem sh_mul {E E' : Matrix (c.Gx.ι j) (c.Gx.ι j) (PS n K)} {d d'} (h : c.SheetFrameMatrix z j * E.map toC = diagonal d * c.SheetFrameMatrix z j) (h' : c.SheetFrameMatrix z j * E'.map toC = diagonal d' * c.SheetFrameMatrix z j) :
    c.SheetFrameMatrix z j * (E * E').map toC = diagonal (fun σ => d σ * d' σ) * c.SheetFrameMatrix z j := by
  rw [Matrix.map_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, h', ← Matrix.mul_assoc, diagonal_mul_diagonal]
theorem fr_eq (x) : ∃ f, c.iso j (.C f) = c.cov.fr j x :=
  ⟨c.inS j ⟨_, mul_mem (mul_mem (pow_mem ((c.X j).le (pol_le (bd_mem c.st))) _) ((c.fr j).b _).2) (pow_mem ((c.X j).le rawAuxFunction_mem_regular) _)⟩, ((c.iso_eq j).2 _).2.2 x rfl⟩
theorem one_j (𝒩 : NodeJetData Φ K z) (w : Ax → PS n K) (χ : c.Gx.ι j → (c.AffineMapsAtLevel j)ˣ) (E : (c.AffineMapsAtLevel j)ˣ → Matrix (c.Gx.ι j) (c.Gx.ι j) (PS n K))
    (hE : ∀ u, c.SheetFrameMatrix z j * (E u).map toC = diagonal (fun σ => if χ σ = u then 1 else 0) * c.SheetFrameMatrix z j) :
    ∃ (D : c.NodeFrameData j K) (Ψ : (Ax → ℕ) → c.cov.S j →+* Matrix (c.β.ι j) (c.β.ι j) (Aj Ax n K)) (ω : c.β.ι j → PS n K),
      (IsUnit D.U ∧ (∀ t (f : (c.X j).S), Ψ t (c.em j f) * D.U.map MvPolynomial.C = (D.U * J.M j (c.em j f)).map MvPolynomial.C) ∧ D.y = J.y₀ ∧ D.w = w ∧
        D.IsSplitFramedModule ⊤ (algebraMap _ K) 𝒩.s (fun t => (Ψ t).comp (Subring.subtype _)) ω ∧ ∀ t P, Ψ t (c.cov.y j P) = D.ev t P • 1) ∧
      (∀ t (f : (c.X j).S), (Ψ t (c.em j f)).submatrix (io j) (io j) = (J.Λ j (c.em j f)).map MvPolynomial.C) ∧
      (∀ u, D.e u = eb (io j) (E u) (if u = 1 then 1 else 0)) ∧ (∀ a y, D.U (io j a) y = J.s j a y) ∧ ∀ x ∉ Set.range (io j), ∀ y, D.U x y = (1 - J.s' j * J.s j : Matrix (c.β.ι j) (c.β.ι j) (PS n K)) x y := by
  obtain ⟨U, u₁, u₂, u₃⟩ := ex_U (io j) (J.ss j).1 (s_inc J j)
  replace u₃ := fun f => u₃ _ _ ((J.ss j).2 f).1 ((J.ss j).2 f).2
  let D : c.NodeFrameData j K := ⟨J.y₀, w, U.1, J.M j (c.cov.h j) * U⁻¹.1, fun u => eb (io j) (E u) (if u = 1 then 1 else 0)⟩
  choose F F₁ F₂ using fun t => ex_lift (σ := Ax) ((MvPolynomial.C : PS n K →+* Aj Ax n K).mapMatrix.comp ((cj U).comp ((J.M j).comp ((c.iso j).toRingHom.comp MvPolynomial.C))))
    (fun u => D.pt t (.inr u) • 1) fun u b => by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  obtain ⟨Ψ, ΨC, ΨX⟩ : ∃ Ψ : (Ax → ℕ) → c.cov.S j →+* Matrix (c.β.ι j) (c.β.ι j) (Aj Ax n K),
      (∀ t f, Ψ t (c.iso j (.C f)) = (cj U (J.M j (c.iso j (.C f)))).map MvPolynomial.C) ∧ ∀ t u, Ψ t (c.iso j (.X u)) = D.pt t (.inr u) • 1 :=
    ⟨fun t => (F t).comp (c.iso j).symm.toRingHom, fun t f => (congrArg (F t) ((c.iso j).symm_apply_apply _)).trans (F₁ t f),
      fun t u => (congrArg (F t) ((c.iso j).symm_apply_apply _)).trans (F₂ t u)⟩
  have Ψe : ∀ t (f : (c.X j).S), Ψ t (c.em j f) = (cj U (J.M j (c.em j f))).map MvPolynomial.C := fun t f => by rw [em_eq]; exact ΨC t _
  have cU : ∀ M, cj U M * U.1 = U.1 * M := fun M => Units.inv_mul_cancel_right _ _
  have sc : ∀ x : PS n K, (cj U (x • 1)).map MvPolynomial.C = (MvPolynomial.C x : Aj Ax n K) • (1 : Matrix _ _ (Aj Ax n K)) := fun x => by
    have : cj U (x • 1) = x • 1 := U.isUnit.mul_right_cancel (by rw [cU, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul])
    rw [this, smul_one_eq_diagonal, smul_one_eq_diagonal, diagonal_map (map_zero _)]
  have Ψy : ∀ t P, Ψ t (c.yK j P) = D.ev t P • 1 := fun t P => by
    rw [← Algebra.algebraMap_eq_smul_one]
    refine RingHom.congr_fun (f := (Ψ t).comp (c.yK j)) (g := (algebraMap _ _).comp (D.ev t)) (MvPolynomial.ringHom_ext (fun r => ?_) fun v => ?_) P
    all_goals rw [RingHom.comp_apply, RingHom.comp_apply, Algebra.algebraMap_eq_smul_one, NodeFrameData.ev]
    · rw [← c.iso_C, ΨC, c.iso_C, yK, J.M_y, sc, MvPolynomial.eval₂Hom_C, show J.ev j (.C r) = .C r from (J.ev j).commutes r]; rfl
    · rw [MvPolynomial.eval₂Hom_X']
      rcases v with i | u
      · rw [← c.iso_y, ← em_eq, Ψe, em_eq, c.iso_y, yK, J.M_y, sc, J.y_eq]; rfl
      · rw [← c.iso_X, ΨX]
  have cm : ∀ E' r, (∀ f, J.Λ j f * E' = E' * J.Λ j f) → ∀ t f, Commute ((eb (io j) E' r).map MvPolynomial.C) (Ψ t f) := fun E' r h t f => by
    obtain ⟨f, rfl⟩ := (c.iso j).surjective f
    induction f using MvPolynomial.induction_on with
    | C f => rw [ΨC]; exact (commute_extendByScalar _ (u₃ _).1 (u₃ _).2 (h _)).map (MvPolynomial.C : PS n K →+* Aj Ax n K).mapMatrix
    | add _ _ a a' => rw [map_add, map_add]; exact a.add_right a'
    | mul_X _ u a => rw [map_mul, map_mul, ΨX]; exact a.mul_right ((Commute.one_right _).smul_right _)
  have row : ∀ f a x, cj U (J.M j f) (io j a) x = (J.Λ j f * (inc (io (c := c) j) (PS n K))ᵀ : Matrix _ (c.β.ι j) (PS n K)) a x := fun f a x => by rw [← (u₃ f).1, inc_mul]
  refine ⟨D, Ψ, U.1 *ᵥ J.u j, ⟨U.isUnit, fun t f => ?_, rfl, rfl, ⟨fun t P _ => Ψy t _, ⟨fun t _ => ?_, fun t x _ => ?_⟩, fun t f x x' h => ?_, fun f _ => ⟨_, fun t => Ψe t f⟩,
    fun t f _ x x' h => ?_, ?_, fun h => ⟨fun h' => ?_, fun t f => cm _ _ (fun f => ?_) t _, fun x x' e => ?_⟩⟩, Ψy⟩, fun t f => ?_, fun _ => rfl, fun a y => ?_, u₂⟩
  · rw [Ψe, ← Matrix.map_mul, cU]
  · obtain ⟨m, -, h⟩ := c.h_eq j
    have := h (c.inS j (⟨_, (c.X j).le (pol_le (bd_mem c.st))⟩ ^ m * (c.fr j).h)) rfl
    refine ((congrArg (Ψ t) this.symm).trans (ΨC t _)).trans ?_
    rw [this]; exact congrArg (Matrix.map · _) (Matrix.mul_assoc ..)
  · obtain ⟨f, this⟩ := fr_eq j x
    refine (congrArg (· *ᵥ _) ((congrArg (Ψ t) this.symm).trans (ΨC t _))).trans (funext fun x' => ?_)
    rw [this]
    beta_reduce
    rw [← RingHom.map_mulVec, mulVec_mulVec, cU, ← mulVec_mulVec, J.M_u, mulVec_single_one]; rfl
  · exact blk_of (io j) _ (cm 1 0 (fun _ => by rw [Matrix.mul_one, Matrix.one_mul]) t _) (by rwa [← branch_iff_mem_range, ← branch_iff_mem_range])
  · obtain ⟨a, rfl⟩ := (branch_iff_mem_range x).1 h
    have e : J.Λ j (c.em j (Subring.inclusion (c.X j).le f)) = 𝒩.s f • 1 := sh_eq J j (by
      rw [J.sheet, em_eq]; simp only [T_reg J 𝒩]
      ext1 a b; simp [Matrix.mul_apply, diagonal_apply, one_apply, apply_ite toC, mul_comm])
    refine (congrFun₂ (Ψe t (Subring.inclusion (c.X j).le f)) _ _).trans ?_
    rw [map_apply, row, e, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, transpose_apply, inc]
    by_cases q : x' = io j a
    · simp [q]
    · simp [q, Ne.symm q]
  · have : ∑ h, E (c.eF j h) = 1 := sh_eq J j (by
      rw [← RingHom.mapMatrix_apply, map_sum, Matrix.mul_sum, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
      simp only [RingHom.mapMatrix_apply, hE]
      ext1 a b; simp [Matrix.sum_apply, ← Equiv.symm_apply_eq])
    rw [extendBlock_sum, this, ← extendByScalar_one (io j)]
    simp [Equiv.apply_eq_iff_eq_symm_apply]
  · have : E h * E h' = if h = h' then E h else 0 := sh_eq J j (by
      rw [sh_mul j (hE h) (hE h')]
      split_ifs with q
      · rw [hE, q]; congr 2; funext σ; split_ifs <;> simp
      · ext1 a b; by_cases q' : χ a = h <;> simp [q', q])
    change eb _ _ _ * eb _ _ _ = if _ then eb _ _ _ else _
    rw [extendByScalar_mul, this]
    by_cases q : h = h'
    · rw [if_pos q, if_pos q, ← q, ite_mul, one_mul, zero_mul, ← ite_and]; simp only [and_self]
    · rw [if_neg q, if_neg q, ite_mul, one_mul, zero_mul, ← ite_and, if_neg fun e => q (e.1.trans e.2.symm), extendByScalar_zero]
  · exact sh_eq J j (by rw [sh_mul j (J.sheet j f) (hE h), sh_mul j (hE h) (J.sheet j f)]; simp only [mul_comm])
  · rw [branch_iff_mem_range, branch_iff_mem_range] at e
    refine (extendBlock_apply_of_not_mem_range _ e).trans ?_
    by_cases q : h = 1 <;> simp [q]
  · ext1 a b
    rw [Ψe, submatrix_apply, map_apply, map_apply, row, ← mul_inc (io j) (_ * _), Matrix.mul_assoc, inc_inc, Matrix.mul_one]
  · rw [← u₁, inc_mul]
end CD
open CD
theorem Cx.nonempty_branchJets {s : c.NodeClassWithJet} (B : ∀ J : JetsOnAllBranches c s.z 0, J.Brn) {W m m' h} (r : s.JetGridPresentation W m m' h) (i D₀) : Nonempty (BranchDataOverField r i D₀) := by
  obtain ⟨J⟩ := nonempty_jetsOnAllBranches s.mem 0
  obtain ⟨⟨N, N0, t, hs⟩, _, -, I⟩ := B J
  choose E hE _ using fun j u => I j (fun σ => PeriodBoundGradedLattices.unitOrOne₂ (s.tr (true, i, 1) j ((c.eG j).symm σ)) = u) fun a b σ => by simp only [branchJet_isInvariantOnSheets s i j a b σ]
  simp only [Equiv.symm_apply_apply] at hE
  choose D Ψ ω a₁ a₂ a₃ a₄ a₅ using fun j => one_j J j D₀ (r.w j) (fun σ => PeriodBoundGradedLattices.unitOrOne₂ (s.tr (true, i, 1) j σ)) (E j) fun u => by convert hE j u
  choose P hP using fun j => _root_.TranscendenceDegreeOne.E.DegreeOnePointIndex.exists_matrix_map_eq_transpose_mul_diagonal_mul s.mem j 1 fun _ _ _ => rfl
  have y : J.y₀ = s.y := funext fun i => Subtype.ext (by
    have := congrArg MvPowerSeries.constantCoeff ((J.ev_eq 0).2 i)
    rw [J.y_eq] at this
    rw [s.eq.1]; simpa using this)
  obtain ⟨a, ha⟩ : ∃ a, a = 4 * (3 * c.lam) := ⟨_, rfl⟩
  have D2 := D₀.two
  refine ⟨⟨D, Ψ, ω, J, fun j => y ▸ a₁ j, io, fun j => ⟨branch_iff_mem_range, a₂ j, fun u => ?_⟩, fun j => eb (io j) (P j) 1, N * D₀.N ^ (c.C₀ * a + 1), by positivity, ?_⟩⟩
  · rw [show ((D j).e u).submatrix (io j) (io j) = E j u from Matrix.ext fun x y => by rw [a₃, submatrix_apply, extendBlock_apply_range]]
    convert hE j u
  filter_upwards [c.N_two, c.τ_top.eventually_ge_atTop (2 * t + 2 + 2 * (c.C₀ * a ^ 2) + c.C₀ * a)] with j ⟨n₁, n₂⟩ τ₁
  rw [← ha] at n₁ n₂
  have uB := J.unit j
  have hP' : (P j).map toC = (c.SheetFrameMatrix s.z j)ᵀ * c.SheetFrameMatrix s.z j := by simpa using hP j
  have uP : IsUnit (P j).det := unit_of (((RingHom.map_det toC (P j)).symm ▸ (isUnit_iff_isUnit_det _).1
    (hP' ▸ ((isUnit_transpose _).2 uB).mul uB : IsUnit ((P j).map toC))).map MvPowerSeries.constantCoeff).ne_zero
  refine ⟨.of_mul_eq_one (eb (io j) (P j)⁻¹ 1) (by rw [extendByScalar_mul, mul_nonsing_inv _ uP, mul_one, extendByScalar_one]), fun M => ?_⟩
  have l1 : 1 ≤ lb M := Nat.le_log_of_pow_le one_lt_two (by omega)
  have τ₀ : 1 ≤ c.τ j := by omega
  obtain ⟨L, hL⟩ : ∃ L, L = (N * D₀.N ^ (c.C₀ * a + 1)) ^ (c.τ j * lb M) := ⟨_, rfl⟩
  rw [← hL]
  have p : L ≠ 0 := by rw [hL]; positivity
  have d₁ : N ^ lb M ∣ L := hL ▸ (pow_dvd_pow _ (Nat.le_mul_of_pos_left _ τ₀)).trans (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _)
  have d₂ : D₀.N ^ ((c.C₀ * c.ν j + 1) * lb M) ∣ L := hL ▸ .trans (by
    rw [← pow_mul, ← mul_assoc]; exact pow_dvd_pow _ (Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_le_mul_left c.C₀ n₂]))) (pow_dvd_pow_of_dvd (dvd_mul_left _ _) _)
  have L2 : 2 ≤ L := (D2.trans (Nat.le_self_pow (by positivity) _)).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero p) d₂)
  have z₀ : ∀ u, Hur M L u (toC (0 : PS n K)) := fun u => map_zero (toC (K := K)) ▸ hurwitz_series_base_case hurwitz_series_holds p u
  have z₁ : ∀ u, Hur M L u (toC (1 : PS n K)) := fun u => map_one (toC (K := K)) ▸ hurwitz_one.mono u.zero_le dvd_rfl p
  have hB : ∀ σ x, Hur M L (c.C₀ * c.ν j ^ 2 + 1) (c.SheetFrameMatrix s.z j σ x) := fun σ x => (D₀.nice _ _ _ _ _ _ (((c.fr j).nice.1 _).smul c.st _)).mono le_rfl d₂ p
  have cd : card (c.X j).G ≤ L ^ (c.C₀ * a * c.τ j) := (c.nice j).2.1.trans (by
    rw [mul_comm c.C₀, pow_mul]
    exact (Nat.pow_le_pow_left n₁ _).trans ((by rw [← pow_mul]; congr 1; ring : _ = _).trans_le (Nat.pow_le_pow_left L2 _)))
  have tt : c.τ j ≤ c.τ j ^ 2 := Nat.le_self_pow two_ne_zero _
  have t3 : (2 * t + 2 + 2 * (c.C₀ * a ^ 2) + c.C₀ * a) * c.τ j ^ 2 ≤ c.τ j ^ 3 := (Nat.mul_le_mul_right _ τ₁).trans_eq (by ring)
  have hQ : ∀ (Q : Matrix _ _ (PS n K)) d, (∀ σ, Hur M L 0 (d σ)) → Q.map toC = (c.SheetFrameMatrix s.z j)ᵀ * (diagonal d * c.SheetFrameMatrix s.z j) → ∀ x y, Hur M L (c.τ j ^ 3) (toC (Q x y)) := fun Q d b e x y => by
    have := (Hur.sum (A := Finset.univ) (a := fun _ => 1) (t := c.C₀ * a * c.τ j) (fun σ _ => (hB σ x).mul ((b σ).mul (hB σ y))) (by
      simpa [card_congr (c.eG j)] using (Nat.cast_le (α := ℤ)).2 cd)).mono (s' := c.τ j ^ 3) (by
        nlinarith [Nat.mul_le_mul_left c.C₀ (Nat.pow_le_pow_left n₂ 2), Nat.mul_le_mul_left (c.C₀ * a) tt, Nat.zero_le (t * c.τ j ^ 2)]) dvd_rfl p
    rw [show toC (Q x y) = _ from congrFun₂ e x y, Matrix.mul_apply]
    simpa only [diagonal_mul, one_smul, transpose_apply] using this
  have t4 : t + t + 1 ≤ c.τ j ^ 3 := le_trans (by omega) (Nat.le_self_pow three_ne_zero _)
  refine fun x x' => ⟨?_, forall_entry_extendBlock _ (fun y => Hur M L _ (toC y)) (hQ _ _ (fun _ => z₁ 0) (hP j)) (z₁ _) (z₀ _) x x', fun u => ?_⟩
  · by_cases q : x ∈ Set.range (io j)
    · obtain ⟨b, rfl⟩ := q
      rw [a₄]; exact (hs j M b x').1.mono (by omega) d₁ p
    · have e : (J.s' j * J.s j) x x' = J.s' j x ((c.eG j).symm (c.eβ j x').1) * J.s j ((c.eG j).symm (c.eβ j x').1) x' :=
        Finset.sum_eq_single _ (fun b _ n => mul_eq_zero_of_right _ ((J.s_eq j b x').trans (if_neg n))) (by simp)
      have := (Hur.sum (A := Finset.univ) (a := fun b : Bool => cond b 1 (-1)) (t := 1) (s := t + t) (F := fun b => cond b (toC ((1 : Matrix _ _ (PS n K)) x x')) (toC ((J.s' j * J.s j) x x')))
        (fun b _ => by
          cases b
          · rw [cond_false, e, map_mul]; exact ((hs j M _ x).2.mul (hs j M _ x').1).mono le_rfl d₁ p
          · rw [cond_true, one_apply]; split_ifs; exacts [z₁ _, z₀ _]) (by simpa using (Nat.cast_le (α := ℤ)).2 L2)).mono t4 dvd_rfl p
      rw [a₅ j x q, Matrix.sub_apply, map_sub]
      simpa [sub_eq_add_neg] using this
  · rw [a₃, extendByScalar_mul]
    refine forall_entry_extendBlock _ (fun y => Hur M L _ (toC y)) (hQ _ _ (fun σ => ?_) (by rw [Matrix.map_mul, hP', Matrix.mul_assoc, hE])) ?_ (z₀ _) x x'
    · split_ifs; exacts [hurwitz_one, hurwitz_series_base_case hurwitz_series_holds p 0]
    · rw [one_mul]; split_ifs; exacts [z₁ _, z₀ _]
theorem branch_jets_of_nodeBranches (B : NodeBranchesStatement) : BranchTransferFirstStatement := fun k A dg 𝒮 𝒮₁ => (B k A dg 𝒮 𝒮₁).mono fun _ B K₀ n g Φ K _ l δ Ax _ _ c e₁ e₂ e₃ e₄ e₅ _ _ _ _ _ _ _ _ s _ _ _ _ r i D₀ =>
  Cx.nonempty_branchJets (B K₀ n g Φ K l δ Ax c e₁ e₂ e₃ e₄ e₅ _ s.mem 0) r i D₀

end TranscendenceDegreeOne.E
