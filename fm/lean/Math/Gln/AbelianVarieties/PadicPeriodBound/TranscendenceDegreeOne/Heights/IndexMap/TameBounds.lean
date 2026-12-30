import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.IndexMap.BoundedSums
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeJets
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.Tameness
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.ConstantMatrices
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.ThinScales
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.ActionOnJets
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.ComplexPlace.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open MumfordTateTateForms (slotwiseTensorAction)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
theorem alg_bd {J : Type} [Fintype J] (x : J → K) : ∃ N : ℕ, N ≠ 0 ∧ ∀ i, IsIntegral ℤ (N * (x i : ℂ)) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (x i)‖ ≤ N := by
  obtain ⟨y, y0, h⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image x)
  obtain ⟨B, b⟩ := exists_nat_ge (∑ i, ∑ φ : K →+* ℂ, ‖φ (x i)‖)
  refine ⟨(B + 1) * y.natAbs, by positivity, fun i => ⟨?_, fun σ => ?_⟩⟩
  · have := (map_isIntegral_int (algebraMap K ℂ) (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).zsmul ((B + 1) * y.sign)
    rw [map_zsmul, smul_smul, mul_assoc, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul] at this
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rwa [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_natCast, Int.cast_one] at this
  · refine (((Finset.single_le_sum (f := fun φ : K →+* ℂ => ‖φ (x i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (σ.toRingHom.comp (algebraMap K ℂ)))).trans
      (Finset.single_le_sum (f := fun i => ∑ φ : K →+* ℂ, ‖φ (x i)‖) (fun _ _ => by positivity) (Finset.mem_univ i))).trans b).trans (Nat.cast_le.2 ?_)
    exact B.le_succ.trans (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 y0))
namespace Cx
variable {v : Win c.F} {o : BoxSides c.b (Fin n)} {z : Φ.T} {p : ∀ j, c.Lp j} {t t' : JetMatrix₂ v o} {T T' : ComplexMatrixFamily (FrameProductIndex v) (FrameProductIndex v)} {m : ℕ → ℕ} (s : c.NodeClassWithJet)
theorem NodeClassWithJet.hur (hH : NodeJetsHurwitzStatement) (hN : NodeJetsExist) : ∃ (F : TensorCoordinates₂ g δ (PS n K)) (N u : ℕ), 2 ≤ N ∧ toC ∘ F = (fun t => Φ.ser s.z (Φ.deRhamFormOfTensor s.e t)) ∧ ∀ M t, Hur M (N ^ lb M) u (toC (F t)) := by
  obtain ⟨D⟩ := hN K₀ n g l Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1 s.z s.cls.2.1
  let e' : TensorCoordinates₂ g δ K := fun t => ⟨_, s.cls.2.2.1 t⟩
  obtain ⟨N, N0, b⟩ := alg_bd e'
  have w : 2 ≤ D.N * N := D.two.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero N0))
  refine ⟨D.f e', D.N * N, 2 * δ + 1 + card (TensorIndex₃ g δ), w, funext (D.dR δ s.e e' fun _ => rfl), fun M t => ?_⟩
  have q : lb M ≠ 0 := (Nat.log_pos one_lt_two (by omega)).ne'
  have z : (D.N * N) ^ lb M ≠ 0 := by positivity
  obtain ⟨h₁, -, -, h₄, -, h₆, -⟩ := hH n M _ z
  have : ∀ (u : Finset (Fin (2 * δ))) (a a' : TensorIndex₃ g δ), Hur M ((D.N * N) ^ lb M) u.card (∏ i ∈ u, toC (D.J.1 (a i) (a' i))) := fun u a a' => by
    induction u using Finset.cons_induction with
    | empty => exact h₁
    | cons i u _ ih =>
      rw [Finset.prod_cons, Finset.card_cons, add_comm]
      exact h₄ _ _ _ _ ((hH n M _ (pow_ne_zero _ (by have := D.two; omega))).2.2.2.2.1 _ _ _ _ (D.hur M _ _).1 le_rfl (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _) z) ih
  have := h₆ (TensorIndex₃ g δ) Finset.univ 1 (fun a => (∏ i, toC (D.J.1 (t i) (a i))) * .C (e' a : ℂ)) _ (card (TensorIndex₃ g δ)) (fun a _ => h₄ _ _ _ _ (this Finset.univ t a)
    ((hH n M N N0).2.2.2.2.1 1 1 _ _ ((hH n M N N0).2.2.1 _ (b a).1 (b a).2) le_rfl ((dvd_mul_left _ _).trans (dvd_pow_self _ q)) z)) (by
    simp only [Pi.one_apply, abs_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast (Nat.lt_pow_self (w.trans (Nat.le_self_pow q _))).le)
  rw [Finset.card_univ, Fintype.card_fin] at this
  rwa [show toC (D.f e' t) = ∑ a, (1 : TensorIndex₃ g δ → ℤ) a • ((∏ i, toC (D.J.1 (t i) (a i))) * .C (e' a : ℂ)) by
    simp only [NodeJetData.f, slotwiseTensorAction, map_sum, map_mul, map_prod, MvPowerSeries.map_C, Pi.one_apply, _root_.one_smul]; rfl]
def NodeClassWithJet.xθ {j} (σ : (c.X j).G) : TensorCoordinates₂ g δ (c.Zn j) := (c.X j).χ σ ^ δ • slotwiseTensorAction (fun _ => (c.X j).r σ⁻¹) (Int.castRingHom _ ∘ s.e)
def NodeClassWithJet.τ (v : Win c.F) (p : ∀ j, c.Lp j) {R : Type} [CommRing R] (y : TensorCoordinates₂ g δ R) (j) (σ : (c.X j).G) : Matrix ((FrameProductIndex v).ι j) ((FrameProductIndex v).ι j) R :=
  c.pm R (nA ((p j).at (s.xθ σ))) ⊗ₖ tq v j ((p j).at y)
abbrev NodeClassWithJet.sh (v : Win c.F) (o : BoxSides c.b (Fin n)) (p : ∀ j, c.Lp j) := shM (ι := FrameProductIndex v) (κ := FrameProductIndex v) o fun j σ => s.τ v p (fun t => Φ.ser s.z (Φ.deRhamFormOfTensor s.e t)) j (c.eG j σ)
omit [Fact l.Prime] in
theorem shM_cg {ι κ : ExponentialSizeIndexSets c.b} {u u' j} (h : u j = u' j) : shM (ι := ι) (κ := κ) o u j = shM o u' j := by ext; simp only [shM, h]
omit [Fact l.Prime] in
theorem isUnit_auxiliary_matrix (z j) : IsUnit (shM (ι := FrameProductIndex v) (κ := FrameProductIndex v) o (fl v z) j) := by
  have u : ∀ j σ, IsUnit (fl v z j σ) := fun j σ => (isUnit_permutationMatrix _).kronecker (isUnit_affineActionMatrix (tens_unit (c.Ω_gr z).1.unit
    ((Ne.isUnit (inv_ne_zero Complex.two_pi_I_ne_zero)).map MvPowerSeries.C).unit))
  exact .of_mul_eq_one (shM o (fun j σ => (u j σ).unit⁻¹.1) j) (by rw [← shM_mul, ← shM_one (o := o)]; exact shM_cg (funext fun σ => (u j σ).mul_val_inv))
omit [Fact l.Prime] in
theorem S₁_unit (hz : z ∈ c.Z) (ι j) : IsUnit (S₁ ι z o j) := let ⟨D⟩ := nonempty_jetsOnAllBranches hz 0; isUnit_one.kronecker (sh_one o j ▸ via_unit _ (D.unit j))
omit [Fact l.Prime] in
theorem isUnit_reading (hz : z ∈ c.Z) (j) : IsUnit (rd v z o j) := readingMatrix_eq_sheet v z o j ▸ (isUnit_auxiliary_matrix z j).mul (S₁_unit hz _ j)
theorem intertwiner_iff (h : Cov p) : IsConstantInFlatFrames v s.z o (s.bA v ℂ p) t ↔ ∀ᶠ j in c.UU, IsUnit (t j) ∧ S₁ (FrameProductIndex v) s.z o j * (t j).map (algebraMap K ℂ) = s.sh v o p j * S₁ (FrameProductIndex v) s.z o j :=
  eventually_congr (h.choose_spec.mono fun j a => and_congr_right fun _ => by
    have e : s.bA v ℂ p j ⊗ₖ 1 * shM (ι := FrameProductIndex v) (κ := FrameProductIndex v) o (fl v s.z) j = shM (ι := FrameProductIndex v) (κ := FrameProductIndex v) o (fl v s.z) j * s.sh v o p j := by
      rw [← sheetMatrix_C_eq_kronecker_one (ι := FrameProductIndex v) (κ := FrameProductIndex v) (s.bA v ℂ p), ← shM_mul, ← shM_mul]
      refine shM_cg (funext fun σ => ?_)
      have q := congrArg nH ((a.2 _ (Int.castRingHom _ ∘ s.e)).2 ((c.X j).r (c.eG j σ)⁻¹) ((c.X j).χ (c.eG j σ)))
      rw [map_mul, map_mul, show nH (tens _ _) = θ j σ from indexOperator_linear _] at q
      rw [inducedMatrix_map₃, bA, at_map, at_map, fl, NodeClassWithJet.τ, ← mul_kronecker_mul, ← mul_kronecker_mul, ← affineActionMatrix_mul, ← affineActionMatrix_mul, (a.2 _ _).2, c.periodMatrix_deRham]
      exact congrArg (· ⊗ₖ _) (permutationMatrix_conj (θ_unit j σ) q.symm).symm
    rw [and_iff_right (isUnit_reading s.mem j), readingMatrix_eq_sheet, ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc, (isUnit_auxiliary_matrix s.z j).mul_right_inj, eq_comm])
theorem is_iff (i) : s.IsSheetwiseShift o (true, i, 1) (M := P v) (fun j => tq v j ⟨1, ∑ α, single ((Uz δ).at _ α) ((), Fin.ofNat _ i) (s.f α)⟩) t ↔ IsConstantInFlatFrames v s.z o (s.bA v ℂ (colP i)) t := by
  rw [intertwiner_iff s (cov_col i)]
  refine eventually_congr (.of_forall fun j => and_congr_right fun _ => Eq.congr_right (congrArg (· * _) (Matrix.ext fun a b => if_congr .rfl ?_ rfl)))
  have e : s.tr (true, i, 1) j a.2.1 = nA ((colP i j).at (s.xθ (c.eG j a.2.1))) := by
    rw [col_at]
    refine Aff.ext rfl (.trans (b := ∑ α, single ((Uz δ).at _ α) (true, Fin.ofNat _ i) (tn (s.xθ (c.eG j a.2.1)) α)) (.trans ?_ (tens_col (C' := Bool × Fin (c.J j)) _ _ _ _)) ?_)
    · simp only [NodeClassWithJet.tr, Pi.one_apply, Nat.cast_one, one_mul]; rfl
    · ext r ⟨_ | _, q⟩ <;> simp [nA, Matrix.sum_apply, single_apply]
  have e' : (colP (c := c) i j).at (fun t => Φ.ser s.z (Φ.deRhamFormOfTensor s.e t)) = Aff.map toC ⟨1, ∑ α, single ((Uz δ).at _ α) ((), Fin.ofNat _ i) (s.f α)⟩ := by
    rw [col_at]
    exact Aff.ext (Matrix.map_one _ (map_zero _) (map_one _)).symm (by ext1; simp [Aff.map, Matrix.sum_apply, single_apply, apply_ite toC, s.eq.2])
  dsimp only
  rw [NodeClassWithJet.τ, ← e, e', ← affineActionMatrix_map, ← permutationMatrix_map (MvPowerSeries.C (σ := Fin n) (R := ℂ)), kroneckerMap_apply, map_apply, map_apply, jm, jm, mul_assoc, MvPowerSeries.coeff_C_mul]
  exact congrArg _ (congrFun₂ (jetMatrix_map₂ (algebraMap K ℂ) _ _) _ _)
omit s [Fact l.Prime]
theorem mapC_inj {I : Type} : Function.Injective fun t : Matrix I I K => t.map (algebraMap K ℂ) := Matrix.map_injective (algebraMap K ℂ).injective
theorem IsConstantInFlatFrames.uniq (a : IsConstantInFlatFrames v z o T t) (a' : IsConstantInFlatFrames v z o T' t') (e : ∀ᶠ j in c.UU, T j = T' j) : ∀ᶠ j in c.UU, t j = t' j :=
  ((a.and a').and e).mono fun _ ⟨⟨a, a'⟩, e⟩ => mapC_inj (a.2.1.mul_left_cancel (a.2.2.symm.trans (e ▸ a'.2.2)))
theorem IsConstantInFlatFrames.mul (a : IsConstantInFlatFrames v z o T t) (a' : IsConstantInFlatFrames v z o T' t') : IsConstantInFlatFrames v z o (T * T') (t * t') := (a.and a').mono fun j ⟨a, a'⟩ => ⟨a.1.mul a'.1, a.2.1, by
  rw [Pi.mul_apply, Pi.mul_apply, Matrix.map_mul, ← Matrix.mul_assoc, ← a.2.2, Matrix.mul_assoc, ← a'.2.2, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]⟩
theorem Cov.sum (h : Cov p) : ∃ C, ∀ᶠ j in c.UU, (∀ r, (∀ r', ∑ t, |(p j t).a r r'| ≤ (2 ^ c.τ j) ^ C) ∧ ∀ r', ∑ t, |(p j t).b r r'| ≤ (2 ^ c.τ j) ^ C) ∧
    card (c.LevelEntryIndex j) + 1 ≤ (2 ^ c.τ j) ^ 3 := by
  obtain ⟨C, h⟩ := h
  refine ⟨4 * (C + 1), ?_⟩
  filter_upwards [h, c.Q_two (C + 1), c.Q_top.eventually_ge_atTop (card (Option (TensorIndex₃ g δ))), c.registerCount_ll_tau 1] with j h a b d
  have : ∀ f : Option (TensorIndex₃ g δ) → ℤ, (∀ t, f t ≤ c.Q j ^ C) → ∑ t, f t ≤ (2 ^ c.τ j) ^ (4 * (C + 1)) := fun f q => (Finset.sum_le_card_nsmul _ _ _ fun t _ => q t).trans (by
    rw [← pow_mul', nsmul_eq_mul]; exact_mod_cast ((Nat.mul_le_mul_right _ b).trans_eq (pow_succ' _ _).symm).trans a)
  refine ⟨fun r => ⟨fun r' => this _ fun t => (h.1 t r).1 r', fun r' => this _ fun t => (h.1 t r).2 r'⟩, le_trans ?_ (Nat.lt_two_pow_self.le.trans (Nat.le_self_pow (by omega) _))⟩
  nlinarith [Nat.mul_le_mul_left (card (c.LevelEntryIndex j)) (show 1 ≤ 2 * k by linarith [c.pos])]
theorem at_ent {R : Type} [CommRing R] {j} (q : c.Lp j) (x : TensorCoordinates₂ g δ R) (r) : (∀ r', (q.at x).a r r' = ∑ t, (q t).a r r' • t.elim 1 x) ∧ ∀ r', (q.at x).b r r' = ∑ t, (q t).b r r' • t.elim 1 x := by
  simp [Lp.at, Matrix.sum_apply, mul_comm]
theorem inducedMatrix_tame (h : Cov p) (x : TensorCoordinates₂ g δ ℤ) {et r} (E : ScalePairCondition (c := c) et r) (ν : ExponentialSizeIndexSets c.b) (L : Le' (c := c) 3 (c.wt (pw v 1) ·) et) (L' : Le' (c := c) 1 (c.b.H₀ · ^ 2) et) :
    c.S.AsymptoticMatrixCondition (bA v K fun j => (p j).at x) ∧ Tame (ι := (FrameProductIndex v).mul ν) (κ := (FrameProductIndex v).mul ν) et fun j => bA v ℂ (fun j => (p j).at x) j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) ℂ) := by
  obtain ⟨C, b⟩ := h.sum
  have q : c.S.AsymptoticMatrixCondition (bA v K fun j => (p j).at x) := .left (.refl _) (h.choose_spec.mono fun j a => (isUnit_inducedMatrix (a.2 _ x).1).exists_left_inv)
  have s : ∀ᶠ j in c.UU, HasEntriesOfHouseLe ((C + 4 : ℕ) * (c.wt (pw v 1) j * c.τ j : ℕ)) (bA v (𝓞 K) (fun j => (p j).at x) j) := by
    filter_upwards [b, c.τ_top.eventually_ge_atTop (∑ t, (x t).natAbs + 1)] with j b w y y' σ
    have u : ∀ t : Option _, |t.elim 1 x| ≤ 2 ^ c.τ j := fun t => by
      refine le_trans ?_ (show ((∑ t, (x t).natAbs + 1 : ℕ) : ℤ) ≤ _ by exact_mod_cast w.trans Nat.lt_two_pow_self.le)
      rw [Int.abs_eq_natAbs, Nat.cast_le]
      cases t; exacts [le_add_self, (Finset.single_le_sum (f := fun t => (x t).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans le_self_add]
    have f : ∀ a : Option _ → ℤ, ∑ t, |a t| ≤ (2 ^ c.τ j) ^ C → |∑ t, a t • t.elim 1 x| ≤ (2 ^ c.τ j) ^ (C + 1) := fun a q => (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun t _ => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (u t) (abs_nonneg _))).trans (by
        rw [← Finset.sum_mul, pow_succ]; exact mul_le_mul_of_nonneg_right q (by positivity)))
    obtain ⟨i, i₁, J, B, F, d, d', e⟩ := exists_entry_eq_bounded_sum (Q := fun s (a : ℤ) => |a| ≤ (2 ^ c.τ j) ^ s) (by simp) (fun _ _ _ _ a a' => by
      rw [abs_mul, pow_add]; exact mul_le_mul a a' (abs_nonneg _) (by positivity)) (v := v) (s := C + 1) (h := (p j).at x) (by simp)
      (fun r => ⟨fun r' => (at_ent _ x r).1 r' ▸ f _ ((b.1 r).1 r'), fun r' => (at_ent _ x r).2 r' ▸ f _ ((b.1 r).2 r')⟩) y.2 y'.2
    change ‖(bA v (𝓞 K) _ j).map (σ.comp (algebraMap _ K)) y y'‖ ≤ _
    rw [inducedMatrix_map₃, bA, ← affineActionMatrix_map, kroneckerMap_apply, pm, mx]
    split_ifs; swap
    · simpa using (Real.exp_pos _).le
    rw [one_mul, map_apply, eq_intCast, Complex.norm_intCast, ← Nat.cast_mul]
    refine le_trans ?_ (two_exp _)
    have : |tq v j ((p j).at x) y.2 y'.2| ≤ 2 ^ ((C + 4) * (c.wt (pw v 1) j * c.τ j)) := by
      refine e ▸ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ d')).trans ?_
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (d.trans (Nat.pow_le_pow_left b.2 _))) (by positivity)).trans ?_
      push_cast; rw [← pow_mul, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (C + 4) (Nat.mul_le_mul_right (c.τ j) i₁)))
    exact_mod_cast this
  generalize C + 4 = C at s
  have e : ∀ j, PeriodBoundConeSystems.up (bA v (𝓞 K) (fun j => (p j).at x) j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) (𝓞 K))) = _ := fun j => (kron_map _ _).trans (congrArg (· ⊗ₖ _) (inducedMatrix_map₃ _ _ _))
  have := E.low (ι := (FrameProductIndex v).mul ν) (κ := (FrameProductIndex v).mul ν) (fun j => bA v (𝓞 K) _ j ⊗ₖ 1) (fun j => c.b.H₀ j ^ 2 + C * (c.wt (pw v 1) j * c.τ j : ℕ))
    (fun _ => le_add_of_nonneg_right (by positivity)) (littleO_of_eventually_le (fun _ => by positivity) (1 + C) ?_)
    (funext e ▸ c.lw.quasiIso_kronecker _ _ q (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := ν))) (s.mono fun _ s => hs_kron s (le_add_of_nonneg_left (sq_nonneg _)))
  · exact ⟨q, this.congr (.of_forall fun j => (congrArg (Matrix.map · _) (e j)).trans ((kron_map _ _).trans (congrArg (· ⊗ₖ _) (inducedMatrix_map₃ _ _ _))))⟩
  filter_upwards [L, L', c.τ_pos] with j L L' p
  have p : (1 : ℝ) ≤ c.τ j := Nat.one_le_cast.2 p
  have a := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p (show 2 ≤ 3 by omega)) (Nat.cast_nonneg _)).trans L) (C.cast_nonneg (α := ℝ))
  exact ⟨by push_cast at a ⊢; linarith, lt_of_lt_of_le (by have := c.b.ge j; positivity) L'⟩
end Cx

end TranscendenceDegreeOne.E
