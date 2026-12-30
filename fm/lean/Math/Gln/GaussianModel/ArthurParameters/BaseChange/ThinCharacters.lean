import Gln.GaussianModel.ArthurParameters.BaseChange.FiniteRankProjection
import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.Main
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.Parabolic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open NumberField Matrix MeasureTheory Filter Topology Chevalley Module
open GaussianFoundations.Ideles (Place arch)
open scoped AdeleRing Pointwise
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) {E F H : Type} [Field E] [NumberField E]
  [Field F] [NumberField F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {v : Place E} (ℓ : Tame v) {χ : ι → ℂˣ}
open Arithmetic
open scoped InnerProductSpace

theorem countable_characters [SecondCountableTopology H] (π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H) :
    {χ : ι → ℂˣ | ∃ x ≠ 0, ∀ μ, Contracts C μ → shift G ℓ π μ x = (char μ χ).1 • x}.Countable := by
  set S := {χ : ι → ℂˣ | ∃ x ≠ 0, ∀ μ, Contracts C μ → shift G ℓ π μ x = (char μ χ).1 • x}
  choose x ne e using fun χ : S => χ.2
  obtain ⟨T, count, cover⟩ := TopologicalSpace.isOpen_iUnion_countable (fun χ => {y | ⟪x χ, y⟫_ℂ ≠ 0}) fun _ => isOpen_ne_fun (by fun_prop) continuous_const
  refine Set.countable_coe_iff.1 (Set.countable_univ_iff.1 ((count.biUnion (t := fun χ _ => {η | ⟪x χ, x η⟫_ℂ ≠ 0}) fun χ _ => ?_).mono fun η _ => ?_))
  swap; simpa using cover.ge (Set.mem_iUnion.2 ⟨η, inner_self_ne_zero.2 (ne η)⟩)
  obtain ⟨V, _, mem, stable⟩ := exists_module G ℓ π (e χ)
  obtain ⟨Λ, fol, h⟩ := exists_cone (C := C) (a := 0) (by simp [pair_apply]) ∅
  choose μ p q using fun i => fol.exists_add (Pi.single i 1)
  let B (μ) : End ℂ V := (shift G ℓ π μ).1.restrict fun y m => V.smul_mem _ (stable _ y m)
  have value (η) (ne : ⟪x χ, x η⟫_ℂ ≠ 0) {μ} (m : μ ∈ Λ) : (B μ).HasEigenvalue (char μ η.1).1 :=
    End.hasEigenvalue_of_hasEigenvector (x := ⟨_, V.starProjection_apply_mem (x η)⟩) ⟨End.mem_eigenspace_iff.2 (Subtype.ext
      ((DFunLike.congr_fun ((commute_starProjection stable _).smul_right _).symm.eq (x η)).trans ((congrArg V.starProjection (e η μ (h μ m).1)).trans (map_smul ..)))),
      fun z => ne (V.starProjection_apply_eq_zero_iff.1 congr($z.1) _ mem)⟩
  refine (((Set.Finite.pi fun i => (B (μ i + Pi.single i 1)).finite_hasEigenvalue.div (B (μ i)).finite_hasEigenvalue).countable.preimage
    Units.val_injective.comp_left).preimage Subtype.val_injective).mono ?_
  intro η ne i _
  exact ⟨_, value η ne (q i), _, value η ne (p i), by simp [char_add]⟩

variable (C) in
theorem exists_rootBasis : ∃ b : Basis ι ℝ (ι → ℝ), ∀ i, b i = (C.A i · : ι → ℝ) :=
  have l := Matrix.linearIndependent_rows_of_det_ne_zero (isUnit_cartan C).ne_zero
  ⟨.mk l (l.span_eq_top_of_card_eq_finrank' (by simp)).ge, Basis.mk_apply _ _⟩

theorem char_turn (w : C.Weyl) (ν) : char ν (turn χ w) = char (w.co ν) χ := char_eq ν ((charHom χ).comp w.co.toAddMonoidHom)

theorem pair_turn (w : C.Weyl) (ν) : pair (exponent (turn χ w)) ν = pair (exponent χ) (w.co ν) := by rw [← Real.exp_eq_exp, ← norm_char, ← norm_char, char_turn]

theorem Thin.induce {p : ι → Prop} [DecidablePred p] {D} {w : C.Weyl} (h : Thin (C.restrict p) D (turn χ w ·)) (c : Subtype p → ℝ)
    (e : ∀ k, exponent (turn χ w) k = ∑ j, c j * C.A j k) : Thin C D χ := by
  obtain ⟨b, hb⟩ := exists_rootBasis (C.restrict p)
  obtain ⟨f, hf⟩ : ∃ f : (Subtype p → ℝ) →ₗ[ℝ] ι → ℝ, ∀ j, f (b j) = (w.wt (C.A j) · : ι → ℝ) := ⟨_, b.constr_basis ℝ _⟩
  have val (x) (j : Subtype p) : pair (f x) (w.co (Pi.single j 1)) = x j := by
    induction b.mem_span x using Submodule.span_induction with
    | mem _ m => obtain ⟨k, rfl⟩ := m; rw [hf, pair_cast, hb, dotProduct_comm]; simp; rfl
    | zero => simp [pair_apply]
    | _ => simp [pair_add, pair_smul, *]
  let g : (Subtype p → ℤ) →ₗ[ℤ] ι → ℤ := Fintype.linearCombination ℤ fun j => w.co (Pi.single j 1)
  have root (β : (C.restrict p).Root) : ∃ α : C.Root, f (β.wt ·) = (α.wt · : ι → ℝ) ∧ α.co = g β.co := by
    induction β using Cartan.Root.induction with
    | simple j => exact ⟨w • C.simple j, by simpa [hb] using hf j, by simp [g]⟩
    | step j β ih =>
      obtain ⟨α, r, s⟩ := ih
      have t := val (β.wt ·) j
      rw [r, pair_cast, Int.cast_inj, dotProduct_comm] at t
      refine ⟨(w • C.simple j).refl • α, .trans (congrArg f (a₂ := (β.wt · : _ → ℝ) - (β.wt j : ℝ) • b j) ?_) ?_, ?_⟩
      · ext; simp [Cartan.Root.refl_wt, hb]
      · ext; simp [Cartan.Root.refl_wt, r, hf, t]
      have : w.wt (C.A j) ⬝ᵥ g β.co = (C.restrict p).A j ⬝ᵥ β.co := by
        simp only [g, Fintype.linearCombination_apply, dotProduct_sum, dotProduct_smul, w.wt_co, dotProduct_single_one]
        exact dotProduct_comm ..
      simp only [Cartan.Root.smul_co, Cartan.Root.refl_co, s, map_sub, map_smul, Cartan.Root.smul_wt, Cartan.simple_wt, this]
      simp [g]
  have : f (exponent fun j : Subtype p => turn χ w j) = exponent χ := by
    rw [show exponent (fun j : Subtype p => turn χ w j) = ∑ j, c j • b j from funext fun k => (e k).trans (by simp [hb]; rfl)]
    ext k
    rw [← pair_single (exponent χ), ← w.co_inv_co (Pi.single k 1), ← pair_turn]
    simp only [map_sum, map_smul, hf, Finset.sum_apply, Pi.smul_apply, pair_apply, e, ← dotProduct_single_one (w.wt _) k, w.wt_dot]
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (by congr! 2; ring)
  rw [Thin] at h ⊢
  refine this ▸ SetLike.le_def.1 (Submodule.span_mono ?_) (Submodule.apply_mem_span_image_of_mem_span f h)
  rintro _ ⟨_, ⟨β, m, rfl⟩, rfl⟩
  obtain ⟨α, r, s⟩ := root β
  refine ⟨α, ?_, r.symm⟩
  rw [Set.mem_ofPred_eq] at m ⊢
  rw [s, show char (g β.co) χ = _ from (char_eq β.co ((charHom χ).comp g.toAddMonoidHom)).symm]
  simpa [g, charHom, turn] using m

theorem thin_of_tight [SecondCountableTopology H] (π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H) :
    ∃ D : Set ℂ, D.Countable ∧ ∀ χ φ, IsEigen G ℓ π χ φ → ¬IsNull φ → Thin C D χ := by
  refine ⟨_, Set.countable_iUnion fun i => (countable_characters G ℓ π).image fun χ => (χ i).1, fun χ φ eigen null => ?_⟩
  obtain ⟨x, ne, exact⟩ := exists_exact eigen.norm null
  obtain ⟨b, hb⟩ := exists_rootBasis C
  rw [Thin]
  refine SetLike.le_def.1 (Submodule.span_mono ?_) (b.mem_span _)
  rintro _ ⟨i, rfl⟩
  refine ⟨C.simple i, ?_, (hb i).symm⟩
  rw [Set.mem_ofPred_eq, Cartan.simple_co, char_single, Set.mem_iUnion]
  exact ⟨i, χ, ⟨x, ne, fun μ p => exact _ _ (eigen.2 μ p)⟩, rfl⟩

theorem exists_thin : ∃ D : Set ℂ, D.Countable ∧ ∀ χ, Occurs G ℓ χ → Thin C D χ := by
  induction e : Fintype.card ι using Nat.strong_induction_on generalizing ι with | _ r ih
  choose D count thin using fun i => ih _ (e ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (by simp)) (omitNode G i) rfl
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨D', count', thin'⟩ := thin_of_tight G ℓ ((automorphic G E).comp (G.place v))
  refine ⟨_, count'.union (Set.countable_iUnion count), ?_⟩
  rintro χ ⟨φ, smooth, eigen⟩
  by_cases null : IsNull φ
  · obtain ⟨i, w, -, h, c, e⟩ := Escapes.levi ⟨φ, smooth, eigen, null⟩
    exact Thin.mono (Thin.induce (thin i _ h) c e) ((Set.subset_iUnion D i).trans Set.subset_union_right)
  exact Thin.mono (thin' χ φ eigen null) Set.subset_union_left

theorem nonneg_of_dominant {ν} (d : C.IsDominant ν) : 0 ≤ ν := negPart_eq_zero.1 <| by_contra fun ne => by
  obtain ⟨i, p, q⟩ := Cartan.exists_apply_pos (C := C.dual) (negPart_nonneg ν) ne
  refine (add_pos_of_pos_of_nonneg q (d i)).not_ge (Finset.sum_add_distrib.ge.trans (Finset.sum_nonpos fun j _ => ?_))
  change max (-ν j) 0 * C.A i j + _ ≤ 0
  change 0 < max (-ν i) 0 at p
  obtain rfl | ne := eq_or_ne i j
  · simp only [Cartan.A_self]; omega
  nlinarith [C.finite.offDiag_nonpos i j ne, le_max_left (-ν j) 0]

variable {G ℓ} in
theorem IsEigen.norm_le {π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H} {φ μ} (h : IsEigen G ℓ π χ φ) (p : Contracts C μ) :
    ‖(char μ χ).1‖ ≤ ‖(v.asIdeal.absNorm : ℂ) ^ ℓ.d‖ ^ ∑ j, μ j := by
  refine le_of_tendsto' (Acts.inner (A := shift G ℓ π μ) (h.2 μ p) h.1).norm fun k => (norm_inner_le_norm _ _).trans ?_
  rw [h.1, one_mul, ← norm_zpow, shift, _root_.smul_apply, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((norm_coset_le π _ _ _).trans (h.1 k).le)

theorem not_escapes (t : ∀ i, (χ i).1 = v.asIdeal.absNorm ^ ℓ.d) : ¬Escapes G ℓ χ := fun h => by
  obtain ⟨i, w, pos, ⟨φ, -, eigen⟩, c, e⟩ := h.levi
  obtain ⟨L, big, eL⟩ : ∃ L > 0, Real.exp L = ‖(v.asIdeal.absNorm : ℂ) ^ ℓ.d‖ := by
    have : 1 < ‖(v.asIdeal.absNorm : ℂ) ^ ℓ.d‖ := mod_cast Nat.one_lt_pow ℓ.pos.ne' (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    exact ⟨_, Real.log_pos this, Real.exp_log (by linarith)⟩
  have const (j) : exponent χ j = L := by rw [exponent, t, ← eL, Real.log_exp]
  have low {ν : ι → ℤ} (p : 0 ≤ ν) (ne : ν ≠ 0) : L ≤ pair (exponent χ) ν := by
    simp only [pair_apply, const, ← Finset.sum_mul]
    exact le_mul_of_one_le_left big.le (mod_cast (Fintype.sum_pos (p.lt_of_ne' ne) : (1 : ℤ) ≤ _))
  set x := exponent (turn χ w)
  replace e : x = ∑ j, c j • ((C.simple j).wt · : ι → ℝ) := funext fun k => (e k).trans (by simp)
  have same (j : {j // j ≠ i}) : x j = L := by
    set C' := C.restrict (· ≠ i)
    have nonneg := nonneg_of_dominant fun j => (C'.A_reg_pos j).le
    have reg : 0 < C'.reg j := (nonneg j).lt_of_ne fun e => (C'.A_reg_pos j).not_ge (Finset.sum_nonpos fun k _ =>
      (eq_or_ne j k).elim (fun f => by simp [← f, ← e]) fun ne => mul_nonpos_of_nonpos_of_nonneg (C'.finite.offDiag_nonpos j k ne) (nonneg k))
    have ge (j : {j // j ≠ i}) : L ≤ x j := by rw [← pair_single x, pair_turn]; exact low (Cartan.Root.pos_iff_co.1 (pos j j.2)) (w • C.simple j).co_ne_zero
    have := eigen.norm_le C'.A_reg_pos
    rw [← eL] at this
    rw [norm_char, ← Real.rpow_intCast, ← Real.exp_mul, Real.exp_le_exp, mul_comm, Int.cast_sum, Finset.sum_mul] at this
    exact (ge j).antisymm' (not_lt.1 fun lt => this.not_gt (Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (ge k) (Int.cast_nonneg (nonneg k)))
      ⟨j, by simp, mul_lt_mul_of_pos_left lt (Int.cast_pos.2 reg)⟩))
  have a : form C x x = form C (exponent χ) (exponent χ) := Fintype.sum_equiv (MulAction.toPerm w) _ _ (by simp [x, pair_turn])
  have b : form C (x - exponent χ) x = 0 := by
    nth_rw 2 [e]
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, form_root]; simp [same, const]
  have eq : exponent χ = x := funext fun k => by
    have p := sq_le_form (C := C) (x - exponent χ) k
    simp only [map_sub, LinearMap.sub_apply, form_comm x (exponent χ), Pi.sub_apply] at b p
    nlinarith
  let σ := C.inclusion (· ≠ i)
  refine big.not_ge ((low (nonneg_of_dominant (Spectrum.Induce.face_dominant σ)) fun z =>
    (Spectrum.Induce.face_cases σ i).elim (fun ⟨j, e⟩ => j.2 e) (by simp [z])).trans_eq ?_)
  rw [eq, e]
  refine (dotProduct_sum ..).trans (Finset.sum_eq_zero fun j _ => (pair_smul ..).trans (mul_eq_zero_of_right _ ?_))
  rw [pair_cast, dotProduct_comm, Int.cast_eq_zero]
  exact Spectrum.Induce.face_zero σ j

end ArthurParameters.Change
