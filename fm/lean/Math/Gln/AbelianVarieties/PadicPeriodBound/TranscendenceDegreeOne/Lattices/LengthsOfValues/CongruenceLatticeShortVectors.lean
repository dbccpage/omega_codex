import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Lattices.LengthsOfValues.GeneralPoint
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.LengthModule
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part02
import Gln.AbelianVarieties.MumfordTate.TateForms.Lattices.FiniteIndex.KernelLattice

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PP
namespace N
variable {K : Type} [Field K] [NumberField K] {A : Arith} (dg : Degree A)
variable (K) in
theorem euclidean_le_exp_mul : ∃ c ≥ 0, ∀ (G : Type) [Fintype G] x, euc (G × B K) x ≤ Real.exp (2 * c) * EmbeddingNormSqForm K G x := by
  obtain ⟨d, d0, h⟩ := formLaws.small (EmbeddingNormSqForm K Unit) (euc (Unit × B K)) 1 ((head.2.2.1 K).pos Unit) one_pos
  refine ⟨d⁻¹ ^ 2, by positivity, fun G _ x => ?_⟩
  have e : EmbeddingNormSqForm K G x = ∑ g, EmbeddingNormSqForm K Unit fun z => x (g, z.2) := by simp only [QL_apply, Fintype.sum_unique]; exact Finset.sum_comm
  rw [e, euclideanForm_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  have a := h (d • 1) (fun k i => by by_cases k = i <;> simp [Matrix.one_apply, abs_of_pos d0, d0.le, *]) fun z => x (g, z.2)
  rw [smul_mulVec, one_mulVec, QuadraticMap.map_smul, euclideanForm_apply, Fintype.sum_prod_type, Fintype.sum_unique, one_mul, smul_eq_mul] at a
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show d⁻¹ ^ 2 ≤ _ by linarith [Real.add_one_le_exp (2 * d⁻¹ ^ 2), sq_nonneg d⁻¹])
    (((head.2.2.1 K).pos Unit).nonneg _))
  rwa [inv_pow, le_inv_mul_iff₀ (by positivity), pow_two d]
variable (K) in
theorem ht : ∃ C ≥ 0, ∀ (ι D : Type) [Fintype ι] [Fintype D] (S : A.M.Sub (ι × B K)) (u : Matrix ((ι × D) × B K) ((ι × D) × B K) ℤ) (k h : ℝ),
    A.Word S → Function.Injective (intCastMatrix₂ ℚ u).mulVec → (∀ v ≠ 0, ∃ z, Real.exp k ≤ |(u *ᵥ v) z|) → HeightForForm dg S (EmbeddingNormSqForm K ι) ≤ h * card (ι × B K) →
    k * (card D * lg S) ≤ A.tau u ((piS (W := A.toLeveledPartitionPartyModel) fun _ : D => S).comap (intCastMatrix₂ ℚ u) : A.M.Sub _) +
      (h + C) * (card D * card (ι × B K)) + C * mu (card ((ι × D) × B K)) := by
  obtain ⟨c, c0, hc⟩ := euclidean_le_exp_mul K
  obtain ⟨C, L⟩ := G.low dg
  obtain ⟨T, ⟨C', H, -⟩, -⟩ := head.2.2.2 A dg
  refine ⟨c + |C| + |C'|, by positivity, fun ι D _ _ S u k h w i l b => ?_⟩
  let e : (ι × B K) × D ≃ (ι × D) × B K := ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩
  have pm : bijectionMatrix ℚ e = sel ℚ e.symm := by ext a a'; simp only [bijectionMatrix, sel, Equiv.eq_symm_apply]; congr
  have p : (piS (W := A.toLeveledPartitionPartyModel) fun _ : D => S) = Arith.perm e (Sub.pi fun _ => S) := by
    rw [Arith.perm, pm]
    exact (Sub.map_eq_comap (by rw [sel_mul_sel_eq_sel_comp]; exact sel_id_eq_one) (by rw [sel_mul_sel_eq_sel_comp]; exact sel_id_eq_one) _).symm
  have wp : A.Word (Sub.pi fun _ : D => S : A.M.Sub _) := Arith.word_pi fun _ => w
  have d := dg.reindex e _ wp
  have g : lg (Arith.perm e (Sub.pi fun _ : D => S)) = card D * lg S := by
    rw [eq_of_map_eq_of_injective_coeff formLaws, length_pi₂, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    rw [pm]
    exact fun x y h => funext fun q => by
      simpa using congrFun ((act_sel_apply_eq_comp (R := ℚ) e.symm x).symm.trans (h.trans (act_sel_apply_eq_comp (R := ℚ) e.symm y))) (e q)
  have w₀ : A.Word (Arith.perm e (Sub.pi fun _ : D => S)) := Arith.word_map _ wp
  rw [T.deg_pi _ fun _ => w, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at d
  rw [p]
  generalize Arith.perm e (Sub.pi fun _ : D => S) = S₀ at d g w₀
  have m : (S₀.comap (intCastMatrix₂ ℚ u)).map (intCastMatrix₂ ℚ u) = S₀ := by
    have := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 i))
    rw [← Sub.map_eq_comap (mul_eq_one_comm.1 this) this, Sub.map_map, this, Sub.map_one]
  have w' : A.Word (S₀.comap (intCastMatrix₂ ℚ u) : A.M.Sub _) := w₀.comap _
  have a := L _ _ _ k w' (posDef_pull4 formLaws euclideanForm_posDef i) fun v v0 => by
    obtain ⟨z, hz⟩ := l v v0
    rw [pull_apply, euclideanForm_apply, two_mul, Real.exp_add]
    refine le_trans ?_ (Finset.single_le_sum (f := fun z => (HeightLimitLattices.re (intCastMatrix₂ ℚ u) *ᵥ fun i => (v i : ℝ)) z ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ z))
    have : (HeightLimitLattices.re (intCastMatrix₂ ℚ u) *ᵥ fun i => (v i : ℝ)) z = (u *ᵥ v) z := by simp [HeightLimitLattices.re, intCastMatrix₂, mulVec, dotProduct]
    rw [this, ← sq_abs, pow_two]
    exact mul_self_le_mul_self (Real.exp_pos _).le (by exact_mod_cast hz)
  rw [H.change _ _ _ w' euclideanForm_posDef i, (T.int u _ w').1, ← eq_of_map_eq_of_injective_coeff formLaws i, m, g] at a
  have a₁ := (H.plain _ w₀).2
  have a₂ := (H.plain _ w).1.trans (H.mono S _ _ c w euclideanForm_posDef ((head.2.2.1 K).pos ι) (hc ι))
  have a₃ := mul_le_mul_of_nonneg_left (length_le_fintype_card S) c0
  have a₄ := mul_le_mul_of_nonneg_left (a₂.trans (add_le_add b a₃)) (Nat.cast_nonneg (card D))
  have m0 : 0 ≤ mu (card ((ι × D) × B K)) := mul_nonneg (Nat.cast_nonneg _) (log_nonneg' _)
  have n0 : (0 : ℝ) ≤ card D * card (ι × B K) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) m0, mul_le_mul_of_nonneg_right (le_abs_self C') m0, mul_nonneg c0 m0,
    mul_nonneg (abs_nonneg C) n0, mul_nonneg (abs_nonneg C') n0]
variable (K) in
theorem core_W : ∃ C ≥ 0, ∀ {O : Type} [CommRing O] {ρ : 𝓞 K →+* O} {mo : StableSubobjectModule A.toLeveledPartitionPartyModel (FieldMatrixRepresentation.nf K)} {M : FiniteLengthSystem.{0} O}
    {rd : ∀ (ι : Type) [Fintype ι], mo.M.Sub ι →o M.Sub ι} {κ J Ω : Type} [Fintype κ] [Fintype J] [Fintype Ω] (e : J → Matrix Ω Ω O) (t D : ℕ) (h : ℝ)
    (y : mo.M.Sub (κ × J)), Idx mo ρ rd → A.Word (mo.ε _ y) → HeightForForm dg (mo.ε _ y) (EmbeddingNormSqForm K _) ≤ h * card ((κ × J) × B K) →
    (∀ c : J × B K → ℤ, c ≠ 0 → (∀ z, |c z| ≤ 2 ^ t) → 2 ^ ((t + 2) * (card J * D * card (B K))) ≤
      Nat.card (Set.range (∑ z, c z • ρ (RingOfIntegers.basis K z.2) • e z.1).mulVec)) →
    t * Real.log 2 * (D * (card (B K) * lg y)) ≤ Real.log (Nat.card O) * lg (vl e (rd _ y)) +
      (h + C) * (D * (card κ * card J * card (B K))) + C * mu (card κ * card J * D * card (B K)) := by
  obtain ⟨C, C0, hC⟩ := ht K dg
  refine ⟨C, C0, fun {O _ ρ mo M rd κ J Ω _ _ _} e t D h y I w b r => ?_⟩
  have := I.fin
  obtain ⟨s, sc, hs⟩ := MumfordTateTateForms.LU.box ((J × Fin D) × B K) t
  obtain ⟨θ, hθ⟩ := MumfordTateTateForms.LU.avoid (U := Matrix Ω (Fin D) O) (G := Ω → O) s (fun c => .mk'
    (fun θ q => ∑ z, c z • ((e z.1.1 * θ) q z.1.2 * ρ (RingOfIntegers.basis K z.2))) (by intros; ext; simp [Matrix.mul_add, add_mul, mul_add, Finset.sum_add_distrib]))
    _ sc fun c hc => by
      obtain ⟨⟨⟨j, d⟩, i⟩, n⟩ := Function.ne_iff.1 ((hs c).1 hc).1
      refine le_trans (by simp) ((r (fun z => c ((z.1, d), z.2)) (Function.ne_iff.2 ⟨(j, i), n⟩) fun _ => ((hs c).1 hc).2 _).trans (Nat.card_mono (Set.toFinite _) ?_))
      rintro _ ⟨v, rfl⟩
      refine ⟨Matrix.of fun q d' => if d' = d then v q else 0, funext fun q => ?_⟩
      simp only [AddMonoidHom.mk'_apply, Fintype.sum_prod_type, sum_mulVec, Finset.sum_apply, smul_mulVec, Pi.smul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single d (fun _ _ h => by simp [Matrix.mul_apply, h]) (by simp)]
      simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  obtain ⟨u, ui, hu⟩ := MumfordTateTateForms.LU.lattice (ι := ((κ × J) × Fin D) × B K) (G := κ × Ω → O) (.mk'
    (fun c k => ∑ z, c z • (ev κ (fun j => e j * θ) k z.1 * ρ (RingOfIntegers.basis K z.2))) (by intros; ext; simp [add_mul, Finset.sum_add_distrib]))
  have a := hC _ (Fin D) _ u (t * Real.log 2) h w ui (fun v v0 => ?_) b
  · have x := I.idx (ev κ fun j => e j * θ) u (Sub.pi fun _ => y) (by rw [mo.ε_pi]; exact (Arith.word_pi fun _ => w).comap _) fun c => (hu c).trans funext_iff
    have l : rd _ (Sub.pi fun _ : Fin D => y) ≤ Sub.pi fun _ => rd _ y := fun z hz => Sub.mem_pi.2 fun d => by
      have := I.map (sel _ fun i => (i, d)) (Sub.pi fun _ : Fin D => y)
      rw [selectionMatrix_map₄, up, selectionMatrix_map₄] at this
      exact (rd _).mono (fun z hz => let ⟨_, k, e⟩ := Sub.mem_map_selection_iff.1 hz; e ▸ Sub.mem_pi.1 k d) (this (Sub.mem_map_selection_iff.2 ⟨z, hz, rfl⟩))
    have := mul_le_mul_of_nonneg_left (sub_length_mono ((Sub.map_mono _ l).trans (values_mul_le e θ _))) (Real.log_natCast_nonneg (Nat.card O))
    rw [mo.ε_pi] at x
    simp only [mo.length_eq_card_mul_length, card_prod, Fintype.card_fin, Nat.cast_mul] at a
    exact a.trans (by gcongr; exact x.trans this)
  have n : u *ᵥ v ≠ 0 := fun z => v0 (funext fun i => by
    have := ui (a₁ := fun i => (v i : ℚ)) (a₂ := 0) (funext fun k => by
      have := congrArg (Int.cast : ℤ → ℚ) (congrFun z k); simpa [mulVec, dotProduct] using this)
    simpa using congrFun this i)
  obtain ⟨⟨⟨⟨k, j⟩, d⟩, i⟩, n⟩ := Function.ne_iff.1 n
  by_contra! l
  refine hθ (fun z => (u *ᵥ v) (((k, z.1.1), z.1.2), z.2)) ((hs _).2 ⟨Function.ne_iff.2 ⟨((j, d), i), n⟩, fun z => ?_⟩) (funext fun q => ?_)
  · have := (l (((k, z.1.1), z.1.2), z.2)).le
    rw [Real.exp_nat_mul, Real.exp_log two_pos] at this
    exact_mod_cast this
  · refine Eq.trans ?_ (congrFun ((hu _).1 ⟨v, rfl⟩) (k, q))
    simp only [AddMonoidHom.mk'_apply, Fintype.sum_prod_type, ev]
    rw [Finset.sum_eq_single k (fun _ _ h => by simp [h.symm]) (by simp)]
    simp only [if_true]
end N

end TranscendenceDegreeOne.E
