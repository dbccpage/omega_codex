import Gln.AbelianVarieties.PadicPeriodBound.JetGap.IntegralCoordinates

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem PP Classical
open scoped ENNReal
namespace Lq
variable {A : Arith}

theorem def_le {dg : Degree A} {C : ℝ} (T : TauLaws dg) (H : HtLaws dg C) {ι : Type} [Fintype ι] (ℓ : Nat.Primes)
    {S S' : A.M.Sub ι} {Q : Form ι} (hS : A.Word S) (hS' : A.Word S') (hQ : Q.PosDef) :
    (A.pl ℓ).T.rel (A.bar ℓ (S ⊔ S')) (A.bar ℓ S ⊔ A.bar ℓ S') ≠ ∞ ∧ Real.log ℓ * A.supDef ℓ S S' +
      HeightForForm dg (S ⊔ S') Q + HeightForForm dg (S ⊓ S') Q ≤ HeightForForm dg S Q + HeightForForm dg S' Q + 40 * C * mu (card ι) := by
  have p3 := posDef_orthogonalSumForm hQ hQ
  have w := Arith.word_osum_of_word hS hS'
  have wi := Arith.word_inf hS hS'
  have h1 := H.gate (fromCols (1 : Matrix ι ι ℚ) (-1 : Matrix ι ι ℚ)) (S.oplus S') _ Q 1 w p3 hQ (fun x => by
    rw [re_dif, orthogonalSumForm_apply]
    nlinarith [sub_le_two hQ.nonneg (fun i => x (.inl i)) (fun i => x (.inr i)), four_le_exp,
      hQ.nonneg (fun i => x (.inl i)), hQ.nonneg (fun i => x (.inr i))])
  have h2 := T.int (fromCols (1 : Matrix ι ι ℤ) (-1 : Matrix ι ι ℤ)) _ w
  have sm := dg.summable (fromCols (1 : Matrix ι ι ℤ) (-1 : Matrix ι ι ℤ)) _ w
  have e : A.tauAtE ℓ (fromCols (1 : Matrix ι ι ℤ) (-1 : Matrix ι ι ℤ)) (S.oplus S') =
      (A.pl ℓ).T.rel (A.bar ℓ (S ⊔ S')) (A.bar ℓ S ⊔ A.bar ℓ S') := by
    rw [Arith.tauAtE, cast_dif, map_dif, A.bar_oplus, Sub.map_fromCols, ← neg_one_smul ℤ (1 : Matrix ι ι ℤ),
      Sub.map_smul_of_isUnit isUnit_one.neg, Sub.map_one, Sub.map_one]
  have h0 : _ ≤ A.tau _ _ := (Arith.summable_tau sm).le_tsum ℓ fun q _ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Arith.tauAt_eq, e] at h0
  refine ⟨e ▸ Arith.tauAtE_ne_top ℓ sm, ?_⟩
  rw [cast_dif] at h2
  rw [map_dif, ker_dif] at h1
  have di : Function.Injective (fromRows (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ)).mulVec := fun x y e => by
    funext i; simpa using congrFun e (.inl i)
  have h3 := H.inj _ (S ⊓ S') _ wi p3 di
  have h4 := T.split (fromRows (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) (fromCols 1 0) _ wi
    (by simp [fromCols_mul_fromRows])
  rw [cast_diag] at h4
  have h5 := H.mono (S ⊓ S') Q _ 0 wi hQ (posDef_pull4 formLaws p3 di) (fun x => by
    rw [pull_apply, re_diag, orthogonalSumForm_apply]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, Real.exp_zero, one_mul]
    linarith [hQ.nonneg x])
  have h6 := H.osum S S' _ _ hS hS' hQ hQ
  have m0 := mu_nonneg (card ι)
  have m1 : mu (card ι + card ι) ≤ 4 * mu (card ι) := by rw [← two_mul]; exact mu_two_mul _
  have m2 : mu (card ι + card (ι ⊕ ι)) ≤ 16 * mu (card ι) := by
    have := mu_mono (show card ι + card (ι ⊕ ι) ≤ 2 * (2 * card ι) by rw [card_sum]; omega)
    linarith [mu_two_mul (2 * card ι), mu_two_mul (card ι)]
  rw [add_comm (card (ι ⊕ ι))] at h1
  have C0 : 0 ≤ C := by linarith [H.one_le]
  have := mul_le_mul_of_nonneg_left m1 C0
  have := mul_le_mul_of_nonneg_left m2 C0
  have := mul_le_mul_of_nonneg_right H.one_le m0
  have := length_le_mu (S ⊔ S')
  have := (abs_le.1 h3).2
  have := (abs_le.1 h6).2
  have := h2.1
  rw [Arith.supDef]
  linarith

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]
omit [Fintype ι] [Fintype κ] in
theorem permMatrix_eq_selection_symm (R : Type) [CommRing R] (e : ι ≃ κ) : bijectionMatrix R e = sel R e.symm := by
  ext k i
  by_cases h : e i = k <;> simp [bijectionMatrix, sel, h, e.eq_symm_apply]
theorem selection_mul_selection_symm₃ (R : Type) [CommRing R] (e : ι ≃ κ) : sel R e * sel R e.symm = 1 := by
  rw [sel_mul_sel_eq_sel_comp, e.symm_comp_self]; exact sel_id_eq_one
theorem perm_comap (e : ι ≃ κ) (S : A.M.Sub ι) : Arith.perm e S = S.comap (sel ℚ e) := by
  rw [Arith.perm, permMatrix_eq_selection_symm]
  exact Sub.map_eq_comap (selection_mul_selection_symm₃ ℚ e.symm) (selection_mul_selection_symm₃ ℚ e) _
theorem length_perm_eq (e : ι ≃ κ) (S : A.M.Sub ι) : lg (Arith.perm e S) = lg S := by
  refine le_antisymm (length_map_le₆ _ _) ?_
  have := length_map_le₆ (sel ℚ e) (Arith.perm e S)
  rwa [Arith.perm, Sub.map_map, permMatrix_eq_selection_symm, selection_mul_selection_symm₃, Sub.map_one, ← permMatrix_eq_selection_symm] at this
theorem bar_perm (ℓ) (e : ι ≃ κ) (S : A.M.Sub ι) : A.bar ℓ (Arith.perm e S) = (A.bar ℓ S).map (sel ℤ e.symm) := by
  rw [← Arith.bar_img_split ℓ (selection_mul_selection_symm₃ ℤ e), Arith.perm, permMatrix_eq_selection_symm]
  congr 2
  ext a b
  simp [sel, intCastMatrix₂]
end

variable {G σ μ μ₁ ν β : Type} [Fintype G] [Fintype σ] [Fintype μ] [Fintype μ₁] [Fintype ν] [Fintype β] (e : μ ≃ μ₁ × ν)
  {S S' : A.M.Sub ((G × σ × μ₁) × β)}
theorem mem_blockCopies_iff {x} : x ∈ (cpS e S).1 ↔ ∀ i, (fun p => x ((p.1.1, p.1.2.1, e.symm (p.1.2.2, i)), p.2)) ∈ S.1 := by
  rw [cpS, perm_comap, Sub.mem_comap_selection_iff, Sub.mem_pi]; rfl
theorem blockCopies_mono (h : S ≤ S') : cpS e S ≤ cpS e S' := Sub.map_mono _ (Sub.pi_mono fun _ => h)
theorem blockCopies_sup : cpS e (S ⊔ S') = cpS e S ⊔ cpS e S' :=
  (congrArg _ (Sub.pi_sup (fun _ => S) fun _ => S')).trans (Sub.map_sup _ _ _)
theorem length_blockCopies : lg (cpS e S) = card ν * lg S := by rw [cpS, length_perm_eq, length_pi₂]; simp
theorem word_blockCopies (h : A.Word S) : A.Word (cpS e S) := Arith.word_map _ (Arith.word_pi fun _ => h)
theorem supDefect_blockCopies_le (ℓ) (f : (A.pl ℓ).T.rel (A.bar ℓ (S ⊔ S')) (A.bar ℓ S ⊔ A.bar ℓ S') ≠ ∞) :
    A.supDef ℓ (cpS e S) (cpS e S') ≤ card ν * A.supDef ℓ S S' := by
  rw [Arith.supDef, ← blockCopies_sup, cpS, cpS, cpS, bar_perm, bar_perm, bar_perm, ← Sub.map_sup, Arith.bar_pi, Arith.bar_pi,
    Arith.bar_pi, ← Sub.pi_sup, Arith.supDef, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) f)
    ((PreLen.rel_map_le _ _ _ _).trans ((PreLen.rel_pi _ _ _).le.trans ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
include e in
theorem card_prod_eq_card_mul_card_prod : card ((G × σ × μ) × β) = card ν * card ((G × σ × μ₁) × β) := by
  simp only [card_prod, card_congr e]; ring
theorem map_blockCopies_le (t : Matrix ((G × σ × μ₁) × β) ((G × σ × μ₁) × β) ℚ) (t' : Matrix ((G × σ × μ) × β) ((G × σ × μ) × β) ℚ)
    (h : ∀ x y, t' x y = if (e x.1.2.2).2 = (e y.1.2.2).2 then
      t ((x.1.1, x.1.2.1, (e x.1.2.2).1), x.2) ((y.1.1, y.1.2.1, (e y.1.2.2).1), y.2) else 0) :
    (cpS e S).map t' ≤ cpS e (S.map t) := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_blockCopies_iff e).2 fun i => ⟨_, (mem_blockCopies_iff e).1 hx i, funext fun p => ?_⟩
  rw [act_apply, act_apply]
  refine Finset.sum_of_injOn (fun p => ((p.1.1, p.1.2.1, e.symm (p.1.2.2, i)), p.2)) ?_ (fun _ _ => Finset.mem_univ _) ?_ ?_
  · rintro ⟨⟨a, b, c⟩, d⟩ - ⟨⟨a', b', c'⟩, d'⟩ - k
    simpa using k
  · intro y _ n
    rw [h, if_neg, zero_smul]
    intro k
    rw [Equiv.apply_symm_apply] at k
    exact n ⟨((y.1.1, y.1.2.1, (e y.1.2.2).1), y.2), by simp, by simp [show i = _ from k]⟩
  · intro y _
    simp [h]

variable {L : Type} [Field L] [NumberField L] {n : ℕ}
omit [Fintype G] [Fintype σ] [Fintype μ] [Fintype μ₁] [Fintype ν] in
theorem auxMatrix_map_ringHom {O O' : Type} [CommRing O] [CommRing O'] (f : O →+* O') (θ : Matrix (G × σ × μ₁) (G × σ × μ₁) O) :
    cp e (θ.map f) = (cp e θ).map f := by
  ext x y; simp only [cp, map_apply]; split_ifs <;> simp
theorem image_blockCopies_le (θ : Matrix (G × σ × μ₁) (G × σ × μ₁) (𝓞 L)) (S : A.M.Sub ((G × σ × μ₁) × B L)) :
    Arith.img (zM (cp e θ)) (cpS e S) ≤ cpS e (Arith.img (zM θ) S) := map_blockCopies_le e _ _ fun x y => by
  simp only [intCastMatrix₂, map_apply, zM, cp]; split_ifs <;> simp
theorem image_le_map_of_clear_denominator {G : Type} [Fintype G] (K : ChartLaws L) {θ₀ : Matrix G G (𝓞 L)} {θ : Matrix G G L} {c : L}
    (h : θ₀.map (algebraMap _ _) = c • θ) {S : A.M.Sub (G × B L)} (s : Stable S) : Arith.img (zM θ₀) S ≤ S.map (ratM θ) := by
  rw [Arith.img, cast_integralMatrix_eq_rationalMatrix, h, smul_eq_mul_diagonal, K.rat_mul, ← Sub.map_map]
  exact Sub.map_mono _ (s c)
theorem exists_representsMatrix_scalar [Group G] (dc : DecidableEq (G × σ × μ)) [Nonempty σ] (r : Res L n) (c : En μ r.O) (π : G →* GG Name)
    (z : Tm A.toLeveledPartitionPartyModel σ) : ∃ t, Mx r (scal G σ c) t ∧ Arith.img t (ext L (Ov.kap π μ z)) ≤ ext L (Ov.kap π μ z) := by
  obtain ⟨t, ht⟩ := exists_representingMatrix c
  refine ⟨fun x y => if x.1.1 = y.1.1 ∧ x.1.2.1 = y.1.2.1 then t (x.1.2.2, x.2) (y.1.2.2, y.2) else 0, ?_, ?_⟩
  · rintro ⟨g, s, m⟩ b ⟨g', s', m'⟩
    change c (fun m'' => _) m' = _
    by_cases k : g' = g ∧ s' = s
    · simp only [if_pos k]
      rw [← ht]
      refine congrFun (congrArg c (funext fun m'' => ?_)) m'
      simp [Pi.single_apply, k]
    · simp only [if_neg k]
      refine (congrFun (congrArg c (show _ = 0 from funext fun m'' => ?_)) m').trans (by simp)
      exact Pi.single_eq_of_ne (fun e => k ⟨congrArg (·.1) e, congrArg (·.2.1) e⟩) _
  have mem : ∀ x, x ∈ (ext L (Ov.kap π μ z)).1 ↔ ∀ b g m, (fun s => x ((g, s, m), b)) ∈ ((A.act.hom (π g)).app σ (z ())).1 :=
    fun x => Sub.mem_pi.trans (forall_congr' fun b => mem_inducedSub.trans (forall_congr' fun g => by
      rw [Hom.app_pi]; exact Sub.mem_pi))
  rintro _ ⟨x, hx, rfl⟩
  refine (mem _).2 fun b g m => ?_
  convert sum_mem (t := Finset.univ) fun (p : μ × B L) _ => Submodule.smul_mem _ (t (m, b) p : ℚ) ((mem _).1 hx p.2 g p.1) using 1
  funext s
  rw [act_apply, Finset.sum_apply]
  refine (Finset.sum_of_injOn (fun p : μ × B L => ((g, s, p.1), p.2)) ?_ (fun _ _ => Finset.mem_univ _) ?_ ?_).symm
  · rintro ⟨a, b⟩ - ⟨a', b'⟩ - k
    simpa using k
  · intro y _ n
    change ((ite _ _ _ : ℤ) : ℚ) • _ = _
    rw [if_neg, Int.cast_zero, zero_smul]
    rintro ⟨k, k'⟩
    exact n ⟨(y.1.2.2, y.2), by simp, by simp [show g = _ from k, show s = _ from k']⟩
  · intro y _
    change _ = ((ite _ _ _ : ℤ) : ℚ) • _
    rw [if_pos ⟨rfl, rfl⟩]; rfl
end Lq

end PeriodBoundJetGap
