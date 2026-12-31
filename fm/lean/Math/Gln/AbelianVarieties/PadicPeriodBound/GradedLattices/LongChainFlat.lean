import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.Part01
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.Main
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices.Ar
open AbcFoundations HCone HeightLimitLattices
universe u v
open Setup Classical HeightLimitLattices.Nm
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith} {s ρ : ℕ} {D : Rd S s}
  (Λ : Long D ρ) {F : Type} [Field F]

theorem chainDist_nonneg₂ {L : Type} [RkLat L] (c : ℕ → L) (n x y) : 0 ≤ dG c n x y := by
  unfold dG; split_ifs; exacts [dist_nonneg, le_rfl]
theorem gradedDist_smul {L : Type} [RkLat L] (c : ℕ → L) (n) (t : ℝ≥0) (x y) : dG c n (t • x) (t • y) = t * dG c n x y := by
  unfold dG; split_ifs
  · rw [Gr.LengthPreservingMonotoneMap.smul, Gr.LengthPreservingMonotoneMap.smul, HCone.dist_smul]
  · rw [mul_zero]
instance : NeZero Λ.l := ⟨by have := Λ.two; omega⟩
theorem N_eq (j) : S.N j = D.Nf j * Λ.l ^ Λ.I j := by rw [← Λ.pow]; exact (D.num j).2.1
theorem dvd_N (j) {b} (h : b ≤ Λ.I j) : D.Nf j * Λ.l ^ b ∣ S.N j := by
  rw [N_eq Λ j]; exact mul_dvd_mul_left _ (pow_dvd_pow _ h)
theorem gd {z : Rd.Fm S ρ} (h : D.Good z) : ∀ᶠ j in (S.U : Filter ℕ), Gd (D.Nf j) (z j) :=
  let ⟨_, h⟩ := h
  h.mono fun j ⟨⟨d, hd⟩, _, a⟩ y => (a fun k => d * y k).imp fun Z e k => by rw [e, hd, Nat.cast_mul, mul_assoc]
abbrev pj (S : Setup R Kd) (j : ℕ) (ω : S.Hat j × Fin (S.P₀ j ^ S.P₀ j).factorial) : R → ZMod (S.N j) := ω.1.1.1
abbrev LevelFiltrationOfSetoid (W : LeveledPartitionPartyModel F) (j : ℕ) (y : Setoid (R → ZMod (S.N j))) : W.M.F := FS W (S.ν j).e (pj S j) y
abbrev TT (W : LeveledPartitionPartyModel F) (j : ℕ) (z : Fz ρ R (S.N j)) : W.M.F := TS W (S.ν j).e (pj S j) (D.Nf j) Λ.l (Λ.I j) z
theorem uz {j} (z : Fz ρ R (S.N j)) : Unif fun ω : S.Hat j => Set.rangeFactorization (zv z) ω.1.1 := by
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
  refine Finset.card_bijective (((Equiv.addRight (b - a)).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))
    (Equiv.bijective _) fun ω => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff, funext_iff]
  refine forall_congr' fun k => ?_
  change z k ⬝ᵥ ω.1.1 = z k ⬝ᵥ a ↔ z k ⬝ᵥ (ω.1.1 + (b - a)) = z k ⬝ᵥ b
  rw [dotProduct_add, dotProduct_sub]
  exact ⟨fun e => by rw [e]; ring, fun e => by linear_combination e⟩
theorem uz₀ {j} (z : Fz ρ R (S.N j)) : Unif fun ω => ((fun k : Empty => (fun k _ => k : ∀ _ : Empty, _ → Empty) k ω),
    Set.rangeFactorization (zv z) (pj S j ω)) := by
  have := ((unif_fst (S.P₀ j ^ S.P₀ j).factorial).compP (uz z)).compP (unif_equiv (Equiv.uniqueProd _ (Empty → Empty)).symm)
  convert this using 2
  exact Prod.ext (Subsingleton.elim _ _) rfl
def xx (j : ℕ) : LeveledPartitionParty Name := wp (wt Empty ρ (Λ.I j)) (fun i => vr (S.ν j).e (Setoid.ker
  (YY (Γ := fun _ => Empty) (pj S j) (D.Nf j) Λ.l (Λ.I j) (Λ.z j) (fun k _ => k) i))) Finset.univ
theorem longChain_element_plus (j) : (xx Λ j).Plus := ⟨_, wp_on _ fun _ _ => partitionVariable_on _ _⟩
theorem n_pos (j) : 0 < Λ.n j := by
  exact_mod_cast (pow_pos (Ba.levelLogScale_pos (S := S) j) 4).trans_le (Λ.n_ge j)
theorem TT_span (W : LeveledPartitionPartyModel F) {j} {z z'} (e : sp z = sp z') : TT Λ W j z = TT Λ W j z' :=
  boxSum_congr fun _ hb => congrArg _ (loS_span (dvd_N Λ j hb.le) e)
theorem TT_eq (W : LeveledPartitionPartyModel F) {j} (h : Gd (D.Nf j) (Λ.z j)) : TT Λ W j (Λ.z j) = W.F (xx Λ j) :=
  (rk1 W _ _ (N_eq Λ j) h _ (uz₀ _)).1
theorem I_ge : ∀ᶠ j in (S.U : Filter ℕ), 2 ≤ Λ.I j := ((S.P₀_top.mono_left S.le).eventually_gt_atTop Λ.l).mono fun j h => by
  rw [Λ.pow] at h
  by_contra a
  have := Nat.pow_le_pow_right (NeZero.pos Λ.l) (show Λ.I j ≤ 1 by omega)
  rw [pow_one] at this
  omega
theorem exists_log_card_pi_zmod_le : ∃ c : ℕ, ∀ j, Real.log (card (R → ZMod (S.N j))) ≤ c * S.LevelLogScale j ∧ card (R → ZMod (S.N j)) ≤ S.P₀ j ^ c := by
  obtain ⟨c, h⟩ := At.N_le (S := S)
  have a : ∀ j, card (R → ZMod (S.N j)) ≤ S.P₀ j ^ (c * card R) := fun j => by
    rw [card_fun, ZMod.card, pow_mul]; exact Nat.pow_le_pow_left (h j) _
  refine ⟨_, fun j => ⟨?_, a j⟩⟩
  rw [Setup.LevelLogScale, ← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast card_pos) (by exact_mod_cast a j)
theorem det_of {j} (y : Setoid (R → ZMod (S.N j))) :
    Det (card (R → ZMod (S.N j))) ⊤ (y.comap fun ω : S.Hat j => ω.1.1) := fun ω =>
  let ⟨t, a, b⟩ := At.det_top (fun ω : S.Hat j => ω.1.1) ω
  ⟨t, a, fun ω' e => let ⟨x, m, k⟩ := b ω' e; ⟨x, m, show y x.1.1 ω'.1.1 from (show x.1.1 = ω'.1.1 from k) ▸ y.refl' _⟩⟩
theorem tight_setoid_family (y : ∀ j, Setoid (R → ZMod (S.N j))) :
    Reg.Tight (R := S.reg) fun i => S.sc i.1 • LevelFiltrationOfSetoid (A.res i.2.1) i.1 (y i.1) :=
  let ⟨c, h⟩ := exists_log_card_pi_zmod_le (S := S)
  Ba.tight_of_small uniform_variable_laws (Y := fun i => (y i.1).comap fun ω => ω.1.1) ⟨c, .of_forall fun i => ⟨_, (h i.1).1, det_of _⟩⟩
theorem TT_le : ∃ C : ℝ, ∀ (F : Type) [Field F] (W : LeveledPartitionPartyModel F) j z, nrm (TT Λ W j z) ^ 2 / Λ.n j ≤ C := by
  obtain ⟨c, h⟩ := exists_log_card_pi_zmod_le (S := S)
  refine ⟨16 * c, fun F _ W j z => ?_⟩
  have L := Ba.one_le_logScale₂ (S := S) j
  have a := dist_boxSum (fun b => LevelFiltrationOfSetoid W j (loS z (D.Nf j * Λ.l ^ b))) (fun _ => (0 : ℝ≥0) • 0) (Λ.I j)
  rw [← smul_boxSum] at a
  simp only [HCone.zero_smul] at a
  have nf : ∀ y, dist (LevelFiltrationOfSetoid W j y) 0 ≤ 2 * √(c * S.LevelLogScale j) := fun y =>
    (Ba.nrm_le (nameLaws (S.ν j) W) (det_of y)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h j).1) two_pos.le)
  have b : nrm (TT Λ W j z) ≤ Λ.I j * (2 * √(c * S.LevelLogScale j)) := a.trans ((Finset.sum_le_sum fun b _ => nf _).trans_eq (by simp))
  have i : (Λ.I j : ℝ) ≤ 2 * S.LevelLogScale j := by
    have := Real.log_le_log two_pos (show (2 : ℝ) ≤ Λ.l by exact_mod_cast Λ.two)
    rw [Setup.LevelLogScale, Λ.pow, Nat.cast_pow, Real.log_pow]
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Λ.I j)]
  rw [div_le_iff₀ (by exact_mod_cast n_pos Λ j)]
  refine (pow_le_pow_left₀ (nrm_nonneg _) (b.trans (mul_le_mul_of_nonneg_right i (by positivity))) 2).trans ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ L (show 3 ≤ 4 by decide)).trans (Λ.n_ge j)) (Nat.cast_nonneg c)
  linarith

theorem near_le (hG : GrdLaws) : ∃ C : ℝ, ∀ (F : Type) [Field F] (W : LeveledPartitionPartyModel F) j z k (a : Fin ρ → ZMod (S.N j)),
    Gd (D.Nf j) (Λ.z j) → Gd (D.Nf j) z → sp z = sp (Λ.z j) → dG (chn (W.F (xx Λ j)) (Λ.n j)) (2 * Λ.n j)
      (LevelFiltrationOfSetoid W j (hiS (z k + ∑ k', (Λ.l * a k') • z k') (D.Nf j))) (LevelFiltrationOfSetoid W j (hiS (z k) (D.Nf j))) ≤ C := by
  obtain ⟨C, hC⟩ := TT_le Λ
  obtain ⟨m, m0, hm⟩ := dist_clip_le_norm_sq_div
  refine ⟨2 * (C * m + 1), fun F _ W j z k a g₀ g e => (hG.near _ _ _ _ (n_pos Λ j)).trans ?_⟩
  obtain ⟨c, hc⟩ := S.N_le
  obtain ⟨g', e'⟩ := gradedLattices_lemma2 (l := Λ.l) ⟨Λ.I j * c, by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, pow_mul, ← Λ.pow]; exact (hc j).2⟩ g k a
  have h₁ := (rk1 W (S.ν j).e _ (N_eq Λ j) g _ (uz₀ _)).2.2.1 k
  have h₂ := (rk1 W (S.ν j).e _ (N_eq Λ j) g' _ (uz₀ _)).2.2.1 k
  have t := TT_eq Λ W g₀
  rw [show TS _ _ _ _ _ _ _ = _ from (TT_span Λ W e).trans t] at h₁
  rw [show TS _ _ _ _ _ _ _ = _ from (TT_span Λ W (e'.trans e)).trans t, Function.update_self] at h₂
  rw [h₁, h₂, boxSum_congr fun b hb => by
    rw [loS_span (dvd_N Λ j hb.le) e', near_eq (by rw [mul_assoc, ← pow_succ]; exact dvd_N Λ j hb)], dist_self,
    show mass (W.M.Sub Unit) = 1 from W.mass, Real.sqrt_one]
  have := (hm F W (W.F (xx Λ j)) (Λ.n j) ⟨1, _, longChain_element_plus Λ j, (one_smul _ _).symm⟩ (by exact_mod_cast n_pos Λ j)).trans
    (mul_le_mul_of_nonneg_right (t ▸ hC F W j _) m0)
  linarith

theorem St_le {j} (h : Gd (D.Nf j) (Λ.z j)) {k} (hk : k ∈ Λ.St j) : A.mv (S.reg.π j k) (A.F (xx Λ j)) = A.F (xx Λ j) := by
  have i : Iso (A.mv (S.reg.π j k)) := ⟨A.isometry_mv _, fun _ _ => A.mv_smul _ _ _, fun _ _ => A.mv_box _ _ _⟩
  rw [← TT_eq Λ A.toLeveledPartitionPartyModel h]
  refine (i.boxSum _ _).trans (boxSum_congr fun b _ => ?_)
  refine ((nameLaws (S.ν j) A.toLeveledPartitionPartyModel).mv (ResiduesAndBoxes.perm _ k) ((Λ.lo j b).comap Prod.fst)).trans
    (congrArg (fun y => A.F ((S.ν j).par y)) (?_ : _ = (Λ.lo j b).comap Prod.fst))
  refine Setoid.ext fun ω ω' => ?_
  obtain ⟨ω, rfl⟩ := (ResiduesAndBoxes.perm _ k).surjective ω
  obtain ⟨ω', rfl⟩ := (ResiduesAndBoxes.perm _ k).surjective ω'
  rw [Setoid.comap_rel, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact (Setoid.ext_iff.1 (hk b) ω.1 ω'.1).symm

theorem flat_one (hG : GrdLaws) (W : LeveledPartitionPartyModel F) {j} {z : Fz ρ R (S.N j)} {ι : Type} [Fintype ι] {Γ : ι → Type}
    [∀ k, Fintype (Γ k)] (f : ∀ k, S.Hat j → Γ k) {ε : ℝ} (g₀ : Gd (D.Nf j) (Λ.z j)) (g : Gd (D.Nf j) z) (e : sp z = sp (Λ.z j))
    (hI : 2 ≤ Λ.I j) (hw : card ((∀ k, Γ k) × Set.range (zv z)) ≤ S.P₀ j ^ S.P₀ j)
    (h : IsNearUniform ε fun ω => ((fun k => f k ω), Set.rangeFactorization (zv z) ω.1.1)) :
    ∃ Ψ : (ι ⊕ Option (Fin ρ) → ℝ≥0) → W.M.F, ((∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) ∧ (∀ (c : ℝ≥0) a, Ψ (c • a) = c • Ψ a) ∧
      ∀ k, ∃ x : LeveledPartitionParty Name, x.Plus ∧ Ψ (Pi.single k 1) = W.F x) ∧
      (∀ a b, dist (Ψ a) (Ψ b) ^ 2 = ∑ k, Real.log (card (GT Γ (G0 (D.Nf j) z) (Fin (Λ.l ^ Λ.I j)) k)) * ((a k : ℝ) - b k) ^ 2) ∧
      (∀ a b, dG (chn (W.F (xx Λ j)) (Λ.n j)) (2 * Λ.n j) (Ψ a) (Ψ b) = dist (Ψ a) (Ψ b)) ∧
      (∀ J : Set ι, dist (Ψ ((Sum.inl '' J).indicator 1)) (W.F ((S.ν j).par (Setoid.ker fun ω (k : J) => f k ω))) ≤
        2 * √(ε * Real.log (card (∀ k, Γ k)) + 1)) ∧
      Ψ (Pi.single (.inr none) 1) = LevelFiltrationOfSetoid W j (loS z (D.Nf j)) ∧
      ∀ k, Ψ (Pi.single (.inr (some k)) 1) = LevelFiltrationOfSetoid W j (hiS (z k) (D.Nf j)) := by
  obtain ⟨f', u, hp⟩ := couple₂ (S.ν j) hw h (uz z)
  obtain ⟨-, p, -, Ψ, a, b, c, d, i₁, i₂, i₃⟩ := rk1 W (S.ν j).e (pj S j) (N_eq Λ j) g (fun k ω => f' ω k) u
  rw [show TS _ _ _ _ _ _ _ = _ from (TT_span Λ W e).trans (TT_eq Λ W g₀)] at p d
  refine ⟨Ψ, ⟨a, b, ?_⟩, c, fun x y => hG.flat _ _ _ _ (n_pos Λ j) (step_cont W (longChain_element_plus Λ j) (p Λ.two hI Λ.pos)) (d x y),
    fun J => ?_, i₂, i₃⟩
  · rintro (k | _ | k)
    · refine ⟨_, ⟨_, LeveledPartitionParty.isOn_F (partitionVariable_on _ _)⟩, (congrArg Ψ ?_).trans (i₁ {k})⟩
      ext i; simp [Pi.single_apply, Set.indicator_apply]
    exacts [⟨_, ⟨_, LeveledPartitionParty.isOn_F (partitionVariable_on _ _)⟩, i₂⟩, ⟨_, ⟨_, LeveledPartitionParty.isOn_F (partitionVariable_on _ _)⟩, i₃ k⟩]
  · have e0 : 0 ≤ ε := (FiniteEntropy₂.prob_nonneg₅ _).trans hp
    have : ∀ k, Nonempty (Γ k) := fun k => .map (f k) inferInstance
    rw [i₁, dist_comm]
    refine (dist_near W (S.ν j).e (f := fun ω (i : J) => f i ω.1) (f' := fun ω (i : J) => f' ω i)
      ((probability_mono_of_imp fun ω h e => h (funext fun i => congrFun e i.1)).trans hp)).trans ?_
    have : card (∀ i : J, Γ i) ≤ card (∀ i, Γ i) := card_le_of_surjective (fun x i => x i) fun y =>
      ⟨fun i => if h : i ∈ J then y ⟨i, h⟩ else Classical.arbitrary _, funext fun i => dif_pos i.2⟩
    have p0 : (0 : ℝ) < card (∀ i : J, Γ i) := by exact_mod_cast Fintype.card_pos
    gcongr

end PeriodBoundGradedLattices.Ar
