import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.OperatorAlgebra

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {b : Base} {V : Type} [Fintype V] {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {ι ι' κ κ' μ ν ν' : ExponentialSizeIndexSets b}
  {a a' a'' : MonomialBoxLevel b V} (S : Sys W b k)
def IsAlmostBijective (ι κ : ExponentialSizeIndexSets b) (f : ∀ j, ι.ι j → κ.ι j) : Prop := (∀ᶠ j in (b.U : Filter ℕ), Function.Injective (f j)) ∧ ι.Sim κ
theorem IsAlmostBijective.qi {f} (h : IsAlmostBijective ι κ f) : IsQuasiIsomorphism₂ (k := k) fun j => mx _ (f j) := .mx h.1 h.2
theorem IsAlmostBijective.of {f : ∀ j, ι.ι j → κ.ι j} (g : ∀ j, κ.ι j → ι.ι j) (l : ∀ j x, g j (f j x) = x) (r : ∀ j x, f j (g j x) = x) : IsAlmostBijective ι κ f :=
  ⟨.of_forall fun j => Function.LeftInverse.injective (l j), .of_eq (.of_forall fun j => card_congr ⟨_, _, l j, r j⟩)⟩
theorem IsAlmostBijective.id : IsAlmostBijective ι ι fun _ x => x := .of (fun _ x => x) (fun _ _ => rfl) fun _ _ => rfl
theorem IsAlmostBijective.comp {f g} (h' : IsAlmostBijective κ μ g) (h : IsAlmostBijective ι κ f) : IsAlmostBijective ι μ fun j x => g j (f j x) := ⟨(h'.1.and h.1).mono fun _ a => a.1.comp a.2, h.2.trans h'.2⟩
theorem IsAlmostBijective.map {f g} (h : IsAlmostBijective ι κ f) (h' : IsAlmostBijective ν ν' g) : IsAlmostBijective (ι.mul ν) (κ.mul ν') fun j x => (f j x.1, g j x.2) :=
  ⟨(h.1.and h'.1).mono fun _ a => a.1.prodMap a.2, h.2.mul h'.2⟩
theorem IsAlmostBijective.sw : IsAlmostBijective ((ι.mul μ).mul ν) ((ι.mul ν).mul μ) fun _ x => ((x.1.1, x.2), x.1.2) := .of (fun _ x => ((x.1.1, x.2), x.1.2)) (fun _ _ => rfl) fun _ _ => rfl
theorem IsAlmostBijective.swap : IsAlmostBijective (ι.mul ν) (ν.mul ι) fun _ x => (x.2, x.1) := .of (fun _ x => (x.2, x.1)) (fun _ _ => rfl) fun _ _ => rfl
theorem IsAlmostBijective.assoc : IsAlmostBijective ((ι.mul μ).mul ν) (ι.mul (μ.mul ν)) fun _ x => (x.1.1, x.1.2, x.2) := .of (fun _ x => ((x.1, x.2.1), x.2.2)) (fun _ _ => rfl) fun _ _ => rfl
theorem IsAlmostBijective.assoc' : IsAlmostBijective (ι.mul (μ.mul ν)) ((ι.mul μ).mul ν) fun _ x => ((x.1, x.2.1), x.2.2) := .of (fun _ x => (x.1.1, x.1.2, x.2)) (fun _ _ => rfl) fun _ _ => rfl
theorem operator_indexMatrix {f g} (h' : IsAlmostBijective κ μ g) (h : IsAlmostBijective ι κ f) (x) :
    S.op (fun j => mx _ (g j)) (S.op (fun j => mx _ (f j)) x) = S.op (fun j => mx _ fun y => g j (f j y)) x := by
  rw [← S.op_mul _ _ h'.qi h.qi]; simp only [functionMatrix_mul]; rfl
theorem op_id (x : S.X ι) : S.op (fun _ => mx _ fun y => y) x = x := by simp only [functionMatrix_id₂, S.op_one]
theorem copy_operator_comm {θ : Mat k κ ι} (q : IsQuasiIsomorphism₂ θ) (ρ : RenamingFamily ν) (x) :
    S.cp ρ (S.op θ x) = S.op (ι := ι.mul ν) (κ := κ.mul ν) (fun j => θ j ⊗ₖ (1 : Matrix (ν.ι j) _ _)) (S.cp ρ x) :=
  (S.copies_operator_compat ρ ρ θ _ q .one (.of_forall fun _ _ _ n => by rw [by_contra fun e => n (one_apply_ne e)]) x).symm
theorem copy_eq_copyOperator (ρ : RenamingFamily ν) (x : S.X ι) : S.cp ρ x = cop S (κ := ι.mul ν) ν (fun _ y => y) ρ x := (op_id S _).symm
section
variable {f : ∀ j, ι.ι j × ν.ι j → κ.ι j} (h : IsAlmostBijective (ι.mul ν) κ f) (ρ : RenamingFamily ν)
include h
theorem cop_iso : Iso (cop S ν f ρ) :=
  have p := S.op_iso _ (h.qi (k := k)); have q := S.cp_iso (ι := ι) ρ
  ⟨p.1.comp q.1, fun c x => by rw [cop, q.2.1, p.2.1]; rfl, fun x y => by rw [cop, q.2.2, p.2.2]; rfl⟩
theorem rename_copies_rename (g g' x) : S.ren g (cop S ν f ρ (S.ren g' x)) = cop S ν f (fun j q => g j * ρ j q * g' j) x := by
  rw [cop, S.rename_operator_comm _ _ h.qi, S.rename_copies_rename₂]; rfl
theorem rename_copies_of_commute (g x) (c : ∀ j q, Commute (g j) (ρ j q)) : S.ren g (cop S ν f ρ x) = cop S ν f ρ (S.ren g x) := by
  have p := rename_copies_rename S h ρ g 1 x; have q := rename_copies_rename S h ρ 1 g x
  rw [S.rename_one₂ 1 (.of_forall fun _ => rfl)] at p q
  rw [p, q]; simp only [Pi.one_apply, mul_one, one_mul, (c _ _).eq]
theorem reindex_copies {g} (h' : IsAlmostBijective κ μ g) (x) : S.op (fun j => mx _ (g j)) (cop S ν f ρ x) = cop S ν (fun j y => g j (f j y)) ρ x := operator_indexMatrix S h' h _
theorem op_cop {f'} (h' : IsAlmostBijective (ι'.mul ν) κ' f') {θ : Mat k ι' ι} {θ' : Mat k κ' κ} (q : IsQuasiIsomorphism₂ θ) (q' : IsQuasiIsomorphism₂ θ') (n : IsNearMatrix (ι := ι.mul ν)
    (fun j => θ' j * mx (k j) (f j)) fun j => mx (k j) (f' j) * θ j ⊗ₖ (1 : Matrix (ν.ι j) _ _)) (x) :
    S.op θ' (cop S ν f ρ x) = cop S ν f' ρ (S.op θ x) := by
  rw [cop, cop, copy_operator_comm S q]; exact op_comm S q' h.qi h'.qi (q.kron .one) n _
theorem copies_reindex {g} (h' : IsAlmostBijective μ ι g) (x) : cop S ν f ρ (S.op (fun j => mx _ (g j)) x) = cop S ν (fun j y => f j (g j y.1, y.2)) ρ x := by
  rw [cop, copy_operator_comm S h'.qi]; simp only [functionMatrix_kronecker]; exact operator_indexMatrix S h (h'.map .id) _
theorem cop_cop {f'} (h' : IsAlmostBijective (κ.mul ν') μ f') (ρ' x) : cop S ν' f' ρ' (cop S ν f ρ x) =
    cop S (ν.mul ν') (fun j y => f' j (f j (y.1, y.2.1), y.2.2)) (fun j q => ρ' j q.2 * ρ j q.1) x := by
  rw [cop.eq_1 S ν, copies_reindex S h' _ h, cop, cop, ← S.cp_cp]
  exact (operator_indexMatrix S (h'.comp ((h.map .id).comp .assoc')) .assoc _).symm
theorem cop_eq {f' ρ'} (h' : IsAlmostBijective (ι.mul ν') κ f') (e : ∀ j, ν.ι j → ν'.ι j)
    (z : ∀ᶠ j in (b.U : Filter ℕ), ∀ q, ρ j q = ρ' j (e j q) ∧ ∀ i, f j (i, q) = f' j (i, e j q)) (x) : cop S ν f ρ x = cop S ν' f' ρ' x := by
  have c : IsAlmostBijective ν ν' e := ⟨(h.1.and z).mono fun j z q q' l => congrArg Prod.snd (z.1 (a₁ := (Classical.arbitrary _, q)) (a₂ := (_, q'))
    (by rw [(z.2 q).2, (z.2 q').2, l])), sim_of (IsAlmostBijective.swap.2.trans ((h.2.trans h'.2.symm).trans IsAlmostBijective.swap.2))⟩
  have := S.copies_operator_compat ρ ρ' _ _ .one c.qi (z.mono fun j z q' q n => by rw [(z q).1, show q' = e j q from by_contra fun u => n (if_neg u)]) x
  rw [S.op_one] at this
  rw [cop, cop, ← this, ← S.op_mul _ _ h'.qi (IsQuasiIsomorphism₂.one.kron c.qi)]
  refine congrFun (op_congr S h.qi (z.mono fun j z => ?_)).symm _
  ext y ⟨i, q⟩; simp [mx, mul_apply, Fintype.sum_prod_type, one_apply, (z q).2]
theorem cop_one (q : ∀ j, ν.ι j) (c : ∀ᶠ j in (b.U : Filter ℕ), card (ν.ι j) = 1) (x) :
    cop S ν f 1 x = S.op (fun j => mx _ fun i => f j (i, q j)) x := by
  have u : IsAlmostBijective ι (ι.mul ν) fun j i => (i, q j) := ⟨.of_forall fun _ => Prod.mk_left_injective _, .of_eq (c.mono fun j c => by rw [card_prod, c, mul_one])⟩
  refine (S.cp_iso (ν := ν) 1).1.injective ?_
  rw [copy_eq_copyOperator, copy_eq_copyOperator, cop_cop S h _ .id, copies_reindex S .id _ (h.comp u)]
  exact (cop_eq S ((h.comp u).map .id) _ ((h.map .id).comp .assoc') (fun j s => (q j, s)) (.of_forall fun _ _ => ⟨(one_mul _).symm, fun _ => rfl⟩) x).symm
theorem cop_comm {g f' g'} (ρ' : RenamingFamily ν') (p : IsAlmostBijective (κ.mul ν') μ g) (h' : IsAlmostBijective (ι.mul ν') κ' f') (p' : IsAlmostBijective (κ'.mul ν) μ g')
    (z : ∀ᶠ j in (b.U : Filter ℕ), ∀ q q', Commute (ρ' j q') (ρ j q) ∧ ∀ i, g j (f j (i, q), q') = g' j (f' j (i, q'), q)) (x) :
    cop S ν' g ρ' (cop S ν f ρ x) = cop S ν g' ρ (cop S ν' f' ρ' x) := by
  rw [cop_cop S h _ p, cop_cop S h' _ p']
  exact cop_eq S (p.comp ((h.map .id).comp .assoc')) _ (p'.comp ((h'.map .id).comp .assoc')) (fun _ q => (q.2, q.1)) (z.mono fun _ z q => by exact ⟨(z q.1 q.2).1.eq, (z q.1 q.2).2⟩) x
theorem cop_par (z) (t : Tight W (ι := ι) z) (z') (t' : Tight W (ι := κ) z') (t₁ : Tight W (ι := ι.mul ν) fun j a => (W j).mv (ρ j a.2) (z j a.1))
    (e : ∀ᶠ j in (b.U : Filter ℕ), ∀ y, z' j (f j y) = (W j).mv (ρ j y.2) (z j y.1)) : cop S ν f ρ (S.par z) = S.par z' := by
  rw [cop, S.partition_copy _ _ t]
  exact S.par_op _ _ _ h.qi t₁ t' (e.mono fun j e y' y n => by rw [← e, show y' = f j y from by_contra fun u => n (if_neg u)])
theorem gr_cop {d ρ₀ d' ρ₁} (s' : RenamingFamily ν) (u : Fib d ρ₀) (u' : Fib d' ρ₁) (o : ∀ j q a a', d' j (f j (a, q)) ≤ d' j (f j (a', q)) ↔ d j a ≤ d j a')
    (r : ∀ j a q, ρ₁ j (f j (a, q)) * ρ j q = s' j q * ρ₀ j a) (x) : S.gr d' ρ₁ (cop S ν f ρ x) = cop S ν f s' (S.gr d ρ₀ x) := by
  have w : Fib (ι := ι.mul ν) (fun j y => d' j (f j y)) fun j y => ρ₁ j (f j y) := fun j _ _ => u' j _ _
  rw [cop, cop, ← S.grading_copies_compat d _ ρ₀ _ ρ s' u w o r]
  refine S.gr_op _ _ _ _ _ _ w u' h.qi h.qi (.of_forall fun j => ⟨fun y' y => ?_, fun y' y n => by rw [show y' = f j y from by_contra fun u => n (if_neg u)]⟩) _
  by_cases e : y' = f j y <;> simp [mx, e]
end
theorem copies_one_congr {f f'} (h : IsAlmostBijective (ι.mul ν) κ f) (h' : IsAlmostBijective (ι.mul ν') κ f') (e : ∀ j, ν.ι j → ν'.ι j)
    (z : ∀ᶠ j in (b.U : Filter ℕ), ∀ q i, f j (i, q) = f' j (i, e j q)) (x) : cop S ν f 1 x = cop S ν' f' 1 x :=
  cop_eq S h 1 (ρ' := 1) h' e (z.mono fun _ z q => ⟨rfl, z q⟩) x
theorem tw_fib (f : ∀ j, ι.ι j → ν.ι j) (ρ : RenamingFamily ν) : Fib (fun j x => (equivFin _ (f j x) : ℕ)) fun j x => ρ j (f j x) := fun j _ _ e =>
  congrArg (ρ j) ((equivFin _).injective (Fin.ext e))
theorem tw_lip (f : ∀ j, ι.ι j → ν.ι j) (ρ : RenamingFamily ν) : LipschitzWith 1 (tw S f ρ) ∧ ∀ x, nrm (tw S f ρ x) = nrm x := S.gr_lip _ _ (tw_fib f ρ)
theorem tw_tw (f : ∀ j, ι.ι j → ν.ι j) (ρ ρ' : RenamingFamily ν) (x) : tw S f ρ' (tw S f ρ x) = tw S f (ρ' * ρ) x := S.gr_gr _ _ _ _ (tw_fib f ρ) (tw_fib f ρ') (fun _ _ _ => id) x
theorem rename_twist_rename (f : ∀ j, ι.ι j → ν.ι j) (ρ : RenamingFamily ν) (g g' x) : S.ren g (tw S f ρ (S.ren g' x)) = tw S f (fun j q => g j * ρ j q * g' j) x :=
  S.grading_rename_compat _ _ _ _ _ (tw_fib f ρ)
theorem tw_op {f : ∀ j, ι.ι j → ν.ι j} {f' : ∀ j, κ.ι j → ν.ι j} (ρ : RenamingFamily ν) {θ : Mat k κ ι} (q : IsQuasiIsomorphism₂ θ)
    (z : ∀ᶠ j in (b.U : Filter ℕ), ∀ y x, θ j y x ≠ 0 → f' j y = f j x) (x) : tw S f' ρ (S.op θ x) = S.op θ (tw S f ρ x) :=
  S.gr_op _ _ _ _ _ _ (tw_fib f ρ) (tw_fib f' ρ) q q (z.mono fun j z => ⟨fun y x => by
    by_cases e : θ j y x = 0
    · simp [e]
    · simp [z _ _ e], fun _ _ n => congrArg _ (z _ _ n)⟩) x
theorem tw_cop {g} (h : IsAlmostBijective (ι.mul μ) κ g) {f : ∀ j, ι.ι j → ν.ι j} {f' : ∀ j, κ.ι j → ν.ι j} (ρ : RenamingFamily ν) (z : ∀ j y, f' j (g j y) = f j y.1) (x) :
    tw S f' ρ (cop S μ g 1 x) = cop S μ g 1 (tw S f ρ x) :=
  gr_cop S h 1 1 (tw_fib f ρ) (tw_fib f' ρ) (fun _ _ _ _ => by simp only [z]) (fun _ _ _ => by simp [z]) x
theorem twist_copy {g} (h : IsAlmostBijective (ι.mul μ) κ g) {f : ∀ j, μ.ι j → ν.ι j} {f' : ∀ j, κ.ι j → ν.ι j} (ρ : RenamingFamily ν) (s : RenamingFamily μ) (z : ∀ j y, f' j (g j y) = f j y.2) (x) :
    tw S f' ρ (cop S μ g s x) = cop S μ g (fun j q => ρ j (f j q) * s j q) x := by
  rw [tw, gr_cop S h s (fun j q => ρ j (f j q) * s j q) (d := 0) (ρ₀ := 1) (fun _ _ _ _ => rfl) (tw_fib f' ρ) (fun _ _ _ _ => by simp [z]) (fun _ _ _ => by rw [z]; exact (mul_one _).symm), S.gr_zero]

theorem Fit.div (h : Fit a a') : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, (a'.div a).s j v = a'.s j v / a.s j v ∧ a.s j v * (a'.div a).s j v ≤ a'.s j v :=
  eventually_all.2 fun v => ((h v).eventually_const_lt one_pos).mono fun j l => by
    have : (a'.div a).s j v = a'.s j v / a.s j v := max_eq_right (Nat.pos_of_ne_zero fun z => by simp [z] at l)
    exact ⟨this, this ▸ Nat.mul_div_le _ _⟩
theorem Fit.of_dvd (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, a.s j v ∣ a'.s j v) : Fit a a' := fun v => tendsto_const_nhds.congr' (h.mono fun j h => by
  simp only [Nat.mul_div_cancel' (h v)]; exact (div_self (Nat.cast_pos.2 (a'.pos j v)).ne').symm)
theorem Fit.refl (a : MonomialBoxLevel b V) : Fit a a := .of_dvd (.of_forall fun _ _ => dvd_rfl)
theorem Times.dvd {p} (h : Times p a a') : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, a.s j v ∣ a'.s j v := h.mono fun _ h v => h v ▸ dvd_mul_left _ _
theorem Times.fit' {p} (h : Times p a a') : Fit a a' := .of_dvd h.dvd
theorem Times.div {p} (h : Times p a a') : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, (a'.div a).s j v = p j :=
  (h.and h.fit'.div).mono fun j h v => by rw [(h.2 v).1, h.1 v, Nat.mul_div_cancel _ (a.pos j v)]
theorem Times.trans' {p p'} (h : Times p a a') (h' : Times p' a' a'') : Times (p' * p) a a'' := (h.and h').mono fun _ h v => by rw [h.2, h.1, Pi.mul_apply, mul_assoc]
theorem Fit.of_le {c : ℕ → Option V → ℕ} (l : ∀ v, ∀ᶠ j in (b.U : Filter ℕ), a.s j v * c j v ≤ a'.s j v)
    (h : ∀ v, Tendsto (fun j => ((a.s j v * c j v : ℕ) : ℝ) / a'.s j v) b.U (𝓝 1)) : Fit a a' := fun v =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (h v) tendsto_const_nhds ((l v).mono fun j l => by
      gcongr; exact (Nat.le_div_iff_mul_le (a.pos j v)).2 ((mul_comm _ _).trans_le l))
    (.of_forall fun j => div_le_one_of_le₀ (Nat.cast_le.2 (Nat.mul_div_le _ _)) (Nat.cast_nonneg _))
theorem Fit.trans (h : Fit a a') (h' : Fit a' a'') : Fit a a'' := .of_le (c := fun j v => a'.s j v / a.s j v * (a''.s j v / a'.s j v))
  (fun v => .of_forall fun j => by rw [← mul_assoc]; exact (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)).trans (Nat.mul_div_le _ _)) fun v => by
    refine one_mul (1 : ℝ) ▸ ((h v).mul (h' v)).congr fun j => ?_
    have : (a'.s j v : ℝ) ≠ 0 := (Nat.cast_pos.2 (a'.pos j v)).ne'
    push_cast; field_simp
theorem Fit.times {p} {e e' : MonomialBoxLevel b V} (h : Fit a e) (t : Times p a a') (t' : Times p e e') : Fit a' e' ∧ ∀ᶠ j in (b.U : Filter ℕ), ∀ v, (e'.div a').s j v = (e.div a).s j v := by
  have z : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, 0 < p j ∧ e'.s j v / a'.s j v = e.s j v / a.s j v := (t.and t').mono fun j t v => by
    have : 0 < p j := Nat.pos_of_ne_zero fun z => (a'.pos j v).ne' (by simp [t.1, z])
    exact ⟨this, by rw [t.1, t.2, Nat.mul_div_mul_left _ _ this]⟩
  refine ⟨fun v => (h v).congr' ?_, z.mono fun j z v => congrArg (max 1) (z v).2⟩
  filter_upwards [z, t, t'] with j z t t'
  rw [(z v).2, t, t', mul_assoc, Nat.cast_mul (p j), Nat.cast_mul (p j), mul_div_mul_left _ _ (Nat.cast_pos.2 (z v).1).ne']
theorem Fit.sim (h : Fit a a') : (a.ix.mul (a'.div a).ix).Sim a'.ix := by
  have := (tendsto_finset_prod Finset.univ fun v _ => h v).const_sub 1
  rw [Finset.prod_const_one, sub_self] at this
  refine ExponentialSizeIndexSets.Sim.symm (this.congr' (h.div.mono fun j d => ?_))
  beta_reduce
  rw [sub_div, div_self (a'.ix.pos j).ne', Finset.prod_div_distrib]
  simp [fun v => (d v).1, Finset.prod_mul_distrib]
variable (a a') in
def blockMonomialIndex (f : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) (e : Box (a.s j)) (q : Box ((a'.div a).s j)) : Box (a'.s j) :=
  fun v => ⟨f (a.s j v) ((a'.div a).s j v) (e v) (q v) % a'.s j v, Nat.mod_lt _ (a'.pos j v)⟩
def Num (f : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s r, ∀ e < s, ∀ q < r, f s r e q < s * r ∧ ∀ e' < s, ∀ q' < r, f s r e q = f s r e' q' → e = e' ∧ q = q'
theorem num_up : Num fun s _ e q => e + s * q := fun s r e l q l' => ⟨by nlinarith, fun e' m q' _ z => by
  have := congrArg (· % s) z
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt m] at this
  exact ⟨this, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel (this ▸ z))⟩⟩
theorem numbering_frobenius : Num fun _ p e q => q + p * e := fun s r e l q l' =>
  ⟨mul_comm r s ▸ (num_up r s q l' e l).1, fun e' m q' m' z => ((num_up r s q l' e l).2 q' m' e' m z).symm⟩
section
variable {f : ℕ → ℕ → ℕ → ℕ → ℕ} (n : Num f) (h : Fit a a')
include n h
theorem eventually_coe_blockMonomialIndex : ∀ᶠ j in (b.U : Filter ℕ), ∀ e q v, (blockMonomialIndex a a' f j e q v : ℕ) = f (a.s j v) ((a'.div a).s j v) (e v) (q v) :=
  h.div.mono fun _ d e q v => Nat.mod_eq_of_lt ((n _ _ _ (e v).2 _ (q v).2).1.trans_le (d v).2)
theorem bijective_level_index_map : IsAlmostBijective (a.ix.mul (a'.div a).ix) a'.ix fun j y => blockMonomialIndex a a' f j y.1 y.2 := ⟨(eventually_coe_blockMonomialIndex n h).mono fun _ l x y e =>
  have := fun v => (n _ _ _ (x.1 v).2 _ (x.2 v).2).2 _ (y.1 v).2 _ (y.2 v).2 ((l _ _ v).symm.trans ((congrArg (fun e => (e v : ℕ)) e).trans (l _ _ v)))
  Prod.ext (funext fun v => Fin.ext (this v).1) (funext fun v => Fin.ext (this v).2), h.sim⟩
theorem bijective_blockMonomialIndex : IsAlmostBijective ((amb ι a).mul (a'.div a).ix) (amb ι a') fun j y => (y.1.1, blockMonomialIndex a a' f j y.1.2 y.2) := (IsAlmostBijective.id.map (bijective_level_index_map n h)).comp .assoc
theorem interleave_indexMatrix : ∀ᶠ j in (b.U : Filter ℕ), mx (k j) (fun y : ((amb ι a).mul (a'.div a).ix).ι j => (y.1.1, blockMonomialIndex a a' f j y.1.2 y.2)) =
    fun y x => if y.1 = x.1.1 ∧ ∀ v, (y.2 v : ℕ) = f (a.s j v) ((a'.div a).s j v) (x.1.2 v) (x.2 v) then 1 else 0 :=
  (eventually_coe_blockMonomialIndex n h).mono fun j l => by ext y x; simp only [mx, Prod.ext_iff, funext_iff, Fin.ext_iff, l]
theorem layoutMap_eq : lay S (ι := ι) a a' f = cop S (ι := amb ι a) (κ := amb ι a') (a'.div a).ix (fun j y => (y.1.1, blockMonomialIndex a a' f j y.1.2 y.2)) 1 :=
  funext fun _ => congrFun (op_congr S (bijective_blockMonomialIndex n h).qi (interleave_indexMatrix n h)) _
theorem interleave_iso : Iso (lay S (ι := ι) a a' f) := layoutMap_eq S n h ▸ cop_iso S (bijective_blockMonomialIndex n h) _
theorem interleave_rename (g) (x : S.X (amb ι a)) : S.ren g (lay S a a' f x) = lay S a a' f (S.ren g x) := layoutMap_eq S n h ▸ rename_copies_of_commute S (bijective_blockMonomialIndex n h) _ g x fun _ _ => .one_right _
theorem interleave_copy (ρ : ℕ → GG Name) (x : S.X ι) : lay S a a' f (S.cp (fun j _ => ρ j) x) = S.cp (fun j _ => ρ j) x := by
  rw [layoutMap_eq S n h, copy_eq_copyOperator, copy_eq_copyOperator, cop_cop S .id _ (bijective_blockMonomialIndex n h)]
  exact cop_eq S (IsAlmostBijective.id.map (bijective_level_index_map n h)) _ .id (fun j y => blockMonomialIndex a a' f j y.1 y.2) (.of_forall fun _ _ => by exact ⟨one_mul _, fun _ => rfl⟩) x
theorem interleave_copy_reindex {g} (u : IsAlmostBijective (ι.mul ν) κ g) (ρ) (x : S.X (amb ι a)) : lay S a a' f (cop S (ι := amb ι a) (κ := amb κ a) ν (fun j y => (g j (y.1.1, y.2), y.1.2)) ρ x) =
    cop S (ι := amb ι a') (κ := amb κ a') ν (fun j y => (g j (y.1.1, y.2), y.1.2)) ρ (lay S a a' f x) := by
  rw [layoutMap_eq S n h, layoutMap_eq S n h]
  exact cop_comm S ((u.map .id).comp .sw) _ _ (bijective_blockMonomialIndex n h) (bijective_blockMonomialIndex n h) ((u.map .id).comp .sw) (.of_forall fun _ _ _ => by exact ⟨.one_left _, fun _ => rfl⟩) x
theorem interleave_widen (x : S.X (amb ι a)) : lay S a a' f (wid S a ν x) = wid S a' ν (lay S a a' f x) := interleave_copy_reindex S n h .id 1 x
theorem interleave_operator {c : Mat k κ ι} (q : IsQuasiIsomorphism₂ c) (x) : lay S a a' f (S.op (ι := amb ι a) (κ := amb κ a) (fun j => c j ⊗ₖ (1 : Matrix (Box (a.s j)) (Box (a.s j)) _)) x) =
    S.op (ι := amb ι a') (κ := amb κ a') (fun j => c j ⊗ₖ (1 : Matrix (Box (a'.s j)) (Box (a'.s j)) _)) (lay S a a' f x) := by
  rw [layoutMap_eq S n h, layoutMap_eq S n h]
  refine (op_cop S (bijective_blockMonomialIndex n h) _ (bijective_blockMonomialIndex n h) (q.kron .one) (q.kron .one) (.of_eq (.of_forall fun j => ?_)) x).symm
  ext y x; simp [mx, mul_apply, Fintype.sum_prod_type, one_apply, Prod.ext_iff, ite_and]
theorem interleave_reindex {g} (u : IsAlmostBijective ι κ g) (x) : lay S a a' f (S.op (ι := amb ι a) (κ := amb κ a) (fun j => mx _ fun y => (g j y.1, y.2)) x) =
    S.op (ι := amb ι a') (κ := amb κ a') (fun j => mx _ fun y => (g j y.1, y.2)) (lay S a a' f x) := by
  have := interleave_operator S n h u.qi x; simp only [functionMatrix_kronecker] at this; exact this
theorem interleave_graded {d} {ρ : RenamingFamily ι} (u : Fib d ρ) (x) : lay S a a' f (S.gr (ι := amb ι a) (fun j y => d j y.1) (fun j y => ρ j y.1) x) =
    S.gr (ι := amb ι a') (fun j y => d j y.1) (fun j y => ρ j y.1) (lay S a a' f x) := by
  rw [layoutMap_eq S n h]
  exact (gr_cop S (bijective_blockMonomialIndex n h) 1 1 (fun j _ _ => u j _ _) (fun j _ _ => u j _ _) (fun _ _ _ _ => .rfl) (fun _ _ _ => by simp) x).symm
theorem interleave_interleave {f' g g'} {e : MonomialBoxLevel b V} (n' : Num f') (h' : Fit a' a'') (m : Num g) (u : Fit a e) (m' : Num g') (u' : Fit e a'') (z : ∀ᶠ j in (b.U : Filter ℕ), ∀ v,
    ∀ q < (a'.div a).s j v, ∀ q' < (a''.div a').s j v, ∃ c < (e.div a).s j v, ∃ c' < (a''.div e).s j v, ∀ x,
      f' (a'.s j v) ((a''.div a').s j v) (f (a.s j v) ((a'.div a).s j v) x q) q' = g' (e.s j v) ((a''.div e).s j v) (g (a.s j v) ((e.div a).s j v) x c) c')
    (x : S.X (amb ι a)) : lay S a' a'' f' (lay S a a' f x) = lay S e a'' g' (lay S a e g x) := by
  rw [layoutMap_eq S n h, layoutMap_eq S n' h', layoutMap_eq S m u, layoutMap_eq S m' u', cop_cop S (bijective_blockMonomialIndex n h) _ (bijective_blockMonomialIndex n' h'), cop_cop S (bijective_blockMonomialIndex m u) _ (bijective_blockMonomialIndex m' u')]
  refine cop_eq S ((bijective_blockMonomialIndex n' h').comp (((bijective_blockMonomialIndex n h).map .id).comp .assoc')) _ ((bijective_blockMonomialIndex m' u').comp (((bijective_blockMonomialIndex m u).map .id).comp .assoc'))
    (fun j q => @epsilon _ (ExponentialSizeIndexSets.ne _ j) fun c => ∀ i, blockMonomialIndex a' a'' f' j (blockMonomialIndex a a' f j i q.1) q.2 = blockMonomialIndex e a'' g' j (blockMonomialIndex a e g j i c.1) c.2) ?_ x
  filter_upwards [z, eventually_coe_blockMonomialIndex n h, eventually_coe_blockMonomialIndex n' h', eventually_coe_blockMonomialIndex m u, eventually_coe_blockMonomialIndex m' u'] with j z l₁ l₂ l₃ l₄ q
  choose c hc c' hc' w using fun v => z v _ (q.1 v).2 _ (q.2 v).2
  exact ⟨rfl, fun i => Prod.ext rfl (epsilon_spec (p := fun c : Box _ × Box _ => ∀ i, blockMonomialIndex a' a'' f' j (blockMonomialIndex a a' f j i q.1) q.2 = blockMonomialIndex e a'' g' j (blockMonomialIndex a e g j i c.1) c.2)
    ⟨(fun v => ⟨_, hc v⟩, fun v => ⟨_, hc' v⟩), fun i => funext fun v => Fin.ext (by rw [l₂, l₁, l₄, l₃, w])⟩ i.2)⟩
end
theorem div_self' (a : MonomialBoxLevel b V) (j v) : (a.div a).s j v = 1 := by simp [MonomialBoxLevel.div, Nat.div_self (a.pos j v)]
theorem interleave_self {f} (n : Num f) (z : ∀ s e, f s 1 e 0 = e) (x : S.X (amb ι a)) : lay S a a f x = x := by
  rw [layoutMap_eq S n (.refl a), cop_one S (bijective_blockMonomialIndex n (.refl a)) (fun j v => ⟨0, (a.div a).pos j v⟩) (.of_forall fun j => by simp [div_self'])]
  refine (congrFun (op_congr S IsAlmostBijective.id.qi (.of_forall fun j => congrArg _ (funext fun y => ?_))) x).trans (op_id S x)
  refine Prod.ext rfl (funext fun v => Fin.ext ?_)
  simp only [blockMonomialIndex, div_self', z, Nat.mod_eq_of_lt (y.2 v).2]
theorem up_self (x : S.X (amb ι a)) : up S a a x = x := interleave_self S num_up (by simp) x
theorem frobenius_level_self (x : S.X (amb ι a)) : levelFrobenius S a a x = x := interleave_self S numbering_frobenius (by simp) x
theorem up_up (d : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, a.s j v ∣ a'.s j v) (h : Fit a' a'') (x : S.X (amb ι a)) : up S a' a'' (up S a a' x) = up S a a'' x := by
  have u := Fit.of_dvd d
  refine (interleave_interleave S num_up u num_up h num_up (u.trans h) num_up (.refl _) ?_ x).trans (up_self S _)
  filter_upwards [d, u.div, h.div, (u.trans h).div] with j d l l' l'' v q hq q' hq'
  have e : a'.s j v = a.s j v * (a'.div a).s j v := by rw [(l v).1, Nat.mul_div_cancel' (d v)]
  refine ⟨_, (num_up _ _ _ hq _ hq').1.trans_le ?_, 0, MonomialBoxLevel.pos _ _ _, fun x => by nth_rw 1 [e]; ring⟩
  rw [(l'' v).1, Nat.le_div_iff_mul_le (a.pos j v), mul_comm, ← mul_assoc, ← e]; exact (l' v).2
theorem frobeniusMap_frobeniusMap {p p'} (t : Times p a a') (t' : Times p' a' a'') (x : S.X (amb ι a)) : levelFrobenius S a' a'' (levelFrobenius S a a' x) = levelFrobenius S a a'' x := by
  refine (interleave_interleave S numbering_frobenius t.fit' numbering_frobenius t'.fit' numbering_frobenius (t.trans' t').fit' num_up (.refl _) ?_ x).trans (up_self S _)
  filter_upwards [t.div, t'.div, (t.trans' t').div] with j l l' l'' v q hq q' hq'
  rw [l] at hq; rw [l'] at hq'
  exact ⟨q' + p' j * q, (num_up _ _ _ hq' _ hq).1.trans_eq (l'' v).symm, 0, MonomialBoxLevel.pos _ _ _, fun x => by rw [l, l', l'', Pi.mul_apply]; ring⟩
theorem raiseLevel_frobenius_comm {p} {e e' : MonomialBoxLevel b V} (h : Fit a e) (t : Times p a a') (t' : Times p e e') (x : S.X (amb ι a)) : up S a' e' (levelFrobenius S a a' x) = levelFrobenius S e e' (up S a e x) := by
  refine interleave_interleave S numbering_frobenius t.fit' num_up (h.times t t').1 num_up h numbering_frobenius t'.fit' ?_ x
  filter_upwards [t.div, t'.div, (h.times t t').2, t] with j l l' l'' t v q hq q' hq'
  exact ⟨_, l'' v ▸ hq', q, by rwa [l', ← l], fun x => by rw [l, l', t]; ring⟩
theorem upM_eq (r : MonomialBoxLevel b V) : upM ι a'.sd a.sd (blk k a.sd r.sd) = fun j y x => if y.1 = x.1.1 ∧ ∀ v, (y.2 v : ℕ) = x.1.2 v + a.s j v * x.2 v then 1 else 0 := by
  funext j y x
  rw [upM, blk, ite_and, show ∏ v, X v ^ (a.s j v * x.2 v) = monomial (Finsupp.equivFunOnFinite.symm fun v => a.s j v * x.2 v) (1 : k j) by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl, monomial_mul, coeff_monomial, one_mul]
  exact if_congr .rfl (if_congr (by simp [Finsupp.ext_iff, mon, eq_comm, add_comm]) rfl rfl) rfl
theorem up_eq (x : S.X (amb ι a)) : up S a a' x = S.op (upM ι a'.sd a.sd (blk k a.sd (a'.div a).sd)) (S.cp 1 x) := by rw [upM_eq]; rfl
theorem quasiIso_up (h : Fit a a') : IsQuasiIsomorphism₂ (upM ι a'.sd a.sd (blk k a.sd (a'.div a).sd)) := by
  rw [upM_eq]; exact (bijective_blockMonomialIndex num_up h).qi.nr (.of_eq (interleave_indexMatrix num_up h))
theorem frobeniusMap_eq_op_copy (x : S.X (amb ι a)) : levelFrobenius S a a' x = S.op (frM k ι a'.sd a.sd (a'.div a).sd) (S.cp 1 x) := rfl
theorem quasiIso_frobenius (h : Fit a a') : IsQuasiIsomorphism₂ (frM k ι a'.sd a.sd (a'.div a).sd) := (bijective_blockMonomialIndex numbering_frobenius h).qi.nr (.of_eq (interleave_indexMatrix numbering_frobenius h))
theorem widen_eq₂ (x : S.X (amb ι a)) : wid S a ν x = S.op (swM k ι a.ix ν) (S.cp 1 x) := rfl
theorem widen_iso : Iso (wid S (ι := ι) a ν) := cop_iso S .sw _
theorem widen_rename (g) (x : S.X (amb ι a)) : S.ren g (wid S a ν x) = wid S a ν (S.ren g x) := rename_copies_of_commute S .sw _ g x fun _ _ => .one_right _
theorem widen_copy_one (x : S.X ι) : wid S a ν (S.cp 1 x) = S.cp 1 (S.cp 1 x) := by
  rw [copy_eq_copyOperator, copy_eq_copyOperator, copy_eq_copyOperator]; exact cop_comm S .id _ _ .sw .id .id (.of_forall fun _ _ _ => by exact ⟨.refl _, fun _ => rfl⟩) x

end JetModuleSystems.S
