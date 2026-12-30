import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.BlockDiagonal


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open PP PeriodBoundConeSystems MeasureTheory
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {ι κ μ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] [Fintype μ] [Nonempty μ]
section
variable [LinearOrder ι]
omit [Nonempty ι] in
theorem mem_pcS {s : ι} {S : W.M.Sub ι} {y} : y ∈ (pcS s S).1 ↔ ∃ x ∈ S.1, (∀ a < s, x a = 0) ∧ y = fun _ => x s := by
  have e : ∀ x : ι → W.M.W, act W.M.W (fun (_ : Unit) b => if b = s then (1 : K) else 0) x = fun _ => x s := fun x => by
    ext; exact (act_apply _ _ _).trans (by simp [ite_smul])
  have z : ∀ x, x ∈ (Sub.comap (M := W.M.toPP) (fun a b : ι => if a = b ∧ a < s then (1 : K) else 0) ⊥).1 ↔ ∀ a < s, x a = 0 := fun x => by
    rw [← mem_vanishingSub (W := W) (E := (· < s)), zr, show pj K (· < s) = fun a b => if a = b ∧ a < s then (1 : K) else 0 from by ext a b; unfold pj; congr]
  exact ⟨fun ⟨x, h, k⟩ => ⟨x, h.1, (z x).1 h.2, k.symm.trans (e x)⟩, fun ⟨x, h, h', k⟩ => ⟨x, ⟨h, (z x).2 h'⟩, (e x).trans k.symm⟩⟩
omit [Nonempty ι] in
theorem directSum_pieces_eq_graded {d : ι → ℕ} (hd : StrictMono d) (S : W.M.Sub ι) : HarderNarasimhan.directSumSub (pcS · S) = grS d 1 S := by
  have o : ∀ T : W.M.Sub ι, PeriodBoundConeSystems.rn 1 T = T := fun T => W.act.one _ T
  refine le_antisymm (fun x hx => ?_) (iSup_le fun a => ?_)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun a _ => (le_grS a) ?_
    obtain ⟨y, h, h', e⟩ := mem_pcS.1 ((HarderNarasimhan.mem_directSumSub _ _).1 hx a)
    rw [Pi.one_apply, o]
    refine mem_gradedPiece.2 ⟨y, h, fun b l => h' b (hd.lt_iff_lt.1 l), fun b => ?_⟩
    simp only [hd.injective.eq_iff, Pi.single_apply]
    split_ifs with k
    exacts [k ▸ congrFun e (), rfl]
  · rw [Pi.one_apply, o]
    intro y hy
    obtain ⟨x, h, h', e⟩ := mem_gradedPiece.1 hy
    refine (HarderNarasimhan.mem_directSumSub _ _).2 fun b => ?_
    rw [e]; split_ifs with k
    exacts [mem_pcS.2 ⟨x, h, fun c l => h' c (k ▸ hd l), rfl⟩, Submodule.zero_mem _]
def grV : LengthPreservingMonotoneMap (Tm W ι) (FamT (weightAux ι) ι (W.M.Sub Unit)) where
  f := ⟨fun x s => pcS s (x ()), fun _ _ h _ => Sub.map_mono _ (inf_le_inf_right _ (h ()))⟩
  hv x := by
    have := HarderNarasimhan.length_directSumSub (pcS · (x ()))
    rw [directSum_pieces_eq_graded (d := fun a => (monoEquivOfFin ι rfl).symm a) (fun a b l => (monoEquivOfFin ι rfl).symm.strictMono l), length_gradedSubobject fun _ _ _ => rfl] at this
    rw [val_eq_inv_card_mul_length, this]; rfl
  ht := funext fun s => top_unique fun y _ => mem_pcS.2 ⟨Pi.single s (y ()), trivial, fun a l => Pi.single_eq_of_ne l.ne _, by simp⟩
theorem gr_step (x : IndexedFiltrationSpace W ι) (s c) : (gr x s).step c = pcS s (x.step c ()) := by
  have e : ∃ y : W.M.F, ∀ c, y.step c = pcS s (x.step c ()) := ⟨(FamT.filEquiv _).symm (grV.fil x) s, fun _ => rfl⟩
  rw [gr, dif_pos e]; exact e.choose_spec c
theorem exists_directSum_graded_eq_fil : ∃ e : LengthPreservingMonotoneMap (Tm W ι) (Tm W ι), ∀ x, ds (gr x) = e.fil x :=
  let ⟨e, _, b, _⟩ := exists_map_inducing_directSum (W := W) ι
  ⟨e.comp grV, fun x => block_filtration_ext fun c => by rw [directSum_step]; simp only [gr_step]; exact (b _).symm⟩
end
theorem dist_sum {P L' : Type} [Fintype P] {L : P → Type} [∀ p, RkLat (L p)] [RkLat L'] (c : P → ℝ) (x : Bool → Fil L') (y : Bool → ∀ p, Fil (L p))
    (h : ∀ e e' a a', val ((x e).step a ⊓ (x e').step a') = ∑ p, c p * val ((y e p).step a ⊓ (y e' p).step a')) :
    dist (x true) (x false) ^ 2 = ∑ p, c p * dist (y true p) (y false p) ^ 2 := by
  have l : ∀ e e', ∀ r : ℝ, 0 ≤ r → Fil.ell (x e) (x e') r = ∑ p, c p * Fil.ell (y e p) (y e' p) r := fun e e' r hr => by
    simp only [Fil.ell, ← integral_const_mul]
    rw [← integral_finset_sum _ fun p _ => (Fil.integrable_rel (y e p) (y e' p) r hr).const_mul _]
    refine integral_congr_ae (.of_forall fun a => ?_)
    have := h e e a a
    simp only [inf_idem] at this
    simp only [ValLat.rel, h, this, mul_sub, Finset.sum_sub_distrib]
  simp only [FamT.dist_sq', mul_left_comm (c _) 2, ← Finset.mul_sum]
  simp only [← integral_const_mul (c _)]
  refine congrArg _ (Eq.trans ?_ (integral_finset_sum _ fun p _ => ((Fil.integrableOn_ell (y true p) (y false p)).add (Fil.integrableOn_ell _ _)).const_mul (c p)))
  refine (setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_)
  simp only [l _ _ _ (le_of_lt hr), Finset.sum_add_distrib, mul_add, Pi.add_apply]
omit [Nonempty κ] in
theorem length_eq_sum_blocks {P : Type} [Fintype P] (E : P → κ → Prop) (u : ∀ a, ∃! p, E p a) (X : W.M.Sub κ) (S : ∀ p, W.M.Sub {a // E p a})
    (h : ∀ x, x ∈ X.1 ↔ ∀ p, (fun a => x a.1) ∈ (S p).1) : lg X = ∑ p, lg (S p) := by
  choose f hf uf using u
  let T : P → W.M.Sub κ := fun p => (S p).map (selectionMatrix₂ K Subtype.val)ᵀ
  have a : ∀ p (y : {a // E p a} → W.M.W) a, act W.M.W (selectionMatrix₂ K Subtype.val)ᵀ y a = if h : E p a then y ⟨a, h⟩ else 0 := fun p y a => by
    simp only [act_apply, selectionMatrix₂, transpose_apply, ite_smul, one_smul, zero_smul]
    split_ifs with k
    · rw [Finset.sum_eq_single ⟨a, k⟩ (fun b _ n => if_neg fun e => n (Subtype.ext e.symm)) (by simp), if_pos rfl]
    · exact Finset.sum_eq_zero fun b _ => if_neg fun e => k (by subst e; exact b.2)
  have b : ∀ (y : κ → W.M.W) a, act W.M.W (selectionMatrix₂ K fun a => (a, f a))ᵀ y a = if E a.2 a.1 then y a.1 else 0 := fun y a => by
    simp only [act_apply, selectionMatrix₂, transpose_apply, ite_smul, one_smul, zero_smul]
    split_ifs with k
    · rw [Finset.sum_eq_single a.1 (fun b _ n => if_neg fun e => n (congrArg Prod.fst e).symm) (by simp)]
      exact if_pos (by rw [← uf _ _ k])
    · exact Finset.sum_eq_zero fun b _ => if_neg fun e => k (by subst e; exact hf b)
  have e : X.map (selectionMatrix₂ K fun a => (a, f a))ᵀ = Sub.pi T := Sub.ext fun y => by
    rw [Sub.mem_pi]
    refine ⟨?_, fun k => ?_⟩
    · rintro ⟨x, hx, rfl⟩ p
      exact ⟨_, (h x).1 hx p, funext fun i => by rw [a, b]; rfl⟩
    · choose z hz ez using k
      have q : ∀ p i, y (i, p) = if h : E p i then z p ⟨i, h⟩ else 0 := fun p i => (congrFun (ez p) i).symm.trans (a _ _ _)
      refine ⟨fun i => y (i, f i), (h _).2 fun p => ?_, funext fun i => ?_⟩
      · exact (show z p = fun i => y (i.1, f i.1) from funext fun i => by rw [← uf _ _ i.2, q, dif_pos i.2]) ▸ hz p
      · rw [b]; split_ifs with k
        exacts [by rw [← uf _ _ k], ((q _ _).trans (dif_neg k)).symm]
  rw [← length_map_of_ker (Sub.ker_eq_bot (selectionMatrix_mul_transpose (f := fun a => (a, f a)) fun _ _ e => congrArg Prod.fst e)) X, e, length_pi₂]
  exact Finset.sum_congr rfl fun p _ => length_map_of_ker (Sub.ker_eq_bot (selectionMatrix_mul_transpose Subtype.val_injective)) _
theorem blocks {B : Type} (θ : Matrix κ ι K) (f : ι → B) (f' : κ → B) (z : ι → W.M.F) (z') (e : ℝ) (h : Bij θ)
    (k : ∀ a' a, θ a' a ≠ 0 → f' a' = f a) (H : ∀ b [Nonempty {a // f a = b}] [Nonempty {a // f' a = b}], Bij (θ.toBlock (f' · = b) (f · = b)) →
      dist (op (θ.toBlock (f' · = b) (f · = b)) (ds fun a => z a.1)) (ds fun a => z' a.1) ≤ e) : dist (op θ (ds z)) (ds z') ≤ e := by
  have key : ∀ {V : Type} [AddCommGroup V] [Module K V] b (x : ι → V) (a : {a // f' a = b}), ∑ i, θ a i • x i = ∑ i : {a // f a = b}, θ a i • x i := by
    intro V _ _ b x a
    rw [← Finset.sum_subtype (Finset.univ.filter (f · = b)) (by simp) fun i => θ a i • x i]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ n => ?_).symm
    rw [show θ a i = 0 from by_contra fun q => n (by simpa using (k _ _ q).symm.trans a.2), zero_smul]
  have bj : ∀ b, Bij (θ.toBlock (f' · = b) (f · = b)) := fun b => by
    refine ⟨(injective_iff_map_eq_zero (mulVecLin _)).2 fun x hx => ?_, fun y => ?_⟩
    · have := h.1 (a₁ := fun i => if q : f i = b then x ⟨i, q⟩ else 0) (a₂ := 0) (funext fun a => by
        rw [mulVec_zero]
        by_cases q : f' a = b
        · refine (key b _ ⟨a, q⟩).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (congrFun hx ⟨a, q⟩))
          rw [dif_pos i.2]; rfl
        · refine Finset.sum_eq_zero fun i _ => ?_
          by_cases r : f i = b
          · exact mul_eq_zero_of_left (by_contra fun n => q ((k a i n).trans r)) _
          · simp [r])
      exact funext fun i => (dif_pos i.2).symm.trans (congrFun this i)
    · obtain ⟨x, hx⟩ := h.2 fun a => if q : f' a = b then y ⟨a, q⟩ else 0
      exact ⟨fun i => x i, funext fun a => (key b x a).symm.trans ((congrFun hx a).trans (dif_pos a.2))⟩
  haveI n' : ∀ p : Set.range f', Nonempty {a // f' a = p.1} := fun p => ⟨⟨_, p.2.choose_spec⟩⟩
  haveI n : ∀ p : Set.range f', Nonempty {a // f a = p.1} := fun p => card_pos_iff.1 ((bj p).card ▸ card_pos)
  have u : ∀ a, ∃! p : Set.range f', f' a = p.1 := fun a => ⟨⟨_, a, rfl⟩, rfl, fun p q => Subtype.ext q.symm⟩
  let y : Bool → ∀ p : Set.range f', IndexedFiltrationSpace W {a // f' a = p.1} := fun t p =>
    bif t then op (θ.toBlock (f' · = p.1) (f · = p.1)) (ds fun a => z a.1) else ds fun a => z' a.1
  have m : ∀ t c v, v ∈ ((bif t then op θ (ds z) else ds z').step c ()).1 ↔ ∀ p, (fun a => v a.1) ∈ ((y t p).step c ()).1 := by
    rintro (_ | _) c v
    · simp only [y, cond_false, directSum_step, HarderNarasimhan.mem_directSumSub]
      exact ⟨fun q p a => q a, fun q a => q ⟨_, a, rfl⟩ ⟨a, rfl⟩⟩
    · simp only [y, cond_true, op_step h, op_step (bj _), directSum_step, Sub.mem_map, HarderNarasimhan.mem_directSumSub]
      refine ⟨?_, fun q => ?_⟩
      · rintro ⟨x, hx, rfl⟩ p
        exact ⟨fun i => x i, fun i => hx i, funext fun a => (key _ x a).symm⟩
      · choose x hx ex using q
        refine ⟨fun i => if r : f i ∈ Set.range f' then x ⟨_, r⟩ ⟨i, rfl⟩ else 0, fun i => ?_, funext fun a => ?_⟩
        · by_cases r : f i ∈ Set.range f'
          · simp only [dif_pos r]; exact hx ⟨_, r⟩ ⟨i, rfl⟩
          · simp only [dif_neg r]; exact Submodule.zero_mem _
        · refine (key _ _ ⟨a, rfl⟩).trans (Eq.trans (Finset.sum_congr rfl fun ⟨i, r⟩ _ => ?_) (congrFun (ex ⟨_, a, rfl⟩) ⟨a, rfl⟩))
          have : ∀ b (q : b ∈ Set.range f') (r : f i = b), (if r : f i ∈ Set.range f' then x ⟨_, r⟩ ⟨i, rfl⟩ else 0) = x ⟨b, q⟩ ⟨i, r⟩ := by
            intro b q r; subst r; exact dif_pos q
          exact congrArg (θ a i • ·) (this _ ⟨a, rfl⟩ r)
  have c0 : (0 : ℝ) < card κ := Nat.cast_pos.2 card_pos
  have := dist_sum (fun p : Set.range f' => (card {a // f' a = p.1} : ℝ) / card κ) (fun t => bif t then op θ (ds z) else ds z') y fun t t' a a' => by
    rw [val_eq_inv_card_mul_length, length_eq_sum_blocks _ u (((bif t then op θ (ds z) else ds z').step a ⊓ (bif t' then op θ (ds z) else ds z').step a') ())
      (fun p => ((y t p).step a ⊓ (y t' p).step a') ()) fun v => ((m t a v).and (m t' a' v)).trans forall_and.symm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : (card {a // f' a = p.1} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
    rw [val_eq_inv_card_mul_length]; field_simp
  have e0 : 0 ≤ e := dist_nonneg.trans (@H _ (n ⟨_, Classical.arbitrary κ, rfl⟩) (n' ⟨_, _, rfl⟩) (bj _))
  have s := length_eq_sum_blocks (W := W) _ u ⊤ (fun _ => ⊤) fun _ => ⟨fun _ _ => trivial, fun _ => trivial⟩
  simp only [length_top_eq, W.mass, mul_one] at s
  refine (abs_le_of_sq_le_sq' (this.trans_le ((Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg (H p.1 (bj _)) 2) (by positivity)).trans_eq ?_)) e0).2
  rw [← Finset.sum_mul, ← Finset.sum_div, ← s, div_self c0.ne', one_mul]

theorem basicLawsStatement_holds : BasicLawsStatement := fun K _ W =>
  { exists_map_inducing_directSum := exists_map_inducing_directSum, ds_step := directSum_step, dist_sq_directSum := dist_sq_directSum, directSum_smul_comm := directSum_smul_comm, pi_step := pi_step, pi_dist := pi_dist, pi_op := pi_op
    ds_le := fun {ι} _ _ z z' e h => let ⟨v, a, _, k⟩ := exists_map_inducing_directSum (W := W) ι; by rw [k, k, (LengthPreservingMonotoneMap.iso a).1.dist_eq]; exact dist_toFil_le h
    directSum_inner := fun z z' => by
      simp only [ip, nrm, ← directSum_filtration_zero, dist_sq_directSum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
    ds_box := fun {ι} _ _ z z' => let ⟨v, a, _, k⟩ := exists_map_inducing_directSum (W := W) ι; by rw [k, k, k, ← (LengthPreservingMonotoneMap.iso a).2.2, FamT.box_toFil]
    directSum_clip := fun c z => block_filtration_ext fun a => by
      rw [directSum_step]; simp only [Fil.step_clip_eq_ite]; split_ifs; exacts [HarderNarasimhan.directSumSub_top, (directSum_step _ _).symm, HarderNarasimhan.directSumSub_bot]
    directSum_rename := fun g z => block_filtration_ext fun a => by rw [rn_step, directSum_step, directSum_step, rename_directSum]; rfl
    rn_iso := fun {ι} _ _ g => LengthPreservingMonotoneMap.iso ((rational_lattice_laws K W ι).inf g 1)
    exists_map_inducing_operator := fun _ => exists_map_inducing_operator
    op_iso := fun _ h => let ⟨_, a, _, e⟩ := exists_map_inducing_operator (W := W) h; e ▸ LengthPreservingMonotoneMap.iso a
    op_one := fun x => block_filtration_ext fun c => by rw [op_step (bij_of (one_mul 1) (one_mul 1)), Sub.map_one]
    op_mul := fun _ _ h' h x => block_filtration_ext fun c => by rw [op_step (h'.mul h), op_step h', op_step h, Sub.map_map]
    operator_clip := fun _ => operator_clip
    op_rn := fun _ h g x => block_filtration_ext fun c => by rw [op_step h, rn_step, rn_step, op_step h, PeriodBoundConeSystems.rn, PeriodBoundConeSystems.rn, Hom.app_map]
    operator_directSum := fun _ _ _ => operator_directSum
    nr := fun _ _ _ _ _ => nr
    pi_directSum := fun z => block_filtration_ext fun c => Sub.ext fun v => by
      simp only [pi_step, directSum_step, Sub.mem_pi, HarderNarasimhan.mem_directSumSub]; exact ⟨fun h a => h a.2 a.1, fun h k a => h (a, k)⟩
    blocks := blocks
    gr_step := gr_step
    gr_lip := fun {ι} _ _ _ x y => let ⟨e, h⟩ := exists_directSum_graded_eq_fil (W := W) (ι := ι); by
      rw [h, h]; exact ⟨(e.lip.dist_le_mul _ _).trans_eq (by simp), (Fil.inner_le_mapVal _ _ _ x x).2⟩
    graded_directSum := fun z => funext fun s => Fil.ext (funext fun c => Sub.ext fun v => by
      rw [gr_step, mem_pcS, directSum_step]
      refine ⟨fun ⟨x, h, _, e⟩ => e ▸ (HarderNarasimhan.mem_directSumSub _ _).1 h s, fun h => ⟨Pi.single s (v ()), (HarderNarasimhan.mem_directSumSub _ _).2 fun a => ?_,
        fun a l => Pi.single_eq_of_ne l.ne _, by simp⟩⟩
      rcases eq_or_ne a s with rfl | n
      · rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne n]; exact Submodule.zero_mem _) }

end JetModuleSystems.U
