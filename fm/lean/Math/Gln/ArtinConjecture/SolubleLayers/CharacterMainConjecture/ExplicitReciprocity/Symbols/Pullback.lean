import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Symbols.Systems
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.C.Rec.Symb
open Disc
variable {p : ℕ} [hp : Fact p.Prime] {ι κ X Y Z : Type} {R : Subring ℂ_[p]} [Fintype ι] [Fintype κ]
  {D : Disc p ι X} {f g : X → ℂ_[p]} {ε δ : ℝ} {P Q : ι → X → ℂ_[p]} {A B : Matrix ι ι (X → ℂ_[p])} {a b : Pole p ι}

theorem mul_tmul {E : Disc p κ Y} {g : Y → ℂ_[p]} (hf : f ∈ D.int) (hg : g ∈ E.int) (α : M p ι) (β : M p κ) :
    (D.prod E).mul (f ∘ Prod.fst * g ∘ Prod.snd) (α.tmul β) = (D.mul f α).tmul (E.mul g β) := by
  have e (c : Pole p (ι ⊕ κ)) (b b') :
    poleEquiv (c.add (Sum.elim b b')) = ((poleEquiv c).1.add b, (poleEquiv c).2.add b') := rfl
  have z {ι} (a : Pole p ι) : a.add 0 = a := Pole.ext (add_zero _)
  have h1 := semilinear (isMor_fst (D := D) (E := E)) (tmulRightFactor (E.mul g β)) (fun b a => by
    rw [show D.mon b ∘ Prod.fst = (D.prod E).mon (Sum.elim b 0) by ext; simp [mon, Disc.prod], mul_mon]
    ext c; simp [tmul_apply, e, z]) hf α
  have h2 := semilinear (isMor_snd (D := D) (E := E)) (tmulLeftFactor α) (fun b a => by
    rw [show E.mon b ∘ Prod.snd = (D.prod E).mon (Sum.elim 0 b) by ext; simp [mon, Disc.prod], mul_mon]
    ext c; simp [tmul_apply, e, z]) hg β
  simp only [tmulRightFactor_apply, tmulLeftFactor_apply] at h1 h2
  rw [h1, h2, mul_mul (isMor_fst.comp_mem hf) (isMor_snd.comp_mem hg)]

variable [DecidableEq ι] [DecidableEq κ]

theorem near_same (P : ι → D.int) (h : D.Near (fun i => P i) ε a A) (k : D.Near (fun i => P i) ε a B) :
    ‖D.mul A.det (.single a) - D.mul B.det (.single a)‖ ≤ ε := by
  have := wiebe_mem (ann D (.single (a.add a.e)) h.1) (fun i => small_mem_ann _ _ (near_lift h i))
    (fun i => small_mem_ann _ _ (near_lift k i)) fun i => by rw [← var_add]; exact var_mem_ann (a.add a.e) _ i
  have e : (∏ i, D.var (padicComplexIntegers₄ p) i (a.e i)).1 = D.mon a.e := (map_prod D.int.subtype _ _).trans (prod_pows _)
  rwa [mem_ann, Subring.coe_mul, mul_mul (Subtype.prop _) (Subtype.prop _), e, mul_mon, shift_single,
    AddSubgroupClass.coe_sub, sub_mul' (Subtype.prop _) (Subtype.prop _), liftM_det, liftM_det] at this

theorem near_close (hP : ∀ i, P i ∈ D.int) (h : D.Near P ε a A) (k : D.Near P ε b B) :
    ‖D.mul A.det (.single a) - D.mul B.det (.single b)‖ ≤ ε := by
  have e {a A} (h : D.Near P ε a A) (b) :
      D.mul (Matrix.diagonal (D.pows b) * A).det (.single (a.add b)) = D.mul A.det (.single a) := by
    rw [Matrix.det_mul, Matrix.det_diagonal, prod_pows, mul_comm, mul_mul (det_mem h.2.1) (mon_mem _), mul_mon, shift_single]
  have c : b.add a.e = a.add b.e := Pole.ext (add_comm _ _)
  rw [← e h b.e, ← e k a.e, c]
  exact near_same (fun i => ⟨P i, hP i⟩) (near_add h _) (c ▸ near_add k _)

theorem norm_inv_sub (h : D.IsSys P) (hA : D.Near P ε a A) : ‖D.inv P - D.mul A.det (.single a)‖ ≤ ε := by
  refine Classical.epsilon_spec (p := fun α : M p ι => ∀ ε a A, D.Near P ε a A → ‖α - D.mul A.det (.single a)‖ ≤ ε) ?_ _ _ _ hA
  obtain ⟨u, hu, h0, hl⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose b B H using fun n => exists_near h (h0 n)
  obtain ⟨α, hα⟩ := cauchySeq_tendsto_of_complete (u := fun n => D.mul (B n).det (.single (b n)))
    (cauchySeq_of_le_tendsto_0' u (fun n m k => by
      rw [dist_eq_norm]; exact near_close h.1 (H n) (near_mono (H m) (hu.antitone k))) hl)
  refine ⟨α, fun ε a A k => ?_⟩
  exact (le_of_tendsto_of_tendsto' (hα.sub_const _).norm (hl.max tendsto_const_nhds) fun n =>
    near_close h.1 (near_mono (H n) (le_max_left _ _)) (near_mono k (le_max_right _ _))).trans (max_le k.1 le_rfl)

theorem inv_pows (a : Pole p ι) : D.inv (D.pows a.e) = .single a := by
  have := norm_inv_sub (isSys_pows (D := D) a) (near_pows a)
  rw [norm_le_zero_iff, sub_eq_zero, Matrix.det_one] at this
  exact this.trans ((mul_const 1 _).trans (one_smul _ _))

theorem inv_mem' [hR : IsRingOfIntegersOfClosed R] (h : D.IsSys P) (hP : ∀ i, P i ∈ D.holIn R) (a : Pole p ι) : D.inv P a ∈ R := by
  refine (Metric.mem_of_closed' hR.closed).2 fun ε hε => ?_
  obtain ⟨b, B, k, hB⟩ := near_of_radical (radical_of_isSys (fun i => ⟨P i, hP i⟩) h) (half_pos hε)
  refine ⟨_, mul_mem' (det_mem hB) (single_mem R b) a, ?_⟩
  rw [dist_eq_norm]
  exact (norm_le.1 (norm_inv_sub h k) a).trans_lt (half_lt_self hε)

theorem norm_inv_le (h : D.IsSys P) : ‖D.inv P‖ ≤ 1 := norm_le.2 (inv_mem' h h.1)

theorem mul_inv' (h : D.IsSys P) (i : ι) : D.mul (P i) (D.inv P) = 0 := by
  refine eq_of_close fun ε hε => ?_
  obtain ⟨a, A, k⟩ := exists_near h hε
  let Q i : D.int := ⟨P i, h.1 i⟩
  have : (liftM k.2.1).det * Q i ∈ ann D (.single a) hε.le := by
    rw [cramer]
    refine sum_mem fun j _ => Ideal.mul_mem_left _ _ ?_
    simpa using sub_mem (var_mem_ann a hε.le j) (small_mem_ann a hε.le (near_lift (P := Q) k j))
  rw [mul_comm, mem_ann, Subring.coe_mul, mul_mul (Subtype.prop _) (Subtype.prop _), liftM_det] at this
  simpa [Q] using ultra (norm_mul_sub (h.1 i) (norm_inv_sub h k)) this

theorem inv_close (h : D.IsSys P) (h' : D.IsSys Q) (hA : ∀ i j, A i j ∈ D.int) (hε : 0 < ε)
    (e : ∀ i x, ‖Q i x - (A *ᵥ P) i x‖ ≤ ε) : ‖D.inv P - D.mul A.det (D.inv Q)‖ ≤ ε := by
  obtain ⟨b, B, k⟩ := exists_near h' hε
  have := norm_inv_sub h (near_trans k hA e)
  rw [Matrix.det_mul, mul_comm, mul_mul (det_mem hA) (det_mem k.2.1)] at this
  simpa using ultra_sub this (norm_mul_sub (det_mem hA) (norm_inv_sub h' k))

theorem inv_eq_mul_det (hP : ∀ i, P i ∈ D.int) (hA : ∀ i j, A i j ∈ D.int) (h : D.IsSys (A *ᵥ P)) :
    D.inv P = D.mul A.det (D.inv (A *ᵥ P)) :=
  eq_of_close fun _ hε => inv_close (isSys_of_mulVec hP hA h) h hA hε (by simp [hε.le])

def compHom (φ : X → Y) : (Y → ℂ_[p]) →+* X → ℂ_[p] := Pi.ringHom fun x => Pi.evalRingHom _ (φ x)
theorem det_comp (φ : Y → X) : (A.map (· ∘ φ)).det = A.det ∘ φ := ((compHom φ).map_det A).symm

theorem inv_prod {E : Disc p κ Y} {Q : κ → Y → ℂ_[p]} (h : D.IsSys P) (h' : E.IsSys Q) :
    (D.prod E).inv (Sum.elim (P · ∘ Prod.fst) (Q · ∘ Prod.snd)) = (D.inv P).tmul (E.inv Q) := by
  refine eq_of_close fun ε hε => norm_le.2 fun c => ?_
  obtain ⟨a, A, k⟩ := exists_near h hε
  obtain ⟨b, B, k'⟩ := exists_near h' hε
  have := norm_inv_sub (isSys_prod h h') (near_prod k k')
  rw [Matrix.det_fromBlocks_zero₂₁, det_comp, det_comp, ← single_tmul, mul_tmul (det_mem k.2.1) (det_mem k'.2.1)] at this
  refine le_of_eq_of_le (congrArg norm ?_) <| ultra_sub (norm_le.1 this c) (ultra
    (mul_le (inv_mem' h' h'.1 (poleEquiv c).2) (norm_le.1 (norm_inv_sub h k) (poleEquiv c).1))
    (mul_le (mul_mem' (det_mem k.2.1) (single_mem _ a) (poleEquiv c).1)
      (norm_le.1 (norm_inv_sub h' k') (poleEquiv c).2)))
  simp only [ZeroAtInftyContinuousMap.sub_apply, tmul_apply]; ring

variable {E : Disc p ι Y} {F : Disc p ι Z} {φ : X → Y}

theorem isAdic {ψ : Y → X} (h : D.IsMor E R φ) (h' : E.IsMor D R ψ) (e : ∀ x, ψ (φ x) = x) : D.IsAdic E φ := by
  let P i := h.int.hom (E.var _ i 1)
  refine ⟨h.mono le_top, isSys_of_radical P (defIdeal_le (a := 1) (Ideal.le_radical (p_mem _)) fun i => ?_)⟩
  obtain ⟨n, hn⟩ := (mem_radical_iff (h'.int.hom (D.var _ i 1)) E.nonempty.some).2 (D.lt _ i)
  have k : E.defIdeal _ ≤ (sysIdeal P).comap h.int.hom :=
    sysIdeal_le (by rw [Ideal.mem_comap, map_natCast]; exact p_mem P) (self_mem P)
  have := k hn
  rw [Ideal.mem_comap, map_pow, show h.int.hom (h'.int.hom (D.var _ i 1)) = D.var _ i 1 from
    Subtype.ext (funext fun x => congrArg (D.T · i 1) (e x))] at this
  exact ⟨n, this⟩

theorem diag_pows (a b : ι → PInvertedNaturals p) : Matrix.diagonal (E.pows b · ∘ φ) *ᵥ (E.pows a · ∘ φ) = (E.pows (a + b) · ∘ φ) := by
  ext i x; simp [Matrix.mulVec_diagonal, pows, AddChar.map_add_eq_mul, mul_comm]

theorem adic_pows (h : D.IsAdic E φ) (a : ι → PInvertedNaturals p) : D.IsSys (E.pows a · ∘ φ) := by
  choose n c e using fun i => exists_nat (a i)
  refine isSys_of_mulVec (fun i => h.1.int i _) (diag_mem (P := (E.pows c · ∘ φ)) fun i => h.1.int i _) ?_
  rw [diag_pows, add_comm]
  convert isSys_pow h.2 n using 2 with i
  exact funext fun x => (congrArg _ (e i).symm).trans (AddChar.map_nsmul_eq_pow _ _ _)

theorem near_comp {P : ι → Y → ℂ_[p]} {A} (k : E.Near P ε a A) (i x) :
    ‖(E.pows a.e i ∘ φ) x - (A.map (· ∘ φ) *ᵥ (P · ∘ φ)) i x‖ ≤ ε := by
  simpa [Matrix.mulVec, dotProduct] using k.2.2 i (φ x)

theorem adic_isSys (h : D.IsAdic E φ) {P : ι → Y → ℂ_[p]} (hP : E.IsSys P) : D.IsSys (P · ∘ φ) := by
  obtain ⟨a, A, k⟩ := exists_near hP one_half_pos
  obtain ⟨b, B, k'⟩ := exists_near (adic_pows h a.e) one_half_pos
  exact ⟨fun i => h.1.int.comp_mem (hP.1 i), _, one_half_lt_one, _, _,
    near_trans k' (A := A.map (· ∘ φ)) (fun i j => h.1.int.comp_mem (k.2.1 i j)) (near_comp k)⟩

theorem pull_single (h : D.IsAdic E φ) : ∀ a, D.pull E φ (.single a) = D.inv (E.pows a.e · ∘ φ) :=
  Classical.epsilon_spec ((exists_clm (N := M p ι) _ fun a : Pole p ι => norm_inv_le (adic_pows h a.e)).imp fun _ k => k.1)

theorem norm_pull_le (h : D.IsAdic E φ) (α : M p ι) : ‖D.pull E φ α‖ ≤ ‖α‖ := by
  obtain ⟨L, e, k⟩ := exists_clm (N := M p ι) _ fun a : Pole p ι => norm_inv_le (adic_pows h a.e)
  rw [clm_ext (D.pull E φ) L fun a => by rw [e, pull_single h]]; simpa using k α

theorem pull_mul (h : D.IsAdic E φ) {g : Y → ℂ_[p]} (hg : g ∈ E.int) (α : M p ι) :
    D.pull E φ (E.mul g α) = D.mul (g ∘ φ) (D.pull E φ α) := by
  refine semilinear h.1.int _ (fun b a => ?_) hg α
  by_cases! k : ∀ i, b i < a.e i
  · obtain ⟨c, rfl⟩ := pole_sub k
    rw [shift_single, pull_single h, pull_single h, inv_eq_mul_det (adic_pows h c.e).1 (diag_mem (adic_pows h b).1)
      (by rw [diag_pows]; exact adic_pows h _), diag_pows, Matrix.det_diagonal]
    congr 1; ext; simp [mon, pows]
  · obtain ⟨i, k⟩ := k
    obtain ⟨c, hc⟩ := exists_exponent_eq_add_of_le k
    obtain ⟨u, hu⟩ : E.var (padicComplexIntegers₄ p) i (a.e i) ∣ ∏ i, E.var _ i (b i) :=
      dvd_trans (by rw [hc, var_add]; exact dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have : E.mon b = E.pows a.e i * u.1 :=
      ((map_prod E.int.subtype _ _).trans (prod_pows _)).symm.trans (congrArg E.int.subtype hu)
    rw [shift_single_zero k, map_zero, pull_single h, this, mul_comm, Pi.mul_comp,
      mul_mul (h.1.int.comp_mem u.2) ((adic_pows h a.e).1 i), mul_inv' (adic_pows h a.e) i]
    exact (mulL (h.1.int.comp_mem u.2)).map_zero.symm

theorem pull_inv (h : D.IsAdic E φ) {P : ι → Y → ℂ_[p]} (hP : E.IsSys P) : D.pull E φ (E.inv P) = D.inv (P · ∘ φ) := by
  refine eq_of_close fun ε hε => ?_
  obtain ⟨a, A, k⟩ := exists_near hP hε
  have := (norm_pull_le h _).trans (norm_inv_sub hP k)
  rw [map_sub, pull_mul h (det_mem k.2.1), pull_single h, ← det_comp] at this
  simpa using ultra_sub this (inv_close (A := A.map (· ∘ φ)) (adic_isSys h hP) (adic_pows h a.e)
    (fun i j => h.1.int.comp_mem (k.2.1 i j)) hε (near_comp k))

theorem isOver [IsRingOfIntegersOfClosed R] (h : D.IsAdic E φ) (hR : D.IsMor E R φ) : M.IsOver R (D.pull E φ) := fun a b => by
  rw [pull_single h]; exact inv_mem' (adic_pows h _) (fun i => hR i _) b

theorem pull_id : D.pull D id = 1 := ContinuousLinearMap.ext (clm_ext _ _ fun a =>
  (pull_single ⟨isMor_id, isSys_pows onePole⟩ a).trans (inv_pows a))

theorem adic_comp {ψ : Y → Z} (h' : E.IsAdic F ψ) (h : D.IsAdic E φ) : D.IsAdic F (ψ ∘ φ) :=
  ⟨h'.1.comp h.1, adic_isSys h h'.2⟩

theorem pull_comp {ψ : Y → Z} (h' : E.IsAdic F ψ) (h : D.IsAdic E φ) : D.pull F (ψ ∘ φ) = D.pull E φ * E.pull F ψ :=
  ContinuousLinearMap.ext (clm_ext _ _ fun a => by
    show _ = D.pull E φ (E.pull F ψ _)
    rw [pull_single (adic_comp h' h), pull_single h', pull_inv h (adic_pows h' _)]; rfl)

variable {X' Y' : Type} {D' : Disc p κ X'} {E' : Disc p κ Y'} {φ' : X' → Y'}

theorem adic_prodMap (h : D.IsAdic E φ) (h' : D'.IsAdic E' φ') : (D.prod D').IsAdic (E.prod E') (Prod.map φ φ') := by
  refine ⟨(h.1.comp isMor_fst).prod (h'.1.comp isMor_snd), ?_⟩
  convert isSys_prod h.2 h'.2 using 1
  ext (i | i) <;> rfl

theorem pull_tmul (h : D.IsAdic E φ) (h' : D'.IsAdic E' φ') (α : M p ι) (β : M p κ) :
    (D.prod D').pull (E.prod E') (Prod.map φ φ') (α.tmul β) = (D.pull E φ α).tmul (D'.pull E' φ' β) := by
  set L := (D.prod D').pull (E.prod E') (Prod.map φ φ')
  refine clm_ext (L ∘L tmulRightFactor β) (tmulRightFactor (D'.pull E' φ' β) ∘L D.pull E φ) (fun a => ?_) α
  refine clm_ext (L ∘L tmulLeftFactor (.single a)) (tmulLeftFactor (D.pull E φ (.single a)) ∘L D'.pull E' φ') (fun b => ?_) β
  simp only [ContinuousLinearMap.comp_apply, tmulLeftFactor_apply, L]
  rw [single_tmul, pull_single (adic_prodMap h h'), pull_single h, pull_single h', ← inv_prod (adic_pows h _) (adic_pows h' _)]
  congr 1
  ext (i | i) <;> rfl

end ArtinSoluble.C.Rec.Symb
