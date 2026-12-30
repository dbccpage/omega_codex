import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeLatticeStatements

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP Classical PeriodBoundGradedLattices.Gr
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
namespace GB
variable {A : Arith} {dg : Degree A} {C : ℝ} {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
def bd (ν : Type) {R : Type} [_root_.Zero R] (t : Matrix κ ι R) : Matrix (κ × ν) (ι × ν) R := fun a b => if a.2 = b.2 then t a.1 b.1 else 0
omit [Fintype κ] in
theorem act_bd {R : Type} [CommRing R] {M : PP.{0} R} (t : Matrix κ ι R) (y : ι × ν → M.W) (i) :
    (fun a => act M.W (bd ν t) y (a, i)) = act M.W t fun a => y (a, i) := funext fun a => by
  simp [act_apply, bd, Fintype.sum_prod_type, ite_smul]
theorem bd_pi {R : Type} [CommRing R] {M : PP.{0} R} (t : Matrix κ ι R) (S : ν → M.Sub ι) :
    (Sub.pi S).map (bd ν t) = Sub.pi fun q => (S q).map t := Sub.ext fun x => by
  simp only [Sub.mem_map, Sub.mem_pi]
  refine ⟨?_, fun a => ?_⟩
  · rintro ⟨y, a, rfl⟩ i
    exact ⟨_, a i, (act_bd t y i).symm⟩
  · choose y a f using a
    exact ⟨fun b => y b.2 b.1, a, funext fun b => congrFun ((act_bd t (fun b => y b.2 b.1) b.2).trans (f b.2)) b.1⟩
omit [Fintype κ] in
theorem bd_mulVec {R : Type} [CommRing R] (t : Matrix κ ι R) (x : ι × ν → R) (a q) :
    (bd ν t *ᵥ x) (a, q) = (t *ᵥ fun i => x (i, q)) a := by
  simp [bd, mulVec, dotProduct, Fintype.sum_prod_type]
omit [Fintype ι] [Fintype κ] [Fintype ν] in
theorem re_bd (t : Matrix κ ι ℚ) : re (bd ν t) = bd ν (re t) := by
  ext a b; simp only [re, bd, map_apply]; split_ifs <;> simp
theorem euclidean_prod_eq_sum (x : ι × ν → ℝ) : euc _ x = ∑ q, euc ι fun i => x (i, q) := by
  simp only [euclideanForm_apply]; exact Fintype.sum_prod_type_right _
theorem exactHeight_pi (T : TauLaws dg) (g : Matrix ι ι ℚ) {S : ν → A.M.Sub ι} (h : ∀ q, A.Word (S q)) :
    hv dg (bd ν g) (Sub.pi S : A.M.Sub _) = ∑ q, hv dg g (S q) := by
  have w : A.Word (Sub.pi S : A.M.Sub _) := Arith.word_pi h
  have c : ∀ t : Matrix ι ι ℤ, intCastMatrix₂ ℚ (bd ν t) = bd ν (intCastMatrix₂ ℚ t) := fun t => by
    ext a b; simp only [intCastMatrix₂, bd, map_apply]; split_ifs <;> simp
  have e : intCastMatrix₂ ℚ (bd ν g.num) = (g.den : ℚ) • bd ν g := by
    rw [c, castMatrix_num_eq_den_smul]; ext a b; simp [bd]
  have s := T.smul g.den (bd ν g) _ w (Nat.cast_ne_zero.2 g.den_ne_zero)
  rw [← e, (T.int _ _ w).1, bd_pi, length_pi₂] at s
  have k : A.tau (bd ν g.num) (Sub.pi S : A.M.Sub _) = ∑ q, A.tau g.num (S q) := by
    rw [Arith.tau_eq (dg.summable _ _ w), Finset.sum_congr rfl fun q _ => Arith.tau_eq (dg.summable _ _ (h q)),
      ← ENNReal.toReal_sum fun q _ => dg.summable _ _ (h q)]
    congr 1
    simp only [Arith.eTotalTorsion]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine tsum_congr fun ℓ => ?_
    rw [← Finset.mul_sum, Arith.tauAtE, c, bd_pi, Arith.bar_pi, Arith.bar_pi, bd_pi, PreLen.rel_pi]
    rfl
  rw [k, Rat.cast_natCast, Nat.abs_cast] at s
  simp only [hv, bd_pi, T.deg_pi _ fun q => Arith.word_map g (h q), Finset.sum_sub_distrib, tauQ.eq_def g, ← Finset.sum_mul]
  linarith
theorem abs_height_sub_exactHeight_le (H : HtLaws dg C) {g : Matrix ι ι ℚ} {Q : Form ι} (p : Q.PosDef) {S : A.M.Sub ι} (h : A.Word S)
    (hg : ∀ x, euc ι (re g *ᵥ x) ≤ Q x ∧ Q x ≤ 4 * euc ι (re g *ᵥ x)) : |HeightForForm dg S Q - hv dg g S| ≤ 4 * (C * mu (card ι)) := by
  have C0 : 0 ≤ C := zero_le_one.trans H.one_le
  have gi : Function.Injective g.mulVec := (formLaws.inj g).2 fun x y e => by
    by_contra n
    have := (hg (x - y)).2
    rw [mulVec_sub, e, sub_self, map_zero] at this
    linarith [p _ (sub_ne_zero.2 n)]
  have a := H.le_Ht g S Q h p gi fun x => (hg x).1
  have b := H.Ht_le g S Q h p fun x => (hg x).2
  have := mul_le_mul_of_nonneg_left (mu_two_mul (card ι)) C0
  have := mul_nonneg C0 (mu_nonneg (card ι))
  rw [← two_mul] at a
  rw [hv, abs_le]; constructor <;> linarith
theorem pos_pi {Q : Form ι} {Q' : Form (ι × ν)} (p : Q.PosDef) (e : ∀ x, Q' x = ∑ q, Q fun i => x (i, q)) : Q'.PosDef := fun x n => by
  obtain ⟨⟨a, q⟩, n⟩ := Function.ne_iff.1 n
  rw [e]
  exact Finset.sum_pos' (fun _ _ => p.nonneg _) ⟨q, Finset.mem_univ _, p _ (Function.ne_iff.2 ⟨a, n⟩)⟩
theorem ht_pi (T : TauLaws dg) (H : HtLaws dg C) (S : ν → A.M.Sub ι) (Q : Form ι) (Q' : Form (ι × ν)) (h : ∀ q, A.Word (S q))
    (p : Q.PosDef) (e : ∀ x, Q' x = ∑ q, Q fun i => x (i, q)) :
    |HeightForForm dg (Sub.pi S : A.M.Sub (ι × ν)) Q' - ∑ q, HeightForForm dg (S q) Q| ≤ 8 * C * mu (card (ι × ν)) := by
  have C0 : 0 ≤ C := zero_le_one.trans H.one_le
  obtain ⟨g, -, hg⟩ := formLaws.approx Q p
  have a := abs_height_sub_exactHeight_le H (g := bd ν g) (pos_pi p e) (Arith.word_pi h) fun x => by
    simp only [e, euclidean_prod_eq_sum, re_bd, bd_mulVec, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun _ _ => (hg _).1, Finset.sum_le_sum fun _ _ => (hg _).2⟩
  have b := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => abs_height_sub_exactHeight_le H p (h q) hg)
  rw [Finset.sum_sub_distrib, ← exactHeight_pi T g h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b
  have m : card ν * mu (card ι) ≤ mu (card (ι × ν)) := by
    rcases Nat.eq_zero_or_pos (card ν) with z | z
    · rw [z, Nat.cast_zero, zero_mul]; exact mu_nonneg _
    have : (1 : ℝ) ≤ card ν := by exact_mod_cast z
    rw [card_prod, mu, mu, ← mul_assoc]
    push_cast
    have := Nat.cast_nonneg (α := ℝ) (card ι)
    exact mul_le_mul (le_of_eq (by ring)) (Real.log_le_log (by positivity) (by nlinarith)) (Real.log_nonneg (by linarith)) (by positivity)
  have := mul_le_mul_of_nonneg_left m C0
  rw [abs_le] at *
  constructor <;> linarith [a.1, a.2, b.1, b.2]

omit [Fintype κ] in
theorem act_matrixOfMap {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M] {f : ι → κ} (i : f.Injective) (x : ι → M) :
    act M (mx R f) x = Function.extend f x 0 := funext fun b => by
  rw [act_apply]
  by_cases h : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := h
    simp [mx, i.eq_iff, i.extend_apply, ite_smul]
  · rw [Function.extend_apply' _ _ _ h]
    exact Finset.sum_eq_zero fun a _ => by rw [mx, if_neg fun e => h ⟨a, e.symm⟩, zero_smul]
theorem deg_map_of_injective (T : TauLaws dg) {f : ι → κ} (i : f.Injective) {S : A.M.Sub ι} (h : A.Word S) :
    tauQ (mx ℚ f) S = 0 ∧ dg.deg (S.map (mx ℚ f) : A.M.Sub κ) = dg.deg S := by
  constructor
  · have := T.split (mx ℤ f) (mx ℤ f)ᵀ S h (by ext a b; simp [mx, Matrix.mul_apply, i.eq_iff, one_apply, eq_comm])
    rwa [show intCastMatrix₂ ℚ (mx ℤ f) = mx ℚ f by ext; simp [intCastMatrix₂, mx]] at this
  let e : ι ⊕ ((Set.range f)ᶜ : Set κ) ≃ κ := ((Equiv.ofInjective f i).sumCongr (.refl _)).trans (Equiv.Set.sumCompl _)
  have w : A.Word (⊥ : A.M.Sub ((Set.range f)ᶜ : Set κ)) := Word.bot _
  have := dg.reindex e _ (Word.oplus h w)
  rw [dg.oplus _ _ h w, T.deg_bot, add_zero] at this
  rw [← this]
  congr 1
  have k : (S.oplus ⊥ : A.M.Sub (ι ⊕ ((Set.range f)ᶜ : Set κ))) = S.map (mx ℚ Sum.inl) := Sub.ext fun x => by
    rw [Sub.mem_oplus, Sub.mem_map]
    simp only [act_matrixOfMap Sum.inl_injective]
    refine ⟨fun a => ⟨_, a.1, funext fun b => ?_⟩, ?_⟩
    · rcases b with b | b
      · exact Sum.inl_injective.extend_apply _ _ _
      · rw [Function.extend_apply' _ _ _ (by simp)]; exact (congrFun a.2 b).symm
    · rintro ⟨y, a, rfl⟩
      exact ⟨by convert a using 1; exact funext fun b => Sum.inl_injective.extend_apply _ _ _,
        funext fun b => Function.extend_apply' _ _ _ (by simp)⟩
  rw [Arith.perm, k, Sub.map_map]
  congr 1
  ext b a
  simp [mx, bijectionMatrix, Matrix.mul_apply, e, eq_comm]
theorem word_iSup {S : ν → A.M.Sub ι} (h : ∀ q, A.Word (S q)) : A.Word (⨆ q, S q) := by
  rw [← Finset.sup_univ_eq_iSup]; exact Word.finsetSup _ fun q _ => h q
theorem exactHeight_iSup_blocks (T : TauLaws dg) (c : ι → ν) {G : Matrix ι ι ℚ} (gi : Function.Injective G.mulVec) (hG : ∀ a b, c a ≠ c b → G a b = 0)
    {S : ν → A.M.Sub ι} (h : ∀ q, A.Word (S q)) (s : ∀ q, ∀ x ∈ (S q).1, ∀ a, c a ≠ q → x a = 0) :
    hv dg G (⨆ q, S q) = ∑ q, hv dg G (S q) := by
  have i : (fun a => (a, c a)).Injective := fun _ _ e => congrArg Prod.fst e
  have w : A.Word (⨆ q, S q) := word_iSup h
  have ex : ∀ (x : ι → A.M.W) a q, act A.M.W (mx ℚ fun a => (a, c a)) x (a, q) = if c a = q then x a else 0 := fun x a q => by
    rw [act_matrixOfMap i]; split_ifs with e
    · subst e; exact i.extend_apply _ _ _
    · exact Function.extend_apply' _ _ _ (by rintro ⟨b, k⟩; cases k; exact e rfl)
  have e : (⨆ q, S q).map (mx ℚ fun a => (a, c a)) = Sub.pi S := by
    refine le_antisymm (Sub.map_le_iff.2 (iSup_le fun q x hx => Sub.mem_comap.2 (Sub.mem_pi.2 fun q' => ?_))) fun y hy => ?_
    · simp only [ex]
      by_cases k : q' = q
      · subst k; convert hx using 2 with a; split_ifs with n; exacts [rfl, (s _ x hx a n).symm]
      · convert (S q').1.zero_mem using 2 with a; split_ifs with n; exacts [s _ x hx a (n ▸ k), rfl]
    · rw [Sub.mem_pi] at hy
      refine ⟨∑ q, fun a => y (a, q), Submodule.sum_mem _ fun q _ => le_iSup S q (hy q), funext fun ⟨a, q⟩ => ?_⟩
      rw [ex, Finset.sum_apply]; split_ifs with n
      · exact Finset.sum_eq_single q (fun q' _ k => s _ _ (hy q') a (n ▸ k.symm)) (by simp)
      · exact (s _ _ (hy q) a n).symm
  have cm : bd ν G * mx ℚ (fun a => (a, c a)) = mx ℚ (fun a => (a, c a)) * G := by
    ext ⟨a, q⟩ b
    by_cases k : c a = c b
    · simp [mx, bd, Matrix.mul_apply, ite_and, k]
    · simp [mx, bd, Matrix.mul_apply, ite_and, hG a b k]
  have b₁ := matrixHeight_mul dg formLaws T (h := bd ν G) (fun x y k => funext fun p => congrFun (gi (a₁ := fun i => x (i, p.2))
    (a₂ := fun i => y (i, p.2)) (funext fun a => by rw [← bd_mulVec, ← bd_mulVec, k])) p.1) (mx ℚ fun a => (a, c a)) w
  have b₂ := matrixHeight_mul dg formLaws T (h := mx ℚ fun a => (a, c a)) (fun x y k => funext fun a => by
    simpa [mx, mulVec, dotProduct, ite_and] using congrFun k (a, c a)) G w
  have m := deg_map_of_injective T i (Arith.word_map G w)
  rw [cm, b₂, e, exactHeight_pi T G h, (deg_map_of_injective T i w).1, hv, m.1, m.2] at b₁
  rw [hv]; linarith
theorem blk_form (c : ι → ν) {Q : Form ι} (p : Q.PosDef) (o : ∀ q x, Q x = Q (pv (c · = q) x) + Q (pv (c · ≠ q) x)) :
    ∃ G : Matrix ι ι ℚ, (∀ a b, c a ≠ c b → G a b = 0) ∧ ∀ x, euc ι (re G *ᵥ x) ≤ Q x ∧ Q x ≤ 4 * euc ι (re G *ᵥ x) := by
  have sm : ∀ x (s : Finset ν), Q (pv (c · ∈ s) x) = ∑ q ∈ s, Q (pv (c · = q) x) := fun x s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, ← map_zero Q]; congr 1; funext a; simp [pv]
    | insert q s n ih =>
      rw [Finset.sum_insert n, ← ih, o q]
      congr 2 <;> funext a <;> by_cases k : c a = q <;> simp [pv, k, n]
  have ex : ∀ q (y : {a // c a = q} → ℝ) a, (mx ℝ Subtype.val *ᵥ y) a = if h : c a = q then y ⟨a, h⟩ else 0 := fun q y a => by
    split_ifs with h
    · rw [mulVec, dotProduct, Finset.sum_eq_single ⟨a, h⟩ (fun b _ n => by
        rw [mx, if_neg fun e => n (Subtype.ext e.symm), zero_mul]) (by simp)]; simp [mx]
    · exact Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left (if_neg fun e : a = b.1 => h (e ▸ b.2)) _
  choose g _ hg using fun q => formLaws.approx (pull (mx ℝ (Subtype.val : {a // c a = q} → ι)) Q) fun y n => p _ (by
    obtain ⟨a, n⟩ := Function.ne_iff.1 n
    exact Function.ne_iff.2 ⟨a.1, by change (mx ℝ Subtype.val *ᵥ y) a.1 ≠ 0; rwa [ex, dif_pos a.2]⟩)
  refine ⟨fun a b => if h : c b = c a then g (c a) ⟨a, rfl⟩ ⟨b, h⟩ else 0, fun a b n => dif_neg n.symm, fun x => ?_⟩
  have e₁ : Q x = ∑ q, pull (mx ℝ (Subtype.val : {a // c a = q} → ι)) Q fun a => x a.1 := by
    have := sm x Finset.univ
    rw [show pv (c · ∈ Finset.univ) x = x by funext a; simp [pv]] at this
    rw [this]
    refine Finset.sum_congr rfl fun q _ => congrArg Q (funext fun a => ?_)
    change _ = (mx ℝ Subtype.val *ᵥ _) a
    rw [ex, pv]; split_ifs <;> rfl
  have e₂ : euc ι (re (fun a b => if h : c b = c a then g (c a) ⟨a, rfl⟩ ⟨b, h⟩ else 0) *ᵥ x) =
      ∑ q, euc _ (re (g q) *ᵥ fun a => x a.1) := by
    simp only [euclideanForm_apply]
    rw [← Fintype.sum_fiberwise c]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl ?_
    rintro ⟨a, rfl⟩ -
    congr 1
    simp only [mulVec, dotProduct, re, Matrix.map, of_apply]
    rw [← Fintype.sum_fiberwise c, Finset.sum_eq_single (c a) (fun q _ n => Finset.sum_eq_zero fun b _ => by
      rw [dif_neg (b.2.symm ▸ n)]; simp) (by simp)]
    exact Finset.sum_congr rfl fun b _ => by rw [dif_pos b.2]
  rw [e₁, e₂, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun _ _ => (hg _ _).1, Finset.sum_le_sum fun _ _ => (hg _ _).2⟩
theorem graded_piece_word (d : ι → ℕ) (c) {S : A.M.Sub ι} (h : A.Word S) : A.Word (pc (W := A.toLeveledPartitionPartyModel) d c S) :=
  Word.map _ (word_kerQ4 _ h)
theorem _root_.PeriodBoundConeSystems.blkGoal : BlkGoal := by
  intro A dg
  obtain ⟨T, ⟨C, H, -⟩, -⟩ := head.2.2.2 A dg
  have C0 : 0 ≤ C := zero_le_one.trans H.one_le
  refine ⟨8 * C, by positivity, ht_pi T H, fun {ι} _ d ρ S Q h p f o => ?_⟩
  obtain ⟨G, hG, g⟩ := blk_form (Set.rangeFactorization d) p fun q x => by
    simp only [Subtype.ext_iff, ne_eq]; exact o q.1 x
  have gi : Function.Injective G.mulVec := (formLaws.inj G).2 fun x y e => by
    by_contra n
    have := (g (x - y)).2
    rw [mulVec_sub, e, sub_self, map_zero] at this
    linarith [p _ (sub_ne_zero.2 n)]
  have key : ∀ ρ : ι → GG Name, (∀ a a', d a = d a' → ρ a = ρ a') → |HeightForForm dg (grS (W := A.toLeveledPartitionPartyModel) d ρ S) Q -
      ∑ q : Set.range d, hv dg G (pc (W := A.toLeveledPartitionPartyModel) d q S)| ≤ 4 * (C * mu (card ι)) := fun ρ f => by
    have e : grS (W := A.toLeveledPartitionPartyModel) d ρ S = ⨆ q : Set.range d, rn (W := A.toLeveledPartitionPartyModel) (ρ q.2.choose) (pc d q S) :=
      le_antisymm (iSup_le fun a => le_iSup_of_le ⟨d a, a, rfl⟩ (le_of_eq (congrArg (rn · _) (f _ _ (Exists.choose_spec (⟨a, rfl⟩ : ∃ y, d y = d a)).symm))))
        (iSup_le fun q => le_iSup_of_le q.2.choose (by rw [q.2.choose_spec]))
    have w : ∀ q : Set.range d, A.Word (rn (W := A.toLeveledPartitionPartyModel) (ρ q.2.choose) (pc d q S)) := fun q => Arith.word_act _ (graded_piece_word d q h)
    have := abs_height_sub_exactHeight_le H p (word_iSup w) g
    rw [exactHeight_iSup_blocks T _ gi hG w fun q x hx a n => by
      rw [pc, rn, Hom.app_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact Finset.sum_eq_zero fun b _ => by rw [pj, if_neg fun k => n (Subtype.ext k.2), zero_smul]] at this
    rw [e]
    convert this using 4 with q
    rw [hv, hv, T.act, ← Hom.app_map, dg.act _ _ (Arith.word_map _ (graded_piece_word d q h))]
  have a := abs_le.1 (key ρ f)
  have b := abs_le.1 (key 1 fun _ _ _ => rfl)
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

end GB
end PeriodBoundConeSystems
