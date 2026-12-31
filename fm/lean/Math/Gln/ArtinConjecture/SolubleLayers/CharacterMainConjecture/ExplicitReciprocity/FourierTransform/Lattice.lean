import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.FourierTransform.RulesOnDiscs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.FourierTransform.FrobeniusNorm
noncomputable section
open Filter Topology
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec.Disc.ReciprocityFractions
open scoped Symb
variable {p : ℕ} [hp : Fact p.Prime] {ι κ X Y V : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [TopologicalSpace V] {D : Disc p ι X} {f f' t : ι → X → ℂ_[p]} {v : V → X} {Ψ Ψ' : V → ℂ_[p]} {e k g u w : X → ℂ_[p]}
  {G : ι → X → ℂ_[p]} {J : Matrix ι ι ℂ_[p]}

variable (D f) in
def cong (k : X → ℂ_[p]) : Subring ((X → ℂ_[p]) × (X → ℂ_[p])) where
  carrier := {x | x.1 ∈ D.hol ∧ x.2 ∈ D.hol ∧ k * (x.1 - x.2) ∈ D.ideal f}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, ofEq (add_mem a.2.2 b.2.2) (by dsimp; ring)⟩
  neg_mem' a := ⟨neg_mem a.1, neg_mem a.2.1, ofEq (neg_mem a.2.2) (by dsimp; ring)⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, mul_mem a.2.1 b.2.1, ofEq (add_mem (lmul b.1 a.2.2) (lmul a.2.1 b.2.2)) (by dsimp; ring)⟩

variable (D f v) in
def acts : Subsemiring (X → ℂ_[p]) where
  carrier := {g | g ∈ D.hol ∧ IsLocallyConstant (g ∘ v) ∧ ∀ Ψ, D.FractionHypotheses f v Ψ 1 1 → D.mul g (D.frac f v Ψ 1 1) = D.frac f v (g ∘ v * Ψ) 1 1}
  zero_mem' := ⟨zero_mem _, .const 0, fun _ h => (mul_const 0 _).trans (h.frac_smul 0).symm⟩
  one_mem' := ⟨one_mem _, .const 1, fun _ h => (mul_const 1 _).trans (h.frac_smul 1).symm⟩
  add_mem' a b := ⟨add_mem a.1 b.1, a.2.1.add b.2.1, fun _ h => by
    rw [h.isFin.add_mul a.1 b.1, a.2.2 _ h, b.2.2 _ h, ← (fractionHypotheses_mul_left h a.2.1).frac_add (fractionHypotheses_mul_left h b.2.1), ← add_mul]; rfl⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, a.2.1.mul b.2.1, fun _ h => by
    rw [h.isFin.mul_mul a.1 b.1, b.2.2 _ h, a.2.2 _ (fractionHypotheses_mul_left h b.2.1), ← mul_assoc]; rfl⟩

variable (D f v) in
structure Chars (G : ι → X → ℂ_[p]) (J : Matrix ι ι ℂ_[p]) : Prop where
  mem : ∀ i, G i ∈ D.hol
  near : ∀ i x, ‖G i x - 1‖ < 1
  log : ∀ i, P.padicLogarithm ∘ G i = ∑ j, (fun _ => J i j) * f j
  lc : ∀ i, IsLocallyConstant (G i ∘ v)
  sys : ∀ t, D.IsSys t → D.IsSys fun i => G i - 1 + t i

theorem Chars.log_mem (c : Chars D f v G J) (i) : P.padicLogarithm ∘ G i ∈ D.ideal f :=
  ofEq (sum_mem fun j _ => lmul (cmem _) (gen j)) (c.log i)

theorem Chars.symbol (c : Chars D f v G J) (hv : D.IsZeros f v) (hk : Idem D f k) (h1 : ∀ i a, k (v a) ≠ 0 → G i (v a) = 1)
    (s : D.IsSys t) (ht : ∀ i, ∃ P, k * P ∈ D.ideal f ∧ ∃ y ∈ D.hol, t i = G i - 1 + y * P ^ 2) :
    ∃ d, (d, fun _ => J.det) ∈ cong D f k ∧ (∀ i, d * f i ∈ D.ideal t) ∧
      ∀ e α, D.IsRes f e α → e * (k - 1) ∈ D.ideal f → α = D.mul (e * d) (D.inv t) := by
  have k1 : (k, 1) ∈ cong D f k := ⟨hk.1, one_mem _, hk.2⟩
  have (i : ι) : ∃ A : ι → X → ℂ_[p], (∀ j, (A j, fun _ => J i j) ∈ cong D f k) ∧ k ^ 2 * t i = ∑ j, A j * f j := by
    obtain ⟨P, hP, y, hy, e⟩ := ht i
    obtain ⟨z, hz, l⟩ := log_sq (c.mem i) (c.near i)
    have hG := step_log hv hk.step (c.mem i) (c.near i) (c.log_mem i) (h1 i)
    obtain ⟨a, ha, ea⟩ := combo (lmul hy hP)
    obtain ⟨b, hb, eb⟩ := combo (lmul hz hG)
    refine ⟨fun j => k ^ 2 * (fun _ => J i j) + (k * P * a j - k * (G i - 1) * b j), fun j => ?_, ?_⟩
    · have m : k * P * a j - k * (G i - 1) * b j ∈ D.ideal f := ofEq (sub_mem (lmul (ha j) hP) (lmul (hb j) hG)) (by ring)
      exact ⟨add_mem (mul_mem (pow_mem hk.1 2) (cmem _)) (toHol m hv.mem), cmem _,
        ofEq (add_mem (lmul (cmem (J i j)) (pow_mem k1 2).2.2) (lmul hk.1 m)) (by dsimp; ring)⟩
    · generalize G i - 1 = g at *
      simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← ea, ← eb, ← c.log, l, e]
      ring
  obtain ⟨A, hA, eA⟩ : ∃ A : Matrix ι ι (X → ℂ_[p]), (∀ i j, (A i j, fun _ => J i j) ∈ cong D f k) ∧ ∀ i, k ^ 2 * t i = A.mulVec f i := by
    choose A a b using this; exact ⟨A, a, b⟩
  have Ah i j : A i j ∈ D.hol := (hA i j).1
  refine ⟨A.det, ?_, fun i => ?_, fun e α r h =>
    Div.res_eq r ⟨s, pow_mem hk.1 2, Ah, eA⟩ (ofEq (lmul (add_mem hk.1 (one_mem _)) h) (by ring))⟩
  · convert Subring.sum_mem (cong D f k) (t := .univ) fun (σ : Equiv.Perm ι) _ =>
      mul_mem (intCast_mem _ σ.sign) (Subring.prod_mem _ (t := .univ) fun i _ => hA (σ i) i) using 1
    ext <;> simp [Matrix.det_apply', Prod.fst_sum, Prod.snd_sum, Prod.fst_prod, Prod.snd_prod]
  · refine ofEq (incl (vec_mem (A := A.adjugate) (f := A.mulVec f) (fun i j => ?_) i) fun j => ofEq (lmul (pow_mem hk.1 2) (gen j)) (eA j).symm) ?_
    · rw [Matrix.adjugate_apply]
      exact det_hol fun a b => by rw [Matrix.updateRow_apply, Pi.single_apply]; split_ifs <;> simp [Ah]
    · rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl

theorem support_idem (h : D.FractionHypotheses f v Ψ 1 1) : ∃ k, Idem D f k ∧ (∀ a, Ψ a = 0 → k (v a) = 0) ∧ ∀ a, Ψ a ≠ 0 → k (v a) = 1 := by
  have c := (h.2.isClopen_fiber 0).compl
  simpa using exists_idem h.1 c.2 (h.3.of_isClosed_subset c.1 (subset_tsupport _))

theorem Chars.lower (c : Chars D f v G J) (h : D.FractionHypotheses f v Ψ 1 1) (h1 : ∀ i a, Ψ a ≠ 0 → G i (v a) = 1) (a : V) :
    ‖Ψ a‖ * ‖J.det‖ ≤ ‖D.frac f v Ψ 1 1‖ := by
  by_cases ha : Ψ a = 0
  · simp [ha]
  obtain ⟨k, hk, k0, k1⟩ := support_idem h
  obtain ⟨P, hP, kP⟩ := hk.3
  have s := c.sys _ (hP.pow fun _ => 2)
  obtain ⟨d, hd, -, H⟩ := c.symbol h.1 hk (fun i a z => h1 i a (mt (k0 a) z)) s fun i => ⟨_, kP i, 1, one_mem _, by ring⟩
  obtain ⟨e, he, rfl⟩ := h.1.exists_step h.2 h.3
  have z {y} (m : k * y ∈ D.ideal f) : y (v a) = 0 := by simpa [k1 a ha] using vanish m (h.1.zero · a)
  rw [H e _ (res_one h he rfl) (ofEq (h.1.step_unique (h.1.step_mul hk.step he) he (funext fun a => by
    by_cases ha : e (v a) = 0
    · simp [ha]
    · simp [k1 a ha])) (by ring))]
  refine le_of_eq_of_le ?_ (value_le (x := v a) s (mul_mem he.1 hd.1) fun i => by simp [h1 i a ha, z (kP i)])
  rw [Pi.mul_apply, norm_mul, sub_eq_zero.1 (z hd.2.2)]; rfl

theorem Chars.upper (c : Chars D f v G J) (c' : Chars D f v (G · ^ p) ((p : ℂ_[p]) • J)) (J0 : J.det ≠ 0) {L : Set V}
    (h : D.FractionHypotheses f v (L.indicator 1) 1 1) (ne : L.Nonempty) (h1 : ∀ i, ∀ a ∈ L, G i (v a) ^ p = 1) {ν : ℝ}
    (hν : ‖D.frac f v (L.indicator 1) 1 1‖ / ‖((p : ℂ_[p]) • J).det‖ = ν) :
    (‖D.frac f v (Set.indicator {a ∈ L | ∀ i, G i (v a) = 1} 1) 1 1‖ / ‖J.det‖) ^ p ≤ max ν (‖(p : ℂ_[p])‖ * ν ^ p) := by
  classical
  obtain ⟨k, hk, k0, k1⟩ := support_idem h
  have r := res_one h hk.step (funext fun a => by
    by_cases ha : a ∈ L
    · simpa [ha] using k1 a
    · simpa [ha] using k0 a)
  obtain ⟨P, hP, kP⟩ := hk.3
  have h1' i a (z : L.indicator (1 : V → ℂ_[p]) a ≠ 0) := h1 i a (Set.mem_of_indicator_ne_zero z)
  have low := c'.lower h h1' ne.some
  rw [Set.indicator_of_mem ne.some_mem, Pi.one_apply, norm_one] at low
  obtain ⟨t, s, et⟩ : ∃ t, D.IsSys t ∧ ∀ i, t i + 1 - G i = P i ^ 2 := ⟨_, c.sys _ (hP.pow fun _ => 2), fun i => by ring⟩
  have ti i := add_mem (s.1 i) (one_mem _)
  have s' := sys_frob s
  obtain ⟨d, hd, df, H⟩ := c'.symbol h.1 hk (fun i a z => h1' i a (mt (k0 a) z)) s' fun i => ⟨_, kP i, _,
    Subring.sum_mem _ (t := .range p) fun j _ => mul_mem (pow_mem (mem_hol (ti i)) j) (pow_mem (c.mem i) (p - 1 - j)),
    by rw [← et, geom_sum₂_mul]; ring⟩
  have pm := pow_ne_zero (Fintype.card ι) (p_ne (p := p))
  have eδ := J.det_smul p
  generalize ((p : ℂ_[p]) • J).det = δ at hν low hd eδ
  have δ0 : δ ≠ 0 := eδ ▸ mul_ne_zero pm J0
  have kd : k * d ∈ D.hol := mul_mem hk.1 hd.1
  have sc {t} (s : D.IsSys t) : ‖D.mul ((fun _ => δ⁻¹) * (k * d)) (D.inv t)‖ = ‖D.mul (k * d) (D.inv t)‖ / ‖δ‖ := by
    rw [s.isFin.mul_mul (cmem _) kd, mul_const, norm_smul, norm_inv, inv_mul_eq_div]
  refine le_of_eq_of_le (congrArg (· ^ p) ?_) (frob_le s (mul_mem (cmem δ⁻¹) kd)
    (ofEq (kills (lmul (cmem (δ⁻¹ ^ 2)) (add_mem hd.2.2 (lmul hd.1 hk.2))) df) (by ext; dsimp; field_simp; ring))
    (by rw [sc s', ← H k _ r hk.2, hν]) (by rwa [← hν, le_div_iff₀ (norm_pos_iff.2 δ0)]))
  have ev : (Matrix.diagonal fun i => ∑ j ∈ .range p, (t i + 1) ^ j).mulVec t = fun i => (t i + 1) ^ p - 1 :=
    funext fun i => by rw [Matrix.mulVec_diagonal, ← geom_sum_mul, add_sub_cancel_right]
  have ac : ∏ i, ∑ j ∈ .range p, G i ^ j ∈ acts D f v := prod_mem fun i _ => sum_mem fun j _ =>
    Subsemiring.pow_mem (acts D f v) (x := G i) ⟨c.mem i, c.lc i, fun _ o => mul_log o (c.mem i) (c.near i) (c.log_mem i) (c.lc i)⟩ j
  obtain ⟨Th, -, cg⟩ : ∏ i, ∑ j ∈ .range p, (t i + 1, G i) ^ j ∈ cong D f k := prod_mem fun i _ => sum_mem fun j _ =>
    Subring.pow_mem (cong D f k) (x := (t i + 1, G i))
      ⟨mem_hol (ti i), c.mem i, ofEq (lmul (mem_hol (hP.1 i)) (kP i)) (by dsimp only; rw [et]; ring)⟩ j
  simp only [Prod.fst_prod, Prod.snd_prod, Prod.fst_sum, Prod.snd_sum, Prod.pow_mk] at Th cg
  have val : Set.indicator {a ∈ L | ∀ i, G i (v a) = 1} 1 =
      ((p : ℂ_[p]) ^ Fintype.card ι)⁻¹ • ((∏ i, ∑ j ∈ .range p, G i ^ j) ∘ v * L.indicator 1) := by
    ext a
    by_cases ha : a ∈ L
    swap; · simp [ha]
    by_cases g : ∀ i, G i (v a) = 1
    · simp [ha, g, inv_mul_cancel₀ pm]
    obtain ⟨i, hi⟩ := not_forall.1 g
    have : ∏ i, ∑ j ∈ .range p, G i (v a) ^ j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [geom_sum_eq hi, h1 i a ha])
    rw [Set.indicator_of_notMem fun h => g h.2]; simp [this]
  rw [sc s, Div.transform s (Symb.diag_mem fun i => Subring.sum_mem _ (t := .range p) fun j _ => pow_mem (ti i) j) (by rwa [ev]) kd,
    ev, Matrix.det_diagonal, mul_right_comm, ← H _ _ ((r.mul ac.1).congr (ofEq cg (by ring))) (ofEq (lmul Th hk.2) (by ring)),
    val, (fractionHypotheses_mul_left h ac.2.1).frac_smul, ac.2.2 _ h, norm_smul, norm_inv, inv_mul_eq_div, eδ, norm_mul, div_div]

end ArtinSoluble.C.Rec.Disc.ReciprocityFractions
