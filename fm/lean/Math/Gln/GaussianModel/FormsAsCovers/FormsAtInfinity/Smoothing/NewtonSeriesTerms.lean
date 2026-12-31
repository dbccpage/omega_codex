import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.SmoothedCoefficients
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.SmoothingOperator

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Matrix Asymptotics MeasureTheory

attribute [-simp] Complex.coe_smul

variable {n k K : ℕ} {ι κ : Type} {u t : ℝ} {c d j : ℤ} {x : Point n}

lemma Fil.mollify_le {A : FormOperator (k + 2)} (f : Fil d A) (o : 0 ≤ t) (h : t < u) {V : κ → Forms (k + 2)} (m : V ∈ tame (xi t) κ) (H φ) :
    (fun a : κ × Datum k H => mollify φ a.2.R (A (V a.1)) a.2.x ∅) =O[⊤] fun a => a.2.R ^ (-d) * a.2.unit u := by
  have le {i j : ℤ} (h : i ≤ j) : (fun a : κ × Datum k H => a.2.R ^ i * a.2.unit u) =O[⊤] fun a => a.2.R ^ j * a.2.unit u :=
    .mul (.of_norm_le fun a => (Real.norm_of_nonneg (zpow_pos a.2.R_pos _).le).trans_le (zpow_le_zpow_right₀ a.2.radius h)) (isBigO_refl ..)
  induction f generalizing φ with
  | base l b =>
    refine .trans (isBigO_top.2 ((Tail.mollify_le o h (tame_op m b) φ H).imp fun C p a => ?_)) (le (i := 0) (by omega))
    rw [zpow_zero, one_mul, Datum.unit, Real.norm_of_nonneg (by have := a.2.R_pos; positivity)]
    exact p a.1 _ _ _ a.2.one a.2.radius a.2.near a.2.nat
  | @raise w l _ _ A r _ _ p =>
    cases r with
    | flat e v =>
      refine .trans (((IsBigO.of_bound' (f := fun a : κ × Datum k H => -(a.2.R : ℂ)⁻¹) (g := fun a => a.2.R⁻¹) (by simp)).mul (p (φ.der e v))).congr
        (fun a => ?_) fun a => by rw [zpow_add₀ a.2.R_pos.ne', zpow_neg_one, mul_assoc]) (le (i := -1 + -l) (by omega))
      rw [← neg_eq_iff_eq_neg.2 (mollify_mul_flatDeriv ..)]; simp [a.2.R_pos.ne']
    | cov e _ =>
      refine (isBigO_zero ..).congr_left fun a => ?_
      rw [mollify_apply _ _ _ a.2.nat.mem]
      refine .trans ?_ ((ContinuousLinearMap.proj (R := ℂ) ∅).integral_comp_comm (φ.integrable (contDiff_along _ _ a.2.nat.mem).continuous))
      simp [wedgeOp_apply, ExteriorFockSpace.wedge_apply]
  | zero => exact (isBigO_zero ..).congr_left (by simp)
  | add _ _ p q => exact ((p φ).add (q φ)).congr_left (by simp)

theorem Soft.sharp {T} (s : Soft c T) (o : 0 ≤ t) (h : t < u) {V : κ → Forms (k + 2)} (m : V ∈ tame (xi t) κ) : Sharp u c fun R i => T R (V i) := by
  intro d B b H
  suffices ∀ S, Soft (c + d) S → (fun a : κ × Datum k H => S a.2.R (V a.1) a.2.x ∅) =O[⊤] fun a => a.2.R ^ (c + d) * a.2.unit u from
    this _ (b.mild.left s)
  intro S s
  induction s with
  | mono j φ b =>
    exact ((IsBigO.of_bound' (f := fun a : κ × Datum k H => (a.2.R : ℂ) ^ j) (g := fun a => a.2.R ^ (j : ℤ)) (by simp)).mul
      ((b.fil (.base le_rfl (one_mem _))).mollify_le o h m H φ)).congr_right fun a => by rw [← mul_assoc, ← zpow_add₀ a.2.R_pos.ne']; congr 2; ring
  | zero => exact isBigO_zero ..
  | add _ _ a b => exact a.add b

lemma degree_wd {W : Forms n} (g : IsDegree K W) (e X) : IsDegree K (wd e X W) := fun x s h => by
  by_cases m : x ∈ dom n; swap
  · rw [Forms.apply_of_notMem _ m]; rfl
  rw [wd_apply m]
  exact (wirtinger_clm_comp (.proj (R := ℂ) (φ := fun _ => ℂ) s) (W.smooth.diff m) e (X x)).symm.trans (by simp only [ContinuousLinearMap.proj_apply, fun y => g y s h, wirtingerDeriv_const])

lemma degree_rot {W : Forms n} (g : IsDegree K W) (e E) : IsDegree K (cliff (rot e E) W) := isDegree_iff.2 fun x m => by
  have a : scaleF double.factor (W (rescale double.c double.d x)) = _ := isDegree_iff.1 g x m
  have two (a : Idx n) : double.factor a = 2 := by rcases a with (_ | _) | (_ | _) <;> simp [double, Scaling.factor, Scaling.on]
  have (a b : Idx n) (w : ExteriorFockSpace (Idx n)) : scaleF double.factor (wedge a (contract b w)) = wedge a (contract b (scaleF double.factor w)) := by
    simp [scaleF_wedge, contract_scaleF, two]
  simp [rot, this, a, smul_sum, smul_comm ((2 : ℂ) ^ K)]

lemma rot_contract (e e') (E : Mat n) (w) (h : Flat n) :
    rot e E (clAt false e' w h) = clAt false e' (rot e E w) h + clAt false e' w (hol (e != e') • Sum.elim (-(E *ᵥ h ∘ .inl)) 0) := by
  have (b : Period n) : rot e E (contract (idx e' b) w) = contract (idx e' b) (rot e E w) +
      ∑ i, ∑ j, if idx e' b = idx e (.inl j) then -(tw e (E i j) • contract (idx e (.inl i)) w) else 0 := by
    simp only [rot, _root_.sum_apply, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [_root_.smul_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_smul]
    rw [eq_sub_of_add_eq (ExteriorFockSpace.contract_wedge _ _ _), ExteriorFockSpace.contract_contract _ (idx e' b)]; split_ifs <;> simp only [map_neg] <;> module
  simp only [clAt, cl, Bool.false_eq_true, ite_false, map_sum, map_smul, this, smul_add, sum_add_distrib, add_right_inj]
  cases e <;> cases e' <;> simp [hol, mulVec, dotProduct, sum_smul, smul_sum, smul_smul] <;> rw [sum_comm] <;> simp only [mul_comm]

variable [Small ι]

lemma lie_cliff (e o e' : Bool) (ξ : Point n) (c : Flat n) :
    IsNat 1 0 fun i : ι => lie e (lam i) ξ * clOp o e' (periodCoef o (lam i) c) - clOp o e' (periodCoef o (lam i) c) * lie e (lam i) ξ := by
  let s (z : Pt ι n) := hol (e != e') • if o then -(((c ∘ .inl) ⬝ᵥ nat z (pS z)) • ξ.2.1) else (ξ.2.1 ⬝ᵥ c ∘ .inl) • nat z (pS z)
  have y : IsVectorSymbol s := .smul (.const _) (by cases o; exacts [IsVectorSymbol.smul (.const _) nat_p, (IsVectorSymbol.smul ((IsVectorSymbol.const _).dot nat_p) (.const _)).neg])
  refine linear_nat.span (span_flat (S := .range fun c (z : Pt ι n) => per o (lam z.1) z.2.1 c) y (.const 0) _ fun c => .mem ⟨c, rfl⟩) e'
    (fun W x => clAt o e' (W x)) (fun _ _ => clAt_add _ _ _) (fun _ _ => clAt_smul _ _ _)
    (fun _ ⟨c, k⟩ => ⟨_, .basic (.cliff o e' c), fun _ _ _ _ => k ▸ clOp_apply ..⟩) fun i W x m => ?_
  have key : per o (lam i) x (Sum.elim (s (i, x, 0)) 0) = (fun b => (periodCoef o (lam i) c b).der (e != e') (tameVectorField (lam i) ξ) x) +
      hol (e != e') • Sum.elim (if o then (per o (lam i) x c ∘ .inl) ᵥ* gm ξ else -(gm ξ *ᵥ per o (lam i) x c ∘ .inl)) 0 := by
    ext (b | b); swap
    · have : (periodCoef o (lam i) c (.inr b)).der (e != e') (tameVectorField (lam i) ξ) x = 0 := wirtingerDeriv_const (per o (lam i) x c (.inr b)) _ _
      simp [this, per]
    let U := gm (tameAt (lam i) x ξ)
    have d (k : Fin n) : HasDerivAt (fun t : ℂ => mat o (x + t • tameAt (lam i) x ξ) b k) ((if o then -((gm x)⁻¹ * (U * (gm x)⁻¹))ᵀ else U) b k) 0 := by
      cases o; exacts [(hasDerivAt_mul_const _).const_add _, line_inv m _ k b]
    have d := wirtinger_of_hasDerivAt_line (u := tameAt (lam i) x ξ) (c := _ * ((if o then -((gm x)⁻¹ * (U * (gm x)⁻¹))ᵀ else U) *ᵥ c ∘ .inl) b)
      ((periodCoef o (lam i) c (.inl b)).smooth.diff m)
      ((HasDerivAt.fun_sum (u := univ) fun k _ => (d k).mul_const (c (.inl k))).const_mul (if o then (lam i : ℂ) else (lam i : ℂ)⁻¹)) (e != e')
    simp only [Pi.add_apply, Coef.der_apply, tameVectorField_apply, d, hol_smul]
    cases o <;> simp [per_true, per_false, s, U, pS, gm_nat (z := (i, x, 0)) m, mulVec_smul, add_mulVec, smul_mulVec, outer_mulVec]
    · ring
    simp only [neg_mulVec, ← transpose_mul, mulVec_transpose, ← mulVec_mulVec, add_mulVec, smul_mulVec, outer_mulVec, mulVec_add, mulVec_smul]
    simp [nat, neg_vecMul, smul_vecMul, add_vecMul, Matrix.mul_assoc, gm_inv m, dotProduct_mulVec, dotProduct_comm x.2.1]; ring
  have := congr($(wd_clOp e o e' (tameVectorField (lam i) ξ) (periodCoef o (lam i) c)) W x)
  simp only [lie, mul_add, add_mul, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, Forms.sub_apply,
    Forms.add_apply, cliff_apply, clOp_apply, key, clAt_add] at this ⊢
  rw [← this]; cases o <;> simp [rot_wedge, rot_contract] <;> abel

inductive Hull (S : Set (ι → Forms n)) : (ι → Forms n) → Prop
  | mem {W : ι → Forms n} : W ∈ S → Hull S W
  | zero : Hull S 0
  | add {W V : ι → Forms n} : Hull S W → Hull S V → Hull S (W + V)
  | op {W : ι → Forms n} {B : ι → FormOperator n} : Basic 1 0 B → Hull S W → Hull S fun i => B i (W i)

lemma Basic.cases_zero {B : ι → FormOperator n} (b : Basic 1 j B) (z : j = 0) :
    (∃ h : ι → Coef n, IsTranslationIndependentSymbol (fun i => h i) ∧ B = fun i => mul (h i)) ∨ ∃ o e c, B = fun i => clOp o e (periodCoef o (lam i) c) := by
  rcases b with ⟨h, s⟩ | ⟨o, e, c⟩ | _; exacts [.inl ⟨h, s, rfl⟩, .inr ⟨o, e, c, rfl⟩, by omega]

variable {S T : Set (ι → Forms n)} {W : ι → Forms n}

lemma IsNat.hull {B : ι → FormOperator n} (b : IsNat 1 j B) : j ≤ 0 ∧ (j = 0 → ∀ W, Hull S W → Hull S fun i => B i (W i)) ∨ B = 0 := by
  induction b with
  | basic b => exact .inl ⟨by cases b <;> omega, fun z _ => .op (z ▸ b)⟩
  | zero => exact .inr rfl
  | add _ _ p q =>
    rcases p with p | rfl; swap; rwa [zero_add]
    rcases q with q | rfl; exacts [.inl ⟨p.1, fun z W h => (p.2 z W h).add (q.2 z W h)⟩, .inl (by rwa [add_zero])]
  | mul _ _ _ p q =>
    rcases p with p | rfl; swap; simp
    rcases q with q | rfl; exacts [.inl ⟨by omega, fun z W h => p.2 (by omega) _ (q.2 (by omega) W h)⟩, by simp]

lemma linear_hull : Linear fun B : ι → FormOperator n => Hull S fun i => B i (W i) := ⟨.zero, .add, fun h s => .op (.sym h s)⟩

lemma Hull.derive (h : Hull S W) (A : ι → FormOperator n) (c : ∀ B, Basic 1 0 B → IsNat 1 0 (A * B - B * A))
    (s : ∀ W ∈ S, Hull T W ∧ Hull T fun i => A i (W i)) : Hull T W ∧ Hull T fun i => A i (W i) := by
  induction h with
  | mem m => exact s _ m
  | zero => exact ⟨.zero, by simp; exact .zero⟩
  | add _ _ p q => exact ⟨p.1.add q.1, by simp; exact p.2.add q.2⟩
  | @op W B b _ p =>
    have : Hull T fun i => (A * B - B * A) i (W i) := (c B b).hull.elim (·.2 rfl _ p.1) fun z => z ▸ .zero
    exact ⟨.op b p.1, by convert this.add (.op b p.2) using 1; ext1; simp⟩

lemma Hull.bdd (h : Hull S W) (s : ∀ W ∈ S, ∀ L, Bdd fun z : Pt ι n => pw j z.1 * word (lam z.1) z.2.1 L (W z.1 z.2.1)) (L) :
    Bdd fun z : Pt ι n => pw j z.1 * word (lam z.1) z.2.1 L (W z.1 z.2.1) := by
  induction h generalizing L with
  | mem m => exact s _ m L
  | zero => exact (Sym.const 0).bdd.congr (by simp)
  | add _ _ p q => exact ((p L).add (q L)).congr (by simp [mul_add])
  | @op W _ b _ p =>
    rcases b.cases_zero rfl with ⟨h, y, rfl⟩ | ⟨_ | _, e, c, rfl⟩
    · exact (y.bdd.mul (p L)).congr (by simp [mul_left_comm])
    · exact (p ((e, c) :: L)).congr fun _ _ => by rw [clOp_apply]; rfl
    suffices ∀ F : Pt ι n → ExteriorFockSpace (Idx n), (∀ L, Bdd fun z : Pt ι n => pw j z.1 * word (lam z.1) z.2.1 L (F z)) →
        Bdd fun z : Pt ι n => pw j z.1 * word (lam z.1) z.2.1 L (clL true e (per true (lam z.1) z.2.1 c) (F z)) from
      (this _ p).congr fun _ _ => by rw [clOp_apply]; rfl
    intro F f
    induction L generalizing F with
    | nil => exact (Sym.const 0).bdd.congr (by simp [word, clL_apply, clAt, cl, ExteriorFockSpace.wedge_apply])
    | cons q L h =>
      refine (((Sym.const (if q.1 = e then tw q.1 (c ⬝ᵥ q.2) else 0)).bdd.mul (f L)).add
        ((Sym.const (-1)).bdd.mul (h _ fun L => f (q :: L)))).congr fun z m => ?_
      have : per false (lam z.1) z.2.1 q.2 ⬝ᵥ per true (lam z.1) z.2.1 c = c ⬝ᵥ q.2 := by
        rw [dotProduct_comm]; simp [per_true, per_false, dotProduct_mulVec, smul_vecMul, inv_gm m]; simp [dotProduct]
      rw [word_cons, eq_sub_of_add_eq (clL_anticomm ..), this, map_sub, map_smul]; simp only [true_and, smul_eq_mul]; ring_nf

theorem Sharp.cls {X : ℝ → κ → Forms (k + 2)} (s : Sharp u c X) (g : ∀ R i, IsDegree K (X R i)) (R : ι → ℝ) (f : ι → κ) (N : ℕ) (G : ℝ)
    (one : ∀ i, 1 ≤ R i) (near : ∀ i, lam i ^ 2 ≤ G * R i) (small : ∀ i, Small.eps i ^ N * R i ≤ 1) (cost : ℕ := 1) :
    (fun i => (((R i * lam i) ^ (2 * (k + 1)) / (R i ^ u * R i ^ c * R i ^ K) : ℝ) : ℂ) • X (R i) (f i)) ∈ cls (N + N) cost 0 := by
  have r (i : ι) := one_pos.trans_le (one i)
  let amp (c : ℤ) (i : ι) : ℂ := ((R i * lam i) ^ (2 * (k + 1)) / (R i ^ u * R i ^ c * R i ^ K) : ℝ)
  let S (j : ℤ) : Set (ι → Forms (k + 2)) := {W | ∃ (c : ℤ) (X : ℝ → κ → Forms (k + 2)), Sharp u c X ∧ (∀ R i, IsDegree K (X R i)) ∧
    W = fun i => (pw j i * amp c i) • X (R i) (f i)}
  have scale {j W} (h : Hull (S j) W) {a : ι → ℂ} (y : Sym fun z : Pt ι (k + 2) => a z.1) : Hull (S j) fun i => a i • W i :=
    .op (.sym (fun i => algebraMap ℂ _ (a i)) y) h
  have move {j W} (m : W ∈ S j) (l : ℤ) : (fun i => pw l i • W i) ∈ S (j + l) := by
    obtain ⟨c, X, s, g, rfl⟩ := m; exact ⟨c, X, s, g, funext fun i => by rw [scalePow_add]; module⟩
  have low {j W} (m : W ∈ S j) (l : ℕ) : Hull (S (j + -l)) W := by
    simpa [scalePow_neg, pw_ne_zero₂] using scale (.mem (move m (-l))) (symbol_scalePow (j := l) (by omega))
  have op {j W} (m : W ∈ S j) {d B} (b : Deg d B) (q : ∀ W, IsDegree K W → IsDegree K (B W)) : Hull (S j) fun i => ((R i : ℂ) ^ d)⁻¹ • B (W i) := by
    obtain ⟨c, X, s, g, rfl⟩ := m
    refine .mem ⟨_, _, s.op b le_rfl, fun _ _ => q _ (g _ _), funext fun i => ?_⟩
    simp only [map_smul, amp, zpow_add₀ (r i).ne', smul_smul]; congr 1; push_cast; ring
  have fld {j W} (m : W ∈ S j) {Y : ι → SmoothVectorField (k + 2)} (y : Span {F | ∃ d G, ActsWithDegree derives d G ∧ F = fun z : Pt ι (k + 2) => ((R z.1 : ℂ) ^ d)⁻¹ • G z.2.1}
      fun z => Y z.1 z.2.1) (e) : Hull (S j) fun i => wd e (Y i) (W i) := by
    refine linear_hull.span (B := fun i => wd e (Y i)) y e (fun W => wirtingerDeriv e W) (fun _ _ => wirtinger_add_right e) (fun _ _ => wirtinger_smul_right e) ?_
      fun _ _ _ h => wd_apply h ..
    rintro _ ⟨d, G, g, rfl⟩; obtain ⟨B, b, q⟩ := g e
    refine ⟨fun i => ((R i : ℂ) ^ d)⁻¹ • B, op m b fun W g x s h => ?_, fun i W x m => by simp [wirtinger_smul_right, q W x m, derives]⟩
    by_cases m : x ∈ dom (k + 2)
    · rw [q W x m, ← degree_wd g e (constV (G x)) x s h, wd_apply m]; rfl
    · rw [Forms.apply_of_notMem _ m]; rfl
  have ratio : Sym fun z : Pt ι (k + 2) => (lam z.1 : ℂ) ^ 2 / R z.1 :=
    .index (fun i => (lam i : ℂ) ^ 2 / R i) G fun i => by simpa [abs_of_pos (r i), div_le_iff₀ (r i)] using near i
  have ne (i : ι) : (R i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (r i).ne'
  have sym {h : ι → Coef (k + 2)} (s : IsTranslationIndependentSymbol fun i => h i) (e) (Y : ι → SmoothVectorField (k + 2)) (η ξ) (y : ∀ i x, Y i x = tameAt (lam i) x η + natAt (lam i) x ξ) :
      IsNat 1 0 fun i => mul ((h i).der e (Y i)) :=
    .basic (.sym _ ((s.der e (η, ξ, 0)).congr fun z m => by simp [der_plain s.smooth m, Coef.der_apply, field, y]))
  refine cls_coind (fun j => Hull (S j)) ?_ (fun j W h => h.bdd ?_ []) (.mem ⟨c, X, s, g, by simp only [scalePow_zero, one_mul]; rfl⟩)
  · rintro j W l B h ((⟨c, s⟩ | ⟨o, e, c⟩ | ⟨e, ξ⟩) | ⟨e, ξ⟩)
    · rw [add_zero]; exact .op (.sym c s) h
    · rw [add_zero]; exact .op (.cliff o e c) h
    · refine (h.derive _ (fun B b => ?_) fun W m => ⟨low m (N + N), ?_⟩).2
      · rcases b.cases_zero rfl with ⟨h, y, rfl⟩ | ⟨o, e', c, rfl⟩
        · simpa [Pi.mul_def, Pi.sub_def, wd_mul] using sym y e (fun i => naturalVectorField (lam i) ξ) 0 ξ (by simp)
        obtain ⟨c', q⟩ := der_per o (e != e') c ξ
        convert IsNat.basic (ι := ι) (a := 1) (.cliff o e' c') with i
        exact (wd_clOp ..).trans (FormOperator.ext fun W x m => by simp only [clOp_apply]; exact congrArg _ (funext (q _ x m)))
      push_cast
      have y := ratio.mul ((Sym.index (n := k + 2) (fun i => pw N i * R i) 1 fun i => by
        simpa [pw, abs_of_pos (r i), abs_of_pos (Small.pos i)] using small i).pow 2)
      convert fld (move m (-(N + N))) (Y := fun i => naturalVectorField (lam i) (pw (N + N) i • ξ))
        ((((IsPointSymbol.mk ((sym_g.mul (.const (gm ξ))).mul sym_i) ((sym_g.mulVec (.const ξ.2.1)).smul (sym_k.pow 2)) ((IsVectorSymbol.const ξ.2.2).vecMul sym_i)).span
          (fun z => ((R z.1 : ℂ) ^ (1 : ℤ))⁻¹ • frameL z.2.1) fun η => .mem (by exact ⟨1, _, SmoothAwayFromZero.actsWithDegree_derives_one fun _ _ => contDiffAt_const (c := η), rfl⟩)).smul y).congr
          fun z m => ?_) e using 2 with i
      · exact Forms.ext fun x m => by simp only [map_smul, Forms.smul_apply, wd_apply m, naturalVectorField_apply, wirtinger_smul_right, tw_scalePow, scalePow_neg, inv_smul_smul₀ (pw_ne_zero₂ _ i)]
      have (η : Point (k + 2)) : frameL z.2.1 η = frameAt z.2.1 η := rfl
      apply point_ext₂ <;> simp [this, gS, iS, kS, Matrix.mul_assoc, inv_gm m, smul_mulVec, vecMul_smul, smul_vecMul, scalePow_add] <;> match_scalars <;>
        field_simp [lam_ne z.1, ne z.1]
    refine (((h.derive (T := S j) (fun i => lie e (lam i) ξ) (fun B b => ?_) fun W m => ⟨.mem m, ?_⟩).2).derive 0 (fun _ _ => by simpa using IsNat.zero)
      fun W m => ⟨low m cost, .zero⟩).1
    · rcases b.cases_zero rfl with ⟨h, y, rfl⟩ | ⟨o, e', c, rfl⟩; swap
      · exact lie_cliff ..
      simpa [Pi.mul_def, Pi.sub_def, wd_mul, lie, add_mul, mul_add, cliff_mul_comm] using sym y e (fun i => tameVectorField (lam i) ξ) ξ 0 (by simp)
    have p : SmoothAwayFromZero fun p => mk (gm ξ) (gm ξ *ᵥ p) 0 := fun _ _ => by simp only [mk]; unfold mulVec dotProduct; fun_prop
    have y (w : Fin (k + 2) → ℂ) (b : Option (Fin (k + 2))) :
        Sym fun z : Pt ι (k + 2) => (((lam z.1 : ℂ) • w ᵥ* (gm z.2.1)⁻¹) ⬝ᵥ uV b z.2.1.2.1) * (R z.1 : ℂ) ^ (-wt b) := by
      rcases b with _ | b
      · exact ((IsVectorSymbol.const w).dot nat_p).congr fun _ _ => by simp [uV, wt, nat, pS, dotProduct_mulVec]
      · exact (ratio.mul ((IsVectorSymbol.const w).vecMul sym_i b)).congr fun z _ => by simp [uV, wt, iS, vecMul_smul]; field_simp [lam_ne z.1]
    convert (op m (p.deg_zero (gm ξ) e fun _ _ => ⟨0, 0, by simp⟩) fun W g x s h => by
      simp only [LinearMap.add_apply, Forms.add_apply, Pi.add_apply, degree_wd g e _ x s h, degree_rot g e _ x s h, add_zero]).add
      (fld m (Y := fun i => tameVectorField (lam i) (mk 0 ξ.2.1 ξ.2.2)) ((Span.sum univ fun b =>
        (Span.smul (y ξ.2.1 b) (.mem (by exact ⟨-wt b, _, (actsWithDegree_derives_vecMulVec none b).congr (fun _ _ => rfl) (by simp [wt]), rfl⟩))).add
        (.smul (y ξ.2.2 b) (.mem (by exact ⟨-wt b, _, actsWithDegree_derives_wV_vecMul b, rfl⟩)))).congr fun z m => ?_) e) using 1
    · refine funext fun i => Forms.ext fun x m => ?_
      have : tameAt (lam i) x ξ = p.invariantVectorField x + tameAt (lam i) x (mk 0 ξ.2.1 ξ.2.2) := by apply point_ext₂ <;> simp [SmoothAwayFromZero.vect_apply_eq_frameAt]
      simp [lie, wd_apply m, this, wirtinger_add_right]; abel
    simp only [mul_smul, smul_inv_smul₀ (zpow_ne_zero _ (ne z.1))]
    apply point_ext₂ <;> simp [Prod.fst_sum, Prod.snd_sum, sum_outer, -Fintype.sum_option, -smul_dotProduct]
    · simp [smul_vecMul, inv_gm m, uV]
    · simp only [← smul_vecMul _ (wV _ _), ← sum_vecMul, sum_w]; simp [smul_vecMul, inv_gm m]
  rintro _ ⟨c, X, s, g, rfl⟩ L H
  refine (isBigO_top.1 (s.word g L (max H G))).imp fun C p ⟨i, x, v⟩ w => ?_
  obtain ⟨b, a⟩ := exists_adapted w.1.mem
  have := r i; have := lam_pos i
  have p := p (f i, ⟨lam i, R i, x, v, b, w.1.mono le_sup_left, a, le_sup_of_le_left w.2, Scale.one_le i, one i, (near i).trans (by gcongr; exact le_sup_right)⟩)
  simp only [Forms.smul_apply, map_smul, smul_eq_mul, scalePow_neg, mul_assoc (pw j i), inv_mul_cancel_left₀ (pw_ne_zero₂ j i), amp, norm_mul, Complex.norm_real]
  rw [← inv_div, norm_inv]; exact (inv_mul_le_iff₀' (norm_pos_iff.2 (by positivity))).2 p

def naturalDerivativeProd (l : ℝ) (D : List (Bool × Point n)) : FormOperator n := (D.map fun q => wd q.1 (naturalVectorField l q.2)).prod

lemma cls_word {a b : ℤ} (w : W ∈ cls a b j) (D : List (Bool × Point n)) (L) (h : d ≤ j - a * D.length) :
    Bdd fun z : Pt ι n => pw (-d) z.1 * word (lam z.1) z.2.1 L (naturalDerivativeProd (lam z.1) D (W z.1) z.2.1) := by
  have m : (fun i => naturalDerivativeProd (lam i) D (W i)) ∈ cls a b (j - a * D.length) := by
    clear h
    induction D with
    | nil => exact cls_mono w (by simp)
    | cons q D h => exact cls_mono ((Gen.basic (.rough q.1 q.2)).cls h) (by push_cast [List.length_cons]; linarith)
  suffices ∀ V ∈ cls a b d, Bdd fun z : Pt ι n => pw (-d) z.1 * word (lam z.1) z.2.1 L (V z.1 z.2.1) from this _ (cls_mono m h)
  intro V v
  induction L generalizing V with
  | nil => exact cls_bdd v
  | cons q L h => exact (h _ (cls_mono ((Gen.basic (.cliff false q.1 q.2)).cls v))).congr fun _ _ => by rw [clOp_apply]; rfl

end FormsAsCovers.Infinity.Tail
