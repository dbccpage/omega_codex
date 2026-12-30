import Gln.GaussianModel.Arakelov.Digits.IdealPowers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Digit
open Finset Filter RamanujanBound RamanujanBound.Variety MvPolynomial Standard
open GaussianVarieties.Jets (evalFst evalSnd evalFst_mul evalSnd_mul box_deg_induction box_induction)
variable {k I : Type} [CommRing k] {d : ℕ} {X Y : Variety k} {u : I → ℕ}

instance [a : IsFlatProjectiveOverPID X] [b : IsFlatProjectiveOverPID Y] : IsFlatProjectiveOverPID (X.prod Y) :=
  have := a.domain; have := a.principal; have := a.projective; have := b.projective; have := a.flat; have := b.flat
  have : Module.IsTorsionFree k (X.prod Y).A := inferInstanceAs (Module.IsTorsionFree k (TensorProduct k X.A Y.A))
  ⟨a.ground⟩

theorem deg_eq_map {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι} (φ : X.G ≃+ (ι → ℤ)) {y : σ → X.A} (onto : Function.Surjective (aeval (R := k) y))
    (h : ∀ j, ∃ g, y j ∈ X.deg g ∧ φ g = Pi.single (b j) 1) (g) : X.deg g = ((spaces k b).deg (φ g)).map (aeval y).toLinearMap := by
  have mem {g p} := aeval_mem (b := b) (g := g) (p := p) (y := y) φ.symm.toAddMonoidHom fun j => have ⟨_, m, e⟩ := h j; by simpa [← e]
  refine le_antisymm (onto.forall.2 fun p m => ?_) fun _ ⟨p, h, e⟩ => e ▸ φ.symm_apply_apply g ▸ mem h
  exact ⟨_, (spaces k b).O.proj_mem (φ g) p, ((spaces k b).O.proj_comm X.O (aeval y) φ.symm.injective (fun _ _ => mem) ..).symm.trans (X.O.proj_of_mem (by rwa [φ.symm_apply_apply]))⟩

instance Standard.prod [e : Standard X] [e' : Standard Y] : Standard (X.prod Y) :=
  let φ : X.G × Y.G ≃+ (e.ι ⊕ e'.ι → ℤ) := (e.degree.prodCongr e'.degree).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℤ ℤ).symm.toAddEquiv
  have eq (g) : φ g = Sum.elim (e.degree g.1) (e'.degree g.2) := rfl
  let y := Sum.elim ((X.fst Y).alg.comp e.reduce ∘ .X) ((X.snd Y).alg.comp e'.reduce ∘ .X)
  { block := Sum.map e.block e'.block, degree := φ, reduce := aeval y
    deg_eq := by
      refine deg_eq_map (X := X.prod Y) φ (box_induction (onto.forall.2 fun a => onto.forall.2 fun b => ⟨rename .inr b * rename .inl a, ?_⟩)
        fun _ _ => (aeval y).range.add_mem) ?_
      swap
      · rw [map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, ← aeval_unique, ← aeval_unique]; rfl
      rintro (j | j)
      · exact ⟨_, (X.fst Y).map_mem (reduce_mem (isWeightedHomogeneous_X k _ j)), show φ (_, 0) = _ by ext (a | a) <;> simp [eq, Pi.single_apply]⟩
      · exact ⟨_, (X.snd Y).map_mem (reduce_mem (isWeightedHomogeneous_X k _ j)), show φ (0, _) = _ by ext (a | a) <;> simp [eq, Pi.single_apply]⟩
    irr_eq := by
      change X.irr.map (X.fst Y).ring * Y.irr.map (X.snd Y).ring = Ideal.map (R := MvPolynomial _ k) _ (∏ a, .span _)
      rw [e.irr_eq, e'.irr_eq]
      change (Ideal.map (R := MvPolynomial _ k) _ (∏ a, .span _)).map _ * (Ideal.map (R := MvPolynomial _ k) _ (∏ a, .span _)).map _ = _
      simp only [← Ideal.mapHom_apply, map_prod]
      simp only [Ideal.mapHom_apply, Ideal.map_span, Fintype.prod_sum_type]
      congr! 3 <;> ext <;> simp [y, -fst_ring, -snd_ring] }

@[simp] theorem degree_left [e : Standard X] [Standard Y] (g : X.G × Y.G) (a) : Standard.degree (X := X.prod Y) g (.inl a) = e.degree g.1 a := rfl
@[simp] theorem degree_right [Standard X] [e : Standard Y] (g : X.G × Y.G) (a) : Standard.degree (X := X.prod Y) g (.inr a) = e.degree g.2 a := rfl

def left : X.A →ₐ[k] (X.prod X).A := (X.fst X).alg
def right : X.A →ₐ[k] (X.prod X).A := (X.snd X).alg
def turn : (X.prod X).A →ₐ[k] (X.prod X).A := (flip X X).alg

variable {g g' : X.G} {a : X.A} {f : (X.prod X).A} (φ : X.A →ₗ[k] k)

theorem left_deg (m : a ∈ X.deg g) : left a ∈ (X.prod X).deg (g, 0) := (X.fst X).map_mem m
theorem right_deg (m : a ∈ X.deg g) : right a ∈ (X.prod X).deg (0, g) := (X.snd X).map_mem m
theorem turn_deg (m : f ∈ (X.prod X).deg (g, g')) : turn f ∈ (X.prod X).deg (g', g) := by convert! (flip X X).map_mem m; exact .symm (Prod.ext (zero_add _) (add_zero _))

theorem mul_deg {f'} {a b a' b' : X.G} (m : f ∈ (X.prod X).deg (a, b)) (n : f' ∈ (X.prod X).deg (a', b')) (p : a + a' = g := by module) (q : b + b' = g' := by module) :
    f * f' ∈ (X.prod X).deg (g, g') := (X.prod X).mul_mem m n (Prod.ext p q)

@[elab_as_elim] theorem pair_induction {C : (X.prod X).A → Prop} (mul : ∀ a b, C (left a * right b)) (add : ∀ r s, C r → C s → C (r + s)) (r) : C r :=
  box_induction (fun a b => mul_comm (left a) _ ▸ mul a b) add r

@[elab_as_elim] theorem pair_deg_induction {C : (X.prod X).A → Prop} (h : f ∈ (X.prod X).deg (g, g')) (mul : ∀ a ∈ X.deg g, ∀ b ∈ X.deg g', C (left a * right b))
    (add : ∀ r s, C r → C s → C (r + s)) : C f := box_deg_induction h (fun a p b q => mul_comm (left a) _ ▸ mul a p b q) add

@[simp] theorem turn_left : turn (left a) = right a := GaussianVarieties.Jets.pair_fst ..
@[simp] theorem turn_right : turn (right a) = left a := GaussianVarieties.Jets.pair_snd ..
@[simp] theorem turn_turn : turn (turn f) = f := by induction f using pair_induction <;> simp [*]
@[simp] theorem eval_right : evalFst φ (f * right a) = evalFst φ f * a := by rw [mul_comm, mul_comm _ a]; exact GaussianVarieties.Jets.evalFst_snd ..
@[simp] theorem eval_left : evalFst φ (left a) = algebraMap k _ (φ a) := by simpa [Algebra.smul_def, -fst_ring, -snd_ring] using! evalFst_mul (Y := X) φ a 1
theorem eval_turn (ψ : X.A →ₗ[k] k) : ψ (evalFst φ (turn f)) = φ (evalFst ψ f) := by
  induction f using pair_induction <;> simp [*, mul_comm (right _), ← Algebra.smul_def]; exact mul_comm ..

theorem minor_mem {b} (p : a ∈ X.deg g) (q : b ∈ X.deg g) : left a * right b - left b * right a ∈ diagonal X := Ideal.subset_span ⟨g, a, p, b, q, rfl⟩

theorem diagonal_le {J : Ideal (X.prod X).A} (h : ∀ g, ∀ a ∈ X.deg g, ∀ b ∈ X.deg g, left a * right b - left b * right a ∈ J) : diagonal X ≤ J :=
  Ideal.span_le.2 fun _ ⟨g, a, p, b, q, e⟩ => e ▸ h g a p b q

instance : (X.prod X).Homog (diagonal X) := by
  refine homog_span (X := X.prod X) ?_
  rintro _ ⟨g, _, p, _, q, rfl⟩
  exact ⟨(g, g), sub_mem (mul_deg (left_deg p) (right_deg q)) (mul_deg (left_deg q) (right_deg p))⟩

@[simp] theorem turn_mem {t : ℕ} : turn f ∈ diagonal X ^ t ↔ f ∈ diagonal X ^ t :=
  have le : diagonal X ^ t ≤ (diagonal X ^ t).comap turn :=
    (Ideal.pow_right_mono (diagonal_le fun _ _ p _ q => by simpa [mul_comm] using minor_mem q p) t).trans (Ideal.le_comap_pow ..)
  ⟨fun h => turn_turn (f := f) ▸ le h, (le ·)⟩

namespace Frame
variable (F : Frame X d)

def coords (g) (f : (X.prod X).A) (p : F.V g) : X.A := evalFst (F.cov g p) f

theorem gather_eq (v : F.V g → X.A) : F.gather v = ∑ p, left (F.vec g p) * right (v p) := rfl

theorem coords_deg {e} (m : f ∈ (X.prod X).deg (e, g')) (p) : F.coords g f p ∈ X.deg g' := GaussianVarieties.Jets.evalFst_mem _ m

theorem gather_deg {v : F.V g → X.A} (m : ∀ p, v p ∈ X.deg g') : F.gather v ∈ (X.prod X).deg (g, g') :=
  sum_mem fun p _ => mul_deg (left_deg (F.vec_mem g p)) (right_deg (m p))

theorem gather_coords (m : f ∈ (X.prod X).deg (g, g')) : F.gather (F.coords g f) = f := by
  simp only [gather_eq, coords]
  refine pair_deg_induction m (fun a m b _ => ?_) fun _ _ a b => by simp only [map_add, mul_add, sum_add_distrib, a, b]
  conv_rhs => rw [← F.sum m]
  simp [sum_mul, ← Algebra.smul_def]

theorem coords_digits {g : I → X.G} {f} (p : ∀ i, F.V (g i)) (s : ShortDeg u g) (h : Digits u f) : Digits u fun i => F.coords _ (f i) (p i) := by
  obtain ⟨V, x, y, few, hx, hy, e⟩ := h.tensor (k := k) (A := X.A) (B := X.A)
  exact (Digits.univ_sum (f := fun i v => F.cov _ (p i) (x i v) • y i v)
    ((F.cov_digits (fun i : Σ i, V i => p i.1) (s.comp _) (digits₁_iff.1 hx)).smul (digits₁_iff.1 hy)) few).congr fun i => by rw [coords, e, map_sum]; rfl

theorem cardHasFewDigits_of_shortDeg {g : I → X.G} (s : ShortDeg u g) : CardHasFewDigits u (F.V <| g ·) := have ⟨C, l⟩ := F.card_le s; ⟨((HasFewDigits.const C).mul (Short.succ.hasFewDigits_of_short.pow d)).mono l⟩

theorem gather_digits {g : I → X.G} {v : ∀ i, F.V (g i) → X.A} (s : ShortDeg u g) (h : Digits₁ u v) : Digits u fun i => F.gather (v i) :=
  .univ_sum (((F.vec_digits _ (s.comp _)).map left).mul ((digits₁_iff.1 h).map right)) (F.cardHasFewDigits_of_shortDeg s).1

end Frame

variable [e : Standard X] [fair : IsFlatProjectiveOverPID X] (F : Frame X d)
attribute [local instance] IsFlatProjectiveOverPID.projective

theorem exists_projection (field : IsField k) (J : Ideal X.A) : ∃ P : ℕ → Module.End k X.A, (∀ t f, P t f ∈ J ^ t) ∧ (∀ t, ∀ f ∈ J ^ t, P t f = f) ∧
    ∀ {I : Type} {u t : I → ℕ} {f}, Short u t → Digits u f → Digits u fun i => P (t i) (f i) := by
  classical
  let := field.toField
  obtain ⟨r, y, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian J)
  let o : (e.σ ⊕ Fin r →₀ ℕ) →+ ℕ := Finsupp.degree.comp (Finsupp.comapDomain.addMonoidHom Sum.inr_injective)
  let H (t) := restrictSupport k {m | t ≤ o m}
  have surj : Function.Surjective (rees y) := onto.forall.2 fun p => ⟨_, rees_left p⟩
  have range (t f) : f ∈ Ideal.span (.range y) ^ t ↔ f ∈ (H t).map (rees y).toLinearMap := by
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous ..).1 h
      rw [p.as_sum, map_sum]
      refine sum_mem fun m z => ?_
      obtain ⟨c, q⟩ := surj (p.coeff m)
      refine ⟨c * rename .inr (monomial m 1), fun n l => ?_, by simp [q, aeval_monomial, eval_monomial]⟩
      replace l : (c * rename Sum.inr (monomial m 1)).coeff n ≠ 0 := mem_support_iff.1 l
      rw [rename_monomial, coeff_mul_monomial'] at l
      obtain ⟨_, rfl⟩ := exists_add_of_le (ite_ne_right_iff.1 l).1
      refine le_trans (le_add_right ?_) (map_add o ..).ge
      simp [o, ← hp (mem_support_iff.1 z), Finsupp.degree_eq_weight_one, Finsupp.comapDomain_mapDomain, Sum.inr_injective, Pi.one_def]
    · rintro ⟨p, h, rfl⟩
      rw [p.as_sum, map_sum]
      refine sum_mem fun m z => Ideal.pow_le_pow_right ((h z).trans_eq (Finsupp.degree_eq_sum _)) ?_
      rw [AlgHom.toLinearMap_apply, rees, aeval_monomial, Finsupp.prod_pow, Fintype.prod_sum_type, ← prod_pow_eq_pow_sum, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
  obtain ⟨N, spec, digits⟩ := exists_normal o (RingHom.ker (rees y))
  let L (t) := (basisMonomials _ k).constr k fun m => if t ≤ o m then 0 else rees y (monomial m 1)
  have term (t m c) : L t (monomial m c) = if t ≤ o m then 0 else rees y (monomial m c) := by
    rw [← mul_one c, ← smul_eq_mul, ← smul_monomial, map_smul, map_smul, show L t (monomial m 1) = _ from (basisMonomials _ k).constr_basis ..]; simp
  have zero (t p) (m : p ∈ H t) : L t p = 0 := by rw [p.as_sum, map_sum]; exact sum_eq_zero fun _ z => (term ..).trans (ite_eq_left (m z))
  have sub (t p) : rees y p - L t p ∈ Ideal.span (.range y) ^ t := by
    induction p using MvPolynomial.induction_on' with
    | add _ _ a b => simpa only [map_add, add_sub_add_comm] using add_mem a b
    | monomial m c => rw [term]; split <;> simp; exact (range ..).2 ⟨_, (monomial_mem_restrictSupport _).2 (.inl ‹_›), rfl⟩
  have same (t p) : rees y (N t p) = rees y p := (sub_eq_zero.1 ((map_sub ..).symm.trans (spec t p).1)).symm
  have kill (t p) (m : rees y p ∈ Ideal.span (.range y) ^ t) : L t (N t p) = 0 := by
    obtain ⟨q, m, e⟩ := (range ..).1 m
    exact zero _ _ (((H t).sub_mem_iff_left m).1 (high_of_mem (J := RingHom.ker (rees y)) (by simpa [same, sub_eq_zero] using e.symm) (sub_mem (spec ..).2 fun _ z => .inr (m z))))
  obtain ⟨s, inv⟩ := (rees y).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 surj)
  replace inv (f) : rees y (s f) = f := congr($inv f)
  refine ⟨fun t => .id - L t ∘ₗ N t ∘ₗ s, fun t f => by simpa [same, inv] using sub t (N t (s f)), fun t f m => by simp [kill t (s f) (by rwa [inv])], fun {I u t f} l h => h.sub ?_⟩
  obtain ⟨p, h, q⟩ := h.lift (φ := (rees y).toRingHom) surj
  exact ((digits l h).monomials (fun i => (L (t i)).toAddMonoidHom) fun _ _ _ a b => ((Digits.const 0).ite ((Digits.monomial a b).map _)).congr fun _ => (term ..).symm).congr
    fun i => by simpa [sub_eq_zero] using kill (t i) (p i - s (f i)) (by simp [inv, ← q])

theorem exists_idempotent (field : IsField k) (J : Ideal X.A) [X.Homog J] : ∃ E : ∀ g, ℕ → Matrix (F.V g) (F.V g) k,
    (∀ g t p, ∑ q, E g t p q • F.vec g q ∈ J ^ t) ∧ (∀ g t v, ∑ q, v q • F.vec g q ∈ J ^ t → Matrix.vecMul v (E g t) = v) ∧
      ∀ (I : Type) (u : I → ℕ) g t, ShortDeg u g → Short u t → Digits₂ u fun i => E (g i) (t i) := by
  obtain ⟨P, mem, fix, digits⟩ := exists_projection field J
  refine ⟨fun g t => 1 - .of fun p q => F.cov g q (X.O.proj g ((1 - P t) (F.vec g p))), fun g t p => ?_, fun g t v m => ?_, fun I u g t s l => Digits₂.one.sub <| .of fun e p q =>
    have h := F.vec_digits p (s.comp e); F.cov_digits q (s.comp e) ((h.sub (digits (l.comp e) h)).proj _)⟩
  · simp only [Matrix.sub_apply, sub_smul, sum_sub_distrib, Matrix.of_apply, F.sum (X.O.proj_mem g _)]
    simpa [Matrix.one_apply, X.O.proj_of_mem (F.vec_mem g p)] using X.O.proj_mem_of_mem (mem t (F.vec g p)) g
  · rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_self]
    have : (1 - P t) (∑ q, v q • F.vec g q) = 0 := sub_eq_zero.2 (fix t _ m).symm
    exact funext fun q => by simpa only [map_sum, map_smul, map_zero] using! congrArg (F.cov g q ∘ₗ X.O.proj g) this

theorem exists_left_inverse (field : IsField k) {z : X.Form} (h : z.val ∈ nonZeroDivisors X.A) : ∃ E : ∀ g g', ℕ → Matrix (F.V g') (F.V g) k,
    (∀ g g' (t : ℕ), g + t • z.deg = g' → F.mat g g' (z.val ^ t) * E g g' t = F.mat g g 1) ∧
      ∀ (I : Type) (u : I → ℕ) g g' t, ShortDeg u g → ShortDeg u g' → Short u t → Digits₂ u fun i => E (g i) (g' i) (t i) := by
  obtain ⟨P, mem, fix, digits⟩ := exists_projection field (.span {z.val})
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at mem fix
  have cancel (t : ℕ) {a b} := (mul_cancel_right_mem_nonZeroDivisors (x := a) (y := b) (_root_.pow_mem h t)).1
  choose q eq using mem
  let Q (t) : Module.End k X.A := ⟨⟨q t, fun _ _ => cancel t (by simp [add_mul, eq])⟩, fun _ _ => cancel t (by simp [eq])⟩
  refine ⟨fun g g' t => .of fun p r => F.cov g r (X.O.proj g (Q t (F.vec g' p))), fun g g' t e => ?_, fun I u g g' t s s' l => .of fun e p r => F.cov_digits r (s.comp e) ?_⟩
  · ext p r
    have := congr(F.cov g r (X.O.proj g (Q t $(F.sum (X.mul_mem (F.vec_mem g p) (X.pow_mem z.mem t) e)))))
    rw [show Q t (_ * _) = F.vec g p from cancel t ((eq ..).trans (fix _ _ ⟨_, rfl⟩)), X.O.proj_of_mem (F.vec_mem g p)] at this
    simpa [Matrix.mul_apply, Frame.mat_apply] using this
  have part (g t f) : X.O.proj (g + t • z.deg) (P t f) = X.O.proj g (Q t f) * z.val ^ t := by
    simpa [eq] using! X.O.proj_smul_right (X.pow_mem z.mem t) (g + t • z.deg) (q t f)
  obtain ⟨c, hc, spec⟩ := comes_rees (y := fun _ : Unit => z.val) (fun _ => z.mem) (s.comp e) (l.comp e) ((digits (l.comp e) (F.vec_digits p (s'.comp e))).proj _)
    (fun _ => X.O.proj_mem ..) (by simp [part, Ideal.span_singleton_pow, Ideal.mem_span_singleton])
  refine (hc.map (rees (1 : Unit → X.A))).congr fun j => cancel (t (e j)) ?_
  refine .trans ?_ ((spec j).2.trans (part ..))
  refine homog_induction (spec j).1 (by simp) (fun m c q => ?_) fun _ _ a b => by simp [add_mul, a, b]
  have : m (.inr ()) = t (e j) := by simpa [Finsupp.weight_eq_sum, both] using congrFun q (.inr ())
  simp [rees, aeval_monomial, this, mul_assoc]

end Arakelov.Digit
