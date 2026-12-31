import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.MeasureFamilies

noncomputable section
namespace Arakelov.Hodge
open ComplexConjugate Filter Topology GaussianVarieties Form
open Ext (ι pair)
open scoped ContDiff
variable {S T : Blocks} {x : AmbientAffineSpace S} {h : AmbientAffineSpace (S.prod T) → ℂ} {α : Ambient S} {β : Ambient T} {δ : Ambient (S.prod T)}

def join : (AmbientAffineSpace S × AmbientAffineSpace T) ≃L[ℝ] AmbientAffineSpace (S.prod T) := LinearEquiv.toContinuousLinearEquiv <| .symm
  { toFun z := (z ∘ S.inl T, z ∘ S.inr T)
    invFun z | ⟨.inl i, j⟩ => z.1 ⟨i, j⟩ | ⟨.inr i, j⟩ => z.2 ⟨i, j⟩
    left_inv z := by ext ⟨_ | _, _⟩ <;> rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def left : AmbientAffineSpace (S.prod T) →L[ℝ] AmbientAffineSpace S := (ContinuousLinearMap.fst ..).comp join.symm.toContinuousLinearMap
def right : AmbientAffineSpace (S.prod T) →L[ℝ] AmbientAffineSpace T := (ContinuousLinearMap.snd ..).comp join.symm.toContinuousLinearMap
def inl : AmbientAffineSpace S →L[ℝ] AmbientAffineSpace (S.prod T) := join.toContinuousLinearMap.comp (.inl ..)
def inr : AmbientAffineSpace T →L[ℝ] AmbientAffineSpace (S.prod T) := join.toContinuousLinearMap.comp (.inr ..)

@[simp] theorem left_join (z : AmbientAffineSpace S × AmbientAffineSpace T) : left (join z) = z.1 := rfl
@[simp] theorem right_join (z : AmbientAffineSpace S × AmbientAffineSpace T) : right (join z) = z.2 := rfl

theorem join_torus (s t) (y : AmbientAffineSpace T) : join (torus s x, torus t y) = torus (Sum.elim s t) (join (x, y)) := by ext ⟨_ | _, _⟩ <;> rfl
@[simp] theorem torus_one : torus 1 x = x := by ext; simp
@[simp] theorem torus_zero : torus 0 x = 0 := by ext; simp

theorem join_tangent {y : AmbientAffineSpace T} {v w} (a : x ∈ locus S ∧ v ∈ tangent S x) (b : y ∈ locus T ∧ w ∈ tangent T y) : join (x, y) ∈ locus _ ∧ join (v, w) ∈ tangent _ (join (x, y)) := by
  rw [mem_tangent] at a b ⊢; exact ⟨Sum.rec a.1 b.1, Sum.rec a.2 b.2⟩

theorem zero_tangent : 0 ∈ tangent S x := by simp [tangent]

theorem join_mem {y : AmbientAffineSpace T} (a : x ∈ locus S) (b : y ∈ locus T) : join (x, y) ∈ locus _ := (join_tangent ⟨a, zero_tangent⟩ ⟨b, zero_tangent⟩).1

theorem ι_join (w : AmbientAffineSpace (S.prod T) →L[ℝ] ℂ) : ι w = Ext.map left (ι (w.comp inl)) + Ext.map right (ι (w.comp inr)) := by
  rw [Ext.map_ι, Ext.map_ι, ← map_add]; congr 1; ext v; simp [inl, inr, left, right, ← map_add]

def term (h : AmbientAffineSpace (S.prod T) → ℂ) (α : Ambient S) (β : Ambient T) : Ambient (S.prod T) := fun z => h z • (Ext.map left (α (left z)) * Ext.map right (β (right z)))

theorem term_eq : term h α β = fn h * (pull left α * pull right β) := by ext; simp [term, fn_apply, pull_apply]

theorem res_term : res (term h α β) = res (fn h) * box (res α) (res β) := by rw [term_eq, map_mul, map_mul]; rfl

inductive Split : Ambient (S.prod T) → Prop
  | term {f a b} : Smooth f → Basic a → Basic b → Split (term f a b)
  | add {a b} : Split a → Split b → Split (a + b)
  | congr {a b} : Split a → (∀ z ∈ opens _, a z = b z) → Split b

theorem Basic.split (b : Basic δ) : Split δ := by
  suffices ∀ a, Split a → Split (δ * a) from (this _ (.term (.const 1) (.const 1) (.const 1))).congr (by simp [term])
  have gen {δ : Ambient (S.prod T)} (k : ∀ h α β, Smooth h → Basic α → Basic β → Split (δ * term h α β)) (a) (s : Split a) : Split (δ * a) := by
    induction s with
    | term a b c => exact k _ _ _ a b c
    | add _ _ a b => exact mul_add δ .. ▸ a.add b
    | congr _ e a => exact a.congr fun z m => congrArg (δ z * ·) (e z m)
  induction b with
  | fn f => exact gen fun h α β s a b => (Split.term (s.mul f) a b).congr (by simp [term, fn_apply, mul_smul])
  | add _ _ a b => exact fun c s => add_mul _ _ c ▸ (a c s).add (b c s)
  | mul _ _ a b => exact fun c s => mul_assoc _ _ c ▸ a _ (b c s)
  | @df f k =>
    have sum {κ : Type} [Fintype κ] {δ : κ → Ambient (S.prod T)} (h : ∀ k, Split (δ k)) : Split (∑ k, δ k) :=
      Finset.sum_induction _ _ (fun _ _ => .add) ((Split.term (.const 0) .zero .zero).congr (by simp [term])) fun k _ => h k
    have along (L : AmbientAffineSpace _ →L[ℝ] AmbientAffineSpace _) (e : ∀ t z, L (torus t z) = torus t (L z)) : Smooth fun z => fderiv ℝ f z (L z) :=
      ⟨fun x m => (k.1 x m).mono fun _ s => s.along L.contDiff.contDiffAt, fun n x => by rw [e, k.fderiv_torus n]⟩
    refine gen fun h α β s a b => ((sum fun j => .term (s.mul (along (inl ∘L ((frame S).ξ j).restrictScalars ℝ ∘L left) fun t z => ?_)) (.mul (.df ((frame S).smooth j)) a) b).add
      (sum fun j => .term (s.mul (along (inr ∘L ((frame T).ξ j).restrictScalars ℝ ∘L right) fun t z => ?_)) a.par (.mul (.df ((frame T).smooth j)) b))).congr fun z m => ?_
    · ext ⟨i | i, l⟩; exacts [congrFun ((frame S).comm j (t ∘ .inl) (left z)) ⟨i, l⟩, (mul_zero _).symm]
    · ext ⟨i | i, l⟩; exacts [(mul_zero _).symm, congrFun ((frame T).comm j (t ∘ .inr) (right z)) ⟨i, l⟩]
    rw [Pi.mul_apply, ι_join, (frame S).expand (x := left z) (m <| .inl ·), (frame T).expand (x := right z) (m <| .inr ·)]
    · simp only [term, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, add_mul, map_sum, Finset.sum_mul, map_smul, map_mul, smul_mul_smul_comm, mul_comm (h z), ← mul_assoc]
      congr! 4; rw [Ext.map_ι, Ext.ι_mul, Ext.map_scale]; simp
    · exact fun c => .trans (congrArg (fderiv ℝ f z) (by ext ⟨_ | _, _⟩; exacts [(zero_mul _).symm, rfl])) (k.vertical (Sum.elim 0 c))
    · exact fun c => .trans (congrArg (fderiv ℝ f z) (by ext ⟨_ | _, _⟩; exacts [rfl, (zero_mul _).symm])) (k.vertical (Sum.elim c 0))

theorem Basic.box_induction {P : Form (S.prod T) → Form (S.prod T) → Prop} (b : Basic δ) (add : ∀ a b a' b', P a a' → P b b' → P (a + b) (a' + b'))
    (gen : ∀ h α β, Smooth h → Basic α → Basic β → P (res (term h α β)) (res (d (term h α β)))) : P (res δ) (res (d δ)) := by
  refine And.right (a := ∀ z ∈ locus _, ContDiffAt ℝ ∞ δ z) ?_
  replace b := b.split
  induction b with
  | term s a b => exact ⟨fun z m => (s.smooth m).smul ((smooth_linear (Ext.map left).toLinearMap ((a.smooth ((isMap_fst S T).maps z m).1).comp z left.contDiff.contDiffAt)).mul
      (smooth_linear (Ext.map right).toLinearMap ((b.smooth ((isMap_snd S T).maps z m).1).comp z right.contDiff.contDiffAt))), gen _ _ _ s a b⟩
  | add _ _ a b => exact ⟨fun z m => (a.1 z m).add (b.1 z m), res_congr (fun z m => Hodge.d_add (a.1 z m).diff (b.1 z m).diff) ▸ add _ _ _ _ a.2 b.2⟩
  | congr _ e a =>
    have near (z) (m : z ∈ locus _) := EventuallyEq.symm ((isOpen_opens.eventually_mem m.1).mono e)
    exact ⟨fun z m => (a.1 z m).congr_of_eventuallyEq (near z m), res_congr (fun z m => d_congr (near z m)) ▸ res_congr (fun z m => e z m.1) ▸ a.2⟩

def cut : List (AmbientAffineSpace S) → Ext (AmbientAffineSpace (S.prod T)) →ₗ[ℂ] Ext (AmbientAffineSpace T)
  | [] => (Ext.map inr).toLinearMap
  | v :: l => cut l ∘ₗ Ext.contract (inl v)

theorem pair_cut (l k) (a : Ext (AmbientAffineSpace (S.prod T))) : pair k (cut l a) = pair (l.map inl ++ k.map inr) a := by induction l generalizing a <;> simp_all [cut]

theorem cut_mul (l) (a : Ext (AmbientAffineSpace S)) (b : Ext (AmbientAffineSpace T)) : cut l (Ext.map left a * Ext.map right b) = pair l a • b := by
  induction l generalizing a with
  | nil => simp [cut, show left.comp inr = (0 : AmbientAffineSpace T →L[ℝ] AmbientAffineSpace S) from rfl, show (right (S := S)).comp inr = .id ℝ (AmbientAffineSpace T) from rfl, Ext.map_zero_eq]
  | cons v l ih =>
    have : Ext.contract (right (inl v)) b = 0 := by change Ext.contract 0 b = 0; clear ih; induction b <;> simp_all
    simp [cut, Ext.contract_mul, this, ih]; rfl

def against (c : Form T →ₗ[ℂ] ℂ) (b : Form T) : (AmbientAffineSpace T → ℂ) →ₗ[ℂ] ℂ := c ∘ₗ .mulRight ℂ b ∘ₗ (res.comp fn).toLinearMap

variable {c : Form T →ₗ[ℂ] ℂ} {μ : (AmbientAffineSpace T → ℂ) →ₗ[ℂ] ℂ}

def mean (μ : (AmbientAffineSpace T → ℂ) →ₗ[ℂ] ℂ) (h : AmbientAffineSpace (S.prod T) → ℂ) (x : AmbientAffineSpace S) : ℂ := μ fun y => h (join (x, y))

theorem Smooth.family (s : Smooth h) (m : x ∈ locus S) : ∃ O, x ∈ O ∧ Family O (h ∘ join) :=
  Family.exists_open (fun _ k => ((join.continuous.tendsto _).eventually (s.1 _ (join_mem m k))).mono fun z s => s.comp z join.contDiff.contDiffAt)
    fun {t} n (x, y) => by simpa [← join_torus] using s.2 (t := Sum.elim 1 t) (by simpa) (join (x, y))

theorem Smooth.mean (s : Smooth h) (b : IsMeasure μ) : Smooth (mean μ h) :=
  ⟨fun _ m => let ⟨_, m, f⟩ := s.family m; (f.1.eventually_mem m).mono fun _ k => (f.contDiffOn b).contDiffAt (f.1.mem_nhds k),
    fun {t} n x => congrArg μ (funext fun y => by simpa [← join_torus] using s.2 (t := Sum.elim t 1) (by simpa) (join (x, y)))⟩

theorem slice_term (l) : c (res fun y => cut l (term h α β (join (x, y)))) = mean (against c (res β)) h x * pair l (α x) := by
  rw [mul_comm, mean, against]
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, ← map_mul res]
  rw [← smul_eq_mul, ← map_smul, ← map_smul]; congr 2; ext y
  simp [term, cut_mul, fn_apply, smul_comm (h _)]

theorem d_term (s : Smooth h) (a : Basic α) (b : Basic β) {z} (m : z ∈ locus _) : d (term h α β) z = ι (fderiv ℝ h z) * term 1 α β z + term h (d α) β z + term h (Ext.scale (-1) <| α ·) (d β) z := by
  have u := a.smooth ((isMap_fst S T).maps z m).1
  have v := b.smooth ((isMap_snd S T).maps z m).1
  have diff {S'} {α : Ambient S'} (L : AmbientAffineSpace (S.prod T) →L[ℝ] AmbientAffineSpace S') (u : ContDiffAt ℝ ∞ α (L z)) : DifferentiableAt ℝ (pull L α) z := by
    convert (smooth_linear (Ext.map L).toLinearMap (u.comp z L.contDiff.contDiffAt)).diff using 2; simp [pull_apply]
  rw [term_eq, d_mul (smooth_fn (s.smooth m)).diff ((diff left u).mul (diff right v)), d_mul (diff left u) (diff right v), d_fn (s.smooth m).diff,
    d_pull left.contDiff.contDiffAt u, d_pull right.contDiff.contDiffAt v]
  simp [term, pull_apply, fn_apply, add_assoc, Ext.map_scale (z := -1) (z' := -1)]

theorem slice_d (k : IsCurrent c) (s : Smooth h) (a : Basic α) (b : Basic β) (m : x ∈ locus S) (l) :
    c (res fun y => cut l (d (term h α β) (join (x, y)))) = pair l (d (fn (mean (against c (res β)) h) * α) x) := by
  have μ : IsMeasure (against c (res β)) := k.bounded _ ⟨β, b, rfl⟩
  obtain ⟨O, o, f⟩ := s.family m
  obtain ⟨L, der, val⟩ := f.hasFDerivAt μ o
  have u := (s.mean μ).smooth m
  let D (i z) := fderiv ℝ h z (inl (Module.finBasis ℝ _ i))
  rw [res_congr (β := (∑ i, fun y => cut l (term (D i) (ι (coord _ i) * α ·) β (join (x, y)))) + (fun y => cut l (term h (d α) β (join (x, y)))) +
    pair l (Ext.scale (-1) (α x)) • d (fn (fun y => (h ∘ join) (x, y)) * β))]
  · rw [d_mul (smooth_fn u).diff (a.smooth m).diff, d_fn u.diff, show fderiv ℝ (mean _ h) x = L from der.fderiv, ← sum_coord L]
    simp only [map_add, map_sum, map_smul, slice_term, k.closed _ ⟨_, (Basic.fn (f.smooth o)).mul b, rfl⟩]
    simp [Finset.sum_mul, fn_apply, val, join.comp_right_fderiv]; rfl
  intro y n
  have v := (f.smooth o).smooth n
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  rw [d_term s a b (join_mem m n), d_mul (smooth_fn v).diff (b.smooth n).diff, d_fn v.diff, show fderiv ℝ (fun y => (h ∘ join) (x, y)) y = (fderiv ℝ h (join (x, y))).comp inr from
    ((s.smooth (join_mem m n)).diff.hasFDerivAt.comp y (join.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y))).fderiv, ι_join, ← sum_coord (.comp _ inl)]
  have move (w) (a : Ext (AmbientAffineSpace S)) (b : Ext (AmbientAffineSpace T)) : Ext.map right (ι w) * (Ext.map left a * Ext.map right b) = Ext.map left (Ext.scale (-1) a) * Ext.map right (ι w * b) := by
    rw [← mul_assoc, map_mul, Ext.map_ι, Ext.ι_mul, mul_assoc, Ext.map_scale]; simp
  simp only [term, Pi.one_apply, one_smul, add_mul, move]
  rw [← mul_assoc, ← map_mul]
  simp only [map_add, map_smul, cut_mul]
  simp [Finset.sum_mul, Finset.sum_smul, fn_apply, mul_smul, D, smul_comm (h _)]; abel

theorem exists_slant (k : IsCurrent c) : ∃ Φ : Form (S.prod T) →ₗ[ℂ] Form S, (∀ h a b, Φ (res (fn h) * box a b) = res (fn (mean (against c b) h)) * a) ∧ ∀ a ∈ closed _, Φ a ∈ closed S := by
  let I := {t : AmbientAffineSpace S × List (AmbientAffineSpace S) // t.1 ∈ locus S ∧ ∀ v ∈ t.2, v ∈ tangent S t.1}
  have lift {S'} (φ : Ambient S' →ₗ[ℂ] I → ℂ) (h : ∀ α, res α = res 0 → ∀ t, φ α t = 0) : ∃ ψ : Form S' →ₗ[ℂ] I → ℂ, ∀ α, ψ (res α) = φ α :=
    ⟨((null S').restrictScalars ℂ).liftQ φ fun α m => funext (h α (Ideal.Quotient.eq_zero_iff_mem.2 m)), fun _ => rfl⟩
  obtain ⟨V, hV⟩ := lift (.pi fun t => pair t.1.2 ∘ₗ .proj t.1.1) fun α e t => (res_eq.1 e _ t.2.1 _ t.2.2).trans (map_zero _)
  obtain ⟨W, hW⟩ := lift (.pi fun t => c ∘ₗ res.toLinearMap ∘ₗ .pi fun y => cut t.1.2 ∘ₗ .proj (join (t.1.1, y))) fun δ e t =>
    (congrArg c (res_eq (β := 0).2 fun y m l n => (pair_cut ..).trans ((res_eq.1 e _ (join_mem t.2.1 m) _ (List.forall_mem_append.2
      ⟨List.forall_mem_map.2 fun v k => (join_tangent ⟨t.2.1, t.2.2 v k⟩ ⟨m, zero_tangent⟩).2,
        List.forall_mem_map.2 fun v k => (join_tangent ⟨t.2.1, zero_tangent⟩ ⟨m, n v k⟩).2⟩)).trans (by simp)))).trans (by simp)
  obtain ⟨U, inv⟩ := V.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (res_surjective.forall₂.2 fun α β e => res_eq.2 fun x m l n => by
    rw [hV, hV] at e; exact congrFun e ⟨(x, l), m, n⟩))
  have key {δ α} (e : ∀ x ∈ locus S, ∀ l, c (res fun y => cut l (δ (join (x, y)))) = pair l (α x)) : (U ∘ₗ W) (res δ) = res α :=
    .trans (congrArg U (show W (res δ) = V (res α) by rw [hW, hV]; exact funext fun t => e _ t.2.1 _)) (LinearMap.congr_fun inv (res α))
  have gen (h α β) : (U ∘ₗ W) (res (term h α β)) = res (fn (mean (against c (res β)) h) * α) := key (by simp [slice_term, fn_apply])
  refine ⟨U ∘ₗ W, fun h => res_surjective.forall.2 fun α => res_surjective.forall.2 fun β => by rw [← res_term, gen, map_mul], ?_⟩
  rintro _ ⟨δ, ⟨b, z⟩, rfl⟩
  refine (b.box_induction (P := fun a b => ∃ α, Basic α ∧ (U ∘ₗ W) a = res α ∧ (U ∘ₗ W) b = res (d α)) ?_ fun h α β s a b =>
    ⟨_, (Basic.fn (s.mean (μ := against c (res β)) (k.bounded _ ⟨β, b, rfl⟩))).mul a, gen .., key fun x => slice_d k s a b⟩).imp fun α e => ⟨⟨e.1, by rw [← e.2.2, z, map_zero]⟩, e.2.1.symm⟩
  rintro _ _ _ _ ⟨α, a, e⟩ ⟨β, b, f⟩
  exact ⟨_, a.add b, by simp only [map_add, e, f, a.d_add b, and_self]⟩

end Arakelov.Hodge
