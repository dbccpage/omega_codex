import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.BlockFaces
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.TraceUniqueness
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamCycle.AlexanderWhitney
noncomputable section
open scoped Classical TensorProduct
open Matrix Function Topology
namespace ArtinAllFields.EF.Op.DualOperator
open Ch _root_.ArtinAllFields.Cx Lc
attribute [-simp] coe_units_inv
open Sh.Face
section
variable {R M M' N N' P P' : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup M'] [Module R M'] [DifferentialGrading M'] [AddCommGroup N] [Module R N] [DifferentialGrading N]
  [AddCommGroup N'] [Module R N'] [DifferentialGrading N'] [AddCommGroup P] [Module R P] [DifferentialGrading P] [AddCommGroup P'] [Module R P'] [DifferentialGrading P'] {e : ℤ}

theorem htpy_cancel (m : IsDifferentialGraded R M) (n : IsDifferentialGraded R N) {s : M →ₗ[R] N} (h : IsHom 0 s) (b : Bijective s) {f g : N →ₗ[R] P} {r : R}
    (k : Htpy R e (f ∘ₗ s) fun x => r • (g ∘ₗ s) x) : Htpy R e f fun x => r • g x := by
  obtain ⟨t, i⟩ : ∃ t : N →ₗ[R] M, ∀ x, s (t x) = x := ⟨(LinearEquiv.ofBijective s b).symm, (LinearEquiv.ofBijective s b).apply_symm_apply⟩
  have ht : IsHom 0 t := ⟨fun j x a => by
    rw [add_zero, ← show m.part j (t x) = t x from b.1 (by rw [h.deg.map_part m n, i, add_zero, n.part_self a])]; exact m.part_mem _ _,
    fun x => b.1 (by rw [← h.comm, i, i])⟩
  exact ((k.right ht).cast (zero_add _)).congr (by simp [i])

theorem htpy_inv (n : IsDifferentialGraded R N) {a : P →ₗ[R] N} {a' : P' →ₗ[R] N'} {z : N →ₗ[R] P} {z' : N' →ₗ[R] P'} {l : P' →ₗ[R] P} {s : N' →ₗ[R] N} {t : M →ₗ[R] P}
    {t' : M →ₗ[R] P'} {r : R} (k : Htpy R e t fun x => r • (l ∘ₗ t') x) (ha : IsHom 0 a) (ha' : IsHom 0 a') (hl : IsHom 0 l) (hs : IsHom 0 s) (ht : IsHom e t')
    (i : Htpy R 0 (a ∘ z) id) (j : Htpy R 0 (z' ∘ a') id) (c : ∀ x, l (z' x) = z (s x)) : Htpy R e (a ∘ₗ t) fun x => r • s (a' (t' x)) := by
  have H : Htpy R 0 (a ∘ l) (s ∘ a') := ((j.symm.left hl).left ha).trans (((i.right hs).right ha').congr (by simp [c]))
  exact ((k.left ha).trans (((H.right ht).smul n r).congr (by simp))).cast (add_zero _)

theorem htpy_conj (n : IsDifferentialGraded R N) {m : M →ₗ[R] N} {m' : M' →ₗ[R] N'} {u : M →ₗ[R] M'} {s : N' →ₗ[R] N} {r : R} (k : Htpy R e m fun x => r • s (m' (u x)))
    {Z : Module.End R M} {Z' : Module.End R M'} {B : Module.End R N} {B' : Module.End R N'} (H : Htpy R e (m' ∘ Z') (B' ∘ m'))
    (hu : IsHom 0 u) (hs : IsHom 0 s) (hZ : IsHom 0 Z) (a : ∀ x, u (Z x) = Z' (u x)) (hB : IsHom 0 B) (b : ∀ x, s (B' x) = B (s x)) : Htpy R e (m ∘ Z) (B ∘ m) :=
  ((k.right hZ).cast (zero_add _)).trans (.trans (((((H.right hu).left hs).smul n r).cast (by simp)).congr (by simp [a, b])) ((k.left hB).cast (add_zero _)).symm)

theorem isHom_map (m : IsDifferentialGraded R M) (n : IsDifferentialGraded R N) (m' : IsDifferentialGraded R M') (n' : IsDifferentialGraded R N') {f : M →ₗ[R] M'} {g : N →ₗ[R] N'}
    (hf : IsHom 0 f) (hg : IsHom 0 g) : IsHom 0 (TensorProduct.map f g) :=
  ⟨fun k => KunnethModels.X_le m n ((DifferentialGrading.X (k + 0)).comap (TensorProduct.map f g).toAddMonoidHom) fun i j l x a y b => KunnethModels.tmul_mem (hf.deg a) (hg.deg b) (by omega),
    KunnethModels.ind₂ m n (fun i j x a y b => by simp [d_tmul m n a, d_tmul m' n' (n := i) (hf.deg a), hf.comm, hg.comm]) (by simp +contextual)⟩

theorem IsSwap.comm {u : M →ₗ[R] M'} {v : N →ₗ[R] N'} {s} (h : IsSwap u v s) (m : IsDifferentialGraded R M) (n : IsDifferentialGraded R N) {f : Module.End R M} {g : Module.End R N}
    (hf : IsHom 0 f) (hg : IsHom 0 g) {f' : Module.End R M'} {g' : Module.End R N'} (a : ∀ x, f' (u x) = u (f x)) (b : ∀ x, g' (v x) = v (g x)) :
    ∀ x, s (TensorProduct.map f g x) = TensorProduct.map g' f' (s x) :=
  KunnethModels.ind₂ m n (fun i j x k y l => by simp [h i j x k y l, h i j _ (hf.deg k) _ (hg.deg l), a, b]) (by simp +contextual)
end

variable {p n n' : ℕ} [Fact p.Prime] {K R W W₁ W₂ : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] {X : Side p K} {S : Set (Pl K)} {π : Submodule R (GA K (n + n') → W)}
  {σ : Submodule R (LeviGroup n n' (Af K) → W)} {μ : W₁ →ₗ[R] W₂ →ₗ[R] W} {π₁ : Submodule R (GA K n → W₁)} {π₂ : Submodule R (GA K n' → W₂)} {b : Bool}

variable (X) in
theorem exists_eilenbergZilber_map₂ (k : IsProd p S σ μ π₁ π₂) : ∃ z : (low X S π₁).Ch ⊗[R] (low X S π₂).Ch →ₗ[R] (leviSys X S σ).Ch,
    Htpy R 0 (leviAlexanderWhitney X S σ μ π₁ π₂ ∘ z) id ∧ Htpy R 0 (z ∘ leviAlexanderWhitney X S σ μ π₁ π₂) id ∧ ∀ s t, ∀ f ∈ (low X S π₁).sub s, ∀ g ∈ (low X S π₂).sub t,
      z (Sys.of _ s f ⊗ₜ Sys.of _ t g) = ez ((leviSys X S σ).of · (Sh.Face.box μ f g)) s t := by
  have v : (low X S π₁).Valid := X.valid_sys
  have w : (low X S π₂).Valid := X.valid_sys
  have van (Y W : Type) [AddCommGroup W] [Module R W] (P : Prop) : vanish R W {_a : Y | P} = if P then ⊥ else ⊤ := by
    ext; by_cases h : P <;> simp [h, funext_iff]
  obtain ⟨z, e, o⟩ := Sys.kunneth (Θ := leviSys X S σ) v w valid_levi (Sh.Face.box μ) (fun _ => rfl) (fun _ _ _ => rfl) fun r _ =>
    exists_stalk (Z₁ := vanish R W₁ (X.alive ∅ (r.map Prod.fst))) (Z₂ := vanish R W₂ (X.alive ∅ (r.map Prod.snd))) (Z := vanish R W {_a | Inner₂ r}) _ rfl
      k.choose k.choose_spec (by
      simp only [survivingSet_empty, van]
      by_cases a : Sh.Face.Inner (r.map Prod.fst) <;> by_cases c : Sh.Face.Inner (r.map Prod.snd) <;> simp [Inner₂, a, c])
  obtain ⟨f, i, of⟩ := ArtinAllFields.Zeta.AmalgamCycle.exists_alexanderWhitney_eilenbergZilber v w
  obtain rfl : f = leviAlexanderWhitney X S σ μ π₁ π₂ ∘ₗ z := TensorProduct.curry_injective <| Sys.hom_ext fun s _ x a => Sys.hom_ext fun t _ y b => by
    simp only [TensorProduct.curry_apply, LinearMap.comp_apply, of s t x a y b, o s t x a y b, Shuffle.map_eilenbergZilber₂]
    exact congrArg (ez · s t) (funext fun r => by rw [ArtinAllFields.Cx.End.alexanderWhitney_eq_sum₂, (k.kunneth X).1 r x a y b])
  obtain ⟨g, hg, -, j⟩ := e.inv
  exact ⟨z, i, ((j.symm.left (k.kunneth X).2.1).left e.1).trans (((i.right hg).left e.1).trans j), o⟩

variable (h : IsStep X S π σ)
include h

theorem cap_unique {tr} (k : (cellSite n n' R X S b).IsCocycle (deg K * (n * n')) tr) (u : HasUnit (deg K * (n * n')) tr) : ∃ r : R,
    Htpy R (-(deg K * (n * n') : ℕ)) ((parSys X S b π).cap (leviSys X S σ) (Sh.Face.leviVertex b) (deg K * (n * n')) (endCap X S b (cellTr n n' R X S b)))
      fun x => r • (parSys X S b π).cap (leviSys X S σ) (Sh.Face.leviVertex b) (deg K * (n * n')) (endCap X S b tr) x := by
  obtain ⟨e, adic, -⟩ := exists_adic_cell n n' X b h.lev
  have k' := (isCellTrace h.lev : IsCellTrace X S b (cellTr n n' R X S b)).cocycle
  have s := isSub (b := b) h
  have m : (parSys X S b π).IsMap (cellSys X S b π σ) id id (toCell R X S b) := ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun γ _ _ f m => s.eqv γ f (s.le m),
    fun _ _ f m => s.mem _ f (s.le m), fun _ n _ m z => by rw [List.map_id]; exact s.null' n m z⟩
  have eq {g tr} (k : (cellSite n n' R X S b).IsCocycle g tr) : (parSys X S b π).cap (leviSys X S σ) (Sh.Face.leviVertex b) g (endCap X S b tr) =
      (cellSys X S b π σ).cap _ (Sh.Face.leviVertex b ∘ faceVertexRetraction b) g (AffineBundleTrace.fibInt fun s => tr (s.map Vx.g)) ∘ₗ Sys.map _ _ id (toCell R X S b) := Sys.hom_ext fun t ne f a => by
    rw [LinearMap.comp_apply, m.map_of a, (isCocycle h k).cap_of s.left valid_levi a,
      ((isBundle X S b π σ).isCocycle (site_cocycle k)).cap_of s.right valid_levi (m.sub t ne f a), List.map_id, endCap_eq h k _ f (s.le a),
      show Sh.Face.leviVertex b ∘ faceVertexRetraction b = Sh.Face.leviVertex (K := K) (n := n) (n' := n') b from funext fun v => by simp only [Function.comp_apply, Sh.Face.leviVertex, endVx_eq (mem_faceVertexRetraction v)]]
  rw [eq k, eq k']
  refine (htpy_trace (isBundle X S b π σ) adic (mul_ne_zero Fintype.card_ne_zero (mul_ne_zero h.pos h.pos')) h.nil (site_cocycle k) (site_cocycle k')
    (isDense _ b) (fun γ => funext fun w => ?_) (fun γ => ?_) ?_).imp fun r H => (H.right (m.isHom s.left s.right)).cast (zero_add _)
  · rw [aff_eq, γ.2, map_one, map_one, one_smul]; rfl
  · simp only [parWt, MonoidHom.comp_apply, MonoidHom.mem_ker.1 γ.2, map_one]
  obtain ⟨t, U, hU, st, one⟩ := u
  refine ⟨.plain 1, fun i => radKer b (.ofAdd (t i)), U, hU, fun j => by simp only [MulEquiv.symm_apply_apply]; exact st j, ?_⟩
  have (T : Finset _) : ((parSys X S b π).act (T.toList.map fun i => radKer b (.ofAdd (t i))).prod.1 (.plain 1)).g = Sh.Face.rad b (∑ i ∈ T, t i) := by
    rw [← comp_def (radKer b), List.prod_map_hom, Finset.prod_map_toList, ← ofAdd_sum]; exact mul_one _
  convert isUnit_one (M := R)
  rw [← one]
  simp only [torus, Kron.kuhn, List.map_ofFn, comp_def, this]

variable (c : n + n' = n' + n)

theorem toLevi_dual (b) : ∃ r : R, Htpy R (-(deg K * (n * n') : ℕ)) (toLevi X S b π σ {b}) fun x =>
    r • ((leviSys X S (dualLeviFunctions σ)).map (leviSys X S σ) vv (fun f a => f (dv a)) ∘ₗ toLevi X S b (fn c π) (dualLeviFunctions σ) {b} ∘ₗ D c (ends X S π {b}) _) x := by
  have h' := isStep c h
  have t : IsCellTrace X S b (cellTr n' n R X S b) := isCellTrace h.lev
  have k := isCocycle_dualTrace c t.cocycle
  have u := hasUnit_dualTrace c t.unit
  rw [mul_comm n'] at k u
  obtain ⟨v, m, bij⟩ := h.shapiro b
  obtain ⟨v', m', -⟩ := h'.shapiro b
  refine (cap_unique h k u).imp fun r H => htpy_cancel v.isDifferentialGraded₂ X.valid_rel.isDifferentialGraded₂ (m.isHom v X.valid_rel) bij ?_
  rw [h.toLevi_comp]
  refine H.trans (.smul (cap_homotopic_of_eq_cup (π' := fun v => vv (Sh.Face.leviVertex b (vx c v))) (isCocycle h k) v valid_levi (fun γ i => ?_) (fun s => ?_) _ fun s _ f a => ?_) valid_levi.isDifferentialGraded₂ r)
  · obtain ⟨w, m, e⟩ := (Sh.Face.mem_par_end b).1 γ.2
    change vv (Sh.Face.leviVertex b (vx c (γ.1 • i))) = (leviSys X S σ).act (Sh.Face.split b γ.1).2 _
    rw [dualVertex_smul, e, map_mul, dl_rad_eq_rad_dw, dl_levi_eq_levi_dv, leviVx_smul ((Sh.Face.mem_par_end b).2 ⟨_, _, rfl⟩)]
    simp [vv, dualVertex_smul, leviDual_apply, leviSys]
  · refine (and_iff_right_of_imp (sup_le_sup_left · _)).2 fun f m a al => m a (Inner₂.mono al (List.forall_mem_append.2 ⟨fun j m => ⟨j, m, le_rfl, le_rfl⟩, ?_⟩))
    exact List.forall_mem_map.2 fun j m => ⟨_, List.mem_map_of_mem m, (fl_vv_leviVx_vx_eq c j).1.ge, (fl_vv_leviVx_vx_eq c j).2.ge⟩
  have a' : (fun a => f (dl c.symm a)) ∈ (parSys X S b (fn c π)).sub (s.map (vx c)) := by
    change _ ∈ ite _ _ _ at a ⊢
    split_ifs at a with sh
    · rw [if_pos (by rwa [← perp_end c, shares_map_dualVertex_iff])]
      exact ⟨comp_groupDual_mem_coef c a.1, fun x k => a.2 _ (perp_end (K := K) (b := b) c.symm ▸ (supp_types c.symm h.lev ∅ _ x).2 k)⟩
    · obtain rfl : f = 0 := a
      exact Submodule.zero_mem _
  have e := LinearMap.congr_fun (h'.toLevi_comp b) (Sys.of _ (s.map (vx c)) fun a => f (dl c.symm a))
  rw [LinearMap.comp_apply, m'.map_of a', List.map_id, id_eq] at e
  simp only [LinearMap.comp_apply]
  rw [m.map_of a, D_of (sys_ends c h.lev _) (m.sub s ‹_› f a), List.map_id, id_eq f, e]
  refine ((isCocycle h' t.cocycle).desc_cap v' valid_levi (isMap_levi.isCo (Sys.isCo_of _)) a').trans ?_
  simp only [cup, endCap_dualTrace, mul_comm n', List.length_map, List.map_take, List.map_drop, List.map_map, comp_def]

variable (k : IsProd p S σ μ π₁ π₂)
include k

theorem endMap_dual (b) : ∃ (r : R) (s : _), IsSwap (D rfl (low X S (fn rfl π₂)) (low X S π₂)) (D rfl (low X S (fn rfl π₁)) (low X S π₁)) s ∧ IsHom 0 s ∧
    Htpy R (-(deg K * (n * n') : ℕ)) (endMap X S b π σ μ π₁ π₂ {b})
      fun x => r • s (endMap X S b (fn c π) (dualLeviFunctions σ) μ.flip (fn rfl π₂) (fn rfl π₁) {b} (D c (ends X S π {b}) _ x)) := by
  have e₁ := sys_symm (sys_low (X := X) (S := S) π₁)
  have e₂ := sys_symm (sys_low (X := X) (S := S) π₂)
  obtain ⟨r, H⟩ := toLevi_dual h c b
  obtain ⟨s, sw, hs⟩ := exists_swap X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (isHom_D e₂ X.valid_sys) (isHom_D e₁ X.valid_sys)
  obtain ⟨z, i, -, o⟩ := exists_eilenbergZilber_map₂ X k
  obtain ⟨z', -, j, o'⟩ := exists_eilenbergZilber_map₂ X (isProd k)
  refine ⟨r, s, sw, hs, (htpy_inv (.tensor X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂) H (k.kunneth X).2.1 ((isProd k).kunneth X).2.1 (isMap_levi.isHom valid_levi valid_levi) hs
    ((((isStep c h).isEquiv_toLevi b).1.comp (isHom_D (sys_ends c h.lev _) X.valid_rel)).cast (by rw [zero_add, mul_comm n'])) i j
    (LinearMap.congr_fun (f := _ ∘ₗ z') (g := z ∘ₗ s) ?_)).congr fun _ => rfl⟩
  refine TensorProduct.curry_injective (Sys.hom_ext fun u a f m => Sys.hom_ext fun v b g l => ?_)
  obtain ⟨i, a⟩ := Nat.exists_eq_add_one.2 (List.length_pos_iff.2 a)
  obtain ⟨j, b⟩ := Nat.exists_eq_add_one.2 (List.length_pos_iff.2 b)
  simp only [TensorProduct.curry_apply, LinearMap.comp_apply]
  rw [sw i j _ (Sys.of_mem (by omega)) _ (Sys.of_mem (by omega)), map_zsmul, D_of e₁ l, D_of e₂ m, o _ _ _ (mem_sub e₁ l) _ (mem_sub e₂ m), o' _ _ _ m _ l,
    Shuffle.map_eilenbergZilber₂, ez_eq_sign_smul_ez_swap, eilenbergZilber_list_map, a, b]
  refine congrArg₂ (· • ez · v u) (neg_one_pow_congr (by simp [parity_simps])) (funext fun t => ?_)
  rw [isMap_levi.map_of (Submodule.mem_sup_left ((isProd k).mem m l)), List.map_map]; rfl

theorem face_dual {ι : Type} [Fintype ι] {Z : Module.End R (ends X S (fn c π) {b}).Ch} {Z₁ : ι → Module.End R (low X S (fn rfl π₁)).Ch}
    {Z₂ : ι → Module.End R (low X S (fn rfl π₂)).Ch} {u : R}
    (H : Htpy R (-(deg K * (n' * n) : ℕ)) (endMap X S b (fn c π) (dualLeviFunctions σ) μ.flip (fn rfl π₂) (fn rfl π₁) {b} ∘ Z)
      (⇑(u • ∑ i, TensorProduct.map (Z₂ i) (Z₁ i)) ∘ endMap X S b (fn c π) (dualLeviFunctions σ) μ.flip (fn rfl π₂) (fn rfl π₁) {b}))
    (hZ : IsHom 0 Z) (h₁ : ∀ i, IsHom 0 (Z₁ i)) (h₂ : ∀ i, IsHom 0 (Z₂ i)) :
    Htpy R (-(deg K * (n * n') : ℕ)) (endMap X S b π σ μ π₁ π₂ {b} ∘ (D c.symm _ (ends X S π {b}) ∘ₗ Z ∘ₗ D c (ends X S π {b}) _))
      (⇑(u • ∑ i, TensorProduct.map (D rfl _ (low X S π₁) ∘ₗ Z₁ i ∘ₗ D rfl (low X S π₁) _) (D rfl _ (low X S π₂) ∘ₗ Z₂ i ∘ₗ D rfl (low X S π₂) _)) ∘
        endMap X S b π σ μ π₁ π₂ {b}) := by
  have hom {N N'} {h : N = N'} {W : Type} [AddCommGroup W] [Module R W] {Ψ : OrdinaryCoefficientSystem N K R W} {Ψ'} (e : sys h Ψ = Ψ') (v : Ψ.Valid) {Z : Module.End R Ψ'.Ch}
    (k : IsHom 0 Z) : IsHom 0 (D h.symm Ψ' Ψ ∘ₗ Z ∘ₗ D h Ψ Ψ') := (isHom_D (sys_symm e) (valid e v)).comp (k.comp (isHom_D e v))
  have e := sys_ends (X := X) (π := π) c h.lev {b}
  obtain ⟨r, s, sw, hs, E⟩ := endMap_dual h c k b
  have dg : IsDifferentialGraded R ((low X S π₁).Ch ⊗[R] (low X S π₂).Ch) := .tensor X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂
  refine htpy_conj dg E (H.cast (by rw [mul_comm n'])) (isHom_D e X.valid_rel) hs (hom e X.valid_rel hZ) (fun _ => D_D (sys_symm e) _) (.smul ?_ dg u) fun x => ?_
  · simp only [LinearMap.coe_sum, Finset.sum_fn]
    exact .sum fun i _ => isHom_map X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (hom (sys_low π₁) X.valid_sys (h₁ i)) (hom (sys_low π₂) X.valid_sys (h₂ i))
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  refine congrArg _ (Fintype.sum_congr _ _ fun i => sw.comm X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (h₂ i) (h₁ i) (fun x => ?_) (fun x => ?_) x) <;>
    rw [LinearMap.comp_apply, LinearMap.comp_apply, D_D (sys_symm (sys_low _))]

end ArtinAllFields.EF.Op.DualOperator
