import Gln.GaussianModel.Arakelov.FlagBundles.SectionSheaf
import Gln.GaussianModel.Arakelov.FlagBundles.CompleteFlags
import Gln.GaussianModel.Arakelov.IntegralModels.LineBundleCombinations
import Gln.GaussianModel.Varieties.WeilCohomology.MainTheorem
import Gln.GaussianModel.Ramanujan.Cycles.Subquotients

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Flag
open RamanujanBound RamanujanBound.Variety Function GaussianCohomology GaussianVarieties GaussianVarieties.Statement GaussianFoundations.Laurent Filter Finset
open CategoryTheory hiding Over Free
open CartesianMonoidalCategory (fst snd)
open Weil (Obj obj image degree toH super ω seg)
open ClassSpace (ord)
open IsNilpotent (exp)
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} {V W : Obj} {X Y : Factor} {I J : Type}
  [Fintype I] [Fintype J] {r n : ℕ} {E : Family X J} {S : System X} {v : X.points Qbar → J → Qbar}

scoped instance instAlgebraRatClQbar {X : Variety Qbar} [X.Projective] [X.IsSmooth] : Algebra ℚ (ClassSpace X R) := .compHom _ (algebraMap ℚ ℝ)

theorem eq_of_iso {X : Variety Qbar} [X.Projective] {B : Type 1} [AddCommGroup B] {l : X.Mod → B} (a : IsAdditive .univ l) {U V : X.Mod} [Module.Finite X.A U] [Module.Finite X.A V]
    (e : U ≅ V) : l U = l V := a.of_isoOn_supp (on_univ _) (on_univ _) e.hom (.of_bijective ⟨(Mod.mono_iff _).1 inferInstance, (Mod.epi_iff _).1 inferInstance⟩)

theorem adams_pull {X Y : Variety Qbar} [X.Projective] [Y.Projective] [X.IsSmooth] [Y.IsSmooth] {B C : Type 1} [AddCommGroup B] [AddCommGroup C] (f : Map Y X) (θ : B →+ C) {l l'}
    (a : IsAdditive .univ l) (b : IsAdditive .univ l') (h : ∀ V : X.Mod, X.Bundle V → θ (l V) = l' (f.pull V)) (m) :
    ∀ V : X.Mod, X.Bundle V → θ (adams^[m] l V) = adams^[m] l' (f.pull V) := by
  induction m generalizing l l' with
  | zero => exact h
  | succ m ih =>
    refine ih (adams_spec a).1 (adams_spec b).1 fun V k => ?_
    have := k.1
    have sum {X : Variety Qbar} [X.Projective] {B : Type 1} [AddCommGroup B] {l : X.Mod → B} (a : IsAdditive .univ l) {V : X.Mod} [Module.Finite X.A V] (u : V ⟶ V) :=
      eq_sub_of_add_eq (a.exact (V.incl u.hom.range) (Mod.toQuot ..) (on_univ _) Subtype.val_injective (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _)).symm
    have c : X.Bundle (Mod.coker (sym V)) := ⟨inferInstance, (k.tensor k).2.of_retract (a := 1) ((sym V).hom.range.liftQ (.id - (2⁻¹ : Qbar) • (sym V).hom) (by
      rintro _ ⟨x, rfl⟩; simp [sym, Mod.tensorComm]; module)) (Submodule.mkQ _) (fun x _ => x.ideal.one_notMem) ((Submodule.mkQ_surjective _).forall.2 fun _ => by simp)⟩
    rw [(adams_spec a).2 V k, (adams_spec b).2 _ (k.pull f), square, square, sum a, map_sub, map_nsmul, map_sub, h _ c, h (V.tensor V) (k.tensor k),
      eq_of_iso b (f.pullCoker _), ← sum b, eq_of_iso b (f.pullTensor V V)]
    congr 2
    refine (image_eq (S := .univ) b (fun _ _ d => b.null (Mod.null_iff _ |>.2 (by simpa using d))) (f.pullTensor V V).hom (f.pullTensor V V).inv
      (fun x => ⟨_, congr(($((f.pullTensor V V).inv_hom_id)).hom x)⟩) (.of_injective ((Mod.mono_iff _).1 inferInstance)) fun x => ?_).symm
    have : (f.pullTensor V V).hom ≫ sym _ = f.pullMap (sym V) ≫ (f.pullTensor V V).hom := f.pull_ext fun z =>
      z.inductionOn (fun u v => by simp [sym, Mod.tensorComm]) (by simp +contextual only [map_add, implies_true])
    exact congr(($((Iso.comp_inv_eq _).2 this)).hom x)

def along (g : V ⟶ W) : ClassSpace W.var R →ₐ[ℝ] ClassSpace V.var R := .ofLinearMap (ClassSpace.pull g.map).toLinearMap (ClassSpace.pull_one _) (ClassSpace.pull_mul _)

variable (R) in
def cl (m : ℕ) (g : W ⟶ obj X) (E : Family X J) : ClassSpace W.var R := adams^[m] (ord R) (sheaf (E <| image g ·))

theorem along_bundle (f : V ⟶ W) (m) {M : W.var.Mod} (b : W.var.Bundle M) : along f (adams^[m] (ord R) M) = adams^[m] (ord R) (f.map.pull M) :=
  adams_pull f.map (along f).toAddMonoidHom (ClassSpace.isAdditive_ord R) (ClassSpace.isAdditive_ord R)
    (fun _ b => have := b.1; ClassSpace.pull_ord_of_acyclic _ .of_finite (RightExact.acyclic_of_flatOn b.2 (Set.mapsTo_univ ..))) m _ b

theorem IsSub.along (h : IsSub E r) (f : V ⟶ W) (g m) : along f (cl R m g E) = cl R m (f ≫ g) E := (along_bundle f m (h.bundle g)).trans
    ((isAdditive_adams (ClassSpace.isAdditive_ord R) m).of_isoOn_supp (on_univ _) (on_univ _) _ (h.exists_pull g f).choose_spec)

variable (R X Y) in
def segCl := AlgEquiv.ofBijective (along (R := R) (seg X Y)) (bijective_iff_has_inverse.2 ⟨_, (Weil.same_seg X Y).inverse⟩)

def pullCl (f : Morphism X Y) : ClassSpace (obj Y).var R →ₐ[ℝ] ClassSpace (obj X).var R := (along (Weil.matrix f)).comp ((segCl R _ Y).symm.toAlgHom.comp (along (snd ..)))

theorem IsSub.pullCl (h : IsSub E r) (f : Morphism Y X) (m) : pullCl f (cl R m (𝟙 _) E) = cl R m (𝟙 _) (E <| f ·) := by
  have b := h.back (Weil.right (Weil.space (Weil.rows f)) X)
  refine (congrArg (Flag.along (Weil.matrix f)) ((segCl R _ X).symm_apply_eq.2 ((h.along (snd ..) (𝟙 _) m).trans (.trans ?_ (b.along (R := R) (seg ..) (𝟙 _) m).symm)))).trans ((b.along ..).trans ?_)
  · simp only [cl, Category.comp_id, Weil.image_seg, Weil.right_pair]
  simp only [cl, ← Weil.right_matrix f, Category.comp_id, Category.id_comp]

variable (γ) in
def Lim (x : ℕ → ClassSpace W.var R) (c : (super γ).H W) : Prop := ∃ a, γ.LimCl x a ∧ toH γ a = c

theorem Lim.unique {x y c d} : Lim γ (W := W) x c → Lim γ y d → (∀ i, x i = y i) → c = d | ⟨_, h, p⟩, ⟨_, k, q⟩, e => by rw [← p, ← q, h.unique k e]

theorem Lim.sum {α : Type} (t : α →₀ ℝ) {x : α → ℕ → ClassSpace W.var R} {c : α → _} (h : ∀ p ∈ t.support, Lim γ (x p) (c p)) :
    Lim γ (fun i => t.sum fun p t => t • x p i) (t.sum fun p t => t • c p) := by
  choose! a l e using h
  exact ⟨_, .sum _ fun p m => (l p m).const_smul _, (map_sum ..).trans (sum_congr rfl fun p m => by rw [map_smul, e p m])⟩

theorem Lim.of_seg {x : ℕ → _} {c} : Lim γ (along (seg X Y) <| x ·) (Weil.Super.H.pull (seg X Y) c) → Lim γ x c := by
  refine fun ⟨a, h, e⟩ => ⟨_, (h.push (seg X Y).map).congr fun i => ?_, Weil.seg_injective γ ?_⟩
  · rw [(div_eq_one_iff_eq (a := (Weil.segre X Y).blocks.volAt (γ.n i)) (γ.volAt_ne (MonoidalCategory.tensorObj (obj X) (obj Y)).S i)).2
      (.trans (by simp [Blocks.volAt, Blocks.vol, Blocks.units, pow_add]) (Blocks.volAt_prod X.blocks Y.blocks (γ.n i)).symm), one_smul]
    exact (Weil.same_seg ..).inverse.1 _
  rw [Weil.pull_toH, ((Weil.same_seg ..).leftInverse γ (by simp [Obj.dim_tensor])).2, e]

theorem Lim.along {x : ℕ → _} {c} (f : V ⟶ W) : Lim γ x c → Lim γ (along f <| x ·) (Weil.Super.H.pull f c) | ⟨_, h, e⟩ => ⟨_, h.pull f.map, by rw [← Weil.pull_toH, e]⟩

theorem Lim.pull {x : ℕ → _} {c} (f : Morphism X Y) (h : Lim γ x c) : Lim γ (pullCl f <| x ·) (Weil.pull γ f c) := by
  refine Lim.along (x := fun i => (segCl R _ Y).symm (Flag.along (snd ..) (x i))) (Weil.matrix f) (.of_seg ?_)
  convert h.along (snd ..) using 2; exacts [(segCl ..).apply_symm_apply _, Weil.seg_pullRight ..]

variable (γ) in
def Rate (x : ClassSpace W.var R) (c : (super γ).H W) : Prop := IsNilpotent x ∧ Lim γ (fun i => (γ.n i : ℝ) • x) c

theorem Rate.sub {x y : ClassSpace W.var R} {c d} : Rate γ x c → Rate γ y d → Rate γ (x - y) (c - d)
  | ⟨m, _, h, p⟩, ⟨n, _, k, q⟩ => ⟨(Commute.all ..).isNilpotent_sub m n, _, (h.sub k).congr fun _ => (smul_sub ..).symm, by rw [map_sub, p, q]⟩

theorem Rate.nsmul {x : ClassSpace W.var R} {c} (n : ℕ) : Rate γ x c → Rate γ (n • x) (n • c)
  | ⟨m, _, h, p⟩ => ⟨m.smul n, _, (h.const_smul n).congr fun _ => by module, by rw [Nat.cast_smul_eq_nsmul, map_nsmul, p]⟩

theorem Rate.pull {x c} (h : Rate γ x c) (f : Morphism X Y) : Rate γ (pullCl f x) (Weil.pull γ f c) := ⟨h.1.map _, by simpa using h.2.pull f⟩

theorem lim_sum {α : Type} {m : Multiset α} {x : α → ClassSpace W.var R} {c : α → _} (h : ∀ p ∈ m, Rate γ (x p) (c p)) (k : ℕ) :
    Lim γ (fun i => (γ.n i : ℝ) ^ k • (m.map (x · ^ k)).sum) (m.map (c · ^ k)).sum := by
  induction m using Multiset.induction with
  | empty => exact ⟨0, by simpa using .zero, by simp⟩
  | cons p m ih =>
    obtain ⟨⟨-, _, a, p⟩, h⟩ := Multiset.forall_mem_cons.1 h; obtain ⟨_, b, q⟩ := ih h
    exact ⟨_, ((a.pow k).add b).congr (by simp [smul_pow]), by simp [p, q]⟩

variable (R X) in
def log : ClassSpace (obj X).var R := ClassSpace.logLine (degree (𝟙 (obj X)))

theorem exp_nsmul {x : ClassSpace W.var R} (h : IsNilpotent x) (n : ℕ) : exp (n • x) = exp x ^ n :=
  n.rec (by simp) fun n e => by rw [succ_nsmul, IsNilpotent.exp_add_of_commute (.all ..) (h.smul n) h, e, pow_succ]

theorem exp_logLine (g : W.var.G) : IsNilpotent (ClassSpace.logLine g : ClassSpace _ R) ∧ exp (ClassSpace.logLine g : ClassSpace _ R) = ClassSpace.twist g 1 := by
  obtain ⟨n, z⟩ := ClassSpace.isNilpotent_chern (R := R) g
  replace z : (ClassSpace.logLine g : ClassSpace _ R) ^ n = 0 := (mul_one _).symm.trans ((ClassSpace.chern_pow_eq_mul ..).symm.trans congr($z 1))
  refine ⟨⟨n, z⟩, ?_⟩
  simp only [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (n := n + W.var.dim + 1) (by omega) z), ClassSpace.twist_eq_sum (n := n + W.var.dim + 1) g (by omega), _root_.sum_apply,
    _root_.smul_apply, ClassSpace.chern_pow_eq_mul, mul_one, inv_natCast_smul_eq ℚ ℝ]

theorem nil_log : IsNilpotent (log R X) := (exp_logLine _).1

theorem logLine_neg (g : W.var.G) : (ClassSpace.logLine (-g) : ClassSpace _ R) = -ClassSpace.logLine g := map_neg (AddMonoidHom.mk' (ClassSpace.logLine (X := W.var) (R := R)) ClassSpace.logLine_add) g

variable (γ X) in
theorem rate_log : Rate γ (log R X) (toH γ (ω γ X)) := ⟨(exp_logLine _).1, _, Weil.lim_ω γ X, rfl⟩

theorem exists_weights (k : ℕ) : ∃ β : ℕ → ℕ →₀ ℝ, (∀ N, ((β N).sum fun m t => t * (2 ^ m) ^ k) = k.factorial) ∧
    ∀ {W : Obj} {x : ClassSpace W.var R}, IsNilpotent x → ∀ᶠ N in atTop, ((β N).sum fun m t => t • exp x ^ 2 ^ m) = x ^ k := by
  have this (N) : ∃ β : ℕ →₀ ℝ, ∀ j ≤ N + k, (β.sum fun m t => t * (2 ^ m) ^ j) = if j = k then (k.factorial : ℝ) else 0 := by
    obtain ⟨c, -, e⟩ := Statement.exists_moments (fun _ : Unit => Set.infinite_univ.image (pow_right_injective₀ (two_pos (α := ℝ)) (by simp)).injOn) (N + k)
      fun m => if m () = k then k.factorial else 0
    exact ⟨c.mapDomain (· ()), fun j l => by simpa [Finsupp.sum_mapDomain_index, add_mul] using e (.single () j) (by simpa)⟩
  choose β e using this
  refine ⟨β, by simp [e], fun {_ x} ⟨n, z⟩ => (eventually_ge_atTop n).mono fun N l => ?_⟩
  have this (m) : exp x ^ 2 ^ m = ∑ j ∈ range (N + k + 1), ((2 ^ m) ^ j : ℝ) • (j.factorial : ℝ)⁻¹ • x ^ j := by
    rw [← exp_nsmul ⟨n, z⟩, IsNilpotent.exp_eq_sum (k := N + k + 1) (by rw [smul_pow, pow_eq_zero_of_le (by omega) z, smul_zero])]
    exact sum_congr rfl fun j _ => by rw [inv_natCast_smul_eq ℚ ℝ, smul_pow]; module
  simp only [this, Finsupp.sum, smul_sum, smul_smul (β N _)] at e ⊢
  rw [sum_comm, sum_congr rfl fun j m => by rw [← sum_smul, e N j (mem_range_succ_iff.1 m)]]; simp [smul_smul, Nat.factorial_ne_zero]

theorem eventually_sum {α : Type} {m : Multiset α} {x : α → ClassSpace W.var R} {w : ℕ → ℕ →₀ ℝ} {k : ℕ} (h : ∀ p ∈ m, ∀ᶠ N in atTop, ((w N).sum fun j t => t • exp (x p) ^ 2 ^ j) = x p ^ k) :
    ∀ᶠ N in atTop, ((w N).sum fun j t => t • (m.map fun p => exp (x p) ^ 2 ^ j).sum) = (m.map (x · ^ k)).sum := (m.finite_toSet.eventually_all.2 h).mono fun _ e => by
  simp only [← Multiset.map_congr rfl e, Finsupp.sum, Multiset.sum_map_sum, Multiset.smul_sum, Multiset.map_map]; rfl

theorem exp_cancel {x y : ClassSpace W.var R} (a : IsNilpotent x) (b : IsNilpotent y) (e : exp (-x) = exp (-y)) : exp x = exp y :=
  a.neg.isUnit_exp.mul_right_cancel (by rw [a.exp_mul_exp_neg_self, e, b.exp_mul_exp_neg_self])

theorem exists_matrix {w : X.points Qbar → I → Qbar} (h : ∀ i, (w · i) ∈ ent v) : ∃ N : Matrix I J ℤ, ∃ c ≠ (0 : Qbar), ∀ x, (N.map (↑)).mulVec (v x) = c • w x := by
  choose M e using fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (h i)
  obtain ⟨c, k⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) M.uncurry
  choose N k using k
  refine ⟨.of N.curry, c.1, by simp, fun x => funext fun i => ?_⟩
  replace k (p) : (N p : Qbar) = c.1 * M p.1 p.2 := by simpa using! congrArg (Rat.cast (K := Qbar)) (k p)
  simp [← congrFun (e i) x, Matrix.mulVec, dotProduct, k, mul_sum, Rat.smul_def, mul_assoc]

theorem Over.exists_arrow {φ : X.points Qbar → (J → Qbar) →ₗ[Qbar] I → Qbar} (h : Over (linear X ^ n) φ) :
    ∃ M : Arrow X J I, M.deg = n ∧ ∀ x, (M.at x).ker = (φ x).ker ∧ ∀ E, Submodule.map (M.at x) E = E.map (φ x) := by
  classical
  choose A d e using fun p : I × J => mem_pow.1 (h.column p.2 (mem_ent _ p.1))
  obtain ⟨c, z, G, q⟩ := exists_multiple A
  refine ⟨⟨n, .of G.curry, fun _ _ => .of_map (algebraMap ℤ ℚ).injective_int (q _ ▸ zsmul_mem (K := MvPolynomial.homogeneousSubmodule ..) (d _) c)⟩, rfl, fun x => ?_⟩
  rw [show Arrow.at _ x = (c : Qbar) • φ x from (Pi.basisFun ..).ext fun j => funext fun i => (Statement.valueAt_apply ..).trans (by
    simp [Pi.single_apply, ← MvPolynomial.aeval_map_algebraMap ℚ _ (G _), q, e, -algebraMap_int_eq])]
  simp [LinearMap.ker_smul, Submodule.map_smul, z]

theorem sheaf_bot {B : Type 1} [AddCommGroup B] {l : W.var.Mod → B} (a : IsAdditive .univ l) : l (sheaf (J := J) fun _ => ⊥) = 0 :=
  a.null fun s => (Subtype.ext (vec_ext fun w => (vec_mem s.2 w).trans (map_zero _).symm) : s = 0) ▸ zero_mem _

theorem IsLine.ord_adams {V : W.var.Mod} (h : IsLine V) (m) : Flag.adams^[m] (ord R) V = ord R V ^ 2 ^ m := by
  induction m generalizing V with
  | zero => simp
  | succ m ih =>
    have := h.1.1
    rw [iterate_succ_apply', h.adams (isAdditive_adams (ClassSpace.isAdditive_ord R) m), ih h.tensor, ← ClassSpace.ord_mul_bundle .of_finite h.1]; ring

theorem cl_top (m) (g : W ⟶ obj X) : cl R m g (⊤ : Family X J) = Fintype.card J := by
  have a := isAdditive_adams (ClassSpace.isAdditive_ord (X := W.var) R) m
  rw [cl, a.of_isoOn_supp (on_univ _) (on_univ _) (Mod.incl ..) (.of_bijective ⟨Subtype.val_injective, fun s => ⟨⟨s, IsSub.top.mem_sections.2 fun _ => trivial⟩, rfl⟩⟩),
    a.pi fun _ => on_univ _, IsLine.ord_adams ⟨bundle_of_flat (M := W.var.A), fun x => ⟨1, x.ideal.one_notMem, (1 : W.var.A), fun v => ⟨v, mul_comm (G := W.var.A) ..⟩⟩⟩]
  simp [ClassSpace.ord_O]

theorem IsSub.exists_unimodular (h : IsSub E 1) (g : W ⟶ obj X) (x : W.var.Point) : ∃ (u : sheaf (E <| image g ·)) (j : _), u.1 j ∉ x.ideal := by
  obtain ⟨w, l, -⟩ := x.exists_coords_ne x.ideal.one_notMem
  obtain ⟨I, _, M, e⟩ := h.2
  obtain ⟨j, i, z⟩ : ∃ j i, MvPolynomial.aeval (image g w).1.rep (M.val j i) ≠ 0 := by
    by_contra! z; exact Submodule.one_le_finrank_iff.1 (h.1 _).ge ((e _).symm.trans (LinearMap.range_eq_bot.2 (LinearMap.ext fun _ => funext fun _ =>
      (Statement.valueAt_apply (image g w).1.rep ..).trans (by simp [z]))))
  classical
  obtain ⟨t, n, q⟩ := exists_scalar g w
  let u : sheaf (E <| image g ·) := ⟨M.hom g (Pi.single i 1), h.mem_sections.2 fun w => have ⟨_, _, q⟩ := exists_scalar g w; M.vec_hom q _ ▸ Submodule.smul_mem _ _ (e _ ▸ ⟨_, rfl⟩)⟩
  exact ⟨u, j, fun m => mul_ne_zero (pow_ne_zero _ n) z ((q (M.homogeneous j i)).symm.trans (core_le (l (by simpa [u, Arrow.hom] using m))))⟩

theorem IsSub.minor (h : IsSub E 1) (g : W ⟶ obj X) (s u : sheaf (E <| image g ·)) (j) : (show W.var.A from s.1 j) • u = (show W.var.A from u.1 j) • s := by
  refine Subtype.ext (vec_ext fun w => ?_)
  obtain ⟨v, -, k⟩ := h.exists_line
  obtain ⟨a, p⟩ := Submodule.mem_span_singleton.1 ((k _).le (vec_mem u.2 w)); obtain ⟨b, q⟩ := Submodule.mem_span_singleton.1 ((k _).le (vec_mem s.2 w))
  refine ((vec w).map_smulₛₗ ..).trans (.trans (?_ : vec w s.1 j • _ = vec w u.1 j • _) ((vec w).map_smulₛₗ ..).symm)
  simp only [← p, ← q, Pi.smul_apply]; module

theorem IsSub.isLine (h : IsSub E 1) (g : W ⟶ obj X) (d) : IsLine ((sheaf (E <| image g ·)).twist d) :=
  ⟨h.bundle g, fun x => have ⟨u, j, n⟩ := h.exists_unimodular g x; ⟨_, n, u, fun s => ⟨_, h.minor g s u j⟩⟩⟩

theorem IsSub.cl_map (h : IsSub E r) (M : Arrow X J I) {G : Family X I} (k : IsSub G r) (e : ∀ x, (E x).map (M.at x) = G x) (g : W ⟶ obj X) :
    cl R 0 g E = ClassSpace.twist (M.deg • degree g) (cl R 0 g G) := by
  obtain rfl := funext e
  have this (x) : E x ⊓ (M.at x).ker = ⊥ := Submodule.finrank_eq_zero.1 (by linarith [finrank_parts (E x) (M.at x), h.1 x, k.1 x])
  exact (h.sheaf_add g M k (ClassSpace.isAdditive_ord R)).trans (by rw [funext (this <| image g ·), sheaf_bot (ClassSpace.isAdditive_ord R), zero_add, ← ClassSpace.twist_ord]; rfl)

theorem cl_linear (g : W ⟶ obj X) : cl R 0 g (Qbar ∙ ·.1.rep) = ClassSpace.twist (-degree g) 1 := by
  have := IsSub.top.cl_map (R := R) (J := Unit) ⟨1, .of fun j _ => .X j, fun _ _ => MvPolynomial.isHomogeneous_X ..⟩ (.line Free.linear)
    (fun x => (Submodule.map_top _).trans ((Matrix.range_mulVecLin _).trans (by simp [Set.range_unique]; congr; ext; simp))) g
  simpa [cl_top, ClassSpace.twist_twist] using congrArg (ClassSpace.twist (-degree g)) this.symm

variable (S) in
def Gives (f : Morphism X Y) : Prop := ∃ t : X.points Qbar → Qbar, (∀ x, t x ≠ 0) ∧ ∀ j, (fun x => t x * (f x).1.rep j) ∈ S

theorem cl_morphism (f : Morphism X Y) : cl R 0 (𝟙 _) (fun x => Qbar ∙ (f x).1.rep) = exp (-pullCl f (log R Y)) := by
  rw [← (IsSub.line Free.linear).pullCl f, cl_linear, ← (exp_logLine _).2, (exp_logLine _).1.map_exp, ← map_neg]
  congr 2; exact logLine_neg _

theorem Gives.cl {f : Morphism X Y} (h : Gives (ent v) f) (free : Free (ent v)) : cl R 0 (𝟙 _) (Qbar ∙ v ·) = exp (-pullCl f (log R Y)) := by
  obtain ⟨t, n, h⟩ := h
  obtain ⟨N, c, z, e⟩ := exists_matrix (w := fun x => t x • (f x).1.rep) h
  rw [(IsSub.line free).cl_map ⟨0, N.map .C, fun _ _ => MvPolynomial.isHomogeneous_C ..⟩ ((IsSub.line Free.linear).back f) fun x => ?_, cl_morphism]; · simp
  rw [Submodule.map_span, Set.image_singleton, ← Submodule.span_singleton_smul_eq (mul_ne_zero z (n x)).isUnit (f x).1.rep, mul_smul, ← e]
  simp [Arrow.at, Statement.valueAt, Function.comp_def]

theorem Chain.cl {m} (h : Chain ⊥ E m) {n : System X → ℕ} {f : System X → Σ Y, Morphism X Y} (plain : ∀ p ∈ m, p.1 = linear X ^ n p.1 ∧ Gives p.2 (f p.2).2) (k) :
    cl R k (𝟙 _) E = (m.map fun p => exp (n p.1 • log R X - pullCl (f p.2).2 (log R _)) ^ 2 ^ k).sum := by
  have a := isAdditive_adams (ClassSpace.isAdditive_ord (X := (obj X).var) R) k
  induction h with
  | refl => exact sheaf_bot a
  | @step E G m S T _ s ih =>
    obtain ⟨⟨p : S = _, g⟩, rest⟩ := Multiset.forall_mem_cons.1 plain
    obtain ⟨_, _, φ, v, rfl, o, e⟩ := s.out; obtain ⟨_, -, b⟩ := s.sub
    obtain ⟨M, d, q⟩ := (p ▸ o).exists_arrow
    simp only [← (q _).1, ← (q _).2] at e
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih rest, Flag.cl, b.sheaf_add _ M (s := 1) (by simpa only [e] using IsSub.line s.right) a, add_comm, funext fun w => (e (image (𝟙 _) w)).1, funext fun w => (e (image (𝟙 _) w)).2,
      ((IsSub.line s.right).isLine ..).ord_adams, ← ClassSpace.twist_ord]
    refine congrArg (· ^ _ + _) ((congrArg _ (g.cl s.right)).trans ?_)
    rw [sub_eq_add_neg, IsNilpotent.exp_add_of_commute (.all ..) (nil_log.smul _) (nil_log.map _).neg, ← Nat.cast_smul_eq_nsmul ℝ _ (log R X), log.eq_1 R X, ← ClassSpace.logLine_nsmul,
      (exp_logLine _).2, ClassSpace.twist_mul, one_mul, d]

theorem sum_pow_eq {α β : Type} {m : Multiset α} {n : Multiset β} {x : α → ClassSpace W.var R} {y : β → _} {c : α → _} {d : β → _}
    (h : ∀ p ∈ m, Rate γ (x p) (c p)) (k : ∀ p ∈ n, Rate γ (W := W) (y p) (d p))
    (e : ∀ j, (m.map (exp <| x ·) |>.map (· ^ 2 ^ j)).sum = (n.map (exp <| y ·) |>.map (· ^ 2 ^ j)).sum) (j : ℕ) : (m.map (c · ^ j)).sum = (n.map (d · ^ j)).sum := by
  obtain ⟨w, -, q⟩ := exists_weights (R := R) j
  obtain ⟨N, a, b⟩ := ((eventually_sum (w := w) fun p i => q (h p i).1).and (eventually_sum (w := w) fun p i => q (k p i).1)).exists
  simp only [Multiset.map_map, Function.comp_def] at e
  exact (lim_sum h j).unique (lim_sum k j) fun _ => by simp only [← a, ← b, e]

variable (γ) in
def chern (f : Σ Y, Morphism X Y) := Weil.pull γ f.2 (toH γ (ω γ _))

variable (γ) in
@[irreducible] def chernΛ (f : Σ Y, Morphism X Y) : Λ (X.blocks.var Qbar) γ := ((rate_log γ _).pull f.2).2.choose

unseal chernΛ in
@[simp] theorem toH_chernΛ (f : Σ Y, Morphism X Y) : toH γ (W := obj X) (chernΛ γ f) = chern γ f := ((rate_log γ _).pull f.2).2.choose_spec.2

unseal chernΛ in
theorem lim_chernΛ (f : Σ Y, Morphism X Y) : γ.LimCl (fun i => (γ.n i : ℝ) • pullCl f.2 (log R _)) (chernΛ γ f) := ((rate_log γ _).pull f.2).2.choose_spec.1

theorem chern_ident : chern γ ⟨_, Weil.ident X⟩ = toH γ (ω γ X) := Weil.pull_ident γ _

theorem Gives.chern_eq {f g : Σ Y, Morphism X Y} (h : Gives (ent v) f.2) (k : Gives (ent v) g.2) (free : Free (ent v)) : chern γ f = chern γ g := by
  simpa using! sum_pow_eq (m := {f}) (n := {g}) (fun f _ => (rate_log γ _).pull f.2) (fun f _ => (rate_log γ _).pull f.2) (fun _ => by
    simpa using congrArg (· ^ _) (exp_cancel (nil_log.map _) (nil_log.map _) ((h.cl (R := R) free).symm.trans (k.cl free)))) 1

theorem chern_segre (X Y) : chern γ ⟨_, Weil.left X Y⟩ = toH γ (ω γ _) - chern γ ⟨_, Weil.right X Y⟩ := by
  suffices exp (pullCl (Weil.left X Y) (log R _)) = exp (log R _ - pullCl (Weil.right X Y) (log R _)) by
    simpa using! sum_pow_eq (m := {()}) (n := {()}) (fun _ _ => (rate_log γ _).pull (Weil.left X Y)) (fun _ _ => (rate_log γ _).sub ((rate_log γ _).pull (Weil.right X Y))) (by simp [this]) 1
  have key {Z} (f : Morphism _ Z) (g) (e : ∀ w, f (image (seg X Y) w) = image g w) : along (seg X Y) (exp (-pullCl f (log R Z))) = ClassSpace.twist (-degree g) 1 := by
    rw [← cl_morphism, ((IsSub.line Free.linear).back f).along, ← cl_linear]; simp only [cl, Category.comp_id, e]
  have nil {X} := (rate_log γ X).1
  refine ((nil.map (pullCl (Weil.left X Y))).neg.isUnit_exp).mul_right_cancel ((nil.map _).exp_mul_exp_neg_self.trans ((segCl R X Y).injective ?_))
  rw [sub_eq_add_neg, IsNilpotent.exp_add_of_commute (.all ..) nil (nil.map _).neg]
  change along _ _ = along _ _
  rw [map_one, map_mul, map_mul, key _ (snd ..) (by simp [Weil.image_seg]), key _ (fst ..) (by simp [Weil.image_seg]), log, (exp_logLine _).2]
  have := (Weil.map_degree (seg X Y) (𝟙 _)).trans (Weil.degree_seg X Y (𝟙 _))
  simp only [Category.id_comp] at this
  simp [this, along, ClassSpace.pull_twist, ClassSpace.twist_mul, ClassSpace.twist_twist]

theorem Chain.sum_pow {m} (h : Chain (⊥ : Family X J) ⊤ m) {n : System X → ℕ} {f : System X → Σ Y, Morphism X Y} (plain : ∀ p ∈ m, p.1 = linear X ^ n p.1 ∧ Gives p.2 (f p.2).2)
    (k : ℕ) : (m.map fun p => (n p.1 • toH γ (ω γ X) - chern γ (f p.2)) ^ k).sum = Fintype.card J * 0 ^ k := by
  simpa using! sum_pow_eq (m := m) (n := (univ : Finset J).1) (fun p _ => ((rate_log γ X).nsmul (n p.1)).sub ((rate_log γ _).pull (f p.2).2)) (fun _ _ => (rate_log γ X).nsmul 0)
    (fun j => by simpa using (h.cl (R := R) plain j).symm.trans (cl_top ..)) k

end Arakelov.Flag
