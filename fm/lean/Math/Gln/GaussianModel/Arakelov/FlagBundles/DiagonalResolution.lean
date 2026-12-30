import Gln.GaussianModel.Arakelov.FlagBundles.DiagonalWeight
import Gln.GaussianModel.Arakelov.IntegralModels.InvertibleIdeals

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Flag
open RamanujanBound RamanujanBound.Variety Function GaussianCohomology GaussianVarieties GaussianFoundations.Laurent Finset
open CategoryTheory hiding Over Free
open CartesianMonoidalCategory (fst snd lift)
open scoped MonoidalCategory
open Weil (Obj obj seg segre form degree value)
open ClassSpace (ord chi)
open MvPolynomial (aeval IsHomogeneous monomial)
open Module (finrank)
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {V W : Obj} {X : Factor} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem exists_solutions {C : Set (X.Var → Qbar)} (conj : ∀ v ∈ C, ∀ φ : Qbar →ₐ[ℚ] Qbar, (φ <| v ·) ∈ C) (Q : Matrix K J (MvPolynomial X.Var ℤ)) :
    ∃ (I : Type) (_ : Fintype I) (M : Arrow X I J), (∀ v ∈ C, ∀ i k, ∑ j, aeval v (Q k j) * aeval v (M.val j i) = 0) ∧
      ∀ n (p : J → MvPolynomial X.Var Qbar), (∀ j, (p j).IsHomogeneous n) → (∀ v ∈ C, ∀ k, ∑ j, aeval v (Q k j) * aeval v (p j) = 0) →
        ∀ l, (MvPolynomial.X l ^ M.deg : MvPolynomial X.Var Qbar) • p ∈ Submodule.span (MvPolynomial X.Var Qbar) (.range fun i j => (M.val j i).map (algebraMap ℤ Qbar)) := by
  classical
  obtain ⟨s, sub, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial X.Var ℤ)
    {p : J → MvPolynomial X.Var ℤ | (∃ n, ∀ j, (p j).IsHomogeneous n) ∧ ∀ v ∈ C, ∀ k, ∑ j, aeval v (Q k j) * aeval v (p j) = 0}).1 (IsNoetherian.noetherian _)
  choose d hom using fun p : s => (sub p.2).1
  obtain ⟨N, le⟩ := Finite.exists_le d
  refine ⟨s × X.Var, inferInstance, ⟨N, .of fun j p => .X p.2 ^ (N - d p.1) * p.1.1 j, fun j p => by simpa [le] using (MvPolynomial.isHomogeneous_X_pow p.2 (N - d p.1)).mul (hom p.1 j)⟩,
    fun v m i k => by simp [mul_left_comm (aeval v (Q k _)), ← mul_sum, (sub i.1.2).2 v m], fun n p h z l => ?_⟩
  generalize eq : Submodule.span (M := J → MvPolynomial X.Var Qbar) (MvPolynomial X.Var Qbar) _ = T
  have int {q} (m : q ∈ Submodule.span (MvPolynomial X.Var ℤ) (s : Set (J → _))) : (fun j => MvPolynomial.X l ^ N * MvPolynomial.map (algebraMap ℤ Qbar) (q j)) ∈ T := by
    induction m using Submodule.span_induction with
    | mem q m => exact Set.mem_of_eq_of_mem (funext fun _ => by simp [← mul_assoc, ← pow_add, le]) (T.smul_mem (.X l ^ d ⟨q, m⟩) (eq.le (Submodule.subset_span ⟨(⟨q, m⟩, l), rfl⟩)))
    | zero => exact Set.mem_of_eq_of_mem (funext (by simp)) T.zero_mem
    | add _ _ _ _ a b => simpa [mul_add] using! T.add_mem a b
    | smul c _ _ a => simpa [mul_left_comm _ (MvPolynomial.map _ c)] using! T.smul_mem (c.map (algebraMap ..)) a
  let B := Module.Free.chooseBasis ℚ Qbar
  let q (i j) := ∑ m ∈ (p j).support, monomial m (B.repr ((p j).coeff m) i)
  let U := (univ.sigma (p · |>.support)).biUnion fun t => (B.repr ((p t.1).coeff t.2)).support
  rw [show p = ∑ i ∈ U, B i • fun j => (q i j).map (algebraMap ℚ Qbar) from funext fun j => by
    simp only [Finset.sum_apply, Pi.smul_apply, q, map_sum, smul_sum, MvPolynomial.map_monomial, MvPolynomial.smul_monomial]
    refine (p j).as_sum.trans (.trans (sum_congr rfl fun m k => ?_) sum_comm)
    rw [← map_sum]; congr 1
    exact (B.linearCombination_repr _).symm.trans ((Finsupp.sum_of_support_subset _ (s := U) (fun _ h => mem_biUnion.2 ⟨⟨j, m⟩, mem_sigma.2 ⟨mem_univ _, k⟩, h⟩) _ (by simp)).trans
      (by simp [Algebra.smul_def, mul_comm])), smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨c, ne, G, g⟩ := exists_multiple (q i)
  refine Set.mem_of_eq_of_mem (funext fun j => ?_) (T.smul_of_tower_mem (B i / c) (int (q := G) (e.le (Submodule.subset_span ⟨⟨n, fun j => ?_⟩, fun v m k => ?_⟩))))
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_smul_comm]; congr 1; ext m
    have := congrArg (fun f => (f.coeff m : Qbar)) (g j); simp [MvPolynomial.coeff_map, -zsmul_eq_mul] at this ⊢; simp [this]; field_simp
  · exact .of_map (algebraMap ℤ ℚ).injective_int (g j ▸ zsmul_mem (K := MvPolynomial.homogeneousSubmodule ..)
      (sum_mem fun m k => MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (h j (MvPolynomial.mem_support_iff.1 k))) c)
  have := sum_eq_zero_of_conj (AlgebraicClosure.isAlgebraic ℚ) (s := univ.sigma (p · |>.support)) (c := fun t => (p t.1).coeff t.2) (x := fun t => aeval v (Q k t.1) * ∏ a, v a ^ t.2 a)
    (B.coord i) fun φ => .trans (by simp [sum_sigma, Weil.map_aeval_int φ, MvPolynomial.eval_eq', mul_sum, mul_left_comm, -MvPolynomial.map_aeval]) (z _ (conj v m φ) k)
  refine .trans ?_ (smul_eq_zero_of_right c this)
  simp only [← MvPolynomial.aeval_map_algebraMap ℚ v (G _), g, map_zsmul, q, map_sum, sum_sigma, smul_sum, mul_sum]
  congr! 2; simp [MvPolynomial.aeval_monomial, Rat.smul_def]; ring

theorem exists_conj (w : (obj X).Pt) (φ : Qbar →ₐ[ℚ] Qbar) : ∃ v, value (𝟙 _) v = (φ <| value (𝟙 _) w ·) :=
  Weil.exists_pt (by simpa using Weil.exists_value (𝟙 _) w) fun f m => by rw [← Weil.map_aeval_int φ, Weil.aeval_value_eq_zero _ w f m, map_zero]

theorem vec_surjective (v : W.Pt) : Surjective (vec (J := J) v) := fun x => ⟨fun j => algebraMap Qbar W.var.A (x j), funext fun _ => v.eval.commutes _⟩

theorem quot_eq {B : Type 1} [AddCommGroup B] {l : W.var.Mod → B} (a : IsAdditive .univ l) (M : W.var.Mod) [Module.Finite W.var.A M] (N) [M.Homog N] : l (M.quot N) = l M - l (M.sub N) :=
  eq_sub_of_add_eq' (a.exact (M.incl N) (Mod.toQuot ..) (on_univ _) Subtype.val_injective (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _)).symm

theorem twist_twist (M : W.var.Mod) (g h) : (M.twist g).twist h = M.twist (g + h) := by unfold Mod.twist; congr 1; ext d : 1; exact congrArg M.deg (by abel)

theorem twist_zero (M : W.var.Mod) : M.twist 0 = M := by cases M; simp [Mod.twist]

structure Models (g : W ⟶ obj X) : Prop where
  onto : Surjective (Weil.image g)
  conj (w) (φ : Qbar →ₐ[ℚ] Qbar) : (φ <| value g w ·) ∈ Set.range (value g)
  forms (v : W.Pt) (d) : ∃ (t : _) (n : _), v.eval t ≠ 0 ∧ ∀ a ∈ W.var.deg d, ∃ f, IsHomogeneous (R := Qbar) f n ∧ aeval (form g) f = t * a

variable {g : W ⟶ obj X}

theorem exists_isoOn {U P : W.var.Mod} {d} (u : U ⟶ P.twist d) (N) [P.Homog N] (le : ∀ s, u s ∈ N)
    (h : ∀ (x : W.var.Point) d, ∀ s ∈ P.deg d, s ∈ N → ∃ a ∉ x.ideal, ∃ y, u y = a • s) : ∃ φ : Mod.coker u ⟶ (P.quot N).twist d, W.var.IsoOn .univ φ.hom :=
  have le : u.hom.range ≤ N := Set.range_subset_iff.2 le
  ⟨⟨Submodule.factor le, fun ⟨s, m, e⟩ => ⟨s, m, by subst e; rfl⟩⟩, .mk (injOn_iff.2 fun x _ => (Submodule.mkQ_surjective _).forall.2 fun _ m =>
    P.le_of_homog (S := N) (T := (x.killed _).comap u.hom.range.mkQ) (fun d s k m => (h x d s k m).imp fun _ => And.imp_right (Submodule.Quotient.mk_eq_zero u.hom.range).2)
      ((Submodule.Quotient.mk_eq_zero _).1 m)) (.of_surjective (Submodule.factor_surjective le))⟩

theorem exists_presentation (full : Models g) (u : V ⟶ W) (conj : ∀ w (φ : Qbar →ₐ[ℚ] Qbar), (φ <| value (u ≫ g) w ·) ∈ Set.range (value (u ≫ g))) (Q : Arrow X J K)
    (N : Submodule _ (vectors W J)) [(vectors W J).Homog N] (h : ∀ d, ∀ s ∈ (vectors W J).deg d, s ∈ N ↔ ∀ w : V.Pt, vec (w.map u.map) (Q.hom g s) = 0) :
    ∃ (I : Type) (_ : Fintype I) (M : Arrow X I J) (φ : Mod.coker (M.hom g) ⟶ ((vectors W J).quot N).twist (M.deg • degree g)), W.var.IsoOn .univ φ.hom := by
  classical
  obtain ⟨I, _, M, z, gen⟩ := exists_solutions (Set.forall_mem_range.2 conj) Q.val
  let θ := aeval (R := Qbar) (form g)
  have iff {n} {p : J → _} (d : ∀ j, IsHomogeneous (p j) n) : (θ <| p ·) ∈ N ↔ ∀ v ∈ Set.range (value (u ≫ g)), ∀ k, ∑ j, aeval v (Q.val k j) * aeval v (p j) = 0 :=
    (h (n • degree g) (θ <| p ·) (Mod.mem_pi.2 fun j => Weil.aeval_mem (Weil.form_mem g) (d j))).trans <| .trans (forall_congr' fun w => funext_iff.trans <| forall_congr' fun k =>
      ((map_sum (w.map u.map).eval ..).trans (sum_congr rfl fun j _ => (map_mul ..).trans congr($(Weil.map_aeval_int ..) * $(MvPolynomial.comp_aeval_apply ..)))).congr_left)
        (by rw [Set.forall_mem_range]; rfl)
  have col (i) : (fun j => θ ((M.val j i).map (algebraMap ..))) = (M.val.map (aeval (form g))).col i := funext fun _ => MvPolynomial.aeval_map_algebraMap ..
  have le := (Matrix.range_mulVecLin (M.val.map (aeval (form g)))).trans_le ((Submodule.span_le (p := N)).2 (Set.range_subset_iff.2 fun i =>
    col i ▸ (iff fun j => (M.homogeneous j i).map _).2 (by simpa only [MvPolynomial.aeval_map_algebraMap] using (z · · i))))
  refine ⟨I, ‹_›, M, exists_isoOn _ N (fun s => le ⟨s, rfl⟩) fun x d s k m => ?_⟩
  obtain ⟨v, near⟩ := exists_near x
  obtain ⟨t, n, a, all⟩ := full.forms v d; obtain ⟨l, c⟩ := Weil.exists_value g v
  choose f hom eq using fun r => all _ (Mod.mem_pi.1 k r)
  refine ⟨form g l ^ M.deg * t, near (by simp [a, c]), ?_⟩
  obtain ⟨y, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (gen _ f hom ((iff hom).1 (funext eq ▸ N.smul_mem t m)) l)
  refine ⟨(θ <| y ·), funext fun r => .trans ?_ (congr(θ ($e r)).trans (by simp [eq, θ, mul_assoc]))⟩
  rw [Finset.sum_apply, map_sum]; exact sum_congr rfl fun i _ => (mul_comm ..).trans ((congrArg _ (congrFun (col i) r).symm).trans (map_mul θ ..).symm)

def rankAt (v : W.Pt) : ClassSpace W.var R →+ ℝ := chi.toAddMonoidHom.comp (ClassSpace.pull v.fromPoint).toAddMonoidHom

theorem rankAt_twist (v : W.Pt) (M : W.var.Mod) (g) : rankAt v (ord R (M.twist g)) = rankAt v (ord R M) := by simp [rankAt, ← ClassSpace.twist_ord, ClassSpace.pull_twist, show v.fromPoint.deg g = 0 from rfl]

theorem rankAt_quot (v : W.Pt) (N : Submodule _ (vectors W J)) [(vectors W J).Homog N] (b : W.var.FlatOn .univ ((vectors W J).quot N)) {E : Submodule Qbar (J → Qbar)}
    (e : vec (J := J) v '' N = E) : rankAt v (ord R ((vectors W J).quot N)) + finrank Qbar E = Fintype.card J := by
  classical
  let φ : v.fromPoint.pull ((vectors W J).quot N) →ₗ[Qbar] _ := v.fromPoint.descLin (N.mapQ E (vec v) fun s m => e.le ⟨s, m, rfl⟩)
  let π := (v.fromPoint.toPull ((vectors W J).quot N)).comp N.mkQ
  have val (s) : φ (π s) = E.mkQ (vec v s) := v.fromPoint.descLin_toPull ..
  have all : Surjective π := fun z => by
    induction z using Map.Pull.induction with
    | of m => obtain ⟨s, rfl⟩ := N.mkQ_surjective m; exact ⟨s, rfl⟩
    | add _ _ p q => obtain ⟨s, rfl⟩ := p; obtain ⟨t, rfl⟩ := q; exact ⟨_, map_add ..⟩
    | smul c _ p => obtain ⟨s, rfl⟩ := p; exact ⟨algebraMap Qbar W.var.A c • s, (π.map_smulₛₗ ..).trans congr($(v.eval.commutes c) • _)⟩
  have bij : Bijective φ := ⟨(injective_iff_map_eq_zero _).2 (all.forall.2 fun s z => by
    obtain ⟨t, m, k⟩ := e.ge ((Submodule.Quotient.mk_eq_zero _).1 ((val s).symm.trans z))
    refine .trans (b := π t) ?_ ((congrArg (v.fromPoint.toPull ((vectors W J).quot N)) ((Submodule.Quotient.mk_eq_zero _).2 m)).trans (map_zero _))
    rw [pi_eq_sum_univ (R := W.var.A) s, pi_eq_sum_univ (R := W.var.A) t]; simp only [map_sum, π.map_smulₛₗ]; exact sum_congr rfl fun j _ => congrArg (· • _) (congrFun k j).symm),
    (E.mkQ_surjective.comp (vec_surjective v)).forall.2 fun s => ⟨_, val s⟩⟩
  change chi (ClassSpace.pull _ _) + _ = _
  rw [ClassSpace.pull_ord_of_acyclic _ .of_finite (RightExact.acyclic_of_flatOn b (Set.mapsTo_univ ..)), ClassSpace.chi_ord .of_finite, (good_point _ _).euler,
    top_unique (a := Mod.deg _ 0) fun x _ => Mod.induction _ (fun _ _ => id) (fun _ _ => add_mem) x, finrank_top, (LinearEquiv.ofBijective φ bij).finrank_eq]
  exact mod_cast E.finrank_quotient_add_finrank.trans (by simp)

variable (R g) in
def bundles : Submodule ℝ (ℕ → ClassSpace W.var R) := .span ℝ (.range fun E : Σ n r, {E : Family X (Fin n) // IsSub E r} => (cl R · g E.2.2.1))

theorem IsSub.mem_bundles {E : Family X J} {r} (h : IsSub E r) (k : ℕ) :
    (fun m => adams^[m] (ord R) ((sheaf (E <| Weil.image g ·)).twist (-(k • degree g)))) ∈ bundles R g := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (J × X.Var)
  let N : Arrow X J (Fin n) := ⟨k, .of fun i j => if (e.symm i).1 = j then .X (e.symm i).2 ^ k else 0, fun _ _ => by
    rw [Matrix.of_apply]; split_ifs; exacts [MvPolynomial.isHomogeneous_X_pow .., MvPolynomial.isHomogeneous_zero ..]⟩
  have ker (x) : E x ⊓ (N.at x).ker = ⊥ := have ⟨l, z⟩ := Weil.exists_rep x
    bot_unique fun w m => funext fun j => by simpa [N, Arrow.at, Statement.valueAt_apply, apply_ite, z] using congrFun m.2 (e (j, l))
  have b := h.map N.over .pow (s := r) fun x => by rw [← h.1 x, ← finrank_parts (E x) (N.at x), ker]; simp
  refine Submodule.subset_span ⟨⟨n, r, _, b⟩, funext fun m => ?_⟩
  have a := isAdditive_adams (ClassSpace.isAdditive_ord (X := W.var) R) m
  refine .trans ?_ (h.sheaf_add _ N b (a.twist _)).symm
  rw [funext (ker <| Weil.image g ·), sheaf_bot (a.twist _), zero_add, twist_twist, add_neg_cancel, twist_zero]; rfl

theorem Models.mem_bundles (full : Models g) {Q : W.var.Mod} [Module.Finite W.var.A Q] (M : Arrow X I J) (φ : Mod.coker (M.hom g) ⟶ Q.twist (M.deg • degree g)) {t}
    (i : W.var.IsoOn .univ φ.hom) (rank : ∀ v, rankAt v (ord R Q) = t) : (fun m => adams^[m] (ord R) Q) ∈ bundles R g := by
  let κ (k : ℕ) (M : W.var.Mod) (m) := adams^[m] (ord R) (M.twist (-(k • degree g)))
  have a (k) : IsAdditive .univ (κ k) := have a (m) := (isAdditive_adams (ClassSpace.isAdditive_ord R) m).twist (-(k • degree g))
    ⟨fun n => funext (a · |>.null n), fun u v o i e s => funext (a · |>.exact u v o i e s)⟩
  have shift (k n) (M : W.var.Mod) : κ (k + n) (M.twist (n • degree g)) = κ k M := by simp only [κ, twist_twist]; congr! 3; module
  have free {J} [Fintype J] (k) : κ k (vectors W J) ∈ bundles R g := (a k).of_isoOn_supp (on_univ _) (on_univ _) ((vectors W J).incl (sections fun _ => ⊤))
    (.of_bijective ⟨Subtype.val_injective, fun s => ⟨⟨s, (IsSub.top.mem_sections (g := g)).2 fun _ => trivial⟩, rfl⟩⟩) ▸ IsSub.top.mem_bundles k
  suffices ∀ k, κ k Q ∈ bundles R g by simpa only [κ, zero_smul, neg_zero, twist_zero] using this 0
  have d := projDimLE (S := .univ) Q
  generalize W.var.dim = n at d
  induction n using Nat.strong_induction_on generalizing Q I J t with | _ n ih
  intro k
  replace d := (i.projDimLE_iff (n := n)).2 d
  replace rank (v) := (congrArg _ (ClassSpace.ord_of_isoOn φ i)).trans ((rankAt_twist v ..).trans (rank v))
  rw [← shift k M.deg, ← (a _).of_isoOn_supp (on_univ _) (on_univ _) φ i, quot_eq (a _), shift]
  refine sub_mem (free k) ?_
  obtain _ | n := n; swap
  · have e {B : Type 1} [AddCommGroup B] {l : _ → B} (a : IsAdditive .univ l) := (quot_eq a ..).trans (sub_eq_of_eq_add' (ker_add_image a (M.hom g)))
    obtain ⟨_, _, N, ψ, j⟩ := exists_presentation full (𝟙 _) full.conj
      M (M.hom g).hom.ker fun _ s _ => ⟨fun (e : _ = _) _ => by rw [e, map_zero], fun e => vec_ext fun w => (e w).trans (map_zero _).symm⟩
    refine e (a _) ▸ ih n (by simp) N ψ (t := Fintype.card J - t) j (fun v => ?_) (((ProjDimLE.succ_iff (N := J → W.var.A) (Submodule.mkQ_surjective _)).1 d).of_equiv
      (.ofEq _ _ (Submodule.ker_mkQ _) ≪≫ₗ (LinearMap.quotKerEquivRange _).symm)) _
    rw [e (ClassSpace.isAdditive_ord R), ← rank v, quot_eq (ClassSpace.isAdditive_ord R), map_sub, rankAt_twist, (ClassSpace.isAdditive_ord R).pi fun _ => on_univ _, map_sum]
    simp [rankAt, ClassSpace.ord_O, ClassSpace.pull_one]
  have dim (v : W.Pt) : t + finrank Qbar (M.at (Weil.image g v)).range = Fintype.card J := by
    have : (vectors W J).Homog (M.hom g).hom.range := (Matrix.range_mulVecLin (M.val.map (aeval (form g)))).substr (p := (vectors W J).Homog) <|
      Mod.homog_span _ (Set.forall_mem_range.2 fun i => ⟨_, Mod.mem_pi.2 fun j =>
      MvPolynomial.aeval_map_algebraMap Qbar (form g) (M.val j i) ▸ Weil.aeval_mem (Weil.form_mem _) ((M.homogeneous j i).map _)⟩)
    obtain ⟨c, z, q⟩ := exists_scalar g v
    refine .trans congr($((rank v).symm.trans (rankAt_twist v ((vectors W J).quot (M.hom g).hom.range) _)) + _) (rankAt_quot v _ (projDimLE_zero_iff.1 d) (Set.ext fun _ => ⟨?_, ?_⟩))
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact M.vec_hom q s ▸ Submodule.smul_mem _ _ ⟨_, rfl⟩
    rintro ⟨x, rfl⟩
    obtain ⟨s, e⟩ := vec_surjective v ((c ^ M.deg)⁻¹ • x)
    exact ⟨_, ⟨s, rfl⟩, (M.vec_hom q s).trans (by simp [e, z])⟩
  have b : IsSub (M.at · |>.range) ⌊Fintype.card J - t⌋₊ := ⟨full.onto.forall.2 fun v => by rw [← dim v, add_sub_cancel_left, Nat.floor_natCast], I, ‹_›, M, fun _ => rfl⟩
  have le : (M.hom g).hom.range ≤ sections fun w => (M.at (Weil.image g w)).range := by
    rintro _ ⟨s, rfl⟩; exact b.mem_sections.2 fun w => have ⟨_, _, q⟩ := exists_scalar g w; M.vec_hom q s ▸ Submodule.smul_mem _ _ ⟨_, rfl⟩
  let ψ : Mod.image (M.hom g) ⟶ (sheaf fun w => (M.at (Weil.image g w)).range).twist (M.deg • degree g) := ⟨Submodule.inclusion le, id⟩
  erw [(a _).of_isoOn_supp (on_univ _) (on_univ _) ψ
    (.mk (.of_injective (Submodule.inclusion_injective le)) (surjOn_iff.2 fun x _ s => have ⟨v, near⟩ := exists_near x; have ⟨δ, n, H, e⟩ := M.exists_section b.1 g v
      ⟨δ, near n, ⟨_, H s.1, rfl⟩, Subtype.ext (vec_ext fun w => e w _ (vec_mem s.2 w))⟩)), shift]
  exact b.mem_bundles k

theorem Models.quot_mem (full : Models g) (γ : Germs F R) (u : V ⟶ W) [u.map.IsClosedImmersion] {n} (vol : ∀ k, W.S.volAt k = k ^ n) (low : V.S.dim < n)
    (conj : ∀ w (φ : Qbar →ₐ[ℚ] Qbar), (φ <| value (u ≫ g) w ·) ∈ Set.range (value (u ≫ g))) : (fun m => adams^[m] (ord R) (W.var.O.quot u.map.imageIdeal)) ∈ bundles R g := by
  let π : vectors W Unit ⟶ W.var.O.quot u.map.imageIdeal := Mod.piProj _ () ≫ Mod.toQuot ..
  have e {l : _ → ClassSpace W.var R} (a : IsAdditive .univ l) : l ((vectors W Unit).quot π.hom.ker) = l (W.var.O.quot u.map.imageIdeal) := (quot_eq a ..).trans <|
    sub_eq_of_eq_add' (a.exact (Mod.incl ..) π (on_univ _) Subtype.val_injective π.hom.exact_subtype_ker_map ((Submodule.mkQ_surjective _).comp (surjective_eval ())))
  let Q : Arrow X Unit Unit := ⟨0, .of 1, fun _ _ => MvPolynomial.isHomogeneous_one ..⟩
  have one (s) : Q.hom g s () = s () := by simp [Q, Arrow.hom, Matrix.mulVec, dotProduct]
  obtain ⟨_, _, M, φ, i⟩ := exists_presentation full u conj Q π.hom.ker fun d s m => (Submodule.Quotient.mk_eq_zero u.map.imageIdeal (x := s ())).trans <|
    (u.map.mem_imageIdeal (a := s ()) (Mod.mem_pi.1 m ())).trans <| .trans (b := ∀ w : V.Pt, w.eval (u.map.ring (s ())) = w.eval 0) ⟨fun e w => congrArg w.eval e, ext_coords⟩ <|
      forall_congr' fun w => by rw [← one s, map_zero, funext_iff, Unique.forall_iff]; rfl
  simp only [← e (isAdditive_adams (ClassSpace.isAdditive_ord R) _)]
  refine full.mem_bundles M φ (t := 0) i fun v => ?_
  rw [e (ClassSpace.isAdditive_ord R)]
  exact chi_along γ (V := 𝟙_ Obj) (constant v) (SubvarietyCycleClass.lead_below γ (SubvarietyCycleClass.ord_mem ⟨.of_finite, (supp_quot_ring.trans u.map.range_pt_eq.symm).trans_le <|
    Set.range_subset_iff.2 fun c => ((u.map.dim_pt_le c).trans (V.e.smooth.2.dim_le c)).trans_lt low⟩)) fun k => (vol k).trans (mul_one _).symm

variable (X) in
theorem models_seg : Models (seg X X) where
  onto := (Weil.pointsEquiv X X).surjective.forall.2 fun (x, y) => by
    obtain ⟨x, rfl⟩ := Weil.image_surjective x; obtain ⟨y, rfl⟩ := Weil.image_surjective y; obtain ⟨v, rfl, rfl⟩ := Weil.exists_pair_pt x y
    exact ⟨v, by simp [Weil.image_seg]⟩
  conj w φ := by
    obtain ⟨x, p⟩ := exists_conj (w.map (fst (obj X) (obj X)).map) φ; obtain ⟨y, q⟩ := exists_conj (w.map (snd (obj X) (obj X)).map) φ; obtain ⟨v, rfl, rfl⟩ := Weil.exists_pair_pt x y
    have e := Weil.value_seg X X (𝟙 _)
    simp only [Weil.value_map, Category.comp_id, Category.id_comp] at p q e
    exact ⟨v, funext (Weil.cell.surjective.forall.2 fun (i, j) => by rw [e, e, map_mul, p, q])⟩
  forms v d := by
    obtain ⟨i, a⟩ := Weil.exists_value (fst ..) v; obtain ⟨j, b⟩ := Weil.exists_value (snd ..) v
    obtain ⟨n, p, q, e⟩ : ∃ (n : ℤ) (p q : ℕ), p • degree (fst (obj X) (obj X)) + q • degree (snd ..) + d = n • (degree (fst ..) + degree (snd ..)) :=
      ⟨max (d.1 ()) (d.2 ()), (d.2 () - d.1 ()).toNat, (d.1 () - d.2 ()).toNat, Prod.ext (funext fun _ => show (_ : ℕ) * 1 + (_ : ℕ) * 0 + d.1 () = _ * (1 + 0) by omega)
        (funext fun _ => show (_ : ℕ) * 0 + (_ : ℕ) * 1 + d.2 () = _ * (0 + 1) by omega)⟩
    refine ⟨form (fst (obj X) (obj X)) i ^ p * form (snd ..) j ^ q, n.toNat, by simp [a, b], fun s k => ?_⟩
    have t := (obj X ⊗ obj X).var.mul_mem (Variety.mul_mem _ (Variety.pow_mem _ (Weil.form_mem (fst (obj X) (obj X)) i) p) (Variety.pow_mem _ (Weil.form_mem (snd (obj X) (obj X)) j) q)) k
    have deg := (Weil.map_degree (seg X X) (𝟙 _)).trans (Weil.degree_seg X X (𝟙 _))
    simp only [Category.id_comp] at deg
    rw [e, ← deg, ← map_zsmul] at t
    obtain ⟨_, m, e⟩ := (Weil.same_seg X X).forms _ t
    obtain ⟨f, d, -, rfl⟩ := Weil.exists_poly m
    exact ⟨f, d, (MvPolynomial.comp_aeval_apply (form (𝟙 _)) (seg X X).map.alg f).symm.trans e⟩

theorem diagonal_mem (γ : Germs F R) (pos : 0 < X.d) : (fun m => adams^[m] (ord R) (diagonal (obj X))) ∈ bundles R (seg X X) :=
  (models_seg X).quot_mem γ (lift (𝟙 _) (𝟙 _)) (n := X.d + X.d) (fun k => (Blocks.volAt_prod X.blocks X.blocks k).trans (by simp [Blocks.volAt, Blocks.vol, Blocks.units, pow_add]))
    (by simpa [Blocks.dim]) fun w φ => (exists_conj w φ).imp fun v e => funext (Weil.cell.surjective.forall.2 fun (i, j) => by rw [Weil.value_seg, Weil.value_seg]; simp [e])

end Arakelov.Flag
