import Gln.GaussianModel.ArthurParameters.Degeneration.Cone.Basic
import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.DerivedComparison
import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.RestrictScalars
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.ClosedSubscheme

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Word
open RamanujanBound Variety Cut Function CategoryTheory
variable {k σ : Type} [Field k] [Fintype σ] [DecidableEq σ] {X : Variety k} [IsNoetherianRing X.A] {B : Type*} [AddCommGroup B] {l : X.Mod → B}
  {S : Set X.Point} {U V W : X.Mod} {x y : X.Point}

theorem on_univ (V : X.Mod) [Module.Finite X.A V] : V.IsCoherentSupportedIn .univ := .of_finite (Set.subset_univ _)

theorem rule_isoOn (h : KGroup.IsRule S l) [Module.Finite X.A V] [Module.Finite X.A W] (f : V ⟶ W) (i : X.IsoOn S f.hom) : l V = l W :=
  (Mod.Like.of_isoOn f i).apply_near h.1 (fun _ o => h.off o.1) (on_univ V) (on_univ W)

theorem rule_exactOn (h : KGroup.IsRule S l) [Module.Finite X.A V] (f : U ⟶ V) (g : V ⟶ W) (z : f.hom.range ≤ g.hom.ker) (i : Injective f)
    (e : X.ExactOn S f.hom g.hom) (s : Surjective g) : l V = l U + l W :=
  have := Module.Finite.of_surjective g.hom s
  (h.1.exact f (V.toQuot f.hom.range) (on_univ V) i f.hom.exact_map_mkQ_range (Submodule.mkQ_surjective _)).trans <| congrArg _ <|
    rule_isoOn h (Mod.desc g _ z) (.mk ((exactOn_iff_injOn z).1 e) (.of_surjective (.of_comp (g := f.hom.range.mkQ) s)))

theorem exists_projDim (m : IsMax x) (r : IsRegularLocalRing x.Ring) : ∃ n, ∀ V : X.Mod, X.ProjDimLE {x} V n :=
  ⟨x.ideal.height.toNat, fun _ => (RegularAlong.projDimLE_of_height (I := x.ideal) (fun _ h => m.eq_of_le h ▸ r) fun _ h =>
    m.eq_of_le h ▸ (ENat.natCast_toNat x.ideal.height_ne_top_of_isPrime).ge).mono (by simp) le_rfl⟩

theorem rule_eq_zero (h : KGroup.IsRule {x} l) (z : ∀ g, l (X.O.twist g) = 0) [Module.Finite X.A V] {n} (p : X.ProjDimLE {x} V n) : l V = 0 := by
  have free {n} (d : Fin n → X.G) : l (X.free d) = 0 := by
    rw [(Mod.Like.of_iso (Mod.freeIsoPi d)).apply_eq h.1 (on_univ _), h.1.pi fun _ => on_univ _]; simp [z]
  induction n generalizing V with
  | zero =>
    obtain ⟨s, no, ⟨F⟩⟩ := (projDimLE_zero_iff.1 p).exists_frame rfl
    refine (rule_isoOn h (V.freeDesc (-F.deg ·) F.vec (by simpa using F.vec_mem)) (.mk (injOn_iff.2 ?_) (surjOn_iff.2 ?_))).symm.trans (free _) <;> rintro _ rfl m
    · refine fun e => ⟨_, no, Finsupp.ext fun i => ?_⟩
      have := congr(F.coord i $e)
      rw [Mod.freeDesc_hom, Finsupp.apply_linearCombination, Finsupp.linearCombination_apply, m.sum_eq_single i (fun j _ ne => by simp [F.coord_ne ne.symm]) (by simp)] at this
      simpa [F.coord_self, mul_comm] using this
    · exact ⟨_, no, ∑ i, .single i (F.coord i m), by simp [F.sum_coord]⟩
  | succ n ih =>
    obtain ⟨_, d, u, s⟩ := V.exists_finite_free
    have := h.1.ext (on_univ _) (Tor.short_ker s).isExt
    rwa [free, ih (V := Mod.ker u) ((ProjDimLE.succ_iff s).1 p), zero_add, eq_comm] at this

variable (X σ) in
structure Cube where
  face : Finset σ → X.Point
  coord : σ → X.Form
  isMax : IsMax (face .univ)
  notMem {j J} : j ∉ J → (coord j).val ∉ (face J).ideal
  mem_iff {a J} : a ∈ (face J).ideal ↔ ∃ b ∉ (face .univ).ideal, b * a ∈ Ideal.span ((fun j => (coord j).val) '' J)

def Cube.ofSteps (face : Finset σ → X.Point) (coord : σ → X.Form) (isMax : IsMax (face .univ)) (mono : Monotone face) (bot : (face ∅).ideal = ⊥)
    (mem : ∀ j J, (coord j).val ∈ (face J).ideal ↔ j ∈ J) (step : ∀ J, ∀ j ∉ J, ∀ g, ∀ f ∈ X.deg g, f ∈ (face (insert j J)).ideal →
      ∃ u ∉ (face .univ).ideal, ∃ b, u * f - b * (coord j).val ∈ (face J).ideal) : Cube σ X where
  face := face
  coord := coord
  isMax := isMax
  notMem := mt (mem ..).1
  mem_iff {a J} := by
    refine ⟨fun m => ?_, fun ⟨b, no, m⟩ => ((face J).isPrime.mem_or_mem (Ideal.span_le.2 (Set.image_subset_iff.2 fun j => (mem j J).2) m)).resolve_left
      (mt (mono J.subset_univ ·) no)⟩
    induction J using Finset.induction generalizing a with
    | empty => exact ⟨1, Ideal.one_notMem _, by simpa [bot] using m⟩
    | insert j J no ih =>
      have := X.homog_span (Set.forall_mem_image.2 fun i (_ : i ∈ (insert j J : Finset σ)) => ⟨_, (coord i).mem⟩)
      refine (X.O.exists_form_of_deg (x := face .univ) (S := Ideal.span ((fun j => (coord j).val) '' (insert j J : Finset σ))) (fun g f h m => ?_) m).elim fun s h => ⟨s.val, h⟩
      obtain ⟨u, n, b, m⟩ := step J j no g f h m
      obtain ⟨v, n', m⟩ := ih m
      refine ⟨v * u, (face _).isPrime.mul_notMem n' n, ?_⟩
      rw [Finset.coe_insert, Set.image_insert_eq]
      exact Ideal.mem_span_insert.2 ⟨v * b, _, m, by rw [smul_eq_mul]; ring⟩

namespace Cube
variable (Q : Cube σ X) {j : σ} {J : Finset σ}

abbrev pt : X.Point := Q.face .univ

theorem mono : Monotone Q.face := fun _ _ l _ m => Q.mem_iff.2 ((Q.mem_iff.1 m).imp fun _ => .imp_right (Ideal.span_mono (Set.image_mono l) ·))
theorem le_pt (J) : Q.face J ≤ Q.pt := Q.mono J.subset_univ
theorem mem (h : j ∈ J) : (Q.coord j).val ∈ (Q.face J).ideal := Q.mem_iff.2 ⟨1, Ideal.one_notMem _, Ideal.subset_span ⟨j, h, by simp⟩⟩

theorem face_le (l : y ≤ Q.pt) (h : ∀ j ∈ J, (Q.coord j).val ∈ y.ideal) : Q.face J ≤ y := fun _ m =>
  have ⟨_, no, p⟩ := Q.mem_iff.1 m
  (y.isPrime.mem_or_mem (Ideal.span_le.2 (Set.image_subset_iff.2 h) p)).resolve_left (mt (l ·) no)

theorem regular {e} (h : (X.cutMap (Q.face J).ideal).pt e = Q.pt) : IsRegularLocalRing e.Ring := by
  set f := X.cutMap (Q.face J).ideal
  have : IsNoetherianRing (X.cut (Q.face J).ideal).A := inferInstanceAs (IsNoetherianRing (X.A ⧸ (Q.face J).ideal))
  let φ := (algebraMap _ e.Ring).comp f.ring
  have high (s : Finset σ) (d : Disjoint s J) (y) (e : f.pt y = Q.face (s ∪ J)) : s.card ≤ y.ideal.height := by
    induction s using Finset.induction generalizing y with
    | empty => simp
    | insert j s no ih =>
      rw [Finset.disjoint_insert_left] at d
      obtain ⟨z, q⟩ := Map.Onto.exists_pt f (Ideal.mk_ker.trans_le (Q.mono (s.subset_union_right (s₂ := J))))
      have : f.pt z < f.pt y := by
        rw [q, e]; exact lt_of_le_not_ge (Q.mono (by simp)) fun l => Q.notMem (j := j) (by simp [no, d]) (l (Q.mem (by simp)))
      rw [Finset.card_insert_of_notMem no, Nat.cast_succ]
      exact (add_le_add (ih d.2 z q) le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime ((Map.Onto.pt_lt_pt f).1 this))
  have unit (a) : IsUnit (φ a) ↔ a ∉ Q.pt.ideal := by rw [← h, Map.Onto.mem_pt]; exact IsLocalization.AtPrime.isUnit_to_map_iff e.Ring e.ideal _
  have span : IsLocalRing.maximalIdeal e.Ring = .span ((fun j => φ (Q.coord j).val) '' (Jᶜ : Finset σ)) := by
    refine le_antisymm ?_ (Ideal.span_le.2 (Set.image_subset_iff.2 fun j _ u => (unit _).1 u (Q.mem (by simp))))
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    rintro ⟨a⟩ m
    obtain ⟨b, no, p⟩ := Q.mem_iff.1 (h.le ((Map.Onto.mem_pt f).2 m))
    change φ a ∈ Ideal.span _
    rw [← Ideal.unit_mul_mem_iff_mem _ ((unit b).2 no), ← map_mul, ← Ideal.mem_comap]
    refine Ideal.span_le.2 (Set.image_subset_iff.2 fun j _ => ?_) p
    by_cases m : j ∈ J
    exacts [by simp [φ, show f.ring _ = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (Q.mem m)], Ideal.subset_span ⟨j, by simpa, rfl⟩]
  refine .of_spanFinrank_maximalIdeal_le _ ?_
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height e.ideal, span]
  exact WithBot.coe_le_coe.2 (.trans (Nat.cast_le.2 ((Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans
    ((Set.ncard_image_le).trans (Set.ncard_coe_finset _).le))) (high Jᶜ disjoint_compl_left e (by rw [h, Finset.union_comm, Finset.union_compl])))

theorem eq_zero (h : IsAdditive .univ l) (off : ∀ V : X.Mod, V.IsCoherentSupportedIn (.Ici (Q.face J)) → Q.pt ∉ X.supp V → l V = 0)
    (z : ∀ g, l ((Q.face J).sheaf.twist g) = 0) (o : V.Over (Q.face J)) : l V = 0 := by
  let f := X.cutMap (Q.face J).ideal
  have : IsNoetherianRing (X.cut (Q.face J).ideal).A := inferInstanceAs (IsNoetherianRing (X.A ⧸ (Q.face J).ideal))
  have := o.finite
  obtain ⟨e, p⟩ := Map.Onto.exists_pt f (Ideal.mk_ker.trans_le (Q.le_pt J))
  obtain ⟨n, d⟩ := exists_projDim ((Map.Onto.isMax_pt f).1 (p ▸ Q.isMax)) (Q.regular p)
  refine (h.of_bijective (on_univ V) (f.toDirect (V := f.pull V) (f.toPull V) fun _ _ => f.toPull_mem) ⟨(injective_iff_map_eq_zero _).2 fun v m =>
    (Submodule.smul_le (P := ⊥)).2 (fun a m v _ => o.kills a m v) ((V.toPull_cut_eq_zero _).1 m), f.toPull_surjective Ideal.Quotient.mk_surjective V⟩).trans ?_
  refine rule_eq_zero (l := fun V => l (f.direct V)) ⟨⟨fun n => h.null (f.null_direct n), fun u v o => h.exact (f.directMap u) (f.directMap v)
    ⟨f.coherent_direct o.1, Set.subset_univ _⟩⟩, fun {V} c d => off _ ⟨f.coherent_direct c, ?_⟩ ?_⟩ (fun g => ?_) (d _)
  · exact (f.supp_direct V).le.trans (Set.image_subset_iff.2 fun y _ => Ideal.mk_ker.ge.trans (Map.Onto.ker_le f y))
  · exact p ▸ mt f.pt_mem_supp_direct.1 (Set.disjoint_singleton_left.1 d)
  · exact (h.of_bijective (on_univ _) (f.toDirect (N := (Q.face J).sheaf.twist g) (V := (X.cut _).O.twist g) ⟨⟨id, fun _ _ => rfl⟩, by rintro _ ⟨⟩; rfl⟩
      fun _ _ => id) bijective_id).symm.trans (z g)

theorem isoOn_empty : X.IsoOn {Q.pt} (X.O.toQuot (Q.face ∅).ideal).hom :=
  isoOn_mkQ.2 (Set.disjoint_singleton_left.2 (notMem_supp_sub.2 fun _ m => by simpa using Q.mem_iff.1 m))

theorem exists_step (no : j ∉ J) : Injective ((Q.face J).sheaf.mul (Q.coord j)) ∧
    ∃ v : (Q.face J).sheaf.twist (Q.coord j).deg ⟶ (Q.face (insert j J)).sheaf.twist (Q.coord j).deg, Surjective v ∧
      ((Q.face J).sheaf.mul (Q.coord j)).hom.range ≤ v.hom.ker ∧ X.ExactOn {Q.pt} ((Q.face J).sheaf.mul (Q.coord j)).hom v.hom := by
  let v : (Q.face J).sheaf.twist (Q.coord j).deg ⟶ (Q.face (insert j J)).sheaf.twist (Q.coord j).deg :=
    ⟨Submodule.factor (Q.mono (J.subset_insert j)), by rintro _ _ ⟨a, h, rfl⟩; exact ⟨a, h, rfl⟩⟩
  have z : ∀ m, v ((Q.face J).sheaf.mul (Q.coord j) m) = 0 := by
    rintro ⟨a⟩; exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mul_mem_right a _ (Q.mem (J.mem_insert_self j)))
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, v, Submodule.factor_surjective (Q.mono (J.subset_insert j)), LinearMap.range_le_ker_iff.2 (LinearMap.ext z), (exactOn_iff z).2 ?_⟩
  · rintro ⟨a⟩ e; exact (Submodule.Quotient.mk_eq_zero _).2 (((Q.face J).isPrime.mem_or_mem ((Submodule.Quotient.mk_eq_zero _).1 e)).resolve_left (Q.notMem no))
  rintro _ rfl ⟨a⟩ e
  obtain ⟨b, n, p⟩ := (Q.mem_iff (a := a)).1 ((Submodule.Quotient.mk_eq_zero _).1 e)
  rw [Finset.coe_insert, Set.image_insert_eq, Ideal.mem_span_insert] at p
  obtain ⟨c, r, p, q⟩ := p
  exact ⟨b, n, Submodule.Quotient.mk c, ((Submodule.Quotient.eq _ (x := b * a) (y := (Q.coord j).val * c)).2 (Q.mem_iff.2 ⟨1, Ideal.one_notMem _, by simpa [q, mul_comm c]⟩)).symm⟩

theorem rule_step (h : KGroup.IsRule {Q.pt} l) (no : j ∉ J) :
    l ((Q.face J).sheaf.twist (Q.coord j).deg) = l (Q.face J).sheaf + l ((Q.face (insert j J)).sheaf.twist (Q.coord j).deg) :=
  have ⟨i, v, s, z, e⟩ := Q.exists_step no
  rule_exactOn h _ v z i e s

theorem acyclic {e} (h : (X.cutMap (Q.face J).ideal).pt e = Q.pt) {s} (d : Disjoint s J) : (X.cutMap (Q.face J).ideal).Acyclic {e} (Q.face s).sheaf := by
  set f := X.cutMap (Q.face J).ideal
  have maps : Set.MapsTo f.pt {e} {Q.pt} := by simpa
  induction s using Finset.induction with
  | empty => exact (RightExact.acyclic_of_flat (V := X.O) (.self)).of_like (.of_isoOn _ Q.isoOn_empty) maps
  | insert j s no ih =>
    rw [Finset.disjoint_insert_left] at d
    obtain ⟨i, v, su, -, ex⟩ := Q.exists_step no
    refine f.acyclic_of_equiv (Gysin.acyclic_of_exactOn _ v (.of_injective i) ex su maps (ih d.2) (f.acyclic_of_equiv (ih d.2) (.refl ..)) (injOn_iff.2 ?_)) (.refl ..)
    have zero (a : X.A) : f.toPull (Q.face s).sheaf (Submodule.Quotient.mk a) = 0 ↔ a ∈ (Q.face J).ideal ⊔ (Q.face s).ideal := by
      rw [Mod.toPull_cut_eq_zero, ← Ideal.mem_quotient_iff_mem_sup]
      exact congr(Ideal.Quotient.mk _ a ∈ $(Ideal.smul_top_eq_map (S := X.A ⧸ (Q.face s).ideal) (Q.face J).ideal)).to_iff
    rintro _ rfl m z
    obtain ⟨⟨a⟩, rfl⟩ := f.toPull_surjective Ideal.Quotient.mk_surjective _ m
    obtain ⟨b, n, p⟩ := Q.mem_iff.1 (((Q.face (J ∪ s)).isPrime.mem_or_mem (sup_le (α := Ideal X.A) (Q.mono J.subset_union_left) (Q.mono J.subset_union_right)
      ((zero ((Q.coord j).val * a)).1 ((f.pullLin_toPull ..).symm.trans z)))).resolve_left (Q.notMem (by simp [no, d])))
    refine ⟨f.ring b, by rwa [← Map.Onto.mem_pt, h], (map_smulₛₗ (f.toPull _) b _).symm.trans ((zero (b * a)).2 (Ideal.span_le.2 (Set.image_subset_iff.2 fun i m => ?_) p))⟩
    exact (Finset.mem_union.1 m).elim (Ideal.mem_sup_left ∘ Q.mem) (Ideal.mem_sup_right ∘ Q.mem)

end Cube
end ArthurParameters.Word
