import Gln.GaussianModel.ArthurParameters.Trace.Limit.PureClasses
import Gln.GaussianModel.ArthurParameters.Trace.Limit.ConeCycles
import Gln.GaussianModel.ArthurParameters.Trace.Limit.PrimitiveIdempotent
import Gln.GaussianModel.ArthurParameters.Trace.Limit.LogChernClass
import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.DualClasses
import Gln.GaussianModel.ArthurParameters.Degeneration.Cone.Basic
import Gln.GaussianModel.Ramanujan.Lifting.SpecialFibre.Divisor

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace ArthurParameters.Limit
open RamanujanBound Variety Chow Satake Cartan
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n} {D w : List C.Node}

variable [Fact (ringChar k).Prime]

structure HasClassOfMorphism (F : G.ConeData w k) (y : F.cone.stack.Point) (A : Mat D D) : Prop where
  core (l) : F.cone.π l ∈ y.ideal
  hom : IsHom (Satake.H D) (Satake.H D) 0 A
  against {z : Chow.Cycle F.cone.B} {P} : (∀ x ∈ z.support, x.dim = D.length) → Reduces D.length (correspondenceCycle (Satake.flip A) w) P →
    (whole F.cone).against _ (F.cone.point y) (pure F.cone z) = degree (push F.map.pt z) P

open Trace (HasClass bundle)
open Cut (KGroup)

section
variable (T : Cut.Cone k)

theorem additive_iso {X : Variety k} {M : Type*} [AddCommGroup M] {l : X.Mod → M} (a : Variety.IsAdditive .univ l) {V W : X.Mod} (e : V ≅ W) (o : V.IsCoherentSupportedIn .univ)
    [X.Projective] : l V = l W := (Mod.Like.of_iso e).apply_eq a o

theorem mem_whole (x) : x ∈ (whole T).Z := fun a (h : a = 0) => h ▸ x.ideal.zero_mem

instance : (whole T).Smooth := ⟨T.smooth⟩

@[simp] theorem dom_whole : (whole T).dom (.trivial ℂ Unit ℂ) 1 = .univ := Set.eq_univ_of_forall fun x => ⟨(mem_whole T x), fun _ _ => rfl⟩

def twists (S) : AddMonoidAlgebra ℂ (T.B.G × ℤ) →ₐ[ℂ] Module.End ℂ (KGroup T.stack S) :=
  AddMonoidAlgebra.lift ℂ _ _ ⟨⟨fun g => KGroup.twist (X := T.stack) g.toAdd, KGroup.twist_zero⟩, fun _ _ => KGroup.twist_add ..⟩

def plainTwists : AddMonoidAlgebra ℂ (T.B.G × ℤ) →ₐ[ℂ] Module.End ℂ ((whole T).Test (.trivial ℂ Unit ℂ)) :=
  AddMonoidAlgebra.lift ℂ _ _ ⟨⟨fun g => Test.twist g.toAdd.1, Test.twist_zero⟩, fun _ _ => Test.twist_add ..⟩

def plainClass (f : AddMonoidAlgebra ℂ (T.B.G × ℤ)) := plainTwists T f ((whole T).of _ 1 T.B.O)

variable {T}

theorem twists_apply {S} (f t) : twists T S f t = f.coeff.sum fun g a => a • KGroup.twist (X := T.stack) g t := by
  simp [twists, AddMonoidAlgebra.lift_apply]

theorem twists_single {S} (g) : twists T S (.single g 1) = KGroup.twist (X := T.stack) g := by simp [twists]
theorem plainTwists_single (g) : plainTwists T (.single g 1) = Test.twist g.1 := by simp [plainTwists]

theorem plainTwists_scalar (r) : plainTwists T (scalar r) = algebraMap ℂ _ (atOne r) :=
  congr($(AddMonoidAlgebra.algHom_ext (φ₁ := (plainTwists T).comp scalar) (φ₂ := (Algebra.ofId ..).comp atOne)
    (fun m => show plainTwists T (scalar (.T m)) = algebraMap ℂ _ (atOne (.T m)) by simp [scalar_T, plainTwists_single]) (by ext)) r)

variable (T) in
theorem exists_forget : ∃ φ : KGroup T.stack .univ →ₗ[ℂ] (whole T).Test (.trivial ℂ Unit ℂ), (∀ f, φ (twists T _ f (.of _ T.stack.O)) = plainClass T f) ∧
    (∀ (y : T.stack.Point) (j : ℤ), φ (KGroup.twist ((0, j) : T.B.G × ℤ) (.of _ y.sheaf)) = (whole T).gen _ (T.point y) 1) ∧
    ∀ y, (∀ l, T.π l ∈ y.ideal) → ∀ f, T.degree y (twists T _ f (.of _ T.stack.O)) = (whole T).against _ (T.point y) (plainClass T f) := by
  have a := dom_whole T ▸ (whole T).isAdditive_of (.trivial ℂ Unit ℂ) 1
  have o {V : T.B.Mod} (c : T.B.Coherent V) : V.IsCoherentSupportedIn .univ := ⟨c, Set.subset_univ _⟩
  have r : KGroup.IsRule .univ fun V => (whole T).of (.trivial ℂ Unit ℂ) 1 (T.forget.pull V) := ⟨⟨fun n => a.null (n.pull _), fun u v c i e s =>
    a.exact (T.forget.pullMap u) (T.forget.pullMap v) (o (c.1.pull _)) (T.forget.pullLin_injective (RingHom.Flat.id T.B.A) i) (T.forget.pullLin_exact e s)
      (T.forget.pullLin_surjective s)⟩, fun {V} _ d => a.null ((V.null_iff.2 (Set.univ_disjoint.1 d)).pull _)⟩
  have tw {V : T.stack.Mod} {W} (c : T.stack.Coherent V) (e : T.forget.pull V ≅ W) (g : T.B.G × ℤ) :
      (whole T).of (.trivial ℂ Unit ℂ) 1 (T.forget.pull (V.twist g)) = Test.twist g.1 ((whole T).of _ 1 W) := by
    rw [← additive_iso a e (o (c.pull _)), Test.twist_of ((dom_whole T).symm ▸ o (c.pull _))]
    exact additive_iso a (T.forget.pullTwist V g) (o (c.pull _))
  refine ⟨KGroup.lift fun V => (whole T).of (.trivial ℂ Unit ℂ) 1 (T.forget.pull V), fun f => ?_, fun y j => ?_, fun y h f => ?_⟩
  · simp [twists_apply, plainClass, plainTwists, AddMonoidAlgebra.lift_apply, map_finsuppSum, KGroup.twist_of (V := T.stack.O) .of_finite,
      fun g => r.lift_of (V := T.stack.O.twist g) .of_finite, tw .of_finite T.forget.pullStructureSheafIso]
  · rw [KGroup.twist_of .of_finite, r.lift_of .of_finite, tw (W := (T.point y).sheaf) .of_finite (Lift.Special.pullCyclic T.forget (J := y.ideal) (I := (T.point y).ideal) (Ideal.map_id _)), Test.twist_zero,
      Covering.gen_eq_of (C := whole T) (mem_whole T (T.point y))]; rfl
  have (g : T.B.G × ℤ) : T.degree y (KGroup.twist (X := T.stack) g (.of _ T.stack.O)) = (whole T).against (.trivial ℂ Unit ℂ) (T.point y) (Test.twist g.1 ((whole T).of _ 1 T.B.O)) := by
    rw [KGroup.twist_of .of_finite, Cut.Cone.degree_of h .of_finite, ← tw .of_finite T.forget.pullStructureSheafIso,
      Cut.against_of (C := whole T) (m := 1) (mem_whole T (T.point y)) ((dom_whole T).symm ▸ o .of_finite) fun _ _ _ => rfl, zsmul_one]
  simp [twists_apply, plainClass, plainTwists, AddMonoidAlgebra.lift_apply, map_finsuppSum, this]

theorem pure_generic : pure T (.single T.B.generic 1) = (whole T).of _ 1 T.B.O := by
  have a := dom_whole T ▸ (whole T).isAdditive_of (.trivial ℂ Unit ℂ) 1
  have gen : (whole T).gen (.trivial ℂ Unit ℂ) T.B.generic 1 = (whole T).of _ 1 T.B.O := (Covering.gen_eq_of (C := whole T) (mem_whole T T.B.generic) _).trans <|
    additive_iso a (Mod.isoOf T.B.generic.sheaf T.B.O (Submodule.quotEquivOfEqBot _ T.B.generic_eq_bot) (by rintro g _ ⟨a, m, rfl⟩; exact m)) ⟨.of_finite, Set.subset_univ _⟩
  simpa [pure, test] using (Covering.eq_sum_cyc (p := ringChar k) (t := (whole T).of (.trivial ℂ Unit ℂ) 1 T.B.O) (s := {()}) (n := 1) (x := fun _ => T.B.generic) (m := 1) (j := 0)
    (Module.End.mem_eigenspace_iff.2 (by
      rw [pow_zero, one_smul, Covering.Hom.pull_of _ ⟨.of_finite, by simp⟩]
      exact (altSum_eq_first fun i => a.null ((RightExact.acyclic_of_flatOn (T := Variety.Map.rightExact _) (S := .univ) (fun _ _ => inferInstance) fun _ _ => trivial).null i)).trans (additive_iso a (Variety.Map.pullStructureSheafIso _) ⟨Coherent.pull _ (M := T.B.O) .of_finite, Set.subset_univ _⟩))) rfl (fun _ _ => T.B.dim_generic) (by simp [gen])).symm

end

variable (F : G.ConeData w k)

def spec : Pol ι →ₐ[ℂ] ℂ := atCo (fun i => F.q * F.ξ (Pi.single i 1, 0)) (F.q * F.ξ (0, 1))

def weight (ε : Satake.Sub w) : F.cone.B.G →+ ℤ := (F.weight (Word.Basis.bits ε)).comp (.inl ..)

theorem value_cls (p) : HasValue (spec F) (Word.Basis.cls p) (F.q * F.ξ p) := by
  convert hasValue_frac (spec F) (wtP p.1 + (p.2 : Pol ι) * .X none) using 1
  · simp [Word.Basis.cls, frac_wtP, δ]
  conv_lhs => rw [show p = ∑ i, p.1 i • (Pi.single i 1, 0) + p.2 • (0, 1) by ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
  simp only [map_add, map_sum, map_zsmul]; simp [spec, dotProduct, mul_add, Finset.mul_sum, mul_left_comm]

theorem value_bundle (ε : Satake.Sub w) (g) : HasValue (spec F) (bundle ε g) (weight F ε (F.map.deg g)) := by
  convert value_cls F ((G.tower w k).weight (Word.Basis.bits ε) w.length (Word.Tower.Model.extend _ _ g)) using 1
  · rw [Word.Basis.cls_weight]; simp [Word.Tower.Model.extend, Word.plain]
  · exact_mod_cast (F.weight_map _ g 0).trans (add_zero _)

theorem isRegular_spec [Nonempty ι] : IsRegular C (spec F) := by
  have v (a : C.AffRoot) := Word.Basis.cls_root a ▸ value_cls F (a.root.wt, a.level)
  have ne (a : C.AffRoot) : (F.q * F.ξ (a.root.wt, a.level) : ℂ) ≠ 0 := mul_ne_zero (mod_cast F.q_ne_zero) <| Int.cast_ne_zero.2 fun z => by
    by_cases p : a.Pos
    exacts [(F.contracts.root p).ne z, by simpa [← Prod.neg_mk, z] using F.contracts.root (a := -a) (by simpa)]
  have a := (Node.aff (.inl (Classical.arbitrary ι)) : C.AffRoot)
  exact ⟨fun a => ((hasValue_frac _ _).unique (frac_affineRootPolynomial a ▸ v a)).trans_ne (ne a), _, Submodule.smul_mem _ _ (root_mem a),
    cast (congrArg _ (inv_mul_cancel₀ (ne a))) ((v a).smul (F.q * F.ξ (a.root.wt, a.level) : ℂ)⁻¹)⟩

theorem mapDomain_eq_zero {f : AddMonoidAlgebra ℂ (F.cone.B.G × ℤ)} {p : C.AffWeyl → Prop} (h : ∀ ε : Satake.Sub w, p (walk w ε.1) → atPoint (weight F ε) f = 0) (e)
    (m : p (Chevalley.path w e w.length)) : f.coeff.mapDomain (F.weight e) = 0 := by
  obtain ⟨ε, same, -⟩ := Word.Basis.exists_bits w e
  have (d) (l : d ≤ w.length) : F.tower.weight (Word.Basis.bits ε) d = F.tower.weight e d := by
    induction d with
    | zero => rfl
    | succ d h => simp only [Word.Tower.weight, h (by omega), same d l]
  rw [show F.weight e = (weight F ε).coprod (.id ℤ) from AddMonoidHom.ext fun g => by
    simp only [weight, Chevalley.ConeData.weight, Word.Tower.Model.subWeight, this _ le_rfl]; exact congrArg (· + g.2) (add_zero _).symm]
  exact congr(($(h ε (by rwa [← Word.Basis.path_congr same, Word.Basis.path_bits le_rfl, List.take_length] at m))).coeff)

theorem twists_eq {f g} (h : ∀ ε : Satake.Sub w, walk w ε.1 = 1 → atPoint (weight F ε) f = atPoint (weight F ε) g) :
    (twists F.cone _ f (.of _ F.cone.stack.O) : F.cone.K) = twists F.cone _ g (.of _ F.cone.stack.O) := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, twists_apply]
  exact F.sum_eq_zero (mapDomain_eq_zero F (p := (· = 1)) fun ε e => by rw [map_sub, h ε e, sub_self])

theorem exists_polynomials : ∃ (h : _) (a : ℂ), ∀ (d : ℕ), ∀ v ∈ (Satake.H w).L d, ∃ f, (∀ ε, atPoint (weight F ε) f = val (spec F) (v ε) • a • h ^ d) ∧
    ∀ z, HasClass (push (down F).pt z) v → pure F.cone z = plainClass _ f := by
  obtain ⟨N, lt, h, u, zero, one, H⟩ := exists_logarithm (weight F) F.cone.B.dim
  obtain ⟨a, ne, e⟩ := (isMap (down F) isUpperSet_univ).push_single (y := F.cone.B.generic) trivial
  refine ⟨h, (a : ℂ)⁻¹, fun d v m => ?_⟩
  let P (d : ℕ) (v : Satake.Sub w → Frac ι) := ∃ (f : _) (c : _ → ℂ), (∀ ε, HasValue (spec F) (v ε) (c ε)) ∧ (∀ ε, atPoint (weight F ε) f = c ε • (a : ℂ)⁻¹ • h ^ d) ∧
    ∃ z, HasClass (push (down F).pt z) v ∧ pure F.cone z = plainClass _ f
  suffices P d v from have ⟨f, c, v, p, z, q, e⟩ := this
    ⟨f, fun ε => (v ε).eq ▸ p ε, fun _ r => (test_rat (p := ringChar k) (by rw [dom_whole]; exact rat_of_class F r q)).trans e⟩
  refine line_induction (P := P) m (fun _ => ⟨0, 0, fun _ => .zero, by simp, 0, by simpa using hasClass_zero, by simp [plainClass]⟩) ?_ ?_ ?_ ?_ ?_
  · refine ⟨(a : ℂ)⁻¹ • 1, 1, fun _ => .one, by simp, .single F.cone.B.generic (a : ℂ)⁻¹, ?_, by rw [← Finsupp.smul_single_one, map_smul, pure_generic]; simp [plainClass]⟩
    rw [e, mul_inv_cancel₀ (mod_cast ne.2 (dim_down F _))]
    exact Word.Basis.hasClass_one (F.map_bijective.2.forall.2 fun y => (down F).pt_mono (F.cone.B.generic_le y))
  · rintro d v v' ⟨f, c, p, q, z, r, e⟩ ⟨f', c', p', q', z', r', e'⟩
    exact ⟨f + f', c + c', fun ε => (p ε).add (p' ε), by simp [q, q', add_smul], z + z', by simpa using hasClass_add .one r r', by simp [e, e', plainClass]⟩
  · rintro d v b ⟨f, c, p, q, z, r, e⟩
    exact ⟨b • f, b • c, fun ε => (p ε).smul b, by simp [q, mul_smul], b • z, by simpa using hasClass_smul b r, by simp [e, plainClass]⟩
  · rintro d v b m ⟨f, c, p, q, z, r, e⟩
    exact ⟨val (spec F) b • (scalar h * f), _, fun ε => (hasValue_form _ m).mul (p ε), by simp [q, mul_smul, pow_succ'], 0,
      by simpa using hasClass_add (forgets_form m one_ne_zero) r hasClass_zero, by simp [plainClass, plainTwists_scalar, zero]⟩
  rintro d v g ⟨f, c, p, q, z, r, e⟩
  obtain ⟨b, H⟩ := H (F.map.deg g)
  refine ⟨_ * f, _, fun ε => (value_bundle F ε g).mul (p ε), fun ε => (map_mul ..).trans ((congrArg₂ (· * ·) (H ε) (q ε)).trans ?_), chern ((down F).deg g) z,
    (Trace.Localises.mul (g := g) r fun P => by rw [degree_down, degree_down, degree_chern, map_mul (Chow.Sym.map _), Chow.Sym.map_c₁]).congr fun _ => by congr! 2; ring!, ?_⟩
  · simp only [Algebra.smul_def, map_mul]; ring
  refine (test_chern (p := ringChar k) (by simp) _).trans ((congrArg _ e).trans ?_)
  simp only [plainClass, map_mul, map_sub (plainTwists _), plainTwists_scalar, map_log, plainTwists_single]
  simp [one, Test.chern, Test.todd_eq _ lt, log, down, -Module.End.mul_apply]; rfl

theorem exists_hasClassOfMorphism [Nonempty ι] (hw : w = D ++ D.reverse) {y} (m : y ∈ F.cone.probes) : ∃ A : Mat D D, HasClassOfMorphism F y A := by
  classical
  have core := F.mem_iff_forall_pi_mem_ideal.1 m; have S := stalk w 1
  have len : w.length = D.length + D.length := by simp [hw]
  let π := (whole F.cone).against (.trivial ℂ Unit ℂ) (F.cone.point y) ∘ₗ pure F.cone
  choose x hx using fun j => exists_class F (S.P_mem j)
  choose Q r using fun j => exists_reduces (S.c_mem j)
  have key := eq_zero_of_class F (π - ∑ j, π (x j) • degree.flip (Q j) ∘ₗ push (down F).pt) fun d v m z h => by
    have cls := hasClass_add .one h (hasClass_smul (-1) (hasClass_sum (fun j => (r j).integral ⟨_, len⟩ h) fun j => (hx j).1))
    have mem := sub_mem m (sum_mem (t := .univ) fun j _ => Obj.left (d := d) _ (integral_mem (mul_mem_word m (S.c_mem j) rfl)) (S.P_mem j))
    replace cls : HasClass (push (down F).pt (z - ∑ j, degree (push (down F).pt z) (Q j) • x j)) (v - ∑ j, integral w (v * S.c j) • S.P j) := by
      simpa [sub_eq_add_neg] using cls
    obtain ⟨⟨_, _, poly⟩, _, -, -, deg⟩ := And.intro (exists_polynomials F) (exists_forget F.cone)
    obtain ⟨f, p, e⟩ := poly d.toNat (v - ∑ j, integral w (v * S.c j) • S.P j) <| by
      obtain l | l := lt_or_ge d 0
      exacts [Set.mem_of_eq_of_mem (funext fun ε => forms_neg (word_forms mem ε) l) (zero_mem _), by rwa [Int.toNat_of_nonneg l]]
    have : π _ = _ := (congrArg _ (e _ cls)).trans (deg y core f).symm
    rw [twists_eq F (g := 0) fun ε c => by simp [p, S.expand v c, HasValue.zero.eq]] at this
    simpa [mul_comm] using this
  have mem : ∑ j, (if S.deg j = D.length then π (x j) else 0) • S.c j ∈ (Satake.H w).L (D.length + 0) := sum_mem fun j _ => by
    split_ifs; exacts [Submodule.smul_mem _ _ (Obj.congr (S.c_mem j) fun _ => rfl), by simp]
  obtain ⟨A, hom, e⟩ := exists_isHom_correspondenceCycle_eq hw mem fun ε ne => by_contra fun no => ne (by simp [fun j => not_not.1 (mt (S.supp j ε) no), -ite_smul])
  refine ⟨Satake.flip A, core, hom.flip.cast, fun {z P} dim red => (sub_eq_zero.1 (key z)).trans ?_⟩
  obtain ⟨μ, l, -⟩ := Word.Basis.exists_multiplicities (G := G) (k := k) (w := w) ⊥ (z := push (down F).pt z) (by simp)
  refine HasValue.unique ?_ (red.2 (e := id) (degree (push (down F).pt z)) l)
  convert HasValue.sum .univ fun j _ => ((r j).2 (e := id) (degree (push (down F).pt z)) l).smul (if S.deg j = D.length then π (x j) else 0) using 1
  · simp only [Satake.flip_flip, e, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, Finset.smul_sum, mul_smul_comm]; exact Finset.sum_comm
  rw [LinearMap.sum_apply]; congr! 1 with j; split_ifs with h
  exacts [rfl, (mul_eq_zero_of_right _ ((r j).degree_eq_zero ((pure_down F).2 dim) (by omega))).trans (zero_smul ..).symm]

end ArthurParameters.Limit
