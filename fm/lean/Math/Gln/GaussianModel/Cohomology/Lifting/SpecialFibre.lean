import Gln.GaussianModel.Cohomology.Lifting.LargeDegrees
import Gln.GaussianModel.Cohomology.Lifting.Defs

noncomputable section
namespace GaussianCohomology.Lift
open RamanujanBound Variety TensorProduct Function CategoryTheory Filter ClassSpace GaussianFoundations GaussianFoundations.Laurent
variable {k : Type} [Field k] {P V B : Variety k} [P.Projective] [V.Projective] [B.Projective] {R R' ι κ μ : Type} [OpField R] [Algebra k R] [OpField R'] [Algebra k R']
  [Fintype ι] [Fintype κ] [Fintype μ] {p : Pres V R ι} {x : ClassSpace V R}

structure Pres.Has (p : Pres V R ι) (x : ClassSpace V R) : Prop where
  sheaf : p.rep.IsSheaf
  cl : p.rep.cl = x

theorem Presents.has {E : V.Rep R} {y} (h : Presents E y p) (s : E.IsSheaf) : p.Has E.cl := ⟨h.like_rep.isSheaf s, h.like_rep.cl.symm⟩

theorem Pres.Has.along (h : p.Has x) (φ : R →ₐ[k] R') : (p.along φ).Has (ClassSpace.map φ x) := by
  rw [← h.cl, map_cl φ h.sheaf]; exact (p.presents.map φ).has (h.sheaf.map φ)

theorem Pres.Has.twist (h : p.Has x) (g : V.G) : Has { p with deg := p.deg + g } (twist g x) := by
  rw [← h.cl, twist_cl]; exact (p.presents.twist g).has (h.sheaf.twist g)

theorem ext_pres {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] (f g : ClassSpace V R →L[ℝ] T) (d : ℕ)
    (h : ∀ n (p : Pres V R (Fin n)), p.rep.Syzygy d → f p.rep.cl = g p.rep.cl) (x) : f x = g x :=
  congr($(ext_syzygy d fun _ s => let ⟨n, p, l, _⟩ := exists_pres s.isSheaf; l.cl ▸ h n p (l.symm.syzygy s)) x)

def Pres.times (m : Pres P R κ) (f : Map V P) [f.Linear] (p : Pres V R ι) : Pres V R (κ × ι) :=
  (m.map (.of f (Pairing.sites k R).left)).box (p.along (Pairing.sites k R).right)

theorem eventually_has_act [B.IsSmooth] (f : Map V B) [f.Linear] : ∀ᶠ d in atTop, ∀ {R ι κ : Type} [OpField R] [Algebra k R] [Fintype ι] [Fintype κ]
    {m : Pres B R κ} {p : Pres V R ι} {x}, m.rep.Syzygy d → p.Has x → (m.times f p).Has (act f m.rep.cl x) := by
  filter_upwards [eventually_cap_cl f] with d H R _ _ _ _ _ _ m p x s h
  obtain ⟨a, b⟩ := H R R R (.sites k R) _ _ s h.sheaf
  obtain ⟨z, q⟩ := (m.presents.pull f).product p.presents (.sites k R)
  rw [Pres.along, Pres.map_map] at q
  rw [← h.cl, b]; exact q.has a

theorem Pres.box_left_comm (p : Pres V R ι) (q : Pres V R κ) (r : Pres V R μ) : (p.box (q.box r)).rep.cl = (q.box (p.box r)).rep.cl :=
  ((p.box (q.box r)).presents.congr (q := q.box (p.box r)) ⟨fun z => (z.2.1, z.1, z.2.2), fun z => (z.2.1, z.1, z.2.2), fun _ => rfl, fun _ => rfl⟩ (add_left_comm ..) fun _ _ => by
    simp only [holds_box]
    constructor <;> exact fun ⟨a, b⟩ => ⟨fun j => (b j.1).1 j.2, fun i => ⟨fun j => a (i, j), fun j => (b j).2 i⟩⟩).like_rep.cl

theorem like_push_pull {E : V.Rep R} {I : Ideal V.A} [V.Homog I] (h : I ≤ Module.annihilator V.A E) : E.Like ((E.pull (V.cutMap I)).push (V.cutMap I)) := by
  let f := V.cutMap I
  have i := f.fromPush_injective (f.pull E.toMod) injective_id
  have e (m) : f.fromPush _ (f.unit E.toMod m) = f.toPull E m := f.fromPush_pushLift ..
  refine Rep.like_of_bijective ⟨f.unit E.toMod, fun r m => i ((e _).trans (((E.pull f).fromPush_act f r _).trans (congrArg _ (e m))).symm)⟩
    ⟨(injective_iff_map_eq_zero _).2 fun m z => ?_, fun x => (f.toPull_surjective Ideal.Quotient.mk_surjective E (f.fromPush _ x)).imp fun m h => i ((e m).trans h)⟩
  exact (Submodule.le_annihilator_iff.1 (h.trans Submodule.annihilator_top.ge)).le ((E.toPull_cut_eq_zero I).1 ((e m).symm.trans ((congrArg _ z).trans (map_zero _))))

theorem like_pull_push {I : Ideal V.A} [V.Homog I] (E : (V.cut I).Rep R) : ((E.push (V.cutMap I)).pull (V.cutMap I)).Like E := by
  let f := V.cutMap I
  have e (m) : f.counit E.toMod (f.toPull _ m) = f.fromPush _ m := f.descLin_toPull ..
  refine Rep.like_of_bijective ⟨f.counit E.toMod, fun r => LinearMap.ext_iff.1 (Map.Pull.ext f (u := (f.counit E.toMod).hom ∘ₗ ((E.push f).pull f).act r)
    (v := E.act r ∘ₗ (f.counit E.toMod).hom) fun m => ?_)⟩ (f.counit_bijective Ideal.Quotient.mk_surjective bijective_id _)
  exact (e _).trans ((E.fromPush_act f r m).trans (congrArg _ (e m).symm))

theorem annihilator_push {I : Ideal V.A} [V.Homog I] (E : (V.cut I).Rep R) : I ≤ Module.annihilator V.A (E.push (V.cutMap I)) := fun a mem =>
  Module.mem_annihilator.2 fun y => (V.cutMap I).fromPush_injective E.toMod injective_id (by
    rw [map_smulₛₗ, show (V.cutMap I).ring a = 0 from Ideal.Quotient.eq_zero_iff_mem.2 mem, zero_smul, map_zero])

theorem annihilator_map {Λ : Type} [Ring Λ] [Algebra k Λ] (E : V.Rep Λ) (φ : Λ →ₐ[k] R) : Module.annihilator V.A E ≤ Module.annihilator V.A (E.map φ) := fun a z =>
  Module.mem_annihilator.2 fun y => (E.isMap φ).induces.induced.induction y (fun c w => show a • (E.map φ).act c (E.toMap φ w) = 0 by
    rw [← map_smul, ← map_smul, Module.mem_annihilator.1 z, map_zero, map_zero]) fun _ _ p q => by rw [smul_add, p, q, add_zero]

theorem annihilator_product (Q : Pairing k R' R R') (M : V.Rep R') (E : V.Rep R) : Module.annihilator V.A E ≤ Module.annihilator V.A (Q.product M E) :=
  .trans (fun _ z => Module.mem_annihilator.2 fun (w : M ⊗[V.A] E) => w.inductionOn (fun _ _ => by rw [← tmul_smul, Module.mem_annihilator.1 z, tmul_zero])
    fun _ _ p q => by rw [smul_add, p, q, add_zero]) (annihilator_map (M.outer E) _)

variable (P R R') in
abbrev Operator := ∀ ⦃V : Variety k⦄ [V.Projective] (f : Map V P) [f.Linear], ClassSpace V R →L[ℝ] ClassSpace V R'

structure Operator.Acts (D : Operator P R R') (φ : R →ₒ[k] R') (ν : ClassSpace P R → ℝ) : Prop where
  chi {V : Variety k} [V.Projective] (f : Map V P) [f.Linear] (x) : chi (D f x) = ν (push f x)
  cut {V : Variety k} [V.Projective] (f : Map V P) [f.Linear] (I : Ideal V.A) [V.Homog I] (z) : D f (push (V.cutMap I) z) = push (V.cutMap I) (D (f.comp (V.cutMap I)) z)
  act {V B : Variety k} [V.Projective] [B.Projective] [B.IsSmooth] (f : Map V P) [f.Linear] (g : Map V B) [g.Linear] (q x) :
    D f (act g q x) = act g (ClassSpace.map φ.alg q) (D f x)

variable (φ : R →ₒ[k] R') (m : Pres P R' κ) {ν : ClassSpace P R →L[ℝ] ℝ}

theorem Operator.Acts.combine {D D' : Operator P R R'} {φ ν ν'} (h : D.Acts φ ν) (h' : D'.Acts φ ν') (a b : ℝ) :
    Acts (fun _ _ f _ => a • D f + b • D' f) φ (a • ν + b • ν') :=
  ⟨by simp [h.chi, h'.chi], by simp [h.cut, h'.cut], fun _ _ _ _ _ _ => by simp [h.act, h'.act]⟩

theorem acts_twist (a : P.G) : Operator.Acts (fun _ _ f _ => twist (f.deg a) ∘L ClassSpace.map φ.alg) φ fun x : ClassSpace P R => chi (twist a x) :=
  ⟨fun f _ x => by rw [← push_twist, chi_push, ContinuousLinearMap.comp_apply, ← map_twist, chi_map], fun f _ I _ z => by simp [← push_twist, -cutMap_deg], fun _ _ _ _ _ _ => by simp [cap_twist]⟩

def Pres.operator : Operator P R R' := fun _ _ f _ => ClassSpace.lift Rep.IsSheaf fun E => (Lift.times φ m.rep f E).cl

theorem presents_times (f : Map V P) [f.Linear] (p : Pres V R ι) : ∃ z, Presents (times φ m.rep f p.rep) z (m.times f (p.along φ.alg)) := by
  have := (m.presents.pull f).product p.presents ((Pairing.sites k R').comap (.id k R') φ.alg)
  simp only [Pres.times, Pres.along, Pres.map_map] at this ⊢; exact this

theorem like_pull_times (f : Map V P) (a : Map B V) [f.Linear] [a.Linear] (p : Pres V R ι) :
    ((times φ m.rep f p.rep).pull a).Like (m.times (f.comp a) ((p.map (.of a (.id k R))).along φ.alg)).rep := by
  obtain ⟨z, q⟩ := presents_times φ m f p
  suffices e : m.times (f.comp a) ((p.map (.of a (.id k R))).along φ.alg) = (m.times f (p.along φ.alg)).map (.of a (.id k R')) from e ▸ (q.pull a).like_rep
  simp only [Pres.times, Pres.along, Pres.map_map, Pres.map_box]
  congr 2

theorem exists_swap : ∃ e : Site ↪ Site, TestsBoundedBy.even.trans e = TestsBoundedBy.even.trans TestsBoundedBy.odd ∧ (TestsBoundedBy.even.trans TestsBoundedBy.odd).trans e = TestsBoundedBy.even ∧
    (TestsBoundedBy.odd.trans TestsBoundedBy.odd).trans e = TestsBoundedBy.odd.trans TestsBoundedBy.odd := by
  have n (a b) : TestsBoundedBy.even a ≠ TestsBoundedBy.odd b := Set.disjoint_range_iff.1 disjoint_even_odd a b
  let j : Site ⊕ Site ↪ Site := ⟨_, TestsBoundedBy.even.injective.sumElim (TestsBoundedBy.even.trans TestsBoundedBy.odd).injective fun _ _ => n _ _⟩
  refine ⟨Equiv.Perm.viaEmbedding (.sumComm ..) j, ?_, ?_, ?_⟩ <;> refine DFunLike.ext _ _ fun s => ?_
  exacts [Equiv.Perm.viaEmbedding_apply _ j (.inl s), Equiv.Perm.viaEmbedding_apply _ j (.inr s), Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (by
    rintro ⟨a | a, e⟩; exacts [n _ _ e, n _ _ (TestsBoundedBy.odd.injective e)])]

namespace Represents
variable {φ m} (h : Represents φ m.rep ν) (f : Map V P) [f.Linear]
include h

theorem operator_cl {E : V.Rep R} (s : E.IsSheaf) : m.operator φ f E.cl = (times φ m.rep f E).cl := lift_cl ((h.bounded f).imp fun _ => And.left) s

theorem chi_operator (a x) : chi (twist a (m.operator φ f x)) = ν (push f (twist a x)) := by
  obtain ⟨T, a, b⟩ := h.bounded f
  rw [ext_sheaf fun E s => (h.operator_cl f s).trans (a E s).symm, b]

theorem has (e : p.Has x) : (m.times f (p.along φ.alg)).Has (m.operator φ f x) := by
  rw [← e.cl, h.operator_cl f e.sheaf]
  exact (presents_times φ m f p).elim fun _ q => q.has (h.isSheaf f e.sheaf)

theorem operator_cut (I : Ideal V.A) [V.Homog I] (z) : m.operator φ f (push (V.cutMap I) z) = push (V.cutMap I) (m.operator φ (f.comp (V.cutMap I)) z) := by
  refine congr($(ext_sheaf (S := m.operator φ f ∘L push (V.cutMap I)) (T := push (V.cutMap I) ∘L m.operator φ (f.comp (V.cutMap I))) fun E s => ?_) z)
  have le : V.irr.map (V.cutMap I).ring ≤ (V.cut I).irr.radical := Ideal.le_radical
  have s' := isSheaf_push_of_le (V.cutMap I) le s
  obtain ⟨n, p, l, ann⟩ := exists_pres s'
  have l' := (l.pull (V.cutMap I)).trans (like_pull_push E)
  have H := h.has (f.comp (V.cutMap I)) ((p.presents.pull (V.cutMap I)).has (l'.symm.isSheaf s))
  have e := like_pull_times φ m f (V.cutMap I) p
  have a : push (V.cutMap I) E.cl = p.rep.cl := (push_cl_of_le _ le s).trans l.cl.symm
  rw [l'.cl] at H
  simp only [ContinuousLinearMap.comp_apply, a, ← H.cl]
  exact (h.operator_cl f (l.symm.isSheaf s')).trans <| (like_push_pull (((annihilator_push E).trans ann).trans (annihilator_product _ (m.rep.pull f) p.rep))).cl.trans <|
    (push_cl_of_le _ le (e.symm.isSheaf H.sheaf)).symm.trans (congrArg _ e.cl)

theorem operator_act [B.IsSmooth] (g : Map V B) [g.Linear] (q x) : m.operator φ f (act g q x) = act g (ClassSpace.map φ.alg q) (m.operator φ f x) := by
  obtain ⟨d, H⟩ := (eventually_has_act g).exists
  refine ext_pres (m.operator φ f ∘L act g q) (act g (ClassSpace.map φ.alg q) ∘L m.operator φ f) 0 (fun _ p s => ?_) x
  refine ext_pres (m.operator φ f ∘L (act g).flip p.rep.cl) ((act g).flip (m.operator φ f p.rep.cl) ∘L ClassSpace.map φ.alg) d (fun _ q z => ?_) q
  have a := (h.has f (H z ⟨s, rfl⟩)).cl
  have b := H ((q.presents.map φ.alg).like_rep.syzygy (z.map _)) (h.has f (p := p) ⟨s, rfl⟩)
  obtain ⟨e, e₁, e₂, e₃⟩ := exists_swap
  replace b := (b.along (copyAlg k R' e)).cl
  rw [map_copyAlg, (Pres.Has.along (p := q) ⟨z.isSheaf, rfl⟩ φ.alg).cl] at b
  refine a.symm.trans (.trans ?_ b)
  simp only [Pres.times, Pres.along, Pres.map_map, Pres.map_box]
  rw [Pres.box_left_comm]
  refine congrArg (fun p : Pres V R' _ => p.rep.cl) (congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)) <;> refine congrArg _ (Arrow.ext rfl (RingHom.ext fun r => ?_)) <;>
    simp [Pairing.sites, copyAlg, show ∀ e x, φ (copyAlong e x) = copyAlong e (φ x) from apply_copyAlong φ.toOpHom, copyAlong_twice, e₁, e₂, e₃]

theorem acts : (m.operator φ).Acts φ ν :=
  ⟨fun f _ x => by simpa using h.chi_operator f 0 x, fun f _ I _ z => h.operator_cut f I z, fun f _ g _ => h.operator_act f g⟩

end Represents
end GaussianCohomology.Lift
