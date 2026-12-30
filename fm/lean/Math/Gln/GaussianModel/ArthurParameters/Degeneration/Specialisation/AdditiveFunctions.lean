import Gln.GaussianModel.ArthurParameters.Degeneration.Specialisation.Morita
import Gln.GaussianModel.ArthurParameters.Degeneration.Specialisation.HomotopyInvariance
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.SectionRing
import Gln.GaussianModel.ArthurParameters.Degeneration.Cone.Basic
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.ClosedSubscheme
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Basic

noncomputable section
namespace ArthurParameters.Cut.Special
open RamanujanBound Variety Function CategoryTheory
variable {k : Type} [Field k] {X Y Z W : Variety k} {B : Type*} [AddCommGroup B]

theorem Immersion.toCut {f : Map Y X} {I : Ideal X.A} [X.Homog I] (h : Immersion f I) : Immersion (f.toCut I h.ker) ⊥ where
  ker := by simp
  inj y := fun ⟨g, _, a, d, e⟩ z => (h.inj y ⟨g, a, d⟩ (by subst e; exact z)).elim fun s p =>
    ⟨(X.cutMap I).form s, p.1, by subst e; exact Ideal.Quotient.eq_zero_iff_mem.2 p.2⟩
  surj y _ _ m := let ⟨s, n, a, d, e⟩ := h.surj y m; ⟨(X.cutMap I).form s, n, _, ⟨a, d, rfl⟩, e⟩
  deg := h.deg

theorem onto_toCut {f : Map Y X} {I : Ideal X.A} [X.Homog I] (h : Immersion f I) (onto : X.zeros I ⊆ .range f.pt) :
    (X.cut I).zeros ⊥ ⊆ .range (f.toCut I h.ker).pt := fun x _ =>
  (onto ((range_pt_cut X I).le ⟨x, rfl⟩)).imp fun _ e => pt_cut_injective X I (by rw [← e, ← Map.pt_comp, Map.cutMap_toCut])

section
variable [IsDomain X.A] (θ : X.Form)

def satMap : Map (Sat.variety θ) X := ⟨(Sat.of θ).toRingHom, .id X.G, Sat.of_mem, Ideal.mul_le_inf.trans (inf_le_left.trans Ideal.le_radical)⟩

instance : (satMap θ).Linear := ⟨(Sat.of θ).commutes⟩

instance : IsDomain (Sat.variety θ).A := inferInstanceAs (IsDomain (Sat θ))

theorem immersion_sat : Immersion (satMap θ) ⊥ where
  ker := by simp
  inj y a z := ⟨1, by simpa using y.ideal.one_notMem, by simp [Sat.of_injective θ (z.trans (map_zero _).symm)]⟩
  surj y g b m := by
    have off : θ.val ∉ ((satMap θ).pt y).ideal := fun m =>
      y.relevant (Ideal.mul_le_inf.trans (inf_le_right.trans ((Ideal.span_singleton_le_iff_mem _).2 (((satMap θ).mem_pt θ.mem).1 m))))
    obtain ⟨s, n, a, e⟩ := Sat.exists_den (θ := θ) b off
    exact ⟨s, ((satMap θ).mem_pt s.mem).not.1 n, a, Sat.num_mem s.mem m e, e.symm⟩
  deg y e := ⟨e, (sub_self e).symm ▸ zero_mem _⟩

variable {θ}

theorem sat_off (y : (Sat.variety θ).Point) : θ.val ∉ ((satMap θ).pt y).ideal := fun m =>
  y.relevant (Ideal.mul_le_inf.trans (inf_le_right.trans ((Ideal.span_singleton_le_iff_mem _).2 (((satMap θ).mem_pt θ.mem).1 m))))

theorem sat_ideal (y : (Sat.variety θ).Point) : y.ideal = Sat.ideal θ ((satMap θ).pt y) := Ideal.ext fun u => by
  have mem {a} : a ∈ ((satMap θ).pt y).ideal ↔ (satMap θ).ring a ∈ y.ideal := ⟨fun m => core_le (I := y.ideal.comap (satMap θ).ring) m, fun m =>
    X.O.mem_of_proj_mem (S := ((satMap θ).pt y).ideal) fun g => ((satMap θ).mem_pt (X.O.proj_mem ..)).2
      (X.O.proj_comm (Sat.variety θ).O (satMap θ).ring injective_id (fun _ _ => (satMap θ).map_mem) g a ▸ (Sat.variety θ).O.proj_mem_of_mem (S := y.ideal) m _)⟩
  obtain ⟨s, n, a, e⟩ := Sat.exists_den (θ := θ) u (sat_off y)
  refine .trans ?_ ((Sat.mem_ideal (sat_off y) n e).trans mem).symm
  rw [← show (satMap θ).ring s.val * u = (satMap θ).ring a from e, y.isPrime.mul_mem_iff_mem_or_mem, or_iff_right (mem.not.1 n)]

theorem sat_onto {x : X.Point} (n : θ.val ∉ x.ideal) : ∃ y, (satMap θ).pt y = x := by
  let P : Ideal (Sat.variety θ).A := Sat.ideal θ x
  have : P.IsPrime := Sat.isPrime n
  exact ⟨.of P fun l => (this.mul_le.1 l).elim (fun l => x.relevant fun a m => (Sat.of_mem_ideal n).1 (l (Ideal.mem_map_of_mem _ m)))
    fun l => n ((Sat.of_mem_ideal n).1 (l (Ideal.mem_span_singleton_self _))), (satMap θ).pt_of_eq fun _ => Sat.of_mem_ideal n⟩

variable [IsNoetherianRing X.A] [X.Integral]

theorem sat_measure (ne : θ.val ≠ 0) :
    (∀ P : (Sat.variety θ).Mod, (Sat.variety θ).Coherent P → ∃ (V : X.Mod) (u : (satMap θ).pull V ⟶ P), Module.Finite X.A V ∧ (Sat.variety θ).IsoOn .univ u.hom) ∧
    ∀ l : X.Mod → B, IsAdditive .univ l → (∀ V : X.Mod, X.Coherent V → Disjoint θ.chart (X.supp V) → l V = 0) →
      ∃ L, Measure L ∧ ∀ V : X.Mod, Module.Finite X.A V → L ((satMap θ).pull V) = l V := by
  have : Nonempty (Sat.variety θ).Point := (sat_onto (x := X.generic) (by rwa [generic_eq_bot])).nonempty
  obtain ⟨J, _, fg, e⟩ : ∃ J : Ideal X.A, X.Homog J ∧ Ideal.FG J ∧ J = X.irr * Ideal.span {θ.val} := ⟨_, inferInstance, IsNoetherian.noetherian _, rfl⟩
  let f := (satMap θ).toWithIrr J fg (by rw [e, Ideal.map_mul, Ideal.map_span, Set.image_singleton]; exact Ideal.le_radical)
  have h := immersion_sat θ
  replace h : Immersion f ⊥ := ⟨h.ker, fun y a z => (h.inj y ⟨a.deg, a.val, a.mem⟩ z).elim fun s p => ⟨⟨s.deg, s.val, s.mem⟩, p⟩,
    fun y _ _ m => (h.surj y m).elim fun s p => ⟨⟨s.deg, s.val, s.mem⟩, p⟩, h.deg⟩
  have onto : (X.withIrr J fg).zeros ⊥ ⊆ .range f.pt := fun x _ => by
    have n := (@Ideal.IsPrime.mul_le X.A _ _ _ x.ideal x.isPrime).not.1 (show ¬ X.irr * Ideal.span {θ.val} ≤ x.ideal from fun l => x.relevant (e.trans_le l))
    obtain ⟨y, z⟩ := sat_onto (θ := θ) (x := @Point.mk _ _ X x.ideal x.isPrime ⟨x.homog.out⟩ fun l => n (.inl l)) fun m => n (.inr ((Ideal.span_singleton_le_iff_mem _).2 m))
    exact ⟨y, Point.ext (congrArg Point.ideal z :)⟩
  let up (V : (X.withIrr J fg).Mod) : X.Mod := @Variety.Mod.mk _ _ X V V.group V.module V.base V.tower V.deg V.internal V.smul_mem
  have : IsNoetherianRing (X.withIrr J fg).A := ‹IsNoetherianRing X.A›
  refine ⟨fun P o => let ⟨V, u, fin, _, i⟩ := h.exists_pull onto o; ⟨up V, u, fin, i⟩, fun l a off => ?_⟩
  have null (V : (X.withIrr J fg).Mod) (_ : Module.Finite X.A (up V)) (n : (X.withIrr J fg).Null V) : l (up V) = 0 :=
    off _ .of_finite <| Set.disjoint_left.2 fun x m => notMem_supp.2 fun v => by
      obtain ⟨s, irr, ns⟩ := x.exists_form
      obtain ⟨j, z⟩ := n v (s.val * θ.val) (e.ge (Ideal.mul_mem_mul irr (Ideal.mem_span_singleton_self _)))
      exact ⟨(s.val * θ.val) ^ j, fun h => x.isPrime.mul_notMem ns m (x.isPrime.mem_of_pow_mem j h), z⟩
  have ext {U V W : (X.withIrr J fg).Mod} (_ : Module.Finite X.A (up V)) : Mod.IsExt U V W → l (up V) = l (up U) + l (up W) := fun ⟨u, v, h⟩ =>
    a.ext (.of_finite (Set.subset_univ _)) ⟨⟨u.hom, u.map_mem⟩, ⟨v.hom, v.map_mem⟩, h⟩
  obtain ⟨κ, add, eq⟩ := IsFamily.exists_additive (S := (X.withIrr J fg).zeros ⊥) (l := fun _ V => l (up V))
    ⟨fun _ o => null _ o.finite, fun u v _ o i e s => ext o.finite ⟨u, v, i, e, s⟩, fun _ _ _ => rfl⟩
  have all (V : (X.withIrr J fg).Mod) (fin : Module.Finite (X.withIrr J fg).A V) : κ V = l (up V) := by
    refine (Mod.IsCoherentSupportedIn.of_finite (V := V) (S := (X.withIrr J fg).zeros ⊥) (by simp)).induction (P := fun V => Module.Finite (X.withIrr J fg).A V → κ V = l (up V))
      (fun V n fin => (add.null n).trans (null V fin n).symm) (fun x _ g _ => eq x (by simp) _ (x.over.twist g)) (fun U V W o x p q fin => ?_) fin
    obtain ⟨u, v, i, -, s⟩ := id x
    rw [add.ext o x, ext fin x, p (.of_injective u.hom i), q (.of_surjective v.hom s)]
  refine (h.exists_measure onto add).imp fun L p => ⟨p.1, fun V fin => ?_⟩
  let V' := @Variety.Mod.mk _ _ (X.withIrr J fg) V V.group V.module V.base V.tower V.deg V.internal V.smul_mem
  have fin : Module.Finite (X.withIrr J fg).A V' := fin
  exact (p.2 V' .of_finite (by simp [Kills])).trans (all V' fin)

end

theorem injOn_comp (f : Map Y X) (g : Map W Y) {U V : X.Mod} (u : U ⟶ V) : W.InjOn .univ ((f.comp g).pullLin u.hom) ↔ W.InjOn .univ (g.pullLin (f.pullMap u).hom) :=
  injOn_congr (a := (f.pullComp U g).hom.hom) (b := (f.pullComp V g).hom.hom) (.of_bijective (Mod.equiv (f.pullComp U g)).bijective) (.of_injective (Mod.equiv (f.pullComp V g)).injective)
    (Map.Pull.ext _ fun m => (congrArg (g.pullLin (f.pullMap u).hom) (f.pullComp_toPull U g rfl m)).trans (f.pullComp_toPull V g rfl (u m)).symm)

theorem euler_iso {U V : X.Mod} (e : U ≅ V) : U.euler 0 = V.euler 0 := by rw [Mod.euler_congr e.hom (.of_bijective (Mod.equiv e).bijective)]

variable [Z.Projective] {e : Map W Z} [e.Linear] (imm : Immersion e ⊥) (onto : Z.zeros ⊥ ⊆ .range e.pt)
include imm onto

theorem altSum_of_flat {g : Map Z X} {f : Map Y X} {j : Map W Y} (square : f.comp j = g.comp e) (flat : f.FlatOn .univ) {V : X.Mod}
    (h : Y.FlatOn (.range j.pt) (f.pull V)) : altSum (fun N => N.euler 0) (g.tor V) = (j.pull (f.pull V)).euler 0 := by
  have a : g.Acyclic .univ V := RightExact.acyclic_of_class (fun V => Y.FlatOn (.range j.pt) (f.pull V)) (fun {R F V} u v s _ h => by
    have i := (flat u s.inj).mono (Set.subset_univ (.range j.pt))
    have x := ExactOn.of_exact (S := .range j.pt) (f.pullLin_exact s.exact s.surj)
    have o := SurjOn.of_surjective (S := .range j.pt) (f.pullLin_surjective s.surj)
    exact ⟨flatOn_of_flat.kernel h i x o, imm.injOn_of_pull onto (U := g.pull R) (V := g.pull F) (u := g.pullMap u) (by simp [Kills]) ((injOn_comp g e u).1
      (square ▸ (injOn_comp f j u).2 ((h.injOn_pull (u := f.pullMap u) (v := f.pullMap v) i x o j).mono (by simp))))⟩) h
  rw [altSum_eq_first fun n => euler_null (a.null n), ← euler_iso (f.pullComp V j square), euler_iso (g.pullComp V e)]
  exact (imm.euler_pull onto (V := g.pull V) (by simp [Kills])).symm

variable (W) in
abbrev line : Variety k := W.poly fun _ : Unit => 0

variable (W) in
def evalAt (c : k) : Map W (line W) := (Map.id W).toPoly _ (fun _ => algebraMap k W.A c) fun _ => SetLike.algebraMap_mem_graded W.deg c

theorem exists_euler (bij : Bijective e.deg) (P : (line W).Mod) [fin : Module.Finite (line W).A P] (flat : (line W).FlatOn .univ P) :
    ∃ b, ∀ c, ((evalAt W c).pull P).euler 0 = b := by
  let f := e.comp (W.polyMap fun _ : Unit => 0)
  let t := W.polyVar (fun _ : Unit => 0) ()
  have inj := f.fromPush_injective P bij.1
  have surj := f.fromPush_surjective P bij.2
  have mul (c : k) : ∃ u : P ⟶ P, u.hom = LinearMap.lsmul _ P (t.val - algebraMap k _ c) :=
    ⟨⟨LinearMap.lsmul _ P _, fun m => P.smul_mem' (sub_mem t.mem (SetLike.algebraMap_mem_graded (line W).deg c)) m (zero_add _)⟩, rfl⟩
  choose u hu using mul
  obtain ⟨n, d, v, hv, span⟩ := P.exists_generators fin.fg_top
  choose g hg using fun i => bij.2 (d i)
  let w i := f.toPush P (g i) ⟨v i, (congrArg P.deg (hg i)).ge (hv i)⟩
  have := (f.push P).homog_span (s := .range w) (Set.forall_mem_range.2 fun i => ⟨_, f.toPush_mem ..⟩)
  obtain ⟨b, h⟩ := exists_fibre (isAdditive_euler .univ 0) (f.pushMap (u 0)) (.span Z.A (.range w)) (Submodule.fg_span (Set.finite_range w)) fun Q le step x p => by
    let G (p : P) := ∃ n ∈ x.near Q, f.fromPush P n = p
    have add {p q} : G p → G q → G (p + q) := fun ⟨a, m, e⟩ ⟨b, n, e'⟩ => ⟨a + b, add_mem m n, by rw [map_add, e, e']⟩
    have smul (F : (line W).A) : ∀ p, G p → G (F • p) := by
      refine MvPolynomial.induction_on (motive := fun F : (line W).A => ∀ p, G p → G (F • p)) F (fun a => ?_)
        (fun (F G : (line W).A) a b p h => add_smul F G p ▸ add (a p h) (b p h))
        fun (F : (line W).A) _ a p ⟨n, m, e⟩ => (mul_smul F t.val p).symm ▸ a _ ⟨f.pushMap (u 0) n, Point.map_near m _ fun _ m => Point.le_near (step _ m), by simp [hu, e]⟩
      change ∀ p, G p → G ((W.polyMap fun _ : Unit => 0).ring a • p)
      refine W.O.induction (bij.2.forall.2 fun g a ha => ?_) (fun a b p q r h => by rw [map_add, add_smul]; exact add (p r h) (q r h)) a
      rintro _ ⟨n, m, rfl⟩
      obtain ⟨y, rfl⟩ := onto (bot_le (a := x.ideal))
      obtain ⟨s, ns, b, -, z⟩ := imm.surj y ha
      obtain ⟨r, hr⟩ := surj ((W.polyMap fun _ : Unit => 0).ring a • f.fromPush P n)
      refine ⟨r, Point.near_of_smul ((e.mem_pt s.mem).not.2 ns) (Set.mem_of_eq_of_mem (inj ?_) (Submodule.smul_mem _ b m)), hr⟩
      rw [map_smulₛₗ, map_smulₛₗ, hr, smul_smul]
      exact congrArg (· • _) ((congrArg _ z).trans (map_mul (W.polyMap fun _ : Unit => 0).ring ..)).symm
    obtain ⟨q, ⟨s, m⟩, z⟩ : G (f.fromPush P p) := Submodule.span_induction (p := fun p _ => G p)
      (Set.forall_mem_range.2 fun i => ⟨w i, Point.le_near (le (Submodule.subset_span ⟨i, rfl⟩)), f.fromPush_toPush ..⟩) ⟨0, zero_mem _, map_zero _⟩
      (fun _ _ _ _ => add) (fun F p _ => smul F p) (span.ge trivial)
    exact ⟨_, inj z ▸ m⟩
  refine ⟨b, fun c => .trans ?_ (h (f.pushMap (u c)) (algebraMap k _ c) (fun p => inj (by simp [hu, sub_smul, Map.fromPush_smul])) ?_)⟩
  · let j := evalAt W c
    have left (a : W.A) : j.ring ((W.polyMap fun _ : Unit => 0).ring a) = a := MvPolynomial.eval₂Hom_C ..
    have s : Surjective j.ring := fun a => ⟨_, left a⟩
    have ker : RingHom.ker j.ring = .span {t.val - algebraMap k _ c} := by
      refine le_antisymm (fun F (z : _ = _) => Ideal.Quotient.eq_zero_iff_mem.1 ?_)
        ((Ideal.span_singleton_le_iff_mem _).2 ((map_sub ..).trans (sub_eq_zero.2 ((MvPolynomial.eval₂Hom_X' ..).trans (left _).symm))))
      let q := Ideal.Quotient.mk (.span {t.val - algebraMap k _ c})
      have : q = (q.comp (W.polyMap fun _ : Unit => 0).ring).comp j.ring := MvPolynomial.ringHom_ext (fun a => congrArg (q.comp (W.polyMap _).ring) (left a).symm)
        fun _ => (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)).trans (congrArg (q.comp (W.polyMap _).ring) (MvPolynomial.eval₂Hom_X' (.id W.A) (fun _ => algebraMap k W.A c) ()).symm)
      exact (RingHom.congr_fun this F).trans (by simp [z])
    let φ : f.push P →ₛₗ[e.ring] j.Pull P := ⟨(j.toPull P).toAddHom.comp (f.fromPush P).toAddHom, fun a m => by
      change j.toPull P (f.fromPush P (a • m)) = _; rw [map_smulₛₗ, map_smulₛₗ]; exact congrArg (· • _) (left _)⟩
    have z : (f.pushMap (u c)).hom.range = φ.ker := Submodule.ext fun m => by
      change _ ↔ f.fromPush P m ∈ (j.toPull P).ker
      rw [j.ker_toPull s, ker, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, surj.exists]
      exact exists_congr fun n => by simp [← inj.eq_iff, hu, sub_smul]
    refine (congrArg (j.pull P).euler e.deg.map_zero.symm).trans ?_
    exact ((imm.tight onto (j.pull P)).same (M := Mod.coker (f.pushMap (u c))) bij.1 (Submodule.liftQ _ φ z.le)
      ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ z.ge), ((j.toPull_surjective s P).comp surj).forall.2 fun m => ⟨Submodule.Quotient.mk m, rfl⟩⟩
      (by rintro g _ ⟨m, h, rfl⟩; exact j.toPull_mem (f.fromPush_mem h))).euler 0
  have cancel (F G : MvPolynomial Unit W.A) (z : (.X () - .C (algebraMap k W.A c)) * F = (.X () - .C (algebraMap k W.A c)) * G) : F = G :=
    (MvPolynomial.uniqueAlgEquiv W.A Unit).injective ((Polynomial.monic_X_sub_C (algebraMap k W.A c)).isRegular.1 (by
      simpa using congrArg (MvPolynomial.uniqueAlgEquiv W.A Unit) z))
  have reg : (line W).InjOn .univ (u c).hom := hu c ▸ injOn_smul flat cancel
  refine injOn_iff.2 fun x _ m z => ?_
  obtain ⟨y, rfl⟩ := onto (bot_le (a := x.ideal))
  obtain ⟨s, irr, n⟩ := y.exists_form
  obtain ⟨a, n, d⟩ := imm.exists_dvd s n
  obtain ⟨j, z⟩ := (Mod.injOn_univ _).1 reg ⟨f.fromPush P m, by simpa using congrArg (f.fromPush P) z⟩ (f.ring a.val) (Ideal.mem_map_of_mem _ (W.irr.mem_of_dvd d irr))
  exact ⟨a.val ^ j, fun h => n ((e.mem_pt a.mem).1 ((Point.isPrime _).mem_of_pow_mem j h)), inj (by rw [map_smulₛₗ, map_pow, map_zero]; exact congrArg Subtype.val z)⟩

end ArthurParameters.Cut.Special
