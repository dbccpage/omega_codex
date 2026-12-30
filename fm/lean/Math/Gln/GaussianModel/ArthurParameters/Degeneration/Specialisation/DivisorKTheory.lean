import Gln.GaussianModel.ArthurParameters.Degeneration.Specialisation.Defs
import Gln.GaussianModel.ArthurParameters.Degeneration.Specialisation.CoreSubvariety
import Gln.GaussianModel.ArthurParameters.Degeneration.Gluing.Covering

noncomputable section
namespace ArthurParameters.Cut.Special
open RamanujanBound Variety Function CategoryTheory
variable {k : Type} [Field k] {X : Variety k}

section
variable {T : Cone k} {P : (cone T).Mod} {B : Type*} [AddCommGroup B]

variable (T) in
theorem exists_class : ∃ L : (cone T).Mod → T.K, Measure L ∧ ∀ V : T.stack.Mod, Module.Finite T.stack.A V → L ((satMap T.θ).pull V) = KGroup.of _ V :=
  have : T.stack.Integral := .of_point T.origin.up
  (sat_measure T.θ_ne).2 _ (KGroup.isAdditive_of _) fun _ _ => KGroup.of_eq_zero

theorem exists_model (o : (cone T).Coherent P) : ∃ (V : T.stack.Mod) (u : (satMap T.θ).pull V ⟶ P), Module.Finite T.stack.A V ∧ (cone T).IsoOn .univ u.hom :=
  have : T.stack.Integral := .of_point T.origin.up
  (sat_measure (B := ℤ) T.θ_ne).1 P o

variable (T) in
def moduleKClass : (cone T).Mod → T.K := (exists_class T).choose

theorem measure_moduleKClass : Measure (moduleKClass T) := (exists_class T).choose_spec.1

theorem moduleKClass_pull (V : T.stack.Mod) [fin : Module.Finite T.stack.A V] : moduleKClass T ((satMap T.θ).pull V) = KGroup.of _ V := (exists_class T).choose_spec.2 V fin

theorem moduleKClass_twist (o : (cone T).Coherent P) (d : T.stack.G) : moduleKClass T (P.twist d) = KGroup.twist d (moduleKClass T P) := by
  obtain ⟨V, u, _, i⟩ := exists_model o
  rw [measure_moduleKClass.of_isoOn o u i, measure_moduleKClass.of_isoOn (Q := P.twist d) o (Mod.twistMap u d) i, moduleKClass_pull, KGroup.twist_of .of_finite, ← moduleKClass_pull]
  exact (measure_moduleKClass.of_like .of_finite .of_finite (.of_iso ((satMap T.θ).pullTwist V d))).symm

end

theorem pullLin_mul {Y : Variety k} (f : Map Y X) (V : X.Mod) (s : X.Form) (h : f.ring s.val = 0) : f.pullLin (V.mul s).hom = 0 :=
  Map.Pull.ext f fun m => ((f.toPull V).map_smulₛₗ s.val m).trans (smul_eq_zero_of_left h _)

theorem local_span {A : Type} [CommRing A] {P I : Ideal A} [p : P.IsPrime] {s : Set A} (h : ∀ a ∈ s, ∃ b ∉ P, b * a ∈ I) : ∀ a ∈ Ideal.span s, ∃ b ∉ P, b * a ∈ I :=
  fun _ => Submodule.span_induction h ⟨1, P.one_notMem, by simp⟩
    (fun x y _ _ ⟨a, n, e⟩ ⟨b, n', e'⟩ => ⟨a * b, p.mul_notMem n n', by convert add_mem (I.mul_mem_left b e) (I.mul_mem_left a e') using 1; ring⟩)
    fun c x _ ⟨a, n, e⟩ => ⟨a, n, (mul_left_comm c a x ▸ I.mul_mem_left c e : a * (c * x) ∈ I)⟩

variable {Γ : Type} [Group Γ] {C : X.Covering Γ} {T : Bool → Cone k} {𝒦 : Carrier C T} {R : 𝒦.Rees} {c : 𝒦.Sites} {V : R.M.Mod} {y : R.M.Point} {x : X.Point}

theorem zeros_eq : R.M.zeros (.span {(R.form c).val}) = R.D c := Set.ext fun _ => Ideal.span_singleton_le_iff_mem _

theorem kills_of_over (o : V.Over y) (m : y ∈ R.D c) : Kills (.span {(R.form c).val}) V := fun a h => o.kills a (zeros_eq.ge m h)

theorem on_of_kills [Module.Finite R.M.A V] (h : Kills (.span {(R.form c).val}) V) : V.IsCoherentSupportedIn (R.D c) :=
  .of_finite ((supp_subset_zeros fun a m => Module.mem_annihilator.2 (h a m)).trans zeros_eq.le)

namespace Leads
variable [IsDomain X.A] (L : Leads R c)

theorem lead_mem (f : R.M.Form) : L.lead f.val ∈ (T c.1).sec ((𝒦.chart c.2).deg f.deg.1, f.deg.2 c) := L.lead_eq f ▸ Chart.coeff_mem _ (L.val_mem f) _

def map : Map (cone (T c.1)) R.M := ⟨L.lead.toRingHom, (𝒦.chart c.2).deg.prodMap (Pi.evalAddMonoidHom (fun _ => ℤ) c), fun h => L.lead_mem ⟨_, _, h⟩,
  irr_le_of_points (Y := cone (T c.1)) _ (fun s => ⟨_, L.lead_mem s⟩) fun w l => L.relevant (ptOf w) fun _ m => mem_ptOf.2 (l m)⟩

theorem lead_t : L.lead (R.t c) = 0 :=
  (L.lead_eq (R.form c)).trans (Chart.mem_fil.1 (L.val_t c ▸ Chart.one_mem_fil _) _ (show (-Pi.single c 1 : 𝒦.Sites → ℤ) c < 0 by simp))

theorem immersion : Immersion L.map (.span {(R.form c).val}) where
  ker := (Ideal.span_singleton_le_iff_mem (RingHom.ker L.map.ring)).2 L.lead_t
  inj w a z := (L.inj (ptOf w) a z).imp fun _ => .imp mem_ptOf.not.1 Ideal.mem_span_singleton.2
  surj w g u m := (L.surj (ptOf w) g u m).imp fun _ => .imp_left mem_ptOf.not.1
  deg w e := by
    obtain ⟨g, n, u, m, ne⟩ := L.ample (ptOf w) e.1
    exact ⟨((g, fun _ => n + e.2) : 𝒦.Deg), u, (congrArg (fun n => (T c.1).sec (_, n)) (add_sub_cancel_right n e.2)).ge m, mem_ptOf.not.1 ne⟩

theorem range_pt : R.M.zeros (.span {(R.form c).val}) ⊆ .range L.map.pt := fun _ m =>
  (ptOf_surjective.exists.1 (L.onto (zeros_eq.le m))).imp fun _ h => Point.ext_forms fun s => (L.map.mem_pt s.mem).trans ((h s).trans mem_ptOf).symm

theorem moduleKClass_ext {U W : R.M.Mod} [Module.Finite R.M.A V] (kill : Kills (.span {(R.form c).val}) V) :
    Mod.IsExt U V W → moduleKClass _ (L.map.pull V) = moduleKClass _ (L.map.pull U) + moduleKClass _ (L.map.pull W) := fun ⟨u, v, i, e, s⟩ =>
  measure_moduleKClass (L.map.pullMap u) (L.map.pullMap v) .of_finite (L.map.pullLin_exact e s).apply_apply_eq_zero (L.immersion.injOn kill u i)
    (.of_exact (L.map.pullLin_exact e s)) (.of_surjective (L.map.pullLin_surjective s))

theorem exists_cls : ∃ cls : R.M.Mod → (T c.1).K, IsAdditive (R.D c) cls ∧
    ∀ V : R.M.Mod, Module.Finite R.M.A V → Kills (.span {(R.form c).val}) V → cls V = moduleKClass _ (L.map.pull V) := by
  obtain ⟨cls, add, eq⟩ := IsFamily.exists_additive (S := R.D c) (l := fun _ V => moduleKClass _ (L.map.pull V))
    ⟨fun _ _ n => measure_moduleKClass.null (n.pull _), fun u v m o i e s => have := o.finite; L.moduleKClass_ext (kills_of_over o m) ⟨u, v, i, e, s⟩, fun _ _ _ => rfl⟩
  refine ⟨cls, add, fun V fin kill => ?_⟩
  have o := on_of_kills kill
  refine o.induction (P := fun V => Module.Finite R.M.A V → Kills (.span {(R.form c).val}) V → cls V = moduleKClass _ (L.map.pull V))
    (fun V n _ _ => (add.null n).trans (measure_moduleKClass.null (n.pull _)).symm) (fun x m g _ _ => eq x (o.2 m) _ (x.over.twist g)) (fun U V W _ x p q _ kill => ?_) fin kill
  obtain ⟨u, v, i, -, s⟩ := id x
  rw [add.ext (on_of_kills kill) x, L.moduleKClass_ext kill x, p (.of_injective u.hom i) fun a m w => i (by simp [kill a m]),
    q (.of_surjective v.hom s) fun a m => s.forall.2 fun w => by rw [← map_smul, kill a m, map_zero]]

def cls : R.M.Mod → (T c.1).K := L.exists_cls.choose

theorem additive : IsAdditive (R.D c) L.cls := L.exists_cls.choose_spec.1

theorem cls_eq [fin : Module.Finite R.M.A V] (h : Kills (.span {(R.form c).val}) V) : L.cls V = moduleKClass _ (L.map.pull V) := L.exists_cls.choose_spec.2 V fin h

theorem moduleKClass_pull_twist [Module.Finite R.M.A V] (g : R.M.G) : moduleKClass _ (L.map.pull (V.twist g)) = KGroup.twist (X := (T c.1).stack) (L.map.deg g) (moduleKClass _ (L.map.pull V)) :=
  (measure_moduleKClass.of_like .of_finite .of_finite (.of_iso (L.map.pullTwist V g))).trans (moduleKClass_twist .of_finite _)

theorem cls_twist (g : R.M.G) (o : V.IsCoherentSupportedIn (R.D c)) : L.cls (V.twist g) = KGroup.twist (X := (T c.1).stack) (L.map.deg g) (L.cls V) :=
  (L.additive.twist g).eq (L.additive.map (KGroup.twist _)) o fun x m d => by
    rw [L.cls_eq (kills_of_over ((x.over.twist d).twist g) (o.2 m)), L.cls_eq (kills_of_over (x.over.twist d) (o.2 m)), moduleKClass_pull_twist]

theorem span_cls : Submodule.span ℂ (L.cls '' {V | V.IsCoherentSupportedIn (R.D c)}) = ⊤ := Submodule.eq_top_iff'.2 <| KGroup.mem_of_sheaf fun x g => by
  obtain ⟨V, u, _, kill, i⟩ := L.immersion.exists_pull L.range_pt (P := (satMap (T c.1).θ).pull (x.sheaf.twist g)) .of_finite
  exact Submodule.subset_span ⟨V, on_of_kills kill, by rw [L.cls_eq kill, ← measure_moduleKClass.of_isoOn .of_finite u i, moduleKClass_pull]⟩

theorem universal {B : Type*} [AddCommGroup B] [Module ℂ B] {l : R.M.Mod → B} (a : IsAdditive (R.D c) l) :
    ∃ φ : (T c.1).K →ₗ[ℂ] B, ∀ V : R.M.Mod, V.IsCoherentSupportedIn (R.D c) → φ (L.cls V) = l V := by
  obtain ⟨μ, meas, eq⟩ := L.immersion.exists_measure L.range_pt (a.mono zeros_eq.le)
  have rule : KGroup.IsRule {y : (T c.1).stack.Point | (T c.1).θ.val ∉ y.ideal} fun V => μ ((satMap (T c.1).θ).pull V) :=
    ⟨meas.pull (immersion_sat _).flatOn, fun {V} _ d => meas.null ((Mod.null_iff _).2 (Set.eq_empty_of_forall_notMem fun w m =>
      Set.disjoint_left.1 d (sat_off w) ((satMap _).supp_pull_subset V m)))⟩
  refine ⟨KGroup.lift fun V => μ ((satMap (T c.1).θ).pull V), fun V o => (L.additive.map (KGroup.lift _)).eq a o fun x m g => ?_⟩
  have kill := kills_of_over (x.over.twist g) (o.2 m)
  obtain ⟨N, u, _, i⟩ := exists_model (P := L.map.pull (x.sheaf.twist g)) .of_finite
  rw [L.cls_eq kill, ← eq _ .of_finite kill, measure_moduleKClass.of_isoOn .of_finite u i, meas.of_isoOn .of_finite u i, moduleKClass_pull, rule.lift_of .of_finite]

theorem cls_coker [Module.Finite R.M.A V] :
    L.cls (Mod.coker (V.mul (R.form c))) = KGroup.twist (X := (T c.1).stack) ((0, -1) : (T c.1).B.G × ℤ) (moduleKClass _ (L.map.pull V)) := by
  let q := (V.twist (R.form c).deg).toQuot (V.mul (R.form c)).hom.range
  have x := L.map.pullLin_exact (LinearMap.exact_map_mkQ_range (V.mul (R.form c)).hom) (Submodule.mkQ_surjective _)
  rw [pullLin_mul L.map V (R.form c) L.lead_t, LinearMap.exact_zero_iff_injective] at x
  rw [L.cls_eq, measure_moduleKClass.of_isoOn .of_finite (L.map.pullMap q) (.of_bijective ⟨x, L.map.pullLin_surjective (Submodule.mkQ_surjective _)⟩), moduleKClass_pull_twist]
  · exact congrArg (KGroup.twist (X := (T c.1).stack) · _) (Prod.ext (map_zero (𝒦.chart c.2).deg) (show (-Pi.single c 1 : 𝒦.Sites → ℤ) c = -1 by simp))
  rintro _ m ⟨v⟩
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 m
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a • v, (mul_smul ..).symm⟩

theorem val_mem_van (o : R.Over y x) (f : R.M.Form) : L.val f.val ∈ van x ↔ f.val ∈ y.ideal := by
  obtain ⟨s, a, α, β, n, e⟩ := Glue.exists_clear o f.mem
  rw [Sat.mem_ideal (b := s) (a := a.val) x.ideal.one_notMem (fun m => n (Ideal.mul_mem_right _ _ ((o.mem s).2 m))) (by simpa [L.val_ring, L.val_t] using congrArg L.val e)]
  have := congrArg (· ∈ y.ideal) e
  simp only [y.isPrime.mul_mem_iff_mem_or_mem (y := f.val), y.isPrime.mul_mem_iff_mem_or_mem (x := R.ring a.val), n, Glue.Off.prod_notMem o.off β, o.mem] at this
  simpa using this.symm

instance : (cone (T c.1)).Homog ((𝒦.chart c.2).leads x) :=
  (cone (T c.1)).homog_span (by rintro _ ⟨g, n, f, h, -, -, rfl⟩; exact ⟨_, Chart.coeff_mem _ h n⟩)

theorem moduleKClass_sheaf (o : R.Over y x) (I : Ideal (T c.1).stack.A) [(T c.1).stack.Homog I] (J : Ideal (cone (T c.1)).A) [(cone (T c.1)).Homog J]
    (le : (𝒦.chart c.2).leads x ≤ J) (ge : ∀ (z : (T c.1).Pt) d, ∀ u ∈ (T c.1).sec d, u ∈ J → ∃ b ∉ z.ideal, b * u ∈ (𝒦.chart c.2).leads x)
    (mem : ∀ a : (T c.1).stack.Form, a.val ∈ I ↔ (satMap (T c.1).θ).ring a.val ∈ J) : moduleKClass _ (L.map.pull y.sheaf) = KGroup.of _ ((T c.1).stack.O.quot I) := by
  have forms (S : Ideal (cone (T c.1)).A) [(cone (T c.1)).Homog S] (w : (cone (T c.1)).Point) (h : ∀ d, ∀ u ∈ (cone (T c.1)).deg d, u ∈ J → ∃ b ∉ w.ideal, b * u ∈ S) :
      ∀ a ∈ J, ∃ b ∉ w.ideal, b * a ∈ S := fun a m => ((cone (T c.1)).O.exists_form_of_deg (S := S) (T := J) h m).elim fun _ h => ⟨_, h⟩
  rw [← moduleKClass_pull]
  refine measure_moduleKClass.of_like .of_finite .of_finite ((Stack.like_pull_quot L.map y.ideal J ?_ fun w => forms _ w fun d u h m => ?_).trans
    (Stack.like_pull_quot (satMap _) I J (Ideal.map_le_iff_le_comap.2 (le_of_forms fun a => (mem a).1)) fun w => forms _ w fun d u h m => ?_).symm)
  · exact Ideal.map_le_iff_le_comap.2 (le_of_forms fun f m => le (Ideal.subset_span ⟨_, _, _, L.val_mem f, (L.val_mem_van o f).2 m, L.val_fil f, (L.lead_eq f).symm⟩))
  · obtain ⟨b, n, m⟩ := ge (ptOf w) d u h m
    obtain ⟨a, n', m⟩ := local_span (P := (ptOf w).ideal) (I := y.ideal.map L.lead.toRingHom) (by
      rintro _ ⟨g, n, f, h, v, fil, rfl⟩
      obtain ⟨s, a, ne, deg, e⟩ := L.has (ptOf w) h fil
      refine ⟨_, ne, Set.mem_of_eq_of_mem ?_ (Ideal.mem_map_of_mem L.lead.toRingHom ((L.val_mem_van o a).1 (e ▸ Ideal.mul_mem_left _ _ v)))⟩
      rw [L.lead_eq, ← Chart.coeff_mul (L.val_fil s) fil, ← deg, ← e, ← L.lead_eq]; rfl) _ m
    exact ⟨a * b, mem_ptOf.not.1 ((ptOf w).isPrime.mul_notMem n' n), Set.mem_of_eq_of_mem (mul_assoc a b u) m⟩
  obtain ⟨s, n, a, d, e⟩ := (immersion_sat (T c.1).θ).surj w h
  exact ⟨_, n, e ▸ Ideal.mem_map_of_mem _ ((mem ⟨_, a, d⟩).2 (e ▸ J.mul_mem_left _ m))⟩

theorem moduleKClass_initial (o : R.Over y x) : moduleKClass _ (L.map.pull y.sheaf) = KGroup.of _ ((T c.1).stack.O.quot ((𝒦.chart c.2).initial x : Ideal (T c.1).stack.A)) :=
  L.moduleKClass_sheaf o _ ((𝒦.chart c.2).leads x) le_rfl (fun z _ u _ m => ⟨1, z.ideal.one_notMem, (one_mul u).symm ▸ m⟩)
    fun a => ⟨fun m => Chart.initial_le _ m, fun m => Ideal.subset_span ⟨_, a.mem, m⟩⟩

end Leads
end ArthurParameters.Cut.Special
