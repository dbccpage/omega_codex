import Gln.GaussianModel.ArthurParameters.Degeneration.Stack.Pullback
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.DirectImage
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ClosedSubscheme
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.EulerCharacteristic

noncomputable section
namespace ArthurParameters.Cut.Special
open RamanujanBound Variety Function CategoryTheory
variable {k : Type} [Field k] {X Y : Variety k} {f : Map Y X} {I : Ideal X.A} {U V W : X.Mod} {P Q R : Y.Mod} {B : Type*} [AddCommGroup B]

variable (f I) in
structure Immersion : Prop where
  ker : ∀ a ∈ I, f.ring a = 0
  inj (y : Y.Point) (a : X.Form) : f.ring a.val = 0 → ∃ s : X.Form, f.ring s.val ∉ y.ideal ∧ s.val * a.val ∈ I
  surj (y : Y.Point) {g : X.G} {b : Y.A} : b ∈ Y.deg (f.deg g) → ∃ s : X.Form, f.ring s.val ∉ y.ideal ∧ ∃ a ∈ X.deg (s.deg + g), f.ring a = f.ring s.val * b
  deg (y : Y.Point) (e : Y.G) : ∃ g, f.deg g - e ∈ y.cone

variable (I V) in
def Kills : Prop := ∀ a ∈ I, ∀ v : V, a • v = 0

def Measure (L : Y.Mod → B) : Prop := ∀ ⦃P Q R : Y.Mod⦄ (u : P ⟶ Q) (v : Q ⟶ R), Y.Coherent Q → (∀ m, v (u m) = 0) →
  Y.InjOn .univ u.hom → Y.ExactOn .univ u.hom v.hom → Y.SurjOn .univ v.hom → L Q = L P + L R

namespace Measure
variable {L : Y.Mod → B} (h : Measure L)
include h

theorem null (n : Y.Null P) : L P = 0 := left_eq_add.1 <| h 0 (𝟙 P) n.coherent (fun _ => rfl) (.of_null fun m _ => n m)
  ((exactOn_zero_left _).2 (.of_injective injective_id)) (.of_surjective surjective_id)

theorem of_isoOn (o : Y.Coherent Q) (u : P ⟶ Q) (i : Y.IsoOn .univ u.hom) : L Q = L P := by
  rw [h u (Q.toQuot u.hom.range) o (by simp) i.inj (.of_exact (LinearMap.exact_map_mkQ_range _)) (.of_surjective (Submodule.mkQ_surjective _)),
    h.null (P := Q.quot _) ((Mod.surjOn_univ u).1 i.surj), add_zero]

theorem of_like (o : Y.Coherent P) (o' : Y.Coherent Q) : Mod.Like .univ P Q → L P = L Q := fun ⟨_, u, v, a, b⟩ => (h.of_isoOn o u a).trans (h.of_isoOn o' v b).symm

theorem map {B' F : Type*} [AddCommGroup B'] [FunLike F B B'] [AddMonoidHomClass F B B'] (φ : F) : Measure fun P => φ (L P) :=
  fun _ _ _ u v o z i e s => (congrArg φ (h u v o z i e s)).trans (map_add ..)

theorem pull (flat : f.FlatOn .univ) : IsAdditive .univ fun V => L (f.pull V) where
  null n := h.null (n.pull f)
  exact u v o i e s := h (f.pullMap u) (f.pullMap v) (o.1.pull f) (f.pullLin_exact e s).apply_apply_eq_zero (flat u i) (.of_exact (f.pullLin_exact e s))
    (.of_surjective (f.pullLin_surjective s))

end Measure

namespace Immersion
variable (h : Immersion f I)
include h

theorem exists_dvd {y : Y.Point} (c : Y.Form) (n : c.val ∉ y.ideal) : ∃ a : X.Form, f.ring a.val ∉ y.ideal ∧ c.val ∣ f.ring a.val := by
  obtain ⟨g, b, d, n'⟩ := h.deg y c.deg
  obtain ⟨s, ns, a, d, e⟩ := h.surj y (g := g) (Y.mul_mem d c.mem)
  exact ⟨⟨_, a, d⟩, e ▸ y.isPrime.mul_notMem ns (y.isPrime.mul_notMem n' n), e ▸ (dvd_mul_left ..).mul_left _⟩

theorem exists_toPull (y : Y.Point) {g : X.G} {v : f.Pull V} (hv : v ∈ (f.pull V).deg (f.deg g)) :
    ∃ s : X.Form, f.ring s.val ∉ y.ideal ∧ ∃ m ∈ V.deg (s.deg + g), f.toPull V m = f.ring s.val • v := by
  refine f.pull_induction hv (fun d l b hb m hm e => ?_) ?_
  · obtain ⟨s, n, a, ha, z⟩ := h.surj y (g := g - l) (b := b) (by rwa [map_sub, ← e, add_sub_cancel_right])
    exact ⟨s, n, a • m, V.smul_mem' ha hm, by simp [z, mul_smul]⟩
  rintro v w ⟨s, n, a, ha, e⟩ ⟨t, n', b, hb, e'⟩
  exact ⟨s * t, by simpa using y.isPrime.mul_notMem n n', t.val • a + s.val • b,
    add_mem (V.smul_mem' t.mem ha (by simp; abel)) (V.smul_mem' s.mem hb (by simp; abel)), by simp [e, e', smul_smul, mul_comm]⟩

theorem killed (kill : Kills I V) (y : Y.Point) {g : X.G} {m : V} (hm : m ∈ V.deg g) (z : f.toPull V m = 0) : m ∈ (f.pt y).killed V := by
  obtain ⟨ι, d, u, s⟩ := V.exists_free
  obtain ⟨v, hv, rfl⟩ := Mod.exists_preimage u hm (s m)
  obtain ⟨w, hw, e⟩ := Mod.exists_preimage (f.pullMap ((X.free d).incl u.hom.ker)) (f.toPull_mem hv)
    ((f.pullLin_exact u.hom.exact_subtype_ker_map s (f.toPull _ v)).1 z)
  obtain ⟨s, n, r, hr, q⟩ := h.exists_toPull y hw
  have : f.toPull (X.free d) (s.val • v - r.1) = 0 := by rw [map_sub, map_smulₛₗ, ← e, ← map_smul, ← q]; exact sub_self _
  replace := (f.pullFree_toPull d _).symm.trans ((congrArg _ this).trans (map_zero _))
  refine Point.killed_of_smul ((f.mem_pt s.mem).not.2 n) ?_
  rw [show s.val • u v = u (s.val • v - r.1) by simp [show u r.1 = 0 from r.2], ← Finsupp.sum_single (s.val • v - r.1), map_finsuppSum]
  refine sum_mem fun i _ => ?_
  obtain ⟨t, n, z⟩ := h.inj y ⟨_, _, Mod.mem_free.1 (sub_mem ((X.free d).smul_mem s.mem hv) hr) i⟩ (DFunLike.congr_fun this i)
  exact Point.mem_killed.2 ⟨_, (f.mem_pt t.mem).not.2 n, by beta_reduce; rw [← Finsupp.smul_single_one, map_smul, smul_smul]; exact kill _ z _⟩

theorem injOn (kill : Kills I V) (u : U ⟶ V) (i : Injective u) : Y.InjOn .univ (f.pullLin u.hom) := Mod.injOn_of_deg (f.pullMap u) fun y _ d v hv z => by
  obtain ⟨g, b, hb, nb⟩ := h.deg y d
  obtain ⟨s, n, m, hm, e⟩ := h.exists_toPull y (g := g) ((f.pull U).smul_mem' hb hv)
  obtain ⟨a, na, z⟩ := Point.mem_killed.1 <| h.killed kill y (u.map_mem hm) (by
    rw [← f.pullLin_toPull, e, map_smul, map_smul]; exact smul_eq_zero_of_right _ (smul_eq_zero_of_right _ z))
  obtain ⟨t, nt, z : _ = (0 : U)⟩ := U.exists_form_smul_mem (S := ⊥) hm na (i (by simpa))
  exact ⟨_, y.isPrime.mul_notMem ((f.mem_pt t.mem).not.1 nt) (y.isPrime.mul_notMem n nb), by rw [mul_smul, mul_smul, ← e, ← map_smulₛₗ, z, map_zero]⟩

omit h in
theorem flatOn (h : Immersion f ⊥) : f.FlatOn .univ := fun _ _ => h.injOn (by simp [Kills])

variable [X.Homog I]

theorem kills_push : Kills I (f.push P) := fun _ m => (f.push P).induction (fun _ v hv =>
  le_of_forms (J := (LinearMap.toSpanSingleton X.A _ v).ker) (fun s m => f.push_eq (Mod.smul_mem _ s.mem hv) (zero_mem _) (by simp [h.ker _ m])) m)
  (by simp +contextual)

variable (onto : X.zeros I ⊆ .range f.pt)
include onto

omit h in
theorem everywhere {p : X.A → Prop} (one : ∀ y : Y.Point, ∃ s : X.Form, f.ring s.val ∉ y.ideal ∧ p s.val) (two : ∀ a ∈ I, p a) (x : X.Point) : ∃ a ∉ x.ideal, p a := by
  by_cases m : I ≤ x.ideal
  · obtain ⟨y, rfl⟩ := onto m
    exact (one y).elim fun s h => ⟨_, (f.mem_pt s.mem).not.2 h.1, h.2⟩
  exact (exists_form m).elim fun s h => ⟨_, h.2, two _ h.1⟩

theorem injOn_push {u : P ⟶ Q} (i : Y.InjOn .univ u.hom) : X.InjOn .univ (f.pushMap u).hom :=
  Mod.injOn_of_deg _ fun x _ _ m hm z => everywhere onto (fun y => by
    obtain ⟨c, n, z⟩ := (Mod.injOn_iff u).1 i y trivial (f.fromPush P m) (by simpa using congrArg (f.fromPush Q) z)
    obtain ⟨a, n, b, e⟩ := h.exists_dvd c n
    exact ⟨a, n, f.push_eq (Mod.smul_mem _ a.mem hm) (zero_mem _) (by simp [e, mul_comm c.val, mul_smul, z])⟩) (fun a ha => h.kills_push a ha m) x

theorem exists_push (u : P ⟶ Q) {g} {m : f.push Q} (hm : m ∈ (f.push Q).deg g) (H : ∀ y : Y.Point, ∃ s : Y.Form, s.val ∉ y.ideal ∧ ∃ n, u n = s.val • f.fromPush Q m) :
    ∀ x : X.Point, ∃ a ∉ x.ideal, ∃ n, f.pushMap u n = a • m := everywhere onto (fun y => by
  obtain ⟨c, n, p, z⟩ := H y
  obtain ⟨a, n, b, e⟩ := h.exists_dvd c n
  exact ⟨a, n, f.exists_pushMap u (Mod.smul_mem _ a.mem hm) ⟨b • p, by simp [e, mul_comm c.val, mul_smul, z]⟩⟩) fun a ha => ⟨0, by rw [h.kills_push a ha, map_zero]⟩

theorem surjOn_push {u : P ⟶ Q} (s : Y.SurjOn .univ u.hom) : X.SurjOn .univ (f.pushMap u).hom :=
  Mod.surjOn_of_deg _ fun x _ _ _ hm => h.exists_push onto u hm (fun y => (Mod.surjOn_iff u).1 s y trivial _) x

theorem isoOn_unit (kill : Kills I V) : X.IsoOn .univ (f.unit V).hom := by
  refine .mk (Mod.injOn_of_deg _ fun x _ d m hm z => everywhere onto (fun y => ?_) (fun a ha => kill a ha m) x)
    (Mod.surjOn_of_deg _ fun x _ d v hv => everywhere onto (fun y => ?_) (fun a ha => ⟨0, by rw [h.kills_push a ha, map_zero]⟩) x)
  · obtain ⟨a, n, z⟩ := Point.mem_killed.1 (h.killed kill y hm ((f.fromPush_pushLift (f.pull V) V _ _ m).symm.trans ((congrArg _ z).trans (map_zero _))))
    exact (V.exists_form_smul_mem (S := ⊥) hm n z).imp fun s => .imp_left (f.mem_pt s.mem).not.1
  obtain ⟨s, n, m, hm, e⟩ := h.exists_toPull y (f.fromPush_mem hv)
  exact ⟨s, n, m, f.push_eq ((f.unit V).map_mem hm) (Mod.smul_mem _ s.mem hv) ((f.fromPush_pushLift ..).trans (by simpa))⟩

theorem injOn_of_pull (kill : Kills I U) {u : U ⟶ V} (i : Y.InjOn .univ (f.pullLin u.hom)) : X.InjOn .univ u.hom := by
  have := (h.injOn_push onto (u := f.pullMap u) i).comp (h.isoOn_unit onto kill).inj
  rw [← Mod.hom_comp, show f.unit U ≫ f.pushMap (f.pullMap u) = u ≫ f.unit V from (f.adjunction.unit.naturality u).symm] at this
  exact this.of_comp

omit onto in
theorem isoOn_counit : Y.IsoOn .univ (f.counit P).hom := by
  refine .mk (Mod.injOn_of_deg _ fun y _ d v hv z => ?_) (Mod.surjOn_of_deg _ fun y _ d v hv => ?_) <;> obtain ⟨g, b, hb, nb⟩ := h.deg y d
  · obtain ⟨s, n, m, hm, e⟩ := h.exists_toPull y (g := g) (Mod.smul_mem' _ hb hv)
    obtain rfl : m = 0 := f.push_eq hm (zero_mem _) ((f.descLin_toPull (f.fromPush P) m).symm.trans (by
      rw [e, map_smul, map_smul, map_zero]; exact smul_eq_zero_of_right _ (smul_eq_zero_of_right _ z)))
    exact ⟨_, y.isPrime.mul_notMem n nb, by rw [mul_smul, ← e, map_zero]⟩
  exact ⟨b, nb, f.toPull _ (f.toPush P g ⟨_, P.smul_mem' hb hv⟩), by simp⟩

theorem tight (P : Y.Mod) : f.Tight P := f.tight_of_le <| Ideal.map_le_iff_le_comap.2 <| by
  rw [Ideal.comap_radical]
  refine (zeros_eq_empty_iff.1 (Set.eq_empty_of_forall_notMem fun x m => ?_)).trans (Ideal.radical_mono core_le)
  obtain ⟨y, rfl⟩ := onto (le_trans (le_core.2 fun a ha => by simp [h.ker a ha]) m)
  obtain ⟨c, irr, n⟩ := y.exists_form
  obtain ⟨a, n, d⟩ := h.exists_dvd c n
  exact n ((f.mem_pt a.mem).1 (m ((mem_core a.mem).2 (Y.irr.mem_of_dvd d irr))))

theorem euler_pull [f.Linear] (kill : Kills I V) : (f.pull V).euler 0 = V.euler 0 := by
  rw [← f.deg.map_zero, (h.tight onto _).same_push.euler, Mod.euler_congr (f.unit V) (h.isoOn_unit onto kill)]

variable [IsNoetherianRing X.A] [IsDomain Y.A] [Nonempty Y.Point]

theorem on_push (o : Y.Coherent P) : (f.push P).IsCoherentSupportedIn (X.zeros I) := by
  refine ⟨?_, supp_subset_zeros fun a m => Module.mem_annihilator.2 (h.kills_push a m)⟩
  have surj {P Q : Y.Mod} (u : P ⟶ Q) (s : Y.SurjOn .univ u.hom) := Mod.coherent_of_surjOn _ (h.surjOn_push onto s)
  have line e : X.Coherent (f.push (Y.O.twist e)) := by
    obtain ⟨g, b, hb, nb⟩ := h.deg (Classical.arbitrary _) e
    refine Mod.coherent_of_injOn (f.pushMap (N' := Y.O.twist (f.deg g)) ⟨LinearMap.lsmul Y.A Y.A b, fun m => Y.mul_mem hb m⟩)
      (.of_injective (f.pushMap_injective (mul_right_injective₀ fun z => nb (z ▸ zero_mem _)))) ?_
    have deg d a (m : a ∈ X.deg (d + g)) : f.ring a ∈ Y.deg (f.deg d + f.deg g) := map_add f.deg .. ▸ f.map_mem m
    let u := f.pushLift (Y.O.twist (f.deg g)) (X.O.twist g) f.ring.toSemilinearMap deg
    refine Mod.coherent_of_surjOn u (Mod.surjOn_of_deg _ fun x _ d v hv => everywhere onto (fun y => ?_) (fun a ha => ⟨0, by rw [h.kills_push a ha, map_zero]⟩) x) .of_finite
    obtain ⟨s, n, a, ha, e⟩ := h.surj y (g := d + g) ((congrArg Y.deg (f.deg.map_add d g)).ge (f.fromPush_mem hv))
    exact ⟨s, n, a, f.push_eq (u.map_mem ((congrArg X.deg (add_assoc s.deg d g)).ge ha)) (Mod.smul_mem _ s.mem hv) ((f.fromPush_pushLift ..).trans (by simpa))⟩
  have fin (n : ℕ) : ∀ (P : Y.Mod) (d : Fin n → Y.G) (v : Fin n → P), (∀ i, v i ∈ P.deg (d i)) → Y.Null (P ⧸ Submodule.span Y.A (.range v)) → X.Coherent (f.push P) := by
    induction n with
    | zero => exact fun P _ v _ z => surj (0 : Y.O.twist 0 ⟶ P) (.of_null (by rwa [Set.range_eq_empty, Submodule.span_empty, ← LinearMap.range_zero (M := Y.A) (τ₁₂ := .id Y.A)] at z)) (line 0)
    | succ n ih =>
      intro P d v hv z
      let u : Y.O.twist (-d 0) ⟶ P := ⟨LinearMap.toSpanSingleton Y.A P (v 0), fun m => P.smul_mem' m (hv 0)⟩
      let q := P.toQuot u.hom.range
      refine .of_exact (line _) (ih _ (d ·.succ) (fun i => q (v i.succ)) (fun _ => q.map_mem (hv _)) (z.of_surjective (Submodule.mapQ _ _ q.hom ?_) ?_))
        (f.pushMap_exact (u := u) (v := q) (LinearMap.exact_map_mkQ_range _))
      · refine Submodule.span_le.2 (Set.range_subset_iff.2 (Fin.forall_fin_succ.2 ⟨?_, fun i => Submodule.mem_comap.2 (Submodule.subset_span ⟨i, rfl⟩)⟩))
        exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem ((Submodule.Quotient.mk_eq_zero u.hom.range).2 ⟨1, one_smul ..⟩) (zero_mem _))
      rintro ⟨⟨m⟩⟩
      exact ⟨Submodule.Quotient.mk m, rfl⟩
  obtain ⟨S, _, fg, z⟩ := o.exists_homog
  obtain ⟨n, d, v, hv, rfl⟩ := P.exists_generators fg
  exact fin n P d v hv z

theorem exists_pull (o : Y.Coherent P) : ∃ (V : X.Mod) (u : f.pull V ⟶ P), Module.Finite X.A V ∧ Kills I V ∧ Y.IsoOn .univ u.hom := by
  obtain ⟨S, _, fg, z⟩ := (h.on_push onto o).1.exists_homog
  exact ⟨_, f.pullMap ((f.push P).incl S) ≫ f.counit P, .of_fg fg, fun a m v => Subtype.ext (h.kills_push a m v.1),
    h.isoOn_counit.comp (IsoOn.pull f (S := .univ) (isoOn_subtype.2 (by simp [z.supp_eq])))⟩

theorem exists_measure {l : X.Mod → B} (a : IsAdditive (X.zeros I) l) : ∃ L : Y.Mod → B, Measure L ∧ ∀ V : X.Mod, X.Coherent V → Kills I V → L (f.pull V) = l V := by
  refine ⟨fun P => l (f.push P), fun P Q R u v o z i e s => a.of_exactOn (h.on_push onto o) (f.pushMap u) (f.pushMap v) (h.injOn_push onto i) ?_ (h.surjOn_push onto s),
    fun V o kill => (a.of_isoOn ⟨o, supp_subset_zeros fun a m => Module.mem_annihilator.2 (kill a m)⟩ _ (h.isoOn_unit onto kill)).symm⟩
  have : f.pushMap u ≫ f.pushMap v = 0 := f.push_ext (by simp [z])
  exact Mod.exactOn_of_deg _ _ (fun m => congr(($this).hom m)) fun x _ _ m hm z' => h.exists_push onto u hm
    (fun y => (Mod.exactOn_iff u v z).1 e y trivial _ (by simpa using congrArg (f.fromPush R) z')) x

end Immersion
end ArthurParameters.Cut.Special
