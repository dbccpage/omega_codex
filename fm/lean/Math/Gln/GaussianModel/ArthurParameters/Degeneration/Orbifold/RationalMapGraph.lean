import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.Defs
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedMaps

noncomputable section
namespace ArthurParameters.Cut.Orbifold₂
open RamanujanBound Variety Function
variable {k K : Type} [Field k] [Field K] {X Y W : Variety k} {Γ : Type} [Group Γ]

variable (X Y) in
structure Pre where
  ring : X.A →ₐ[k] Y.A
  deg : X.G →+ Y.G
  map_mem {g : X.G} {a : X.A} : a ∈ X.deg g → ring a ∈ Y.deg (deg g)

namespace Pre
variable (r : Pre X Y)

@[simps] def form (s : X.Form) : Y.Form := ⟨_, _, r.map_mem s.mem⟩

def comp (f : Map W Y) [f.Linear] : Pre X W := ⟨f.alg.comp r.ring, f.deg.comp r.deg, fun h => f.map_mem (r.map_mem h)⟩

def Rel (y : Y.Point) (x : X.Point) : Prop :=
  ∀ (a b : X.Form) (a' b' : Y.Form), a.deg = b.deg → a'.deg = b'.deg → a'.val * r.ring b.val = b'.val * r.ring a.val →
    a'.val ∉ y.ideal → b.val ∉ x.ideal → a.val ∉ x.ideal ∧ b'.val ∉ y.ideal

structure Covers (C : X.Covering Γ) (D : Y.Covering Γ) : Prop where
  mem_Z {y x} : r.Rel y x → (y ∈ D.Z ↔ x ∈ C.Z)
  gauge : ∃ γ : Y.Point → X.Point → Γ, ∀ y y' x x', r.Rel y x → r.Rel y' x' → y ∈ D.Z → y ≤ y' → x ≤ x' →
    D.move y y' * γ y' x' = γ y x * C.move x x'

variable {r}

theorem Rel.map {X' Y' : Variety K} {r' : Pre X' Y'} {y x} (h : r'.Rel y x) (u : Map X' X) (v : Map Y' Y)
    (e : ∀ a, r'.ring (u.ring a) = v.ring (r.ring a)) : r.Rel (v.pt y) (u.pt x) := fun a b a' b' d d' q => by
  rw [u.mem_pt a.mem, u.mem_pt b.mem, v.mem_pt a'.mem, v.mem_pt b'.mem]
  exact h (u.form a) (u.form b) (v.form a') (v.form b') (congrArg u.deg d) (congrArg v.deg d') (by simpa [e] using congrArg v.ring q)

theorem Covers.comp {C : X.Covering Γ} {D : Y.Covering Γ} (h : r.Covers C D) (f : Map W Y) [f.Linear] : (r.comp f).Covers C (D.comap f) := by
  have rel {y x} (h : (r.comp f).Rel y x) : r.Rel (f.pt y) x := by simpa using h.map (r := r) (.id X) f fun _ => rfl
  obtain ⟨γ, e⟩ := h.gauge
  exact ⟨fun q => (D.hom f).mem_Z.trans (h.mem_Z (rel q)), fun y => γ (f.pt y),
    fun _ _ _ _ a b z l => e _ _ _ _ (rel a) (rel b) ((D.hom f).mem_Z.1 z) (f.pt_mono l)⟩

end Pre

variable (Y) in
structure Model where
  V : Variety k
  [projective : V.Projective]
  [integral : V.Integral]
  π : Map V Y
  [linear : π.Linear]
  ev : Pre V Y
  ev_π (a) : ev.ring (π.ring a) = a
  deg_π (g) : ev.deg (π.deg g) = g
  eq_zero {g a} : a ∈ V.deg g → ev.ring a = 0 → a = 0
  generic (s : V.Form) : s.val ∈ V.generic.ideal ↔ ev.ring s.val ∈ Y.torsion Y.A

attribute [instance] Model.projective Model.integral Model.linear
attribute [simp] Model.ev_π Model.deg_π

namespace Model
variable (G : Model Y)

theorem ext {g a b} (ha : a ∈ G.V.deg g) (hb : b ∈ G.V.deg g) (e : G.ev.ring a = G.ev.ring b) : a = b :=
  sub_eq_zero.1 (G.eq_zero (sub_mem ha hb) (by rw [map_sub, e, sub_self]))

variable [Y.Integral]

theorem surjective [Y.Projective] : Surjective G.π.pt := G.π.surjective_of_le fun y => ⟨G.V.generic, le_of_forms fun s m =>
  y.torsion_le (by simpa using (G.generic (G.π.form s)).1 ((G.π.mem_pt s.mem).1 m))⟩

instance [IsDomain Y.A] : IsDomain G.V.A :=
  have e : G.V.generic.ideal = ⊥ := le_bot_iff.1 <| le_of_forms fun s m =>
    G.eq_zero s.mem (Y.generic_eq_bot.le (Y.generic_ideal.ge ((G.generic s).1 m)))
  have : (⊥ : Ideal G.V.A).IsPrime := e ▸ G.V.generic.isPrime
  .of_bot_isPrime _

end Model

structure Graph (r : Pre X Y) extends Model Y where
  f : Map V X
  [linear_f : f.Linear]
  ev_f (a) : ev.ring (f.ring a) = r.ring a
  mem_irr {a b} : a ∈ X.irr → b ∈ Y.irr → f.ring a * π.ring b ∈ V.irr
  wt : V.G →+ X.G
  deg_eq (g) : π.deg (ev.deg g) = g + π.deg (r.deg (wt g)) - f.deg (wt g)

attribute [instance] Graph.linear_f
attribute [simp] Graph.ev_f

theorem Pre.graph [X.Projective] [Y.Projective] [Y.Integral] (r : Pre X Y) (h : ∃ a ∈ X.irr, r.ring a ∉ Y.generic.ideal) : Nonempty (Graph r) := by
  obtain ⟨e, e₁, e₂, mem⟩ : ∃ e : (X.prod Y).A →ₐ[k] Y.A, (∀ a, e ((X.fst Y).ring a) = r.ring a) ∧ (∀ a, e ((X.snd Y).ring a) = a) ∧
      ∀ g : X.G × Y.G, ∀ a ∈ (X.prod Y).deg g, e a ∈ Y.deg (r.deg g.1 + g.2) :=
    ⟨Algebra.TensorProduct.productMap r.ring (.id k Y.A), Algebra.TensorProduct.productMap_left_apply _ _,
      Algebra.TensorProduct.productMap_right_apply _ _, fun g _ h =>
      prod_induction (C := fun a => Algebra.TensorProduct.productMap r.ring (.id k Y.A) a ∈ Y.deg _) h (fun _ a _ b => Y.mul_mem (r.map_mem a) b)
        fun _ _ a b => by rw [map_add]; exact add_mem a b⟩
  let J := (X.prod Y).core (RingHom.ker e)
  let V := (X.prod Y).cut J
  let π : Map V Y := (X.snd Y).comp (cutMap _ J)
  let ev : Pre V Y := ⟨Ideal.Quotient.liftₐ J e fun _ m => core_le m, r.deg.coprod (.id _), by rintro _ _ ⟨a, m, rfl⟩; exact mem _ a m⟩
  have ev_π (a) : ev.ring (π.ring a) = a := e₂ a
  have zero {g a} : a ∈ V.deg g → ev.ring a = 0 → a = 0 := by
    rintro ⟨a, m, rfl⟩ z; exact Ideal.Quotient.eq_zero_iff_mem.2 ((mem_core m).2 z)
  obtain ⟨a, ha, n⟩ := h
  obtain ⟨b, hb, n'⟩ := Y.generic.exists_form
  let η : V.Point := .of (Y.generic.ideal.comap ev.ring) fun l => Y.generic.isPrime.mul_notMem n n' <| by
    rw [← e₁, ← e₂ b.val, ← map_mul]
    exact l (Ideal.mem_map_of_mem (Ideal.Quotient.mk J) (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ha) (Ideal.mem_map_of_mem _ hb)))
  have iff (s : V.Form) : s.val ∈ η.ideal ↔ ev.ring s.val ∈ Y.torsion Y.A := Y.generic_ideal ▸ mem_core s.mem
  have le : η.ideal ≤ V.torsion V.A := le_of_forms fun s m => mem_torsion_iff_forms.2 fun x => by
    obtain ⟨t, n, z⟩ := mem_torsion_iff_forms.1 ((iff s).1 m) (π.pt x)
    exact ⟨π.form t, (π.mem_pt t.mem).not.1 n, zero (π.form t * s).mem (by simpa [ev_π] using z)⟩
  have : V.Integral := ⟨η, le⟩
  have gen : η = V.generic := le_antisymm (le.trans V.generic_ideal.ge) (generic_le _)
  refine ⟨⟨⟨V, π, ev, ev_π, fun g => ?_, zero, gen ▸ iff⟩, (X.fst Y).comp (cutMap _ J), e₁,
    fun ha hb => (map_mul (Ideal.Quotient.mk J) ..).subst (motive := (· ∈ V.irr))
      (Ideal.mem_map_of_mem _ (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ha) (Ideal.mem_map_of_mem _ hb))), AddMonoidHom.fst X.G Y.G, fun (g : X.G × Y.G) => ?_⟩⟩
  · show r.deg 0 + g = g; simp
  · exact Prod.ext (show 0 = g.1 + 0 - g.1 by simp) (show r.deg g.1 + g.2 = g.2 + r.deg g.1 - 0 by abel)

namespace Graph
variable {r : Pre X Y} (G : Graph r)

theorem rel (x : G.V.Point) : r.Rel (G.π.pt x) (G.f.pt x) := fun a b a' b' d d' e => by
  have : G.π.ring a'.val * G.f.ring b.val = G.π.ring b'.val * G.f.ring a.val :=
    G.ext (G.π.form a' * G.f.form b).mem (by simpa [d, d'] using (G.π.form b' * G.f.form a).mem) (by simpa)
  have := congr($this ∈ x.ideal)
  rw [x.isPrime.mul_mem_iff_mem_or_mem, x.isPrime.mul_mem_iff_mem_or_mem] at this
  rw [G.f.mem_pt a.mem, G.f.mem_pt b.mem, G.π.mem_pt a'.mem, G.π.mem_pt b'.mem]
  exact fun u v => (not_or.1 (this ▸ not_or.2 ⟨u, v⟩)).symm

end Graph

theorem Pre.exists_graph [X.Projective] [X.Integral] [Y.Projective] [Y.Integral] (r : Pre X Y)
    (h : ∀ s : X.Form, r.ring s.val ∈ Y.generic.ideal → s.val ∈ X.generic.ideal) : ∃ G : Graph r, Surjective G.f.pt := by
  obtain ⟨s, m, n⟩ := X.generic.exists_form
  obtain ⟨G⟩ := r.graph ⟨_, m, mt (h s) n⟩
  exact ⟨G, G.f.surjective_of_le fun x => ⟨G.V.generic, le_of_forms fun s m => generic_le x <| h s <| by
    simpa [generic_ideal] using (G.generic (G.f.form s)).1 ((G.f.mem_pt s.mem).1 m)⟩⟩

end ArthurParameters.Cut.Orbifold₂
