import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.RationalMapGraph
import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.FormalFunctions
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Main

noncomputable section
namespace ArthurParameters.Cut.Orbifold₂
open RamanujanBound Variety Function Filter Lefschetz₂
variable {k : Type} [Field k] {X Y : Variety k} [Y.Projective]

theorem exists_near_of_fibre [X.Projective] (f : Map X Y) [f.Linear] {J : Ideal X.A} [X.Homog J] {a : X.Form} {y : Y.Point}
    (h : ∀ x, f.pt x = y → a.val ∈ x.near J) : ∃ s : Y.Form, s.val ∉ y.ideal ∧ ∀ x : X.Point, f.ring s.val * a.val ∈ x.near J := by
  let K := X.core (Submodule.comap (LinearMap.toSpanSingleton X.A X.A a.val) J)
  obtain ⟨s, -, n, H⟩ := f.exists_chart_subset (isClosed_zeros K).isOpen_compl fun x e m =>
    (h x e).elim fun t c => c.1 (m ((mem_core t.mem).2 c.2))
  obtain ⟨i, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg ((zeros_subset_iff (I := K) (J := .span {f.ring s.val})).1 fun x m => by
    simpa using not_not.1 fun n => H x n m) (IsNoetherian.noetherian _)
  refine ⟨s ^ i, mt (y.isPrime.mem_of_pow_mem i) n, fun x => ?_⟩
  obtain ⟨t, m, n⟩ := x.exists_form
  refine ⟨t ^ i, mt (x.isPrime.mem_of_pow_mem i) n, ?_⟩
  have : (f.ring s.val * t.val) ^ i * a.val ∈ J :=
    core_le (X := X) (I := Submodule.comap (LinearMap.toSpanSingleton X.A X.A a.val) J) (le (Ideal.pow_mem_pow (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) m) i))
  convert this using 1; simp; ring

namespace Model
variable (G : Model Y) (I : Ideal Y.A)

def Faithful (g : G.V.G) : Prop := ∀ (n : ℕ) y d, ∀ a ∈ G.V.deg (G.π.deg d + g),
  (∀ x, G.π.pt x = y → a ∈ x.near (I.map G.π.ring ^ n)) → G.ev.ring a ∈ y.near (I ^ n)

variable [Y.Homog I]

theorem eventually_faithful {h} (pol : G.V.Polarises h) (gen : G.V.Generated h) (g) : ∀ᶠ b : ℕ in atTop, G.Faithful I (g + b • h) := by
  let q := G.V.O.toQuot (G.V.torsion G.V.O)
  refine (eventually_pushes G.π (N := G.V.O.quot (G.V.torsion G.V.O)) I torsion_quot_torsion pol gen g).mono fun b D n y d a ha H => ?_
  obtain ⟨s, hs, H⟩ := exists_near_of_fibre G.π (a := ⟨_, a, ha⟩) H
  have map : Submodule.map q.hom (I.map G.π.ring ^ n) = I.map G.π.ring ^ n • ⊤ := by
    rw [← LinearMap.range_eq_top.2 (show Surjective q.hom from Submodule.mkQ_surjective _), ← Submodule.map_top, ← Submodule.map_smul'']; simp
  obtain ⟨t, ht, m⟩ := D.inj n y (s.deg + d) (q (G.π.ring s.val * a)) (q.map_mem (G.V.mul_mem (G.π.map_mem s.mem) ha (by rw [map_add, add_assoc])))
    fun x => Point.map_near (H x) q.hom fun _ m => Point.le_near (map.le ⟨_, m, rfl⟩)
  rw [← map, ← map_smul] at m
  obtain ⟨c, m, e⟩ := m
  have le : G.V.generic.ideal ≤ Ideal.comap G.ev.ring (Y.torsion Y.A) := le_of_forms fun s => (G.generic s).1
  obtain ⟨u, hu, z⟩ := mem_torsion_iff_forms.1 (le (G.V.generic_ideal.ge ((Submodule.Quotient.eq _).1 e))) y
  have le : I.map G.π.ring ^ n ≤ (I ^ n).comap G.ev.ring := by rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]; intro; simp
  refine Point.near_of_smul hs (Point.near_of_smul ht ⟨u, hu, ?_⟩)
  convert Ideal.mul_mem_left (I ^ n) u.val (le m) using 1
  symm; simpa [mul_sub, sub_eq_zero] using z

theorem exists_faithful (g) : ∃ u : G.V.Form, u.val ∉ G.V.generic.ideal ∧ G.Faithful I (g + u.deg) := by
  obtain ⟨h, pol, gen⟩ := G.V.exists_polarises_generated
  obtain ⟨b, H⟩ := (G.eventually_faithful I pol gen g).exists
  obtain ⟨u, hu, n⟩ := gen.nsmul b G.V.generic
  exact ⟨⟨_, u, hu⟩, n, H⟩

variable {I} in
theorem weakLefschetz_of_map_proj [Y.Integral] (w : G.V.WeakLefschetz₃ (I.map G.π.ring)) : Y.WeakLefschetz₃ I := by
  obtain ⟨x, z⟩ := w.nonempty
  refine weakLef_of_denominator ⟨_, G.π.le_pt.2 z⟩ fun g => ?_
  obtain ⟨s, hs, H⟩ := w.out (G.π.deg g) x z
  obtain ⟨u, hu, faith⟩ := G.exists_faithful I s.deg
  refine ⟨_, (G.generic (u * s)).not.1 (G.V.generic.isPrime.mul_notMem hu fun m => hs (generic_le x m)), fun F hF => ?_⟩
  have mem := G.π.formal_mem (M := Y.O) (N := G.V.O) (h := subset_rfl) G.π.ring.toSemilinearMap (fun _ _ => G.π.map_mem) hF
  obtain ⟨m, hm, e⟩ := Mod.exists_numerator mem s.mem (H _ mem)
  refine ⟨G.ev.ring (u.val * m), formal_ext fun n y _ => ?_⟩
  obtain ⟨n', l, p⟩ := ((eventually_ge_atTop n).and (G.π.formal_approx G.π.ring.toSemilinearMap subset_rfl F n)).exists
  obtain ⟨t, ht, b, hb, a⟩ := Mod.exists_approx hF n' y
  obtain ⟨v, hv, c⟩ := faith n y (t.deg + g) (u.val * (s.val * G.π.ring b - G.π.ring t.val * m))
    (G.V.mul_mem u.mem (sub_mem (G.V.mul_mem s.mem (G.π.map_mem hb) rfl) (G.V.mul_mem (G.π.map_mem t.mem) hm (by rw [map_add]; abel))))
    fun x _ => Submodule.smul_mem _ u.val (by simpa using (p _ _ a).compat (smul_eq_toFormal.1 e n) x)
  refine ⟨v * t, y.isPrime.mul_notMem hv ht, _, (((a.mono l).mul_left v.val).smul _).congr ?_, approx_toFormal ..⟩
  simp only [smul_eq_mul, Ideal.mul_top]
  convert c using 1; simp; ring

end Model

theorem Pre.weakLefschetz_of_birational [X.Projective] [X.Integral] [Y.Integral] (r : Pre X Y) (h : ∀ s : X.Form, r.ring s.val ∈ Y.generic.ideal → s.val ∈ X.generic.ideal)
    {I : Ideal X.A} {J : Ideal Y.A} [X.Homog I] [Y.Homog J] (z : ∀ {y x}, r.Rel y x → (y ∈ Y.zeros J ↔ x ∈ X.zeros I)) (w : X.WeakLefschetz₃ I) : Y.WeakLefschetz₃ J := by
  obtain ⟨G, s⟩ := r.exists_graph h
  exact G.weakLefschetz_of_map_proj ((w.comap G.f s).of_zeros_eq (by rw [G.f.zeros_map, G.π.zeros_map]; exact Set.ext fun x => (z (G.rel x)).symm))

end ArthurParameters.Cut.Orbifold₂
