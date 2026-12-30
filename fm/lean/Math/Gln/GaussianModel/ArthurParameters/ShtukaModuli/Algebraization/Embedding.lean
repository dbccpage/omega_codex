import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.Proper
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.WeakLefschetz

noncomputable section
namespace ArthurParameters.Carrier.Germs
open RamanujanBound Variety MvPowerSeries

theorem nakayama {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] (N : Submodule R M) (x : PrimeSpectrum R)
    (h : ∀ m, ∃ r ∉ x.asIdeal, r • m ∈ N ⊔ x.asIdeal • ⊤) (m : M) : ∃ r ∉ x.asIdeal, r • m ∈ N := by
  refine (Module.notMem_support_iff'.1 (fun mem => ?_) (N.mkQ m)).imp fun r => .imp_right (Submodule.Quotient.mk_eq_zero N).1
  refine Module.notMem_support_iff'.2 ?_ ((Module.support_quotient (M := M ⧸ N) x.asIdeal).ge ⟨mem, le_refl x.asIdeal⟩)
  rintro ⟨⟨m⟩⟩
  refine (h m).imp fun r => .imp_right fun h => (Submodule.Quotient.mk_eq_zero _ (x := N.mkQ (r • m))).2 ?_
  exact sup_le (N.le_comap_mkQ _) (Submodule.smul_top_le_comap_smul_top _ _) h

namespace Ext
variable {k Z : Type} [Field k] {P : Variety k} {d n : ℕ} {T : Z → Germ P d} (E : Ext T) {z : Z} {g : P.G} {a : E.A}

def I : Ideal E.X.A := E.X.vanishing (.range fun z => (E.germ z).pt)
instance : E.X.Homog E.I := (show ∀ (X : Variety k) S, X.Homog (X.vanishing S) from fun _ _ => inferInstance) E.X _

theorem pt_mem (z : Z) : (E.germ z).pt ∈ E.X.zeros E.I := le_vanishing.1 le_rfl ⟨z, rfl⟩

theorem val_mem_small (h : a ∈ (E.germ z).pt.near (E.I ^ n • ⊤)) : E.val a z ∈ small n := by
  obtain ⟨s, hs, h⟩ := h
  exact (Ideal.unit_mul_mem_iff_mem _ (Germ.isUnit hs)).1 <| by
    simpa using! (E.germ z).eval_mem_small (Ideal.pow_right_mono (E.pt_mem z) n (Ideal.mul_le_left h))

theorem exists_series (F : E.X.formal E.X.A E.I) (z : Z) : ∃ f, ∀ n a m, E.X.Approx F n a m → E.val a z * f - E.val m z ∈ small n := by
  choose s hs m h using fun n => exists_approx F n (E.germ z).pt
  choose φ e using fun n => (Germ.isUnit (hs n)).dvd (a := E.val (m n) z)
  have key {n a b} (c : E.X.Approx F n a b) {j} (l : n ≤ j) : E.val a z * φ j - E.val b z ∈ small n :=
    (Ideal.unit_mul_mem_iff_mem _ (Germ.isUnit (hs j))).1 <| by
      convert E.val_mem_small (((h j).mono l).compat c (E.germ z).pt) using 1
      change E.val _ z * _ = _
      simp [show E.val (m j) z = E.val (s j).val z * φ j from e j]; ring
  let f : MvPowerSeries (Fin d) k := fun α => coeff α (φ (α.degree + 1))
  refine ⟨f, fun n a b c => ?_⟩
  have : φ n - f ∈ small n := mem_small_iff.2 fun α l => mem_small_iff (f := φ n - φ (α.degree + 1)).1
    ((Ideal.unit_mul_mem_iff_mem _ (Germ.isUnit (hs (α.degree + 1)))).1 (by rw [mul_sub, ← e]; exact key (h _) l)) α (Nat.lt_add_one _)
  convert sub_mem (key c le_rfl) (Ideal.mul_mem_left _ (E.val a z) this) using 1
  ring

variable [IsAlgClosed k] [P.Projective] [Module.Finite P.A E.A] (H : IsTube T)
include H

theorem exists_pt {x : E.X.Point} (h : x ∈ E.X.zeros E.I) : ∃ z, x ≤ (E.germ z).pt := by
  obtain ⟨y, l, max⟩ := x.exists_isMax
  obtain ⟨𝒮, proper, cover⟩ := H.proper
  choose W c e using fun S : 𝒮 => E.closed H (proper S S.2)
  obtain ⟨S, m⟩ := Set.mem_iUnion.1 <| closure_minimal (Set.range_subset_iff.2 fun z => by
    obtain ⟨S, m, y, hy, pt⟩ := cover z
    exact Set.mem_iUnion.2 ⟨⟨S, m⟩, (e _ _ (Coords.isMax_pt _)).2 ⟨y, hy, E.pt_eq H pt⟩⟩) (isClosed_iUnion_of_finite c)
    ((closure_eq_zeros (.range fun z => (E.germ z).pt)).ge (mem_zeros_of_le h l))
  exact ((e S y max).1 m).imp fun z h => l.trans h.2.ge

theorem exists_denominator (h : a ∈ (E.germ z).pt.near ((T z).pt.ideal.map E.map.ring)) (n : ℕ) :
    ∃ s : P.Form, s.val ∉ (T z).pt.ideal ∧ E.ι s.val * a ∈ E.I ^ n ⊔ (T z).pt.ideal.map E.map.ring := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, irr, hs⟩ := (T z).pt.exists_form
  have : E.X.zeros (.span {t.val} ⊔ (E.I ^ n ⊔ (T z).pt.ideal.map E.map.ring)) = ∅ := Set.eq_empty_of_forall_notMem fun x m => by
    simp only [mem_zeros, sup_le_iff, Ideal.span_singleton_le_iff_mem] at m
    obtain ⟨y, l⟩ := E.exists_pt H (Ideal.IsPrime.le_of_pow_le m.2.1)
    exact ht (E.pt_eq H ((T z).coords.isMax_pt.eq_of_ge (E.map_pt y ▸ E.map.le_pt.2 (m.2.2.trans l))) ▸ l m.1)
  obtain ⟨m, e⟩ := zeros_eq_empty_iff.1 this (Ideal.mem_map_of_mem _ irr)
  obtain ⟨c, b, hb, e⟩ := Ideal.mem_span_singleton_sup.1 e
  refine ⟨s ^ m, mt ((T z).pt.isPrime.mem_of_pow_mem m) hs, ?_⟩
  rw [Form.val_pow, map_pow, ← show _ = E.ι s.val ^ m from e, add_mul, mul_assoc]
  exact add_mem (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ h)) (Ideal.mul_mem_right _ _ hb)

variable (p : ℕ) [Fact p.Prime] [CharP k p] (etale : ∀ z, (E.germ z).IsEtale)
include p etale

theorem isFormal (ha : a ∈ E.deg g) : IsFormal T g (E.val a) := fun z n => by
  have unram (a : E.X.Form) (h : a.val ∈ (E.germ z).pt.ideal) : a.val ∈ (E.germ z).pt.near ((T z).pt.ideal.map E.map.ring) := by
    refine Mod.near_of_forall (N := E.X.O) (I := (E.germ z).pt.ideal) (le_refl (E.germ z).pt.ideal) fun n => ?_
    obtain ⟨s, hs, b, hb, e⟩ := (T z).dense p a.deg (E.val a.val z) (n + 1)
    have u := (etale z).near (n := n) (sub_mem (E.X.mul_mem (E.ι_mem s.mem) a.mem (add_comm ..)) (E.ι_mem hb)) (by simpa using small_anti n.le_succ e)
    have v : b ∈ (T z).pt.ideal := ((T z).mem_pt hb).2 (by simpa [(E.mem_pt a.mem).1 h] using mem_small_one.1 (small_anti n.succ_pos e))
    exact Point.near_of_smul (s := E.map.form s) ((E.ι_mem_pt s).not.2 hs) ((Submodule.sub_mem_iff_left _
      (Point.le_near (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ v)))).1 (Point.near_mono (by simp) u))
  obtain ⟨r, hr, e⟩ := nakayama (1 ⊔ (E.I ^ n).restrictScalars P.A) (T z).pt.toSpec (fun a => by
    suffices a ∈ (T z).pt.near (1 ⊔ (E.I ^ n).restrictScalars P.A ⊔ (T z).pt.ideal • ⊤) from this.elim fun s h => ⟨_, h⟩
    induction a using E.X.O.induction with
    | add _ _ a b => exact add_mem a b
    | mem g a ha =>
      obtain ⟨s, hs, b, hb, e⟩ := (T z).dense p g (E.val a z) 1
      have m := sub_mem (E.X.mul_mem (E.ι_mem s.mem) ha (add_comm ..)) (E.ι_mem hb)
      obtain ⟨t, ht, e⟩ := E.exists_denominator H (unram ⟨_, _, m⟩ ((E.mem_pt m).2 (by simpa using mem_small_one.1 e))) n
      rw [sup_assoc, Ideal.smul_top_eq_map, ← Submodule.restrictScalars_sup]
      exact Point.near_of_smul hs ((Submodule.sub_mem_iff_left _ (Point.le_near (Submodule.mem_sup_left (Submodule.algebraMap_mem b)))).1
        ⟨t, ht, Submodule.mem_sup_right e⟩)) a
  obtain ⟨_, hb, c, hc, e⟩ := Submodule.mem_sup.1 e
  obtain ⟨b, rfl⟩ := Submodule.mem_one.1 hb
  obtain ⟨l, hl⟩ := not_forall.1 (mt P.O.mem_of_proj_mem hr)
  have comm := P.O.proj_comm E.X.O E.ι Function.injective_id fun _ _ => E.ι_mem
  have := E.X.O.proj_mem_of_mem (S := E.I ^ n) hc (g + l)
  rw [show c = E.ι r • a - E.ι b from eq_sub_of_add_eq' e, map_sub, E.X.O.proj_smul_right ha] at this
  simp only [id] at comm
  exact ⟨⟨l, _, P.O.proj_mem l r⟩, hl, _, P.O.proj_mem _ b, fun y => mem_small.1 <| by
    simpa [comm] using E.val_mem_small (z := y) (Point.le_near ((Ideal.mul_top _).ge this))⟩

theorem weakLefschetz_of_formal_algebraic (alg : ∀ g, ∃ t : E.X.Form, t.val ≠ 0 ∧ ∀ f ∈ formal T g, ∃ a ∈ E.deg (t.deg + g), E.val t.val * f = E.val a) : E.X.WeakLefschetz₃ E.I := by
  have := E.isDomain H
  have := E.integral H
  refine weakLef_of_denominator (H.nonempty.elim fun z => ⟨_, E.pt_mem z⟩) fun g => ?_
  obtain ⟨t, ne, alg⟩ := alg g
  refine ⟨t.val, by rwa [← generic_ideal, generic_eq_bot], fun F hF => ?_⟩
  choose f hf using E.exists_series F
  obtain ⟨a, ha, e⟩ := alg f fun z n => by
    obtain ⟨s, hs, m, hm, c⟩ := Mod.exists_approx hF n (E.germ z).pt
    obtain ⟨⟨u, hu, a, ha, e⟩, v, hv, b, hb, e'⟩ := And.intro (E.isFormal H p etale s.mem z (n + 1)) (E.isFormal H p etale hm z n)
    refine ⟨⟨_, a, ha⟩ * v, (T z).pt.isPrime.mul_notMem (fun h => ?_) hv, _, P.mul_mem u.mem hb (by dsimp; abel), fun y => mem_small.1 ?_⟩
    · simpa [((T z).mem_pt ha).1 h, ← (T z).mem_pt u.mem, ← E.mem_pt s.mem, hu, hs] using mem_small_one.1 (small_anti n.succ_pos (mem_small.2 (e z)))
    convert sub_mem (add_mem (Ideal.mul_mem_left _ ((T y).eval (u.val * v.val)) (hf y _ _ _ c)) (Ideal.mul_mem_left _ ((T y).eval u.val) (mem_small.2 (e' y))))
      (Ideal.mul_mem_left _ ((T y).eval v.val * f y) (small_anti n.le_succ (mem_small.2 (e y)))) using 1
    simp; ring
  refine ⟨a, sub_eq_zero.1 (formal_eq_zero_of_near fun n x hx => ?_)⟩
  obtain ⟨z, l⟩ := E.exists_pt H hx
  obtain ⟨s, hs, m, c⟩ := exists_approx F n x
  refine ⟨s, hs, _, Exists.imp (fun _ => .imp_left (mt (@l _))) ?_, (c.smul t.val).sub (approx_toFormal a n s.val)⟩
  refine Mod.near_of_forall (N := E.X.O) (S := E.I ^ n • ⊤) (I := (E.germ z).pt.ideal) (le_refl (E.germ z).pt.ideal) fun j => ?_
  obtain ⟨u, hu, b, hb, c'⟩ := Mod.exists_approx hF (n + j) (E.germ z).pt
  have near := (etale z).near (n := j) (sub_mem (E.X.mul_mem u.mem ha rfl) (E.X.mul_mem t.mem hb (add_left_comm ..))) <| by
    convert Ideal.mul_mem_left _ (E.val t.val z) (hf z _ _ _ (c'.mono (j.le_add_left n))) using 1
    simp [← e]; ring
  refine Point.near_of_smul hu ?_
  convert sub_mem (Submodule.smul_mem _ t.val (Point.near_mono le_sup_left (c.compat (c'.mono (n.le_add_right j)) (E.germ z).pt)))
    (Submodule.smul_mem _ s.val (Point.near_mono (T := E.I ^ n • ⊤ ⊔ (E.germ z).pt.ideal ^ j • ⊤) (by simp) near)) using 1
  simp only [smul_eq_mul]; ring

end Ext
end ArthurParameters.Carrier.Germs
