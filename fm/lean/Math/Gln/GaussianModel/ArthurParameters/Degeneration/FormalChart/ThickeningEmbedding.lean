import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.CoreEmbedding
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Charts.Ratios

set_option maxHeartbeats 800000
noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Function Jet Filter IsLocalRing
variable {k : Type} [Field k] {X : Variety k} {T : Cone k}

def denoms (x : X.Point) : Submonoid X.A where
  carrier := {a | ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val = a}
  one_mem' := ⟨1, x.ideal.one_notMem, rfl⟩
  mul_mem' := fun ⟨s, a, e⟩ ⟨t, b, f⟩ => ⟨s * t, x.isPrime.mul_notMem a b, e ▸ f ▸ rfl⟩

theorem near_of_mem {x : X.Point} {J : Ideal X.A} [X.Homog J] {g : X.G} {a : X.A} (h : a ∈ X.deg g) (m : algebraMap _ x.Ring a ∈ J.map (algebraMap _ x.Ring)) :
    a ∈ x.near J := by
  obtain ⟨c, n, m⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff x.ideal.primeCompl _ _ _).1 m
  obtain ⟨l, n⟩ : ∃ l, X.O.proj l c ∉ x.ideal := not_forall.1 fun h => n (X.O.mem_of_proj_mem h)
  exact ⟨⟨l, _, X.O.proj_mem l c⟩, n, by simpa using Set.mem_of_eq_of_mem (X.O.proj_smul_right h (l + g) c).symm (X.O.proj_mem_of_mem (S := J) m (l + g))⟩

theorem exists_local [IsDomain X.A] {Λ : Type} [CommRing Λ] (x : X.Point) (φ : X.A →+* Λ) (u : ∀ s : X.Form, s.val ∉ x.ideal → IsUnit (φ s.val)) :
    ∃ ψ : x.Local →+* Λ, ∀ {b : X.Form} {a}, b.val ∉ x.ideal → a ∈ X.deg b.deg → ψ (x.frac b a) * φ b.val = φ a := by
  let i : Localization (denoms x) →+* x.Ring := IsLocalization.lift (M := denoms x) (g := algebraMap ..) fun ⟨_, _, n, e⟩ => x.isUnit_ring_iff.2 (e ▸ n)
  have inj : Injective i := (IsLocalization.injective_iff_map_algebraMap_eq (denoms x) i).2 fun a b => ⟨congrArg i, fun e =>
    congrArg _ (IsLocalization.injective x.Ring x.ideal.primeCompl_le_nonZeroDivisors (by simpa only [i, IsLocalization.lift_eq] using e))⟩
  have (z : x.Local) : ∃ w, i w = z := by
    obtain ⟨b, n, a, h, rfl⟩ := x.exists_frac z
    exact ⟨IsLocalization.mk' (M := denoms x) _ a ⟨_, b, n, rfl⟩, (IsLocalization.lift_mk'_spec ..).2 ((x.frac_spec n h).symm.trans (mul_comm ..))⟩
  choose j e using this
  let j' : x.Local →+* Localization (denoms x) := ⟨⟨⟨j, inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩, inj (by simp [e]), fun _ _ => inj (by simp [e])⟩
  let l : Localization (denoms x) →+* Λ := IsLocalization.lift (M := denoms x) (g := φ) fun ⟨_, s, n, e⟩ => e ▸ u s n
  refine ⟨l.comp j', fun {b a} n h => ?_⟩
  have : j (x.frac b a) * algebraMap _ _ b.val = algebraMap _ _ a := inj (by rw [map_mul, e]; simpa only [i, IsLocalization.lift_eq] using x.frac_spec n h)
  exact show l (j _) * _ = _ by simpa only [l, map_mul, IsLocalization.lift_eq] using congrArg l this

namespace Chart
variable [IsAlgClosed k] [X.Projective] [IsDomain X.A] (ψ : Chart X T) {y : T.B.Point} (hy : y ∈ T.B.zeros T.core) (max : IsMax y) (n : ℕ)

abbrev jet : X.A →+* Jet T.core n := (tr T.core n).comp ψ.hom.toRingHom

include hy max

omit [IsAlgClosed k] [IsDomain X.A] in
theorem fibre_le (J : Ideal T.B.A) [T.B.Homog J] (core : ∀ l, T.π l ^ n ∈ J)
    (H : ∀ (b : X.Form) (u : T.B.Form), b.val ∉ (ψ.pt y).ideal → ∀ a ∈ X.deg b.deg, a ∈ (ψ.pt y).ideal → ∀ v ∈ T.B.deg u.deg,
      tr T.core n (ψ.hom b.val) * of T.core n u.val = tr T.core n (ψ.hom a) * of T.core n v → u.val ∈ J)
    (z : T.B.Point) (u : T.B.Form) (hu : u.val ∈ y.ideal) : u.val ∈ z.near J := by
  obtain ⟨z, le, hz⟩ := z.exists_isMax
  suffices u.val ∈ z.near J from this.imp fun _ => .imp_left (mt (@le _))
  by_cases c : z ∈ T.B.zeros T.core; swap
  · obtain ⟨l, h⟩ := not_forall.1 (mt Cone.mem_core.2 c)
    exact ⟨(⟨_, _, T.part_le _ (T.π_part l)⟩ : T.B.Form) ^ n, mt (z.isPrime.mem_of_pow_mem n) h, J.mul_mem_right _ (core l)⟩
  by_cases l : y ≤ z; swap
  · obtain ⟨h, hh⟩ := X.exists_ample
    obtain ⟨j, p, q⟩ := ((hh.eventually_cut (IsNoetherian.noetherian (ψ.pt y).ideal) 0).and (hh.eventually_generated 0)).exists
    obtain ⟨⟨a, ha, ma, na⟩, b, hb, nb⟩ := And.intro (p (ψ.pt z) (mt (ψ.pt_le_pt hy c).1 l)) (q (ψ.pt y))
    obtain ⟨⟨s, hs, m, hm, e, r⟩, t, ht, m', hm', e', -⟩ := And.intro (ψ.exists_frac ha n z) (ψ.exists_frac hb n z)
    exact ⟨t * ⟨_, m, hm⟩, z.isPrime.mul_notMem ht (mt (r z c hs).2 na), J.mul_mem_right _
      (H ⟨_, b, hb⟩ _ nb a ha ma (s.val * m') (T.B.mul_mem s.mem hm' (add_left_comm ..)) (by simp only [Form.val_mul, map_mul, ← e, ← e']; ring))⟩
  obtain rfl := max.eq_of_le l
  refine near_of_mem u.mem (Submodule.le_of_le_smul_of_le_jacobson_bot (N' := y.ideal.map (algebraMap _ y.Ring)) (IsNoetherian.noetherian _)
    (Localization.AtPrime.map_eq_maximalIdeal.trans_le (maximalIdeal_le_jacobson _)) ?_ (Ideal.mem_map_of_mem _ hu))
  rw [smul_eq_mul, ← Ideal.map_mul, ← Ideal.map_sup, ← sq]
  refine Ideal.map_le_iff_le_comap.2 (le_of_forms fun u hu => (IsLocalization.algebraMap_mem_map_algebraMap_iff y.ideal.primeCompl _ _ _).2 ?_)
  obtain ⟨_, ⟨c, hc, nc⟩, v, hv, nv⟩ := y.exists_add_mem_cone u.deg
  obtain ⟨a, b, d, nb, r, hr, w, hw, ap⟩ := ψ.immersion (u * ⟨_, c, hc⟩) ⟨_, v, hv⟩ hy max rfl nv
  obtain ⟨⟨s, hs, m, hm, e⟩, t, ht, m', hm', e'⟩ := And.intro (exists_frac'' (ψ.hom_mem (d ▸ a.mem)) (n + 2) y) (exists_frac'' (ψ.hom_mem b.mem) (n + 2) y)
  obtain ⟨o, ho, key⟩ := (of_eq_zero (I := T.core) (n := 2) (a := r.val * (v * (t.val * m) - u.val * c * s.val * m') - s.val * t.val * w)).1 (by
    simp only [map_sub, map_mul, ← approx_iff.1 (e.mono le_add_self), ← approx_iff.1 (e'.mono le_add_self), ← approx_iff.1 (approx_mk.1 ap),
      Germs.mk_smul, ← hom_apply, tr_algebraMap, Form.val_mul]; ring) y
  replace key : o.val * r.val * v * (t.val * m) - o.val * r.val * c * s.val * m' * u.val ∈ y.ideal ^ 2 := by
    convert add_mem (Ideal.pow_right_mono hy 2 key) (Ideal.mul_mem_left _ (o.val * s.val * t.val) hw) using 1; rw [smul_eq_mul]; ring
  have ma : a.val ∈ (ψ.pt y).ideal := (ψ.mem_pt' hy hs (e.mono (by omega))).2 <| by
    simpa [y.isPrime.mul_mem_iff_mem_or_mem, ho, hr, nv, ht] using (Submodule.sub_mem_iff_left _ (y.ideal.mul_mem_left _ hu)).1 (Ideal.pow_le_self two_ne_zero key)
  have := H b (t * ⟨_, m, hm⟩) nb _ (d ▸ a.mem) ma (s.val * m') (T.B.mul_mem s.mem hm' (add_left_comm ..))
    (by simp only [Form.val_mul, map_mul, ← approx_iff.1 (e.mono le_self_add), ← approx_iff.1 (e'.mono le_self_add)]; ring)
  exact ⟨_, by simp [y.isPrime.mul_mem_iff_mem_or_mem, ho, hr, nc, hs, mt (ψ.mem_pt' hy ht (e'.mono (by omega))).2 nb],
    (Submodule.sub_mem_iff_right _ (Ideal.mem_sup_left (J.mul_mem_left _ this))).1 (Ideal.mem_sup_right key)⟩

theorem eventually_ratio {h : T.B.G} (hh : T.B.Polarises h) : ∀ᶠ N : ℕ in atTop, ∀ u ∈ T.B.deg (N • h), ∀ v ∈ T.B.deg (N • h), v ∉ y.ideal →
    ∃ b : X.Form, b.val ∉ (ψ.pt y).ideal ∧ ∃ a ∈ X.deg b.deg, tr T.core n (ψ.hom b.val) * of T.core n u = tr T.core n (ψ.hom a) * of T.core n v := by
  have fibre := ψ.fibre_le hy max n
  generalize ψ.pt y = x at fibre ⊢
  obtain ⟨Λ, _, i, unit, ker⟩ : ∃ (Λ : Type) (_ : CommRing Λ) (i : Jet T.core n →+* Λ), (∀ b : X.Form, b.val ∉ x.ideal → IsUnit (i (ψ.jet n b.val))) ∧
      ∀ u v, i u = i v → ∃ b : X.Form, b.val ∉ x.ideal ∧ tr T.core n (ψ.hom b.val) * u = tr T.core n (ψ.hom b.val) * v := by
    let S := (denoms x).map (ψ.jet n)
    refine ⟨Localization S, _, algebraMap .., fun b h => IsLocalization.map_units (M := S) _ ⟨_, _, ⟨b, h, rfl⟩, rfl⟩, fun u v e => ?_⟩
    obtain ⟨⟨_, _, ⟨b, h, rfl⟩, rfl⟩, e⟩ := IsLocalization.exists_of_eq (M := S) e
    exact ⟨b, h, e⟩
  obtain ⟨φ, hφ⟩ := exists_local x (i.comp (ψ.jet n)) unit
  let _ := φ.toAlgebra
  have ratio {b : X.Form} {a u v} (nb : b.val ∉ x.ideal) (ha : a ∈ X.deg b.deg) :
      x.frac b a • i v = i u ↔ i (tr T.core n (ψ.hom b.val) * u) = i (tr T.core n (ψ.hom a) * v) := by
    rw [map_mul, map_mul, ← show _ * i (tr T.core n (ψ.hom b.val)) = i (tr T.core n (ψ.hom a)) from hφ nb ha, mul_comm (φ _), mul_assoc, eq_comm]
    exact (unit b nb).mul_right_inj.symm
  let β := i.comp (of T.core n)
  have const (c : k) (u : T.B.A) : ∃ z : x.Local, z • β u = β (c • u) :=
    ⟨_, (ratio (b := 1) x.ideal.one_notMem (SetLike.algebraMap_mem_graded X.deg c)).2 (congrArg i (by
      rw [Form.val_one, map_one, map_one, one_mul, Algebra.smul_def, map_mul, ψ.hom.commutes, IsScalarTower.algebraMap_apply k T.B.A T.Formal, tr_algebraMap]))⟩
  let E (γ : T.B.G) := Submodule.span x.Local (β '' T.B.deg γ)
  have mem {γ u} (h : u ∈ T.B.deg γ) : β u ∈ E γ := Submodule.subset_span ⟨u, h, rfl⟩
  let J : Ideal T.B.A := .span {u | ∃ γ, u ∈ T.B.deg γ ∧ β u ∈ maximalIdeal x.Local • E γ}
  have : T.B.Homog J := T.B.homog_span fun _ ⟨γ, h, _⟩ => ⟨γ, h⟩
  have near := fibre J (fun l => Ideal.subset_span ⟨_, T.B.pow_mem (T.part_le _ (T.π_part l)) n, by
      rw [RingHom.comp_apply, of_mem (I := T.core) (Ideal.pow_mem_pow (show T.π l ∈ T.core from Ideal.subset_span ⟨l, rfl⟩) n), map_zero]; exact zero_mem _⟩)
    fun b u nb a ha ma v hv e => Ideal.subset_span ⟨_, u.mem, Set.mem_of_eq_of_mem ((ratio nb ha).2 (congrArg i e)).symm
      (Submodule.smul_mem_smul (I := maximalIdeal x.Local) (fun h => (x.isUnit_frac nb ha).1 h ma) (mem hv))⟩
  filter_upwards [hh.eventually_torsion (T.B.O.quot J) 0] with N tor u hu v hv nv
  rw [zero_add] at tor
  generalize N • h = γ at *
  have small {u} (hu : u ∈ T.B.deg γ) (m : u ∈ y.ideal) : β u ∈ maximalIdeal x.Local • E γ := by
    obtain ⟨_, c, w, e⟩ := Submodule.mem_span_set'.1 ((Submodule.Quotient.mk_eq_zero J).1
      (tor _ ⟨u, hu, rfl⟩ (toH_eq_zero.1 (Lefschetz₂.toCohomology_mk_eq_zero_iff.2 fun z => near z ⟨_, u, hu⟩ m))))
    rw [← T.B.O.proj_of_mem hu, ← e, map_sum, map_sum]
    refine sum_mem fun j _ => ?_
    obtain ⟨δ, p, q⟩ := (w j).2
    rw [T.B.O.proj_smul_right p, smul_eq_mul, map_mul]
    refine ((Submodule.map_smul'' ..).trans_le (Submodule.smul_mono le_rfl ((Submodule.map_span_le ..).2 ?_)))
      (Submodule.mem_map_of_mem (f := LinearMap.mulLeft x.Local (β (T.B.O.proj (γ - δ) (c j)))) q)
    rintro _ ⟨a, ha, rfl⟩
    exact Set.mem_of_eq_of_mem (map_mul β ..).symm (mem (T.B.mul_mem (T.B.O.proj_mem ..) ha (sub_add_cancel ..)))
  have fg : (E γ).FG := by
    obtain ⟨t, e⟩ := T.B.fg_deg γ
    refine Submodule.fg_def.2 ⟨β '' t, t.finite_toSet.image _, le_antisymm (Submodule.span_mono (Set.image_mono (e ▸ Submodule.subset_span))) ?_⟩
    refine Submodule.span_le.2 (Set.image_subset_iff.2 fun a (h : a ∈ T.B.deg γ) => show β a ∈ Submodule.span _ _ from ?_)
    rw [← e] at h
    induction h using Submodule.span_induction with
    | mem a h => exact Submodule.subset_span ⟨a, h, rfl⟩
    | zero => simp
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | smul c a _ b => exact (const c a).elim fun z e => e ▸ Submodule.smul_mem _ z b
  have le : E γ ≤ x.Local ∙ β v := Submodule.le_of_le_smul_of_le_jacobson_bot fg (maximalIdeal_le_jacobson _) <| Submodule.span_le.2 <| by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨c, m⟩ := Point.exists_ratio max hu hv nv
    exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton.2 (const c v), _, small (sub_mem hu (Submodule.smul_mem _ c hv)) m, by simp⟩
  obtain ⟨z, e⟩ := Submodule.mem_span_singleton.1 (le (mem hu))
  obtain ⟨b, nb, a, ha, rfl⟩ := x.exists_frac z
  obtain ⟨c, nc, e⟩ := ker _ _ ((ratio nb ha).1 e)
  exact ⟨c * b, x.isPrime.mul_notMem nc nb, _, X.mul_mem c.mem ha rfl, by simpa only [Form.val_mul, map_mul, mul_assoc] using e⟩

variable {n}

theorem exists_cancel {s : T.B.Form} (hs : s.val ∉ y.ideal) {u v : Jet T.core n} (e : of T.core n s.val * u = of T.core n s.val * v) :
    ∃ b : X.Form, b.val ∉ (ψ.pt y).ideal ∧ tr T.core n (ψ.hom b.val) * u = tr T.core n (ψ.hom b.val) * v := by
  obtain ⟨h, hh⟩ := Projective.exists_polarises (X := T.B)
  obtain ⟨N, H, gen, c, hc, nc⟩ := ((ψ.eventually_ratio hy max n hh).and (hh.ample.generated.and (hh.ample y (-s.deg)))).exists
  obtain ⟨r, w, hw, irr⟩ := gen.exists_forms
  choose b nb a _ q using fun j => H (w j) (hw j) _ (T.B.mul_mem s.mem hc (add_neg_cancel_left ..)) (y.isPrime.mul_notMem hs nc)
  refine ⟨∏ j, b j, by simp [Ideal.IsPrime.prod_mem_iff, nb], eq_of_local fun z _ => ?_⟩
  obtain ⟨j, hj⟩ := (irr_le_radical_span fun j => ⟨_, w j, hw j⟩).1 irr z
  obtain ⟨t, f⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ j)
  refine ⟨⟨_, w j, hw j⟩, hj, ?_⟩
  simp only [f, Form.val_mul, map_mul] at q ⊢
  linear_combination tr T.core n (ψ.hom t.val) * ((u - v) * q j + tr T.core n (ψ.hom (a j)) * of T.core n c * e)

variable (n)

theorem exists_ratio {γ : T.B.G} {u v : T.B.A} (hu : u ∈ T.B.deg γ) (hv : v ∈ T.B.deg γ) (nv : v ∉ y.ideal) :
    ∃ b : X.Form, b.val ∉ (ψ.pt y).ideal ∧ ∃ a ∈ X.deg b.deg, tr T.core n (ψ.hom b.val) * of T.core n u = tr T.core n (ψ.hom a) * of T.core n v := by
  obtain ⟨h, hh⟩ := Projective.exists_polarises (X := T.B)
  obtain ⟨N, H, c, hc, nc⟩ := ((ψ.eventually_ratio hy max n hh).and (hh.ample y (-γ))).exists
  obtain ⟨b, nb, a, ha, e⟩ := H _ (T.B.mul_mem hu hc (add_neg_cancel_left ..)) _ (T.B.mul_mem hv hc (add_neg_cancel_left ..)) (y.isPrime.mul_notMem nv nc)
  rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, mul_comm, mul_comm _ (of T.core n c)] at e
  obtain ⟨t, nt, e⟩ := ψ.exists_cancel hy max (s := ⟨_, c, hc⟩) nc e
  exact ⟨t * b, Ideal.IsPrime.mul_notMem inferInstance nt nb, _, X.mul_mem t.mem ha rfl, by simpa only [Form.val_mul, map_mul, mul_assoc] using e⟩

theorem exists_lift {g : X.G} {F : T.Formal} (hF : F ∈ T.formalDegree (ψ.deg g)) :
    ∃ b : X.Form, b.val ∉ (ψ.pt y).ideal ∧ ∃ a ∈ X.deg (b.deg + g), tr T.core n (ψ.hom b.val) * tr T.core n F = tr T.core n (ψ.hom a) := by
  obtain ⟨l, ⟨c, hc, nc⟩, d, hd, nd⟩ := (ψ.pt y).exists_add_mem_cone g
  obtain ⟨s, hs, m, hm, e⟩ := Jet.exists_frac (mul_mem_deg_of_add_eq (deg := T.formalDegree) hF (ψ.hom_mem hc) (map_add ..).symm) n y
  obtain ⟨t, ht, m', hm', e', r⟩ := ψ.exists_frac hd n y
  obtain ⟨b, nb, a, ha, q⟩ := ψ.exists_ratio hy max n (T.B.mul_mem t.mem hm (add_left_comm ..)) (T.B.mul_mem s.mem hm' rfl)
    (y.isPrime.mul_notMem hs (mt (r y hy ht).2 nd))
  obtain ⟨o, no, q⟩ := ψ.exists_cancel hy max (s := s * t) (u := tr T.core n (ψ.hom (b.val * c)) * tr T.core n F) (v := tr T.core n (ψ.hom (a * d)))
    (y.isPrime.mul_notMem hs ht) (by simp only [Form.val_mul, map_mul, ← e, ← e'] at q ⊢; linear_combination q)
  exact ⟨o * (b * ⟨_, c, hc⟩), by simp [(ψ.pt y).isPrime.mul_mem_iff_mem_or_mem, no, nb, nc], _, X.mul_mem o.mem (X.mul_mem ha hd rfl) (by dsimp; abel),
    by simpa only [Form.val_mul, map_mul, mul_assoc] using q⟩

end Chart
end ArthurParameters.Cut
