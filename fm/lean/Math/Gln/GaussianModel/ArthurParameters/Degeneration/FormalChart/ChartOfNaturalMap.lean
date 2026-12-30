import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.FunctorOfPoints
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.CompletionIsomorphism
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.TangentImage

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Jet IsLocalRing
open scoped DualNumber
variable {k : Type} [Field k] [IsAlgClosed k] {X : Variety k} {T : Cone k}

theorem exists_first_order [X.Projective] {y : X.Point} (max : IsMax y) : ∃ (Λ : Type) (_ : CommRing Λ) (_ : Algebra k Λ) (β : X.A →ₐ[k] Λ) (r : Λ →ₐ[k] k),
    (∀ a b, r a = 0 → r b = 0 → a * b = 0) ∧ ∀ {g a}, a ∈ X.deg g → (r (β a) = 0 ↔ a ∈ y.ideal) ∧ (β a = 0 → a ∈ y.near (y.ideal ^ 2)) := by
  obtain ⟨h, H⟩ : ∃ h : X.A →ₐ[k] y.Local, ∀ {g a}, a ∈ X.deg g → ∃ u, IsUnit u ∧ (h a).1 = u * algebraMap _ _ a := by
    obtain ⟨s, hs, chart⟩ := y.exists_chart
    obtain ⟨χ, deg⟩ := chart.exists_char
    obtain ⟨i, hi⟩ : ∃ i : s.Away →+* y.Ring, ∀ a : X.A, i (algebraMap _ _ a) = algebraMap _ _ a := ⟨_, IsLocalization.Away.lift_eq s.val (y.isUnit_ring_iff.2 hs)⟩
    obtain ⟨φ, e⟩ : ∃ φ : X.A →ₐ[k] y.Ring, ∀ {g a}, a ∈ X.deg g → φ a = i (χ (-g)) * algebraMap _ _ a :=
      ⟨_, scale_apply (IsScalarTower.toAlgHom k X.A y.Ring) (i.toMonoidHom.compAddChar χ⁻¹)⟩
    refine ⟨φ.codRestrict _ (X.O.induction (fun g a h => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b), fun h => ⟨_, (χ.val_isUnit _).map i, e h⟩⟩
    obtain ⟨n, b, hb, q⟩ := deg (-g)
    exact ⟨_, _, X.mul_mem h hb (add_neg_cancel_left ..), _, X.pow_mem s.mem n, y.isUnit_ring_iff.2 (mt (y.isPrime.mem_of_pow_mem n) hs),
      by rw [e h, map_mul, ← hi b, ← q, map_mul, map_pow, map_pow, hi]; ring⟩
  obtain ⟨r, ker⟩ : ∃ r : y.Local →ₐ[k] k, ∀ z, r z = 0 ↔ z ∈ maximalIdeal _ := by
    suffices e : k ≃ₐ[k] y.Local ⧸ maximalIdeal _ from
      ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k _), fun z => (map_eq_zero_iff e.symm e.symm.injective).trans Ideal.Quotient.eq_zero_iff_mem⟩
    refine .ofBijective (Algebra.ofId ..) ⟨RingHom.injective _, Ideal.Quotient.mk_surjective.forall.2 fun z => ?_⟩
    obtain ⟨b, nb, a, ha, rfl⟩ := y.exists_frac z
    obtain ⟨c, m⟩ := Point.exists_ratio max ha b.mem nb
    refine ⟨c, ((Ideal.Quotient.eq (I := maximalIdeal y.Local) (x := y.frac b a) (y := algebraMap k _ c)).2 fun u => (y.isUnit_frac nb (sub_mem ha (Submodule.smul_mem _ c b.mem))).1 ?_ m).symm⟩
    rwa [map_sub, map_smul, Form.ratioIn_self (y.isUnit_ring_iff.2 nb), ← Algebra.algebraMap_eq_smul_one]
  refine ⟨y.Local ⧸ maximalIdeal y.Local ^ 2, inferInstance, inferInstance, (Ideal.Quotient.mkₐ k (maximalIdeal y.Local ^ 2)).comp h, Ideal.Quotient.liftₐ _ r fun z m => (ker z).2 (Ideal.pow_le_self two_ne_zero m),
    ?_, fun {g a} ha => ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ p q
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((pow_two (maximalIdeal _)).ge (Ideal.mul_mem_mul ((ker a).1 p) ((ker b).1 q)))
  obtain ⟨u, hu, e⟩ := H ha
  refine ⟨(ker (h a)).trans (by rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_ratios, e, IsUnit.mul_iff, y.isUnit_ring_iff]; simp [hu]), fun z => near_of_mem ha ?_⟩
  rw [← Ideal.unit_mul_mem_iff_mem _ hu, ← e, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal, ← y.map_maximalIdeal_local, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem (algebraMap y.Local y.Ring) (Ideal.Quotient.eq_zero_iff_mem.1 z)

namespace Natural
variable (ψ : Natural X T) {y : T.B.Point} {a : X.A} {g : X.G} {n : ℕ} {s m : T.B.A}

theorem exists_near (hy : y ∈ T.B.zeros T.core) (max : IsMax y) : ∃ (u : T.B.Coords k) (v : T.Near k), u.pt = y ∧ v.eval = u.eval := by
  obtain ⟨u, rfl⟩ := Point.exists_coords max
  obtain ⟨s, irr, n⟩ := u.pt.exists_form
  exact ⟨u, .ofUnit (n := 1) u.eval irr (Ne.isUnit (mt (u.mem_pt s.mem).2 n)) (by simpa using u.mem_zeros.1 hy), rfl, rfl⟩

omit [IsAlgClosed k] in
theorem value_eq_zero (u : T.B.Coords k) (v : T.Near k) (e : v.eval = u.eval) (hy : u.pt ∈ T.B.zeros T.core) (h : a ∈ X.deg g) :
    Cone.value hy (ψ.hom a) = 0 ↔ ψ.val v a = 0 := by
  obtain ⟨s, hs, m, hm, q⟩ := exists_frac'' (ψ.hom_mem h) 1 u.pt
  rw [Cone.value_eq_zero hy hs q, u.mem_pt hm, ← e, ← ψ.frac_iff.1 q k v (by simpa [Cone.Near.Kills, e] using u.mem_zeros.1 hy), e]
  exact mul_eq_zero_iff_left (mt (u.mem_pt s.mem).2 hs)

theorem exists_pt (hy : y ∈ T.B.zeros T.core) : ∃ x : X.Point, ∀ {g a}, a ∈ X.deg g → (a ∈ x.ideal ↔ Cone.value hy (ψ.hom a) = 0) := by
  have := RingHom.ker_isPrime ((Cone.value hy).comp ψ.hom.toRingHom)
  refine ⟨.of (RingHom.ker ((Cone.value hy).comp ψ.hom.toRingHom)) fun l => ?_, mem_core⟩
  obtain ⟨z, le, max⟩ := y.exists_isMax
  obtain ⟨u, v, rfl, e⟩ := exists_near (mem_zeros_of_le hy le) max
  refine ψ.relevant v (le_of_forms fun a h => (ψ.value_eq_zero u v e (mem_zeros_of_le hy le) a.mem).1 ?_)
  obtain ⟨s, hs, m, q⟩ := exists_frac' (ψ.hom a.val) 1 u.pt
  exact (Cone.value_eq_zero _ hs q).2 (le ((Cone.value_eq_zero hy (mt (@le _) hs) q).1 (l h)))

variable [X.Integral]

open Classical in
@[irreducible] def pt (y : T.B.Point) : X.Point := if h : y ∈ T.B.zeros T.core then (ψ.exists_pt h).choose else X.generic

theorem mem_pt (hy : y ∈ T.B.zeros T.core) (h : a ∈ X.deg g) : a ∈ (ψ.pt y).ideal ↔ Cone.value hy (ψ.hom a) = 0 := by
  simp only [pt, hy, ↓reduceDIte]; exact (ψ.exists_pt hy).choose_spec h

theorem pt_coords (u : T.B.Coords k) (v : T.Near k) (e : v.eval = u.eval) : ψ.pt u.pt = Coords.pt ⟨_, ψ.relevant v⟩ :=
  have hy : u.pt ∈ T.B.zeros T.core := u.mem_zeros.2 fun _ h => v.nilpotent.elim fun n z =>
    eq_zero_of_pow_eq_zero (n := n) (by simpa only [map_pow, e] using Cone.Near.kills_iff.1 z _ (Ideal.pow_mem_pow h n))
  Point.ext_forms fun s => (ψ.mem_pt hy s.mem).trans ((ψ.value_eq_zero u v e hy s.mem).trans (Coords.mem_pt ⟨_, ψ.relevant v⟩ s.mem).symm)

variable [X.Projective] [IsDomain X.A]

theorem first_order (u v : T.B.Form) (hy : y ∈ T.B.zeros T.core) (max : IsMax y) (d : u.deg = v.deg) (nv : v.val ∉ y.ideal) :
    ∃ a b : X.Form, a.deg = b.deg ∧ b.val ∉ (ψ.pt y).ideal ∧ ∃ s : T.B.Form, s.val ∉ y.ideal ∧
      ∃ m ∈ y.ideal ^ 2, Frac (algebraMap _ _ v.val * ψ.hom a.val - algebraMap _ _ u.val * ψ.hom b.val) 2 s.val m := by
  obtain ⟨Λ, _, _, β, r, sq, H⟩ := exists_first_order max
  have unit {z} (h : r z ≠ 0) : IsUnit z := by
    simpa using IsNilpotent.isUnit_add_right_of_commute (r := z - algebraMap k Λ (r z)) ⟨2, (pow_two _).trans (sq _ _ (by simp) (by simp))⟩ (h.isUnit.map (algebraMap k Λ)) (.all ..)
  have ne (s : T.B.Form) (h : s.val ∉ y.ideal) : r (β s.val) ≠ 0 := mt (H s.mem).1.1 h
  have le : y.ideal ≤ RingHom.ker (r.comp β) := le_of_forms fun s => (H s.mem).1.2
  have kills : T.core ^ 2 ≤ RingHom.ker β := (pow_two _).trans_le (Ideal.mul_le.2 fun a p b q => (map_mul ..).trans (sq _ _ (le (hy p)) (le (hy q))))
  obtain ⟨φ, (hφ : ∀ a, φ _ = β a)⟩ := exists_eval (I := T.core) (n := 2) β.toRingHom y (fun s h => unit (ne s h)) kills
  have eq {F s m} (h : Frac F 2 s m) : β s * φ (tr _ 2 F) = β m := by rw [← hφ, ← hφ, ← approx_iff.1 h, map_mul]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : X.A →+* Λ, ∀ a, φ (tr _ 2 (ψ.hom a)) = ρ a := ⟨φ.comp ((tr _ 2).comp ψ.hom.toRingHom), fun _ => rfl⟩
  have ne' (b : X.Form) (h : b.val ∉ (ψ.pt y).ideal) : r (ρ b.val) ≠ 0 := fun z =>
    let ⟨s, hs, m, hm, q⟩ := exists_frac'' (ψ.hom_mem b.mem) 2 y
    h ((ψ.mem_pt hy b.mem).2 ((Cone.value_eq_zero hy hs q).2 ((H hm).1.1 (by simp [← eq q, hρ, z]))))
  generalize ψ.pt y = x at ne'
  obtain ⟨i, hi⟩ := exists_local x ρ fun b h => unit (ne' b h)
  have const (c : k) : algebraMap k Λ c ∈ i.range := ⟨_, by
    simpa [← hρ, IsScalarTower.algebraMap_apply k T.B.A (Germs T.core), hφ] using hi (b := 1) x.ideal.one_notMem (SetLike.algebraMap_mem_graded X.deg c)⟩
  obtain ⟨z, hz⟩ := (unit (ne v nv)).dvd (a := β u.val)
  obtain ⟨w, rfl⟩ : z ∈ i.range := by_contra fun n => by
    obtain ⟨f, nz, zero, mul⟩ := exists_tangent (W := ⟨i.range.toAddSubmonoid, fun c z h => Algebra.smul_def c z ▸ i.range.mul_mem (const c) h⟩) r sq i.range.one_mem n
    have : Module.Finite k k[ε] := inferInstanceAs (Module.Finite k (k × k))
    let F : Λ →ₐ[k] k[ε] := .ofLinearMap (r.toLinearMap.prod f) (TrivSqZeroExt.ext (map_one r) (zero 1 i.range.one_mem))
      fun a b => TrivSqZeroExt.ext (map_mul r a b) ((mul a b).trans (congrArg _ (mul_comm ..)))
    obtain ⟨s, irr, hs⟩ := y.exists_form
    have kills' (a) (h : a ∈ T.core ^ 2) : F.comp β a = 0 := (congrArg F (kills h)).trans (map_zero F)
    let p : T.Near k[ε] := .ofUnit (F.comp β) irr ((unit (ne s hs)).map F) kills'
    have val (a) : ψ.val p a = F (ρ a) :=
      let ⟨s, hs, m, q⟩ := ψ.exists_rel a 2 y; ((unit (ne s hs)).map F).mul_left_cancel ((q _ p kills').trans (show F (β m) = F (β s.val) * F (ρ a) by rw [← hρ, ← map_mul, eq q.frac]))
    have := congrArg TrivSqZeroExt.snd (ψ.immersion p (fun a h => by
      rw [val] at h ⊢
      obtain ⟨_, ⟨c, hc, nc⟩, b, hb, nb⟩ := x.exists_add_mem_cone a.deg
      have e := hi (b := ⟨_, b, hb⟩) nb (X.mul_mem a.mem hc rfl)
      have z := zero _ (i.mem_range_self (x.frac ⟨_, b, hb⟩ (a.val * c)))
      generalize i _ = w at e z
      replace h : r (ρ a.val) = 0 := h
      have : r w = 0 := by simpa [h, ne' ⟨_, b, hb⟩ nb] using congrArg r e
      exact TrivSqZeroExt.ext h (show f (ρ a.val) = 0 by simpa [mul, h, this, z, ne' ⟨_, c, hc⟩ nc] using congrArg f e))
      ⟨_, _, sub_mem (mem_deg_of_eq u.mem d) (Submodule.smul_mem _ (r z) v.mem)⟩ (show r (β (u.val - r z • v.val)) = 0 by simp [hz, mul_comm]))
    exact nz (by simpa [hz, mul, ne v nv] using show f (β (u.val - r z • v.val)) = 0 from this)
  obtain ⟨b, nb, a, ha, rfl⟩ := x.exists_frac w
  obtain ⟨s, hs, m, hm, q⟩ := exists_frac'' (sub_mem (mul_mem_deg_of_add_eq (algebraMap_mem v.mem) (ψ.hom_mem ha) rfl) (mul_mem_deg_of_add_eq (algebraMap_mem (mem_deg_of_eq u.mem d)) (ψ.hom_mem b.mem) rfl)) 2 y
  obtain ⟨t, ht, h⟩ := (H hm).2 (by simp [← eq q, hφ, hρ, hz, ← hi nb ha, mul_assoc])
  exact ⟨⟨_, a, ha⟩, b, rfl, nb, t * s, y.isPrime.mul_notMem ht hs, _, h, q.mul_left t.val⟩

def chart : Chart X T where
  deg := ψ.deg
  ring := ψ.ring
  map_mem := ψ.ring_mem
  pt := ψ.pt
  mem_pt {_ a _ _} hy hs q := (ψ.mem_pt hy a.mem).trans (Cone.value_eq_zero hy hs (ψ.approx_ring.1 q).frac)
  injOn y p z q h := by
    obtain ⟨⟨u, v, rfl, e⟩, u', v', rfl, e'⟩ := And.intro (exists_near p.1 p.2) (exists_near q.1 q.2)
    obtain ⟨χ, H⟩ := Coords.pt_eq_iff.1 ((ψ.pt_coords u v e).symm.trans (h.trans (ψ.pt_coords u' v' e')))
    obtain ⟨χ, H⟩ := ψ.injective v' v χ (AlgHom.ext (X.O.induction (fun g a h => (H g a h).trans (scale_apply _ χ h).symm) fun _ _ a b => by rw [map_add, map_add, a, b]))
    exact Coords.pt_eq_iff.2 ⟨χ, fun g a h => by rw [← e, H, scale_apply _ _ h, e']⟩
  immersion u v hy max d nv := by simpa only [approx_mk, map_sub, Germs.mk_smul, mk_ring] using ψ.first_order u v hy max d nv
  dim_eq := ψ.dim_eq

@[simp] theorem deg_chart : ψ.chart.deg = ψ.deg := rfl

theorem approx_chart {a n s m} : T.B.Approx (ψ.chart.ring a) n s m ↔
    ∀ (R : Type) [CommRing R] [Algebra k R] (v : T.Near R), T.core.map v.eval ^ n = 0 → v.eval s * ψ.val v a = v.eval m := by
  simp only [Cone.Near.kills_iff]; exact ψ.approx_ring

theorem pt_chart (u : T.B.Coords k) (v : T.Near k) (e : v.eval = u.eval) : ψ.chart.pt u.pt = Coords.pt ⟨_, ψ.relevant v⟩ := ψ.pt_coords u v e

theorem mem_core (p : ℕ) [Fact p.Prime] [CharP k p] (smooth : ∀ x ∈ ψ.chart.core, Algebra.IsSmoothAt k x.ideal) {x y : X.Point} (m : y ∈ ψ.chart.core)
    (l : x ≤ y) {N : ℕ} (h : ∀ (R : Type) [CommRing R] [Algebra k R] (v : T.Near R), x.ideal ≤ RingHom.ker (ψ.val v) → T.core.map v.eval ^ N = 0) :
    x ∈ ψ.chart.core := by
  obtain ⟨y, hy, max, le⟩ := ψ.chart.exists_isMax m
  obtain ⟨j, rad⟩ := T.core.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  obtain ⟨t, irr, ht⟩ := y.exists_form
  refine (zeros_vanishing ψ.chart.isClosed_core).le (le_of_forms fun a ha => ?_)
  obtain ⟨s, hs, m⟩ := ψ.chart.near_of_local p hy max smooth x.ideal 0 (X.pow_mem a.mem (j * N)) fun n Λ _ i unit _ => by
    have P := piece irr (0 + n + 1)
    have := P.pt.finiteType
    obtain ⟨f, hf⟩ := P.exists_lift (i.comp (of T.core _)) (unit ht) fun a h => by simp [of_mem h]
    have val (a) : f (ψ.val P.pt a) = i (ψ.chart.jet _ a) := by
      obtain ⟨s, hs, m, q⟩ := ψ.exists_rel a (0 + n + 1) y
      refine (unit hs).mul_left_cancel (.trans (by simpa only [map_mul, hf, RingHom.comp_apply] using congrArg f (q _ _ P.kills)) ?_)
      rw [← approx_iff.1 q.frac, map_mul, ← mk_ring]
      exact congrArg (fun F => i (of T.core _ s.val) * i (tr T.core _ F)) (ψ.chart.hom_apply a).symm
    have core : (T.core ^ N).map (i.comp (of T.core _)) ≤ x.ideal.map (i.comp (ψ.chart.jet _)) := Ideal.map_le_iff_le_comap.2 fun b hb => by
      let q := Ideal.Quotient.mkₐ k (x.ideal.map (ψ.val P.pt))
      have := Cone.Near.kills_iff.1 (h _ (P.pt.andThen q) fun a m => by
        rw [ψ.map q P.pt (P.pt.andThen q) rfl]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem (ψ.val P.pt) m)) b hb
      rw [Ideal.mem_comap, ← hf]
      exact (Ideal.map_le_iff_le_comap (f := ψ.val P.pt) (K := Ideal.comap f (x.ideal.map (i.comp (ψ.chart.jet _))))).2
        (fun a m => Ideal.mem_comap.2 <| Ideal.mem_comap.2 <| Set.mem_of_eq_of_mem (val a) (Ideal.mem_map_of_mem (i.comp (ψ.chart.jet _)) m))
        (Ideal.Quotient.eq_zero_iff_mem.1 this)
    obtain ⟨s, hs, m, -, q, iff⟩ := ψ.chart.exists_frac a.mem (0 + n + 1) y
    have := (zeros_subset_iff (I := T.core) (J := .span {s.val * m})).1 (fun z hz => (Ideal.span_singleton_le_iff_mem _).2 <| z.isPrime.mul_mem_iff_mem_or_mem.2 <|
      or_iff_not_imp_left.2 fun n => (iff z hz n).1 (mem_vanishing.1 ha _ ⟨z, hz, rfl⟩)) (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) irr)
    refine (Ideal.unit_mul_mem_iff_mem _ ((((unit hs).mul (unit hs)).mul (unit ht)).pow (j * N))).1
      (Set.mem_of_eq_of_mem ?_ (core (Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow (rad (Ideal.pow_mem_pow this j)) N))))
    simp [← q]; ring
  exact x.isPrime.mem_of_pow_mem _ ((x.isPrime.mem_or_mem m).resolve_left fun h => hs (le (l h)))

end Natural
end ArthurParameters.Cut
