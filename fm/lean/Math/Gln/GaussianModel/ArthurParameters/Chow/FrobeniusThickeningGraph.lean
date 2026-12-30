import Gln.GaussianModel.ArthurParameters.Chow.SheavesOnGraph
import Gln.GaussianModel.ArthurParameters.Chow.FormalChart
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.CompletionIsomorphism

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety Set
open Function (Injective Surjective Bijective Exact)
open Cut Cut.Jet
variable {k : Type} [Field k] [IsAlgClosed k] {X : Variety k} [X.Projective] {T : Cone k} (ψ : Chart X T) (p : ℕ) [Fact p.Prime] [CharP k p]

def power {X : Variety k} (e : ℕ) (I : Ideal X.A) : Ideal X.A := I.map (X.frobenius p e).ring

instance {X : Variety k} (e : ℕ) (I : Ideal X.A) [X.Homog I] : X.Homog (power p e I) := by unfold power; infer_instance

theorem power_le_iff {X : Variety k} {e} {I : Ideal X.A} {x : X.Point} : power p e I ≤ x.ideal ↔ I ≤ x.ideal := Set.ext_iff.1 (X.zeros_map_frobenius p e I) x

theorem exists_product : ∃ Θ : (T.B.prod X).A →+* T.Formal, (∀ a, Θ ((T.B.fst X).ring a) = algebraMap _ _ a) ∧ (∀ a, Θ ((T.B.snd X).ring a) = ψ.hom a) ∧
    ∀ {g a}, a ∈ (T.B.prod X).deg g → Θ a ∈ T.formalDegree (g.1 + ψ.deg g.2) := by
  let Θ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k T.B.A T.Formal) ψ.hom
  exact ⟨Θ.toRingHom, fun _ => Algebra.TensorProduct.productMap_left_apply .., fun _ => Algebra.TensorProduct.productMap_right_apply .., fun {g a} m =>
    prod_induction (C := fun a => Θ a ∈ T.formalDegree (g.1 + ψ.deg g.2)) m (fun _ p _ q => SetLike.mul_mem_graded (A := Germs.deg T.core) (algebraMap_mem p) (ψ.hom_mem q))
      fun a b p q => mem_of_eq_of_mem (map_add Θ a b) (add_mem p q)⟩

variable [X.Integral] [IsDomain X.A]

theorem near_power (smooth : ∀ x ∈ ψ.core, Algebra.IsSmoothAt k x.ideal) {z y : T.B.Point} (core : z ∈ T.B.zeros T.core) (l : z ≤ y) (max : IsMax y) (e n) (a : X.Form)
    (h : ∀ s m, Frac (ψ.hom a.val) n s m → ∃ t ∉ y.ideal, t * m ∈ power p e z.ideal) : a.val ∈ (ψ.pt y).near (power p e (ψ.pt z).ideal) := by
  have hy := mem_zeros_of_le core l
  refine ψ.near_of_local p hy max smooth _ n a.mem fun N Λ _ i unit unit' => ?_
  generalize hJ : (power p e (ψ.pt z).ideal).map (i.comp (ψ.jet _)) = J
  have le : power p e z.ideal ≤ J.comap (i.comp (of T.core _)) := Ideal.map_le_iff_le_comap.2 <| le_of_forms fun u m => by
    obtain ⟨v, r, nv, nr, d⟩ := exists_forms_deg y u.deg
    obtain ⟨b, nb, c, dc, q⟩ := ψ.exists_ratio hy max (n + N + 1) (T.B.mul_mem r.mem u.mem d.symm) v.mem nv
    have mem : i (ψ.jet _ (c ^ p ^ e)) ∈ J := hJ ▸ Ideal.mem_map_of_mem (i.comp (ψ.jet _))
      (Ideal.mem_map_of_mem (X.frobenius p e).ring (ψ.mem_of_ratio dc q core (z.ideal.mul_mem_left _ m) (mt (@l _) nv)))
    have := J.mul_mem_right (i (of T.core _ v.val) ^ p ^ e) mem
    rw [map_pow, map_pow, ← mul_pow, ← map_mul, show ψ.jet _ c * _ = _ from q.symm] at this
    change i (of T.core _ (u.val ^ p ^ e)) ∈ J
    rwa [map_mul, map_mul, map_mul, mul_pow, mul_pow, J.unit_mul_mem_iff_mem ((show IsUnit (i (tr _ _ (ψ.hom b.val))) from unit' b nb).pow _),
    J.unit_mul_mem_iff_mem ((unit nr).pow _), ← map_pow, ← map_pow] at this
  obtain ⟨s, hs, m, q⟩ := exists_frac' (ψ.hom a.val) (n + N + 1) y
  obtain ⟨t, ht, r⟩ := h _ _ (q.mono (by omega))
  have := Ideal.mem_comap.1 (le r)
  rwa [RingHom.comp_apply, map_mul, ← approx_iff.1 q, map_mul, map_mul, J.unit_mul_mem_iff_mem (unit ht), J.unit_mul_mem_iff_mem (unit hs)] at this

theorem exists_germ_ring (J : Ideal T.B.A) {n} (le : T.core ^ (n + 1) ≤ J) {y : T.B.Point} (hy : y ∈ T.B.zeros T.core) :
    ∃ (Λ : Type) (_ : CommRing Λ) (ε : Jet T.core (n + 1) →+* Λ), (∀ a, ε (of _ _ a) = 0 ↔ ∃ t ∉ y.ideal, t * a ∈ J) ∧ (∀ s ∉ y.ideal, IsUnit (ε (of _ _ s))) ∧
      ∀ b : X.Form, b.val ∉ (ψ.pt y).ideal → IsUnit (ε (tr _ _ (ψ.hom b.val))) := by
  let φ := (Ideal.Quotient.mk (J.map (algebraMap _ y.Ring))).comp (algebraMap T.B.A y.Ring)
  have unit (s) (n : s ∉ y.ideal) : IsUnit (φ s) := (IsLocalization.map_units y.Ring (⟨s, n⟩ : y.ideal.primeCompl)).map (Ideal.Quotient.mk _)
  obtain ⟨ε, val⟩ := exists_eval (I := T.core) (n := n + 1) φ y (unit ·.val) fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ (le m))
  refine ⟨_, _, ε, fun a => val a ▸ Ideal.Quotient.eq_zero_iff_mem.trans (IsLocalization.algebraMap_mem_map_algebraMap_iff y.ideal.primeCompl y.Ring J a),
    fun s n => val s ▸ unit s n, fun b no => ?_⟩
  obtain ⟨s, ns, m, -, e, h⟩ := ψ.exists_frac b.mem (n + 1) y
  have := unit m (mt (h y hy ns).2 no)
  rw [← val, ← e, map_mul] at this
  exact isUnit_of_mul_isUnit_right this

set_option maxHeartbeats 800000 in
theorem exists_thick (smooth : ∀ x ∈ ψ.core, Algebra.IsSmoothAt k x.ideal) {z : T.B.Point} (core : z ∈ T.B.zeros T.core) (e : ℕ) :
    ∃ V : (T.B.prod X).Mod, V.IsCoherentSupportedIn (graph (Ici z) ψ.pt) ∧ (∃ u : T.B.O.quot (power p e z.ideal) ⟶ (T.B.fst X).push (V.H 0), T.B.IsoOn univ u.hom) ∧
      ∃ u : X.O.quot (power p e (ψ.pt z).ideal) ⟶ (T.B.snd X).push (V.H 0), X.IsoOn univ u.hom := by
  obtain ⟨Θ, left, right, deg⟩ := exists_product ψ
  obtain ⟨n, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (le_trans (α := Ideal T.B.A) core (T.B.le_radical_map_frobenius p e z.ideal)) (IsNoetherian.noetherian _)
  have hy {y} (l : z ≤ y) := mem_zeros_of_le core l
  choose Λ _ ε zero unit unit' using fun y : Ici z => exists_germ_ring ψ (power p e z.ideal) ((Ideal.pow_le_pow_right n.le_succ).trans le) (hy y.2)
  obtain ⟨K, _, out, mem⟩ : ∃ K : Ideal (T.B.prod X).A, (T.B.prod X).Homog K ∧ (∀ a ∈ K, ∀ y, ε y (tr _ _ (Θ a)) = 0) ∧
      ∀ {g a}, a ∈ (T.B.prod X).deg g → (∀ y, ε y (tr _ _ (Θ a)) = 0) → a ∈ K :=
    ⟨(T.B.prod X).core (⨅ y, RingHom.ker (((ε y).comp (tr _ _)).comp Θ)), inferInstance, fun a m => Ideal.mem_iInf.1 (core_le m), fun d h => (mem_core d).2 (Ideal.mem_iInf.2 h)⟩
  have A : power p e z.ideal ≤ K.comap (T.B.fst X).ring := le_of_forms fun a m => mem ((T.B.fst X).map_mem a.mem) fun y => by
    rw [left, tr_algebraMap]; exact (zero y _).2 ⟨1, y.1.ideal.one_notMem, Ideal.mul_mem_left _ _ m⟩
  have cancel (y : Ici z) {a} (h : ∀ t ∈ (T.B.prod X).irr, ∃ j : ℕ, t ^ j * a ∈ K) : ε y (tr _ _ (Θ a)) = 0 := by
    obtain ⟨⟨s, i, ns⟩, b, j, nb⟩ := And.intro y.1.exists_form (ψ.pt y).exists_form
    obtain ⟨j, h⟩ := h _ (Ideal.mul_mem_mul (Ideal.mem_map_of_mem (T.B.fst X).ring i) (Ideal.mem_map_of_mem (T.B.snd X).ring j))
    have := out _ h y
    simp only [map_mul, map_pow, left, right, tr_algebraMap] at this
    exact (((unit y _ ns).mul (unit' y b nb)).pow j).mul_right_eq_zero.1 this
  have ge {w : (T.B.prod X).Point} (l : K ≤ w.ideal) : z ≤ (T.B.fst X).pt w := (power_le_iff p).1 (le_of_forms fun a m => (Map.mem_pt _ a.mem).2 (l (A m)))
  have frac {g a} (d : a ∈ (T.B.prod X).deg g) (y) := Jet.exists_frac (deg d) (n + 1) y
  have cross {g a b} (da : a ∈ (T.B.prod X).deg g) (db : b ∈ (T.B.prod X).deg g) {s t : T.B.Form} {u v} (du : u ∈ T.B.deg (s.deg + (g.1 + ψ.deg g.2)))
      (dv : v ∈ T.B.deg (t.deg + (g.1 + ψ.deg g.2))) (P : of T.core (n + 1) s.val * tr _ _ (Θ a) = of _ _ u) (Q : of T.core (n + 1) t.val * tr _ _ (Θ b) = of _ _ v) :
      (T.B.fst X).ring (s.val * v) * a - (T.B.fst X).ring (t.val * u) * b ∈ K :=
    mem (sub_mem (Variety.mul_mem _ ((T.B.fst X).map_mem (T.B.mul_mem s.mem dv rfl)) da rfl)
      (Variety.mul_mem _ ((T.B.fst X).map_mem (T.B.mul_mem t.mem du (add_left_comm ..))) db rfl)) fun y => by
        simp only [map_sub, map_mul, left, tr_algebraMap, ← P, ← Q]; ring
  have same {w : (T.B.prod X).Point} (l : K ≤ w.ideal) {g a} (da : a ∈ (T.B.prod X).deg g) {s : T.B.Form} {u} (ns : s.val ∉ ((T.B.fst X).pt w).ideal)
      (P : of T.core (n + 1) s.val * tr _ _ (Θ a) = of _ _ u) : a ∈ w.ideal ↔ u ∈ ((T.B.fst X).pt w).ideal := by
    let val := (Cone.value (hy (ge l))).comp Θ
    have key {g a b} (da : a ∈ (T.B.prod X).deg g) (db : b ∈ (T.B.prod X).deg g) : val b = 0 ∨ a ∈ w.ideal ↔ val a = 0 ∨ b ∈ w.ideal := by
      obtain ⟨⟨s, ns, u, du, P⟩, t, nt, v, dv, Q⟩ := And.intro (frac da ((T.B.fst X).pt w)) (frac db ((T.B.fst X).pt w))
      have h := l (cross da db du dv P Q)
      have := Iff.intro (fun m => (w.ideal.sub_mem_iff_right m).1 h) fun m => (w.ideal.sub_mem_iff_left m).1 h
      simpa only [map_mul, w.isPrime.mul_mem_iff_mem_or_mem, ← Map.mem_pt _ s.mem, ← Map.mem_pt _ t.mem, ← Map.mem_pt _ du, ← Map.mem_pt _ dv, ns, nt, false_or,
        ← Cone.value_eq_zero (hy (ge l)) ns P, ← Cone.value_eq_zero (hy (ge l)) nt Q, val, RingHom.comp_apply] using this
    have := RingHom.ker_isPrime val
    let v : (T.B.prod X).Point := .of (RingHom.ker val) fun le => by
      obtain ⟨⟨s, i, ns⟩, b, j, nb⟩ := And.intro ((T.B.fst X).pt w).exists_form (ψ.pt ((T.B.fst X).pt w)).exists_form
      have := RingHom.mem_ker.1 (le (Ideal.mul_mem_mul (Ideal.mem_map_of_mem (T.B.fst X).ring i) (Ideal.mem_map_of_mem (T.B.snd X).ring j)))
      simp only [val, map_mul, RingHom.comp_apply, left, right, mul_eq_zero, Cone.value_algebraMap, Ideal.algebraMap_residueField_eq_zero, ns,
        ← ψ.mem_pt_iff _ b.mem, nb, or_self] at this
    obtain ⟨H, amp⟩ := (T.B.prod X).exists_ample
    have := amp.avoid (I := ⊤) (toFinite {w, v}) (by simp)
    obtain ⟨j, ⟨b, db, -, nb⟩, c, dc, -, nc⟩ := ((this g).and (this 0)).exists
    have := key (Variety.mul_mem _ da dc (by rw [zero_add])) db
    have B : val b ≠ 0 := mt (mem_core (I := RingHom.ker val) db).2 (nb v (.inr rfl))
    have C : val c ≠ 0 := mt (mem_core (I := RingHom.ker val) dc).2 (nc v (.inr rfl))
    simp only [map_mul, mul_eq_zero, w.isPrime.mul_mem_iff_mem_or_mem, B, C, nb w (.inl rfl), nc w (.inl rfl), or_false, false_or] at this
    exact this.trans (Cone.value_eq_zero _ ns P)
  have graph {w : (T.B.prod X).Point} (l : K ≤ w.ideal) : (T.B.snd X).pt w = ψ.pt ((T.B.fst X).pt w) := Point.ext_forms fun a => by
    obtain ⟨s, ns, m, -, e, h⟩ := ψ.exists_frac a.mem (n + 1) ((T.B.fst X).pt w)
    rw [Map.mem_pt _ a.mem, h _ (hy (ge l)) ns, same l ((T.B.snd X).map_mem a.mem) ns (by rwa [right])]
  have one : InjOn (T.B.fst X).pt {w ∈ (T.B.prod X).zeros K | IsMax w} := fun v a w b e => by rw [← Point.prod_pt a.2, graph a.1, e, ← graph b.1, Point.prod_pt b.2]
  refine ⟨(T.B.prod X).O.quot K, .of_finite ((supp_quot_ring (I := K)).le.trans fun w l => ⟨ge l, fun v a _ => graph (le_trans (α := Ideal _) l a)⟩),
    exists_isoOn_push _ K _ A (fun a h y _ l => ?_) one (fun w l _ d no a da => ?_), exists_isoOn_push _ K _ ?_ (fun a h x max l => ?_)
      (fun v a w b e => one a b (ψ.pt_injOn (hy (ge a.1)) (hy (ge b.1)) ((graph a.1).symm.trans (e.trans (graph b.1))))) fun w l max d no a da => ?_⟩
  · have := cancel ⟨y, (power_le_iff p).1 l⟩ h
    rwa [left, tr_algebraMap, zero] at this
  · obtain ⟨⟨s, ns, u, du, P⟩, t, nt, v, dv, Q⟩ := And.intro (frac da ((T.B.fst X).pt w)) (frac d.mem ((T.B.fst X).pt w))
    exact ⟨s * ⟨_, v, dv⟩, Ideal.IsPrime.mul_notMem inferInstance ns (mt (same l d.mem nt Q).2 no), _, T.B.mul_mem t.mem du (add_left_comm ..), cross da d.mem du dv P Q⟩
  · refine Ideal.map_le_iff_le_comap (K := K.comap (T.B.snd X).ring) |>.2 (le_of_forms fun a m => mem ((T.B.snd X).map_mem (a ^ p ^ e).mem) fun y => ?_)
    obtain ⟨s, ns, u, -, P, h⟩ := ψ.exists_frac a.mem (n + 1) y
    have := (zero y (u ^ p ^ e)).2 ⟨1, y.1.ideal.one_notMem, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem (T.B.frobenius p e).ring ((h z core (mt (@y.2 _) ns)).1 m))⟩
    rw [map_pow, ← P, mul_pow, map_mul, map_pow (ε y), ((unit y _ ns).pow _).mul_right_eq_zero] at this
    rwa [right, frobenius_ring, map_pow, map_pow]
  · obtain ⟨y, le, rfl⟩ := ψ.exists_ge core ((power_le_iff p).1 l)
    have := cancel ⟨y, le⟩ h
    obtain ⟨r, h⟩ := near_power ψ p smooth core le (ψ.isMax_of_pt (hy le) max) e (n + 1) a fun s m q =>
      (zero ⟨y, le⟩ m).1 (by rw [← approx_iff.1 q, map_mul, ← right, this, mul_zero])
    exact ⟨_, h⟩
  obtain ⟨⟨s, ns, u, du, P⟩, t, nt, v, dv, Q⟩ := And.intro (frac da ((T.B.fst X).pt w)) (frac d.mem ((T.B.fst X).pt w))
  have max := (T.B.fst X).isMax_pt max
  obtain ⟨b, nb, c, dc, R⟩ := ψ.exists_ratio (hy (ge l)) max (n + 1) (T.B.mul_mem t.mem du (add_left_comm ..)) (T.B.mul_mem s.mem dv rfl)
    (Ideal.IsPrime.mul_notMem inferInstance ns (mt (same l d.mem nt Q).2 no))
  obtain ⟨r, nr, E⟩ := ψ.exists_cancel (hy (ge l)) max (s := s * t) (Ideal.IsPrime.mul_notMem inferInstance ns nt)
    (u := tr _ (n + 1) (ψ.hom b.val) * tr _ _ (Θ a)) (v := tr _ _ (ψ.hom c) * tr _ _ (Θ d.val)) (by
      simp only [Form.val_mul, map_mul, ← P, ← Q] at R ⊢; linear_combination R)
  have dα := X.mul_mem r.mem dc rfl
  refine ⟨r * b, graph l ▸ Ideal.IsPrime.mul_notMem inferInstance nr nb, _, dα, mem (sub_mem (Variety.mul_mem _ ((T.B.snd X).map_mem (r * b).mem) da rfl)
    (Variety.mul_mem _ ((T.B.snd X).map_mem dα) d.mem rfl)) fun y => (congrArg (ε y) ?_).trans (map_zero _)⟩
  simp only [map_sub, Form.val_mul, map_mul, right]; linear_combination E

end ArthurParameters.Chow
