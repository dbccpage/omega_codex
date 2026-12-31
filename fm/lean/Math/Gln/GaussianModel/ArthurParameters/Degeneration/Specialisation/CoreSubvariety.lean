import Gln.GaussianModel.ArthurParameters.Degeneration.Specialisation.AdditiveFunctions
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.LeadingTerm
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.ThickeningEmbedding

noncomputable section
namespace ArthurParameters.Cut.Special
open RamanujanBound Variety Function Jet
open Cone (value value_germ germ_mem)
variable {k : Type} [Field k] {T : Cone k} {X Y : Variety k}

theorem irr_le_of_points (φ : X.A →+* Y.A) (hom : ∀ s : X.Form, ∃ d, φ s.val ∈ Y.deg d) (h : ∀ w : Y.Point, ¬ X.irr ≤ w.ideal.comap φ) :
    Y.irr ≤ (X.irr.map φ).radical := fun a m => one_mul a ▸ mem_radical_of_forms (fun w _ =>
  let ⟨s, m, n⟩ := exists_form (h w); let ⟨d, e⟩ := hom s; ⟨⟨d, _, e⟩, n, Ideal.mem_map_of_mem φ m⟩) m

open HahnSeries Polynomial in
theorem exists_poly {G A Λ : Type} [AddCommGroup G] [DecidableEq G] [CommRing A] [Algebra k A] (deg : G → Submodule k A) [GradedAlgebra deg] [CommRing Λ]
    (s : A →+* LaurentSeries Λ) (w : G →+ ℤ) (lo : ∀ g, ∀ a ∈ deg g, s a ∈ above (w g)) (hi : ∀ g, ∀ a ∈ deg g, ∃ N, ∀ j ≥ N, (s a).coeff j = 0) :
    ∃ φ : A →+* Polynomial Λ, ∀ g, ∀ a ∈ deg g, (∀ j : ℕ, (φ a).coeff j = (s a).coeff (w g + j)) ∧ (φ a).eval 1 = ∑ᶠ n, (s a).coeff n := by
  let ι : Polynomial Λ →+* LaurentSeries Λ := (ofPowerSeries ℤ Λ).comp coeToPowerSeries.ringHom
  have c p (n : ℤ) (j : ℕ) : (single n 1 * ι p).coeff (n + j) = p.coeff j := by simp [coeff_single_mul, ι]
  have inj {p q} (n : ℤ) (e : single n 1 * ι p = single n 1 * ι q) : p = q := Polynomial.ext fun j => by rw [← c p n, e, c]
  have (g a) (h : a ∈ deg g) : ∃ p, single (w g) 1 * ι p = s a := by
    obtain ⟨N, z⟩ := hi g a h
    refine ⟨(PowerSeries.mk fun j => (s a).coeff (w g + j)).trunc (N - w g).toNat, HahnSeries.ext (funext fun n => ?_)⟩
    obtain l | l := lt_or_ge n (w g)
    · simp [coeff_single_mul, ι, PowerSeries.coeff_coe, l, lo g a h n l]
    obtain ⟨j, rfl⟩ := Int.le.dest l
    rw [c, PowerSeries.coeff_trunc, PowerSeries.coeff_mk, ite_eq_left_iff]
    exact fun l => (z _ (by omega)).symm
  choose! u e using this
  obtain ⟨φ, h⟩ := exists_ringHom deg u (inj (w 0) (by rw [e 0 1 (SetLike.one_mem_graded _)]; simp))
    (fun g a p b q => inj (w g) (by rw [e g _ (add_mem p q), map_add, map_add, mul_add, e g a p, e g b q]))
    fun g h a p b q => inj (w (g + h)) (by rw [e _ _ (mul_mem_deg_of_add_eq p q), map_mul, ← e g a p, ← e h b q, mul_mul_mul_comm, single_mul_single, map_mul ι, map_add w, one_mul])
  refine ⟨φ, fun g a m => ?_⟩
  have co (j : ℕ) : (φ a).coeff j = (s a).coeff (w g + j) := by rw [h m, ← e g a m, c]
  refine ⟨co, .symm ((finsum_eq_sum_of_support_subset (s := (φ a).support.image fun j : ℕ => w g + j) _ fun n ne => ?_).trans ?_)⟩
  · obtain ⟨j, rfl⟩ := Int.le.dest (not_lt.1 (mt (lo g a m n) ne))
    exact Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.2 (co j ▸ ne))
  rw [Finset.sum_image fun _ _ _ _ => by omega]
  simp [eval_eq_sum, Polynomial.sum, co]

variable (T) in
abbrev cone : Variety k := Sat.variety T.θ

def ptOf (w : (cone T).Point) : T.Pt := ⟨(satMap T.θ).pt w, sat_off w⟩

theorem mem_ptOf {w : (cone T).Point} {u : T.Sec} : u ∈ (ptOf w).ideal ↔ u ∈ w.ideal := (SetLike.ext_iff.1 (sat_ideal w) u).symm

theorem ptOf_surjective : Surjective (ptOf (T := T)) := fun y => (sat_onto y.off).imp fun _ => Cone.Pt.ext

instance : Nonempty (cone T).Point := (ptOf_surjective T.origin).nonempty

structure Probe (y : T.Pt) where
  V : Variety k
  q : T.Sec →ₐ[k] V.A
  j : Map V (cone T)
  e : Map V T.B
  j_ring (u : T.Sec) : j.ring u = q u
  e_ring (a : T.B.A) : e.ring a = q (T.toSec a)
  j_deg (d : T.B.G × ℤ) : j.deg d = e.deg d.1
  e_deg : Bijective e.deg
  ker {u : T.Sec} : q u = 0 ↔ u ∈ y.ideal
  surj {γ : T.B.G} {b : V.A} : b ∈ V.deg (e.deg γ) → ∃ u ∈ ⨆ n, T.sec (γ, n), q u = b
  irr : ∀ a ∈ T.B.irr, e.ring a ∈ V.irr
  scale {K : Type} [Field K] (κ : V.A →+* K) {t : K} : t ≠ 0 → ∃ Ψ : V.A →+* K, ∀ d, ∀ u ∈ T.sec d, Ψ (q u) = t ^ d.2 * κ (q u)

theorem exists_restriction (I : Ideal X.A) [X.Homog I] (f : X.G →+ Y.G) : ∃ (V : Variety k) (j : Map V X) (ι : Y.G →+ V.G), j.Linear ∧ Bijective ι ∧
    (∀ d, j.deg d = ι (f d)) ∧ (∀ u, j.ring u = 0 ↔ u ∈ I) ∧ V.irr = X.irr.map j.ring ∧
    (∀ γ (S : Submodule k X.A), (∀ d, f d = γ → X.deg d ≤ S) → ∀ b ∈ V.deg (ι γ), ∃ u ∈ S, j.ring u = b) ∧
    ∀ {K : Type} [Field K] (κ : V.A →+* K) {t : K} (n : X.G →+ ℤ), t ≠ 0 → ∃ Ψ : V.A →+* K, ∀ d, ∀ u ∈ X.deg d, Ψ (j.ring u) = t ^ n d * κ (j.ring u) := by
  let j := (X.cutMap I).comp ((X.cut I).regradeMap f)
  have irr : ((X.cut I).regrade f).irr = X.irr.map j.ring :=
    (show (X.cut I).irr.map ((X.cut I).regradeMap f).ring = ((X.cut I).regrade f).irr from Ideal.map_id (X.cut I).irr).symm.trans
      (Ideal.map_map (I := X.irr) (X.cutMap I).ring ((X.cut I).regradeMap f).ring)
  have ker (u : X.A) : j.ring u = 0 ↔ u ∈ I := Ideal.Quotient.eq_zero_iff_mem (I := I) (a := u)
  refine ⟨(X.cut I).regrade f, j, .id Y.G, inferInstance, bijective_id, fun _ => rfl, ker, irr, fun γ S l b h => ?_, fun κ t n ne => ?_⟩
  · refine (iSup_le ?_ : ((X.cut I).regrade f).deg γ ≤ S.map j.alg.toLinearMap) h
    rintro ⟨d, e⟩ _ ⟨u, h, rfl⟩
    exact ⟨u, l d e h, rfl⟩
  exact (exists_scale (X.cut I).deg κ (fun d : X.G => t ^ n d) ((congrArg (t ^ ·) n.map_zero).trans (zpow_zero t))
    fun g h _ _ _ _ _ _ => (congrArg (t ^ ·) (n.map_add g h)).trans (zpow_add₀ ne _ _)).imp fun _ h d u m => h (g := d) ⟨u, m, rfl⟩

instance (y : T.Pt) : Nonempty (Probe y) := by
  obtain ⟨w, rfl⟩ := ptOf_surjective y
  obtain ⟨V, j, ι, _, bij, deg, ker, irr, surj, scale⟩ := exists_restriction (X := cone T) (Y := T.B) w.ideal (.fst T.B.G ℤ)
  obtain ⟨q, eq⟩ : ∃ q : T.Sec →ₐ[k] V.A, ∀ u : T.Sec, j.ring u = q u := ⟨j.alg, fun _ => rfl⟩
  have mem {d u} (h : u ∈ T.sec d) : q u ∈ V.deg (ι d.1) := eq u ▸ (congrArg V.deg (deg d)).le (j.map_mem h)
  have top : (cone T).irr = T.stack.irr.map (satMap T.θ).ring := by
    change T.stack.irr.map (Sat.of T.θ).toRingHom * Ideal.span {Sat.of T.θ T.θ.val} = _
    rw [Ideal.span_singleton_eq_top.2 (Sat.isUnit_of T.θ_ne), Ideal.mul_top]; rfl
  rw [top, Ideal.map_map, show j.ring.comp (satMap T.θ).ring = (q.comp T.toSec).toRingHom from RingHom.ext fun a => eq (T.toSec a)] at irr
  refine ⟨V, q, j, ⟨(q.comp T.toSec).toRingHom, ι, fun h => Cone.deg_induction h (fun _ _ h => mem (Cone.toSec_mem h))
    (fun _ _ a b => by rw [map_add]; exact add_mem a b), irr.trans_le Ideal.le_radical⟩, eq, fun _ => rfl, deg, bij,
    fun {u} => eq u ▸ (ker u).trans mem_ptOf.symm, fun {γ b} h => ?_, fun _ m => irr.ge (Ideal.mem_map_of_mem _ m), fun κ t ne => ?_⟩
  · exact (surj γ (⨆ n, T.sec (γ, n) : Submodule k T.Sec) (by rintro ⟨_, n⟩ rfl; exact le_iSup (fun n => T.sec (_, n)) n) b h).imp fun u => .imp_right (eq u).symm.trans
  exact (scale κ (.snd T.B.G ℤ) ne).imp fun _ h d u m => eq u ▸ h d u m

variable {y : T.Pt} {γ : T.B.G} {u : T.Sec}

theorem exists_den (h : u ∈ ⨆ n, T.sec (γ, n)) {x : T.B.Point} (hx : x ∈ T.B.zeros T.core) :
    ∃ s : T.B.Form, s.val ∉ x.ideal ∧ ∃ a ∈ T.B.deg (s.deg + γ), T.toSec s.val * u = T.toSec a := by
  induction h using Submodule.iSup_induction' with
  | mem n u h =>
    obtain ⟨d, s, m, n, a, ha, e⟩ := (Cone.Pt.of x (Cone.unitForm_notMem hx)).exists_den h
    exact ⟨⟨_, s, T.part_le _ m⟩, (Cone.Pt.mem_of m).not.1 n, a, T.part_le _ ha, e⟩
  | zero => exact ⟨1, x.ideal.one_notMem, 0, zero_mem _, by simp⟩
  | add u v _ _ p q =>
    obtain ⟨⟨s, n, a, ha, e⟩, t, n', b, hb, e'⟩ := And.intro p q
    exact ⟨s * t, x.isPrime.mul_notMem n n', a * t.val + s.val * b, add_mem (T.B.mul_mem ha t.mem (add_right_comm ..)) (T.B.mul_mem s.mem hb (add_assoc ..).symm),
      by simp only [Form.val_mul, map_mul, map_add, ← e, ← e']; ring⟩

theorem mem_of_depth (c : y.Core) {N n : ℤ} (H : ∀ F ∈ T.formalDegree γ, T.expand γ F ∈ above N → tr T.core 1 F = 0) (l : N ≤ n) (h : u ∈ T.sec (γ, n)) : u ∈ y.ideal :=
  (value_germ c).1 ((Cone.value_congr c ((H _ (germ_mem h) (Cone.expand_germ h ▸ above_mono (single_above n u) l)).trans (map_zero _).symm)).trans (map_zero _))

namespace Probe
variable (P : Probe y) (c : y.Core)

instance : P.e.Linear := ⟨fun _ => by simp [P.e_ring]⟩

theorem e_zero {a : T.B.A} : P.e.ring a = 0 ↔ a ∈ y.base.ideal := by simp [P.e_ring, P.ker]

include c

theorem core (w : P.V.Point) : P.e.pt w ∈ T.B.zeros T.core :=
  mem_zeros_of_le c (P.e.le_pt.2 (Ideal.map_le_iff_le_comap.2 fun _ m => by simp [P.e_zero.2 m]))

theorem mem_iff (w : P.V.Point) (h : u ∈ ⨆ n, T.sec (γ, n)) : P.q u ∈ w.ideal ↔ value (P.core c w) (T.germ u) = 0 := by
  obtain ⟨s, n, a, ha, e⟩ := exists_den h (P.core c w)
  have one : P.q u ∈ w.ideal ↔ a ∈ (P.e.pt w).ideal := by
    rw [P.e.mem_pt ha, P.e_ring, ← e, map_mul, w.isPrime.mul_mem_iff_mem_or_mem, ← P.e_ring, or_iff_right ((P.e.mem_pt s.mem).not.1 n)]
  simpa [n, one, Iff.comm] using congrArg (fun u => value (P.core c w) (T.germ u) = 0) e

theorem immersion : Immersion P.e y.base.ideal where
  ker _ := P.e_zero.2
  inj w a z := ⟨1, by simpa using w.ideal.one_notMem, by simpa using P.e_zero.1 z⟩
  surj w _ _ m := by
    obtain ⟨u, h, rfl⟩ := P.surj m
    obtain ⟨s, n, a, ha, e⟩ := exists_den h (P.core c w)
    exact ⟨s, (P.e.mem_pt s.mem).not.1 n, a, ha, by simp [P.e_ring, ← e]⟩
  deg _ d := (P.e_deg.2 d).imp fun _ e => by simp [e]

theorem onto : T.B.zeros y.base.ideal ⊆ .range P.e.pt := fun x l => by
  have ker {a} := Ideal.algebraMap_residueField_eq_zero (I := x.ideal) (x := a)
  obtain ⟨φ, e⟩ := exists_extension P.e.ring (algebraMap _ x.ideal.ResidueField) (fun a z => ker.2 (l (P.e_zero.1 z))) <|
    P.V.O.induction (P.e_deg.2.forall.2 fun γ b m => by
      obtain ⟨u, h, rfl⟩ := P.surj m
      obtain ⟨s, n, a, -, e⟩ := exists_den h (mem_zeros_of_le c l)
      exact ⟨s.val, a, .mk0 _ (ker.not.2 n), by simp [P.e_ring, ← e]⟩)
    fun (u v : P.V.A) ⟨s, a, n, e⟩ ⟨t, b, n', e'⟩ => ⟨s * t, a * t + s * b, by rw [map_mul]; exact n.mul n', by simp only [map_mul, map_add, ← e, ← e']; ring⟩
  have := RingHom.ker_isPrime φ
  have mem a : P.e.ring a ∈ RingHom.ker φ ↔ a ∈ x.ideal := by simp [e]
  exact ⟨.of (RingHom.ker φ) fun l => x.relevant fun a m => (mem a).1 (l (P.irr a m)), P.e.pt_of_eq mem⟩

variable [IsDomain X.A] (ψ : Chart X T) {g : X.G} {f : Sec X}

theorem exists_bound (h : f ∈ sec X g) : ∃ N, ∀ n ≥ N, P.q (ψ.coeff n f) = 0 :=
  (T.exists_depth (ψ.deg g) 1).imp fun _ H n l => P.ker.2 (mem_of_depth c H l (ψ.coeff_mem h n))

theorem exists_sum (h : f ∈ sec X g) : ∃ u ∈ ⨆ n, T.sec (ψ.deg g, n), P.q u = ∑ᶠ n, P.q (ψ.coeff n f) ∧ tr T.core 1 (ψ.pull f) = tr T.core 1 (T.germ u) := by
  obtain ⟨N, H⟩ := T.exists_depth (ψ.deg g) 1
  have deg (s : Finset ℤ) : T.germ (∑ n ∈ s, ψ.coeff n f) ∈ T.formalDegree (ψ.deg g) := by rw [map_sum]; exact sum_mem fun n _ => germ_mem (ψ.coeff_mem h n)
  have co (s : Finset ℤ) : T.expand (ψ.deg g) (ψ.pull f - T.germ (∑ n ∈ s, ψ.coeff n f)) = ψ.series f - ∑ n ∈ s, .single n (ψ.coeff n f) := by
    induction s using Finset.induction with
    | empty => simp [ψ.series_eq h]
    | insert n s new ih => rw [Finset.sum_insert new, Finset.sum_insert new, map_add, sub_add_eq_sub_sub_swap, sub_add_eq_sub_sub_swap, ← ih,
        Cone.expand_sub (sub_mem (ψ.pull_mem h) (deg s)) (germ_mem (ψ.coeff_mem h n)), Cone.expand_germ (ψ.coeff_mem h n)]
  have low := Chart.mem_fil.1 (ψ.fil_low h)
  refine ⟨∑ n ∈ .Ico (T.low (ψ.deg g)) N, ψ.coeff n f, sum_mem fun n _ => Submodule.mem_iSup_of_mem n (ψ.coeff_mem h n),
    (map_sum ..).trans (finsum_eq_sum_of_support_subset _ fun n ne => ?_).symm, sub_eq_zero.1 ((map_sub ..).symm.trans (H _ (sub_mem (ψ.pull_mem h) (deg _)) fun n l => ?_))⟩
  · exact Finset.mem_Ico.2 ⟨not_lt.1 fun l => ne (by simp [low n l]), not_le.1 fun l => ne (P.ker.2 (mem_of_depth c H l (ψ.coeff_mem h n)))⟩
  rw [co, HahnSeries.coeff_sub, HahnSeries.coeff_sum, Finset.sum_eq_single n (fun _ _ h => HahnSeries.coeff_single_of_ne h.symm)
    fun h => by simp [low n (by simpa [l] using h)], HahnSeries.coeff_single_same]
  exact sub_self _

theorem exists_map : ∃ i : Map P.V (Sat.variety (1 : X.Form)), (∀ g : X.G, i.deg g = P.e.deg (ψ.deg g)) ∧ ∀ g, ∀ f ∈ sec X g, i.ring f = ∑ᶠ n, P.q (ψ.coeff n f) := by
  obtain ⟨φ, h⟩ := exists_poly (sec X) ((mapSeries P.q.toRingHom).comp ψ.series) (T.low.comp ψ.deg)
    (fun _ _ h n l => (congrArg P.q (Chart.mem_fil.1 (ψ.fil_low h) n l)).trans (map_zero _)) fun _ _ h => P.exists_bound c ψ h
  obtain ⟨ρ, e⟩ : ∃ ρ : Sec X →+* P.V.A, ∀ g, ∀ f ∈ sec X g, ρ f = ∑ᶠ n, P.q (ψ.coeff n f) := ⟨(Polynomial.evalRingHom 1).comp φ, fun g f m => (h g f m).2⟩
  have mem {g f} (h : f ∈ sec X g) : ρ f ∈ P.V.deg (P.e.deg (ψ.deg g)) := e g f h ▸ finsum_induction _ (zero_mem _) (fun _ _ => add_mem) fun n =>
    P.j_ring _ ▸ (congrArg P.V.deg (P.j_deg _)).le (P.j.map_mem (ψ.coeff_mem h n))
  refine ⟨⟨ρ, P.e.deg.comp ψ.deg, mem, irr_le_of_points (X := Sat.variety (1 : X.Form)) ρ (fun s => ⟨_, mem s.mem⟩) fun w l => ?_⟩, fun _ => rfl, e⟩
  obtain ⟨s, m, n⟩ := (ψ.pt (P.e.pt w)).exists_form
  obtain ⟨u, h, a, b⟩ := P.exists_sum c ψ (Sat.of_mem s.mem)
  rw [ψ.pull_toSec] at b
  rw [ψ.mem_pt_iff (P.core c w) s.mem, Cone.value_congr _ b, ← P.mem_iff c w h, a, ← e _ _ (Sat.of_mem s.mem)] at n
  exact n (l (Set.mem_of_eq_of_mem (by simp) (Ideal.mul_mem_mul (Ideal.mem_map_of_mem (toSec X).toRingHom m) (Ideal.mem_span_singleton_self (toSec X 1)))))

@[irreducible] def toSec : Map P.V (Sat.variety (1 : X.Form)) := (P.exists_map c ψ).choose

theorem toSec_deg (g : X.G) : (P.toSec c ψ).deg g = P.e.deg (ψ.deg g) := by rw [Probe.toSec]; exact (P.exists_map c ψ).choose_spec.1 g

theorem toSec_ring (h : f ∈ sec X g) : (P.toSec c ψ).ring f = ∑ᶠ n, P.q (ψ.coeff n f) := by rw [Probe.toSec]; exact (P.exists_map c ψ).choose_spec.2 g f h

def toBase : Map P.V X := (satMap 1).comp (P.toSec c ψ)

theorem exists_value {a : X.A} (h : a ∈ X.deg g) :
    ∃ u ∈ ⨆ n, T.sec (ψ.deg g, n), (P.toBase c ψ).ring a = P.q u ∧ ∀ x (hx : x ∈ T.B.zeros T.core), value hx (ψ.hom a) = value hx (T.germ u) :=
  (P.exists_sum c ψ (Sat.of_mem h)).imp fun _ p => ⟨p.1, (P.toSec_ring c ψ (Sat.of_mem h)).trans p.2.1.symm, fun _ hx => Cone.value_congr hx (ψ.pull_toSec a ▸ p.2.2)⟩

instance : (P.toBase c ψ).Linear := ⟨fun r => by
  obtain ⟨u, -, e, v⟩ := P.exists_value c ψ (SetLike.algebraMap_mem_graded X.deg r)
  exact e.trans ((sub_eq_zero.1 ((map_sub ..).symm.trans (P.ker.2 ((value_germ c).1 (by simp [← v]))))).trans (P.q.commutes r))⟩

theorem pt_toBase (w : P.V.Point) : (P.toBase c ψ).pt w = ψ.pt (P.e.pt w) := Point.ext_forms fun s => by
  obtain ⟨u, h, e, v⟩ := P.exists_value c ψ s.mem
  rw [Map.mem_pt _ s.mem, e, P.mem_iff c w h, ψ.mem_pt_iff (P.core c w) s.mem, v]

variable [X.Projective]

theorem onto_toBase : X.zeros (ψ.pt y.base).ideal ⊆ .range (P.toBase c ψ).pt := fun x l => by
  obtain ⟨z, le, rfl⟩ := ψ.exists_ge c l
  exact (P.onto c le).imp fun w e => by rw [pt_toBase, e]

theorem immersion_toBase [IsAlgClosed k] (ample : ∀ (z : T.Pt) (γ : T.B.G), ∃ g n, ∃ u ∈ T.sec (ψ.deg g - γ, n), u ∉ z.ideal) :
    Immersion (P.toBase c ψ) (ψ.pt y.base).ideal := by
  have zero (s : X.Form) : (P.toBase c ψ).ring s.val = 0 ↔ s.val ∈ (ψ.pt y.base).ideal := by
    obtain ⟨u, -, e, v⟩ := P.exists_value c ψ s.mem
    rw [e, P.ker, ψ.mem_pt_iff c s.mem, v, value_germ]
  refine ⟨le_of_forms (J := RingHom.ker _) fun s => (zero s).2, fun w a z => ⟨1, by simpa using w.ideal.one_notMem, by simpa using (zero a).1 z⟩,
    fun w g b m => ?_, fun w => P.e_deg.2.forall.2 fun γ => ?_⟩
  · obtain ⟨u, h, rfl⟩ := P.surj ((congrArg P.V.deg (P.toSec_deg c ψ g)).le m)
    obtain ⟨x, l, max⟩ := (P.e.pt w).exists_isMax
    obtain ⟨s, n, a, ha, e⟩ := ψ.exists_lift (mem_zeros_of_le (P.core c w) l) max 1 (g := g) (F := T.germ u)
      ((iSup_le fun _ _ => germ_mem : _ ≤ (T.formalDegree (ψ.deg g)).comap T.germ.toLinearMap) h)
    obtain ⟨⟨u₁, -, e₁, v₁⟩, u₂, -, e₂, v₂⟩ := And.intro (P.exists_value c ψ s.mem) (P.exists_value c ψ ha)
    refine ⟨s, fun m => n (ψ.pt_mono (P.core c w) l (P.pt_toBase c ψ w ▸ (Map.mem_pt _ s.mem).2 m)), a, ha, ?_⟩
    rw [← map_mul] at e
    rw [e₁, e₂, ← map_mul, ← sub_eq_zero, ← map_sub, P.ker, ← value_germ c]
    simp only [map_sub, map_mul, ← v₁, ← v₂, ← Cone.value_congr c e, sub_self]
  obtain ⟨g, n, u, h, ne⟩ := ample (ptOf (P.j.pt w)) γ
  exact ⟨g, Set.mem_of_eq_of_mem ((congrArg (· - _) (P.toSec_deg c ψ g)).trans ((map_sub ..).symm.trans (P.j_deg (_, n)).symm)) (P.j.mem_cone ⟨u, h, mem_ptOf.not.1 ne⟩)⟩

end Probe
end ArthurParameters.Cut.Special
