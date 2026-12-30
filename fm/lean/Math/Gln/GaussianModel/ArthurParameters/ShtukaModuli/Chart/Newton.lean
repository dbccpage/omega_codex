import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Galleries
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.LocalRings
import Mathlib.RingTheory.Smooth.Locus

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan Filter
variable {ι n R S Δ L : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
  [CommRing Δ] [CommRing L] [Algebra Δ L]

theorem exists_of_ev {X : Matrix n n R} (h : G.ideal ≤ RingHom.ker (ev X)) : ∃ g ∈ G.scheme R, g.1 = X :=
  have : X.det = 1 := by simpa [RingHom.map_det, sub_eq_zero] using h G.det_mem_ideal
  ⟨((isUnit_iff_isUnit_det X).2 (this ▸ isUnit_one)).unit, h, rfl⟩

theorem ev_generic (f : MvPolynomial (n × n) ℤ →+* R) : ev ((generic n).map f) = f := MvPolynomial.ringHom_ext (by simp) (by simp [generic])

theorem formallySmooth : Algebra.FormallySmooth ℤ (_ ⧸ G.ideal) := by
  have := Algebra.FinitePresentation.quotient (R := ℤ) (IsNoetherian.noetherian G.ideal)
  refine Algebra.smoothLocus_eq_univ_iff.1 (Set.eq_univ_of_forall fun p => .of_comp_surjective fun B _ _ I sq f => ?_)
  let u := (algebraMap _ (Localization.AtPrime p.asIdeal)).comp (Ideal.Quotient.mk G.ideal)
  obtain ⟨g, m, e⟩ := G.exists_of_ev (X := (generic n).map u) fun _ h => by
    rw [ev_generic]; simp only [RingHom.mem_ker, u, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]
  have : G.points (B ⧸ I) ≤ (G.points B).map (GeneralLinearGroup.map (Ideal.Quotient.mk I)) :=
    G.points_le fun i => Ideal.Quotient.mk_surjective.forall.2 fun c => by constructor <;> exact ⟨G.x _ c, G.x_mem _ _, G.map_x ..⟩
  obtain ⟨h, m, q⟩ := this (G.map_mem_points f.toRingHom (G.scheme_eq_points.le m))
  let v := Ideal.Quotient.lift G.ideal (ev h.1) (G.points_le_scheme m)
  have comm : ∀ x, Ideal.Quotient.mk I (v x) = f (algebraMap _ _ x) := Ideal.Quotient.mk_surjective.forall.2 fun P =>
    (map_ev _ h.1 P).trans (.trans (by rw [show h.1.map _ = g.1.map f from congr($q), e]; rfl) congr($(ev_generic (f.toRingHom.comp u)) P))
  let l := IsLocalization.lift (M := p.asIdeal.primeCompl) (S := Localization.AtPrime p.asIdeal) (g := v) fun y =>
    (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, sq⟩).1 (comm y ▸ (IsLocalization.map_units _ y).map f)
  exact ⟨⟨l, by simp⟩, AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext p.asIdeal.primeCompl (RingHom.ext fun x => by simp [l, comm]))⟩

theorem exists_newton : ∃ ρ : Matrix n n _, (∀ a b, (ρ - generic n) a b ∈ G.ideal) ∧ ∀ P ∈ G.ideal, ev ρ P ∈ G.ideal ^ 2 := by
  obtain ⟨s, e⟩ := (Algebra.FormallySmooth.iff_split_surjection _ (Ideal.Quotient.mkₐ_surjective ℤ G.ideal)).1 G.formallySmooth
  choose ρ h using fun a b => Ideal.Quotient.mk_surjective (s (Ideal.Quotient.mk _ (generic n a b)))
  refine ⟨of ρ, fun a b => Ideal.Quotient.eq.1 (.trans (congrArg (Ideal.Quotient.mkₐ ℤ G.ideal).kerSquareLift (h a b)) congr($e _)), fun P m => ?_⟩
  refine (Ideal.pow_right_mono (Ideal.Quotient.mkₐ_ker ℤ G.ideal).le 2) (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  refine (map_ev ..).trans (.trans (congrArg (ev · P) (Matrix.ext h)) (.trans congr($(ev_generic (s.toRingHom.comp (Ideal.Quotient.mk _))) P) ?_))
  simp [Ideal.Quotient.eq_zero_iff_mem.2 m]

def newton (X : Matrix n n R) : Matrix n n R := G.exists_newton.choose.map (ev X)

theorem map_newton (f : R →+* S) : Function.Semiconj (fun X : Matrix n n R => X.map f) G.newton G.newton := fun _ => Matrix.ext fun _ _ => map_ev ..

namespace Disc
variable (D : Disc Δ L) {N N' : Ideal Δ} {i j m : ℤ} {x y : L}

def times (N : Ideal Δ) (j : ℤ) : AddSubgroup L := N.toAddSubgroup.map ((AddMonoidHom.mulLeft (D.τ ^ j).1).comp (algebraMap Δ L).toAddMonoidHom)

variable {D}

theorem mem_times : x ∈ D.times N j ↔ ∃ d ∈ N, (D.τ ^ j).1 * algebraMap Δ L d = x := .rfl
theorem times_le : D.times N j ≤ D.pow j := fun _ ⟨d, _, e⟩ => D.mem_pow.2 ⟨d, e⟩

theorem mul_times (p : x ∈ D.pow i) (q : y ∈ D.times N j) (l : m ≤ i + j := by omega) : x * y ∈ D.times N m := by
  obtain ⟨d, h, rfl⟩ := mem_times.1 q
  obtain ⟨c, e⟩ := D.mem_pow.1 (D.mul_mem p (D.zpow_mem j) l)
  exact mem_times.2 ⟨_, N.mul_mem_left c h, by rw [map_mul, ← mul_assoc, e, mul_assoc]⟩

theorem times_anti (q : y ∈ D.times N j) (l : i ≤ j := by omega) : y ∈ D.times N i := one_mul y ▸ mul_times D.one_mem q

theorem times_inf (p : x ∈ D.times N j) (q : x ∈ D.times N' j) : x ∈ D.times (N ⊓ N') j :=
  have ⟨⟨c, p, e⟩, _, q, f⟩ := And.intro (mem_times.1 p) (mem_times.1 q)
  ⟨c, ⟨p, D.injective ((Units.mul_right_inj _).1 (f.trans e.symm)) ▸ q⟩, e⟩

end Disc

namespace Newton
open Disc

theorem bounded (c : ℕ) (P : MvPolynomial (n × n) ℤ) : ∀ᶠ e : ℕ in atTop, ∀ {Δ L : Type} [CommRing Δ] [CommRing L] [Algebra Δ L] {D : Disc Δ L}
    {X : Matrix n n L}, (∀ a b, X a b ∈ D.pow (-c)) → ev X P ∈ D.pow (-e) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact .of_forall fun e _ _ _ _ _ D _ _ => D.pow_anti (k := 0) (by omega) (by simpa using D.map_mem a)
  | add _ _ p q => filter_upwards [p, q] with e p q _ _ _ _ _ _ X h using map_add (ev X) .. ▸ add_mem (p h) (q h)
  | mul_X _ i p =>
    obtain ⟨e, p⟩ := p.exists
    filter_upwards [eventually_ge_atTop (e + c)] with _ _ _ _ _ _ _ D X h
    rw [map_mul, ev_X]; exact D.mul_mem (p h) (h i.1 i.2)

theorem of_span (c : ℕ) {s} {P : MvPolynomial (n × n) ℤ} (m : P ∈ Ideal.span s) : ∀ᶠ e : ℕ in atTop, ∀ {Δ L : Type} [CommRing Δ] [CommRing L] [Algebra Δ L]
    {D : Disc Δ L} {X : Matrix n n L} {N j}, (∀ a b, X a b ∈ D.pow (-c)) → (∀ P ∈ s, ev X P ∈ D.times N j) → ev X P ∈ D.times N (j - e) := by
  induction m using Submodule.span_induction with
  | mem P m => exact .of_forall fun e _ _ _ _ _ _ _ _ _ _ h => times_anti (h P m)
  | zero => simp
  | add _ _ _ _ p q => filter_upwards [p, q] with e p q _ _ _ _ _ _ X _ _ b h using map_add (ev X) .. ▸ add_mem (p b h) (q b h)
  | smul Q _ _ p =>
    obtain ⟨e, p, q⟩ := (p.and (bounded c Q)).exists
    filter_upwards [eventually_ge_atTop (e + e)] with _ _ _ _ _ _ _ _ X _ _ b h
    rw [smul_eq_mul, map_mul]; exact mul_times (q b) (p b h)

variable {G} {s : Finset (MvPolynomial (n × n) ℤ)} (span : Ideal.span s = G.ideal)
include span

open Pointwise in
theorem step (c : ℕ) : ∃ e : ℕ, ∀ {Δ L : Type} [CommRing Δ] [CommRing L] [Algebra Δ L] {D : Disc Δ L} {X : Matrix n n L} {N : Ideal Δ} {j r},
    N * N ≤ .span {D.t ^ r} * N → (∀ a b, X a b ∈ D.pow (-c)) → (∀ P ∈ s, ev X P ∈ D.times N j) →
      (∀ a b, G.newton X a b - X a b ∈ D.times N (j - e)) ∧ ∀ P ∈ s, ev (G.newton X) P ∈ D.times N (j + j + (r : ℕ) - e) := by
  have ⟨p, q⟩ := G.exists_newton.choose_spec
  obtain ⟨e, p, q⟩ := ((eventually_all.2 fun a => eventually_all.2 fun b => of_span c (span.ge (p a b))).and
    (s.eventually_all.2 fun P m => of_span c (P := ev G.exists_newton.choose P) (s := (s : Set _) * (s : Set (MvPolynomial (n × n) ℤ))) (by
      rw [← Ideal.span_mul_span, span, ← sq]; exact q P (span.le (Ideal.subset_span m))))).exists
  refine ⟨e, fun {_ _ _ _ _ D X _ _ _} sq b h => ⟨fun i j => by simpa [generic] using! p i j b h,
    fun P m => Set.mem_of_eq_of_mem (map_ev (ev X) G.exists_newton.choose P).symm (q P m b ?_)⟩⟩
  rintro _ ⟨P, p, Q, q, rfl⟩
  obtain ⟨⟨x, p, e⟩, y, q, f⟩ := And.intro (mem_times.1 (h P p)) (mem_times.1 (h Q q))
  obtain ⟨z, m, g⟩ := Ideal.mem_span_singleton_mul.1 (sq (Ideal.mul_mem_mul p q))
  refine mem_times.2 ⟨z, m, ?_⟩
  rw [map_mul, ← e, ← f, mul_mul_mul_comm, ← map_mul, ← g]; simp [_root_.zpow_add, D.map_t, mul_assoc]

theorem steps (c j : ℕ) : ∃ e : ℕ, ∀ {Δ L : Type} [CommRing Δ] [CommRing L] [Algebra Δ L] {D : Disc Δ L} {X : Matrix n n L} {N : Ideal Δ} {r},
    N * N ≤ .span {D.t ^ r} * N → e ≤ r → (∀ a b, X a b ∈ D.pow (-c)) → (∀ P ∈ s, ev X P ∈ D.times N (-j)) →
      (∀ a b, G.newton X a b - X a b ∈ D.times N (-e)) ∧ ∀ i : ℕ, (∀ P ∈ s, ev (G.newton^[i + 1] X) P ∈ D.pow i) ∧
        ∀ a b, G.newton^[i + 1 + 1] X a b - G.newton^[i + 1] X a b ∈ D.times N i := by
  obtain ⟨e, first⟩ := step span c
  obtain ⟨f, next⟩ := step span (c + j + e)
  refine ⟨2 * j + e + f + 1, fun {_ _ _ _ _ D X N _} sq l b h => ?_⟩
  obtain ⟨p, q⟩ := first sq b h
  have this (i : ℕ) : (∀ a b, G.newton^[i + 1] X a b ∈ D.pow (-(c + j + e : ℕ))) ∧ ∀ P ∈ s, ev (G.newton^[i + 1] X) P ∈ D.times N (f + i) := by
    induction i with
    | zero => exact ⟨fun x y => by simpa using add_mem (times_le (times_anti (p x y) (i := -(c + j + e : ℕ)))) (D.pow_anti (by omega) (b x y)), fun P m => times_anti (q P m)⟩
    | succ i ih =>
      obtain ⟨p, q⟩ := next sq ih.1 ih.2
      rw [Function.iterate_succ_apply']
      exact ⟨fun x y => sub_add_cancel (G.newton (G.newton^[i + 1] X) x y) _ ▸ add_mem (times_le (times_anti (p x y))) (ih.1 x y), fun P m => times_anti (q P m)⟩
  refine ⟨fun x y => times_anti (p x y), fun i => ⟨fun P m => times_le (times_anti ((this i).2 P m)), fun x y => ?_⟩⟩
  rw [Function.iterate_succ_apply']; exact times_anti ((next sq (this i).1 (this i).2).1 x y)

omit span in
theorem continuous {D : Disc Δ L} {c : ℕ} {Y : Matrix n n L} {X : ℕ → Matrix n n L} (b : ∀ a b, Y a b ∈ D.pow (-c))
    (h : ∀ a b (i : ℕ), Y a b - X i a b ∈ D.pow i) (P) : ∃ e : ℕ, ∀ i : ℕ, ev Y P - ev (X i) P ∈ D.pow (i - e) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ p q =>
    obtain ⟨⟨e, p⟩, f, q⟩ := And.intro p q
    exact ⟨e + f, fun i => by rw [map_add, map_add, add_sub_add_comm]; exact add_mem (D.pow_anti (by omega) (p i)) (D.pow_anti (by omega) (q i))⟩
  | mul_X P x p =>
    obtain ⟨⟨e, p⟩, f, q⟩ := And.intro p (bounded c P).exists
    refine ⟨e + f + c, fun i => Set.mem_of_eq_of_mem ?_ (sub_mem (add_mem (D.mul_mem (p i) (b x.1 x.2)) (D.mul_mem (q b) (h x.1 x.2 i))) (D.mul_mem (p i) (h x.1 x.2 i)))⟩
    simp; ring

end Newton
end ArthurParameters.Chevalley
