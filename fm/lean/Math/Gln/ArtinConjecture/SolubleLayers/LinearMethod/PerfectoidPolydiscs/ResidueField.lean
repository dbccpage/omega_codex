import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichSpectrum
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.IsometryExtension

noncomputable section
open Filter Topology

namespace ArtinSoluble.L.BerkovichSpaces
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {Ω : Type} [NormedField Ω] [NormedAlgebra ℂ_[p] Ω] [IsUltrametricDist Ω]

open P.Bdry.Closure (normedAlgebraOfIsometry exists_closure exists_completion)

variable (p Ω) in
include p in
theorem Res.nontrivial : ∃ x : Ω, x ≠ 0 ∧ ‖x‖ ≠ 1 :=
  (NormedField.exists_norm_lt_one ℂ_[p]).elim fun c h => ⟨algebraMap _ _ c, by simpa using h.1, by simpa using h.2.ne⟩

variable (p Ω) in
theorem Geo.exists_closure : ∃ (Ω' : Geo p) (_ : NormedAlgebra Ω Ω'), IsScalarTower ℂ_[p] Ω Ω' ∧ Dense {c : Ω' | IsAlgebraic Ω c} := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℂ_[p] Ω).injective
  obtain ⟨F, _, a, _, _, d⟩ := P.Bdry.Closure.exists_closure Ω (Res.nontrivial p Ω)
  let _ := normedAlgebraOfIsometry ((algebraMap Ω F).comp (algebraMap ℂ_[p] Ω)) (by simp)
  have : IsUltrametricDist F := .of_normedAlgebra Ω
  have t : IsScalarTower ℂ_[p] Ω F := .of_algebraMap_eq' rfl
  let _ : NontriviallyNormedField F := .ofNormNeOne (Res.nontrivial p F)
  exact ⟨⟨F⟩, a, t, d⟩

structure Res (x : Pt p R) where
  carrier : Type
  [field : NontriviallyNormedField carrier]
  [algebra : NormedAlgebra ℂ_[p] carrier]
  [complete : CompleteSpace carrier]
  ev : R →ₐ[ℂ_[p]] carrier
  norm_ev : ∀ a, ‖ev a‖ = x a
  dense : DenseRange fun a : R × R => ev a.1 / ev a.2

namespace Pt
variable (x : Pt p R)

def valuation : Valuation R NNReal where
  toFun a := ⟨x a, x.nonneg a⟩
  map_zero' := NNReal.eq (map_zero x)
  map_one' := NNReal.eq (map_one x)
  map_mul' a b := NNReal.eq (map_mul x a b)
  map_add_le_max' := x.add_le

@[simp] theorem coe_valuation (a) : (x.valuation a : ℝ) = x a := rfl

theorem exists_fractions : ∃ (k : Type) (_ : NormedField k) (e : R →+* k), (∀ a, ‖e a‖ = x a) ∧ (∀ z, ∃ a b, e a / e b = z) ∧
    ∀ (L : Type) [NormedField L] (φ : R →+* L), (∀ a, ‖φ a‖ = x a) → ∃ i : k →+* L, ∀ a, i (e a) = φ a := by
  let I := x.valuation.supp
  have mem (a) : a ∈ I ↔ x a = 0 := NNReal.coe_eq_zero.symm
  have le : nonZeroDivisors (R ⧸ I) ≤ (x.valuation.onQuot (J := I) le_rfl).supp.primeCompl :=
    fun a ha h => nonZeroDivisors.ne_zero ha (x.valuation.supp_quot_supp.le h)
  obtain ⟨v, hv⟩ : ∃ v : Valuation (FractionRing (R ⧸ I)) NNReal, ∀ a, v (algebraMap _ _ (Ideal.Quotient.mk I a)) = x.valuation a :=
    ⟨_, fun a => Valuation.extendToLocalization_apply_map_apply _ le _ (Ideal.Quotient.mk I a)⟩
  let w : AbsoluteValue (FractionRing (R ⧸ I)) ℝ := ⟨⟨fun a => v a, by simp⟩, fun a => (v a).2, by simp,
    fun a b => NNReal.coe_le_coe.2 ((v.map_add a b).trans (max_le le_self_add le_add_self))⟩
  refine ⟨_, w.toNormedField, (algebraMap (R ⧸ I) (FractionRing (R ⧸ I))).comp (Ideal.Quotient.mk I), fun a => ?_, fun z => ?_, fun L _ φ h => ?_⟩
  · exact congrArg NNReal.toReal (hv a)
  · obtain ⟨⟨a⟩, ⟨b⟩, -, e⟩ := IsFractionRing.div_surjective (A := R ⧸ I) z
    exact ⟨a, b, e⟩
  · simp only [← h, norm_eq_zero] at mem
    exact ⟨IsFractionRing.lift (RingHom.lift_injective_of_ker_le_ideal I (fun a => (mem a).1) fun a => (mem a).2),
      fun a => IsFractionRing.lift_algebraMap _ (Ideal.Quotient.mk I a)⟩

theorem nonempty_res : Nonempty (Res x) := by
  obtain ⟨k, _, e, ne, fr, -⟩ := x.exists_fractions
  let _ := normedAlgebraOfIsometry (e.comp (algebraMap ℂ_[p] R)) (by simp [ne])
  have : IsUltrametricDist k := .of_normedAlgebra ℂ_[p]
  obtain ⟨L, _, _, i, ni, d⟩ := exists_completion k (Res.nontrivial p k)
  let _ := normedAlgebraOfIsometry ((i.comp e).comp (algebraMap ℂ_[p] R)) (by simp [ne, ni])
  refine ⟨L, ⟨i.comp e, fun _ => rfl⟩, fun a => (ni _).trans (ne a), d.mono (Set.range_subset_iff.2 fun z => ?_)⟩
  obtain ⟨a, b, rfl⟩ := fr z
  exact ⟨(a, b), (map_div₀ i _ _).symm⟩

def H : Type := x.nonempty_res.some.carrier

instance : NontriviallyNormedField x.H := x.nonempty_res.some.field
instance : NormedAlgebra ℂ_[p] x.H := x.nonempty_res.some.algebra
instance : CompleteSpace x.H := x.nonempty_res.some.complete
instance : IsUltrametricDist x.H := .of_normedAlgebra ℂ_[p]
instance : CharZero x.H := charZero_of_injective_algebraMap (algebraMap ℂ_[p] _).injective

def ev : R →ₐ[ℂ_[p]] x.H := x.nonempty_res.some.ev

@[simp] theorem norm_ev (a) : ‖x.ev a‖ = x a := x.nonempty_res.some.norm_ev a
@[simp] theorem of_ev : of x.ev = x := ext x.norm_ev
theorem ev_eq_zero {a} : x.ev a = 0 ↔ x a = 0 := by rw [← norm_ev, norm_eq_zero]
theorem denseRange_ev : DenseRange fun a : R × R => x.ev a.1 / x.ev a.2 := x.nonempty_res.some.dense

theorem exists_frac_near (z : x.H) {ε : ℝ} (h : 0 < ε) : ∃ a b, x b ≠ 0 ∧ ‖z - x.ev a / x.ev b‖ < ε := by
  obtain ⟨⟨a, b⟩, e⟩ := x.denseRange_ev.exists_dist_lt z h
  rw [dist_eq_norm] at e
  by_cases hb : x b = 0
  exacts [⟨0, 1, by simpa [x.ev_eq_zero.2 hb] using e⟩, ⟨a, b, hb, e⟩]

variable {x}

theorem H_ext {i j : x.H →ₐ[ℂ_[p]] Ω} (hi : ∀ z, ‖i z‖ = ‖z‖) (hj : ∀ z, ‖j z‖ = ‖z‖) (h : ∀ a, i (x.ev a) = j (x.ev a)) : i = j :=
  DFunLike.coe_injective <| x.denseRange_ev.equalizer (AddMonoidHomClass.isometry_of_norm i hi).continuous
    (AddMonoidHomClass.isometry_of_norm j hj).continuous (funext fun a => by simp [h])

section
variable [CompleteSpace Ω] (φ : R →ₐ[ℂ_[p]] Ω) (h : of φ = x)

include h in
theorem exists_liftH : ∃ i : x.H →ₐ[ℂ_[p]] Ω, (∀ z, ‖i z‖ = ‖z‖) ∧ ∀ a, i (x.ev a) = φ a := by
  obtain ⟨k, _, e, ne, fr, un⟩ := x.exists_fractions
  have ex {L : Type} [NormedField L] (φ : R →+* L) (h : ∀ a, ‖φ a‖ = x a) : ∃ i : k →+* L, Isometry i ∧ ∀ a, i (e a) = φ a :=
    (un L φ h).imp fun i hi => ⟨AddMonoidHomClass.isometry_of_norm i fun z => by obtain ⟨a, b, rfl⟩ := fr z; simp [hi, h, ne], hi⟩
  obtain ⟨i, i1, i2⟩ := ex x.ev.toRingHom x.norm_ev
  obtain ⟨j, j1, j2⟩ := ex φ.toRingHom (DFunLike.congr_fun h)
  have d : DenseRange i := x.denseRange_ev.mono (Set.range_subset_iff.2 fun a => ⟨e a.1 / e a.2, by simp [i2]⟩)
  obtain ⟨g, c, hg⟩ : ∃ g : x.H →+* Ω, Continuous g ∧ ∀ z, g (i z) = j z :=
    ⟨IsDenseInducing.extendRingHom i1.isUniformInducing d j1.uniformContinuous,
      (uniformContinuous_uniformly_extend i1.isUniformInducing d j1.uniformContinuous).continuous,
      uniformly_extend_of_ind i1.isUniformInducing d j1.uniformContinuous⟩
  have ge (a) : g (x.ev a) = φ a := by simpa [i2, j2] using hg (e a)
  exact ⟨⟨g, fun c => by simpa using ge (algebraMap _ _ c)⟩, fun z => d.induction_on (p := fun z => ‖g z‖ = ‖z‖) z
    (isClosed_eq c.norm continuous_norm) fun z => by rw [hg, i1.norm_map_of_map_zero i.map_zero, j1.norm_map_of_map_zero j.map_zero], ge⟩

def liftH : x.H →ₐ[ℂ_[p]] Ω := (exists_liftH φ h).choose

@[simp] theorem norm_liftH (z) : ‖liftH φ h z‖ = ‖z‖ := (exists_liftH φ h).choose_spec.1 z
@[simp] theorem liftH_ev (a) : liftH φ h (x.ev a) = φ a := (exists_liftH φ h).choose_spec.2 a
theorem isometry_liftH : Isometry (liftH φ h) := AddMonoidHomClass.isometry_of_norm _ (norm_liftH φ h)

abbrev algebraH : NormedAlgebra x.H Ω := normedAlgebraOfIsometry (liftH φ h).toRingHom (norm_liftH φ h)
end

abbrev mapH (f : R →ₐ[ℂ_[p]] S) (y : Pt p S) (h : y.comap f = x) : x.H →ₐ[ℂ_[p]] y.H :=
  liftH (y.ev.comp f) (by rw [← comap_of, of_ev, h])

theorem denseAt_iff {f : R →ₐ[ℂ_[p]] S} {y : Pt p S} (h : y.comap f = x) : y.DenseAt f ↔ Function.Surjective (mapH f y h) := by
  have key (s a) {b} (hb : y (f b) ≠ 0) (ε) : ‖y.ev s - mapH f y h (x.ev a / x.ev b)‖ < ε ↔ y (f b * s - f a) < ε * y (f b) := by
    simp only [map_div₀, liftH_ev, AlgHom.comp_apply]
    rw [sub_div' (mt y.ev_eq_zero.1 hb), ← map_mul, ← map_sub, norm_div, norm_ev, norm_ev,
      div_lt_iff₀ ((y.nonneg _).lt_of_ne' hb), mul_comm s]
  have cl : IsClosed (Set.range (mapH f y h)) := (isometry_liftH _ _).isClosedEmbedding.isClosed_range
  refine ⟨fun d z => ?_, fun o s ε hε => ?_⟩
  · have m (s) : y.ev s ∈ (mapH f y h).fieldRange := cl.closure_subset <| Metric.mem_closure_range_iff.2 fun ε hε => by
      obtain ⟨a, b, e⟩ := d s ε hε
      exact ⟨_, (dist_eq_norm _ _).trans_lt ((key s a (fun z => e.not_ge (by simp [z])) ε).2 e)⟩
    exact y.denseRange_ev.induction_on z cl fun a => div_mem (m a.1) (m a.2)
  · obtain ⟨z, hz⟩ := o (y.ev s)
    obtain ⟨a, b, hb, e⟩ := x.exists_frac_near z hε
    exact ⟨a, b, (key s a (by rwa [← comap_apply, h]) ε).1 (by rwa [← hz, ← map_sub, norm_liftH])⟩

end Pt
end ArtinSoluble.L.BerkovichSpaces
