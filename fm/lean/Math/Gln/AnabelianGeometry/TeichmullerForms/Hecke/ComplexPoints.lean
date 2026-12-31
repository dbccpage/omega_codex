import Gln.AnabelianGeometry.TeichmullerForms.Hecke.GaloisPoints
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Charts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open Transfer Filter Topology

variable {F : Type} [Field F] [Algebra Qbar F]

@[ext] structure ComplexPoint (ι : Qbar →+* ℂ) (K : IntermediateField Qbar F) (t : Set F) where
  ring : Subalgebra Qbar F
  value : F → ℂ
  value_add : ∀ f ∈ ring, ∀ h ∈ ring, value (f + h) = value f + value h
  value_mul : ∀ f ∈ ring, ∀ h ∈ ring, value (f * h) = value f * value h
  value_algebraMap : ∀ c, value (algebraMap Qbar F c) = ι c
  value_of_notMem : ∀ f ∉ ring, value f = 0
  exists_chart : ∃ s ∈ t, ∀ f, f ∈ ring ↔ ∃ b ∈ chart K t s, value b ≠ 0 ∧ b * f ∈ chart K t s

namespace ComplexPoint
variable {ι : Qbar →+* ℂ} {K K' : IntermediateField Qbar F} {t t' : Set F} {s f : F}

instance instCoeFunForallComplex : CoeFun (ComplexPoint ι K t) fun _ => F → ℂ := ⟨value⟩

instance instTopologicalSpace : TopologicalSpace (ComplexPoint ι K t) :=
  .generateFrom {U | ∃ f O, IsOpen O ∧ U = {x | f ∈ x.ring ∧ x f ∈ O}}

def InChart (x : ComplexPoint ι K t) (s : F) : Prop := s ∈ t ∧ chart K t s ≤ x.ring

def LiesOver (x : ComplexPoint ι K' t') (y : ComplexPoint ι K t) : Prop :=
  ∀ f ∈ y.ring, f ∈ x.ring ∧ x f = y f

def eval (x : ComplexPoint ι K t) : x.ring →+* ℂ where
  toFun f := x f
  map_one' := by simpa using x.value_algebraMap 1
  map_zero' := by simpa using x.value_algebraMap 0
  map_mul' f h := x.value_mul _ f.2 _ h.2
  map_add' f h := x.value_add _ f.2 _ h.2

section values
variable (x : ComplexPoint ι K t) {b : F}

@[simp] theorem value_one : x 1 = 1 := x.eval.map_one

@[simp] theorem value_zero : x 0 = 0 := x.eval.map_zero

theorem value_pow (h : f ∈ x.ring) (n : ℕ) : x (f ^ n) = x f ^ n := x.eval.map_pow ⟨f, h⟩ n

theorem mem_of_value_ne_zero (h : x f ≠ 0) : f ∈ x.ring := not_not.1 (mt (x.value_of_notMem f) h)

theorem ne_zero_of_value_ne_zero (h : x f ≠ 0) : f ≠ 0 := fun e => h (e ▸ x.value_zero)

theorem inv_mem (h : x f ≠ 0) : f⁻¹ ∈ x.ring := by
  obtain ⟨s, -, e⟩ := x.exists_chart
  obtain ⟨b, hb, hb₀, hbf⟩ := (e f).1 (x.mem_of_value_ne_zero h)
  refine (e _).2 ⟨_, hbf, ?_, by rwa [mul_inv_cancel_right₀ (x.ne_zero_of_value_ne_zero h)]⟩
  rw [x.value_mul _ (x.mem_of_value_ne_zero hb₀) _ (x.mem_of_value_ne_zero h)]
  exact mul_ne_zero hb₀ h

theorem value_ne_zero (h₀ : f ≠ 0) (h : f ∈ x.ring) (h' : f⁻¹ ∈ x.ring) : x f ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := x f⁻¹) (by rw [← x.value_mul _ h _ h', mul_inv_cancel₀ h₀, value_one])

theorem mem_of_mul_mem (hb : x b ≠ 0) (h : b * f ∈ x.ring) : f ∈ x.ring := by
  simpa [x.ne_zero_of_value_ne_zero hb] using mul_mem (x.inv_mem hb) h

theorem value_eq_div (hb : x b ≠ 0) (h : b * f ∈ x.ring) : x f = x (b * f) / x b := by
  rw [x.value_mul _ (x.mem_of_value_ne_zero hb) _ (x.mem_of_mul_mem hb h), mul_div_cancel_left₀ _ hb]

theorem mem_of_mem_ring (h : f ∈ x.ring) : f ∈ K := by
  obtain ⟨s, -, e⟩ := x.exists_chart
  obtain ⟨b, hb, hb₀, hbf⟩ := (e f).1 h
  simpa [x.ne_zero_of_value_ne_zero hb₀] using div_mem (mem_chart.1 hbf).1 (mem_chart.1 hb).1

def evalOn {R : Subalgebra Qbar F} (h : R ≤ x.ring) : R →+* ℂ := x.eval.comp (Subalgebra.inclusion h).toRingHom

@[simp] theorem evalOn_apply {R : Subalgebra Qbar F} (h : R ≤ x.ring) (f : R) : x.evalOn h f = x f := rfl

end values

theorem exists_inChart (x : ComplexPoint ι K t) : ∃ s, x.InChart s :=
  x.exists_chart.imp fun _ h => ⟨h.1, fun f hf => (h.2 f).2 ⟨1, one_mem _, by simp, by simpa⟩⟩

theorem eventually_mem_chart (ht : IsLinearSystem K t) {s' : F} (hs : s ∈ t) (hs' : s' ∈ t)
    (hf : f ∈ chart K t s') : ∀ᶠ n in atTop, (s' / s) ^ n * f ∈ chart K t s :=
  eventually_pow_mul_mem_chart ht.finite hs (div_mem_chart ht hs hs') (mem_chart.1 hf).1
    fun _ hz h => ((hz.inChart_iff ht).2 ⟨hs', h⟩).chart_le hf

theorem InChart.div_mem (ht : IsLinearSystem K t) {x : ComplexPoint ι K t} (h : x.InChart s) {s' : F}
    (hs' : s' ∈ t) : s' / s ∈ x.ring := h.2 (div_mem_chart ht h.1 hs')

theorem InChart.inChart_iff (ht : IsLinearSystem K t) {x : ComplexPoint ι K t} (h : x.InChart s) {s' : F} :
    x.InChart s' ↔ s' ∈ t ∧ x (s' / s) ≠ 0 := by
  refine ⟨fun h' => ⟨h'.1, x.value_ne_zero (div_ne_zero (ht.ne_zero h'.1) (ht.ne_zero h.1))
    (h.div_mem ht h'.1) (by simpa using h'.div_mem ht h.1)⟩, fun h' => ⟨h'.1, fun f hf => ?_⟩⟩
  obtain ⟨n, hn⟩ := (eventually_mem_chart ht h.1 h'.1 hf).exists
  exact x.mem_of_mul_mem (by rw [x.value_pow (h.div_mem ht h'.1)]; exact pow_ne_zero _ h'.2) (h.2 hn)

theorem LiesOver.refl (x : ComplexPoint ι K t) : x.LiesOver x := fun _ h => ⟨h, rfl⟩

theorem LiesOver.trans {K'' : IntermediateField Qbar F} {t'' : Set F} {x : ComplexPoint ι K'' t''}
    {y : ComplexPoint ι K' t'} {z : ComplexPoint ι K t} (h : x.LiesOver y) (h' : y.LiesOver z) : x.LiesOver z :=
  fun f hf => ⟨(h f (h' f hf).1).1, (h f (h' f hf).1).2.trans (h' f hf).2⟩

theorem LiesOver.inChart_iff (ht : IsLinearSystem K t) {x : ComplexPoint ι K' t'} {y : ComplexPoint ι K t}
    (h : x.LiesOver y) : y.InChart s ↔ s ∈ t ∧ ∀ s' ∈ t, s' / s ∈ x.ring := by
  refine ⟨fun hs => ⟨hs.1, fun s' hs' => (h _ (hs.div_mem ht hs')).1⟩, fun hs => ?_⟩
  obtain ⟨s₀, h₀⟩ := y.exists_inChart
  obtain ⟨h₁, h₂⟩ := h _ (h₀.div_mem ht hs.1)
  exact (h₀.inChart_iff ht).2 ⟨hs.1, h₂ ▸ x.value_ne_zero (div_ne_zero (ht.ne_zero hs.1) (ht.ne_zero h₀.1)) h₁
    (by simpa using hs.2 _ h₀.1)⟩

theorem inChart_iff (ht : IsLinearSystem K t) {x : ComplexPoint ι K t} :
    x.InChart s ↔ s ∈ t ∧ ∀ s' ∈ t, s' / s ∈ x.ring := (LiesOver.refl x).inChart_iff ht

theorem LiesOver.inChart_congr (ht : IsLinearSystem K t) (hK : K ≤ K') {x : ComplexPoint ι K' t}
    {y : ComplexPoint ι K t} (h : x.LiesOver y) : x.InChart s ↔ y.InChart s :=
  (ComplexPoint.inChart_iff (ht.mono hK)).trans (h.inChart_iff ht).symm

theorem InChart.mem_ring_iff (ht : IsLinearSystem K t) {x : ComplexPoint ι K t} (h : x.InChart s) :
    f ∈ x.ring ↔ ∃ b ∈ chart K t s, x b ≠ 0 ∧ b * f ∈ chart K t s := by
  refine ⟨fun hf => ?_, fun ⟨b, _, hb, hf⟩ => x.mem_of_mul_mem hb (h.2 hf)⟩
  obtain ⟨s₀, hs₀, e⟩ := x.exists_chart
  have h₀ : x.InChart s₀ := ⟨hs₀, fun f hf => (e f).2 ⟨1, one_mem _, by simp, by simpa⟩⟩
  obtain ⟨b, hb, hb₀, hbf⟩ := (e f).1 hf
  obtain ⟨n, h₁, h₂⟩ := ((eventually_mem_chart ht h.1 hs₀ hb).and (eventually_mem_chart ht h.1 hs₀ hbf)).exists
  refine ⟨_, h₁, ?_, by rwa [mul_assoc]⟩
  rw [x.value_mul _ (pow_mem (h.div_mem ht hs₀) n) _ (h₀.2 hb), x.value_pow (h.div_mem ht hs₀)]
  exact mul_ne_zero (pow_ne_zero _ ((h.inChart_iff ht).1 h₀).2) hb₀

theorem InChart.liesOver (ht : IsLinearSystem K t) {x : ComplexPoint ι K' t'} {y : ComplexPoint ι K t}
    (h : y.InChart s) (hx : chart K t s ≤ x.ring) (e : ∀ f ∈ chart K t s, x f = y f) : x.LiesOver y := by
  intro f hf
  obtain ⟨b, hb, hb₀, hbf⟩ := (h.mem_ring_iff ht).1 hf
  have := (e b hb).trans_ne hb₀
  exact ⟨x.mem_of_mul_mem this (hx hbf),
    by rw [x.value_eq_div this (hx hbf), y.value_eq_div hb₀ (h.2 hbf), e _ hb, e _ hbf]⟩

theorem InChart.eq (ht : IsLinearSystem K t) {x y : ComplexPoint ι K t} (hx : x.InChart s) (hy : y.InChart s)
    (e : ∀ f ∈ chart K t s, x f = y f) : x = y := by
  have h := hy.liesOver ht hx.2 e
  have h' := hx.liesOver ht hy.2 fun f hf => (e f hf).symm
  have hr : x.ring = y.ring := le_antisymm (fun f hf => (h' f hf).1) fun f hf => (h f hf).1
  refine ComplexPoint.ext hr (funext fun f => ?_)
  by_cases hf : f ∈ y.ring
  · exact (h f hf).2
  · rw [y.value_of_notMem f hf, x.value_of_notMem f (hr ▸ hf)]

theorem LiesOver.unique (ht : IsLinearSystem K t) {x : ComplexPoint ι K' t'} {y z : ComplexPoint ι K t}
    (hy : x.LiesOver y) (hz : x.LiesOver z) : y = z := by
  obtain ⟨s, h⟩ := y.exists_inChart
  have h' := (hz.inChart_iff ht).2 ((hy.inChart_iff ht).1 h)
  exact h.eq ht h' fun f hf => (hy f (h.2 hf)).2.symm.trans (hz f (h'.2 hf)).2

theorem exists_localisation {R : Subalgebra Qbar F} (φ : R →+* ℂ) :
    ∃ (O : Subalgebra Qbar F) (v : F → ℂ), (∀ f, f ∈ O ↔ ∃ a b : R, φ b ≠ 0 ∧ b * f = a) ∧
      (∀ f ∉ O, v f = 0) ∧ (∀ f : R, v f = φ f) ∧
      ∀ f ∈ O, ∀ h ∈ O, v (f + h) = v f + v h ∧ v (f * h) = v f * v h := by
  have hmul {a b c d : R} {f h : F} (e : b * f = a) (e' : d * h = c) : (b * d : R) * (f * h) = (a * c : R) := by
    push_cast; rw [← e, ← e']; ring
  have hadd {a b c d : R} {f h : F} (e : b * f = a) (e' : d * h = c) :
      (b * d : R) * (f + h) = (a * d + b * c : R) := by
    push_cast; rw [← e, ← e']; ring
  have hne {b d : R} (hb : φ b ≠ 0) (hd : φ d ≠ 0) : φ (b * d) ≠ 0 := by simp [hb, hd]
  let O : Subalgebra Qbar F :=
    { carrier := {f | ∃ a b : R, φ b ≠ 0 ∧ b * f = a}
      mul_mem' := fun ⟨_, _, hb, e⟩ ⟨_, _, hd, e'⟩ => ⟨_, _, hne hb hd, hmul e e'⟩
      add_mem' := fun ⟨_, _, hb, e⟩ ⟨_, _, hd, e'⟩ => ⟨_, _, hne hb hd, hadd e e'⟩
      algebraMap_mem' := fun c => ⟨algebraMap _ _ c, 1, by simp, one_mul _⟩ }
  have (f : F) : ∃ v : ℂ, (f ∉ O → v = 0) ∧ ∀ a b : R, φ b ≠ 0 → b * f = a → v = φ a / φ b := by
    by_cases hf : f ∈ O
    · obtain ⟨a, b, hb, e⟩ := id hf
      refine ⟨φ a / φ b, absurd hf, fun c d hd e' => ?_⟩
      rw [div_eq_div_iff hb hd, ← map_mul, ← map_mul]
      exact congrArg φ (Subtype.ext (by push_cast; rw [← e, ← e']; ring))
    · exact ⟨0, fun _ => rfl, fun a b hb e => (hf ⟨a, b, hb, e⟩).elim⟩
  choose v h₀ hv using this
  refine ⟨O, v, fun _ => .rfl, h₀, fun f => by simpa using hv f f 1, fun f ⟨a, b, hb, e⟩ h ⟨c, d, hd, e'⟩ => ?_⟩
  rw [hv _ _ _ hb e, hv _ _ _ hd e', hv _ _ _ (hne hb hd) (hmul e e'), hv _ _ _ (hne hb hd) (hadd e e')]
  simp [div_add_div _ _ hb hd, div_mul_div_comm]

theorem existsUnique_of_hom (ht : IsLinearSystem K t) (hs : s ∈ t) (φ : chart K t s →+* ℂ)
    (hφ : ∀ c, φ (algebraMap Qbar _ c) = ι c) :
    ∃! x : ComplexPoint ι K t, x.InChart s ∧ ∀ f : chart K t s, x f = φ f := by
  refine existsUnique_of_exists_of_unique ?_ fun x y hx hy =>
    hx.1.eq ht hy.1 fun f hf => (hx.2 ⟨f, hf⟩).trans (hy.2 ⟨f, hf⟩).symm
  obtain ⟨O, v, hO, h₀, hv, e⟩ := exists_localisation φ
  exact ⟨⟨O, v, fun f hf h hh => (e f hf h hh).1, fun f hf h hh => (e f hf h hh).2,
    fun c => (hv (algebraMap _ _ c)).trans (hφ c), h₀, s, hs, fun f => (hO f).trans
      ⟨fun ⟨a, b, hb, e⟩ => ⟨b, b.2, (hv b).trans_ne hb, e ▸ a.2⟩,
        fun ⟨b, hb, hb₀, h⟩ => ⟨⟨_, h⟩, ⟨b, hb⟩, (hv _).symm.trans_ne hb₀, rfl⟩⟩⟩,
    ⟨hs, fun f hf => (hO f).2 ⟨⟨f, hf⟩, 1, by simp, one_mul f⟩⟩, hv⟩

theorem isIntegral_inclusion {R R' : Subalgebra Qbar F} (h : R ≤ R') (hi : ∀ f ∈ R', IsIntegral R f) :
    (Subalgebra.inclusion h).toRingHom.IsIntegral := fun f =>
  (hi f f.2).imp fun P hP => ⟨hP.1, Subtype.ext ((P.hom_eval₂ _ R'.val.toRingHom f).trans hP.2)⟩

theorem adjoin_le_chart (ht : IsLinearSystem K t) (hs : s ∈ t) :
    Algebra.adjoin Qbar ((· / s) '' t) ≤ chart K t s :=
  Algebra.adjoin_le (Set.image_subset_iff.2 fun _ => div_mem_chart ht hs)

theorem InChart.exists_point (ht : IsLinearSystem K t) {x : ComplexPoint ι K t} (h : x.InChart s)
    {S : Set (chart K t s)} (hS : S.Finite) :
    ∃ z : Point F, z.InChart t s ∧ (∀ f ∈ chart K t s, x f = 0 → z f = 0) ∧ ∀ f ∈ S, z f = 0 → x f = 0 := by
  classical
  obtain ⟨S, rfl⟩ := hS.exists_finset_coe
  have := Algebra.FiniteType.adjoin_of_finite (R := Qbar) (ht.finite.image (· / s))
  have : IsJacobsonRing (Algebra.adjoin Qbar ((· / s) '' t)) := isJacobsonRing_of_finiteType (A := Qbar)
  have hJ := isJacobsonRing_of_isIntegral' _
    (isIntegral_inclusion (adjoin_le_chart ht h.1) fun f hf => (mem_chart.1 hf).2)
  have hD : ∏ f ∈ S with x f.1 ≠ 0, f ∉ (RingHom.ker (x.evalOn h.2)).jacobson := by
    rw [hJ.out (RingHom.ker_isPrime _).isRadical, RingHom.mem_ker, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f hf => (Finset.mem_filter.1 hf).2
  simp only [Ideal.jacobson, Ideal.mem_sInf, not_forall] at hD
  obtain ⟨m, ⟨hle, hm⟩, hD⟩ := hD
  obtain ⟨z, hz, e⟩ := exists_point_of_ne_top ht h.1 hm.ne_top
  have hk := hm.eq_of_le (RingHom.ker_ne_top (z.eval _ hz.chart_le)) e
  exact ⟨z, hz, fun f hf h₀ => e ⟨f, hf⟩ (hle h₀), fun f hf h₀ =>
    not_not.1 fun hx => hD (m.prod_mem (Finset.mem_filter.2 ⟨hf, hx⟩) (hk.ge h₀))⟩

theorem exists_point (ht : IsLinearSystem K t) (x : ComplexPoint ι K t) (S : Finset F)
    (hS : ∀ f ∈ S, f ∈ x.ring) : ∃ z : Point F, (∀ f ∈ z.stalk K t, f ∈ x.ring ∧ (x f = 0 → z f = 0)) ∧
      ∀ f ∈ S, f ∈ z.stalk K t ∧ (z f = 0 → x f = 0) := by
  obtain ⟨s, h⟩ := x.exists_inChart
  choose b hb hb₀ hbf using fun f : S => (h.mem_ring_iff ht).1 (hS f f.2)
  obtain ⟨z, hz, h₁, h₂⟩ := h.exists_point ht
    ((Set.finite_range fun f => ⟨_, hb f⟩).union (Set.finite_range fun f => ⟨_, hbf f⟩))
  refine ⟨z, fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨b, hb, hb₀, hbf⟩ := (hz.mem_stalk_iff ht).1 hf
    have hx := x.mem_of_mul_mem (mt (h₁ b hb) hb₀) (h.2 hbf)
    refine ⟨hx, fun e => ?_⟩
    simpa [x.value_mul _ (h.2 hb) _ hx, z.value_mul (hz.chart_le hb) (Point.mem_ring_of_mem_stalk hf), e, hb₀]
      using h₁ _ hbf
  · have hs : f ∈ z.stalk K t :=
      ⟨s, hz, _, hb ⟨f, hf⟩, mt (h₂ _ (.inl ⟨⟨f, hf⟩, rfl⟩)) (hb₀ _), hbf ⟨f, hf⟩⟩
    refine ⟨hs, fun e => ?_⟩
    simpa [x.value_mul _ (h.2 (hb _)) _ (hS f hf),
      z.value_mul (hz.chart_le (hb _)) (Point.mem_ring_of_mem_stalk hs), e, hb₀] using h₂ _ (.inr ⟨⟨f, hf⟩, rfl⟩)

theorem isOpen_mem_ring (f : F) : IsOpen {x : ComplexPoint ι K t | f ∈ x.ring} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, _, isOpen_univ, by simp⟩

theorem isOpen_inChart (ht : IsLinearSystem K t) (s : F) : IsOpen {x : ComplexPoint ι K t | x.InChart s} :=
  isOpen_iff_eventually.2 fun _ h => (ht.finite.eventually_all.2 fun _ hs =>
    (isOpen_mem_ring _).mem_nhds (InChart.div_mem ht h hs)).mono fun _ hy => (inChart_iff ht).2 ⟨h.1, hy⟩

theorem InChart.eventually (ht : IsLinearSystem K t) {x : ComplexPoint ι K t} (h : x.InChart s) :
    ∀ᶠ y in 𝓝 x, y.InChart s := (isOpen_inChart ht s).mem_nhds h

theorem continuousAt_value {x : ComplexPoint ι K t} (h : f ∈ x.ring) :
    ContinuousAt (fun y : ComplexPoint ι K t => y f) x := tendsto_nhds.2 fun O hO hx =>
  _root_.mem_nhds_iff.2 ⟨{y | f ∈ y.ring ∧ y f ∈ O}, fun _ => And.right,
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, O, hO, rfl⟩, h, hx⟩

theorem InChart.tendsto (ht : IsLinearSystem K t) {x : ComplexPoint ι K t} (h : x.InChart s) {α : Type*}
    {l : Filter α} {y : α → ComplexPoint ι K t} (hy : ∀ᶠ i in l, (y i).InChart s)
    (e : ∀ f ∈ chart K t s, Tendsto (fun i => y i f) l (𝓝 (x f))) : Tendsto y l (𝓝 x) := by
  refine TopologicalSpace.tendsto_nhds_generateFrom_iff.2 ?_
  rintro _ ⟨f, O, hO, rfl⟩ ⟨hf, hx⟩
  obtain ⟨b, hb, hb₀, hbf⟩ := (h.mem_ring_iff ht).1 hf
  rw [x.value_eq_div hb₀ (h.2 hbf)] at hx
  filter_upwards [hy, (e b hb).eventually_ne hb₀, (e _ hbf).div (e b hb) hb₀ (hO.mem_nhds hx)] with i h₁ h₂ h₃
  exact ⟨(y i).mem_of_mul_mem h₂ (h₁.2 hbf), by rwa [(y i).value_eq_div h₂ (h₁.2 hbf)]⟩

theorem exists_inChart_le_one (ht : IsLinearSystem K t) (x : ComplexPoint ι K t) :
    ∃ s ∈ t, x.InChart s ∧ ∀ s' ∈ t, ‖x (s' / s)‖ ≤ 1 := by
  obtain ⟨s₀, h₀⟩ := x.exists_inChart
  obtain ⟨s, hs, hmax⟩ := t.exists_max_image (fun s => ‖x (s / s₀)‖) ht.finite ht.nonempty
  have hne : x (s / s₀) ≠ 0 := fun e => by simpa [e, ht.ne_zero h₀.1, not_le.2 one_pos] using hmax s₀ h₀.1
  refine ⟨s, hs, (h₀.inChart_iff ht).2 ⟨hs, hne⟩, fun s' hs' => ?_⟩
  have e : s / s₀ * (s' / s) = s' / s₀ := div_mul_div_cancel₀' (ht.ne_zero hs) _ _
  rw [x.value_eq_div hne (e ▸ h₀.div_mem ht hs'), e, norm_div]
  exact div_le_one_of_le₀ (hmax s' hs') (norm_nonneg _)

theorem compactSpace (ht : IsLinearSystem K t) : CompactSpace (ComplexPoint ι K t) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun l _ => ?_⟩
  obtain ⟨s, hs, hl⟩ := (l.eventually_exists_mem_iff ht.finite).1 (.of_forall (exists_inChart_le_one ht))
  have : Nonempty (chart K t s →+* ℂ) := hl.exists.elim fun x h => ⟨x.evalOn h.1.2⟩
  have (x : ComplexPoint ι K t) (h : x.InChart s) : ∃ φ : chart K t s →+* ℂ, ∀ f, φ f = x f :=
    ⟨x.evalOn h.2, fun _ => rfl⟩
  choose! Ψ hΨ using this
  have hc (c : Qbar) : Tendsto (Ψ · (algebraMap Qbar _ c)) l (𝓝 (ι c)) :=
    tendsto_nhds_of_eventually_eq (hl.mono fun x h => (hΨ x h.1 _).trans (x.value_algebraMap c))
  have hb (f : F) (hf) : ⟨f, adjoin_le_chart ht hs hf⟩ ∈ GaloisPoints.bounded l Ψ := by
    induction hf using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨s', hs', rfl⟩ := h
      exact Asymptotics.IsBigO.of_bound 1 (hl.mono fun x h => by simpa [hΨ x h.1] using h.2 s' hs')
    | algebraMap c => exact (hc c).isBigO_one ℝ
    | add _ _ _ _ h h' => exact add_mem h h'
    | mul _ _ _ _ h h' => exact mul_mem h h'
  obtain ⟨φ, hφ⟩ := GaloisPoints.exists_tendsto (l := l) (Ψ := Ψ) fun f => by
    obtain ⟨P, hP, e⟩ := isIntegral_inclusion (adjoin_le_chart ht hs) (fun f hf => (mem_chart.1 hf).2) f
    exact GaloisPoints.mem_bounded_of_monic (hP.map _) ((Polynomial.eval_map _ _).trans e) fun n => by
      rw [Polynomial.coeff_map]; exact hb _ (P.coeff n).2
  obtain ⟨x, ⟨hx, e⟩, -⟩ := existsUnique_of_hom ht hs φ fun c => tendsto_nhds_unique (hφ _) (hc c)
  refine ⟨x, trivial, hx.tendsto ht (y := id) (hl.mono fun _ => And.left) fun f hf => ?_⟩
  rw [e ⟨f, hf⟩]
  exact (hφ _).congr' (hl.mono fun x h => hΨ x h.1 _)

theorem t2Space (ht : IsLinearSystem K t) : T2Space (ComplexPoint ι K t) := by
  refine t2_iff_ultrafilter.2 fun {x y} l hx hy => ?_
  obtain ⟨s, h⟩ := x.exists_inChart
  obtain ⟨s', h'⟩ := y.exists_inChart
  have e : x (s' / s) * y (s / s') = 1 := by
    refine tendsto_nhds_unique (((continuousAt_value (h.div_mem ht h'.1)).mono_left hx).mul
      ((continuousAt_value (h'.div_mem ht h.1)).mono_left hy)) (tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [(h.eventually ht).filter_mono hx, (h'.eventually ht).filter_mono hy] with z h h'
    simp [← z.value_mul _ (h.div_mem ht h'.1) _ (h'.div_mem ht h.1), ht.ne_zero h.1, ht.ne_zero h'.1]
  replace h := (h.inChart_iff ht).2 ⟨h'.1, left_ne_zero_of_mul_eq_one e⟩
  exact h.eq ht h' fun f hf => tendsto_nhds_unique ((continuousAt_value (h.2 hf)).mono_left hx)
    ((continuousAt_value (h'.2 hf)).mono_left hy)

theorem existsUnique_liesOver (ht : IsLinearSystem K t) (ht' : IsLinearSystem K' t')
    (h : ∀ z : Point F, z.stalk K t ⊆ z.stalk K' t') (x : ComplexPoint ι K' t') :
    ∃! y : ComplexPoint ι K t, x.LiesOver y := by
  obtain ⟨z, hz, -⟩ := x.exists_point ht' ∅ (by simp)
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  have hx : chart K t s ≤ x.ring := fun f hf => (hz f (h z (hs.mem_stalk hf))).1
  obtain ⟨y, ⟨hy, e⟩, -⟩ := existsUnique_of_hom ht hs.1 (x.evalOn hx) x.value_algebraMap
  exact existsUnique_of_exists_of_unique ⟨y, hy.liesOver ht hx fun f hf => (e ⟨f, hf⟩).symm⟩
    fun _ _ => LiesOver.unique ht

theorem continuous_of_liesOver (ht : IsLinearSystem K t) {π : ComplexPoint ι K' t' → ComplexPoint ι K t}
    (h : ∀ x, LiesOver x (π x)) : Continuous π := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨s, hs⟩ := (π x).exists_inChart
  have hy : ∀ᶠ y in 𝓝 x, (π y).InChart s := (ht.finite.eventually_all.2 fun _ hs' =>
    (isOpen_mem_ring _).mem_nhds (h x _ (hs.div_mem ht hs')).1).mono fun y hy => ((h y).inChart_iff ht).2 ⟨hs.1, hy⟩
  exact hs.tendsto ht hy fun f hf =>
    (continuousAt_value (h x f (hs.2 hf)).1).congr (hy.mono fun y hy => (h y f (hy.2 hf)).2)

theorem exists_liesOver (ht : IsLinearSystem K t) (h : K ≤ K') (y : ComplexPoint ι K t) :
    ∃ x : ComplexPoint ι K' t, x.LiesOver y := by
  obtain ⟨s, hs⟩ := y.exists_inChart
  obtain ⟨φ, hφ⟩ := GaloisPoints.exists_extension
    (isIntegral_inclusion (chart_mono h) fun f => isIntegral_of_mem_chart ht hs.1)
    (Subalgebra.inclusion_injective (chart_mono h)) (y.evalOn hs.2)
  obtain ⟨x, ⟨hx, e⟩, -⟩ := existsUnique_of_hom (ht.mono h) hs.1 φ fun c =>
    (hφ (algebraMap _ _ c)).trans (y.value_algebraMap c)
  exact ⟨x, hs.liesOver ht ((chart_mono h).trans hx.2) fun f hf => (e ⟨f, chart_mono h hf⟩).trans (hφ ⟨f, hf⟩)⟩

theorem finite_liesOver_self (ht : IsLinearSystem K t) (hK : K ≤ K') (hfg : K'.FG) (y : ComplexPoint ι K t) :
    {x : ComplexPoint ι K' t | x.LiesOver y}.Finite := by
  obtain ⟨s, hs⟩ := y.exists_inChart
  have hc {x : ComplexPoint ι K' t} (h : x.LiesOver y) := (h.inChart_congr ht hK).2 hs
  obtain ⟨S, hS⟩ := chart_fg (ht.mono hK) hs.1 hfg
  choose P hP e using fun f : S => isIntegral_inclusion (chart_mono hK)
    (fun f => isIntegral_of_mem_chart ht hs.1) ⟨f, hS.le (Algebra.subset_adjoin f.2)⟩
  refine .of_injOn (f := fun x (f : S) => x f) (fun x hx => ?_) (fun x hx x' hx' e => ?_)
    (Set.Finite.pi' fun f => Polynomial.finite_setOf_isRoot ((hP f).map (y.evalOn hs.2)).ne_zero)
  · have : y.evalOn hs.2 = (x.evalOn (hc hx).2).comp (Subalgebra.inclusion (chart_mono hK)).toRingHom :=
      RingHom.ext fun f => (hx f (hs.2 f.2)).2.symm
    intro f
    have e := congrArg (x.evalOn (hc hx).2) (e f)
    rwa [Polynomial.hom_eval₂, ← this, map_zero, ← Polynomial.eval_map] at e
  · refine (hc hx).eq (ht.mono hK) (hc hx') fun f hf => ?_
    have h := hS.trans_le (hc hx).2
    have h' := hS.trans_le (hc hx').2
    rw [← hS] at hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf => exact congrFun e ⟨f, hf⟩
    | algebraMap c => rw [value_algebraMap, value_algebraMap]
    | add a b ha hb e e' => rw [x.value_add _ (h ha) _ (h hb), x'.value_add _ (h' ha) _ (h' hb), e, e']
    | mul a b ha hb e e' => rw [x.value_mul _ (h ha) _ (h hb), x'.value_mul _ (h' ha) _ (h' hb), e, e']

theorem finite_liesOver (ht : IsLinearSystem K t) (ht' : IsLinearSystem K' t') (hK : K ≤ K') (hfg : K'.FG)
    (h : ∀ z : Point F, z.stalk K' t' = z.stalk K' t) (y : ComplexPoint ι K t) :
    {x : ComplexPoint ι K' t' | x.LiesOver y}.Finite := by
  choose π hπ using fun x : ComplexPoint ι K' t => (existsUnique_liesOver ht' (ht.mono hK) (h · |>.le) x).exists
  refine ((finite_liesOver_self ht hK hfg y).image π).subset fun x hx => ?_
  obtain ⟨z, hz, -⟩ := existsUnique_liesOver (ht.mono hK) ht' (h · |>.ge) x
  obtain rfl := (hz.trans (hπ z)).unique ht' (.refl x)
  exact ⟨z, (hπ z).trans hx, rfl⟩

end ComplexPoint
end MainClauses.AnabelianReciprocity.Forms.Hecke
