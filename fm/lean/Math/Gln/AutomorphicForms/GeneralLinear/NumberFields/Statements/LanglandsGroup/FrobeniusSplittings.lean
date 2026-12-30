import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.ShapeStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Composition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ModelOverRationals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Topology RamanujanSelberg Matrix Function
open GeneralLinearForms.Local (PlaceOf CompletionLanglandsSubgroup)
open Multiplicative (ofAdd)

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Shape
variable {L : Langlands} {K : Type} [Field K] [NumberField K] {ε : K →+* Qbar}

abbrev mv (L : Langlands) (x : L.Z) (ε : K →+* Qbar) : K →+* Qbar := (L.gal x : Qbar →+* Qbar).comp ε

theorem mem_sub {z : L.Z} : z ∈ L.sub ε ↔ ∀ a, L.gal z (ε a) = ε a := by
  simp [Langlands.sub, Subgroup.mem_iInf]
theorem mem_mv {x u : L.Z} : x * u * x⁻¹ ∈ L.sub (mv L x ε) ↔ u ∈ L.sub ε := by
  simp [mem_sub]
theorem fin_mem {p : Nat.Primes} (g : WeilDeligne p) : L.fin p g ∈ L.sub ε ↔ g ∈ CompletionLanglandsSubgroup ((L.padic p).comp ε) := by
  refine mem_sub.trans (Iff.trans (forall_congr' fun a => ?_) Subgroup.mem_iInf.symm)
  rw [← (L.padic p).injective.eq_iff, L.gal_fin]; rfl
theorem open_sub (L : Langlands) (ε : K →+* Qbar) : IsOpen (L.sub ε : Set L.Z) := by
  let b := Module.finBasis ℚ K
  have : (L.sub ε : Set L.Z) = ⋂ i, L.gal ⁻¹' (MulAction.stabilizer (Qbar ≃ₐ[ℚ] Qbar) (ε (b i))) := Set.ext fun z => by
    rw [Set.mem_iInter]
    refine mem_sub.trans ⟨fun h i => h _, fun h a => ?_⟩
    exact LinearMap.congr_fun (b.ext (f₁ := (mv L z ε).toRatAlgHom.toLinearMap) (f₂ := ε.toRatAlgHom.toLinearMap) h) a
  rw [this]
  exact isOpen_iInter_of_finite fun i => (stabilizer_isOpen_of_isIntegral (K := ℚ) _).preimage L.gal.continuous
theorem comp_bij {A : Type} [Field A] [CharZero A] [IsAlgClosed A] (c : Qbar →+* A) : Bijective (c.comp : (K →+* Qbar) → K →+* A) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ h => RingHom.ext fun a => c.injective (RingHom.congr_fun h a), by rw [Embeddings.card, Embeddings.card]⟩
theorem reach (L : Langlands) (ε η : K →+* Qbar) : ∃ x, mv L x ε = η := by
  obtain ⟨s, h⟩ := GeneralLinearForms.Langlands.exists_conj ε η
  obtain ⟨x, rfl⟩ := L.onto s
  exact ⟨x, RingHom.ext h⟩

theorem frobenius [Footing] (L : Langlands) (ε : K →+* Qbar) (v : Pl K) : ∃ u, Frob L ε v u := by
  obtain ⟨W⟩ := GoodField₂.s_stage
  obtain ⟨p, t, h⟩ := (W.liftingCondition.named K).1 v
  obtain ⟨g, m, d⟩ := (((W.liftingCondition.named K).2 p t).2 v h).1.2
  obtain ⟨η, rfl⟩ := (comp_bij (L.padic p)).2 t
  obtain ⟨x, rfl⟩ := reach L ε η
  have m : L.fin p (g.1, 1) ∈ L.sub (mv L x ε) := (fin_mem _).2 m
  refine ⟨x⁻¹ * L.fin p (g.1, 1) * x, mem_mv (x := x) |>.1 (by simpa [mul_assoc] using m), p, _, x, g.1, h, (Places.hasDegree_iff h (g.1, 1) 1).2 (by simpa using d), by simp [mul_assoc]⟩

theorem degree_one [Footing] {p : ℕ} [Fact p.Prime] {w : Weil p} {x u : L.Z} (d : w.val.2.toAdd = 1) (e : L.fin p (w, 1) = x * u * x⁻¹) (m : u ∈ L.sub ε) :
    ∃ v, Frob L ε v u ∧ q v = p := by
  obtain ⟨W⟩ := GoodField₂.s_stage
  obtain ⟨⟨v, h⟩, k⟩ := (W.liftingCondition.named K).2 ⟨p, Fact.out⟩ ((L.padic p).comp (mv L x ε))
  have := (k v h).1.1 (w, 1) ((fin_mem (p := ⟨p, Fact.out⟩) (w, 1)).1 (e ▸ mem_mv.2 m))
  have d' : QuaternionForms.WeilGroup.deg (p := p) w = 1 := d
  have k : HasDegree v (w, 1) 1 := (Places.hasDegree_iff h (w, 1) 1).2 (by
    have := Int.eq_one_of_dvd_one (Int.natCast_nonneg _) (d' ▸ this)
    rw [this]; exact d')
  refine ⟨v, ⟨m, p, _, x, w, h, k, e⟩, ?_⟩
  rw [HasDegree, d] at k
  simpa using k.symm

namespace Splitting
variable (s : Splitting L)
instance instSecondCountableTopologyG : SecondCountableTopology s.G := by
  let := TopologicalSpace.metrizableSpaceMetric s.G
  exact EMetric.secondCountable_of_sigmaCompact _
def real (t : ℝ) : L.Z := s.f.symm (ofAdd t, 1)
def pos (z : L.Z) : ℝ := (s.f z).1.toAdd
def snd : L.Z →ₜ* s.G := (ContinuousMonoidHom.snd _ _).comp (s.f : L.Z →ₜ* Multiplicative ℝ × s.G)
def inc : s.G →ₜ* L.Z := (s.f.symm : Multiplicative ℝ × s.G →ₜ* L.Z).comp (ContinuousMonoidHom.inr _ _)
theorem snd_apply (z) : s.snd z = (s.f z).2 := rfl
theorem f_real (t) : s.f (s.real t) = (ofAdd t, 1) := s.f.apply_symm_apply _
theorem f_inc (g) : s.f (s.inc g) = (1, g) := s.f.apply_symm_apply _
theorem snd_inc (g) : s.snd (s.inc g) = g := congrArg Prod.snd (s.f_inc g)
theorem snd_real (t) : s.snd (s.real t) = 1 := congrArg Prod.snd (s.f_real t)
theorem pos_real (t) : s.pos (s.real t) = t := by rw [pos, f_real]; rfl
theorem pos_inc (g) : s.pos (s.inc g) = 0 := by rw [pos, f_inc]; rfl
theorem pos_mul (a b) : s.pos (a * b) = s.pos a + s.pos b := by simp [pos]
theorem pos_conj (a b) : s.pos (a * b * a⁻¹) = s.pos b := by simp [pos]
theorem continuous_pos : Continuous s.pos := continuous_toAdd.comp (continuous_fst.comp s.f.continuous)
theorem real_mul_inc (z) : s.real (s.pos z) * s.inc (s.snd z) = z := s.f.injective (by rw [map_mul, f_real, f_inc]; ext <;> simp [pos, snd_apply])
theorem real_add (a b) : s.real (a + b) = s.real a * s.real b := s.f.injective (by simp [f_real])
theorem real_zero : s.real 0 = 1 := s.f.injective (by rw [f_real, map_one]; rfl)
theorem real_comm (t z) : s.real t * z = z * s.real t := s.f.injective (by rw [map_mul, map_mul, f_real]; ext <;> simp [add_comm])
theorem real_pow (t) (n : ℕ) : s.real t ^ n = s.real (n * t) := s.f.injective (by rw [map_pow, f_real, f_real]; ext <;> simp)
theorem continuous_real : Continuous s.real := s.f.symm.continuous.comp (continuous_ofAdd.prodMk continuous_const)
theorem real_mem {T : Subgroup L.Z} (o : IsOpen (T : Set L.Z)) (t : ℝ) : s.real t ∈ T := by
  have : IsClopen (s.real ⁻¹' (T : Set L.Z)) := IsClopen.preimage ⟨T.isClosed_of_isOpen o, o⟩ s.continuous_real
  exact Set.eq_univ_iff_forall.1 (this.eq_univ ⟨0, by simp [real_zero]⟩) t
theorem inc_mem {T : Subgroup L.Z} (o : IsOpen (T : Set L.Z)) {z} : s.inc (s.snd z) ∈ T ↔ z ∈ T := by
  rw [← T.mul_mem_cancel_left (s.real_mem o (s.pos z)), real_mul_inc]
theorem pos_frob {v u} (h : Frob L ε v u) : s.pos u = Real.log (q v) := by
  obtain ⟨-, p, _, x, w, -, d, e⟩ := h
  rw [← s.pos_conj x, ← e, pos, s.fin, ← pow_one (q v), ← d, Real.log_zpow]

theorem near [Footing] {T : Set (Pl K)} (c : T ∈ cofinite) {z : L.Z} (m : z ∈ L.sub ε) {U : Set L.Z} (n : U ∈ 𝓝 z) :
    ∀ᶠ t in atTop, ∃ v ∈ T, ∃ u, Frob L ε v u ∧ u * s.real (-t) ∈ U := by
  have k : Continuous fun y : ℝ × s.G => s.real y.1 * s.inc y.2 := (s.continuous_real.comp continuous_fst).mul (s.inc.continuous.comp continuous_snd)
  have := k.continuousAt (x := (s.pos z, s.snd z)) (by rw [s.real_mul_inc]; exact inter_mem n ((open_sub L ε).mem_nhds m) : U ∩ L.sub ε ∈ _)
  obtain ⟨A, a, B, b, h⟩ := mem_nhds_prod_iff.1 this
  obtain ⟨δ, d, a⟩ := Metric.mem_nhds_iff.1 a
  obtain ⟨O, b, o, i⟩ := mem_nhds_iff.1 b
  have sh := tendsto_atTop_add_const_right atTop (s.pos z) tendsto_id
  filter_upwards [sh.eventually (s.dense O δ o ⟨_, i⟩ d), (eventually_all_finite c).2 fun v _ => sh.eventually_ge_atTop (Real.log (q v) + δ)] with t ⟨p, _, w, y, dg, lt, mo⟩ far
  let u := s.inc y * L.fin p (w, 1) * (s.inc y)⁻¹
  have pu : s.pos u = Real.log p := by rw [pos_conj, pos, s.fin, dg]; simp
  have e : u * s.real (-t) = s.real (Real.log p - t) * s.inc (y * (s.f (L.fin p (w, 1))).2 * y⁻¹) := by
    rw [← s.real_mul_inc (u * _), pos_mul, pu, pos_real, map_mul, snd_real, mul_one, map_mul s.snd, map_mul s.snd, map_inv, snd_inc]; rfl
  have := h (a := (Real.log p - t, _)) ⟨a (by rw [Metric.mem_ball, Real.dist_eq, sub_sub]; exact lt), b mo⟩
  rw [Set.mem_preimage, ← e] at this
  obtain ⟨v, fr, qv⟩ := degree_one (ε := ε) (x := (s.inc y)⁻¹) (u := u) dg (by simp [u, mul_assoc]) (((L.sub ε).mul_mem_cancel_right (s.real_mem (open_sub L ε) _)).1 this.2)
  refine ⟨v, by_contra fun nv => ?_, u, fr, this.1⟩
  have := far v nv
  rw [qv] at this
  linarith [(abs_lt.1 lt).1]

include s in
theorem chebotarev [Footing] {d e : ℕ} (ρ : UnitaryRep (L.sub ε) d) (σ : UnitaryRep (L.sub ε) e)
    (h : ∀ᶠ v in cofinite, ∀ u : L.sub ε, Frob L ε v u → (ρ u).val.trace = (σ u).val.trace) (z) : (ρ z).val.trace = (σ z).val.trace := by
  by_contra ne
  let r (t : ℝ) : L.sub ε := ⟨s.real t, s.real_mem (open_sub L ε) t⟩
  have o : IsOpen {y : L.sub ε × ComplexUnitaryGroup₂ d × ComplexUnitaryGroup₂ e | (ρ y.1 * y.2.1).val.trace ≠ (σ y.1 * y.2.2).val.trace} :=
    isOpen_ne_fun (Continuous.matrix_trace (by fun_prop)) (Continuous.matrix_trace (by fun_prop))
  obtain ⟨A, a, B, b, k⟩ := mem_nhds_prod_iff.1 (o.mem_nhds (x := (z, 1)) (by simpa using ne))
  obtain ⟨U, u', a⟩ := (mem_nhds_subtype _ _ _).1 a
  obtain ⟨n, b, v, hv, u, fr, m⟩ := ((mapClusterPt_iff_frequently.1 (mapClusterPt_one_atTop_pow (ρ (r 1), σ (r 1))) B b).and_eventually
    (tendsto_natCast_atTop_atTop.eventually (s.near h z.2 u'))).exists
  have e : (⟨u, fr.1⟩ : L.sub ε) * r (-n) * r 1 ^ n = ⟨u, fr.1⟩ := Subtype.ext (by
    show u * s.real (-n) * s.real 1 ^ n = u
    rw [real_pow, mul_assoc, ← real_add]; simp [real_zero])
  refine k (a := ((⟨u, fr.1⟩ : L.sub ε) * r (-n), _)) ⟨a m, b⟩ ?_
  show (ρ _ * ρ (r 1) ^ n).val.trace = (σ _ * σ (r 1) ^ n).val.trace
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, e]
  exact hv _ fr
end Splitting

end GeneralLinearForms.MainStatements₂.Shape
