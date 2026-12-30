import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup.Taylor
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup.TateTraceFormula
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus
noncomputable section
open Matrix Filter Topology Set
open scoped ComplexOrder
namespace ArtinSoluble.Z.K.ResidueDiscFormalGroup
set_option linter.unusedSectionVars false
variable {J J' : Type} [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J'] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}
  {L L' : Submodule ℤ (J → ℂ)} {L₁ : Submodule ℤ (J' → ℂ)} {H : Matrix J J ℂ} {θ F G : (J → ℂ) → ℂ} {x y : J → ℂ} {δ : ℂ}
  [Gd ι L] [Gd ι L₁]

def pullHom (A : (J' → ℂ) →ₗ[ℂ] J → ℂ) (hA : ∀ l ∈ L₁, A l ∈ L) : stalk ι L →+* stalk ι L₁ :=
  ⟨⟨⟨fun f => ((reg f).pull A hA).el, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
@[simp] theorem coe_pullHom (A : (J' → ℂ) →ₗ[ℂ] J → ℂ) (hA : ∀ l ∈ L₁, A l ∈ L) (f : stalk ι L) : (pullHom A hA f).1 = fun z => f.1 (A z) := rfl

theorem ord_mul {f g : stalk ι L} {a b} (h : f ∈ ord ι L a) (k : g ∈ ord ι L b) : f * g ∈ ord ι L (a + b) := by
  rw [ord, ← Ideal.mem_quotient_iff_mem_sup] at *
  rw [pow_add, Ideal.map_mul, map_mul]; exact Ideal.mul_mem_mul h k
theorem ord_one {f : stalk ι L} (h : f.1 0 = 0) : f ∈ ord ι L 1 := Ideal.mem_sup_left (by rwa [pow_one])

theorem ord_frob (N : ℕ) {f g : stalk ι L} (z : f.1 0 = 0) (e : ∀ z, g.1 z = f.1 (p ^ N • z)) : g ∈ ord ι L (2 ^ N) := by
  induction N generalizing f g with
  | zero => exact ord_one (by simp [e, z])
  | succ N ih =>
    let P (m : ℕ) : stalk ι L →+* stalk ι L := pullHom (m • .id) fun _ h => nsmul_mem h m
    obtain ⟨a, b, m, k⟩ := exists_sq (f := P p f) (f' := algebraMap (complexPadicIntegers ι) _ p * f) (by simp [P, z])
      (Eq.trans (b := (p : ℂ) • dd f.1) (funext fun b => (differentialAtZero_comp_linearMap (reg f) (p • LinearMap.id (R := ℂ) (M := J → ℂ)) b).trans (by rw [LinearMap.smul_apply, dotProduct_smul]; simp)) (differentialAtZero_const_mul (δ := p) (reg f)).symm)
    rw [show g = P (p ^ N) (P p f) by ext z; rw [e, pow_succ', mul_smul]; rfl, k, map_add, map_sum, pow_succ, mul_two]
    simp only [map_mul]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem (algebraMap _ (stalk ι L)) (x := (p : complexPadicIntegers ι)) norm_p)))
      (sum_mem fun i _ => ord_mul (ih (m i).1 fun _ => rfl) (ih (m i).2 fun _ => rfl))

theorem agree (a b : stalk ι L₁ →+* stalk ι L) (z : ∀ f, (a f).1 0 = f.1 0 ∧ (b f).1 0 = f.1 0) {K}
    (h : ∀ f : stalk ι L₁, ∃ f' : stalk ι L₁, f.1 0 = f'.1 0 ∧ dd f.1 = dd f'.1 ∧ a f' - b f' ∈ ord ι L K) (f) : a f - b f ∈ ord ι L K := by
  induction K generalizing f with
  | zero => simp [ord]
  | succ K ih =>
    have le : ord ι L (K + 1) ≤ ord ι L K := sup_le_sup_right (Ideal.pow_le_pow_right K.le_succ) _
    specialize ih fun f => (h f).imp fun _ h => ⟨h.1, h.2.1, le h.2.2⟩
    obtain ⟨f', e, d, k⟩ := h f
    obtain ⟨g, t, m, rfl⟩ := exists_sq e d
    rw [map_add, map_add, add_sub_add_comm, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine add_mem k (sum_mem fun i _ => ?_)
    convert add_mem (ord_mul (ih (g i)) (ord_one ((z _).1.trans (m i).2))) (ord_mul (ih (t i)) (ord_one ((z _).2.trans (m i).1))) using 1
    simp only [map_mul]; ring

variable (E : (J' → ℂ) ≃ₗ[ℂ] (J → ℂ) × (J → ℂ)) (hE : ∀ z, z ∈ L₁ ↔ (E z).1 ∈ L ∧ (E z).2 ∈ L)
include hE
attribute [-simp] nsmul_eq_mul

theorem ord_of_small (N : ℕ) (f : stalk ι L) (sm : ∀ y ∈ conn ι L, ‖ι (f.1 y)‖ < (‖ι p‖ ^ Fintype.card J) ^ N) : f ∈ ord ι L (2 ^ N) := by
  have p0 : (p : ℂ) ^ N ≠ 0 := pow_ne_zero _ p_ne
  obtain ⟨A, hA, dA⟩ : ∃ A : Module.End ℂ (J → ℂ), (∀ z, A z = p ^ N • z) ∧ A.det = (p ^ N) ^ Fintype.card J :=
    ⟨((p ^ N : ℕ) : ℂ) • 1, Nat.cast_smul_eq_nsmul ℂ _, by simp⟩
  have ne : A.det ≠ 0 := dA ▸ pow_ne_zero _ p0
  obtain ⟨B, AB, BA⟩ := isUnit_iff_exists.1 (A.isUnit_iff_isUnit_det.2 ne.isUnit)
  have I : Iso L (L.comap (A.restrictScalars ℤ)) := ⟨fun l h => by simpa [hA] using nsmul_mem h _, p ^ N, mod_cast p0, by simp [hA]⟩
  obtain ⟨α, _, r, R⟩ := (I.parts ι).1.reps ι
  have tr := trace_le A ne I R
  have mem i : A (r i) ∈ L ∧ r i ∈ conn ι L := R.mem i
  have et {G} := I.etale (ι := ι) (G := G)
  have le := (I.parts ι).2.le
  generalize L.comap (A.restrictScalars ℤ) ⊓ conn ι L = M at *
  obtain ⟨M₁, hM⟩ : ∃ M₁ : Submodule ℤ (J' → ℂ), ∀ z, z ∈ M₁ ↔ (E z).1 ∈ L ∧ (E z).2 ∈ M := ⟨(L.prod M).comap (E.1.restrictScalars ℤ), fun _ => .rfl⟩
  let i₁ := E.symm.1 ∘ₗ .inl ℂ _ _
  let i₂ := E.symm.1 ∘ₗ .inr ℂ _ _
  let p₁ := LinearMap.fst ℂ _ _ ∘ₗ E.1
  let p₂ := LinearMap.snd ℂ _ _ ∘ₗ E.1
  have R₁ : Reps L₁ M₁ fun i => i₂ (r i) :=
    ⟨⟨fun z h => (hM z).2 (((hE z).1 h).imp_right (R.le ·)), R.ex.imp fun m k => ⟨k.1, fun z h => by
      rw [hE, map_nsmul]; exact ((hM z).1 h).imp (nsmul_mem · m) (k.2 _)⟩⟩, by simp [hM, i₂, R.mem], by simpa [hE, i₂] using R.inj,
      fun z h => by rw [hM] at h; simpa [hE, i₂, h] using R.surj _ h.2⟩
  have := R.gd ι
  have := R₁.gd ι
  obtain ⟨h, ah, h0, hz⟩ := exists_fitting (ι := ι) A I.le
  have m₂ : ∀ l ∈ L, i₂ l ∈ L₁ := by simp [hE, i₂]
  have m₁ : ∀ l ∈ L, i₁ l ∈ M₁ := by simp [hM, i₁]
  have Φ := R₁.at_tr (δ := A.det) (fun G a => tr _ fun i => (a i).comp i₂ m₂ (R.tor i)) fun i => conn_map i₂ m₂ (mem i).2 _
    ((ah.pull (p₂ - p₁) fun z h => sub_mem ((hE z).1 h).2 ((hE z).1 h).1).mul ((reg f).pull p₂ fun z h => ((hE z).1 h).2))
  have key := agree (pullHom (i₁ + i₂) fun l (h : l ∈ L) => (hM _).2 (by simp [i₁, i₂, h, R.le h])) (pullHom i₁ m₁) (by simp) (K := 2 ^ N) (fun F => by
    obtain ⟨g, ag, dg⟩ := et ((reg F).pull i₂ (by simp [hM, i₂]))
    replace ag := ag.sub_const_mem_stalk ag.le
    have a := (reg F).pull i₁ m₁
    have a₁ := a.pull p₁ fun z h => ((hM z).1 h).1
    have a₂ := ag.pull p₂ fun z h => le ((hM z).1 h).2
    refine ⟨(a₁.add a₂).el, by simp, funext fun b => ?_,
      ord_frob N (f := (ag.pull B fun l hl => show (A * B) l ∈ L by rwa [AB]).el) (by simp) fun z => ?_⟩
    · have d (i : (J → ℂ) →ₗ[ℂ] J' → ℂ) v : dd (fun z => F.1 (i z)) ⬝ᵥ v = dd F.1 ⬝ᵥ i v := by
        conv_rhs => rw [pi_eq_sum_univ' v]
        rw [dotProduct]; simp [differentialAtZero_comp_linearMap (reg F), dotProduct_sum, mul_comm]
      rw [coe_stalkElement, differentialAtZero_add a₁ a₂, Pi.add_apply, differentialAtZero_comp_linearMap a, differentialAtZero_comp_linearMap ag, differential_sub_const, dg, d, d, ← dotProduct_add]
      simp [i₁, i₂, p₁, p₂, ← E.symm.map_add]
    · simp [i₁, i₂, p₁, p₂, ← hA, show B (A z) = z from congrArg (· z) BA]) Φ.el
  have c i : ‖ι (A.det⁻¹ * f.1 (r i))‖ < 1 := by
    rw [map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_lt_one₀ (by simpa), dA, pow_right_comm]; simpa using sm _ (mem i).2
  have a i := (mem i |>.2 _ ah).zero.pull (L₁ := L) (-.id) fun _ h => L.neg_mem h
  convert add_mem key (sum_mem (t := .univ) fun i _ => Ideal.mul_mem_left _ (a i).el
    (Ideal.mem_sup_right (Ideal.mem_map_of_mem (algebraMap _ (stalk ι L)) (I := small ι) (x := ⟨_, (c i).le⟩) (c i)))) using 1
  ext z
  obtain ⟨o, ho, k⟩ := R.zero
  have : f.1 z = A.det⁻¹ * ∑ i, h (r i) * f.1 (z + r i) := by
    rw [Fintype.sum_eq_single o fun i n => by simp [hz _ (mem i).1 (k i n)], ah.1.eq (y := 0) (by simpa), h0, (reg f).1 z _ ho, inv_mul_cancel_left₀ ne]
  simpa [i₁, i₂, p₁, p₂, Finset.mul_sum, neg_add_eq_sub, mul_left_comm] using this

theorem small_of_disc (a : At ι L 0 G) {ρ : ℝ} (ρ1 : ρ < 1) (h : ∀ y ∈ conn ι L, ‖ι (G y)‖ ≤ ρ) : ∀ᶠ y in specialFibreZariskiNhds ι L 0, ‖ι (G y)‖ < 1 := by
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.2 ((map_ne_zero ι).2 (p_ne (p := p)))) (Fintype.card J)) ρ1
  refine small_of_ord (f := a.el) fun K => ?_
  obtain ⟨n, hn⟩ := exists_gt (2 * c * K + K)
  have : n * n < 2 ^ (n + n) := pow_add 2 n n ▸ Nat.mul_self_lt_mul_self n.lt_two_pow_self
  refine ord_of_pow (M := c * (n + n)) (by nlinarith) (by have := n.le_mul_self; omega) (ord_of_small E hE (n + n) _ fun y hy => ?_)
  rw [SubmonoidClass.coe_pow, Pi.pow_apply, map_pow, norm_pow, pow_mul]
  exact pow_lt_pow_left₀ ((pow_le_pow_left₀ (norm_nonneg _) (h y hy) c).trans_lt hc) (by positivity) (by omega)

theorem le_of_disc (c : Chart ι L) (hG : IsReg L c.gen G) (hx : x ∈ c.tube) {ρ : ℝ} (h : ∀ y ∈ conn ι L, ‖ι (G (x + y))‖ ≤ ρ) (z) (hz : z ∈ c.tube) :
    ‖ι (G z)‖ ≤ ρ := by
  by_contra! n
  obtain ⟨m, θ, hθ, e⟩ := (c.pol.isReg_iff c.int.1).1 hG
  obtain ⟨a, i, a0, ne⟩ := exists_scale (ι := ι) (θ := θ * c.θ) (c.pol.nsmul m.add_one_ne_zero) (succ_nsmul c.H m ▸ mul_mem_theta hθ c.int.1) hz.1
    (mul_ne_zero (fun k => n.not_ge (by simpa [e z (c.tube_subset_gen hz), k] using (norm_nonneg _).trans (h 0 (zero_mem _)))) (c.tube_subset_gen hz))
  have e z (hz : c.θ z ≠ 0) : a * G z = (a • (θ * c.θ)) z / (c.θ ^ (m + 1)) z := by simp [e z hz, pow_succ]; field_simp
  have fn : c.IsFn fun z => a * G z := ⟨_, _, i, e⟩
  have := small_of_disc E hE (at_ind fn hx).zero (ρ := ‖ι a‖ * ρ) ((mul_lt_mul_of_pos_left n (by simpa)).trans_le (by simpa using fn.norm_le hz))
    fun y hy => by simpa [c.tube_subset_gen (add_tube hx hy), a0, add_comm y] using h y hy
  have t : Tendsto (· + -x) (specialFibreZariskiNhds ι L x) (specialFibreZariskiNhds ι L 0) := le_generate_iff.2 <| by
    rintro _ ⟨F, k, rfl⟩
    exact (At.move (G := F) (y := -x) (by simpa) hx.1).ev.mono fun y k =>
      (At.move (G := fun z => F (z + -x)) (y := x) (by simpa) (add_mem_tors k.mem (neg_mem_tors hx.1))).of_eq (by simp)
  obtain ⟨b, hb, s⟩ := exists_chart_tube_subset_of_mem_zar hx.1 (t this)
  obtain ⟨y, y1, y2⟩ := (facts ι L).inter _ (b.mul c) ne ⟨x, by simp [hb, hx]⟩
  rw [Chart.tube_mul] at y2
  have : ‖ι (a * G y)‖ < 1 := by simpa [c.tube_subset_gen y2.2] using s y2.1
  rw [e y (c.tube_subset_gen y2.2), ← normalizedValue_div (H := (m + 1) • c.H), map_div₀, norm_div, y1.2, normalisedValue_pow] at this
  simp [y2.2.2] at this

end ArtinSoluble.Z.K.ResidueDiscFormalGroup
