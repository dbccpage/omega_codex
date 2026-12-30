import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Boundary.Derivatives
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Boundary.Radical

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary
open Filter
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {X K : IntermediateField Qbar F} {t : Set F} {s f g : F}
  {z : Point F} {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}

variable (v) in
def IsBoundedModulo (x : Fin d → F) (M : Set F) (h : F) : Prop :=
  ∃ σ ∈ integers v (algebraMap F (AlgebraicClosure F) ∘ x), ∃ (n : ℕ) (m : Fin n → F)
    (q : Fin n → AlgebraicClosure F), (∀ k, m k ∈ M) ∧ (∀ k, q k ∈ regular (algebraMap F _ ∘ x)) ∧
      algebraMap F _ h = σ + ∑ k, m k • q k

theorem isBoundedModulo_of_pow_mem (C : Coordinates F d) (hv : IsAbove v ℓ) {S : Subalgebra Qbar F}
    (hS : S ≤ regular C.x) {𝔪 : Ideal S} {m e : ℕ} {ξ : Fin m → S} (hξ : ∀ i, ξ i ∈ 𝔪)
    (h₁ : 𝔪 ≤ saturation 𝔪 (.span (Set.range ξ)))
    (h₂ : ∀ g ∈ 𝔪, ∀ k : ℕ, ∃ σ : S, σ.1 ∈ integers v C.x ∧ g - (ℓ : S) ^ k * σ ∈ 𝔪 ^ 2) {h : regular C.x}
    (hh : h ^ e ∈ 𝔪.map (Subalgebra.inclusion hS)) : IsBoundedModulo v C.x (Subtype.val '' (𝔪 : Set S)) h := by
  obtain ⟨C', hC', -⟩ := exists_coordinates_extend C (AlgebraicClosure F)
  let j := IsScalarTower.toAlgHom Qbar F (AlgebraicClosure F)
  have hj : ∀ i, C'.x i = j (C.x i) := congrFun hC'
  have hreg : ∀ f ∈ regular C.x, j f ∈ regular C'.x := fun f hf =>
    mem_regular.2 fun z hz => mem_regular.1 hf (z.comap j) fun i => by simpa [hj] using hz i
  have hint : ∀ f ∈ integers v C.x, j f ∈ integers v C'.x := fun f hf => by
    rw [mem_integers_iff_points _ hv] at hf ⊢
    exact ⟨hreg f hf.1, fun z hz => by simpa using hf.2 (z.comap j) fun i => by simpa [hj] using hz i⟩
  let φ : regular C.x →ₐ[Qbar] regular C'.x := (j.comp (regular C.x).val).codRestrict _ fun f => hreg f f.2
  let ψ := φ.comp (Subalgebra.inclusion hS)
  let _ : Algebra (integers v C'.x) (regular C'.x) :=
    ((integers v C'.x).subtype.codRestrict (regular C'.x) fun f => mem_regular_of_mem_integers f.2).toAlgebra
  have : IsLocalization.Away (ℓ : integers v C'.x) (regular C'.x) := by
    refine .mk _ ?_ (fun g => ?_) fun a b hab => ⟨0, by
      rw [show a = b from Subtype.ext (congrArg (fun g : regular C'.x => g.1) hab)]⟩
    · simpa using (Nat.cast_ne_zero.2 hv.prime.ne_zero : (ℓ : Qbar) ≠ 0).isUnit.map (algebraMap Qbar (regular C'.x))
    · obtain ⟨k, hk⟩ := (eventually_smul_mem hv g.2).exists
      refine ⟨k, ⟨_, hk⟩, Subtype.ext ?_⟩
      change _ = (ℓ : Qbar) ^ k • g.1
      simp [Algebra.smul_def, mul_comm]
  obtain ⟨σ, hσ⟩ := mem_adicClosure_of_pow_mem (B := integers v C'.x) (𝔪 := 𝔪.map ψ) (g := φ h) hv.prime
    e.succ_ne_zero (ξ := ψ ∘ ξ) (fun i => Ideal.mem_map_of_mem _ (hξ i))
    (Ideal.map_le_iff_le_comap.2 fun g hg => by
      obtain ⟨b, hb, hbg⟩ := h₁ hg
      refine ⟨ψ b, by simpa using Ideal.mem_map_of_mem ψ hb, ?_⟩
      rw [Set.range_comp, ← Ideal.map_span, ← map_mul]
      exact Ideal.mem_map_of_mem _ hbg)
    (Ideal.map_le_iff_le_comap.2 fun g hg k => by
      obtain ⟨σ, hσ, hm⟩ := h₂ g hg k
      have := Ideal.mem_map_of_mem ψ hm
      rw [Ideal.map_pow, map_sub, map_mul, map_pow, map_natCast] at this
      exact ⟨⟨_, hint _ hσ⟩, this⟩)
    (by
      rw [pow_succ, ← map_pow, ← Ideal.map_mapₐ]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hh)) 0
  obtain ⟨n, q, g, e⟩ := Submodule.mem_span_set'.1 hσ
  choose m hm hg using fun k => (g k).2
  refine ⟨σ, hC' ▸ σ.2, n, fun k => m k, fun k => q k, fun k => ⟨_, hm k, rfl⟩, fun k => hC' ▸ (q k).2, ?_⟩
  rw [pow_zero, one_mul, eq_sub_iff_add_eq'] at e
  refine (congrArg Subtype.val e).symm.trans ?_
  simp only [← hg, smul_eq_mul]
  push_cast
  exact congrArg _ (Finset.sum_congr rfl fun k _ => (mul_comm _ _).trans (Algebra.smul_def (m k).1 _).symm)

theorem exists_expansion (ht : IsLinearSystem K t) (hs : z.InChart t s) {C : Coordinates F d}
    (hC : C.IsEtaleAt K t z) : ∃ ξ : Fin d → chart K t s, (∀ i, z (ξ i) = 0) ∧ ∀ g : chart K t s, z g = 0 →
      ∃ (b : chart K t s) (a : Fin d → chart K t s), z b = 1 ∧ b * g = ∑ i, a i * ξ i ∧
        ∀ i, z (a i) = z (C.D i g) := by
  have hr : ∀ {f}, f ∈ z.stalk K t → f ∈ z.ring := Point.mem_ring_of_mem_stalk
  have hden : ∀ y : Fin d → F, (∀ i, y i ∈ z.stalk K t) →
      ∃ b ∈ chart K t s, z b = 1 ∧ ∀ i, b * y i ∈ chart K t s ∧ z (b * y i) = z (y i) := fun y hy => by
    obtain ⟨b, hb, hzb, h⟩ := hs.exists_denominator ht (Set.finite_range y) (Set.range_subset_iff.2 hy)
    refine ⟨(z b)⁻¹ • b, Subalgebra.smul_mem _ hb _, by simp [hzb], fun i => ?_⟩
    rw [smul_mul_assoc]
    exact ⟨Subalgebra.smul_mem _ (h _ ⟨i, rfl⟩) _, by simp [z.value_mul (hs.chart_le hb) (hr (hy i)), hzb]⟩
  have hy : ∀ i, C.x i - algebraMap Qbar F (z (C.x i)) ∈ z.stalk K t := fun i =>
    (z.localRing ht).sub_mem (hC.x_mem i) (algebraMap_mem _ _)
  have hy₀ : ∀ i, z (C.x i - algebraMap Qbar F (z (C.x i))) = 0 := fun i => by
    simp [z.value_sub (hr (hC.x_mem i)) (z.algebraMap_mem _)]
  obtain ⟨b₀, hb₀, hzb₀, h₀⟩ := hden _ hy
  refine ⟨fun i => ⟨_, (h₀ i).1⟩, fun i => (h₀ i).2.trans (hy₀ i), fun g hg => ?_⟩
  obtain ⟨a, ha, e⟩ := hC.exists_eq_sum ht (hs.mem_stalk g.2) hg
  obtain ⟨b, hb, hzb, h⟩ := hden a ha
  refine ⟨⟨_, mul_mem hb hb₀⟩, fun i => ⟨_, (h i).1⟩, ?_, Subtype.ext ?_, fun i => (h i).2.trans ?_⟩
  · rw [z.value_mul (hs.chart_le hb) (hs.chart_le hb₀), hzb, hzb₀, mul_one]
  · push_cast
    rw [e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have hm := fun j (_ : j ∈ Finset.univ) => mul_mem (hr (hy j)) (hr (hC.D_mem i _ (ha j)))
    rw [show C.D i g = a i + ∑ j, (C.x j - algebraMap Qbar F (z (C.x j))) * C.D i (a j) by
      simp [e, C.D_x, Finset.sum_add_distrib], z.value_add (hr (ha i)) (sum_mem hm), z.value_sum _ hm]
    simp [fun j => z.value_mul (hr (hy j)) (hr (hC.D_mem i _ (ha j))), hy₀]

variable {p : ℕ} [Fact p.Prime] (A : PeriodMap p F)

def equations (a : Point F) (s : F) : Set F := {m | m ∈ chart A.tower A.t s ∧ a m = 0}

theorem isBoundedModulo_of_nilpotent (hU : Siegel.Uniqueness p (Fin A.genus)) (hL : A.LargeDerivatives)
    (C : Coordinates F d) (hx : IsProjection A.t s C.x) (hv : IsAbove v p) {a : Point F} (hs : a.InChart A.t s)
    (ha : ∀ i, C.x i ∈ equations A a s) {h : regular C.x} {e : ℕ}
    (hh : h ^ e ∈ Ideal.span {g : regular C.x | g.1 ∈ Set.range C.x}) :
    IsBoundedModulo v C.x (equations A a s) h := by
  have ht := A.isLinearSystem.mono A.le_tower
  have hp : (1 : ℝ) < p := mod_cast hv.prime.one_lt
  have polarization_condition : InPolydisc v C.x 1 a := fun i => ⟨hs.chart_le (ha i).1, by simp [(ha i).2]⟩
  obtain ⟨C', β, -, -, hβ, -, het, ι, _, κ, c, hc, hy⟩ :=
    exists_large_derivatives A hU (fun _ _ _ => rfl) hL A.isLinearSystem C hx hv hs
  have hC' := isEtaleAt_tower A hU (fun _ _ _ => rfl) (het a hs hβ)
  obtain ⟨ξ, hξ, hexp⟩ := exists_expansion ht hs hC'
  let ev := a.eval (chart A.tower A.t s) hs.chart_le
  have hone : ∀ b : chart A.tower A.t s, a b = 1 → b - 1 ∈ RingHom.ker ev := fun b hb => by
    rw [RingHom.mem_ker, map_sub, map_one]; exact sub_eq_zero.2 hb
  have hD : ∀ i (g : chart A.tower A.t s), C'.D i g ∈ a.ring := fun i g =>
    Point.mem_ring_of_mem_stalk (hC'.D_mem i _ (hs.mem_stalk g.2))
  let T : Fin d → chart A.tower A.t s →ₗ[Qbar] Qbar := fun i =>
    { toFun := fun g => a (C'.D i g)
      map_add' := fun g g' => by simpa using a.value_add (hD i g) (hD i g')
      map_smul' := fun c g => by simp }
  rw [show equations A a s = Subtype.val '' (RingHom.ker ev : Set (chart A.tower A.t s)) from
    Set.ext fun m => ⟨fun hm => ⟨⟨m, hm.1⟩, hm.2, rfl⟩, fun ⟨g, hg, e⟩ => e ▸ ⟨g.2, hg⟩⟩]
  refine isBoundedModulo_of_pow_mem C hv hx.chart_le (ξ := ξ) hξ (fun g hg => ?_) (fun g hg k => ?_)
    (e := e) ((Ideal.span_le (s := {g : regular C.x | g.1 ∈ Set.range C.x})).2
      (by rintro g ⟨i, hi⟩; exact Ideal.subset_span ⟨⟨_, (ha i).1⟩, (ha i).2, Subtype.ext hi⟩) hh)
  · obtain ⟨b, q, hb, e, -⟩ := hexp g hg
    exact ⟨b, hone b hb, Ideal.mem_span_range_iff_exists_fun.2 ⟨q, e.symm⟩⟩
  have hpos := v.pos hβ
  let τ : Fin d → Qbar := fun i => T i g / p ^ k
  obtain ⟨n, hn⟩ := (eventually_all.2 fun i => (((tendsto_pow_atTop_atTop_of_one_lt hp).const_mul_atTop
    hc).atTop_mul_const (pow_pos hpos κ)).eventually_ge_atTop (v (τ i))).exists
  obtain ⟨y, hy, hM⟩ := hy n
  obtain ⟨I, M, hM, hle⟩ := hM a polarization_condition hβ
  let y' : Fin d → chart A.tower A.t s := fun l =>
    ⟨y (I l), hx.mem_chart.2 ⟨A.level_le_tower n (hy _).1, mem_regular_of_mem_integers (hy _).2⟩⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑ l, Matrix.vecMul τ M l • (y' l - ev (y' l) • 1) := ⟨_, rfl⟩
  refine ⟨σ, ?_, ?_⟩
  · rw [hσ]
    push_cast
    refine sum_mem fun l _ => smul_mem_integers ?_
      (sub_mem (hy _).2 (smul_mem_integers (((mem_integers_iff_points C hv).1 (hy _).2).2 a polarization_condition) (one_mem _)))
    change v (∑ i, τ i * M i l) ≤ 1
    refine abv_sum_le hv.isNonarchimedean zero_le_one fun i _ => ?_
    rw [map_mul]
    exact (mul_le_mul (hn i) (hle i l) (v.nonneg _) (by positivity)).trans mul_inv_le_one
  have hT : ∀ i, T i σ = τ i := fun i => by
    have h₁ : T i 1 = 0 := by simp [T]
    conv_rhs => rw [← Matrix.vecMul_one τ, ← hM, ← Matrix.vecMul_vecMul]
    simp only [hσ, map_sum, map_smul, map_sub, h₁, smul_zero, sub_zero]
    rfl
  rw [show (p : chart A.tower A.t s) ^ k * σ = (p : Qbar) ^ k • σ by rw [Algebra.smul_def, map_pow, map_natCast]]
  have h₀ : g - (p : Qbar) ^ k • σ ∈ RingHom.ker ev := sub_mem hg (by simp [hσ])
  obtain ⟨b, q, hb, e, hq⟩ := hexp _ h₀
  rw [show g - (p : Qbar) ^ k • σ = ∑ i, q i * ξ i - (b - 1) * (g - (p : Qbar) ^ k • σ) by rw [← e]; ring, sq]
  refine sub_mem (sum_mem fun i _ => Ideal.mul_mem_mul ((hq i).trans ?_) (hξ i)) (Ideal.mul_mem_mul (hone b hb) h₀)
  change T i (g - (p : Qbar) ^ k • σ) = 0
  rw [map_sub, map_smul, hT, smul_eq_mul, mul_div_cancel₀ _ (by simp [hv.prime.ne_zero]), sub_self]

theorem exists_mul_nilpotent {x : Fin d → F} (hx : IsProjection t s x) (hs : z.InChart t s)
    (hf : f ∈ chart K t s) (h₀ : z f = 0) : ∃ b ∈ chart K t s, z b ≠ 0 ∧ ∃ (h : regular x) (e : ℕ),
      h.1 = b * f ∧ h ^ e ∈ Ideal.span {g : regular x | g.1 ∈ Set.range x} := by
  set I := Ideal.span {g : regular x | g.1 ∈ Set.range x}
  let x' : Fin d → regular x := fun i => ⟨x i, mem_regular.2 fun _ h => h i⟩
  let f' : regular x := ⟨f, hx.chart_le hf⟩
  have hle : Algebra.adjoin Qbar (Set.range x) ≤ regular x :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun i => (x' i).2)
  have hsc : ∀ g : Algebra.adjoin Qbar (Set.range x),
      Ideal.Quotient.mkₐ Qbar I (Subalgebra.inclusion hle g) ∈ (⊥ : Subalgebra Qbar _) := fun ⟨g, hg⟩ => by
    induction hg using Algebra.adjoin_induction with
    | mem g hg =>
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by exact hg))]
      exact zero_mem _
    | algebraMap c => exact algebraMap_mem _ c
    | add _ _ _ _ h h' => exact add_mem h h'
    | mul _ _ _ _ h h' => exact mul_mem h h'
  obtain ⟨P, hP, hPf⟩ : IsIntegral (Algebra.adjoin Qbar (Set.range x)) f := f'.2
  let φ := (Ideal.Quotient.mk I).comp (Subalgebra.inclusion hle).toRingHom
  obtain ⟨Q, hQ, -, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap Qbar _)
    ((Polynomial.lifts_iff_coeff_lifts (P.map φ)).2 fun n => by
      rw [Polynomial.coeff_map]; exact Algebra.mem_bot.1 (hsc _)) (hP.map φ)
  have hI : Polynomial.aeval f' Q ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk Qbar, ← Polynomial.aeval_algHom_apply,
      ← Polynomial.eval_map_algebraMap, hQ, Polynomial.eval_map, Ideal.Quotient.mkₐ_eq_mk, ← Polynomial.hom_eval₂,
      show P.eval₂ (Subalgebra.inclusion hle).toRingHom f' = 0 from
        Subtype.ext ((Polynomial.hom_eval₂ _ _ (regular x).val.toRingHom _).trans hPf), map_zero]
  obtain ⟨R, hR, hdvd⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hmon.ne_zero 0
  generalize Q.rootMultiplicity 0 = e at hR
  refine ⟨_, (Polynomial.aeval (⟨f, hf⟩ : chart K t s) R).2, ?_, Polynomial.aeval f' R * f', e + 1, by simp [f'],
    Ideal.mem_of_dvd _ ⟨Polynomial.aeval f' R ^ e * f', by simp [hR]; ring⟩ hI⟩
  rw [← z.eval_apply _ hs.chart_le, ← Polynomial.aeval_algHom_apply, z.eval_apply, h₀]
  exact mt Polynomial.dvd_iff_isRoot.2 hdvd

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary
