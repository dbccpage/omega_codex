import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.ApproximationUltrapower
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Specialisation
open Filter Topology Polynomial

variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [IsAlgClosed κ]

namespace Constants
variable {R K : Type} [CommRing R] [NormedField K] {α : R →+* K} {β : ℕ → R →+* K} {u v : ℕ → K}
  {a : K}

theorem exists_nearest_root (e : κ →+* K) (a : K) (Q : κ[X]) {d : ℕ} (hd : Q.natDegree ≤ d) :
    ∃ c, ∀ ε : ℝ, 0 < ε → ‖Q.eval₂ e a‖ < ‖e (Q.coeff d)‖ * ε ^ d → Q.IsRoot c ∧ ‖a - e c‖ < ε := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ z ∈ Q.roots, c ∈ Q.roots ∧ ‖a - e c‖ ≤ ‖a - e z‖ := by
    by_cases h : Q.roots = 0
    · simp [h]
    obtain ⟨c, hc, hmin⟩ := Multiset.exists_min_image (fun z => ‖a - e z‖) h
    exact ⟨c, fun z hz => ⟨hc, hmin z hz⟩⟩
  refine ⟨c, fun ε hε h => ?_⟩
  obtain rfl := natDegree_eq_of_le_of_coeff_ne_zero hd fun h0 => h.not_ge (by simp [h0])
  suffices ∃ z ∈ Q.roots, ‖a - e z‖ < ε from
    let ⟨z, hz, h⟩ := this
    ⟨isRoot_of_mem_roots (hc z hz).1, (hc z hz).2.trans_lt h⟩
  contrapose! h
  have hQ := IsAlgClosed.splits Q
  conv_rhs => rw [hQ.eq_prod_roots, eval₂_mul, eval₂_C, norm_mul, eval₂_multiset_prod]
  refine mul_le_mul_of_nonneg_left
    (le_of_le_of_eq ?_ (map_multiset_prod (normHom : K →*₀ ℝ) _).symm) (norm_nonneg _)
  simpa [hQ.natDegree_eq_card_roots] using
    Multiset.prod_map_le_prod_map₀ (s := Q.roots) _ _ (fun _ _ => hε.le) h

theorem tendsto_eval₂ {l : Filter ℕ} (hβ : ∀ r, Tendsto (β · r) l (𝓝 (α r))) (hu : Tendsto u l (𝓝 a))
    (P : R[X]) : Tendsto (fun n => P.eval₂ (β n) (u n)) l (𝓝 (P.eval₂ α a)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa using hP.add hQ
  | monomial i r => simpa using (hβ r).mul (hu.pow i)

theorem eval₂_germ (P : R[X]) :
    P.eval₂ (germ.comp (RingHom.pi β)) (germ u) = germ fun n => P.eval₂ (β n) (u n) := by
  rw [← eval_map, ← Polynomial.map_map, eval_map_germ]
  simp only [Polynomial.map_map, eval_map]
  rfl

variable [IsDomain R]

variable (β) in
def algebraicSequences : Subring (ℕ → K) :=
  letI := (germ.comp (RingHom.pi β)).toAlgebra
  (Subalgebra.algebraicClosure R (Ultrapower K)).toSubring.comap germ

theorem mem_algebraicSequences : u ∈ algebraicSequences β ↔
    ∃ P : R[X], P ≠ 0 ∧ ∀ᶠ n in hyperfilter ℕ, P.eval₂ (β n) (u n) = 0 :=
  exists_congr fun P => and_congr_right fun _ => (eval₂_germ P).congr_left.trans germ_eq_zero

variable (hα : Function.Injective α) (hβ : ∀ r, Tendsto (β · r) (hyperfilter ℕ) (𝓝 (α r)))
include hα hβ

theorem eventually_eq (hu : u ∈ algebraicSequences β) (hv : v ∈ algebraicSequences β)
    (hua : Tendsto u (hyperfilter ℕ) (𝓝 a)) (hva : Tendsto v (hyperfilter ℕ) (𝓝 a)) :
    ∀ᶠ n in hyperfilter ℕ, u n = v n := by
  let := (germ.comp (RingHom.pi β)).toAlgebra
  rw [← germ_eq_iff, ← sub_eq_zero, ← map_sub]
  by_contra h
  obtain ⟨P, h0, hP⟩ := IsAlgebraic.exists_nonzero_coeff_and_aeval_eq_zero (R := R)
    (s := germ (u - v)) ((algebraicSequences β).sub_mem hu hv) (mem_nonZeroDivisors_of_ne_zero h)
  have := tendsto_nhds_unique_of_eventuallyEq (tendsto_eval₂ hβ (hua.sub hva) P) tendsto_const_nhds
    (germ_eq_zero.1 ((eval₂_germ (β := β) (u := u - v) P).symm.trans hP))
  exact h0 (hα (by simpa using this))

theorem exists_tendsto (e : κ →+* K) (γ : ℕ → R →+* κ) (hγ : ∀ n, e.comp (γ n) = β n)
    (ha : ∃ P : R[X], P ≠ 0 ∧ P.eval₂ α a = 0) :
    ∃ c : ℕ → κ, e ∘ c ∈ algebraicSequences β ∧ Tendsto (e ∘ c) (hyperfilter ℕ) (𝓝 a) := by
  obtain ⟨P, hP, ha⟩ := ha
  choose c hc using fun n => exists_nearest_root e a (P.map (γ n)) natDegree_map_le
  have h (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in hyperfilter ℕ, (P.map (γ n)).IsRoot (c n) ∧ ‖a - e (c n)‖ < ε := by
    have h0 : α P.leadingCoeff ≠ 0 := (map_ne_zero_iff α hα).2 (leadingCoeff_ne_zero.2 hP)
    filter_upwards [(tendsto_eval₂ hβ (tendsto_const_nhds (x := a)) P).norm.eventually_lt
      ((hβ P.leadingCoeff).norm.mul_const (ε ^ P.natDegree)) (by rw [ha, norm_zero]; positivity)]
      with n hn
    exact hc n ε hε (by rwa [eval₂_map, coeff_map, ← e.comp_apply, hγ])
  refine ⟨c, mem_algebraicSequences.2 ⟨P, hP, (h 1 one_pos).mono fun n hn => ?_⟩,
    Metric.tendsto_nhds.2 fun ε hε => (h ε hε).mono fun n hn => (dist_eq_norm' _ _).trans_lt hn.2⟩
  rw [← hγ, Function.comp_apply, ← hom_eval₂, ← eval_map, hn.1, map_zero]

end Constants
open Constants

variable (p) in
theorem Constants.exists_subalgebra : ∃ (R : Subalgebra ℚ ℚ_[p]) (γ : ℕ → R →+* ℚ),
    Algebra.IsAlgebraic R ℚ_[p] ∧ ∀ r : R, Tendsto (fun n => (γ n r : ℚ_[p])) atTop (𝓝 r.1) := by
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis ℚ ℚ_[p]
  choose u hu hlim using fun t : T => mem_closure_iff_seq_limit.1 (Padic.denseRange_ratCast p t.1)
  choose q hq using hu
  refine ⟨_, fun n => (MvPolynomial.eval (q · n)).comp hT.1.repr.toRingHom, hT.isAlgebraic, fun r => ?_⟩
  rw [← hT.1.aeval_repr r]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  induction hT.1.repr r using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simpa using hP.add hQ
  | mul_X P t hP => simpa [hq] using hP.mul (hlim t)

theorem exists_equivariant_embedding (e : κ →+* PadicAlgCl p) :
    ∃ ψ : PadicAlgCl p →+* Ultrapower κ, ∀ a, ∀ᶠ n in hyperfilter ℕ, ∀ g : LocalGroup p,
      g (e (term (ψ a) n)) = e (term (ψ (g a)) n) := by
  have : CharZero κ := e.charZero
  obtain ⟨R, γ, _, hγ⟩ := exists_subalgebra p
  let α : R →+* PadicAlgCl p := algebraMap _ _
  let β (n : ℕ) : R →+* PadicAlgCl p := (Rat.castHom _).comp (γ n)
  have hα : Function.Injective α := (algebraMap ℚ_[p] (PadicAlgCl p)).injective.comp Subtype.val_injective
  have hβ (r) : Tendsto (β · r) (hyperfilter ℕ) (𝓝 (α r)) :=
    ((((continuous_algebraMap ℚ_[p] (PadicAlgCl p)).tendsto _).comp (hγ r)).mono_left
      Nat.hyperfilter_le_atTop).congr fun n => map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p)) _
  choose c halg hlim using fun a => exists_tendsto hα hβ e (fun n => (Rat.castHom κ).comp (γ n))
    (fun n => RingHom.ext fun r => map_ratCast e _)
    ((Algebra.IsAlgebraic.trans R ℚ_[p] (PadicAlgCl p)).isAlgebraic a)
  have unique {a u} (d : ℕ → κ) (hu : u ∈ algebraicSequences β) (h : Tendsto u (hyperfilter ℕ) (𝓝 a))
      (hd : ∀ n, e (d n) = u n) : germ (c a) = germ d :=
    germ_eq_iff.2 <| (eventually_eq hα hβ (halg a) hu (hlim a) h).mono fun n hn =>
      e.injective (hn.trans (hd n).symm)
  let ψ : PadicAlgCl p →+* Ultrapower κ := .mk'
    { toFun a := germ (c a)
      map_one' := unique 1 (one_mem _) tendsto_const_nhds fun _ => map_one e
      map_mul' a b := unique (c a * c b) (mul_mem (halg a) (halg b)) ((hlim a).mul (hlim b))
        fun _ => map_mul e _ _ }
    fun a b => unique (c a + c b) (add_mem (halg a) (halg b)) ((hlim a).add (hlim b))
      fun _ => map_add e _ _
  have hψ (a) : ∀ᶠ n in hyperfilter ℕ, term (ψ a) n = c a n := eq_germ_iff.1 rfl
  have conj (a b) : ∀ᶠ n in hyperfilter ℕ, ∀ g : LocalGroup p, g a = b → g (e (c a n)) = e (c b n) := by
    by_contra h
    simp only [← Ultrafilter.eventually_not, not_forall, exists_prop] at h
    obtain ⟨g, hg⟩ := h.choice
    obtain ⟨P, hP, hroot⟩ := mem_algebraicSequences.1 (halg a)
    have h₁ : (fun n => g n (e (c a n))) ∈ algebraicSequences β :=
      mem_algebraicSequences.2 ⟨P, hP, hroot.mono fun n hn => by
        simpa [β, eval₂_eq_sum_range] using congrArg (g n) hn⟩
    have h₂ : Tendsto (fun n => g n (e (c a n))) (hyperfilter ℕ) (𝓝 b) :=
      tendsto_iff_dist_tendsto_zero.2 <| (tendsto_iff_dist_tendsto_zero.1 (hlim a)).congr' <|
        hg.mono fun n hn => ((isometry_localGroup (g n)).dist_eq _ _).symm.trans (congrArg _ hn.1)
    obtain ⟨n, hn, h⟩ := (hg.and (eventually_eq hα hβ h₁ (halg b) h₂ (hlim b))).exists
    exact hn.2 h
  refine ⟨ψ, fun a => ?_⟩
  filter_upwards [hψ a, ((minpoly ℚ_[p] a).rootSet_finite (PadicAlgCl p)).eventually_all.2
    fun b _ => (hψ b).and (conj a b)] with n ha h g
  obtain ⟨hb, h⟩ := h (g a) (mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a), minpoly.aeval_algHom _ g.toAlgHom a⟩)
  rw [ha, hb, h g rfl]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Specialisation
