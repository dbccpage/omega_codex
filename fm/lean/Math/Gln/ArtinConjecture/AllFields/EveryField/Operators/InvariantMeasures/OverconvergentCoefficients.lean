import Gln.ArtinConjecture.AllFields.EveryField.Operators.InvariantMeasures.AnalyticLemmas
import Gln.ArtinConjecture.AllFields.EveryField.Operators.InvariantMeasures.LimitsOfProducts
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.InvariantMeasures₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.Iwasawa
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {ι G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {X : Set (ι → ℂ_[p])} {c : ℕ}

section
variable {W : Type} [CommRing W] [IsLocalRing W] [IsNoetherianRing W] [IsAdicComplete (maximalIdeal W) W] [PComplete p W] {e : W →+* ℂ_[p]}
  (le : ∀ a, ‖e a‖ ≤ 1) {δ : Chars G ℂ_[p]}
include le

theorem integral_mem {μ : ι → Iwasawa W G} (h : ∀ ξ, IsOfFinOrder ξ → (fun i => ev e (μ i) (δ * ξ)) ∈ hull X) (ψ) :
    (fun i => e (integral (μ i) ψ)) ∈ hull X := by
  let L i : C(G, ℂ_[p]) →L[ℂ_[p]] ℂ_[p] := integCLM (p := p) le (μ i)
  have b i f : ‖L i f‖ ≤ 1 * ‖f‖ := norm_integ_le le f.continuous f.norm_coe_le_norm _
  have q i : e (integral (μ i) ψ) = L i (ψ.map (Int.cast : ℤ → ℂ_[p])) := (integ_integral (C := ℂ_[p]) le _ _).symm
  have q' i (χ : Chars G ℂ_[p]) : ev e (μ i) χ = L i (Chars.toFn χ) := rfl
  clear_value L
  simp only [q, q'] at h ⊢
  refine ⟨tendsto_of_chars ⟨_, b⟩ δ (fun ξ k => (h ξ k).1) _, fun r C hr k => ?_⟩
  have := tendsto_of_chars (μ := fun s : Finset ι => ∑ i ∈ s, r i • L i) (l := atTop)
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at this
  exact this ⟨C, fun s f => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => by grw [norm_mul, hr, b, one_mul]⟩ δ
    (fun ξ m => (h ξ m).2 r C hr k) _

theorem ev_mem (pt : IsPoint e) (hD : E.D = ⊤) {x : ι → E.𝔸 W} (hx : Bdry.Null c x)
    (h : ∃ᶠ n in atTop, ∀ ζ, (fun i => E.val e (x i) (E.θ ζ n * δ)) ∈ hull X) (n) :
    (fun i => ev e ((push W E.incl₀).toRingHom ((E.coord W hD).coeff n (x i))) δ) ∈ hull X := by
  have cv := E.eventually_conv (C := ℂ_[p]) pt (c + 1)
  have q {χ : Chars G ℂ_[p]} (h : ∀ g, E.ℓ g = 1 → χ g = δ g) a : ev e ((push W E.incl₀).toRingHom a) χ = ev e ((push W E.incl₀).toRingHom a) δ := by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [pt.ev_push, pt.ev_push]; exact congrArg _ (DFunLike.ext _ _ fun d => h d.1 d.2.2)
  obtain ⟨χ, a, b⟩ : ∃ χ, E.Conv e (c + 1) χ ∧ ∀ g, E.ℓ g = 1 → χ g = δ g :=
    Eventually.exists (f := E.along δ) (eventually_inf_principal.2 (cv.mono fun _ => And.intro))
  refine ⟨?_, fun r C hr k => ?_⟩
  · simpa only [one_mul, q b] using ((hasSum_row (E.coord W hD) a hx (r := fun _ => 1) fun _ => le_rfl).1 n).tendsto_cofinite_zero
  have s := (hasSum_row (E.coord W hD) a hx hr).1 n
  simp only [q b] at s
  rw [s.hasSum_iff]; clear s; revert n
  refine laurent_zero (E := E) (δ := δ) (M := C) (f := fun χ => ∑' i, r i * E.val e (x i) χ)
    (fun m => IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg C.coe_nonneg fun i => ?_) (cv.mono fun χ a b => ?_) (h.mono fun n h ζ => ((h ζ).2 r C hr k).tsum_eq)
  · grw [norm_mul, hr, norm_ev_le (p := p) le, mul_one]
  · simpa only [q b, Edge.val] using (hasSum_row (E.coord W hD) a hx hr).2
end

variable {Λ : Type} [CommRing Λ] {J : Ideal Λ} {M : Submodule Λ (ι → Λ)} {d : ℕ} (hM : ∀ w : ι → Λ, (∀ i, w i ∈ J ^ d) → w ∈ M)
include hM

theorem mem_of_sum {κ : Type} (s : Finset κ) (u : κ → Λ) {x : κ → ι → Λ} (hx : ∀ k, x k ∈ M) {w : ι → Λ} (h : ∀ i, w i - ∑ k ∈ s, x k i * u k ∈ J ^ d) : w ∈ M :=
  (M.sub_mem_iff_left (M.sum_smul_mem (t := s) u fun k _ => hx k)).1 (hM _ fun i => by simpa [mul_comm] using h i)

theorem measure_mem {W : Type} [CommRing W] [PComplete p W] (f : Iwasawa W G →+* Λ) (hp : (p : Λ) ∈ J) (one : ∀ g, f (of W g) - 1 ∈ J) {μ : ι → Iwasawa W G}
    (h : ∀ ψ, (fun i => f (algebraMap W _ (integral (μ i) ψ))) ∈ M) : (fun i => f (μ i)) ∈ M := by
  obtain ⟨U, hU⟩ := AdicCont.of_sub_one_mem (χ := (Units.map f.toMonoidHom).comp (univChar W G)) hp one d
  have : Fintype (G ⧸ U.toSubgroup) := .ofFinite _
  refine mem_of_sum hM .univ (fun g => f (of W g.out)) (fun g => h (Integral.ind U g)) fun i => ?_
  simp only [← f.map_mul, ← map_sum, ← f.map_sub, integral_ind]
  refine (ker_proj (A := W) U).trans_le (augIdeal_le (I := (J ^ d).comap f) |>.2 fun g m => by simpa using hU g m) ?_
  rw [RingHom.sub_mem_ker_iff]; ext g
  simp [Finsupp.single_apply]

theorem series_mem {R S : Type} [CommRing R] [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal S) S]
    {I : Ideal R} {T : R} {j : S →+* R} (K : Bdry.Coord I T j) (f : R →+* Λ) (hT : f T ∈ J) {a : ι → ℕ → S} (h : ∀ n, (fun i => f (j (a i n))) ∈ M) :
    (fun i => f (K.Φ.symm (.mk (a i)))) ∈ M := by
  refine mem_of_sum hM (.range d) (fun n => f (T ^ n)) h fun i => Ideal.mem_of_dvd _ ?_ (Ideal.pow_mem_pow hT d)
  simp only [← f.map_mul, ← map_sum, ← f.map_sub, ← f.map_pow]
  refine map_dvd f ((map_dvd_iff K.Φ).1 ?_)
  simp +contextual [K.Φ_T, K.Φ_j, PowerSeries.X_pow_dvd_iff, PowerSeries.coeff_X_pow]

omit hM in
theorem sub_series {R S : Type} [CommRing R] [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal S) S]
    {I : Ideal R} {T : R} {j : S →+* R} (K : Bdry.Coord I T j) {x : Bdry I T} {m : ℕ} (h : x.Over c m) (e : ℕ) :
    x - algebraMap R _ (K.Φ.symm (.mk fun n => K.coeff (n - (c * e + m : ℕ)) x)) * Bdry.inv I T ^ (c * e + m) ∈ Bdry.ideal I T ^ e := by
  have := K.regular
  obtain ⟨a, ha⟩ := Bdry.over_iff.1 h e
  generalize c * e + m = i at ha
  refine Ideal.pow_le_pow_right e.le_succ ((Submodule.sub_mem_iff_right _ ha).1 ?_)
  rw [sub_sub_sub_cancel_left, ← sub_mul, ← map_sub, Bdry.term_mem_iff, K.mem_iff_nat]
  exact fun n => by simpa [K.coeff_term, K.co_nat] using K.coeff_mem ha (n - i)

end ArtinAllFields.EF.Op.InvariantMeasures₂
