import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Boundary
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Bounded.Compactness
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Kobayashi
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.BoundedFunctionals
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Frames

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Transfer Filter Topology

variable {p g k : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} {𝒳 : GenericCurve g P} {N : OpenNormalSubgroup P}
  {C : Coordinates 𝒳.K (3 * g - 3)} {f : 𝒳.F} {φ : Rule g P}

namespace Bounded
open GenericCurve
variable {𝕜 : Type} [NormedField 𝕜] {G : Type} [Group G] [Fintype G]

def normAt (ι : Qbar →+* 𝕜) (φ : Rule g P) (X : MarkedCurve g P) : ENNReal :=
  ⨅ (q : X.Frame) (_ : q.InUnitBall ι), ‖ι (φ X q)‖ₑ

theorem exists_generators (M : 𝒳.LocalModel N) : ∃ s : Finset M.A, ∀ w : Point 𝒳.K,
    (∀ a ∈ s, M.embed a ∈ w.ring) → ∃ t, M.HasCentre w t := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := Qbar) (A := M.A)
  refine ⟨s, fun w hw => ?_⟩
  have mem a : M.embed a ∈ w.subalgebra :=
    Algebra.adjoin_le (S := w.subalgebra.comap M.embed) hw (hs.ge trivial)
  exact ⟨(w.eval _ le_rfl).comp (M.embed.codRestrict _ mem), fun a => ⟨mem a, rfl⟩⟩

variable (hg : 2 ≤ g)
include hg

theorem normAt_le (hφ : HasWeight k φ) {ι : Qbar →+* 𝕜} {X : MarkedCurve g P} (q : X.Frame) {b : Qbar}
    (hb : b ≠ 0) (h : ∀ ψ : Arc X.F ι, ψ.IsDisc → ∀ i, ‖(differential ι 2 (q.u i) q.x ψ).coeff 0‖ ≤ ‖ι b‖) :
    normAt ι φ X ≤ .ofReal (‖ι b‖ ^ ((3 * g - 3) * k) * ‖ι (φ X q)‖) := by
  obtain ⟨q', -, -, hq⟩ := q.exists_frame_of_matrix (M := .diagonal fun _ => b⁻¹) (by simp [hb])
  refine iInf₂_le_of_le q' (fun ψ hψ i => ?_) (by simp [hφ X q q' _ hq, pow_mul, hb])
  rw [q.differential_eq_sum hg (hq i), Fintype.sum_eq_single i fun j hj => by simp [hj.symm]]
  simpa using inv_mul_le_one_of_le₀ (h ψ hψ i) (norm_nonneg _)

variable (k P) in
theorem exists_padic_normAt_le (S : Slice Qbar g G) : ∃ s : Finset S.A, ∀ᶠ m : ℕ in atTop, ∀ φ : Rule g P,
    HasWeight k φ → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : Qbar →+* ℂ_[ℓ]) t (X : MarkedCurve g P) (q : X.Frame) b,
      S.HasFrame t q → 1 ≤ ‖ι b‖ → (∀ a ∈ s, ‖ι (t a)‖ ≤ ‖ι b‖) → ‖ι (φ X q)‖ ≤ ‖ι b‖ →
        normAt ι φ X ≤ .ofReal ‖ι (b ^ m)‖ := by
  obtain ⟨s, e, h⟩ := S.exists_padic_bound hg
  refine ⟨s, (eventually_gt_atTop (e * ((3 * g - 3) * k))).mono fun m hm φ hφ ℓ _ ι t X q b hq hb hs le => ?_⟩
  refine (normAt_le hg hφ q (b := b ^ e) (pow_ne_zero _ (by simpa using one_pos.trans_le hb))
    (by simpa using h ℓ ι t _ q _ hq hb hs)).trans (ENNReal.ofReal_le_ofReal ?_)
  grw [le]
  simpa only [map_pow, norm_pow, ← pow_mul, ← pow_succ] using pow_le_pow_right₀ hb hm

variable (k P) in
theorem exists_complex_normAt_le (S : Slice Qbar g G) {e : ℕ} (he : 0 < e) : ∃ s : Finset S.A, ∀ n ≥ (1 : ℝ),
    ∀ᶠ c in atTop, ∀ φ : Rule g P, HasWeight k φ → ∀ (ι : Qbar →+* ℂ) t (X : MarkedCurve g P) (q : X.Frame),
      S.HasFrame t q → (∀ a ∈ s, ‖ι (t a)‖ ≤ n) → ‖ι (φ X q)‖ ^ e ≤ ‖ι (t S.boundary)‖ * n →
        normAt ι φ X ≤ .ofReal c := by
  classical
  obtain ⟨s, h⟩ := S.exists_complex_bound hg
  refine ⟨insert S.boundary s, fun n hn => ?_⟩
  set d := (3 * g - 3) * k with hd
  obtain ⟨c₀, h⟩ := h n (d * e + 1) (by simp)
  filter_upwards [(tendsto_pow_atTop he.ne').eventually_ge_atTop (2 ^ (d * e) * max c₀ n * n),
    eventually_ge_atTop 0] with c hc pos φ hφ ι t X q hq hs le
  rw [Finset.forall_mem_insert] at hs
  have δ : 0 < ‖ι (t S.boundary)‖ := by simpa using hq.1
  obtain ⟨B, one, hB⟩ : ∃ B ≥ (1 : ℝ), B ^ (d * e + 1) * ‖ι (t S.boundary)‖ = max c₀ n := by
    have := (one_le_div δ).2 (hs.1.trans (le_max_right c₀ n))
    exact ⟨_, Real.one_le_rpow this (by positivity),
      (eq_div_iff δ.ne').1 (Real.rpow_inv_natCast_pow (by positivity) (by simp))⟩
  have norm : ‖ι ⌈B⌉₊‖ = ⌈B⌉₊ := by simp
  refine (normAt_le hg hφ q (b := ⌈B⌉₊) (Nat.cast_ne_zero.2 (by positivity)) fun ψ hψ i => ?_).trans
    (ENNReal.ofReal_le_ofReal (le_of_pow_le_pow_left₀ he.ne' pos (le_trans ?_ hc)))
  · grw [norm, ← Nat.le_ceil]
    exact le_of_pow_le_pow_left₀ (d * e).succ_ne_zero (by positivity) <| le_of_mul_le_mul_right
      ((h ι t _ q hq hs.2 ψ hψ i).trans ((le_max_left ..).trans hB.ge)) δ
  · grw [norm, mul_pow, le, Nat.ceil_le_two_mul (by linarith), ← hB, ← hd, ← pow_le_pow_right₀ one (d * e).le_succ]
    exact le_of_eq (by ring)

theorem exists_local_bound (hf : IsCuspidal C k f) (w₀ : Point 𝒳.K) : ∃ u : Set 𝒳.K, u.Finite ∧ u ⊆ w₀.ring ∧
    (∀ n ≥ (1 : ℝ), ∀ᶠ c in atTop, ∀ φ, HasWeight k φ → Represents C k f φ → ∀ (ι : Qbar →+* ℂ) w X,
      𝒳.Specialization w X → (∀ x ∈ u, x ∈ w.ring ∧ ‖ι (w x)‖ ≤ n) → normAt ι φ X ≤ .ofReal c) ∧
    ∀ᶠ m : ℕ in atTop, ∀ φ, HasWeight k φ → Represents C k f φ → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : Qbar →+* ℂ_[ℓ]) b w X,
      𝒳.Specialization w X → (∀ x ∈ u, x ∈ w.ring ∧ ‖ι (w x)‖ ≤ ‖ι b‖) → normAt ι φ X ≤ .ofReal ‖ι (b ^ m)‖ := by
  obtain ⟨M, hM⟩ := 𝒳.exists_localModel ⟨⊤, Subgroup.normal_top⟩ w₀ hg
  obtain ⟨s, centre⟩ := exists_generators M
  set a := 𝒳.val f / M.logForm C ^ k
  have ha : a ∈ w₀.ring := (hf _ M _ _ hM).1
  obtain ⟨e, he, y, hy, eq⟩ := exists_pow_eq_mul (u := {a, M.embed M.boundary} ∪ M.embed '' s) (Set.toFinite _)
    (a := a) (b := M.embed M.boundary) (by simp) (by simp) fun w hw zero => by
      obtain ⟨t, ht⟩ := centre w fun x hx => hw (.inr ⟨x, hx, rfl⟩)
      exact (hf _ M w t ht).2 ((ht _).2.symm.trans zero)
  replace hy : y ∈ w₀.ring := Algebra.adjoin_le (S := w₀.subalgebra)
    (by simp [Set.subset_def, or_imp, forall_and, ha, (hM _).1]) hy
  obtain ⟨s₁, h₁⟩ := exists_complex_normAt_le k P hg M.toSlice he
  obtain ⟨s₂, h₂⟩ := exists_padic_normAt_le k P hg M.toSlice
  refine ⟨{1, a, y} ∪ M.embed '' (s ∪ (s₁ ∪ s₂)), Set.toFinite _,
    Set.union_subset (by simp [Set.subset_def, ha, hy]) (Set.image_subset_iff.2 fun x _ => (hM x).1),
    fun n hn => (h₁ n hn).mono fun c hc φ hφ h ι w X r hu => ?_, h₂.mono fun m hm φ hφ h ℓ _ ι b w X r hu => ?_⟩
  all_goals
    obtain ⟨t, ht⟩ := centre w fun x hx => (hu _ (.inr ⟨x, .inl hx, rfl⟩)).1
    obtain ⟨q, hr, hq⟩ := r.exists_frame hg ht
    have value : φ X q = w a := h.2 _ M w t X r q ht hr
    have small x hx := (hu _ (.inr ⟨x, .inr hx, rfl⟩)).2
    simp only [(ht _).2] at small
  · refine hc φ hφ ι t X q hq (fun x hx => small x (.inl hx)) ?_
    have hy := hu y (by simp)
    grw [value, ← norm_pow, ← map_pow, ← w.value_pow, eq, w.value_mul (ht _).1 hy.1, (ht _).2, map_mul,
      norm_mul, hy.2]
  · exact hm φ hφ ℓ ι t X q b hq (by simpa using (hu 1 (by simp)).2) (fun x hx => small x (.inr hx))
      (value ▸ (hu a (by simp)).2)

theorem mem_nonunits (hφ : HasWeight k φ) (h : Represents C k f φ) (hk : 0 < k) {ι : Qbar →+* ℂ}
    (hι : 𝒳.supNormOn ι φ < ⊤) {M : 𝒳.LocalModel N} {w₀} (hM : M.HasCentre w₀ M.centre)
    (zero : M.centre M.boundary = 0) : 𝒳.val f / M.logForm C ^ k ∈ w₀.ring.nonunits := by
  set a := 𝒳.val f / M.logForm C ^ k with ha
  refine w₀.ring.mem_nonunits_iff_or.2 (or_iff_not_imp_left.2 fun ne mem => ?_)
  have boundary : M.embed M.boundary ≠ 0 := fun h => ne (by simp [ha, LocalModel.logForm, h, hk.ne'])
  obtain ⟨c, hc, -⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hι
  obtain ⟨ε, hε, lt⟩ : ∃ ε > (0 : ℝ), ε ^ k * c * (‖ι (w₀ a⁻¹)‖ + 1) < 1 :=
    (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp [hk.ne'])).exists_gt
  obtain ⟨s, centre⟩ := exists_generators M
  obtain ⟨s₁, det⟩ := M.toSlice.exists_small_determinant hg zero ι hε
  obtain ⟨w, general, near⟩ := w₀.exists_near (v := NumberField.place ι) ⟨2, by simp [map_ofNat]⟩
    (Set.toFinite (insert a⁻¹ (M.embed '' (s ∪ s₁)))) (Set.toFinite {a, M.embed M.boundary})
    (Set.insert_subset mem (Set.image_subset_iff.2 fun x _ => (hM x).1)) one_pos
  simp only [Set.forall_mem_insert, Set.forall_mem_image, NumberField.place_apply] at near
  obtain ⟨t, ht⟩ := centre w fun x hx => (near.2 (.inl hx)).1
  obtain ⟨X, ⟨r⟩⟩ := (LocalModel.exists_specialization_iff hg ht).2
    ((ht M.boundary).2 ▸ (general _ (by simp)).2 boundary)
  obtain ⟨q, hr, hq⟩ := r.exists_frame hg ht
  have : normAt ι φ X < c := hc.trans_le' (le_iSup₂_of_le w X (le_iSup (fun _ => normAt ι φ X) r))
  simp only [normAt, iInf_lt_iff, enorm_lt_coe] at this
  obtain ⟨q', ball, le : ‖ι (φ X q')‖ < c⟩ := this
  obtain ⟨A, -, hA⟩ := q.exists_matrix q'
  replace det := det t _ q q' A hq
    (fun x hx => by simpa only [(ht x).2, (hM x).2] using (near.2 (.inr hx)).2) ball hA
  refine lt.not_ge ?_
  calc 1 = ‖ι (w a)‖ * ‖ι (w a⁻¹)‖ := by simp [(general a (by simp)).2 ne]
    _ ≤ _ := by
      grw [← h.2 _ M w t X r q ht hr, hφ X q q' A hA, map_mul, norm_mul, map_pow, norm_pow, det, le,
        norm_le_insert' (ι (w a⁻¹)) (ι (w₀ a⁻¹)), ← map_sub, near.1.2]

end Bounded

namespace GenericCurve
open Bounded

theorem Represents.isCuspidal [Rigidity.RiemannExistence] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
    (h𝒳 : 𝒳.HasPrymLevels p) (_ : ∀ i, C.x i ∈ 𝒳.val.range) (hφ : HasWeight k φ) (h : Represents C k f φ)
    (hk : 0 < k) (ι : Qbar →+* ℂ) (hι : 𝒳.supNormOn ι φ < ⊤) : IsCuspidal C k f := by
  intro N M w t ht
  obtain ne | zero := ne_or_eq (t M.boundary) 0
  · exact ⟨h.1 N M w t ht ne, ne.elim⟩
  obtain ⟨M', hM⟩ := 𝒳.exists_localModel N w hg
  have := mem_nonunits hg hφ h hk hι hM <| by
    simpa [zero] using (LocalModel.exists_specialization_iff hg hM).symm.trans
      (LocalModel.exists_specialization_iff hg ht)
  have mem := w.ring.nonunits_subset this
  have unit := pow_mem (logForm_div_mem hg hP h𝒳 C ht hM).2 k
  rw [← div_mul_div_cancel₀ (pow_ne_zero k (logForm_div_mem hg hP h𝒳 C hM ht).1), ← div_pow]
  exact ⟨mul_mem mem unit, fun _ => by rw [w.value_mul mem unit, (w.value_eq_zero_iff mem).2 this, zero_mul]⟩

theorem IsCuspidal.exists_bound (hg : 2 ≤ g) (_ : IsProSurfaceGroup p g P) (_ : 𝒳.HasPrymLevels p)
    (_ : ∀ i, C.x i ∈ 𝒳.val.range) (hf : IsCuspidal C k f) : ∃ (c : ℝ) (S : Finset ℕ), ∀ φ,
    HasWeight k φ → Represents C k f φ → (∀ ι : Qbar →+* ℂ, 𝒳.supNormOn ι φ ≤ .ofReal c) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : Qbar →+* ℂ_[ℓ]), 𝒳.supNormOn ι φ ≤ .ofReal (if ℓ ∈ S then c else 1) := by
  choose u finite mem complex padic using exists_local_bound hg hf
  obtain ⟨I, n, hn, cover⟩ := exists_bounded_cover finite fun w => ⟨w, mem w⟩
  obtain ⟨m, hm⟩ := (I.eventually_all.2 fun i _ => padic i).exists
  obtain ⟨c₀, S, -, hS⟩ := Rigidity.exists_bound_at_places ((n : Qbar)⁻¹ ^ m)
  obtain ⟨c, hc, le⟩ := ((I.eventually_all.2 fun i _ => complex i n (mod_cast hn)).and
    (eventually_ge_atTop c₀)).exists
  refine ⟨c, S, fun φ hφ h => ⟨fun ι => ?_, fun ℓ _ ι => ?_⟩⟩ <;> refine iSup₂_le fun w X => iSup_le fun r => ?_
  · obtain ⟨i, hi, hw⟩ := cover (NumberField.place ι) n (.inr (by simp)) w
    exact hc i hi φ hφ h ι w X r hw
  · obtain ⟨i, hi, hw⟩ := cover (NumberField.place ι) ‖ι (n : Qbar)⁻¹‖
      (.inl ⟨fun x y => by simpa using IsUltrametricDist.norm_add_le_max (ι x) (ι y), by simp⟩) w
    refine (hm i hi φ hφ h ℓ ι _ w X r hw).trans (ENNReal.ofReal_le_ofReal ?_)
    split_ifs with hℓ
    exacts [(hS ℓ ι).1.trans le, (hS ℓ ι).2 hℓ]

end GenericCurve
end MainClauses.AnabelianReciprocity.Forms.Moduli
