import Gln.GaussianModel.Foundations.Flow.HaarVolume
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

namespace FiniteCoverTheory.Rigid.Measures
open GaussianFoundations Filter Topology MeasureTheory Set

variable {Z : Flow} {𝕜 : Type} [NontriviallyNormedField 𝕜] {d : ℕ}

def Independent (φ : Fin d → Z → 𝕜) : Prop := ∀ a : Fin d → 𝕜, (∀ᵐ ζ, ∑ k, a k * φ k ζ = 0) → a = 0

theorem exists_coeffs (f : (Fin d → 𝕜) →ₗ[𝕜] 𝕜) : ∃ a : Fin d → 𝕜, ∀ v, f v = ∑ k, a k * v k :=
  ⟨_, fun v => (f.pi_apply_eq_sum_univ v).trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)⟩

theorem Independent.eq_top {φ : Fin d → Z → 𝕜} (h : Independent φ) (P : Submodule 𝕜 (Fin d → 𝕜)) (m : ∀ᵐ ζ, (φ · ζ) ∈ P) : P = ⊤ := by
  by_contra n
  obtain ⟨f, n, k⟩ := P.exists_le_ker_of_lt_top (Ne.lt_top n)
  obtain ⟨a, e⟩ := exists_coeffs f
  obtain rfl := h a (m.mono fun ζ m => (e _).symm.trans (k m))
  exact n (LinearMap.ext (by simp [e]))

noncomputable def germ : (Z → 𝕜) →ₗ[𝕜] Germ (ae (volume : Measure Z)) 𝕜 := ⟨⟨Germ.ofFun, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem germ_eq {φ ψ : Z → 𝕜} : germ φ = germ ψ ↔ φ =ᵐ[volume] ψ := Germ.coe_eq

theorem germ_eq_sum {φ : Z → 𝕜} {b : Fin d → Z → 𝕜} {a : Fin d → 𝕜} : germ φ = ∑ k, a k • germ (b k) ↔ ∀ᵐ ζ, φ ζ = ∑ k, a k * b k ζ := by
  simp only [← map_smul, ← map_sum, germ_eq]
  simp [EventuallyEq]

theorem independent_iff {φ : Fin d → Z → 𝕜} : Independent φ ↔ LinearIndependent 𝕜 fun k => germ (φ k) := by
  rw [Fintype.linearIndependent_iff]
  exact forall_congr' fun a => imp_congr (by rw [eq_comm, ← map_zero germ, germ_eq_sum]; simp only [Pi.zero_apply, eq_comm]) funext_iff

theorem exists_basis {M : Type} [AddCommGroup M] [Module 𝕜 M] (W : Submodule 𝕜 M) (few : ∀ w : Fin d → M, (∀ k, w k ∈ W) → ¬LinearIndependent 𝕜 w) :
    FiniteDimensional 𝕜 W ∧ ∃ (n : ℕ) (w : Fin n → M), (∀ k, w k ∈ W) ∧ LinearIndependent 𝕜 w ∧ ∀ x ∈ W, ∃ a : Fin n → 𝕜, x = ∑ k, a k • w k := by
  have : FiniteDimensional 𝕜 W := Module.rank_lt_aleph0_iff.1 <| lt_of_not_ge fun l =>
    let ⟨w, i⟩ := exists_linearIndependent_of_le_rank (n := d) (Cardinal.natCast_le_aleph0.trans l)
    few _ (fun k => (w k).2) (i.map' _ W.ker_subtype)
  have b := Module.finBasis 𝕜 W
  exact ⟨this, _, _, fun k => (b k).2, b.linearIndependent.map' _ W.ker_subtype, fun x m =>
    ⟨b.repr ⟨x, m⟩, by simpa [-Module.Basis.sum_repr] using congr($(b.sum_repr ⟨x, m⟩).1).symm⟩⟩

variable [ProperSpace 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {φ : Z → 𝕜}

theorem exists_translates_tendsto (m : Measurable φ) {z : ℕ → Z} {y} (t : Tendsto z atTop (𝓝 y)) :
    ∃ e : ℕ → ℕ, ∀ᵐ ζ, Tendsto (fun j => φ (ζ * z (e j))) atTop (𝓝 (φ (ζ * y))) := by
  obtain ⟨w, n, i⟩ : ∃ w : Z → 𝕜, (∀ ζ, w ζ ≠ 0) ∧ Integrable fun ζ => w ζ • (φ ζ, (1 : 𝕜)) := by
    obtain ⟨r, p, k, l⟩ := exists_pos_lintegral_lt_of_sigmaFinite (volume : Measure Z) one_ne_zero
    obtain ⟨c, a, b⟩ := NormedField.exists_norm_lt_one 𝕜
    have h (ζ) : ∃ n : ℕ, ‖c ^ n • (φ ζ, (1 : 𝕜))‖ ≤ r ζ :=
      (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one b).smul_const _).norm.eventually_le_const (by simpa using p ζ)).exists
    refine ⟨fun ζ => c ^ Nat.find (h ζ), fun _ => pow_ne_zero _ (norm_pos_iff.1 a), (integrable_toReal_of_lintegral_ne_top (by fun_prop) l.ne_top).mono'
      (Measurable.aestronglyMeasurable ?_) (.of_forall fun ζ => Nat.find_spec (h ζ))⟩
    exact .find (f := fun n ζ => c ^ n • (φ ζ, (1 : 𝕜))) (by fun_prop) (fun n => measurableSet_le (by fun_prop) (by fun_prop)) h
  have p (u : Z) : MeasurePreserving (ContinuousMap.mulRight u) := measurePreserving_mul_right _ u
  have c : Continuous (ContinuousMap.mulRight : Z → _) := ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.mul continuous_fst)
  obtain ⟨e, -, t⟩ := (tendstoInMeasure_of_tendsto_Lp ((((continuous_const (y := i.toL1)).compMeasurePreservingLp c p
    ENNReal.one_ne_top).tendsto y).comp t)).exists_seq_tendsto_ae
  have eq (u) := (Lp.coeFn_compMeasurePreserving i.toL1 (p u)).trans ((p u).quasiMeasurePreserving.ae_eq_comp i.coeFn_toL1)
  refine ⟨e, ?_⟩
  filter_upwards [t, eq y, ae_all_iff.2 fun j => eq (z j)] with ζ t a b
  simp only [Function.comp_apply, a, b] at t
  simpa [Pi.div_def, n] using t.fst_nhds.div t.snd_nhds (by simp [n])

theorem exists_continuous (m : Measurable φ) {b : Fin d → Z → 𝕜} (mb : ∀ k, Measurable (b k)) (h : Independent b)
    (s : ∀ z, ∃ a : Fin d → 𝕜, ∀ᵐ ζ, φ (ζ * z) = ∑ k, a k * b k ζ) : ∃ Φ : C(Z, 𝕜), φ =ᵐ[volume] Φ := by
  choose a s using s
  have c (k) : Continuous (a · k) := SeqContinuous.continuous fun z y t => tendsto_of_subseq_tendsto fun n u => by
    obtain ⟨e, t⟩ := exists_translates_tendsto m (t.comp u)
    have := h.eq_top ⟨⟨⟨{v | Tendsto (fun j => a (z (n (e j))) ⬝ᵥ v) atTop (𝓝 (a y ⬝ᵥ v))}, fun p q => by simpa using Tendsto.add p q⟩, by simp⟩,
      fun c v p => by simpa using Tendsto.const_mul c p⟩ <| by
      filter_upwards [t, s y, ae_all_iff.2 fun j => s (z j)] with ζ t p q
      simp only [Function.comp_apply, p, q] at t
      exact t
    exact ⟨e, by simpa using Submodule.eq_top_iff'.1 this (Pi.single k 1)⟩
  obtain ⟨ζ, e⟩ := ((Measure.ae_ae_comm (μ := volume) (p := fun z ζ => φ (ζ * z) = ∑ k, a z k * b k ζ) (measurableSet_eq_fun (by fun_prop)
    (Finset.measurable_sum _ fun k _ => (c k).fst'.measurable.mul ((mb k).comp measurable_snd)))).1 (.of_forall s)).exists
  refine ⟨⟨fun z => ∑ k, a (ζ⁻¹ * z) k * b k ζ, continuous_finsetSum _ fun k _ => ((c k).comp (by fun_prop)).mul continuous_const⟩, ?_⟩
  filter_upwards [(measurePreserving_mul_left volume ζ⁻¹).quasiMeasurePreserving.ae e] with z e
  simpa using e

theorem exists_core (V : Submodule 𝕜 (Z → 𝕜)) (m : ∀ φ ∈ V, Measurable φ) (few : ∀ w : Fin d → _, (∀ k, w k ∈ V.map germ) → ¬LinearIndependent 𝕜 w) :
    ∃ 𝒮 : Submodule 𝕜 C(Z, 𝕜), FiniteDimensional 𝕜 𝒮 ∧ (∀ Φ ∈ 𝒮, ∀ g, Φ.comp (.mulRight g) ∈ 𝒮) ∧
      ∀ φ : Z → 𝕜, Measurable φ → (∀ g, germ (fun ζ => φ (ζ * g)) ∈ V.map germ) → ∃ Φ ∈ 𝒮, φ =ᵐ[volume] Φ := by
  obtain ⟨_, n, w, v, i, s⟩ := exists_basis (V.map germ) few
  let 𝒮 : Submodule 𝕜 C(Z, 𝕜) := ⨅ g : Z, (V.map germ).comap (germ ∘ₗ .funLeft 𝕜 𝕜 (· * g) ∘ₗ ContinuousMap.coeFnLinearMap 𝕜)
  have mem {Φ} : Φ ∈ 𝒮 ↔ ∀ g, germ (fun ζ => Φ (ζ * g)) ∈ V.map germ := Submodule.mem_iInf _
  refine ⟨𝒮, ?_, fun Φ h g => mem.2 fun u => by simpa [mul_assoc] using mem.1 h (u * g), fun φ k h => ?_⟩
  · refine .of_injective ((germ ∘ₗ ContinuousMap.coeFnLinearMap 𝕜 ∘ₗ 𝒮.subtype).codRestrict (V.map germ) fun Φ => by
      have := mem.1 Φ.2 1; simp only [mul_one] at this; exact this) fun Φ Ψ e => ?_
    exact Subtype.ext (DFunLike.coe_injective ((Φ.1.continuous.ae_eq_iff_eq volume Ψ.1.continuous).1 (germ_eq.1 congr($e.1))))
  choose f v e using v
  obtain rfl := funext e
  obtain ⟨Φ, e⟩ := exists_continuous k (fun k => m _ (v k)) (independent_iff.2 i) fun z => (s _ (h z)).imp fun _ => germ_eq_sum.1
  exact ⟨Φ, mem.2 fun g => mem_of_eq_of_mem (germ_eq.2 ((measurePreserving_mul_right volume g).quasiMeasurePreserving.ae_eq_comp e.symm)) (h g), e⟩

end FiniteCoverTheory.Rigid.Measures
