import Gln.GaussianModel.FiniteCovers.Shadows.GaloisMarkings.WindowConvergence
import Gln.GaussianModel.FiniteCovers.Shadows.StageProbes.Defs

noncomputable section
namespace FiniteCoverTheory.Shadows.Principle
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Set
variable {L L₁ L₂ : Lin} [World L] [World L₁] [World L₂] [Sheaves L] [Places L] [Sheaves L₂] [Places L₂] {Z : Flow} {S : Stage L Z} {U : Set Z}

def recolour (P : Probe L Z) (g : Z) : Probe L Z where
  J := P.J
  nonneg := P.nonneg
  ζ v := P.ζ v * g
  measurable := P.measurable.mul_const g
  part m := P.part (measurable_mul_const g m)
  fine p := let ⟨n, f, m, h⟩ := P.fine p; ⟨n, fun ζ => f (ζ * g⁻¹), by fun_prop, by simpa⟩

theorem over_recolour {P : Probe L Z} {Ω} (o : P.Over Ω) (g) : (recolour P g).Over Ω := by
  have d {V} : (recolour P g).IsDiv V → P.IsDiv V := fun ⟨n, f, C, m, i, e⟩ => ⟨n, fun ζ => f (ζ * g), C, by fun_prop, fun _ => i _, e⟩
  have l : (recolour P g).sheaves Ω ≤ P.sheaves Ω := sInf_le_sInf fun _ h => ⟨h.1, fun V k => h.2 V (d k)⟩
  exact ⟨fun h => o.div (d h), fun h p => let ⟨f, m, e⟩ := o.galois (l h) p; ⟨fun ζ => f (ζ * g⁻¹), by fun_prop, e.mono fun _ e => by simpa [recolour]⟩⟩

theorem isWindowDivisor_of_isWindow {ξ V} (h : IsWindow S ξ U V) : IsWindowDivisor S.T (Z.real ξ) U V := ⟨h.1, by
  filter_upwards [h.2, ae_depth S.Θ.primes] with v e d using e.trans (finsum_eq_single _ _ fun p n => mul_eq_zero_of_right _ (d p n))⟩

theorem order_inf_eq {V W : L.Div} (p : 0 ≤ V) (q : 0 ≤ W) (e : ddeg (V ⊓ W) = ddeg V) : order (V ⊓ W) =ᵐ[volume] order V :=
  (integral_eq_iff_of_ae_le (integrable_order _) (integrable_order _) ((order_inf p q).mono fun _ e => e.trans_le (min_le_left ..))).1
    (by rwa [integral_order p, integral_order (le_inf p q)])

def passage (X : Remote L₁ L₂ S) : Passage L L₁ L₂ X.𝒰 :=
  ⟨X.Λ, X.e, X.keeps, _, X.Λ.toEquivariantLimit.exists_ext.choose_spec.2.1, X.Λ.toEquivariantLimit.exists_ext.choose_spec.2.2⟩

theorem exists_follows (X : Remote L₁ L₂ S) {z : ℕ → Z} (far : Tendsto (fun j => Z.pos (z j)) atTop atTop) (B : ℝ) :
    ∃ (φ : ℕ → ℕ) (P : Probe L₂ Z), StrictMono φ ∧ P.Over X.Ω ∧ Follows (passage X) S.T (z <| φ ·) B P := by
  let u (j) := Z.real (Z.pos (z j)) * (z j)⁻¹
  have u₀ (j) : Z.pos (u j) = 0 := by simp [u]
  obtain ⟨g, g₀, ψ, mψ, c⟩ := Z.isCompact_ker.tendsto_subseq (x := u) u₀
  obtain ⟨φ, P, mφ, o, h⟩ := X.probe B (far.comp mψ.tendsto_atTop)
  have far := far.comp (mψ.comp mφ).tendsto_atTop
  have zon {g : Z} (e : Z.pos g = 0) : (· * g) ⁻¹' zone Z B = zone Z B := by ext; simp [e]
  have pres := measurePreserving_mul_right volume g
  refine ⟨ψ ∘ φ, recolour P g, mψ.comp mφ, over_recolour o g, tendsto_comap_iff.2 (far.mono_left X.Λ.le_atTop), ?_, fun {U V} j l v => ?_⟩
  · refine (Measure.map_map (μ := P.μ) pres.measurable P.measurable).symm.trans ?_
    rw [h.law]; simpa only [zon g₀] using (pres.restrict_preimage (jordan_zone B).1).map_eq
  have sub {g : Z} (e : Z.pos g = 0) : (· * g) ⁻¹' U ⊆ zone Z B := zon e ▸ preimage_mono l
  have m (g : Z) : MeasurableSet ((· * g) ⁻¹' U) := measurable_mul_const g j.1
  have a := pres.quasiMeasurePreserving.ae j.2
  have a₁ : ∀ᵐ ζ, ∀ᶠ ζ' in 𝓝 ζ, ζ' * g ∈ U ↔ ζ * g ∈ U := a.mono fun _ => (tendsto_id.mul_const g).eventually
  have a₂ : ∀ᵐ ζ, ∀ᶠ x : ℕ × Z in atTop ×ˢ 𝓝 ζ, x.2 * u (ψ (φ x.1)) ∈ U ↔ ζ * g ∈ U :=
    a.mono fun _ => (tendsto_snd.mul ((c.comp mφ.tendsto_atTop).comp tendsto_fst)).eventually
  obtain ⟨W, q, w, e⟩ := h.part (m g) (null_frontier_iff.2 a₁) (sub g₀)
  have p := X.e.div_nonneg ((passage X).nonneg_iff.2 fun n => (v n).1); have q := X.e.div_nonneg q
  have w (n) := isWindowDivisor_of_isWindow (w n)
  have v (n) : IsWindowDivisor S.T (Z.real (Z.pos (z (ψ (φ n))))) ((· * u (ψ (φ n))) ⁻¹' U) (X.Λ.term n V) :=
    ⟨(v n).1, (v n).2.mono fun _ e => e.trans (by classical simp only [indicator_apply, offset, u, mem_preimage, mul_assoc, inv_mul_cancel_left]; rfl)⟩
  have deg {E : ℕ → Set Z} {V} (w : ∀ n, IsWindowDivisor S.T (Z.real (Z.pos (z (ψ (φ n))))) (E n) (X.Λ.term n V)) (m : ∀ n, MeasurableSet (E n))
      (l : ∀ n, E n ⊆ zone Z B) (c : ∀ᵐ ζ, ∀ᶠ x : ℕ × Z in atTop ×ˢ 𝓝 ζ, x.2 ∈ E x.1 ↔ ζ * g ∈ U) : ddeg (X.e.div V) = ∫ ζ, U.indicator 1 (ζ * g) :=
    tendsto_nhds_unique (((passage X).tendsto_divisorDegree V).congr fun n => (w n).ddeg_eq_total_indicator (m n)) <| .mono_left
      (S.T.tendsto_total_of_continuously (B := 1) (far.congr fun _ => (Z.pos_real _).symm) (fun n => measurable_one.indicator (m n)) (fun n ζ => by by_cases i : ζ ∈ E n <;> simp [i])
        (.of_forall fun n _ h => (abs_lt.2 (l n (mem_of_indicator_ne_zero h))).le)
        (c.mono fun _ e => tendsto_nhds_of_eventually_eq (e.mono fun _ e => indicator_eq_indicator e rfl))) X.Λ.le_atTop
  have d := deg (V := V ⊓ W) (E := fun n => (· * u (ψ (φ n))) ⁻¹' U ∩ (· * g) ⁻¹' U) (fun n => X.Λ.term_inf n V W ▸ (v n).inf (w n))
    (fun _ => (m _).inter (m _)) (fun _ _ h => sub g₀ h.2)
    ((a₂.and a₁).mono fun _ e => (e.1.and (e.2.prod_inr _)).mono fun _ e => (e.1.and e.2).trans and_self_iff)
  rw [X.e.div_inf] at d
  refine (order_inf_eq p q (d.trans (deg v (fun _ => m _) (fun _ => sub (u₀ _)) a₂).symm)).symm.trans ?_
  rw [inf_comm] at d ⊢
  exact (order_inf_eq q p (d.trans (deg w (fun _ => m _) (fun _ => sub g₀) (a₁.mono fun _ e => e.prod_inr _)).symm)).trans e

end FiniteCoverTheory.Shadows.Principle
