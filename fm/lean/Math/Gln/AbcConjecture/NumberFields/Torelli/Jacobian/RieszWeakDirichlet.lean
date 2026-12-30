import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.RieszWeakDirichlet.ChartCoefficient
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.RieszWeakDirichlet.LocallyIntegrable
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.RieszWeakDirichlet.RealProjection

noncomputable section

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff
open Abel.ChartCoefficient Abel.RealProjection Abel.LocallyIntegrable

section Parts
variable {S : Surf} [UptoEnergy]

private lemma integral_del_mul_delBar_comm {u u' : S.C → ℂ} (hu : S.IsSmoothEverywhere 0 0 u) (hu' : S.IsSmoothEverywhere 0 0 u') :
    S.int (fun P => S.del 0 u' P * S.delBar₂ 0 u P) = S.int (fun P => S.delBar₂ 0 u' P * S.del 0 u P) := by
  have h1 := S.integral_mul_delBar (a := S.del 0 u') (b := u) (p := 1) (fun P => ((hu' P).del).surfaceContDiffAt_of_smoothAt 1)
    (fun P => by rw [sub_self]; exact (hu P).surfaceContDiffAt_of_smoothAt 1)
  have h2 := S.int_mul_del (a := S.delBar₂ 0 u') (b := u) (q := 1) (fun P => ((hu' P).delBar_smoothAt).surfaceContDiffAt_of_smoothAt 1)
    (fun P => by rw [sub_self]; exact (hu P).surfaceContDiffAt_of_smoothAt 1)
  simp only [sub_self] at h1 h2
  rw [h1, h2]
  congr 2
  funext P
  rw [S.del_delBar_eq_laplacian ((hu' P).surfaceContDiffAt_of_smoothAt 2)]
  rfl

private lemma int_closed {u a' b' : S.C → ℂ} (hu : S.IsSmoothEverywhere 0 0 u) (hc : S.IsClosedForm a' b') :
    S.int (fun P => b' P * S.del 0 u P) = S.int (fun P => a' P * S.delBar₂ 0 u P) := by
  obtain ⟨ha, hb, he⟩ := hc
  have h1 := S.integral_mul_delBar (a := a') (b := u) (p := 1) (fun P => (ha P).surfaceContDiffAt_of_smoothAt 1)
    (fun P => by rw [sub_self]; exact (hu P).surfaceContDiffAt_of_smoothAt 1)
  have h2 := S.int_mul_del (a := b') (b := u) (q := 1) (fun P => (hb P).surfaceContDiffAt_of_smoothAt 1)
    (fun P => by rw [sub_self]; exact (hu P).surfaceContDiffAt_of_smoothAt 1)
  simp only [sub_self] at h1 h2
  rw [h1, h2, he]

private lemma int_split {u ν a₀ b₀ : S.C → ℂ} (hu : S.IsSmoothEverywhere 0 0 u) (ha : S.IsSmoothEverywhere 1 0 a₀) (hb : S.IsSmoothEverywhere 0 1 b₀)
    (hν : ν = S.delBar₂ 1 a₀ + S.del 1 b₀) :
    S.int (fun P => ν P * u P) =
      -S.int (fun P => a₀ P * S.delBar₂ 0 u P) - S.int (fun P => b₀ P * S.del 0 u P) := by
  have h1 := S.integral_mul_delBar (a := a₀) (b := u) (p := 1) (fun P => (ha P).surfaceContDiffAt_of_smoothAt 1)
    (fun P => by rw [sub_self]; exact (hu P).surfaceContDiffAt_of_smoothAt 1)
  have h2 := S.int_mul_del (a := b₀) (b := u) (q := 1) (fun P => (hb P).surfaceContDiffAt_of_smoothAt 1)
    (fun P => by rw [sub_self]; exact (hu P).surfaceContDiffAt_of_smoothAt 1)
  simp only [sub_self] at h1 h2
  rw [h1, h2, hν, neg_neg, sub_neg_eq_add, ← S.int_add]
  · congr 1; funext P; simp only [Pi.add_apply]; ring
  · exact S.areaIntegrable_of_surfaceContDiffAt fun P => (((ha P).delBar_smoothAt).mul (hu P)).surfaceContDiffAt_of_smoothAt 0
  · exact S.areaIntegrable_of_surfaceContDiffAt fun P => (((hb P).del).mul (hu P)).surfaceContDiffAt_of_smoothAt 0

end Parts

private def emb (S : Surf) (a : S.C → ℂ) : Lp ℂ 2 S.area :=
  open Classical in if h : MemLp (baseCoeff S 1 0 a) 2 S.area then h.toLp _ else 0

private lemma memLp_baseCoeff {S : Surf} {a : S.C → ℂ} (h : ∀ P, S.SurfaceContDiffAt 0 1 0 a P) :
    MemLp (baseCoeff S 1 0 a) 2 S.area := by
  obtain ⟨A, hA⟩ := bounded_baseCoeff_one_zero h
  exact MemLp.of_bound (aestronglyMeasurable_baseCoeff h) A (ae_of_all _ hA)

private lemma emb_ae {S : Surf} {a : S.C → ℂ} (h : ∀ P, S.SurfaceContDiffAt 0 1 0 a P) :
    (emb S a : S.C → ℂ) =ᵐ[S.area] baseCoeff S 1 0 a := by
  have h' := memLp_baseCoeff h
  simp only [emb, h', ↓reduceDIte]
  exact MemLp.coeFn_toLp _

private lemma inner_emb_left {S : Surf} {a : S.C → ℂ} (h : ∀ P, S.SurfaceContDiffAt 0 1 0 a P)
    (f : Lp ℂ 2 S.area) :
    ⟪emb S a, f⟫_ℂ = ∫ P, conj (baseCoeff S 1 0 a P) * f P ∂S.area := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [emb_ae h] with P hP
  rw [hP, RCLike.inner_apply, mul_comm]

private lemma inner_emb {S : Surf} {a a' : S.C → ℂ} (h : ∀ P, S.SurfaceContDiffAt 0 1 0 a P)
    (h' : ∀ P, S.SurfaceContDiffAt 0 1 0 a' P) :
    ⟪emb S a, emb S a'⟫_ℂ = S.int (fun P => a' P * conj (a P)) := by
  rw [inner_emb_left h, Surf.int]
  refine integral_congr_ae ?_
  filter_upwards [emb_ae h'] with P hP
  rw [hP, dens_mul, baseCoeff_conj, mul_comm]

theorem Abel.riesz_proof [UptoEnergy] : TopExact → Riesz := by
  intro hT S ν hν h0 hre
  obtain ⟨a₀, b₀, ha₀, hb₀, hab⟩ := hT S ν hν h0
  have hdelck : ∀ u, S.IsSmoothEverywhere 0 0 u → ∀ P, S.SurfaceContDiffAt 0 1 0 (S.del 0 u) P :=
    fun u hu P => ((hu P).del).surfaceContDiffAt_of_smoothAt 0
  have hconj : ∀ u : S.C → ℂ, (∀ P, (u P).im = 0) →
      S.delBar₂ 0 u = fun P => conj (S.del 0 u P) := by
    intro u hu
    funext P
    have e : u = fun Q => conj (u Q) := funext fun Q => (Complex.conj_eq_iff_im.mpr (hu Q)).symm
    conv_lhs => rw [e]
    exact S.delBar_conj
  let X : Set (Lp ℂ 2 S.area) :=
    {x | ∃ u, S.IsSmoothEverywhere 0 0 u ∧ (∀ P, (u P).im = 0) ∧ x = emb S (S.del 0 u)}
  have hX : ∀ x ∈ X, ∀ y ∈ X, (⟪x, y⟫_ℂ).im = 0 := by
    rintro _ ⟨u, hu, hur, rfl⟩ _ ⟨u', hu', hur', rfl⟩
    rw [inner_emb (hdelck u hu) (hdelck u' hu')]
    apply Complex.conj_eq_iff_im.mp
    rw [← S.int_conj]
    have e1 : (fun P => conj (S.del 0 u' P * conj (S.del 0 u P))) =
        fun P => S.delBar₂ 0 u' P * S.del 0 u P := by
      rw [hconj u' hur']
      funext P
      simp
    have e2 : (fun P => S.del 0 u' P * conj (S.del 0 u P)) =
        fun P => S.del 0 u' P * S.delBar₂ 0 u P := by
      rw [hconj u hur]
    rw [e1, e2, integral_del_mul_delBar_comm hu hu']
  have hgck : ∀ P, S.SurfaceContDiffAt 0 1 0 (fun Q => a₀ Q + conj (b₀ Q)) P :=
    fun P => ((ha₀ P).surfaceContDiffAt_of_smoothAt 0).add ((hb₀ P).surfaceContDiffAt_of_smoothAt 0).conj
  obtain ⟨w, hw1, hw2⟩ := exists_real_projection X (emb S fun Q => a₀ Q + conj (b₀ Q)) hX
  set a : S.C → ℂ := fun P => (w : S.C → ℂ) P / S.jac (S.loc (S.base P)) (chartAt ℂ (S.base P) P)
    with ha_def
  have hbc : ∀ P, baseCoeff S 1 0 a P = (w : S.C → ℂ) P := by
    intro P
    obtain ⟨hne, he⟩ := baseCoeff_eq S a P
    rw [he, ha_def]
    exact div_mul_cancel₀ _ hne
  have hdens : ∀ b, S.dens (fun Q => a Q * b Q) = fun P => (w : S.C → ℂ) P * baseCoeff S 0 1 b P := by
    intro b
    funext P
    rw [dens_mul, hbc]
  have hwi : Integrable (w : S.C → ℂ) S.area := (Lp.memLp w).integrable one_le_two
  have hint : ∀ b, (∀ P, S.SurfaceContDiffAt 0 0 1 b P) → S.AreaIntegrable fun P => a P * b P := by
    intro b hb
    obtain ⟨A, hA⟩ := bounded_baseCoeff_zero_one hb
    show Integrable (S.dens _) S.area
    rw [hdens]
    exact hwi.mul_bdd (aestronglyMeasurable_baseCoeff hb) (ae_of_all _ hA)
  have hreal : ∀ u, S.IsSmoothEverywhere 0 0 u → (∀ P, (u P).im = 0) →
      S.int (fun P => a P * S.delBar₂ 0 u P) = -S.int fun P => ν P * u P := by
    intro u hu hur
    have hx : emb S (S.del 0 u) ∈ X := ⟨u, hu, hur, rfl⟩
    have h1 : S.int (fun P => a P * S.delBar₂ 0 u P) = ⟪emb S (S.del 0 u), w⟫_ℂ := by
      rw [inner_emb_left (hdelck u hu), Surf.int, hdens, hconj u hur]
      congr 1
      funext P
      dsimp only
      rw [baseCoeff_conj]
      ring
    have h2 : S.int (fun P => (a₀ P + conj (b₀ P)) * conj (S.del 0 u P)) =
        S.int (fun P => a₀ P * S.delBar₂ 0 u P) + conj (S.int fun P => b₀ P * S.del 0 u P) := by
      rw [← S.int_conj, ← S.int_add, hconj u hur]
      · congr 1
        funext P
        simp only [map_mul]
        ring
      · exact S.areaIntegrable_of_surfaceContDiffAt fun P => ((ha₀ P).mul (hu P).delBar_smoothAt).surfaceContDiffAt_of_smoothAt 0
      · exact (S.areaIntegrable_of_surfaceContDiffAt fun P => ((hb₀ P).mul (hu P).del).surfaceContDiffAt_of_smoothAt 0).conj
    have hr : (S.int fun P => ν P * u P).im = 0 :=
      S.int_im_eq_zero fun P => by simp [Complex.mul_im, hre P, hur P]
    rw [h1, hw1 _ hx, inner_emb (hdelck u hu) hgck, h2]
    rw [int_split hu ha₀ hb₀ hab] at hr ⊢
    apply Complex.ext <;>
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.conj_re,
        Complex.neg_re, Complex.sub_re, Complex.neg_im, Complex.sub_im] at hr ⊢ <;> linarith
  have hweak : ∀ u, S.IsSmoothEverywhere 0 0 u →
      S.int (fun P => a P * S.delBar₂ 0 u P) = -S.int fun P => ν P * u P := by
    intro u hu
    set u₁ : S.C → ℂ := fun P => ((u P).re : ℂ) with hu₁_def
    set u₂ : S.C → ℂ := fun P => ((u P).im : ℂ) with hu₂_def
    have hu₁ : S.IsSmoothEverywhere 0 0 u₁ := by
      intro P
      have e : u₁ = fun Q => (1 / 2 : ℂ) * (u Q + conj (u Q)) := by
        funext Q
        rw [Complex.add_conj]
        push_cast
        ring
      rw [e]
      exact ((hu P).add (hu P).conj).const_mul _
    have hu₂ : S.IsSmoothEverywhere 0 0 u₂ := by
      intro P
      have e : u₂ = fun Q => (-I / 2 : ℂ) * (u Q - conj (u Q)) := by
        funext Q
        rw [Complex.sub_conj]
        apply Complex.ext <;> simp [hu₂_def]
        ring
      rw [e]
      exact ((hu P).sub (hu P).conj).const_mul _
    have hsplit : u = fun P => u₁ P + I * u₂ P := by
      funext P
      simp only [hu₁_def, hu₂_def]
      rw [mul_comm]
      exact (Complex.re_add_im (u P)).symm
    have hνi : ∀ v : S.C → ℂ, S.IsSmoothEverywhere 0 0 v → S.AreaIntegrable fun P => ν P * v P :=
      fun v hv => S.areaIntegrable_of_surfaceContDiffAt fun P => ((hν P).mul (hv P)).surfaceContDiffAt_of_smoothAt 0
    have hai : ∀ v : S.C → ℂ, S.IsSmoothEverywhere 0 0 v → S.AreaIntegrable fun P => a P * S.delBar₂ 0 v P :=
      fun v hv => hint _ fun P => ((hv P).delBar_smoothAt).surfaceContDiffAt_of_smoothAt 0
    have hL : S.int (fun P => a P * S.delBar₂ 0 u P) =
        S.int (fun P => a P * S.delBar₂ 0 u₁ P) + I * S.int (fun P => a P * S.delBar₂ 0 u₂ P) := by
      rw [← S.int_const_mul, ← S.int_add (hai u₁ hu₁) ((hai u₂ hu₂).const_mul I)]
      congr 1
      funext P
      rw [hsplit, S.delBar_add ((hu₁ P).surfaceContDiffAt_of_smoothAt 1) (((hu₂ P).const_mul I).surfaceContDiffAt_of_smoothAt 1), S.delBar_const_mul]
      ring
    have hR : S.int (fun P => ν P * u P) =
        S.int (fun P => ν P * u₁ P) + I * S.int (fun P => ν P * u₂ P) := by
      rw [← S.int_const_mul, ← S.int_add (hνi u₁ hu₁) ((hνi u₂ hu₂).const_mul I)]
      congr 1
      funext P
      rw [hsplit]
      ring
    rw [hL, hR, hreal u₁ hu₁ (fun P => by simp [hu₁_def]), hreal u₂ hu₂ (fun P => by simp [hu₂_def])]
    ring
  have hcl : ∀ a' b', S.IsClosedForm a' b' →
      (S.int fun P => a P * b' P) = S.int fun P => conj (a P) * a' P := by
    intro a' b' hc
    have hck1 : ∀ P, S.SurfaceContDiffAt 0 1 0 (fun Q => conj (b' Q)) P := fun P => ((hc.2.1 P).surfaceContDiffAt_of_smoothAt 0).conj
    have hck2 : ∀ P, S.SurfaceContDiffAt 0 1 0 a' P := fun P => (hc.1 P).surfaceContDiffAt_of_smoothAt 0
    let Φ : Lp ℂ 2 S.area →L[ℝ] ℂ :=
      (innerSL ℂ (emb S fun Q => conj (b' Q))).restrictScalars ℝ -
        Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ (emb S a')).restrictScalars ℝ)
    have hΦ : ∀ f, Φ f = ⟪emb S (fun Q => conj (b' Q)), f⟫_ℂ - conj ⟪emb S a', f⟫_ℂ := fun f => rfl
    have hw : ⟪emb S (fun Q => conj (b' Q)), w⟫_ℂ = conj ⟪emb S a', w⟫_ℂ := by
      rw [← sub_eq_zero, ← hΦ]
      refine hw2 Φ ?_
      rintro _ ⟨u, hu, hur, rfl⟩
      refine (hΦ _).trans ?_
      rw [inner_emb hck1 (hdelck u hu), inner_emb hck2 (hdelck u hu), ← S.int_conj, sub_eq_zero]
      have e1 : (fun P => S.del 0 u P * conj (conj (b' P))) = fun P => b' P * S.del 0 u P := by
        funext P
        simp [mul_comm]
      have e2 : (fun P => conj (S.del 0 u P * conj (a' P))) = fun P => a' P * S.delBar₂ 0 u P := by
        rw [hconj u hur]
        funext P
        simp [mul_comm]
      rw [e1, e2, int_closed hu hc]
    rw [inner_emb_left hck1, inner_emb_left hck2, ← integral_conj] at hw
    have eR : S.dens (fun Q => conj (a Q) * a' Q) =
        fun P => conj (conj (baseCoeff S 1 0 a' P) * (w : S.C → ℂ) P) := by
      funext P
      rw [show (fun Q => conj (a Q) * a' Q) = fun Q => a' Q * conj (a Q) from
        funext fun Q => mul_comm _ _, dens_mul, baseCoeff_conj, hbc]
      simp [mul_comm]
    have eL : S.dens (fun Q => a Q * b' Q) =
        fun P => conj (baseCoeff S 1 0 (fun Q => conj (b' Q)) P) * (w : S.C → ℂ) P := by
      rw [hdens]
      funext P
      rw [← baseCoeff_conj]
      simp [mul_comm]
    unfold Surf.int
    rw [eL, eR]
    exact hw
  exact ⟨a, fun ψ U hψ => locallyIntegrableOn_pull (fun b hb => hint b fun P => (hb P).surfaceContDiffAt_of_smoothAt 0) hψ,
    fun b hb => hint b fun P => (hb P).surfaceContDiffAt_of_smoothAt 0, hweak, hcl⟩

end AbcNumberFields.Torelli
