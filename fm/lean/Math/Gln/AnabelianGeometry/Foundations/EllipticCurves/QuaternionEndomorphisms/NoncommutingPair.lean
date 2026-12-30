import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.QuaternionEndomorphisms.QuaternionBasis
import Gln.AnabelianGeometry.Foundations.EllipticCurves.QuaternionEndomorphisms.DegreeMultiplicative
noncomputable section
open Classical
namespace PadicSections.G.LtL_T2_F
open PadicSections.B PadicSections.G.LocalCurveModels

def NCp : Prop := ∀ (l : ℕ) (κ K : Type) [Field κ] [Field K] [Algebra κ K] (a : κ) (ε : ℤˣ), l.Prime → CharP κ l →
  IsAlgClosed κ → PadicSections.V.IsAlgebraicOverFiniteField κ → IsAlgClosed K → IsSupersingularParameter l ε a →
  ∃ δ δ', IsRationalEndomorphism (algebraMap κ K a) (Set.range (algebraMap κ K)) δ ∧ IsRationalEndomorphism (algebraMap κ K a) (Set.range (algebraMap κ K)) δ' ∧
    δ * δ' ≠ δ' * δ

theorem quaternion_endomorphisms_of_noncommuting_pair (hQA : H.QuadraticDegreeAlgebra) (hPG : H.DegreeParallelogramLaw) (hT0 : T0) (hT1 : T1) (hKE : H.GenericPointStatement₄) (hIz : H.PointMapFibreStatement) (hE1 : E1)
    (hE2 : E2) (hE3 : E3) (hX0 : X0) (hNC : NCp) : T2 := by
  intro l κ K _ _ _ a ε hl hch hκ hfb hK hS
  have ha : IsLegendreParameter a := hS.1
  set b := algebraMap κ K a with hbdef
  have hb : IsLegendreParameter b := PadicSections.G.LegendreSpecialization.legendreParameter_map₂ _ ha
  set S : Set K := Set.range (algebraMap κ K) with hSdef
  have hSf : ((algebraMap κ K).fieldRange : Set K) = S := RingHom.coe_fieldRange _
  have hbS : b ∈ (algebraMap κ K).fieldRange := ⟨a, rfl⟩
  have h0 := hT0 K b (algebraMap κ K).fieldRange hb hbS
  rw [hSf] at h0
  obtain ⟨hR1, hRs⟩ := h0
  obtain ⟨F, _, _, u0, hGn⟩ := (hKE κ a ha).1
  obtain ⟨hFF, x, y, hxy, hadj⟩ := hGn
  obtain ⟨L, _, _, _, hXt⟩ := hX0 l κ F K hl hch hκ hfb hK hFF
  have hL : IsFunField K L := hXt.2.2.2.2.2.2.1
  obtain ⟨U0, hU0⟩ := PadicSections.G.LtL_T2_C.U0_ex hXt ha hxy
  have hRt : HasCoordsIn₂ (Set.range (algebraMap F L)) U0 := by
    intro x' y' h'
    obtain ⟨h1, h2⟩ := PadicSections.G.LtL_TR_A.co_eq hU0 h'
    exact ⟨⟨x, h1⟩, ⟨y, h2⟩⟩
  have hGK : H.IsGenericLegendrePoint b U0 := ⟨hL, _, _, hU0, PadicSections.G.LtL_T2_C.gen_top hXt hadj⟩
  obtain ⟨hNc, hv, hPb, hU⟩ := (hKE K b hb).2 L U0 hGK
  have hUL : ∀ v : PtL b L, IsNonconstantPoint b v → ∃ e : L →ₐ[K] L, H.mp b e U0 = v := fun v hv' => hU L v hv'
  have hT1' := hT1 l κ F K L hXt a ε hS U0 hRt
  have hW : ∀ δ, IsRationalEndomorphism b S δ → ∃ w : PtL b L, ∀ Q, vp b w Q = δ (vp b U0 Q) := by
    intro δ hδ
    obtain ⟨u', -, hu'⟩ := hT1'.2 δ hδ
    exact PadicSections.G.LtL_T2_D.wd_exists hE1 hE2 hL hb U0 hv δ u' hu'
  let d : AddMonoid.End (Pt b) → ℤ := fun δ => H.dg b (PadicSections.G.LtL_T2_D.PointOfEndomorphism b U0 δ)
  have hd0 : d 0 = 0 := by
    show H.dg b _ = 0
    rw [PadicSections.G.LtL_T2_D.Wf_zero hE1 hIz hL hb hv]
    unfold H.dg; rw [if_neg PadicSections.G.LtL_T2_E.not_nonconstant_zero_point]
  have hd1 : d 1 = 1 := PadicSections.G.LtL_T2_D.degree_pointOfEndomorphism_one hE1 hIz hL hb hv hE3 hNc hPb
  have hsub : ∀ x y, IsRationalEndomorphism b S x → IsRationalEndomorphism b S y → IsRationalEndomorphism b S (x - y) ∧ IsRationalEndomorphism b S (x * y) :=
    fun x y hx hy => ⟨(hRs x y hx hy).1, (hRs x y hx hy).2.1⟩
  have hdef : ∀ δ, IsRationalEndomorphism b S δ → d δ = 0 → δ = 0 := by
    intro δ hδ h0
    by_contra hne
    have := PadicSections.G.LtL_T2_D.degree_pointOfEndomorphism_pos hL hb hv hPG (hW δ hδ) hne
    exact absurd h0 (ne_of_gt this)
  have hd : ∀ x y, IsRationalEndomorphism b S x → IsRationalEndomorphism b S y → d (x * y) = d x * d y ∧ d (x + y) + d (x - y) = 2 * d x + 2 * d y ∧
      (d x = 0 → x = 0) := by
    intro x y hx hy
    refine ⟨?_, PadicSections.G.LtL_T2_D.dg_wf_parallelogram hE1 hIz hL hb hv hPG (hW x hx) (hW y hy), hdef x hx⟩
    by_cases hx0 : x = 0
    · subst hx0; simp [hd0]
    by_cases hy0 : y = 0
    · subst hy0; simp [hd0]
    exact PadicSections.G.LtL_T2_E.degree_pointOfEndomorphism_mul hE1 hIz hL hb hv hUL hPG (by simpa [d, PadicSections.G.LtL_T2_D.Wf_one hE1 hIz hL hb hv] using hd1)
      (hW x hx) (hW y hy) hx0 hy0
  have hne1 : ∃ P : Pt b, P ≠ 0 := by
    have := PadicSections.G.LtL_T2_C.pt_infinite hb
    exact exists_ne 0
  have hdom : ∀ x y, IsRationalEndomorphism b S x → IsRationalEndomorphism b S y → x * y = 0 → x = 0 ∨ y = 0 := by
    intro x y hx hy h
    by_contra hc
    replace hc := not_or.mp hc
    have sx := ((hRs x x hx hx).2.2 hc.1).1
    have sy := ((hRs y y hy hy).2.2 hc.2).1
    obtain ⟨P, hP⟩ := hne1
    obtain ⟨Q, hQ⟩ := (sx.comp sy) P
    apply hP
    rw [← hQ]
    show (x * y) Q = 0
    rw [h]; rfl
  obtain ⟨δ1, δ2, h1, h2, h12⟩ := hNC l κ K a ε hl hch hκ hfb hK hS
  obtain ⟨I, J, m, n, hI, hJ, hIJ, hm, hn, hII, hJJ, hrep⟩ :=
    PadicSections.G.LtL_T2_B.exists_quaternion_basis_up_to_multiple hQA (IsRationalEndomorphism b S) hR1 hsub hdom d hd1 hd ⟨δ1, δ2, h1, h2, h12⟩
  refine ⟨⟨I, J, hI, hJ, hIJ, ⟨m, n, hm, hn, hII, hJJ⟩, hrep⟩, ?_⟩
  have hdi := PadicSections.G.LtL_T2_B.degree_intCast_eq_sq (IsRationalEndomorphism b S) hR1 hsub d hd1 (fun x y hx hy => (hd x y hx hy).2.1)
  have hchar : ∀ N : ℤ, N ≠ 0 → (N : AddMonoid.End (Pt b)) ≠ 0 := by
    intro N hN h
    have := hdi N
    rw [h, hd0] at this
    exact hN (pow_eq_zero_iff two_ne_zero |>.mp this.symm)
  exact PadicSections.G.LtL_T2_B.clause2 (IsRationalEndomorphism b S) hR1 hsub hdom hchar I J m n hIJ hII hJJ hI hJ hrep

end PadicSections.G.LtL_T2_F
