import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IntegralWittVectors.FrameChange

namespace AbsoluteGrothendieck.WittFrames.FrameDescent₂
noncomputable section
open WittVector AbsoluteGrothendieck.WittFrames.IntegralWittVectors
variable {p : ℕ} [Fact p.Prime]

theorem lift_range {E K : Type} [CommRing E] [CommRing K] (j : E →+* K) {h : ℕ}
    {M : Matrix (Fin h) (Fin h) (WittVector p K)} (hM : MatrixEntriesInSubring (WittSubringOfCoeffs p j.range) M) :
    ∃ e : Matrix (Fin h) (Fin h) (WittVector p E), e.map (WittVector.map j) = M := by
  have : ∀ (a b : Fin h) (n : ℕ), ∃ x : E, j x = (M a b).coeff n := fun a b n => mem_wittSubringOfCoeffs.1 (hM a b) n
  choose x hx using this
  refine ⟨Matrix.of fun a b => WittVector.mk p (x a b), Matrix.ext fun a b => ?_⟩
  ext n
  rw [Matrix.map_apply, map_coeff]; exact hx a b n

theorem map_mem_range {E K : Type} [CommRing E] [CommRing K] (j : E →+* K) {h : ℕ}
    (e : Matrix (Fin h) (Fin h) (WittVector p E)) : MatrixEntriesInSubring (WittSubringOfCoeffs p j.range) (e.map (WittVector.map j)) :=
  fun a b => mem_wittSubringOfCoeffs.2 fun n => ⟨(e a b).coeff n, rfl⟩

theorem lift_trunc {K : Type} [CommRing K] {S : Subring K} {ν h : ℕ}
    {M : Matrix (Fin h) (Fin h) (WittVector p K)} (hM : MatrixEntriesInSubring (WittSubringOfLowCoeffs p S ν) M) :
    ∃ e : Matrix (Fin h) (Fin h) (WittVector p K), MatrixEntriesInSubring (WittSubringOfCoeffs p S) e ∧ e.map (truncate ν) = M.map (truncate ν) := by
  have : ∀ a b : Fin h, ∃ y : WittVector p K, y ∈ WittSubringOfCoeffs p S ∧ truncate ν y = truncate ν (M a b) :=
    fun a b => hM a b
  choose y hy1 hy2 using this
  exact ⟨Matrix.of y, hy1, Matrix.ext hy2⟩

theorem exists_ppow_smul {K : Type} [CommRing K] [CharP K p] [PerfectRing K p] {ν h : ℕ}
    {M N : Matrix (Fin h) (Fin h) (WittVector p K)} (H : M.map (truncate ν) = N.map (truncate ν)) :
    ∃ Y : Matrix (Fin h) (Fin h) (WittVector p K), M = N + (p : WittVector p K) ^ ν • Y := by
  have : ∀ a b : Fin h, ∃ y : WittVector p K, M a b - N a b = (p : WittVector p K) ^ ν * y := fun a b =>
    exists_ppow_mul ν _ (le_coeff_eq_iff_le_sub_coeff_eq_zero.1 ((map_trunc_eq_iff ν M N).1 H a b))
  choose y hy using this
  refine ⟨Matrix.of y, Matrix.ext fun a b => ?_⟩
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← hy, add_sub_cancel]

theorem trunc_add_ppow {K : Type} [CommRing K] [CharP K p] (ν : ℕ) {h : ℕ}
    (N Y : Matrix (Fin h) (Fin h) (WittVector p K)) :
    (N + (p : WittVector p K) ^ ν • Y).map (truncate ν) = N.map (truncate ν) :=
  Matrix.ext fun a b => by
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
      trunc_ppow_mul, add_zero]

theorem cc_of_trunc {K : Type} [CommRing K] {ν h : ℕ} {M N : Matrix (Fin h) (Fin h) (WittVector p K)}
    (H : M.map (truncate (ν + 1)) = N.map (truncate (ν + 1))) :
    M.map (constantCoeff : WittVector p K →+* K) = N.map (constantCoeff : WittVector p K →+* K) :=
  Matrix.ext fun a b => (map_trunc_eq_iff _ M N).1 H a b 0 (Nat.succ_pos ν)

theorem norm_det_eq_one {K : Type} [NormedField K] [IsUltrametricDist K] {h : ℕ}
    {u v : Matrix (Fin h) (Fin h) K} (hu : IsIntegralMatrix u) (hv : IsIntegralMatrix v) (huv : u * v = 1) : ‖u.det‖ = 1 := by
  have h1 : ‖u.det‖ ≤ 1 := (intF_iff.1 hu).det
  have h2 : ‖v.det‖ ≤ 1 := (intF_iff.1 hv).det
  have h3 : ‖u.det‖ * ‖v.det‖ = 1 := by rw [← norm_mul, ← Matrix.det_mul, huv, Matrix.det_one, norm_one]
  nlinarith [norm_nonneg u.det, norm_nonneg v.det]

theorem exists_isWittFrame_lowCoeffs_one (hK : WittFrameKeyStatement p) (hD : DescentModP) {E : Type} [Field E] [IsAlgClosed E] {K : Type}
    [NormedField K] [CharP K p] (j : E →+* K) {h : ℕ}
    {μ : ℕ → WittVector p K} {ξ : WittVector p K} {g gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p K)}
    {f : Matrix (Fin h) (Fin h) (WittVector p K)} (hB : Big K) (hR : ResOnto j) (S : Sys p μ ξ g gi)
    (hfix : ∀ i : K →+* K, Aut j i → ∀ l : ℕ, (gi l).map (WittVector.map i) = gi l) (hf : Fr p gi f) :
    ∃ f₁ : Matrix (Fin h) (Fin h) (WittVector p K), Fr p gi f₁ ∧ MatrixEntriesInSubring (WittSubringOfLowCoeffs p j.range 1) f₁ := by
  classical
  haveI := hB.ultra
  obtain ⟨fi, hfi⟩ := fr_inv hf
  obtain ⟨k1, k2⟩ := hK E K j h μ ξ g gi f fi hB hR S hfix hf hfi
  set c : WittVector p K →+* K := constantCoeff with hc
  have hm : ∀ (i : K →+* K) (M : Matrix (Fin h) (Fin h) (WittVector p K)),
      (M.map (WittVector.map i)).map c = (M.map c).map i := fun i M => rfl
  have e1 : ∀ i : K →+* K, fi.map c * (f.map c).map i = (fi * f.map (WittVector.map i)).map c := fun i => by
    rw [Matrix.map_mul, hm]
  have e2 : ∀ i : K →+* K, (fi.map c).map i * f.map c = (fi.map (WittVector.map i) * f).map c := fun i => by
    rw [Matrix.map_mul, hm]
  have hfc : f.map c * fi.map c = 1 := by rw [← Matrix.map_mul, hfi, Matrix.map_one _ c.map_zero c.map_one]
  obtain ⟨e, ei, he, u1, u2⟩ := hD E K j h (f.map c) (fi.map c) hB hR hfc
    (fun i hi => ⟨by rw [e1]; exact fun a b => (k1 i hi).1 a b 0, by rw [e2]; exact fun a b => (k1 i hi).2 a b 0⟩)
    (fun a b => by
      obtain ⟨T, hT⟩ := k2 0 a b
      refine ⟨T.image fun t => t + c ((1 : Matrix (Fin h) (Fin h) (WittVector p K)) a b), fun i hi => ?_⟩
      obtain ⟨t, ht, ht'⟩ := hT i hi
      refine ⟨_, Finset.mem_image_of_mem _ ht, ?_⟩
      rw [e1, Matrix.map_apply]
      change ‖c ((fi * f.map (WittVector.map i)) a b - (1 : Matrix (Fin h) (Fin h) (WittVector p K)) a b) - t‖ < 1 at ht'
      rw [map_sub, sub_sub, add_comm] at ht'
      exact ht')
  have hu : ((fi.map c * e.map j).map (teichmuller p)).map c = fi.map c * e.map j := rfl
  refine ⟨f * (fi.map c * e.map j).map (teichmuller p), fr_mul hf (fun a b => teichmuller_mem_wittSubringOfCoeffs (u1 a b)) ?_, ?_⟩
  · rw [det_coeff_zero, ← hc, hu]
    refine norm_det_eq_one u1 u2 ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (e.map j), ← Matrix.map_mul, he,
      Matrix.map_one _ j.map_zero j.map_one, Matrix.one_mul]
    exact mul_eq_one_comm.1 hfc
  · intro a b
    refine mem_wittSubringOfLowCoeffs.2 fun n hn => ?_
    obtain rfl : n = 0 := by omega
    have : (f * (fi.map c * e.map j).map (teichmuller p)).map c = e.map j := by
      rw [Matrix.map_mul, hu, ← Matrix.mul_assoc, hfc, Matrix.one_mul]
    exact ⟨e a b, (congrFun (congrFun this a) b).symm⟩

end
end AbsoluteGrothendieck.WittFrames.FrameDescent₂
