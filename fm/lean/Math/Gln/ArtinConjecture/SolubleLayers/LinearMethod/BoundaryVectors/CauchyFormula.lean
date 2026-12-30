import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.CauchyGeometricSeries
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.Nullstellensatz
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {I X : Type} [Fintype I] {D : Disc p I X} {ρ ρ' : I → ℝ}
  [DecidableEq I]

theorem exists_bezout (h : IsRad ρ) (h' : IsRad ρ') (hlt : ∀ i, ρ i < ρ' i) {σ : Type} [Fintype σ] {f : σ → X → ℂ_[p]}
    (hf : ∀ i, f i ∈ D.hol) {δ : ℝ} (hδ : 0 < δ) (e : ∀ x ∈ box D ρ', ∃ i, δ ≤ ‖f i x‖) :
    ∃ a : σ → BanachLaurentSeries ℂ_[p] ρ, (∀ i k, a i ∈ BanachLaurentSeries.reg ℂ_[p] ρ k) ∧ ∑ i, a i * ofFun D ρ (f i) = 1 := by
  obtain ⟨Φ, hΦ⟩ := PolydiscCauchyFormula.exists_hom D h
  obtain ⟨a, k⟩ := Ideal.mem_span_range_iff_exists_fun.1 (PolydiscCauchyFormula.one_mem h hΦ h' hlt (fun i => ⟨_, hf i⟩) hδ e)
  exact ⟨fun i => a i, fun i => PolydiscCauchyFormula.reg _, by simpa [hΦ] using congrArg Subtype.val k⟩

theorem exists_bezout_zeros (h : IsRad ρ) (h' : IsRad ρ') (hlt : ∀ i, ρ i < ρ' i) {V : Type} [TopologicalSpace V]
    {f : I → X → ℂ_[p]} {v : V → X} (hf : D.IsZeros f v) {w : X → ℂ_[p]} (hw : w ∈ D.hol)
    (h0 : ∀ a, v a ∈ box D ρ' → w (v a) ≠ 0) : ∃ a : Option I → BanachLaurentSeries ℂ_[p] ρ, (∀ i k, a i ∈ BanachLaurentSeries.reg ℂ_[p] ρ k) ∧
      ∑ i, a i * ofFun D ρ (i.elim w f) = 1 :=
  let ⟨_, δ0, e⟩ := PolydiscCauchyFormula.exists_delta h' hf hw h0
  exists_bezout h h' hlt (f := fun i : Option I => i.elim w f) (Option.forall.2 ⟨hw, hf.mem⟩) δ0 e

lemma PolydiscCauchyFormula.idem_one {R O : Type} [CommRing R] [CommRing O] (Φ : R →+* O) {f : I → R} {e : R} (h : e * (e - 1) ∈ Sh.sp f)
    (o : 1 ∈ Sh.sp fun i : Option I => Φ (i.elim e f)) : 1 - Φ e ∈ Sh.sp fun i => Φ (f i) := by
  obtain ⟨a, k⟩ := Ideal.mem_span_range_iff_exists_fun.1 o
  have m : ∑ i, a (some i) * Φ (f i) ∈ Sh.sp fun i => Φ (f i) := Ideal.mem_span_range_iff_exists_fun.2 ⟨_, rfl⟩
  convert sub_mem (Ideal.mul_mem_left _ (1 - Φ e) m) (Ideal.mul_mem_left _ (a none) (map_mem_span₂ Φ h)) using 1
  simp only [Fintype.sum_option, Option.elim, map_mul, map_sub, map_one] at k ⊢; linear_combination (Φ e - 1) * k

set_option maxHeartbeats 600000 in
theorem cauchy (h : IsRad ρ) (h' : IsRad ρ') (hlt : ∀ i, ρ i < ρ' i) {V : Type} [TopologicalSpace V] {f : I → X → ℂ_[p]}
    {v : V → X} (hf : D.FractionHypotheses f v ((v ⁻¹' box D ρ').indicator 1) 1 1)
    (gap : ∀ a, v a ∈ box D ρ' → ∀ i, ‖D.T (v a) i 1‖ < ρ i) :
    ∃ c, Symbol.IsCof (BanachLaurentSeries.reg ℂ_[p] ρ) (fun i => ofFun D ρ (f i)) c ∧
      ∀ g ∈ D.hol, ∀ a, BanachLaurentSeries.pp a (ofFun D ρ g * c.det) = D.frac f v ((v ⁻¹' box D ρ').indicator 1) g 1 a := open C.Rec.Sh C.Rec.Disc in by
  obtain ⟨Φ, hΦ⟩ := PolydiscCauchyFormula.exists_hom D h
  have z := hf.zeros
  lift f to I → D.hol using z.mem
  obtain ⟨e, γ, hγ, s, val, inv, res⟩ := hf.isFrac
  lift e to D.hol using s.mem
  lift γ to D.hol using hγ
  replace val (a) : e.1 (v a) = _ := congrFun val a
  have idem : e * (e - 1) ∈ sp f := mul_sub_one e e ▸ mem_spanRange_iff_mem_ideal.2
    (z.step_unique (z.step_mul s s) s (funext fun a => by by_cases m : v a ∈ box D ρ' <;> simp [val, m]))
  have ex (i) : ∃ n > 0, ∃ w : D.hol, (∀ x, ‖w.1 x‖ ≤ ‖(p : ℂ_[p])‖ * ρ i ^ n) ∧ e * (PolydiscCauchyFormula.tt D i ^ n - w) ∈ sp f := by
    obtain ⟨r, lt, hr⟩ := (hf.compact.of_isClosed_subset (hf.smooth.isClopen_fiber 0).compl.1 subset_closure).exists_forall_le'
      (f := fun a => -‖D.T (v a) i 1‖) (z.cont i 1).norm.neg.continuousOn fun a m => neg_lt_neg (gap a (by simpa using m) i)
    obtain ⟨c, c0, c1, c2⟩ := C.Rec.Null.exists_norm (p := p) (le_max_right (-r) 0) (max_lt (neg_lt.1 lt) (h.pos i)) (h.lt i).le
    obtain ⟨n, n0, w, le, m⟩ := PolydiscCauchyFormula.exists_monic z s idem i c0 fun a o =>
      (le_neg.1 (hr a fun k => one_ne_zero (o.symm.trans ((val a).trans k)))).trans_lt (max_lt_iff.1 c1).1
    exact ⟨n, n0, w, fun x => (le x).trans (by gcongr), m⟩
  choose n n0 w le m using ex
  obtain ⟨P, hP⟩ : ∃ P : I → D.hol, ∀ i, PolydiscCauchyFormula.tt D i ^ n i - w i = P i := ⟨_, fun _ => rfl⟩
  obtain ⟨sys, K, cof, hK⟩ := PolydiscCauchyFormula.geom h n0 hP (norm_nonneg _) Div.p_lt le
  simp only [hP] at m
  obtain ⟨B, hB⟩ : ∃ B : Matrix I I D.hol, ∀ i, ∑ l, B i l * f l = e * P i := Classical.axiomOfChoice fun i => Ideal.mem_span_range_iff_exists_fun.1 (m i)
  have one : 1 - Φ e ∈ sp fun i => Φ (f i) := by
    obtain ⟨δ, δ0, k⟩ := PolydiscCauchyFormula.exists_delta h' z e.2 fun a m => by simp [val, m]
    have o := PolydiscCauchyFormula.one_mem h hΦ h' hlt (fun i : Option I => i.elim e f) δ0 fun x m => (k x m).imp (Option.forall.2 ⟨id, fun _ => id⟩)
    exact PolydiscCauchyFormula.idem_one Φ idem o
  simp only [← hΦ] at cof ⊢
  obtain ⟨c, cof, d⟩ := PolydiscCauchyFormula.exists_cof (PolydiscCauchyFormula.Tate p ρ).subtype PolydiscCauchyFormula.reg (P := fun i => Φ (P i)) (B := Φ.mapMatrix B) (g := Φ (e * γ)) cof
    (fun i => by simpa using congrArg Φ (hB i)) one (by rw [← map_sub]; exact PolydiscCauchyFormula.map_mem_span₂ Φ (mem_spanRange_iff_mem_ideal.2 (ReciprocityFractions.ofEq inv (by push_cast; ring))))
  refine ⟨c, cof, fun g hg a => ?_⟩
  have k := hf.mul_frac hg
  rw [mul_one] at k; rw [← k]
  refine PolydiscCauchyFormula.principalPart_ofFun_mul h (fun a => ?_) hg a
  rw [sub_eq_zero.1 ((map_sub ..).symm.trans (pp_eq_zero_of_mem_triv d a)), ← RingHom.map_det, ← map_mul, Subring.subtype_apply, hΦ, PolydiscCauchyFormula.principalPart_ofFun_mul h hK (e * γ * B.det).2,
    Div.res_eq (A' := D.hol.subtype.mapMatrix B) res ⟨sys, e.2, fun i j => (B i j).2, fun i => by simpa [Matrix.mulVec, dotProduct] using congrArg Subtype.val (hB i).symm⟩
      (ReciprocityFractions.ofEq (ReciprocityFractions.lmul γ.2 (mem_spanRange_iff_mem_ideal.1 idem)) (by push_cast; ring)), ← RingHom.map_det]
  rfl

end ArtinSoluble.L.Vec
