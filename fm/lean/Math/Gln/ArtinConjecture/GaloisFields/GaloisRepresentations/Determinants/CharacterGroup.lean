import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.InducedDeterminant
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MonomialFamilies.VirtualDeterminants
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Traces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.LocalEquality
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DeterminantCharacterGroup
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

theorem det_trace {m : ℕ} (hm : m = 1) (B : Matrix (Fin m) (Fin m) ℂ) : B.det = B.trace := by
  subst hm
  simp [Matrix.trace]

section fam
variable {F : Type} [Field F] [NumberField F]

theorem det_tensor_rank_one {c c' η : Fam F} (h : IsTensorFamily₃ c c' η) (hc : c.n = 1) (hc' : c'.n = 1) (he : η.n = 1) (v : RamanujanSelberg.Pl F)
    (w : (lf v).W) : ((η.fin v).ρ w).det = ((c.fin v).ρ w).det * ((c'.fin v).ρ w).det := by
  rw [det_trace he, det_trace hc, det_trace hc']
  exact congrFun (ArtinGaloisProofs.e_ranks.trace_of_isTensor (h.1 v)) w

theorem det_eq_of_family_iso₂ {φ ψ : Fam F} (h : φ.n = ψ.n)
    (hi : ∀ v, (h ▸ φ.fin v : WD (lf v) ψ.n).Iso (ψ.fin v)) (v : RamanujanSelberg.Pl F) (w : (lf v).W) :
    ((φ.fin v).ρ w).det = ((ψ.fin v).ρ w).det := by
  obtain ⟨n, fin, re, co, q1, q2, q3⟩ := φ
  change n = ψ.n at h
  subst h
  obtain ⟨g, -, hg⟩ := hi v
  exact (ArtinGaloisProofs.DeterminantEqualityAllPlaces.det_conj _ _ g (hg w)).symm

def DetEqCharMulNormPow (φ c : Fam F) (t : ℝ) : Prop :=
  (∀ v w, ((φ.fin v).ρ w).det = LocalCorrespondence.LF.nrm (t : ℂ) w * ((c.fin v).ρ w).det) ∧
  (∀ w hw, detReal (φ.re w hw) = ((detReal (c.re w hw)).1, (detReal (c.re w hw)).2 + t)) ∧
  ∀ w hw, detComplex (φ.co w hw) = detComplex (c.co w hw) + (0, (t : ℂ))

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem sum_one (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : Main) {f : RamanujanSelberg.Form F} {x : ℝ} {θ ω : Fam F} (hn : f.n = 1)
    (hθn : θ.n = 1) (hθ : OfForm r f θ) (hd : ∀ v, WD.IsSum (fun _ : Fin 1 => θ.fin v) (fun _ => (x : ℂ)) (ω.fin v))
    (hr : ∀ w hw, ω.re w hw = (θ.re w hw).map fun c => (c.1, c.2 + x))
    (hc : ∀ w hw, ω.co w hw = (θ.co w hw).map fun c => (c.1, c.2 + (x : ℂ))) : DetEqCharMulNormPow ω θ x := by
  obtain ⟨-, oR, oC⟩ := hM.compOne a ε r hL F f θ hn hθ
  refine ⟨fun v w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨hd', j, hj, hw'⟩ := hd v
    refine ArtinGaloisProofs.DeterminantEqualityAllPlaces.det_eq_mul_det_of_intertwine_size_one _ _ (j 0) _ (by simpa using hd') hθn ?_ ((hw' 0).2 w)
    rw [eq_top_iff, ← hj]
    exact iSup_le fun i => by rw [Fin.eq_zero i]
  · obtain ⟨e, u, h, -⟩ := oR w hw
    rw [hr, h]
    simp [detReal, add_comm]
  · obtain ⟨k, u, h, -⟩ := oC w hw
    rw [hc, h]
    simp [detComplex]

theorem exists_rank_one_form_of_detOK (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : Main) {φ : Fam F} (h : HasAutomorphicDeterminant r φ) :
    ∃ (f : RamanujanSelberg.Form F) (t : ℝ) (c : Fam F), f.n = 1 ∧ c.n = 1 ∧ OfForm r f c ∧ DetEqCharMulNormPow φ c t := by
  obtain ⟨⟨k, f, x⟩, ω, h1, ⟨θ, hθ, hsum, hre, hco⟩, e1, e2, e3⟩ := h
  change ∑ i, (f i).n = 1 at h1
  have hk : k = 1 := by
    refine le_antisymm ?_ ?_
    · calc k = ∑ _i : Fin k, 1 := by simp
        _ ≤ ∑ i, (f i).n := Finset.sum_le_sum fun i _ => (f i).pos
        _ = 1 := h1
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h1
      · exact hk
  subst hk
  have hn : (f 0).n = 1 := by simpa using h1
  obtain ⟨hd, -⟩ := hθ 0
  have hθn : (θ 0).n = 1 := hd.symm.trans hn
  obtain ⟨r1, r2, r3⟩ := sum_one (ω := ω) (x := x 0) hL hM hn hθn (hθ 0)
    (fun v => by
      obtain ⟨hd', j, hj, hw⟩ := hsum v
      refine ⟨by simpa using hd', fun _ => j 0, ?_, fun _ => hw 0⟩
      rw [← hj]
      exact iSup_congr fun i => by rw [Fin.eq_zero i])
    (fun w hw => by simpa using hre w hw) (fun w hw => by simpa using hco w hw)
  exact ⟨f 0, x 0, θ 0, hn, hθn, hθ 0, fun v w => (e1 v w).trans (r1 v w), fun w hw => (e2 w hw).trans (r2 w hw),
    fun w hw => (e3 w hw).trans (r3 w hw)⟩

theorem detOK_of_rank_one_form (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : Main) (hO : OpsEx) {φ c : Fam F} {f : RamanujanSelberg.Form F} {t : ℝ} (hn : f.n = 1)
    (hc : OfForm r f c) (h : DetEqCharMulNormPow φ c t) : HasAutomorphicDeterminant r φ := by
  have hs := ArtinGaloisProofs.DeterminantEqualityAllPlaces.sph_of hc
  obtain ⟨-, -, -, -, -, E6⟩ := hO a ε r hL F F
  obtain ⟨ω, hω⟩ := (hM.comp a ε r hL F ⟨1, fun _ => f, fun _ => t⟩ (fun _ => hs)).1
  obtain ⟨θ, hθ, hsum, hre, hco⟩ := id hω
  obtain ⟨hd, -⟩ := hθ 0
  have hθn : (θ 0).n = 1 := hd.symm.trans hn
  obtain ⟨r1, r2, r3⟩ := sum_one (ω := ω) (x := t) hL hM hn hθn (hθ 0)
    (fun v => by
      obtain ⟨hd', j, hj, hw⟩ := hsum v
      refine ⟨by simpa using hd', fun _ => j 0, ?_, fun _ => hw 0⟩
      rw [← hj]
      exact iSup_congr fun i => by rw [Fin.eq_zero i])
    (fun w hw => by simpa using hre w hw) (fun w hw => by simpa using hco w hw)
  obtain ⟨⟨hI1, hI2⟩, hh, hiso⟩ :=
    ((hM.comp a ε r hL F (single f) (fun _ => hs)).2 (θ 0) ((E6 f (θ 0)).2 (hθ 0))).2.2.2 c ((E6 f c).2 hc)
  obtain ⟨g1, g2, g3⟩ := h
  refine ⟨⟨1, fun _ => f, fun _ => t⟩, ω, by simp [RamanujanSelberg.RealIsobaricSum.rank, hn], hω, fun v w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [g1, r1, det_eq_of_family_iso₂ hh hiso]
  · rw [g2, r2, hI1]
  · rw [g3, r3, hI2]

theorem mul (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : Main) (hB : Base) (hO : OpsEx) {f g : RamanujanSelberg.Form F} {c d : Fam F} (hf : f.n = 1)
    (hg : g.n = 1) (hc : OfForm r f c) (hd : OfForm r g d) :
    ∃ (k : RamanujanSelberg.Form F) (η : Fam F), k.n = 1 ∧ OfForm r k η ∧
      (∀ v w, ((η.fin v).ρ w).det = ((c.fin v).ρ w).det * ((d.fin v).ρ w).det) ∧
      (∀ w hw, detReal (η.re w hw) = ((detReal (c.re w hw)).1 * (detReal (d.re w hw)).1,
        (detReal (c.re w hw)).2 + (detReal (d.re w hw)).2)) ∧
      ∀ w hw, detComplex (η.co w hw) = detComplex (c.co w hw) + detComplex (d.co w hw) := by
  obtain ⟨η, hη⟩ := ((hO a ε r hL F F).1 c d).1
  obtain ⟨k, hk, hkn, hka⟩ := (hB.tw F).1 f g (ArtinGaloisProofs.DeterminantEqualityAllPlaces.sph_of hc) (ArtinGaloisProofs.DeterminantEqualityAllPlaces.sph_of hd) hg
  have hkη := (hM.compTw a ε r hL F f k c η hc hk).2 g d hg hd hη hka
  obtain ⟨-, cR, cC⟩ := hM.compOne a ε r hL F f c hf hc
  obtain ⟨-, dR, dC⟩ := hM.compOne a ε r hL F g d hg hd
  refine ⟨k, η, hkn.trans hf, hkη, fun v w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨h1, -⟩ := hc
    obtain ⟨h2, -⟩ := hd
    obtain ⟨h3, -⟩ := hkη
    exact det_tensor_rank_one hη (h1.symm.trans hf) (h2.symm.trans hg) (h3.symm.trans (hkn.trans hf)) v w
  · obtain ⟨e, u, h, -⟩ := cR w hw
    obtain ⟨e', u', h', -⟩ := dR w hw
    rw [hη.2.1, h, h']
    cases e <;> cases e' <;> simp [detReal, tensorReal, SymmetricPowerDeduction.Loc.tenP, WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition, add_mul]
  · obtain ⟨e, u, h, -⟩ := cC w hw
    obtain ⟨e', u', h', -⟩ := dC w hw
    rw [hη.2.2, h, h']
    simp [detComplex, tensorComplex]

theorem inv (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : Main) (hB : Base) (hO : OpsEx) {f : RamanujanSelberg.Form F} {c : Fam F} (hf : f.n = 1)
    (hc : OfForm r f c) : ∃ (k : RamanujanSelberg.Form F) (η : Fam F), k.n = 1 ∧ OfForm r k η ∧ Dual c η := by
  obtain ⟨η, hη⟩ := ((hO a ε r hL F F).1 c c).2.1
  obtain ⟨k, hk, hkn, hka⟩ := (hB.tw F).2.1 f (ArtinGaloisProofs.DeterminantEqualityAllPlaces.sph_of hc)
  exact ⟨k, η, hkn.trans hf, (hM.compTw a ε r hL F f k c η hc hk).1 hη hka, hη⟩

theorem nrm_add {x : LocalCorrespondence.LF} (s t : ℂ) (w : x.W) : LocalCorrespondence.LF.nrm (s + t) w = LocalCorrespondence.LF.nrm s w * LocalCorrespondence.LF.nrm t w := by
  have hq : (1 : ℕ) < x.q := HeightOneSpectrum.one_lt_absNorm x.v
  unfold LocalCorrespondence.LF.nrm
  rw [← Complex.cpow_add _ _ (by exact_mod_cast (by omega : x.q ≠ 0))]
  congr 1
  ring

end fam
end ArtinGaloisProofs.DeterminantCharacterGroup

open ArtinGaloisProofs.DeterminantCharacterGroup ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate in
theorem ArtinGalois.InducedDeterminant.nDetGrp_holds : ArtinGalois.InducedDeterminant.NDetGrp := by
  intro hM hB hO _ a ε r hL F _ _ φ φ1 φ2 φ3 h1 h2 h3 hd hR hC
  obtain ⟨f1, t1, c1, n1, -, o1, a1, b1, q1⟩ := exists_rank_one_form_of_detOK hL hM h1
  obtain ⟨f2, t2, c2, n2, -, o2, a2, b2, q2⟩ := exists_rank_one_form_of_detOK hL hM h2
  obtain ⟨f3, t3, c3, n3, -, o3, a3, b3, q3⟩ := exists_rank_one_form_of_detOK hL hM h3
  obtain ⟨g, d, ng, og, a12, b12, q12⟩ := mul hL hM hB hO n1 n2 o1 o2
  obtain ⟨g', d', ng', og', hdu⟩ := inv hL hM hB hO n3 o3
  obtain ⟨a3', b3', q3'⟩ := ArtinGaloisProofs.MonomialFamilySmallness.dual_det hdu
  obtain ⟨k, η, nk, ok, aη, bη, qη⟩ := mul hL hM hB hO ng ng' og og'
  refine detOK_of_rank_one_form (t := t1 + t2 - t3) hL hM hO nk ok ⟨fun v w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have e := hd v w
    rw [a1, a2, a3] at e
    have hn : LocalCorrespondence.LF.nrm ((t1 + t2 - t3 : ℝ) : ℂ) w * LocalCorrespondence.LF.nrm (t3 : ℂ) w =
        LocalCorrespondence.LF.nrm (t1 : ℂ) w * LocalCorrespondence.LF.nrm (t2 : ℂ) w := by
      rw [← nrm_add, ← nrm_add]
      congr 1
      push_cast
      ring
    refine mul_right_cancel₀ (mul_ne_zero (ArtinGaloisProofs.DeterminantEqualityAllPlaces.nrm_ne (t3 : ℂ) w) (left_ne_zero_of_mul_eq_one (a3' v w))) ?_
    rw [e, aη, a12]
    linear_combination (-(((c1.fin v).ρ w).det * ((c2.fin v).ρ w).det * ((c3.fin v).ρ w).det * ((d'.fin v).ρ w).det)) * hn -
      (LocalCorrespondence.LF.nrm (t1 : ℂ) w * LocalCorrespondence.LF.nrm (t2 : ℂ) w * ((c1.fin v).ρ w).det * ((c2.fin v).ρ w).det) * a3' v w
  · have e := hR w hw
    rw [ArtinGaloisProofs.MonomialFamilySmallness.realDet_add₂, ArtinGaloisProofs.MonomialFamilySmallness.realDet_add₂, b1, b2, b3, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    rw [bη, b12, b3', Prod.ext_iff]
    refine ⟨?_, ?_⟩
    · linear_combination (detReal (c3.re w hw)).1 * e1 - (detReal (φ.re w hw)).1 * ArtinGaloisProofs.MonomialFamilySmallness.realDet_sign_mul_self (c3.re w hw)
    · push_cast
      linear_combination e2
  · have e := hC w hw
    simp only [detComplex, Multiset.sum_add] at e
    change detComplex (φ.co w hw) + detComplex (φ3.co w hw) = detComplex (φ1.co w hw) + detComplex (φ2.co w hw) at e
    rw [q1, q2, q3] at e
    rw [qη, q12, q3', eq_sub_of_add_eq e, Prod.ext_iff]
    refine ⟨?_, ?_⟩ <;> simp <;> ring
