import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
section
open scoped NumberField Topology
open Matrix Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.AdelicGroupAwayFromS
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem cpt_ae (hs : Soft K n) {Q : Set (GF K n)} (hQ : IsCompact Q) :
    ∃ T : Finset (Pl K), ∀ h ∈ Q, ∀ w ∉ T, cp w h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  classical
  haveI := hs.lgF
  let U : Q → Set (GF K n) := fun h => (fun y => h.1⁻¹ * y) ⁻¹' (AutomorphicRepresentationsGL.Loc.Kf K (Fin n) : Set (GF K n))
  have Uo : ∀ h, IsOpen (U h) := fun h => LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.preimage (continuous_const.mul continuous_id)
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover U Uo fun h hh => Set.mem_iUnion.2 ⟨⟨h, hh⟩, by
    show h⁻¹ * h ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin n); rw [inv_mul_cancel]; exact one_mem _⟩
  have fin : ∀ h : GF K n, {w | cp w h ∉ SymplecticTransfer.IntegralGLSubgroup w (Fin n)}.Finite := fun h => eventually_cofinite.1 (hs.ae h)
  refine ⟨t.biUnion fun h => (fin h.1).toFinset, fun y hy w hw => ?_⟩
  obtain ⟨h, hh, hy'⟩ := Set.mem_iUnion₂.1 (ht hy)
  have h1 : cp w h.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
    by_contra c
    exact hw (Finset.mem_biUnion.2 ⟨h, hh, (Set.Finite.mem_toFinset _).2 c⟩)
  have h2 : cp w (h.1⁻¹ * y) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := AutomorphicRepresentationsGL.Loc.mem_Kf.1 hy' w
  rw [map_mul, map_inv] at h2
  simpa using mul_mem h1 h2
theorem mem_awayFromFinset_iff {S : Finset (Pl K)} {t : GF K n} : t ∈ FiniteAdelicGLAwayFrom₂ n S ↔ ∀ v ∈ S, cp v t = 1 := by
  simp [FiniteAdelicGLAwayFrom₂, Subgroup.mem_iInf, MonoidHom.mem_ker]
theorem awayFromFinset_ext (hs : Soft K n) {S : Finset (Pl K)} {a b : FiniteAdelicGLAwayFrom₂ n S} (h : ∀ w ∉ S, cp w a.1 = cp w b.1) : a = b :=
  Subtype.ext (hs.ext _ _ fun w => by
    by_cases hw : w ∈ S
    · rw [mem_awayFromFinset_iff.1 a.2 w hw, mem_awayFromFinset_iff.1 b.2 w hw]
    · exact h w hw)
theorem mem_elementCentralizer_awayFromFinset_iff (hs : Soft K n) {S : Finset (Pl K)} {g t : FiniteAdelicGLAwayFrom₂ n S} :
    t ∈ ElementCentralizer g ↔ ∀ w ∉ S, cp w t.1 ∈ ElementCentralizer (cp w g.1) := by
  simp only [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h w _
    have := congrArg (fun z : FiniteAdelicGLAwayFrom₂ n S => cp w z.1) h
    simpa using this
  · intro h
    exact awayFromFinset_ext hs fun w hw => by simpa using h w hw
theorem sep_w {S : Finset (Pl K)} {P : K[X]} {g : GF K n} (hP : P.Separable) (h : HasCharpolyAwayFrom S g P) {w : Pl K}
    (hw : w ∉ S) : (cp w g).val.charpoly.Separable := by
  rw [h w hw]; exact hP.map
end SimpleTraceFormula.AdelicGroupAwayFromS
end
end
section
open scoped NumberField Topology
open Matrix Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.AdelicGroupAwayFromS
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (hs : Soft K n) (hp : ConjugationProperFinitePlace) (hn : 0 < n) {S : Finset (Pl K)} {P : K[X]} {g : FiniteAdelicGLAwayFrom₂ n S}
  (hP : P.Separable) (hg : HasCharpolyAwayFrom S g.1 P)
include hs hp hn hP hg
theorem c1b (t : FiniteAdelicGLAwayFrom₂ n S) :
    t ∈ ElementCentralizer g ↔ ∀ w ∉ S, (cp w t.1).val ∈ Algebra.adjoin (Fv K w) {(cp w g.1).val} := by
  rw [mem_elementCentralizer_awayFromFinset_iff hs]
  exact forall₂_congr fun w hw => ((hp K w n hn).1 _ (sep_w hP hg hw)).2.2.1 _
theorem c1c : ∀ a ∈ ElementCentralizer g, ∀ b ∈ ElementCentralizer g, a * b = b * a := fun a ha b hb =>
  awayFromFinset_ext hs fun w hw => by
    simpa only [Subgroup.coe_mul, map_mul] using
      ((hp K w n hn).1 _ (sep_w hP hg hw)).2.1 _ ((mem_elementCentralizer_awayFromFinset_iff hs).1 ha w hw) _ ((mem_elementCentralizer_awayFromFinset_iff hs).1 hb w hw)
theorem c1d (g' : FiniteAdelicGLAwayFrom₂ n S) (hg' : HasCharpolyAwayFrom S g'.1 P) : IsConj g g' := by
  classical
  let G : Pl K → Prop := fun w => w ∉ S ∧ cp w g.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ∧ cp w g'.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ∧
    Good (P.map (algebraMap K (Fv K w)))
  have hG : ∀ᶠ w in cofinite, G w :=
    S.eventually_cofinite_notMem.and ((hs.ae g.1).and ((hs.ae g'.1).and (good_ae hP)))
  have hc : ∀ w, ∃ c : GLv (Fin n) w, (w ∈ S → c = 1) ∧ (w ∉ S → c * cp w g.1 = cp w g'.1 * c) ∧
      (G w → c ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) := fun w => by
    by_cases hw : w ∈ S
    · exact ⟨1, fun _ => rfl, fun h => (h hw).elim, fun h => (h.1 hw).elim⟩
    by_cases hw' : G w
    · obtain ⟨k, hk, e⟩ := int_conj hn hw'.2.1 hw'.2.2.1 (by rw [hg w hw, hg' w hw]) (by rw [hg w hw]; exact hw'.2.2.2)
      exact ⟨k, fun h => (hw h).elim, fun _ => e, fun _ => hk⟩
    · obtain ⟨c, hc⟩ := ((hp K w n hn).1 _ (sep_w hP hg hw)).2.2.2 (cp w g'.1) (by rw [hg w hw, hg' w hw])
      exact ⟨c, fun h => (hw h).elim, fun _ => hc, fun h => (hw' h).elim⟩
  choose y hy using hc
  obtain ⟨x, hx⟩ := hs.glue y (hG.mono fun w h => (hy w).2.2 h)
  have xS : x ∈ FiniteAdelicGLAwayFrom₂ n S := mem_awayFromFinset_iff.2 fun v hv => (hx v).trans ((hy v).1 hv)
  refine ⟨toUnits ⟨x, xS⟩, ?_⟩
  change (⟨x, xS⟩ : FiniteAdelicGLAwayFrom₂ n S) * g = g' * ⟨x, xS⟩
  refine awayFromFinset_ext hs fun w hw => ?_
  simp only [Subgroup.coe_mul, map_mul]
  rw [hx w]; exact (hy w).2.1 hw
end SimpleTraceFormula.AdelicGroupAwayFromS
end
end
section
open scoped NumberField Topology
open Matrix Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.AdelicGroupAwayFromS
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (hs : Soft K n) (hp : ConjugationProperFinitePlace) (hn : 0 < n) {S : Finset (Pl K)} {P : K[X]} {g : FiniteAdelicGLAwayFrom₂ n S}
  (hP : P.Separable) (hg : HasCharpolyAwayFrom S g.1 P)
include hs hp hn hP hg
theorem c1a : IsTwistedConjProperMod (ElementCentralizer g).subtype id g := by
  classical
  intro Q hQ
  have hQf : IsCompact (Subtype.val '' Q : Set (GF K n)) := hQ.image continuous_subtype_val
  obtain ⟨T, hT⟩ := cpt_ae hs hQf
  let G : Pl K → Prop := fun w => w ∉ T ∧ cp w g.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ∧ Good (P.map (algebraMap K (Fv K w)))
  have hG : ∀ᶠ w in cofinite, G w := T.eventually_cofinite_notMem.and ((hs.ae g.1).and (good_ae hP))
  have hC : ∀ w, ∃ C : Set (GLv (Fin n) w), IsCompact C ∧ (w ∉ S → ∀ x : GLv (Fin n) w,
      x⁻¹ * cp w g.1 * x ∈ cp w '' (Subtype.val '' Q) → ∃ t ∈ ElementCentralizer (cp w g.1), ∃ q ∈ C, x = t * q) := fun w => by
    by_cases hw : w ∈ S
    · exact ⟨∅, isCompact_empty, fun h => (h hw).elim⟩
    obtain ⟨C, hC, h⟩ := ((hp K w n hn).1 _ (sep_w hP hg hw)).1 _ (hQf.image (hs.continuousLocalComponent w))
    exact ⟨C, hC, fun _ x hx => by obtain ⟨t, q, hq, e⟩ := h x hx; exact ⟨t.1, t.2, q, hq, e⟩⟩
  choose C hCc hCx using hC
  let D : ∀ w : Pl K, Set (GLv (Fin n) w) := fun w =>
    if w ∈ S then {1} else if G w then (SymplecticTransfer.IntegralGLSubgroup w (Fin n) : Set (GLv (Fin n) w)) else C w
  have hDc : ∀ w, IsCompact (D w) := fun w => by
    simp only [D]; split_ifs
    · exact isCompact_singleton
    · exact SymplecticTransfer.integralGLSubgroup_compact
    · exact hCc w
  let S' := (eventually_cofinite.1 hG).toFinset
  have hDK : ∀ w ∉ S', D w ⊆ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := fun w hw => by
    have : G w := by by_contra h; exact hw ((Set.Finite.mem_toFinset _).2 h)
    simp only [D, if_pos this]; split_ifs
    · exact Set.singleton_subset_iff.2 (one_mem _)
    · exact subset_rfl
  have hQ'' : IsCompact {h : GF K n | ∀ v, cp v h ∈ D v} := hs.cptS S' D hDc hDK
  have sub : {h : GF K n | ∀ v, cp v h ∈ D v} ⊆ Set.range (Subtype.val : FiniteAdelicGLAwayFrom₂ n S → GF K n) := fun h hh =>
    ⟨⟨h, mem_awayFromFinset_iff.2 fun v hv => by have := hh v; simpa only [D, if_pos hv, Set.mem_singleton_iff] using this⟩, rfl⟩
  refine ⟨Subtype.val ⁻¹' {h : GF K n | ∀ v, cp v h ∈ D v}, ?_, fun x hx => ?_⟩
  · rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset sub]; exact hQ''
  have hq : ∀ w, ∃ q : GLv (Fin n) w, q ∈ D w ∧ cp w x.1 * q⁻¹ ∈ ElementCentralizer (cp w g.1) := fun w => by
    by_cases hw : w ∈ S
    · refine ⟨1, by simp [D, hw], ?_⟩
      rw [mem_awayFromFinset_iff.1 x.2 w hw]; simp
    have hx1 : (cp w x.1)⁻¹ * cp w g.1 * cp w x.1 ∈ cp w '' (Subtype.val '' Q) :=
      ⟨_, ⟨_, hx, rfl⟩, by simp⟩
    by_cases hw' : G w
    · have h1 : (cp w x.1)⁻¹ * cp w g.1 * cp w x.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
        obtain ⟨z, hz, e⟩ := hx1
        rw [← e]; exact hT z hz w hw'.1
      obtain ⟨t, k, ht, hk, e⟩ := exists_commute_mul_integralGL_of_conj_mem hn hw'.2.1 (by rw [hg w hw]; exact hw'.2.2) h1
      refine ⟨k, by simp only [D, if_neg hw, if_pos hw']; exact hk, ?_⟩
      rw [e, mul_inv_cancel_right]; exact Subgroup.mem_centralizer_singleton_iff.2 ht
    · obtain ⟨t, ht, q, hq, e⟩ := hCx w hw (cp w x.1) hx1
      refine ⟨q, by simp only [D, if_neg hw, if_neg hw']; exact hq, ?_⟩
      rw [e, mul_inv_cancel_right]; exact ht
  choose q hqD hqC using hq
  obtain ⟨qf, hqf⟩ := hs.glue q ((S'.eventually_cofinite_notMem).mono fun w hw => hDK w hw (hqD w))
  have qS : qf ∈ FiniteAdelicGLAwayFrom₂ n S := mem_awayFromFinset_iff.2 fun v hv => by
    rw [hqf v]; have := hqD v; simpa only [D, if_pos hv, Set.mem_singleton_iff] using this
  have tS : x.1 * qf⁻¹ ∈ FiniteAdelicGLAwayFrom₂ n S := mul_mem x.2 (inv_mem qS)
  refine ⟨⟨⟨x.1 * qf⁻¹, tS⟩, (mem_elementCentralizer_awayFromFinset_iff hs).2 fun w _ => ?_⟩, ⟨qf, qS⟩, fun v => by rw [hqf v]; exact hqD v, ?_⟩
  · simp only [map_mul, map_inv, hqf]; exact hqC w
  · exact Subtype.ext (by simp)
end SimpleTraceFormula.AdelicGroupAwayFromS
end
end
section
open scoped NumberField Topology
open Matrix Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
theorem ap1 (hs : AdelicGroupProperties) (hp : ConjugationProperFinitePlace) (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0 < n) :
    ∀ (S : Finset (Pl K)) (P : K[X]) (g : FiniteAdelicGLAwayFrom₂ n S), P.Separable → P.eval 0 ≠ 0 → HasCharpolyAwayFrom S g.1 P →
      IsTwistedConjProperMod (ElementCentralizer g).subtype id g ∧
      (∀ t : FiniteAdelicGLAwayFrom₂ n S, t ∈ ElementCentralizer g ↔ ∀ w ∉ S, (cp w t.1).val ∈ Algebra.adjoin (Fv K w) {(cp w g.1).val}) ∧
      (∀ a ∈ ElementCentralizer g, ∀ b ∈ ElementCentralizer g, a * b = b * a) ∧ ∀ g' : FiniteAdelicGLAwayFrom₂ n S, HasCharpolyAwayFrom S g'.1 P → IsConj g g' :=
  fun _ _ _ hP _ hg => ⟨AdelicGroupAwayFromS.c1a (hs K n) hp hn hP hg, AdelicGroupAwayFromS.c1b (hs K n) hp hn hP hg, AdelicGroupAwayFromS.c1c (hs K n) hp hn hP hg,
    AdelicGroupAwayFromS.c1d (hs K n) hp hn hP hg⟩
theorem ap3 (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0 < n) :
    ∀ c > 0, ∀ Q : Set (GA K (Fin n)), IsCompact Q → {p : K[X] × ℤ | ∃ γ : GL (Fin n) K, γ.val.charpoly = p.1 ∧
      ∃ x : GA K (Fin n), x⁻¹ * (rationalToAdelicGL₄ K _ γ * scA (aI c) ^ p.2) * x ∈ Q}.Finite :=
  fun c hc Q hQ => AdelicGroupAwayFromS.ap3 hn c hc Q hQ
theorem adelicProperAwayFromS_of_conjugationProper (hs : AdelicGroupProperties) (hp : ConjugationProperFinitePlace) : AdelicProperAwayFromS := fun K _ _ n hn => ap1 hs hp K n hn
end SimpleTraceFormula
end
end
