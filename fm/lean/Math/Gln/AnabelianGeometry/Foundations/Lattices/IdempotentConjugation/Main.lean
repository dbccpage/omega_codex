import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.SourceStatements
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.CompletenessStatement
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.CompatibleBases
import Gln.AnabelianGeometry.Foundations.Lattices.IdempotentConjugation.SL2Transitivity
import Gln.AnabelianGeometry.Foundations.Lattices.IdempotentConjugation.ValidConjugate
import Gln.AnabelianGeometry.Foundations.Lattices.IdempotentConjugation.PrimitiveVector

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet TruncatedWittModel IdempotentCornerMaps WordOperatorAppend SpecialLinearVectorMove WordRepresentedFamily ConjugateIdempotentValidity RestrictedMatrixDescent PrimitiveUnitTarget

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

theorem hBc_tail {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (P P1 E Kv Q : M →ₗ[R] M) (x yv y0 : M) (r π : R) (hQ : Q x = yv) (hPy : P yv = x)
    (hP1P : ∀ v, P1 (P v) = E v) (hEK : ∀ v, E (Kv v) = Kv v) (hEy : E yv = yv)
    (hxy : P (Kv (Q x)) - r • x = π • y0) : Kv yv - r • yv = π • P1 y0 := by
  rw [hQ] at hxy
  have h1 : P (Kv yv - r • yv) = π • y0 := by rw [map_sub, map_smul, hPy]; exact hxy
  have h2 := congrArg P1 h1
  rw [hP1P, map_sub, map_smul, map_smul, hEK, hEy] at h2
  exact h2

theorem hBConj_one (Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : Model W0 (p : W0) (SiV X))
    (hfl : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W0 (p : W0) κ) ∧ IsLocalRing (PowerQuotientRing W0 (p : W0) κ))
    (hW0 : WRing X om W0) (hA : Md.IsNonemptyWordModel) (hAv : Mv.IsNonemptyWordModel) (hTg : TgtV Mv) (j : Fin X.J)
    (ej : Fin X.J → SourceLatticeEndFamily Md) (ejv : Fin X.J → TargetLatticeEndFamily X Mv) (kk : SourceLatticeEndFamily Md) (kv : TargetLatticeEndFamily X Mv)
    (hF : FFm Md Mv (Slj X j) (ej j) (ejv j)) (hFk : FFm Md Mv (Slj X j) kk kv)
    (hid : ∀ κ, ej j κ * ej j κ = ej j κ)
    (hidv : ∀ j' κ, ejv j j' κ * ejv j j' κ = ejv j j' κ ∧ ejv j j' κ * kv j' κ * ejv j j' κ = kv j' κ)
    (hinv : ∀ g gv, FFm Md Mv (Slj X j) g gv → ∃ h hv, FFm Md Mv (Slj X j) h hv ∧
      ∀ κ, (ej j κ * h κ * ej j κ) * (ej j κ * g κ * ej j κ) = ej j κ ∧
        ∀ j', (ejv j j' κ * hv j' κ * ejv j j' κ) * (ejv j j' κ * gv j' κ * ejv j j' κ) = ejv j j' κ)
    (hr2 : Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (ejv j j 1)) = 2)
    (htr : ∀ (u : List (LetterTuple X)) κ, ∀ hst : ∀ x ∈ Md.L κ, Md.ModelWordOperator κ u x ∈ Md.L κ,
      LinearMap.trace _ _ ((Md.ModelWordOperator κ u).restrict hst * kk κ) =
        LinearMap.trace _ _ ((Md.ModelWordOperator κ u).restrict hst * ej j κ))
    (c1 : ℕ) (hc1 : ∀ r : PowerQuotientRing W0 (p : W0) c1, kv j c1 ≠ r • ejv j j c1) (c : ℕ) (hc : c1 ≤ c) :
    ∀ κ, c ≤ κ → ∀ x : Mv.L κ, ejv j j κ x = x →
      (¬ ∃ y : Mv.L κ, x = (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) (p : W0) : PowerQuotientRing W0 (p : W0) κ) • y) →
      ∃ kk' kv', ValidK Md Mv ej ejv j kk' kv' ∧ ∀ (r : PowerQuotientRing W0 (p : W0) κ) (y : Mv.L κ),
        kv' j κ x - r • x ≠
          (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) ((p : W0) ^ c) : PowerQuotientRing W0 (p : W0) κ) • y := by
  intro κ hκ x hx hprim
  classical
  set E : ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ := fun κ => ejv j j κ with hEd
  set Kv : ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ := fun κ => kv j κ with hKd
  have hE : ∀ κ, E κ * E κ = E κ := fun κ => (hidv j κ).1
  have hEK : ∀ κ, E κ * Kv κ * E κ = Kv κ := fun κ => (hidv j κ).2
  have hF1 : IsWordEndomorphismFamily Mv Set.univ E := by
    intro κ0
    obtain ⟨u, hu, -, hr⟩ := hF κ0
    exact ⟨u.map (prj X j), by simpa using hu, fun _ _ => trivial, fun κ hκ => (hr κ hκ).2 j⟩
  obtain ⟨rh, b, hb⟩ := CompatibleBases.s1_holds W0 (p : W0) (SiV X) Mv hAv hfl Set.univ E hF1 hE
  have hrh : rh = 2 := by
    have : IsLocalRing (PowerQuotientRing W0 (p : W0) 1) := (hfl 1 le_rfl).2
    rw [← hr2, Module.finrank_eq_card_basis (b 1), Fintype.card_fin]
  subst hrh
  have hw : ∀ κ, ∃ w, Rep Mv κ (Kv κ) w ∧ Rep Mv (κ + 1) (Kv (κ + 1)) w := by
    intro κ
    obtain ⟨u, -, -, hr⟩ := hFk (κ + 1)
    exact ⟨u.map (prj X j), (hr κ (by omega)).2 j, (hr (κ + 1) le_rfl).2 j⟩
  have hns := nonscalar Mv E Kv hEK hE b c1 hc1
  obtain ⟨Y, hYu, hY⟩ := bad_vec (phi κ c1 (by omega)) (RestrictionMatrix Mv E Kv hEK b c1) hns
  have hdiv : ∀ a : PowerQuotientRing W0 (p : W0) κ, IsUnit a ∨
      ∃ t, a = (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) (p : W0) : PowerQuotientRing W0 (p : W0) κ) * t := by
    intro a
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective a
    rcases hW0.2.2.2 w with hu | ⟨t, rfl⟩
    · exact Or.inl (hu.map _)
    · exact Or.inr ⟨Ideal.Quotient.mk _ t, by rw [map_mul]⟩
  have hxu := prim_unit Mv E κ (b κ) hdiv x hx hprim
  obtain ⟨N, hN1, hNX⟩ := move _ Y hxu hYu
  obtain ⟨a, had⟩ : ∃ a, a = Matrix.toLin (b κ) (b κ) N := ⟨_, rfl⟩
  have hdet : LinearMap.det a = 1 := by rw [had, LinearMap.det_toLin]; exact hN1
  have hFv : FFv Mv (GapLetters X) E := by
    intro κ0
    obtain ⟨u, hu, huS, hr⟩ := hF κ0
    refine ⟨u.map (prj X j), by simpa using hu, fun d hd => ?_, fun κ hκ => (hr κ hκ).2 j⟩
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact (huS d' hd').1
  obtain ⟨g, hgF, hga⟩ := hTg.2 E hFv hE hr2 κ a hdet
  obtain ⟨ut, hut, hutG, hgr⟩ := hgF κ
  obtain ⟨ue, hue, hueS, -⟩ := hF 0
  have hd0 : ue.head hue ∈ Slj X j := hueS _ (List.head_mem hue)
  obtain ⟨us, husd⟩ : ∃ us, us = ut.map (letterWithStream j (ue.head hue)) := ⟨_, rfl⟩
  have hus : us.map (prj X j) = ut := by
    rw [husd, List.map_map]
    simp [Function.comp_def, proj_letterWithStream_self]
  have hG := FFm_restrict_word Md Mv hA hAv (Slj X j) us (by simpa [husd] using hut)
    (fun d hd => by
      rw [husd] at hd
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hd
      exact letterWithStream_mem j _ hd0 a' (hutG a' ha'))
  obtain ⟨G, Gv, hG, hGvd⟩ : ∃ (G : SourceLatticeEndFamily Md) (Gv : TargetLatticeEndFamily X Mv), FFm Md Mv (Slj X j) G Gv ∧
      Gv j κ = (Mv.ModelWordOperator κ (us.map (prj X j))).restrict (tw_mem Mv hAv κ _) := ⟨_, _, hG, rfl⟩
  have hGg : Gv j κ = g κ := by
    rw [hGvd]
    apply rep_ext Mv κ (u := ut)
    · intro v
      rw [← hus]
      rfl
    · exact (hgr κ le_rfl)
  have hH0 := hinv G Gv hG
  obtain ⟨H, Hv, hHH⟩ := hH0
  obtain ⟨hH, hHG⟩ := hHH
  have hH10 := hinv H Hv hH
  obtain ⟨H1, H1v, hHH1⟩ := hH10
  have hH1 := hHH1.2
  refine ⟨_, _, valid_conj Md Mv hA j ej ejv hF hid (fun j' κ => (hidv j' κ).1) kk kv hFk htr
    G H Gv Hv hG hH (fun κ => (hHG κ).1), ?_⟩
  intro r y0 hxy
  have hyq : (E κ * Gv j κ * E κ) x = (a ⟨x, x, hx⟩ : Mv.L κ) := by
    simp only [Module.End.mul_apply, hGg]
    exact hga ⟨x, x, hx⟩
  have hPQ : (E κ * Hv j κ * E κ) ((E κ * Gv j κ * E κ) x) = x := by
    have := LinearMap.congr_fun ((hHG κ).2 j) x
    rw [Module.End.mul_apply] at this
    rw [this]
    exact hx
  have hPy : (E κ * Hv j κ * E κ) (a ⟨x, x, hx⟩ : Mv.L κ) = x := by
    rw [← hyq]
    exact hPQ
  have hP1P : ∀ v, (E κ * H1v j κ * E κ) ((E κ * Hv j κ * E κ) v) = E κ v :=
    fun v => LinearMap.congr_fun ((hH1 κ).2 j) v
  have hEy : E κ (a ⟨x, x, hx⟩ : Mv.L κ) = a ⟨x, x, hx⟩ := e_fix Mv E hE κ _
  have h2 := hBc_tail (E κ * Hv j κ * E κ) (E κ * H1v j κ * E κ) (E κ) (Kv κ) (E κ * Gv j κ * E κ)
    x (a ⟨x, x, hx⟩ : Mv.L κ) y0 r _ hyq hPy hP1P (e_k Mv E Kv hEK hE κ) hEy hxy
  have hrepr : ⇑((b κ).repr (a ⟨x, x, hx⟩)) = Y := by
    rw [← LinearMap.toMatrix_mulVec_repr (b κ) (b κ), had, LinearMap.toMatrix_toLin, hNX]
  apply bad_target Mv E Kv hEK hE b hAv hb hw c1 κ (by omega) Y hY (a ⟨x, x, hx⟩) hrepr r
    ((Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) ((p : W0) ^ (c - c1)) : PowerQuotientRing W0 (p : W0) κ) •
      (E κ * H1v j κ * E κ) y0)
  rw [h2, smul_smul, ← map_mul, ← pow_add, Nat.add_sub_cancel' hc]

theorem hBc_vals_inj : Function.Injective (fun (a : LetterTuple X) (idx : Idx X.J X.t) => (a idx).val) := by
  intro a b h
  funext idx
  exact Fin.ext (congrFun h idx)

theorem hBc_reps (l u : List (LetterTuple X)) (h : HasSourceDigitLetters u (l.map (fun a idx => (a idx).val))) : u = l :=
  List.map_injective_iff.2 hBc_vals_inj h

theorem eq_map_proj_of_hasTargetDigitLetters (j : Fin X.J) (l : List (LetterTuple X)) (u : List (SiV X))
    (h : WordOperatorStatements.HasTargetDigitLetters u ((l.map (fun a idx => (a idx).val)).map (DigitBackgroundSet.prj j))) :
    u = l.map (prj X j) := by
  have hinj : Function.Injective (fun (a : SiV X) (w : Fin 3) => (a w).val) := by
    intro a b h
    funext w
    exact Fin.ext (congrFun h w)
  apply List.map_injective_iff.2 hinj
  rw [show WordOperatorStatements.HasTargetDigitLetters u _ = _ from rfl] at h
  rw [h, List.map_map, List.map_map]
  rfl

theorem hBConj_of (hR : Hzk.R1c) : ConjugateIdempotentWords := by
  intro p _ K _ X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK
  classical
  obtain ⟨-, hfl, -, -⟩ := hR p K X hX om hA W0 hW0
  choose e ev kk kv hF hFk hid hidv hinv hr2 hr1 hns htr using hK
  choose cj hcj using hns
  refine ⟨Finset.univ.sup cj, e, ev, fun j => ⟨hF j, fun κ => (hid j κ).1,
    fun j' κ => (hidv j j' κ).1, hr2 j, hr1 j,
    hBConj_one Md Mv hfl hW0 h1 h2 h5 j e ev (kk j) (kv j) (hF j) (hFk j)
      (fun κ => (hid j κ).1) (hidv j) (hinv j) (hr2 j) (htr j) (cj j) (hcj j) _
      (Finset.le_sup (Finset.mem_univ j))⟩, fun ka => ?_⟩
  choose uw huw huwS huwR using fun j => hF j ka
  refine ⟨fun j => (uw j).map (fun a idx => (a idx).val), fun j => by simpa using huw j,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro j l hl idx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hl
    exact (a idx).isLt
  · intro j l hl j' hj'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
    exact ⟨(a _).isLt, (huwS j a ha).2 j' hj'⟩
  · intro j u' hu' a' ha'
    rw [eq_map_proj_of_hasTargetDigitLetters j (uw j) u' hu'] at ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    exact (huwS j a ha).1
  · intro j u' hu' x hxL
    rw [eq_map_proj_of_hasTargetDigitLetters j (uw j) u' hu']
    have hr := fun (v : Mv.L ka) => (huwR j ka le_rfl).2 j v
    have e1 : Mv.ModelWordOperator ka ((uw j).map (prj X j)) x = ((ev j j ka ⟨x, hxL⟩ : Mv.L ka) : Mv.A ka) :=
      (hr ⟨x, hxL⟩).symm
    rw [e1, ← hr (ev j j ka ⟨x, hxL⟩)]
    exact congrArg (fun z : Mv.L ka => (z : Mv.A ka)) (LinearMap.congr_fun (hidv j j ka).1 _)
  · intro j u hu κ hκ
    rw [hBc_reps (uw j) u hu]
    exact huwR j κ hκ

end WordOperatorStatements
end G
end PadicSections
