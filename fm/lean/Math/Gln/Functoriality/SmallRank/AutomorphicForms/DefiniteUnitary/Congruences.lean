import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.CoefficientSystems
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Lemmas

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace AutomorphyLifting
namespace IntegralAutomorphicCongruence
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section

theorem exists_isFrob_trace_red_ne {L : Fld} [NumberField L] (hSD : TaylorWilesLevels.SplitDense) {F : Fld} {T : Finset (Ideal Zb)}
    (hCM : PolarisedDeformation.CM F L) {a l : ℕ} [Fact l.Prime] {r r' : Rep a (Ol l)} (hr : IsRep (Gal L) r)
    (hr' : IsRep (Gal L) r') (Q : Finset (Pl L)) (hnc : ¬ _root_.TameTaylorWilesSystems.HasSameResidualTraces L (red r) r') :
    ∃ (w : Pl L) (P : Ideal Zb) (φ : G), Gd F T w ∧ Ov w P ∧ (∀ w' ∈ Q, Apart F w w') ∧ (l : Zb) ∉ P ∧
      IsFrob L P φ ∧ (red r' φ⁻¹).val.trace ≠ (red r φ⁻¹).val.trace := by
  choose pw hpw hpm using fun w' : Pl L => ReducedTraces.exists_prime_mem w'
  let B : Finset ℕ := insert l (Q.image pw)
  let d : G → Ql l := fun g => (gen r' g).val.trace - (gen r g).val.trace
  let Z : Set G := {g | g ∈ Gal L → (red r' g).val.trace = (red r g).val.trace}
  have hZ : Z = (↑(Gal L) ∩ d ⁻¹' (Metric.ball (0 : Ql l) 1)ᶜ)ᶜ := by
    ext g
    simp only [Z, d, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage,
      Metric.mem_ball, dist_zero_right, not_and, not_not, SetLike.mem_coe, ReducedTraces.trace_red, ReducedTraces.trace_gen,
      ReducedTraces.res_eq_iff]
  have hd : ContinuousOn d (Gal L) := by
    have htr : Continuous fun M : Matrix (Fin a) (Fin a) (Ql l) => M.trace := continuous_id.matrix_trace
    exact (htr.comp_continuousOn hr'.2).sub (htr.comp_continuousOn hr.2)
  have hopen : IsOpen (Gal L : Set G) := by
    haveI := hCM.fd
    exact IntermediateField.fixingSubgroup_isOpen L
  have hZc : IsClosed Z := by
    rw [hZ, isClosed_compl_iff]
    exact hd.isOpen_inter_preimage hopen (IsUltrametricDist.isClosed_ball _ _).isOpen_compl
  by_contra hno
  push Not at hno
  apply hnc
  intro g hg
  refine hSD F L T B Z hCM hZc (fun w P φ hw hP hB hφ => ?_) hg (SetLike.mem_coe.2 hg)
  intro hφL
  exact hno w P φ hw hP (fun w' hw' => ReducedTraces.apart_of (hpm w') fun hmem =>
    hB (pw w') (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw')) (hpw w') ((ReducedTraces.natCast_mem_iff_of_over hP _).2 hmem))
    (hB l (Finset.mem_insert_self _ _) Fact.out) hφ

variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K]
  (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ} (𝒟 : UD0 𝒢 ι wt)
  {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l}

theorem hecke_degree_one_eq_trace_frobenius_smul (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {w : Pl K} (hw : Good 𝒢 Q w) {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ)
    {P : Ideal Zb} (hP : Ov w P) {φ : G} (hφ : IsFrob K P φ) (x : 𝒟.X) {f : GlobalFunctionSpace 𝒢 𝒟}
    (hf : f ∈ 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η) :
    Th 𝒢.D w (Ql l) _ (diagonalPowerOnSet ϖ (firstS a 1)) f = (gen (𝒟.r x) φ⁻¹).val.trace • f := by
  by_cases h0 : f = 0
  · rw [h0, map_zero, smul_zero]
  have hI : f ∈ 𝒟.V x ⊓ _root_.TameTaylorWilesSystems.Iso (𝒢.D.tr w (Ql l) _) (Kx w a) 1 :=
    ⟨hf.1, (IwahoriCharacters.mem_Iso _).2 fun h hh => by rw [tr_eq_self_of_mem_SJ 𝒢 𝒟 hA hw hf.2 h hh]; simp⟩
  have hl : (l : Zb) ∉ P := fun h => hw.nl ((ReducedTraces.natCast_mem_iff_of_over hP l).1 h)
  exact (𝒟.sph x w P hw.gd hP hl ((Submodule.ne_bot_iff _).2 ⟨f, hI, h0⟩)).2 ϖ φ hϖ hφ f hI

theorem norm_le_of {z : Ql l} (h : ‖z - 1‖ < 1) : ‖z‖ ≤ 1 := by
  have e : z = (z - 1) + 1 := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le ?_)
  simp

abbrev GoodPlaceFrobeniusPair (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (Q : Finset (Pl K)) : Type :=
  {p : Pl K × Ideal Zb × G // Good 𝒢 Q p.1 ∧ Ov p.1 p.2.1 ∧ IsFrob K p.2.1 p.2.2}

theorem congB0_of_formsFreeBaseChange (hFm : _root_.TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) : AutomorphyLifting.T.CongB0 := by
  intro l a _ K _ ι 𝒢 wt wt' 𝒟 𝒟' Q J η η' hFd _ _ hA hA' hS hη hξ x hx
  have hη1 : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1 := fun w hw g hg => norm_le_of (hη w hw g hg).1
  have hη2 : ∀ w ∈ Q, ∀ g ∈ J w, ‖η' w g‖ ≤ 1 := fun w hw g hg => norm_le_of (hη w hw g hg).2
  obtain ⟨B⟩ := Bas.ex hFm (repOn_τO 𝒢 𝒟 hA hη1) hS
  obtain ⟨B'⟩ := Bas.ex hFm (repOn_τO 𝒢 𝒟' hA' hη2) hS
  choose ϖ hϖ using fun w : Pl K => _root_.TameTaylorWilesSystems.IntegralEigenvalues₂.exists_unif w
  have r1 := fun u hu => resT_eq 𝒢 𝒟 (η := η) (fun w hw g hg => ⟨hη1 w hw g hg, (hη w hw g hg).1⟩)
    (fun u hu => (hξ u hu).1) (u := u) hu
  have r2 := fun u hu => resT_eq 𝒢 𝒟' (η := η') (fun w hw g hg => ⟨hη2 w hw g hg, (hη w hw g hg).2⟩)
    (fun u hu => (hξ u hu).2) (u := u) hu
  have hΦ : ∀ f ∈ AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (resT (τO 𝒢 𝒟 Q η)), f ≠ 0 →
      ∃ φ : (Fin 𝒢.n × Fin 𝒟.d → kl l) →ₗ[kl l] (Fin 𝒢.n × Fin 𝒟'.d → kl l),
        (fun x => φ (f x)) ≠ 0 ∧ (fun x => φ (f x)) ∈ AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (resT (τO 𝒢 𝒟' Q η')) := by
    intro f hf h0
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.1 hx₀
    let e₁ : Fin 𝒟'.d := ⟨0, 𝒟'.pos⟩
    refine ⟨componentTransfer p₀.2 e₁, fun h => hp₀ ?_, ⟨fun δ hδ y => by simp only [hf.1 δ hδ], fun u hu y => ?_⟩⟩
    · have := congrFun (congrFun h x₀) (p₀.1, e₁)
      simpa [componentTransfer] using this
    · have := hf.2 u hu y
      simp only at this ⊢
      rw [r1 u hu] at this
      rw [r2 u hu, ← componentTransfer_kronecker_mulVec, this]
  obtain ⟨f₀, hf₀, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  obtain ⟨x', hx', hc⟩ := congH 𝒢.D (J := GoodPlaceFrobeniusPair 𝒢 Q) (fun p => p.1.1)
    (fun p => diagonalPowerOnSet (ϖ p.1.1) (firstS a 1)) B B'
    (fun p f hf => hecke_mem_integral_forms 𝒢 𝒟 hA hη1 p.2.1 _ hf) (fun p f hf => hecke_mem_integral_forms 𝒢 𝒟' hA' hη2 p.2.1 _ hf)
    𝒟.V (fun x p => (gen (𝒟.r x) p.1.2.2⁻¹).val.trace) 𝒟'.V (fun x p => (gen (𝒟'.r x) p.1.2.2⁻¹).val.trace)
    (fun x p f hf => hecke_degree_one_eq_trace_frobenius_smul 𝒢 𝒟 hA p.2.1 (hϖ _) p.2.2.1 p.2.2.2 x ⟨hf.1, forms_genT_eq_SJ 𝒢 𝒟 hη1 ▸ hf.2⟩)
    (fun x p f hf => hecke_degree_one_eq_trace_frobenius_smul 𝒢 𝒟' hA' p.2.1 (hϖ _) p.2.2.1 p.2.2.2 x ⟨hf.1, forms_genT_eq_SJ 𝒢 𝒟' hη2 ▸ hf.2⟩)
    (fun f hf => by rw [forms_genT_eq_SJ 𝒢 𝒟' hη2] at hf ⊢; exact 𝒟'.span Q J η' hA' hf)
    hΦ x f₀ ⟨hf₀.1, (forms_genT_eq_SJ 𝒢 𝒟 hη1).symm ▸ hf₀.2⟩ h0
  refine ⟨x', (forms_genT_eq_SJ 𝒢 𝒟' hη2) ▸ hx', ?_⟩
  by_contra hnc
  obtain ⟨w, P, φ, hg, hov, hap, hlP, hφ, hne⟩ :=
    exists_isFrob_trace_red_ne (T := ∅) TaylorWilesLevels.splitDense hFd.1 (𝒟.cont x) (𝒟'.cont x') Q hnc
  have good : Good 𝒢 Q w := ⟨hg, fun hq => hap w hq P P hov hov (Same.refl _ _), hap,
    fun h => hlP ((ReducedTraces.natCast_mem_iff_of_over hov l).2 h)⟩
  apply hne
  rw [ReducedTraces.trace_red, ReducedTraces.trace_red]
  refine (ReducedTraces.res_eq_iff _ _).2 ?_
  have := hc ⟨(w, P, φ), good, hov, hφ⟩
  simpa only [ReducedTraces.trace_gen] using this

end
end IntegralAutomorphicCongruence
end AutomorphyLifting
