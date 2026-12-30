import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
section
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace Tr
section
variable {k : Type} [NormedField k]
theorem nfix_map_equiv {ρ ρ' : Rp (G2 k)} (e : ρ.Y ≃ₗ[ℂ] ρ'.Y) (he : ∀ g y, e (ρ.π g y) = ρ'.π g (e y)) {y : ρ.Y}
    (h : NFix ρ y) : NFix ρ' (e y) := fun x hx => by rw [← he, h x hx]
theorem uEig_iso {ι : Type} [Fintype ι] {ρ ρ' : Rp (G2 k)} (h : IsIsomorphicRep ρ ρ') {ϖ : kˣ} {b : ι → k} {a : ℂ}
    (u : UEig ρ ϖ b a) : UEig ρ' ϖ b a := by
  obtain ⟨e, he⟩ := h
  obtain ⟨y, y0, y1, y2⟩ := u
  refine ⟨e y, fun z => y0 (e.map_eq_zero_iff.1 z), nfix_map_equiv e he y1, ?_⟩
  rw [← map_smul, ← y2]
  simp [UOp, map_sum, he]
theorem locB_of_RIso {ρ ρ' : Rp (G2 k)} (h : IsIsomorphicRep ρ ρ') (l : LocB ρ') : LocB ρ :=
  fun ι _ b ϖ a hb hϖ u => l ι b ϖ a hb hϖ (uEig_iso h u)
end
theorem bd {q t x : ℝ} (h1 : 1 ≤ q) (ht : t = 0 ∨ t = 1 / 2 ∨ t = -1 / 2) (hx : x = √q * q⁻¹ ^ t) (hs : x < q) :
    x ≤ √q := by
  have q0 : 0 < q := by linarith
  have s1 : 1 ≤ √q := Real.one_le_sqrt.2 h1
  have e : √q * √q = q := Real.mul_self_sqrt q0.le
  rcases ht with rfl | rfl | rfl
  · simp [hx]
  · have : q⁻¹ ^ (1 / 2 : ℝ) = (√q)⁻¹ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_inv]
    rw [hx, this, mul_inv_cancel₀ (by positivity)]; exact s1
  · have : q⁻¹ ^ (-1 / 2 : ℝ) = √q := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_inv, inv_inv]
    rw [this, e] at hx
    exact absurd hx hs.ne
def SupercuspidalHeckeUSmoothRep : Prop := LocF → ∀ (K : Type) [Field K] [NumberField K] (v : Pl K) (ρ : Rp (GLv (Fin 2) v)) (ι : Type) [Fintype ι]
  (b : ι → Fv K v) ϖ a, SymplecticTransfer.Smooth ρ.π → SCusp ρ → Reps b → Unif ϖ → UEig ρ ϖ b a → a = 0
end Tr
open Tr
theorem allRankTwoTempered_of_TRCM : LocF → PrincipalSeriesAtkinOperator → SupercuspidalHeckeUSmoothRep → Dic → NoF → Strict → UnitaryCuspLocalComponentUnitary → TotallyRealFunctoriality.SmallExponentRigidity → SupercuspidalCorrespondenceExists → C3two →
    ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → AllRankTwoTempered k := by
  intro hL auxiliary_property scu dic nof str uni smf sch c3 k _ tr π hu
  have T := c3 k ⟨⟨2, π⟩, two_pos, hu⟩ tr rfl
  refine ⟨⟨fun w φ h a ha => ?_, fun w φ h a ha => ?_⟩, fun v ρ hρ => ?_⟩
  · rw [(LocalHarmonicAnalysis.parR_iff π w φ).1 h] at ha; exact T.2.1 w a ha
  · rw [(LocalHarmonicAnalysis.parC_jC_iff_eq π w φ).1 h] at ha; exact T.2.2 w a ha
  have lf := LocalHarmonicAnalysis.locAll.1 k 2 π v
  refine locB_of_RIso (lf.2.2.1 ρ hρ) fun ι _ b ϖ a hb hϖ u => ?_
  have tp : TensorProductLocalParameters.TpF (AutomorphicTensorProduct.cf π two_pos) v := (((smf sch).2 k (AutomorphicTensorProduct.cf π two_pos) v hu).2.1).2 (T.1 v)
  have hq1 : (1 : ℝ) ≤ Fintype.card ι := by
    obtain ⟨i, -⟩ := (hb.2 0 (by simp))
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hs : 1 ≤ √(Fintype.card ι : ℝ) := Real.one_le_sqrt.2 hq1
  have hst := str hL k v (π.loc v) ι b ϖ a (uni k π v _ hu lf.1) (nof k π v _ lf.1) hb hϖ u
  have hn : ‖(ϖ : Fv k v)‖ = (Fintype.card ι : ℝ)⁻¹ := by
    rw [((hL k v).2.1 ϖ).1.1 hϖ, SymplecticTransfer.qv, (hL k v).1 ι b hb]
  have one : ∀ (χ : (Fv k v)ˣ →* ℂˣ) (t : ℝ), (t = 0 ∨ t = 1 / 2 ∨ t = -1 / 2) → (∀ u, ‖(χ u : ℂ)‖ = ‖(u : Fv k v)‖ ^ t) →
      a = √(Fintype.card ι) * χ ϖ → ‖a‖ ≤ √(Fintype.card ι) := fun χ t ht hχ e =>
    bd hq1 ht (by rw [e, norm_mul, hχ, hn]; simp) hst
  rcases dic k π v tp with s | ⟨χ, t, S, ht⟩
  · rw [scu hL k v _ ι b ϖ a lf.1.1.1 s hb hϖ u]; simp
  · rcases auxiliary_property hL k v _ _ _ ι b ϖ a lf.1.1.1 S hb hϖ u with e | e | e
    · rw [e]; simp
    · exact one _ _ (ht 0).1 (ht 0).2 e
    · exact one _ _ (ht 1).1 (ht 1).2 e
end GT
end
end
section
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace Tr
section
variable {k₁ k₂ : Type} [NormedField k₁] [NormedField k₂]
theorem map_n (c : k₁ ≃+* k₂) (x : k₁) : GeneralLinearGroup.map c.toRingHom (n x) = n (c x) :=
  Units.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [n])
theorem map_diag (c : k₁ ≃+* k₂) (a d : k₁ˣ) : GeneralLinearGroup.map c.toRingHom (diag a d) =
    diag (Units.map c.toRingHom.toMonoidHom a) (Units.map c.toRingHom.toMonoidHom d) :=
  Units.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [diag])
theorem locB_of_comp_isometry (c : k₁ ≃+* k₂) (hc : Isometry c) (ρ : Rp (G2 k₂))
    (h : LocB (⟨ρ.Y, ρ.π.comp (GeneralLinearGroup.map c.toRingHom)⟩ : Rp (G2 k₁))) : LocB ρ := by
  intro ι _ b ϖ a hb hϖ ⟨y, y0, y1, y2⟩
  have hn : ∀ x, ‖c x‖ = ‖x‖ := hc.norm_map_of_map_zero (map_zero _)
  have hs : ∀ x, ‖c.symm x‖ = ‖x‖ := fun x => by rw [← hn, c.apply_symm_apply]
  have hd : ∀ x i, ‖x - c.symm (b i)‖ = ‖c x - b i‖ := fun x i => by
    rw [← hn, map_sub, c.apply_symm_apply]
  let ϖ' : k₁ˣ := Units.map c.symm.toRingHom.toMonoidHom ϖ
  have e1 : Units.map c.toRingHom.toMonoidHom ϖ' = ϖ := Units.ext (c.apply_symm_apply _)
  have e2 : Units.map c.toRingHom.toMonoidHom (1 : k₁ˣ) = 1 := map_one _
  have hϖ' : ‖(ϖ' : k₁)‖ = ‖(ϖ : k₂)‖ := hs _
  refine h ι (fun i => c.symm (b i)) ϖ' a ⟨fun i => (hs _).trans_le (hb.1 i), fun x hx => ?_⟩
    ⟨hϖ'.trans_lt hϖ.1, fun x hx => ?_⟩ ⟨y, y0, fun x hx => ?_, ?_⟩
  · simpa only [hd] using hb.2 (c x) ((hn x).trans_le hx)
  · rw [hϖ', ← hn]; exact hϖ.2 _ ((hn x).trans_lt hx)
  · show ρ.π (GeneralLinearGroup.map c.toRingHom (n x)) y = y
    rw [map_n]; exact y1 _ ((hn x).trans_le hx)
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) y2
    show ρ.π (GeneralLinearGroup.map c.toRingHom (n (c.symm (b i)) * diag ϖ' 1)) y = _
    rw [map_mul, map_n, map_diag, e1, e2, c.apply_symm_apply]
end
section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K)
include σ
theorem isTotallyComplex_transfer [IsTotallyComplex K] : IsTotallyComplex k := ⟨fun v => by
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro h
  have : (v.comap (σ.symm : K →+* k)).IsReal := (InfinitePlace.isReal_comap_iff σ.symm).2 h
  exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) this⟩
theorem cm_of [IsCMField K] : IsCMField k := by
  have := isTotallyComplex_transfer σ
  let F := maximalRealSubfield K
  let _ : Algebra F k := ((σ.symm : K →+* k).comp (algebraMap F K)).toAlgebra
  have hf : Module.finrank F k = 2 := by
    rw [← Algebra.IsQuadraticExtension.finrank_eq_two F K]
    exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl F) σ.symm.symm (by ext x; simp [RingHom.algebraMap_toAlgebra])
  have : Algebra.IsQuadraticExtension F k := { finrank_eq_two' := hf }
  exact IsCMField.ofCMExtension F k
theorem cjG_jR_rpE (w : RP K) (h : GL (Fin 2) ℝ) : cjG σ (jR (rpE σ w) h) = jR w h := by
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => ?_)) ?_
  · by_cases e : w' = w
    · subst e; simp [cjG, jR]
    · have : rpE σ w' ≠ rpE σ w := fun z => e ((rpE σ).injective z)
      simp [cjG, jR, e, this]
  · simp [cjG, jR]
  · simp [cjG, jR]
theorem conjugateMap_complexPlaceEmbedding (w : CP K) (h : GL (Fin 2) ℂ) :
    cjG σ (jC (cpE σ w) h) = jC w (GeneralLinearGroup.map (tau σ w) h) := by
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => ?_)) ?_
  · simp [cjG, jC]
  · by_cases e : w' = w
    · subst e; simp [cjG, jC]
    · have : cpE σ w' ≠ cpE σ w := fun z => e ((cpE σ).injective z)
      simp [cjG, jC, e, this]
  · simp [cjG, jC]
theorem unitary_of_conjugate {π : Cusp K (Fin 2)} (hu : π.Unitary) {π' : Cusp k (Fin 2)}
    (e : π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ))) : π'.Unitary := by
  obtain ⟨s, s0, hs⟩ := hu
  refine ⟨s, s0, fun φ hφ t g => ?_⟩
  rw [e] at hφ
  obtain ⟨f, hf, rfl⟩ := hφ
  show f (cjG σ (scA (aI t) * g)) = _ * f (cjG σ g)
  rw [adelicTransport_mul, adelicTransport_adelicScalar, ideleTransport_archIdele]
  exact hs f hf t _
theorem allRankTwoTempered_transfer (h : AllRankTwoTempered k) : AllRankTwoTempered K := fun π hu => by
  let π' : Cusp k (Fin 2) := ⟨_, isCusp_map_adelicTransport σ π.2⟩
  have e : π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)) := rfl
  obtain ⟨⟨t1, t2⟩, t3⟩ := h π' (unitary_of_conjugate σ hu e)
  let Θ : GA k (Fin 2) →* GA K (Fin 2) := (cjE σ).toMulEquiv.toMonoidHom
  have su : Function.Surjective Θ := (cjE σ).surjective
  have hV : ∀ φ ∈ π.1, φ ∘ Θ ∈ π'.1 := fun φ h => ⟨φ, h, rfl⟩
  refine ⟨⟨fun w φ hp a ha => t1 (rpE σ w) φ ?_ a ha, fun w φ hp a ha => ?_⟩, fun v ρ hρ => ?_⟩
  · obtain ⟨β, a, ε, a0, a1, a2, m⟩ := hp
    exact ⟨β, a, ε, a0, a1, a2, Loc.maps_aut (.id _) (fun _ => rfl) (fun _ h => h) (fun X => ⟨X, fun _ => rfl⟩) Θ su
      (fun g => cjG_jR_rpE σ w g) hV (fun _ h => h) (fun _ h => h) m⟩
  · rcases tau_or σ w with z | z
    · obtain ⟨b, a1, a2, m⟩ := hp
      refine t2 (cpE σ w) φ ⟨b, a1, a2, Loc.maps_aut (.id _) (fun _ => rfl) (fun _ h => h) (fun X => ⟨X, fun _ => rfl⟩) Θ su
        (fun g => (conjugateMap_complexPlaceEmbedding σ w g).trans ?_) hV (fun _ h => h) (fun _ h => h) m⟩ a ha
      rw [z]; exact congrArg _ (Units.ext (Matrix.ext fun _ _ => rfl))
    · exact t2 (cpE σ w) _ (Loc.complexParameter_conj Θ su (fun g => (conjugateMap_complexPlaceEmbedding σ w g).trans (by rw [z]; rfl)) hV hp) (-a.1, a.2)
        (Multiset.mem_map_of_mem (fun a : ℤ × ℂ => (-a.1, a.2)) ha)
  · obtain ⟨c, c1, c2, c3⟩ := LocalHarmonicAnalysis.locAll.2.2.2 k K σ 2 π' π (plE σ v) v ((isConj_iff σ).2 rfl) (over_placeTransport σ v)
    exact locB_of_RIso ((LocalHarmonicAnalysis.locAll.1 K 2 π v).2.2.1 ρ hρ) (locB_of_comp_isometry c c1 _ (t3 _ _ c3))
end
end Tr
end GT
end
end
section
open NumberField
noncomputable section
namespace GT
theorem asmT : AsmT := fun hL auxiliary_property scu dic nof str uni smf sch c3 =>
  allRankTwoTempered_of_TRCM hL auxiliary_property (fun hL K _ _ v ρ ι _ b ϖ a _ s hb hϖ u => scu hL K v ρ ι b ϖ a s hb hϖ u) dic nof str uni smf sch c3
theorem trans : Trans := fun H K _ _ tr => by
  let f : K →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let L : CharactersWithLocalConditions.Fld := f.fieldRange
  let σ : K ≃+* L := (AlgEquiv.ofInjectiveField f).toRingEquiv
  have : NumberField L := NumberField.of_ringEquiv K L σ
  refine Tr.allRankTwoTempered_transfer σ.symm (H L ?_)
  rcases tr with t | t
  · exact .inl (IsTotallyReal.ofRingEquiv σ)
  · exact .inr (Tr.cm_of σ.symm)
end GT
end
end
