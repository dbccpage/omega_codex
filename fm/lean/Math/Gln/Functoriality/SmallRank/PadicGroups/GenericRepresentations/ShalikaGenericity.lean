import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CuspForms
import Gln.Functoriality.SmallRank.AutomorphicForms.FourierExpansion.Main
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.StandardCharacter
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.ProductFormulaRings
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.WhittakerDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.FinitenessAndBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open SymplecticTransfer hiding IndS dualP
open Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
variable {n : ℕ}
section
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {ψ : AddChar (AdelicSymplecticBasics.Fv F v) Circle}
theorem gen_iff {ρ : Rp (GLv (Fin n) v)} : Generic ρ ψ ↔ ∃ Λ : ρ.Y →ₗ[ℂ] ℂ, Λ ≠ 0 ∧
    ∀ u, UniT u → ∀ y, Λ (ρ.π u y) = (ψ (supA u.val) : ℂ) * Λ y :=
  ⟨fun ⟨_, ⟨Λ, h, y, e⟩, h0⟩ => ⟨Λ, by rintro rfl; exact h0 e, h⟩, fun ⟨Λ, h0, h⟩ =>
    let ⟨y, hy⟩ := DFunLike.ne_iff.1 h0
    ⟨_, ⟨Λ, h, y, rfl⟩, fun e => hy (by simpa using congrFun e 1)⟩⟩
theorem gen_iso {ρ ρ' : Rp (GLv (Fin n) v)} : IsIsomorphicRep ρ ρ' → Generic ρ' ψ → Generic ρ ψ := fun ⟨e, he⟩ h =>
  let ⟨Λ, a, b⟩ := gen_iff.1 h
  gen_iff.2 ⟨Λ ∘ₗ e.toLinearMap, fun z => a (LinearMap.ext fun y => by simpa using LinearMap.congr_fun z (e.symm y)),
    fun u hu y => by simp [he, b u hu]⟩
theorem gen_tw {ρ : Rp (GLv (Fin n) v)} {z} : Generic (ρ.tw z) ψ ↔ Generic ρ ψ := by
  rw [gen_iff, gen_iff]
  refine exists_congr fun Λ => and_congr_right fun _ => forall₂_congr fun u hu => ?_
  have : (ρ.tw z).π u = ρ.π u := by
    show (‖u.val.det‖ : ℂ) ^ z • ρ.π u = _
    rw [det_of_isUpperTriangular fun a b l => (hu a b l.le).trans (one_apply_ne l.ne'),
      Finset.prod_eq_one fun a _ => by simpa using hu a a le_rfl]; simp
  rw [this]; rfl
end
section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (AdelicSymplecticBasics.Pl F)}
theorem gl_ext {a b : GL (Fin n) (SymplecticTransfer.Af F S0)}
    (h : ∀ v, GeneralLinearGroup.map (finiteAdeleEval v) a = GeneralLinearGroup.map (finiteAdeleEval v) b) : a = b :=
  Units.ext (Matrix.ext fun i j => finiteAdelesAway_ext fun v => congrArg (·.val i j) (h v))
theorem local_unipotent_embedding_spec [NeZero n] (ψ : GlobalAddCharacter F S0) {w : Pf F S0} {u} {U : AdelicGL F S0 (Fin n)} (hu : UniT u) (h1 : U.1 = 1) (h : EmbAt w u U.2) :
    U ∈ LeviUnipotentRadical F S0 n ∧ ψL ψ U = ψ.loc w (supA u.val) ∧
      ∀ b : AdelicGL F S0 (Fin n), GeneralLinearGroup.map (finiteAdeleEval w) b.2 = 1 → b * U = U * b := by
  obtain ⟨h2, h3⟩ := h
  refine ⟨LatticeCoverIntegrals.mem_leviUnipotentRadical_iff_unitriangular.2 ⟨fun _ _ _ => by rw [h1]; rfl, fun i k l => finiteAdelesAway_ext fun w' => ?_⟩, ?_,
    fun b hb => Prod.ext (by simp [h1]) (gl_ext fun w' => ?_)⟩
  · by_cases e : w' = w
    · subst e
      refine Eq.trans (congrArg (·.val i k) h2) ((hu i k l).trans ?_)
      simp [one_apply, apply_ite (finiteAdeleEval w')]
    · refine Eq.trans (congrArg (·.val i k) (h3 w' e)) ?_
      simp [one_apply, apply_ite (finiteAdeleEval w')]
  · rw [SymplecticTransfer.ψL, h1, finprod_eq_single _ w fun w' e => by
      rw [← superdiagonalSum_map₂, show U.2.val.map (finiteAdeleEval w') = 1 from congrArg Units.val (h3 w' e)]; simp,
      ← superdiagonalSum_map₂ (finiteAdeleEval w), show U.2.val.map (finiteAdeleEval w) = u.val from congrArg Units.val h2]
    simp [GlobalAddCharacter.re]
  · by_cases e : w' = w
    · subst e; simp [hb]
    · simp [h3 w' e]
theorem generic_of_whittaker_ne_zero (hn : 0 < n) (ψ : GlobalAddCharacter F S0) (l : LeviMeasureData F S0 n) (w : Pf F S0) (σ : Rp (GLv (Fin n) w.1))
    (J : GLv (Fin n) w.1 → AdelicGL F S0 (Fin n)) (hJ : ∀ g, (J g).1 = 1 ∧ EmbAt w g (J g).2)
    (Φ : σ.Y →ₗ[ℂ] (AdelicGL F S0 (Fin n) → ℂ)) (ct : ∀ y, Continuous (Φ y))
    (Γ : ∀ y, ∀ γ ∈ ΓL F S0 (Fin n), ∀ a, Φ y (γ * a) = Φ y a) (eq : ∀ g y, Φ (σ.π g y) = rt (J g) (Φ y))
    {y a} (ha : SymplecticTransfer.WL ψ l (Φ y) a ≠ 0) : Generic σ (ψ.loc w) := by
  have : NeZero n := ⟨hn.ne'⟩
  set b := a * (J (GeneralLinearGroup.map (finiteAdeleEval w) a.2))⁻¹ with eb
  have hb : GeneralLinearGroup.map (finiteAdeleEval w) b.2 = 1 := by simp [b, (hJ _).2.1]
  let Λ : σ.Y →ₗ[ℂ] ℂ :=
    { toFun := fun y => SymplecticTransfer.WL ψ l (Φ y) b
      map_add' := fun x y => by rw [← E4.whittaker_add₂ (ct x) (ct y), map_add]
      map_smul' := fun c x => by rw [RingHom.id_apply, smul_eq_mul, ← E4.leviWhittaker_smul, map_smul] }
  have hΛ : ∀ y, Λ y = SymplecticTransfer.WL ψ l (Φ y) b := fun _ => rfl
  refine gen_iff.2 ⟨Λ, fun z => ha ?_, fun u hu y => ?_⟩
  · have := LinearMap.congr_fun z (σ.π (GeneralLinearGroup.map (finiteAdeleEval w) a.2) y)
    rwa [hΛ, eq, E4.leviWhittaker_rightTranslate, eb, inv_mul_cancel_right] at this
  · obtain ⟨h1, h2, h3⟩ := local_unipotent_embedding_spec ψ hu (hJ u).1 (hJ u).2
    rw [hΛ, hΛ, eq, E4.leviWhittaker_rightTranslate, h3 b hb, LatticeCoverIntegrals.whittaker_unipotent_mul₂ (Γ y) h1, h2]
end
theorem shalika_generic_loc_of_unitary_cusp (I : T.Inv) (C : T.Cmp) (L : T.LocalComponentsAdmissible) (K : SymmetricPowerDeduction.TotallyRealSubfield) (v : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K) (hn : 0 < n) (π : Cusp K.K (Fin n))
    (u : π.Unitary) : Generic (π.loc v) (psi (pt K v)) := by
  have := K.tr
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨E, C, e1, e0, -, e2, e3, e4⟩ := C K.K ∅ (Fin n) n (.refl _)
  obtain ⟨ρ, t, rfl⟩ := e4 hn π u
  obtain ⟨-, e4, c0, e5, -⟩ := e3 ρ t
  rw [e4]
  refine gen_iso (RIso.symm ((L _ _ _ v).2.2.1 _ ((L _ _ _ v).2.2.2.2.1 _))) (gen_tw.2 ?_)
  obtain ⟨g, j, j0, jm, je⟩ := (L _ _ (C ρ 0) v).1
  obtain ⟨ψ, -, -, hψ⟩ := LocalHarmonicAnalysis.stdPsi K ∅
  obtain ⟨l0⟩ := LocalHarmonicAnalysis.nonempty_LM K.K ∅ (n := n)
  let l : LeviMeasureData K.K ∅ n := ⟨ρ.m, l0.ν, l0.E, l0.q⟩
  have r : ∀ {A : Type} [CommRing A] (g : GL (Fin n) A), Units.map (Matrix.reindexAlgEquiv A A
    (OrderIso.refl (Fin n)).toEquiv).toMulEquiv.toMonoidHom g = g := fun g => Units.ext rfl
  simp only [r] at e1 e2
  let Φ := LinearMap.funLeft ℂ ℂ E.symm ∘ₗ j
  have hΦ : ∀ y a, Φ y a = j y (E.symm a) := fun _ _ => rfl
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 j0
  obtain ⟨a, ha⟩ : ∃ a, SymplecticTransfer.WL ψ l (Φ y) a ≠ 0 := by
    by_contra! h
    obtain ⟨-, φ, h1, h2⟩ := (e5 _).1 (jm y)
    have z := (LocalHarmonicAnalysis.inFourier' hn ψ l ρ.ρ ρ.cusp φ h1).1 (funext fun a => Eq.trans (by
      refine congrArg _ (funext fun u => ?_)
      rw [ex, E2.normOneProjection_mul, E2.normOneProjection_of_mem (adelicRadicalGL_le_normOne _ u.2), h2]; rfl) (h (SymplecticTransfer.pj a).1))
    refine hy (funext fun g => ?_)
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h3 := h2 ⟨E (AutomorphicRepresentationsGL.pj g).1, SymplecticTransfer.mem_normOneAdelicGL_iff.2 ((e0 _).trans (AutomorphicRepresentationsGL.mem_normOneSubgroup.1 (AutomorphicRepresentationsGL.pj g).2))⟩
    rw [← AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj g, c0 _ (jm y)]
    simpa [z] using h3.symm
  have := generic_of_whittaker_ne_zero hn ψ l ⟨v, by simp⟩ _ (fun g => E (finitePlaceEmbeddingGL v g)) (e2 ⟨v, by simp⟩) Φ
    (fun y => ((I _ _ _).2.2.1 _ (jm y)).1.comp E.symm.continuous) (fun y γ h a => by
      obtain ⟨γ, rfl⟩ := mem_ΓL.1 h
      simp only [hΦ, ← e1, map_mul, ContinuousMulEquiv.symm_apply_apply]
      exact ((I _ _ _).2.2.1 _ (jm y)).2 γ _) (fun g y => funext fun a => by simp [hΦ, je, rt]) ha
  rwa [hψ] at this
end AutomorphicRepresentationsGL.Red
namespace AutomorphicRepresentationsGL
theorem shalika_cuspidalComponentsGeneric_of_zelevinsky (W : WeilGroupTheorems) (Z7 : ZelevinskyGenericUnlinked) (I : T.Inv) (S : T.Cusps) (C : T.Cmp) (L : T.LocalComponentsAdmissible) : ShalikaCuspidalComponentsGeneric := fun K v n π ψ h => by
  have g := (L _ _ π v).1.1
  refine (Z7 (WeilDeligneTheory.pt K v) n _ ψ g h).2 ((Z7 (WeilDeligneTheory.pt K v) n _ _ g (W.psi.std _).2).1 ?_)
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hy
    exact Red.gen_iff.2 ⟨l, by rintro rfl; simp at hl, fun u _ y => by simp [Subsingleton.elim u 1, SymplecticTransfer.supA]⟩
  · obtain ⟨x, u⟩ := (S _ _ π).2.2.2.2.2.2 hn
    exact Red.gen_tw.1 (Red.gen_iso ((L _ _ _ v).2.2.1 _ ((L _ _ _ v).2.2.2.2.1 _)) (Red.shalika_generic_loc_of_unitary_cusp I C L K v hn _ u))
end AutomorphicRepresentationsGL
