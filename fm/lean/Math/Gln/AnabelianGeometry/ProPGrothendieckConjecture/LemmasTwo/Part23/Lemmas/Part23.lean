import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  (X : Mx (cy p K Ω) g n P E)
theorem mem_sUnion_marks_of_classPreservedAt (p2 : p ≠ 2) {𝓘} (c : SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 X.j.toMonoidHom X.π.toMonoidHom) (ι : Ω →+* PadicAlgCl p) {y : P} (my : MaxCyc y) (ke : ClassPreservedAt X ι y) : y ∈ ⋃₀ 𝓘 := by
  by_contra ny
  have ex : X.π.toMonoidHom.ker = X.j.toMonoidHom.range := Subgroup.ext X.ex
  obtain ⟨κ, k, f⟩ := exists_conj_action_fc_at_place ι p2 X.inj ex c
  let N := pairsOverEmbedding X.π.toMonoidHom ι
  have : CompactSpace N := isCompact_iff_compactSpace.1 (isClosed_pairsOverEmbedding ι X.π.continuous).isCompact
  let j : P →* N := ((MonoidHom.inl _ _).comp X.j.toMonoidHom).codRestrict _ fun q y => congrArg (fun s : Ω ≃ₐ[K] Ω => ι (s y)) ((X.ex _).2 ⟨q, rfl⟩)
  obtain ⟨-, -, R⟩ := MarkedSurfaceGroups.arithmeticGroup_holds p P N j (κ.comp ((MonoidHom.fst _ _).comp N.subtype)) ((MonoidHom.snd _ _).comp N.subtype) p2 ((X.j.continuous.prodMk continuous_const).subtype_mk _)
    (fun a b e => X.inj (congrArg (·.1.1) e)) (continuous_snd.comp continuous_subtype_val) (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact isOpen_snd_image_pairsOverEmbedding ι X.surj) rfl
    (fun e q => Subtype.ext (Prod.ext (k e.1.1 q) (show 1 = e.1.2 * 1 * e.1.2⁻¹ by simp)))
    (fun z o => (ex.le (AlgEquiv.ext fun y => ι.injective ((z.2 y).trans (DFunLike.congr_fun o _)))).imp fun q e => MulEquiv.ext fun x => X.inj ((k _ _).trans (by
      change z.1.1 * X.j x * z.1.1⁻¹ = X.j (q * x * q⁻¹)
      rw [map_mul, map_mul, map_inv, show X.j q = z.1.1 from e]))) 𝓘 f
  refine R y my ny ?_
  have h1 : ∀ᶠ e : N in 𝓝 1, ∃ q : P, κ e.1.1 y ∈ Cyc (q * y * q⁻¹) := by
    have t : Tendsto (Subtype.val : N → E × padicAbsGaloisGroup p) (𝓝 1) (𝓝 1) := continuous_subtype_val.tendsto' _ _ rfl
    filter_upwards [t.eventually ke] with e he
    obtain ⟨q, hq⟩ := he e.2
    exact ⟨q, (Subgroup.mem_map_iff_mem (f := X.j.toMonoidHom) X.inj).1 (by rw [k]; exact hq)⟩
  obtain ⟨V, hV, oV, mV⟩ := mem_nhds_iff.1 h1
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oV mV
  exact ⟨U.toOpenSubgroup, fun e he _ => hV (hU he)⟩
theorem proP_cover_lemma_holds : NcU := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 l c lx
  have ex : X.π.toMonoidHom.ker = X.j.toMonoidHom.range := Subgroup.ext X.ex
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  refine ⟨lm_main X.j.continuous X.inj ex (fun e y m => lm_cusp X e y m) lx, fun z h => ?_, fun ι => ?_⟩
  · by_contra hz
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
    have : Algebra.IsAlgebraic ℚ Ω := .trans ℚ K Ω
    let ι : Ω →+* PadicAlgCl p := (IsAlgClosed.lift : Ω →ₐ[ℚ] PadicAlgCl p).toRingHom
    obtain ⟨κ, k, -⟩ := exists_conj_action_fc_at_place ι p2 X.inj ex c
    have ke : ClassPreservedAt X ι z := ((continuous_fst.tendsto' (1 : E × padicAbsGaloisGroup p) 1 rfl).eventually h).mono fun e o _ => o
    obtain ⟨w, m, o, kw⟩ := G.c1_hull (X := X) (κ₀ := κ) k (by omega) hz ke
    obtain ⟨_, rfl | ⟨i, q, rfl⟩, u⟩ := mem_sUnion_marks_of_classPreservedAt X p2 c ι m kw
    · exact m.1 u
    · exact o ⟨i, q, (G.mem_procyclic_closure_conj_padicLine_iff _ q w).2 u⟩
  · obtain ⟨κ, k, w, -⟩ := exists_conj_action_wg_and_dense_finite ι p2 X.j.continuous X.inj X.π.continuous X.surj ex c
    exact ⟨(κ ·), k, w⟩
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
