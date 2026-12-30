import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.ObjectsAtPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG _root_.UnitaryShimuraModels.Om
namespace SuperspecialNeighbourLines
variable (c : Cy)
theorem l_zero : (c.L.l : c.κ) = 0 := by
  have h1 : (c.L.l : c.O₀) ∈ maximalIdeal c.O₀ := c.ov.1
  have h2 : c.r (c.L.l : c.O₀) ∈ maximalIdeal c.𝒪 := (map_mem_nonunits_iff c.r _).2 h1
  have h3 := (residue_eq_zero_iff _).2 h2
  rwa [map_natCast, map_natCast] at h3
variable {c}
theorem coord_iff {κ V : Type} [Field κ] [AddCommGroup V] [Module κ V] {b : Fin 2 → V} (hb : LinearIndependent κ b)
    (v ln : Fin 2 → κ) : v 0 • b 0 + v 1 • b 1 ∈ Submodule.span κ {ln 0 • b 0 + ln 1 • b 1} ↔ ∃ a : κ, v = a • ln := by
  rw [Submodule.mem_span_singleton]
  refine exists_congr fun a => ⟨fun h => ?_, fun h => by simp [h, smul_add, smul_smul]⟩
  have h0 := Fintype.linearIndependent_iff.1 hb (fun i => a * ln i - v i) (by
    rw [Fin.sum_univ_two, sub_smul, sub_smul, mul_smul, mul_smul, sub_add_sub_comm, ← smul_add, h, sub_self])
  funext i
  simpa [sub_eq_zero] using (sub_eq_zero.1 (h0 i)).symm
theorem line_at (hL : Lines) (hO : ObjAt) (w : c.D.I) (J : HeckeCorrespondenceScheme₂ c.toCx w 1) {u₀ : NaiveModuliObject₃ c.i c.κ} {d : u₀.X.Lie}
    {b : Fin 2 → d.V} {x₀ : Sp c.κ ⟶ c.S.X} (hA : c.toCx.At c.sκ x₀ u₀) (hS : c.L.SSp w (underlyingSchemeWithAction u₀))
    (hb : LinearIndependent c.κ b) (hspan : Submodule.span c.κ (Set.range b) = c.L.LieAtPlace (c.L.c w) (underlyingSchemeWithAction u₀) d)
    {T : Type} [CommRing T] [Algebra c.κ T] [IsNoetherianRing T] [Algebra T c.κ]
    (hid : (algebraMap T c.κ).comp (algebraMap c.κ T) = RingHom.id _) {zT : Sp T ⟶ J.C} {uT u' : NaiveModuliObject₃ c.i T}
    {g₀ : uT.X.A ⟶ u₀.X.A} (hN : IsBaseChangeUpToBundles (algebraMap c.κ T) u₀ uT g₀) {φ ρ : Hom uT.X u'.X}
    (hR : J.Rep (c.sT T) zT uT u' φ) {bb : c.D.O} (hun : c.L.IsUnitAtPlace₂ (c.L.c w) bb)
    (hφ : Hom.comp φ (End.h (uT.ι bb)) = Hom.comp ρ (c.L.mul (underlyingSchemeWithAction uT) 1)) {dT : uT.X.Lie} {d' : u'.X.Lie}
    {Dρ : dT.V →ₗ[T] d'.V} (hD : Lie.IsDifferentialOf dT d' ρ Dρ) {m : Fin 2 → dT.V}
    (hm : ∀ j, IsTangentVectorBaseChange (algebraMap c.κ T) d dT g₀ (b j) (m j)) (ln : Fin 2 → c.κ)
    (hln : ∀ u'' φ'', J.Rep c.sκ (spm (algebraMap T c.κ) ≫ zT) u₀ u'' φ'' →
      c.L.IsLine w (X := underlyingSchemeWithAction u₀) (Y := underlyingSchemeWithAction u'') d φ'' (Submodule.span c.κ {ln 0 • b 0 + ln 1 • b 1}))
    (v : Fin 2 → c.κ) : (∑ j, v j • ((1 : c.κ) ⊗ₜ[T] Dρ (m j)) = 0) ↔ ∃ a : c.κ, v = a • ln := by
  haveI : IsAlgClosed c.κ := c.tr.cl'
  obtain ⟨g, hg, hNg⟩ := BaseChangeSectionCharts.exists_section_naiveBaseChange hid hN
  obtain ⟨v', g', hv⟩ := (SG.Done.object_baseChange_holds₂ c.k c.D T c.κ (algebraMap T c.κ)).1 c.i u'
  have hNv : IsBaseChangeUpToBundles (algebraMap T c.κ) u' v' g' := CorrespondenceObjectBaseChange.naiveBaseChange_of_moduliBaseChange (CorrespondenceObjectBaseChange.moduliBaseChange_of_baseChange₂ hv)
  obtain ⟨φ', hφ'⟩ := _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ hNg.1 hNv.1 φ
  obtain ⟨ρ', hρ'⟩ := _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ hNg.1 hNv.1 ρ
  have hs : (algebraMap T c.κ).comp (c.sT T) = c.sκ := by
    rw [Cy.sT, ← RingHom.comp_assoc, hid, RingHom.id_comp]
  have hR' : J.Rep c.sκ (spm (algebraMap T c.κ) ≫ zT) u₀ v' φ' :=
    hs ▸ J.bc (algebraMap T c.κ) u₀ v' φ' g g' hR hNg hNv hφ'
  have hcomp : Hom.comp φ' (End.h (u₀.ι bb)) = c.L.l • ρ' := by
    have hl : c.L.l • ρ' = Hom.comp ρ' (c.L.mul (underlyingSchemeWithAction u₀) 1) := by
      rw [SplitPlaceIdempotents₂.mul, pow_one, _root_.UnitaryShimuraModels.LevelGroupActionPolarization.comp_nsmul_right]
      exact congrArg _ (Hom.ext' (Category.id_comp _)).symm
    have e1 : Hom.m (Hom.comp φ' (End.h (u₀.ι bb))) ≫ g' = g ≫ Hom.m (Hom.comp φ (End.h (uT.ι bb))) := by
      simp only [Hom.comp_m, Category.assoc]
      rw [hφ', ← Category.assoc, hNg.2.1 bb, Category.assoc]
    have e2 : Hom.m (Hom.comp ρ' (c.L.mul (underlyingSchemeWithAction u₀) 1)) ≫ g' = g ≫ Hom.m (Hom.comp ρ (c.L.mul (underlyingSchemeWithAction uT) 1)) := by
      simp only [Hom.comp_m, Category.assoc]
      rw [hρ', ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ Hom.m ρ) (_root_.UnitaryShimuraModels.IntegralPointsContraction.baseChange_nsmul_id_comm hNg.1 _)
    rw [hl]
    exact _root_.UnitaryShimuraModels.IntegralPointsContraction.hom_ext_of_baseChange₂ hNv.1 (by rw [e1, e2, hφ])
  have hlocal : IsLocalHom c.sκ := inferInstanceAs (IsLocalHom ((residue c.𝒪).comp c.r))
  have hrk : c.L.HasHeightFourDimensionTwo (underlyingSchemeWithAction u₀) := (hO c.toCx).2.2.2.2.2.2 c.κ c.sκ _ u₀ hA
  have hp₀ := ((hO c.toCx).2.2.2.1 c.κ c.sκ _ u₀ hA).2.2
  have hp₁ := ((hO c.toCx).2.2.2.1 c.κ c.sκ _ v' (J.at₁ hR')).2.2
  obtain ⟨ℓ₀, -, -, -, hu⟩ := (hL c.D.O c.D.I c.L c.D.g c.κ (l_zero c) w c.i.t (underlyingSchemeWithAction u₀) (pcl u₀) d c.ht hrk hp₀ hS).1
    ⟨underlyingSchemeWithAction v', pcl v', hp₁, φ'⟩ (J.typ hR').1
  have hT : c.L.TangentKernelAtPlace₂ (c.L.c w) (underlyingSchemeWithAction u₀) d ρ' = Submodule.span c.κ {ln 0 • b 0 + ln 1 • b 1} :=
    (hu _ ⟨bb, ρ', hun, hcomp, rfl⟩).trans (hu _ (hln v' φ' hR')).symm
  obtain ⟨⟨dv⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds c.κ c.D.g v'.X
  obtain ⟨Dσ, hDσ, -⟩ := _root_.UnitaryShimuraModels.lieD_holds c.κ c.D.g c.D.g u₀.X v'.X d dv ρ'
  obtain ⟨e', he', -⟩ := tan_e hNv.1 d' dv
  obtain ⟨e₂, he₂, -⟩ := tan_e hNg.1 dT d
  have hb1 : ∀ j, IsTangentVectorBaseChange (algebraMap T c.κ) dT d g (m j) (b j) := fun j => by
    have t1 : IsTangentVectorBaseChange ((algebraMap T c.κ).comp (algebraMap c.κ T)) d d (g ≫ g₀) (b j) (e₂ (1 ⊗ₜ m j)) :=
      tan_comp (hm j) (he₂ (m j))
    rw [hg] at t1
    have hB : IsBC ((algebraMap T c.κ).comp (algebraMap c.κ T)) u₀.X u₀.X (𝟙 _) := hid ▸ IsBC.id u₀.X
    have t2 := tan_uniq hB t1 (BaseChangeSectionCharts.tan_self d _ hid (b j))
    have t3 := he₂ (m j)
    rwa [t2] at t3
  have hD1 : ∀ j, e' (1 ⊗ₜ Dρ (m j)) = Dσ (b j) := fun j =>
    tan_uniq hNv.1 (he' _) (tan_D hρ' hD hDσ (hb1 j))
  have hx : v 0 • b 0 + v 1 • b 1 ∈ c.L.LieAtPlace (c.L.c w) (underlyingSchemeWithAction u₀) d := by
    rw [← hspan]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have h1 : (∑ j, v j • ((1 : c.κ) ⊗ₜ[T] Dρ (m j)) = 0) ↔ Dσ (v 0 • b 0 + v 1 • b 1) = 0 := by
    rw [← e'.map_eq_zero_iff (x := ∑ j, v j • ((1 : c.κ) ⊗ₜ[T] Dρ (m j))), map_sum, Fin.sum_univ_two, map_add, map_smul,
      map_smul, map_smul, map_smul, hD1, hD1]
  rw [h1, ← coord_iff hb, ← hT, SplitPlaceIdempotents₂.TangentKernelAtPlace₂, Submodule.mem_inf]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  exact ⟨fun h => ⟨hx, fun d'' D'' hD'' => BaseChangeSectionCharts.ker_indep hDσ hD'' h⟩, fun h => h.2 dv Dσ hDσ⟩
end SuperspecialNeighbourLines
theorem lineMat (hL : Lines) (hO : ObjAt) : LineMat := by
  intro c w J x' u₀ d b G₀ e p₀ ln hA hS hb hspan hpb hln z₀
  haveI := BaseChangeSectionCharts.locallyOfFiniteType_fibre_leg J hpb
  obtain ⟨T, _, _, _, u, _, hz, hup⟩ := BaseChangeSectionCharts.chart p₀ z₀.pt
  obtain ⟨uT, g₀, hg⟩ := (SG.Done.object_baseChange_holds₂ c.k c.D c.κ T (algebraMap c.κ T)).1 c.i u₀
  have hN : IsBaseChangeUpToBundles (algebraMap c.κ T) u₀ uT g₀ := CorrespondenceObjectBaseChange.naiveBaseChange_of_moduliBaseChange (CorrespondenceObjectBaseChange.moduliBaseChange_of_baseChange₂ hg)
  have hx : spm (algebraMap c.κ T) ≫ x'.1 ≫ c.ia = (u ≫ e) ≫ J.c₂ := by
    rw [← hup, Category.assoc, Category.assoc, hpb.w]
  have hAT : c.toCx.At (c.sT T) ((u ≫ e) ≫ J.c₂) uT := by
    rw [← hx]
    exact ((hO c.toCx).2.2.1 c.κ T c.sκ (algebraMap c.κ T) _ u₀ uT hA).2 ⟨g₀, hN⟩
  obtain ⟨u', hu'⟩ := (hO c.toCx).1 T (c.sT T) ((u ≫ e) ≫ J.c₁) (by
    rw [Category.assoc, J.ov, ← Category.assoc]
    exact (hO c.toCx).2.1 T (c.sT T) _ uT hAT)
  obtain ⟨φ, hR⟩ := J.ex (c.sT T) (u ≫ e) uT u' hAT hu'
  obtain ⟨bb, ρ, hun, hφ⟩ := (J.atPlace₃ hR).2.2
  obtain ⟨⟨dT⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds T c.D.g uT.X
  obtain ⟨⟨d'⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds T c.D.g u'.X
  obtain ⟨Dρ, hD, -⟩ := _root_.UnitaryShimuraModels.lieD_holds T c.D.g c.D.g uT.X u'.X dT d' ρ
  obtain ⟨eT, heT, -⟩ := tan_e hN.1 d dT
  obtain ⟨r, lam, hlam⟩ := BaseChangeSectionCharts.split_funcs T d'.V
  refine ⟨T, _, _, u, inferInstance, r, Matrix.of fun i j => lam i (Dρ (eT (1 ⊗ₜ b j))), hz, hup, fun σ z hzσ v => ?_⟩
  letI : Algebra T c.κ := σ.toRingHom.toAlgebra
  have hid : (algebraMap T c.κ).comp (algebraMap c.κ T) = RingHom.id _ := RingHom.ext fun a => σ.commutes a
  have key := SuperspecialNeighbourLines.line_at hL hO w J hA hS hb hspan hid hN hR hun hφ hD (fun j => heT (b j)) (ln z)
    (fun u'' φ'' h => hln z u'' φ'' (by rw [hzσ, Category.assoc]; exact h)) v
  rw [← key, hlam c.κ 2 v fun j => Dρ (eT (1 ⊗ₜ b j))]
  rw [funext_iff]
  exact forall_congr' fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply]
    rfl
end MiddleDegreeVanishing.HeckeCorrespondence
