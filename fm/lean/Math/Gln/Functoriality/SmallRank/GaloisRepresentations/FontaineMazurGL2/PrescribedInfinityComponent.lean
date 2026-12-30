import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.IdeleCharacterExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.TwistingCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
section
open scoped NumberField Topology Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter WithZero QuaternionJacquetLanglands.HeckeCharacterExtension₃ BaseChangeAndInduction.QuadraticCharacterInduction TotallyRealModularity.IdeleCharacterExtension₃
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke ev afH plE completionTransportEquiv localIdeleEmbedding₂ jIH principalIdele₂ RP CP uR iR iC)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.PrescribedInfinityComponent
abbrev ArchimedeanUnits (K : Type) [Field K] : Type := (RP K → ℝˣ) × (CP K → ℂˣ)
theorem exists_hecke_extension_prescribed_infinity {K : Type} [Field K] [NumberField K] {A : Type} [CommGroup A] (lam : ArchimedeanUnits K →* ℂˣ) (cl : Continuous lam)
    (j : A →* (FiniteAdeles₄ K)ˣ) (l : A →* ℂˣ) (B : Subgroup (FiniteAdeles₄ K)ˣ) (hB : IsOpen (B : Set (FiniteAdeles₄ K)ˣ))
    (h : ∀ a x, ∀ b ∈ B, io K a * j x * b = 1 → l x = lam (principalIdele₂ K a).1) :
    ∃ χ : Hecke K, (∀ x, χ.χ (x, 1) = lam x) ∧ ∀ x, χ.χ (1, j x) = l x := by
  let r : Kˣ →* ℂˣ := (lam.comp ((MonoidHom.fst _ _).comp (principalIdele₂ K)))⁻¹
  obtain ⟨μ, hμ⟩ := WeilDeligneTheory.B.extend_div div_C (((io K).coprod j).coprod B.subtype)
    ((r.coprod l).comp (MonoidHom.fst (Kˣ × A) B)) (by
      rintro ⟨⟨a, x⟩, b⟩ hz
      show (lam (principalIdele₂ K a).1)⁻¹ * l x = 1
      rw [h a x b b.2 hz, inv_mul_cancel])
  have h1 : ∀ a, μ (io K a) = r a := fun a => by simpa using hμ ((a, 1), 1)
  have h2 : ∀ x, μ (j x) = l x := fun x => by simpa using hμ ((1, x), 1)
  have h3 : ∀ b ∈ B, μ b = 1 := fun b hb => by simpa using hμ ((1, 1), ⟨b, hb⟩)
  have hc : Continuous μ := continuous_of_continuousAt_one _ (by
    rw [ContinuousAt, map_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hB.mem_nhds (one_mem B)] with x hx
    exact (h3 x hx).symm)
  refine ⟨⟨lam.coprod μ, (cl.comp continuous_fst).mul (hc.comp continuous_snd), fun a => ?_⟩, fun x => by simp,
    fun x => by simp [h2]⟩
  show lam (principalIdele₂ K a).1 * μ (io K a) = 1
  rw [h1]; exact mul_inv_cancel _
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
theorem ext4 (hd : Module.finrank F L = 2) (ω : Hecke F) (lam : ArchimedeanUnits L →* ℂˣ) (cl : Continuous lam)
    (hc : ∀ α : Fˣ, lam (principalIdele₂ L (Units.map (algebraMap F L).toMonoidHom α)).1 * ω.χ ((principalIdele₂ F α).1, 1) = 1) {w₀ w₁ : Pl L} (n : w₁ ≠ w₀)
    (e : w₁.under (𝓞 F) = w₀.under (𝓞 F)) : ∃ χ : Hecke L, (∀ x, χ.χ (x, 1) = lam x) ∧
      (∀ t, χ.χ (1, inc F L t) = (ω.χ (1, t))⁻¹) ∧ LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc w₀) := by
  let ωf : (FiniteAdeles₄ F)ˣ →* ℂˣ := ω.χ.comp (MonoidHom.inr _ _)
  have kO := ker_open ωf
    (ω.cont.comp (continuous_const.prodMk continuous_id : Continuous fun t : (FiniteAdeles₄ F)ˣ => ((1, t) : AutomorphicRepresentationsGL.IdeleGroup₃ F)))
  let C0 : Set (FiniteAdeles₄ F)ˣ := (UnitIdeles₂ F : Set (FiniteAdeles₄ F)ˣ) ∩ (ωf.ker : Set (FiniteAdeles₄ F)ˣ)ᶜ
  have C0c : IsCompact C0 := isCompact_unitIdeles.inter_right kO.isClosed_compl
  let p := (away w₀).comp (inc F L)
  have s1 : (p '' C0)ᶜ ∈ 𝓝 1 := (C0c.image ((away_cont w₀).comp continuous_finiteAdeleInclusion_units)).isClosed.isOpen_compl.mem_nhds
    fun ⟨x, hx, h1⟩ => hx.2 (by rw [← map_one p] at h1; rw [away_inc n e h1]; exact one_mem _)
  have : Infinite (AdelicSymplecticBasics.Pl L) := inferInstance
  obtain ⟨u₀, n1, n2⟩ := ((eventually_cofinite_ne w₀).and (eventually_cofinite_ne ((plE (cc L)).symm w₀))).exists
  have n3 : plE (cc L) u₀ ≠ w₀ := fun h => n2 (by rw [← h]; simp)
  let R0 : Set L := {x : L | IsIntegral ℤ x ∧ ∀ φ : L →+* ℂ, ‖φ x‖ ≤ 1}
  have R0f : R0.Finite := NumberField.Embeddings.finite_of_norm_le L ℂ 1
  let E : L →+* AdelicSymplecticBasics.Fv L u₀ := (ev u₀).comp (algebraMap L (FiniteAdeles₄ L))
  have s2 : (E '' (R0 \ {1}))ᶜ ∈ 𝓝 1 := (R0f.sdiff.image _).isClosed.isOpen_compl.mem_nhds fun ⟨x, hx, h1⟩ =>
    hx.2 (E.injective (by rw [h1, map_one]))
  let δ : (FiniteAdeles₄ L)ˣ →* (FiniteAdeles₄ L)ˣ := MonoidHom.id _ / cu L
  let q : (FiniteAdeles₄ L)ˣ →* AdelicSymplecticBasics.Fv L u₀ := ((ev u₀).toMonoidHom.comp (Units.coeHom _)).comp δ
  have cq : Continuous q := (AutomorphicRepresentationsGL.ev_cont u₀).comp (Units.continuous_val.comp
    (continuous_id.div' (Continuous.units_map _ AutomorphicRepresentationsGL.continuous_finiteAdeleTransport)))
  have h3 : (fun b : (FiniteAdeles₄ L)ˣ => away w₀ b⁻¹) ⁻¹' (p '' C0)ᶜ ∩ (fun b : (FiniteAdeles₄ L)ˣ => q b⁻¹) ⁻¹' (E '' (R0 \ {1}))ᶜ ∈ 𝓝 1 :=
    inter_mem (((away_cont w₀).comp continuous_inv).continuousAt.preimage_mem_nhds (by simpa using s1))
      ((cq.comp continuous_inv).continuousAt.preimage_mem_nhds (by simpa using s2))
  obtain ⟨B, oB, sB, BO⟩ := sub_small h3
  obtain ⟨χ, h1, h2⟩ := exists_hecke_extension_prescribed_infinity lam cl ((inc F L).coprod (jU w₀)) (ωf⁻¹.comp (MonoidHom.fst _ _)) B oB
    fun a ⟨t, u⟩ b hb hab => by
      obtain ⟨hb1, hb2⟩ := sB hb
      have bO : (jU w₀ u)⁻¹ * b⁻¹ ∈ UnitIdeles₂ L := mul_mem (inv_mem (jU_mem_OI u)) (BO (inv_mem hb))
      have e1 : io L a * inc F L t = (jU w₀ u)⁻¹ * b⁻¹ := by
        rw [← mul_inv]; refine eq_inv_of_mul_eq_one_left ?_
        rw [← hab]; simp [mul_assoc]
      have d1 : δ (inc F L t) = 1 := div_eq_one.2 (cu_inc_eq_inc t).symm
      have hδ : δ (io L a) = δ ((jU w₀ u)⁻¹ * b⁻¹) := by rw [← e1, map_mul, d1, mul_one]
      have a0 : (a : L) ≠ 0 := a.ne_zero
      have hval : (δ (io L a)).val = algebraMap L (FiniteAdeles₄ L) ((a : L) / star (a : L)) := by
        show (io L a / cu L (io L a)).val = _
        rw [div_eq_mul_inv, ← map_inv, ← map_inv]
        show algebraMap L (FiniteAdeles₄ L) a * afH (cc L) (algebraMap L (FiniteAdeles₄ L) ((a⁻¹ : Lˣ) : L)) = _
        rw [AutomorphicRepresentationsGL.finiteAdeleTransport_algebraMap, ← map_mul, Units.val_inv_eq_inv_val, map_inv₀, div_eq_mul_inv]; rfl
      have qu : q (jU w₀ u⁻¹) = 1 := by
        show ev u₀ (jU w₀ u⁻¹ / cu L (jU w₀ u⁻¹)).val = 1
        rw [div_eq_mul_inv, ← map_inv, ← map_inv, Units.val_mul, map_mul, ev_jU_of_ne n1, one_mul]
        show completionTransportEquiv _ u₀ (ev _ _) = 1
        rw [ev_jU_of_ne n3, map_one]
      have hr1 : (a : L) / star (a : L) = 1 := by
        by_contra hne
        refine hb2 ⟨_, ⟨r_mem (fun w => ?_) (norm_map_div_star_eq_one a0), hne⟩, ?_⟩
        · rw [← val_alg]
          have := mem_unitIdeles_iff₃.1 (show δ ((jU w₀ u)⁻¹ * b⁻¹) ∈ UnitIdeles₂ L from div_mem bO (cu_mem_OI bO)) w
          rwa [← hδ, hval] at this
        · show ev u₀ (algebraMap L _ _) = q b⁻¹
          rw [← hval, hδ, ← one_mul (q _), ← qu, ← map_mul, map_inv (jU w₀)]; rfl
      have hs : star (a : L) = a := by
        have : star (a : L) ≠ 0 := star_ne_zero.2 a0
        rw [div_eq_one_iff_eq this] at hr1; exact hr1.symm
      obtain ⟨a1, ha1⟩ := fixF hd hs
      have a10 : a1 ≠ 0 := by rintro rfl; exact a0 (by rw [ha1, map_zero])
      let α : Fˣ := Units.mk0 a1 a10
      have hα : io L a = inc F L (io F α) := Units.ext (by
        show algebraMap L (FiniteAdeles₄ L) a = finiteAdeleInclusion F L (algebraMap F (FiniteAdeles₄ F) a1)
        rw [finiteAdeleInclusion_algebraMap, ← ha1])
      have hy : inc F L (io F α * t) = (jU w₀ u)⁻¹ * b⁻¹ := by rw [map_mul, ← hα, e1]
      have yk : io F α * t ∈ ωf.ker := by
        by_contra hk
        refine hb1 ⟨_, ⟨mem_OI_of_inc_mem_OI (by rw [hy]; exact bO), hk⟩, ?_⟩
        show away w₀ (inc F L _) = away w₀ b⁻¹
        rw [hy, map_mul, ← map_inv, show away w₀ (jU w₀ u⁻¹) = 1 from funext fun w => ev_jU_of_ne w.2 _, one_mul]
      have hαk : ω.χ ((principalIdele₂ F α).1, 1) * ωf (io F α) = 1 := (LocalCoefficients.BaseChangeRankOne.split ω _).symm.trans (ω.triv α)
      rw [MonoidHom.mem_ker, map_mul] at yk
      have := hc α
      rw [show Units.map (algebraMap F L).toMonoidHom α = a from Units.ext ha1.symm] at this
      show (ωf t)⁻¹ = _
      rw [eq_inv_of_mul_eq_one_left this, eq_inv_of_mul_eq_one_left hαk, eq_inv_of_mul_eq_one_right yk, inv_inv]
  refine ⟨χ, h1, fun t => by simpa [ωf] using h2 (t, 1), fun u hu => ?_⟩
  have := h2 (1, ⟨u, hu⟩)
  rw [χ.loc_apply]
  exact (show χ.χ (1, jU w₀ ⟨u, hu⟩) = 1 by simpa using this)

def uz : ℂˣ →* ℂˣ := MonoidHom.toHomUnits (MonoidHom.mk' (M := ℂˣ) (G := ℂˣ)
  (fun z => z / Units.mk0 (‖(z : ℂ)‖ : ℂ) (by simp)) (fun a b => Units.ext (by simp; ring)) |> (Units.coeHom ℂ).comp)
theorem coe_uz_eq_div_norm (z : ℂˣ) : (uz z : ℂ) = z / ‖(z : ℂ)‖ := by simp [uz]
theorem continuous_uz : Continuous uz := by
  have c : Continuous fun z : ℂˣ => (uz z : ℂ) := by
    simp only [coe_uz_eq_div_norm]
    exact Units.continuous_val.div (by fun_prop) (by simp)
  refine Units.continuous_iff.2 ⟨c, ?_⟩
  simp only [Units.val_inv_eq_inv_val]
  exact c.inv₀ fun z => (uz z).ne_zero
theorem uz_uR_eq_ite_pos (y : ℝˣ) : uz (uR y) = if 0 < (y : ℝ) then 1 else -1 := Units.ext (by
  have y0 : ((y : ℝ) : ℂ) ≠ 0 := by simp
  rw [coe_uz_eq_div_norm, AutomorphicRepresentationsGL.coe_uR, Complex.norm_real, Real.norm_eq_abs]
  split_ifs with h
  · rw [abs_of_pos h, div_self y0]; rfl
  · rw [abs_of_nonpos (not_lt.1 h), Complex.ofReal_neg, div_neg, div_self y0]; rfl)
variable (L) in
def lam (e : ℤ) : ArchimedeanUnits L →* ℂˣ := (∏ w : CP L, uz.comp ((Pi.evalMonoidHom _ w).comp (MonoidHom.snd _ _))) ^ e
theorem lam_ap (e : ℤ) (x : ArchimedeanUnits L) : lam L e x = ∏ w, uz (x.2 w) ^ e := by
  simp [lam, Finset.prod_zpow]
theorem lam_cont (e : ℤ) : Continuous (lam L e) := by
  rw [show (lam L e : ArchimedeanUnits L → ℂˣ) = _ from funext (lam_ap e)]
  exact continuous_finsetProd _ fun w _ => (continuous_uz.comp (by fun_prop)).zpow e
def bl (w : CP L) : RP F := ⟨w.1.comap (algebraMap F L), IsTotallyReal.isReal _⟩
theorem bl_bijective_of_finrank_eq_two (hd : Module.finrank F L = 2) : Function.Bijective (bl : CP L → RP F) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun v => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (K := L) v.1
    exact ⟨⟨w, IsTotallyComplex.isComplex w⟩, Subtype.ext hw⟩
  · have a := IsTotallyComplex.finrank L
    have b := IsTotallyReal.finrank F
    have c := Module.finrank_mul_finrank ℚ F L
    have a' : Fintype.card (CP L) = InfinitePlace.nrComplexPlaces L := by
      unfold InfinitePlace.nrComplexPlaces; convert rfl
    have b' : Fintype.card (RP F) = InfinitePlace.nrRealPlaces F := by
      unfold InfinitePlace.nrRealPlaces; convert rfl
    rw [hd] at c
    omega
theorem lam_rat (hd : Module.finrank F L = 2) (e : ℤ) (α : Fˣ) :
    lam L e (principalIdele₂ L (Units.map (algebraMap F L).toMonoidHom α)).1 *
      ∏ v, (if 0 < ((principalIdele₂ F α).1.1 v : ℝ) then 1 else -1 : ℂˣ) ^ e = 1 := by
  rw [lam_ap, ← (bl_bijective_of_finrank_eq_two hd).prod_comp, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ => ?_
  have : (principalIdele₂ L (Units.map (algebraMap F L).toMonoidHom α)).1.2 w = uR ((principalIdele₂ F α).1.1 (bl w)) := Units.ext (by
    rw [← AutomorphicRepresentationsGL.embeddingComponent_real, AutomorphicRepresentationsGL.embeddingComponent_ratI]
    have : (bl w : RP F).1.embedding = w.1.embedding.comp (algebraMap F L) := by
      show (w.1.comap _).embedding = _
      conv_lhs => rw [← w.1.mk_embedding, InfinitePlace.comap_mk]
      exact InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)
    rw [this]; rfl)
  rw [this, uz_uR_eq_ite_pos, ← mul_zpow]
  split_ifs <;> simp
end TotallyRealModularity.PrescribedInfinityComponent
end
end
section
open scoped NumberField Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter BaseChangeAndInduction.QuadraticCharacterInduction TotallyRealModularity.IdeleCharacterExtension₃
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke ev afH plE completionTransportEquiv localIdeleEmbedding₂ cjI finiteAdeleNorm₂ nmI incl RP CP iR iC iE principalIdele₂)
open LocalCoefficients.BaseChangeRankOne (IsUnramifiedLocalChar heckeCharCompNorm)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.PrescribedInfinityComponent
theorem re_prod {K : Type} [Field K] [NumberField K] (ω : Hecke K) (x : RP K → ℝˣ) :
    ω.χ ((x, 1), 1) = ∏ w, ω.χ (iR w (x w)) := by
  have a := map_prod ((MonoidHom.inl (ArchimedeanUnits K) (FiniteAdeles₄ K)ˣ).comp
    (MonoidHom.inl (RP K → ℝˣ) (CP K → ℂˣ))) (fun w => Pi.mulSingle w (x w)) Finset.univ
  rw [Finset.univ_prod_mulSingle] at a
  rw [← map_prod]; exact congrArg _ a
theorem sg_iff_eq_sign_zpow {K : Fld} [NumberField K] {e : ℤ} {ω : Hecke K} :
    G.Sg e ω ↔ ∀ w y, ω.χ (iR w y) = (if 0 < (y : ℝ) then 1 else -1 : ℂˣ) ^ e := by
  refine ⟨fun h w y => (h _).trans ?_, fun h x => by rw [re_prod]; exact Finset.prod_congr rfl fun w _ => h w _⟩
  rw [Finset.prod_eq_single w (fun v _ n => by simp [n]) (by simp)]; simp
section
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
theorem key (hd : Module.finrank F L = 2) {ω : Hecke F} {χ : Hecke L}
    (h2 : ∀ t, χ.χ (1, inc F L t) = (ω.χ (1, t))⁻¹) (y : (FiniteAdeles₄ L)ˣ) :
    χ.χ (1, y) * χ.χ (cjI (cc L) (1, y)) * (ω.nm L).χ (1, y) = 1 := by
  have := h2 (Units.map (finiteAdeleNorm₂ F) y)
  rw [inc_finiteAdeleNorm_eq_mul_cu hd, eq_inv_iff_mul_eq_one] at this
  have a : cjI (cc L) ((1, y) : AutomorphicRepresentationsGL.IdeleGroup₃ L) = (1, cu L y) := Prod.ext (Prod.ext rfl (funext fun _ => map_one _)) rfl
  have b : nmI F ((1, y) : AutomorphicRepresentationsGL.IdeleGroup₃ L) = (1, Units.map (finiteAdeleNorm₂ F) y) :=
    AutomorphicRepresentationsGL.idele_ext_embeddingComponent (fun τ => by simp [AutomorphicRepresentationsGL.embeddingComponent_nmI, AutomorphicRepresentationsGL.embeddingComponent_eq_one_of_fst_eq_one (x := (1, _)) rfl]) (AutomorphicRepresentationsGL.relativeIdeleNorm_finite _)
  rw [a, show (ω.nm L).χ (1, y) = ω.χ (nmI F (1, y)) from rfl, b, ← map_mul, Prod.mk_mul_mk, one_mul]
  exact this
theorem lam_iC_eq_chC (e : ℤ) (w : CP L) (z : ℂˣ) : (lam L e (iC w z).1 : ℂ) = AutomorphicRepresentationsGL.chC e 0 z := by
  rw [lam_ap, Finset.prod_eq_single w (fun v _ n => by simp [iC, n]) (by simp)]
  simp [iC, AutomorphicRepresentationsGL.chC, coe_uz_eq_div_norm]
theorem inf_lam {χ : Hecke L} {e : ℤ} (h : ∀ x, χ.χ (x, 1) = lam L e x) (φ : L →+* ℂ) :
    χ.cusp.inf φ = {(e : ℂ) / 2} ∨ χ.cusp.inf φ = {((-e : ℤ) : ℂ) / 2} := by
  have p : ∀ w, χ.cusp.parC w = {(e, 0)} := fun w => χ.complexParam_cusp_eq LocalCoefficients.locInf w e 0 fun z => by
    rw [← lam_iC_eq_chC e w z, ← h]; rfl
  rw [LocalCoefficients.Lift.inf_eq_pz_parE, AutomorphicRepresentationsGL.embeddingParam_eq_embeddingCases]
  rcases AutomorphicRepresentationsGL.emb_tri φ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2).elim
  · left; rw [AutomorphicRepresentationsGL.embeddingCases_complex, p]; simp [AutomorphicRepresentationsGL.pz]
  · right; rw [AutomorphicRepresentationsGL.embeddingCases_conj, p]; simp [AutomorphicRepresentationsGL.pz]
end
theorem sg_heckeCharCompNorm {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyReal k] (h : k ≤ k') {e : ℤ} {ω : Hecke k}
    (s : G.Sg e ω) : G.Sg e (heckeCharCompNorm h ω) := sg_iff_eq_sign_zpow.2 fun w y => by
  let _ := (incl h).toAlgebra
  rw [← sg_iff_eq_sign_zpow.1 s ⟨w.1.comap (algebraMap k k'), IsTotallyReal.isReal _⟩ y]
  exact congrArg ω.χ (AutomorphicRepresentationsGL.relativeIdeleNorm_realInclusion (K := k) w _ rfl y)
theorem maximalRealSubfield_degree_two (L : Fld) [NumberField L] [IsCMField L] :
    letI := (incl (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ L)).toAlgebra; Module.finrank (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L) L = 2 := by
  let _ := (incl (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ L)).toAlgebra
  have a := Module.finrank_mul_finrank ℚ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L) L
  have b := Module.finrank_mul_finrank ℚ (maximalRealSubfield L) L
  have c : Module.finrank ℚ (maximalRealSubfield L) = Module.finrank ℚ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L) :=
    (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.realSubfieldEquivImage L).toLinearEquiv.finrank_eq
  rw [Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield L) L, c, ← a] at b
  exact (Nat.eq_of_mul_eq_mul_left Module.finrank_pos b).symm
theorem existsUnitaryTwistingCharacter_aux : G.ExistsUnitaryTwistingCharacter := fun e F L _ _ _ _ h ω P hP hω hl => by
  have hF := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.le_realSubfield_of_isTotallyReal L h
  have le := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ L
  let _ := (incl le).toAlgebra
  have two := maximalRealSubfield_degree_two L
  have sp : AutomorphicTensorProduct.Split (k := L) (placeUnderMaximalIdeal₃ L P) := (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.split_iff (k := L) P).2 fun g hg => hl ⟨hg.1, Gal_anti hF hg.2⟩
  have e0 : (PolarisedDeformation.pt L P hP).v = placeUnderMaximalIdeal₃ L P := HeightOneSpectrum.ext rfl
  have un : ∀ w : AutomorphicTensorProduct.Pl L, w.under (𝓞 (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L)) = AutomorphicTensorProduct.und le w := fun w => ((BaseChangeAndInduction.placeUnder_eq_iff_comap₂ (h := le) (w := w)).2 rfl).symm
  have hω' := sg_heckeCharCompNorm hF hω
  obtain ⟨χ, h1, h2, h3⟩ := ext4 two (heckeCharCompNorm hF ω) (lam L e) (lam_cont e) (fun α => by
    rw [← lam_rat two e α, ← hω']
    exact congrArg (fun z => _ * (heckeCharCompNorm hF ω).χ (((principalIdele₂ _ α).1.1, z), 1)) (funext fun w =>
      (InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal _)).elim)) sp (by rw [un, un, und_conjPlace])
  refine ⟨χ, χ.unitary_of ?_, fun φ => ?_, ?_, e0 ▸ h3⟩
  · rw [AutomorphicRepresentationsGL.aI, h1, lam_ap]
    simp [coe_uz_eq_div_norm]
  · rcases inf_lam h1 φ with p | p
    · exact ⟨e, by simp, p⟩
    · exact ⟨-e, ⟨-e, by ring⟩, p⟩
  filter_upwards [(plE (cc L)).injective.tendsto_cofinite.eventually (LocalCoefficients.BaseChangeRankOne.unr_ae χ), eventually_cofinite_und h (LocalCoefficients.BaseChangeRankOne.unr_ae ω)]
    with w u1 u2
  have : χ.χ (localIdeleEmbedding₂ w _) * χ.χ (cjI _ (localIdeleEmbedding₂ w _)) * ((heckeCharCompNorm hF ω).nm L).χ (localIdeleEmbedding₂ w _) = 1 := key two h2 (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)).2
  rw [← cv_eq_plE] at u1
  rw [hecke_cjI_unif_eq_loc χ _ ((AutomorphicTensorProduct.conjPlace_conjPlace₂ w).symm.trans (cv_eq_plE _)) u1, ← χ.loc_apply, ← Hecke.loc_apply] at this
  rw [← heckeCharCompNorm_comp_loc_unif hF le ω w u2]
  exact this
end TotallyRealModularity.PrescribedInfinityComponent
end
end
section
open scoped NumberField Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField Filter Polynomial TotallyRealModularity.IdeleCharacterExtension₃
open AutomorphicRepresentationsGL
open PolarisedDeformation (c1 pt)
open PolarisedDeformation.quotientKrullDim LocalCoefficients.Lift
open LocalCoefficients.BaseChangeRankOne (IsUnramifiedLocalChar heckeCharCompNorm)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.PrescribedInfinityComponent
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {F L : Fld} [NumberField F] [NumberField L]
theorem art (ι : Ql l ≃+* ℂ) {μ : G → Ql l} (h : IsChr (Gal F) μ) {n : ℕ} (n0 : 0 < n) (hn : ∀ g ∈ Gal F, μ g ^ n = 1)
    {e : ℤ} (hc : ∀ c, EllipticTateModule.IsComplexConjugation₄ c → μ c = (-1) ^ e) : ∃ ω : Hecke F, IsGaloisCharacterOfHecke ι ω μ ∧ G.Sg e ω := by
  let d : Gal F →* ℂˣ := MonoidHom.toHomUnits ⟨⟨fun g => ι (μ g), by simp [h.2.1]⟩, fun x y => by
    simp only [Subgroup.coe_mul, h.1 _ x.2 _ y.2, map_mul]⟩
  have dv : ∀ g, (d g : ℂ) = ι (μ g) := fun _ => rfl
  have cd : Continuous d := continuous_of_continuousAt_one d (continuousAt_const.congr (f := fun _ => 1) (by
    have f : ({x : Ql l | x ^ n = 1} \ {1}).Finite := ((Polynomial.nthRoots n (1 : Ql l)).finite_toSet.subset
      fun x hx => (Polynomial.mem_nthRoots n0).2 hx).sdiff
    have c : Continuous fun g : Gal F => μ g := continuousOn_iff_continuous_domRestrict.1 h.2.2
    filter_upwards [(f.isClosed.isOpen_compl.preimage c).mem_nhds (x := 1) (by simp [h.2.1])] with g hg
    refine Units.ext ?_
    rw [dv, show μ g = 1 from by_contra fun z => hg ⟨hn g g.2, z⟩]; simp))
  obtain ⟨η, A⟩ := exists_artin_heckeCharacter ClassFieldsTheory.classFieldTheory_of_reciprocity cd
  refine ⟨η, ⟨h, fun P hP hl w => ?_⟩, sg_iff_eq_sign_zpow.2 fun v y => ?_⟩
  · have m := ((weil.le (ptk F P hP)).2 w.2).2
    have h4 := (LocalCoefficients.wlf.hecke.spec F ℂˣ d cd).2.2.2 (ptk F P hP).v P hP (ptk F P hP).ov w ⟨w, m⟩ _ rfl (isConcentratedAt_localIdeleInclusion _ _)
    rw [Hecke.loc_apply, A]
    exact congrArg Units.val h4.symm
  · have r := IsArt.re ClassFieldsTheory.classFieldTheory_of_reciprocity cd A v
    split_ifs with p
    · rw [one_zpow]; exact r.2 y p
    obtain ⟨c, hc'⟩ := exists_conjAt F v.1
    have a := r.2 (-y) (by simpa using lt_of_le_of_ne (not_lt.1 p) y.ne_zero)
    obtain ⟨φ, -, q⟩ := id hc'
    have b := r.1 ⟨c, conjAt_mem v.2 hc'⟩ hc'
    rw [← re_eq, ← neg_neg y, ← neg_one_mul (-y), map_mul, a, b, mul_one]
    exact Units.ext (by rw [dv, hc c ⟨φ, q⟩]; simp)
theorem inf_abs (η : Hecke L) (z : ℂ) (φ : L →+* ℂ) :
    (η.mul (Hecke.abs L z)).cusp.inf φ = (η.cusp.inf φ).map (· + z) := by
  obtain ⟨k, u, e, h⟩ := η.exists_embeddingParam_cusp LocalCoefficients.locInf φ
  rw [inf_eq_pz_parE, inf_eq_pz_parE, e, Hecke.embeddingParam_cusp_eq LocalCoefficients.locInf _ φ k (u + z) fun y => ?_]
  · simp [pz]; ring
  have n0 : (‖(y : ℂ)‖ : ℂ) ≠ 0 := by simp
  show (η.χ (iE φ y) : ℂ) * ((abI (iE φ y) : ℝ) : ℂ) ^ z = _
  rw [h, Ch.abI_iE_eq_norm_sq, chC, chC, mul_add, Complex.cpow_add _ _ n0, mul_assoc, sq, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), two_mul z, Complex.cpow_add _ _ n0]
theorem potCrystalline_rank_one_of_weilDeligne {P hP} {R : Rep 1 (Ol l)} {φ} (h : WDl ι (ptk L P hP) R φ) : PadicHodge.D.IsPotentiallyCrystalline₂ L P R := by
  obtain ⟨V, ⟨lc, v⟩, -⟩ := h
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex P hP lc.2.2.1
  have N0 : V.N = 0 := by
    obtain ⟨n, hn⟩ := V.nil
    have := congrArg Matrix.det hn
    rw [Matrix.det_pow, Matrix.det_zero, Matrix.det_unique] at this
    ext a b
    rw [Subsingleton.elim a default, Subsingleton.elim b default]
    exact pow_eq_zero_iff (by rintro rfl; simp at this) |>.1 this
  obtain ⟨H, -, c⟩ := ((PadicHodge.weilDeligneProperties_holds l).cris _ _ _ _ _ (v j hj)).1.2 N0
  exact PadicHodge.exists_finite_cris_of_crys_pullL (PadicHodge.local_admissibility_laws l) hj c
theorem finI_of_isRC {χ : Hecke L} {θ : G → (Ol l)ˣ} (h : IsGaloisCharacterOfHecke ι χ fun g => ((θ g : Ol l) : Ql l)) : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L (c1 θ) :=
  fun P hP hl => by
  obtain ⟨N, n1, n2⟩ := (LocalCoefficients.Gal.wdOf ι (ptk L P hP) _ (χ.loc_cont _)).smooth
  refine ⟨N, n1, fun g hg => c1_one θ (Units.ext (Subtype.ext ?_))⟩
  have m := (weil.le (ptk L P hP)).1 hg.1
  have a := LocalCoefficients.Gal.wdOf_val ι (ptk L P hP) _ (χ.loc_cont _) ⟨g, m⟩
  rw [n2 ⟨g, m⟩ hg.1 hg.2] at a
  exact (ι.symm_apply_apply _).symm.trans ((congrArg ι.symm (h.2 P hP hl ⟨g, m⟩)).trans (a.symm.trans rfl))
theorem abs_unif (z : ℂ) (P : Ideal Zb) (hP : P.IsMaximal) :
    ((Hecke.abs L z).loc (pt L P hP).v (SymplecticTransfer.unif _) : ℂ) = (GaloisComparison.qq L P : ℂ) ^ (-z) := by
  have q1 : ((GaloisComparison.qq L P : ℕ) : ℝ) = SymplecticTransfer.qv (pt L P hP).v := ClassFieldsTheory.H.residueCard_cast_eq (pt L P hP)
  rw [Hecke.loc_apply]
  show ((abI (localIdeleEmbedding₂ (pt L P hP).v (SymplecticTransfer.unif (pt L P hP).v)) : ℝ) : ℂ) ^ z = _
  rw [ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, ← q1, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.cpow_neg,
    Complex.inv_cpow _ _ (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne)]
theorem attached_rank_one_of_reciprocity {η : Hecke L} {θ : G → (Ol l)ˣ} {e : ℤ} (hr : IsRep (Gal L) (c1 θ))
    (h : IsGaloisCharacterOfHecke ι (η.mul (Hecke.abs L (-((e : ℂ) / 2)))) fun g => ((θ g : Ol l) : Ql l)) : AutomorphyLifting.E.IsAttachedHalfExponent η.cusp ι e (c1 θ) := by
  obtain ⟨B, hB⟩ := (GaloisRepresentationBasics.cof_ae inferInstance (LocalCoefficients.BaseChangeRankOne.unr_ae η)).and (ae_off l Fact.out)
  refine ⟨hr, B, fun P hP o => ?_⟩
  obtain ⟨u, hl⟩ := hB P hP o
  have u : η.Unr (ptk L P hP).v := u hP
  have u' : (η.mul (Hecke.abs L (-((e : ℂ) / 2)))).Unr (ptk L P hP).v := fun x hx => by
    rw [mul_loc, u x hx, abs_unr _ _ x hx, mul_one]
  refine ⟨⟨hP, (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc η _)).2 u⟩, fun g hg => c1_one θ (Units.ext (Subtype.ext
    (reciprocityChar_eq_one_on_inertia h hP hl u' hg))), fun φ hφ => ?_⟩
  have key := Ch.frob_eta h hP hl u' hφ
  rw [mul_loc, Units.val_mul, abs_unif, neg_neg, mul_comm] at key
  rw [charpoly1, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, c1_val, AutomorphyLifting.E.hp, satake_heckeChar_eq_singleton η u]
  simp [key]
theorem glob [IsCMField L] (h : F ≤ L) {η : Hecke L} {ω : Hecke F} (H : ∀ᶠ v in cofinite, η.loc v (SymplecticTransfer.unif v) *
    η.loc (AutomorphicTensorProduct.cv v) (SymplecticTransfer.unif (AutomorphicTensorProduct.cv v)) * ω.loc (AutomorphicTensorProduct.und h v) (SymplecticTransfer.unif (AutomorphicTensorProduct.und h v)) ^ AutomorphicTensorProduct.fd h v = 1) (x) :
    η.χ x * η.χ (cjI (cc L) x) * (heckeCharCompNorm h ω).χ x = 1 := by
  let κ := (η.mul (PotentialAutomorphyCyclicTowers.hcj η (cc L))).mul (heckeCharCompNorm h ω)
  have a : ∀ᶠ v in cofinite, ∀ b, κ.loc v b = 1 := by
    filter_upwards [H, LocalCoefficients.BaseChangeRankOne.unr_ae κ, (plE (cc L)).injective.tendsto_cofinite.eventually (LocalCoefficients.BaseChangeRankOne.unr_ae η),
      eventually_cofinite_und h (LocalCoefficients.BaseChangeRankOne.unr_ae ω)] with v e u0 u1 u2
    rw [← cv_eq_plE] at u1
    have n : (heckeCharCompNorm h ω).loc v (SymplecticTransfer.unif v) = ω.loc (AutomorphicTensorProduct.und h v) (SymplecticTransfer.unif (AutomorphicTensorProduct.und h v)) ^ AutomorphicTensorProduct.fd h v := by
      rw [← BaseChangeAndInduction.inertiaDegree_eq_residueDegree]
      exact (DFunLike.congr_fun (BaseChangeAndInduction.localCharacter_nmH_eq_characterCompNorm (h := h) (w := v) rfl ω) _).trans
        (LocalCoefficients.BaseChangeRankOne.ur_norm_of_ur (BaseChangeAndInduction.pointUnder_le h v) (c := ω.loc _) u2).2
    have : κ.loc v (SymplecticTransfer.unif v) = 1 := by
      rw [mul_loc, mul_loc, n, Hecke.loc_apply (PotentialAutomorphyCyclicTowers.hcj _ _), PotentialAutomorphyCyclicTowers.heckeConj_apply, hecke_cjI_unif_eq_loc η _ ((AutomorphicTensorProduct.conjPlace_conjPlace₂ v).symm.trans (cv_eq_plE _)) u1]
      exact e
    exact DFunLike.congr_fun (IsUnramifiedLocalChar.ext u0 (c' := 1) (fun _ _ => rfl) this)
  exact heckeChar_trivial_of_loc_trivial κ (Set.Finite.toFinset a) (fun v hv => by simpa using hv) x
theorem thX (cw : G.ExistsUnitaryTwistingCharacter) : G.ThX := fun l w _ F L _ _ ι δ tr h hδ ev ⟨n, n0, hn⟩ => by
  have := tr.1
  have := tr.2
  have : NumberField F := { to_finiteDimensional := tr.1 }
  have cd : IsChr (Gal F) fun g => ((δ g : Ol l) : Ql l) := by
    have := c1_chr hδ
    rwa [show LocalCoefficients.Lift.c1 (gen (c1 δ)) = _ from funext (c1_val δ)] at this
  have ce := (LocalCoefficients.Gal.rc_abs (ι := ι) (k := F) (1 - w)).1
  have cx : IsChr (Gal F) fun g => (((δ g : Ol l) : Ql l) * eps l g ^ (1 - w))⁻¹ :=
    ⟨fun x hx y hy => by simp only [cd.1 x hx y hy, ce.1 x hx y hy]; ring, by simp [cd.2.1, ce.2.1],
      (cd.2.2.mul ce.2.2).inv₀ fun g hg => mul_ne_zero (chr_ne cd hg) (chr_ne ce hg)⟩
  obtain ⟨ω, rω, sg⟩ := art ι cx n0 (fun g hg => by rw [inv_pow, hn g hg, inv_one]) (e := 1 - w) fun c hc => by
    rw [ev c hc, La.cyclotomic_complexConjugation hc, mul_inv, ← inv_zpow]; simp [-inv_zpow']
  obtain ⟨P₀, hP₀, -, hD, -⟩ := ChebotarevDegreeOne₃.chebotarevDegreeOne_aux L L le_rfl inferInstance 1 (one_mem _) ∅
  obtain ⟨η, uη, hi, H, -⟩ := cw (1 - w) F L h ω P₀ hP₀ sg (inf_le_left.trans hD)
  have hi' : ∀ φ, ∃ a : ℤ, η.cusp.inf φ = {((1 - w : ℤ) : ℂ) / 2 - a} := fun φ => by
    obtain ⟨m, ⟨r, hr⟩, e⟩ := hi φ
    refine ⟨-r, e.trans (congrArg _ ?_)⟩
    rw [show m = r + r + (1 - w) by omega]; push_cast; ring
  choose a ha using hi'
  set η' := η.mul (Hecke.abs L (-(((1 - w : ℤ) : ℂ) / 2))) with e'
  have wt : η'.cusp.Wt fun τ _ => a τ := fun τ => ⟨antitone_const, by rw [inf_abs, ha]; simp [rhoB]; ring⟩
  obtain ⟨θ, hθ⟩ := LocalCoefficients.rChar η' _ (LocalCoefficients.alg_of_wt wt) ι
  refine ⟨θ, η, fun j => a (ι.toRingHom.comp (j.comp (algebraMap L Qb))), uη, attached_rank_one_of_reciprocity (A.isRep_rankOne_iff_isWeilCharacter.2 hθ.ch) hθ.rc,
    fun s hs hs' g hg => ?_, finI_of_isRC hθ.rc, fun φ => ?_, fun P hP hl => ?_⟩
  · rw [← PolarisedDeformation.kb.maximalReal_eq_maximalReal] at hs
    have cj := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conj_eq L hs hs'
    have nm : ∀ g ∈ Gal L, s * g * s⁻¹ ∈ Gal L := fun g hg => mem_Gal.2 fun x hx => by
      have : s⁻¹ x = (IsCMField.complexConj L ⟨x, hx⟩ : L) := by
        rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, cj, IsCMField.complexConj_apply_apply]
      show s (g (s⁻¹ x)) = x
      rw [this, mem_Gal.1 hg _ (Subtype.property _), cj, IsCMField.complexConj_apply_apply]
    have r1 := rc_mul hθ.rc (isRC_conj hθ.rc (σ := cc L) (fun x => (cj x).symm) nm)
    have r2 := rc_mul (rc_inv (HeckeCharacterNormLift.rc h (isNormLift_heckeCharacter h ω) rω)) (LocalCoefficients.Gal.rc_abs (w - 1))
    have eq : η'.mul (PotentialAutomorphyCyclicTowers.hcj η' (cc L)) = ((heckeCharCompNorm h ω).pow (-1)).mul (Hecke.abs L ((w - 1 : ℤ) : ℂ)) := Hecke.ext' fun x => by
      have t := congrArg Units.val (eq_inv_of_mul_eq_one_left (glob h H x))
      have n : ((abI x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ideleNorm_pos₂ x).ne'
      show (η.χ x : ℂ) * ((abI x : ℝ) : ℂ) ^ (-(((1 - w : ℤ) : ℂ) / 2)) * ((η.χ (cjI (IdeleCharacterExtension₃.cc L) x) : ℂ) *
        ((abI (cjI (IdeleCharacterExtension₃.cc L) x) : ℝ) : ℂ) ^ (-(((1 - w : ℤ) : ℂ) / 2))) =
        (((heckeCharCompNorm h ω).χ x ^ (-1 : ℤ) : ℂˣ) : ℂ) * ((abI x : ℝ) : ℂ) ^ ((w - 1 : ℤ) : ℂ)
      rw [idelicNorm_ideleTransport, zpow_neg_one, ← t, mul_mul_mul_comm, ← Complex.cpow_add _ _ n, Units.val_mul]
      congr 2; push_cast; ring
    rw [eq] at r1
    have := rc_uniq r1 r2 g hg
    refine Units.ext (Subtype.ext (this.trans ?_))
    rw [inv_inv, mul_assoc, ← zpow_add₀ (AutomorphicRepresentationsGL.eps_ne g)]; simp
  · rw [ha]
    congr 4
    exact RingHom.ext fun x => by simp
  · have := LocalCoefficients.rChar_at_l hθ P hP hl
    exact ⟨potCrystalline_rank_one_of_weilDeligne this.2.1, this.1⟩
end TotallyRealModularity.PrescribedInfinityComponent
end
end
section
namespace TotallyRealModularity.G
theorem existsUnitaryTwistingCharacter_holds : ExistsUnitaryTwistingCharacter := PrescribedInfinityComponent.existsUnitaryTwistingCharacter_aux
theorem thXOfUnitaryTwistingCharacter_holds : ThXOfUnitaryTwistingCharacter := PrescribedInfinityComponent.thX
end TotallyRealModularity.G
end
