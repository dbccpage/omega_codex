import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.GeometricSideVanishing
open scoped NumberField Topology Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter WithZero QuaternionJacquetLanglands.HeckeCharacterExtension₃ BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke ev afH plE completionTransportEquiv localIdeleEmbedding₂ jIH)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.IdeleCharacterExtension₃
theorem ker_open {K : Type} [Field K] [NumberField K] (c : (FiniteAdeles₄ K)ˣ →* ℂˣ) (hc : Continuous c) :
    IsOpen (c.ker : Set (FiniteAdeles₄ K)ˣ) := by
  obtain ⟨B, oB, sB, -⟩ := sub_small (K := K) (s := {t | ‖(c t : ℂ) - 1‖ < 1 / 2})
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp))
  exact Subgroup.isOpen_mono (H₁ := B)
    (fun t ht => Units.ext (WeilDeligneTheory.F.no_small fun k => by simpa using sB (pow_mem ht k))) oB
theorem mem_OI_iff_norm_eq_one {K : Type} [Field K] [NumberField K] {a : (FiniteAdeles₄ K)ˣ} : a ∈ UnitIdeles₂ K ↔ ∀ v, ‖ev v a.val‖ = 1 :=
  mem_unitIdeles_iff₃.trans (forall_congr' fun v => by
    have h := fun x : AdelicSymplecticBasics.Fv K v => WeilDeligneTheory.F.nle (x := x)
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have a0 : ev v a.val ≠ 0 := fun z => by rw [show a.val v = 0 from z] at e; simp at e
      refine le_antisymm ((h _).2 e.le) ?_
      rw [← inv_le_one₀ (norm_pos_iff.2 a0), ← norm_inv, h, map_inv₀]; exact (congrArg _ e).trans_le inv_one.le
    · have a0 : ev v a.val ≠ 0 := fun z => by rw [z] at e; simp at e
      refine le_antisymm ((h _).1 e.le) ?_
      have := (h (ev v a.val)⁻¹).1 (by rw [norm_inv, e, inv_one])
      rwa [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 a0))] at this)
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
variable (F L) in
def inc : (FiniteAdeles₄ F)ˣ →* (FiniteAdeles₄ L)ˣ := Units.map (finiteAdeleInclusion F L)
variable (L) in
def cc : L ≃+* L := (IsCMField.complexConj L).toRingEquiv
variable (L) in
def cu : (FiniteAdeles₄ L)ˣ →* (FiniteAdeles₄ L)ˣ := Units.map (afH (cc L)).toMonoidHom
theorem ex_under (v : Pl F) : ∃ w : Pl L, w.under (𝓞 F) = v := (exists_place_liesOver₃ (L := L) v).imp fun _ h => under_iff.2 h
theorem mem_OI_of_inc_mem_OI {t : (FiniteAdeles₄ F)ˣ} (h : inc F L t ∈ UnitIdeles₂ L) : t ∈ UnitIdeles₂ F := mem_unitIdeles_iff₃.2 fun v => by
  obtain ⟨w, rfl⟩ := ex_under (L := L) v
  obtain ⟨n, n0, hn⟩ := (Ex_algebraMap_iL (K := F) w).val (under_iff.1 rfl)
  have := mem_unitIdeles_iff₃.1 h w
  rw [show (inc F L t).val w = iL w (t.val _) from rfl, hn] at this
  exact (pow_eq_one_iff_of_nonneg zero_le n0).1 this
theorem cu_inc_eq_inc (t : (FiniteAdeles₄ F)ˣ) : cu L (inc F L t) = inc F L t := Units.ext (AutomorphicRepresentationsGL.ext_ev fun w => by
  have c : ∀ w : Pl L, Continuous fun x : FiniteAdeles₄ F => iL w (ev (w.under (𝓞 F)) x) := fun w => (continuous_iL₃ w).comp (AutomorphicRepresentationsGL.ev_cont _)
  refine congrFun (AutomorphicRepresentationsGL.ring_ext (f := fun x => completionTransportEquiv (cc L) w (iL _ (ev _ x))) ((AutomorphicRepresentationsGL.continuous_completionTransportEquiv w).comp (c _)) (c w)
    fun a => ?_) t.val
  show ev w (afH (cc L) (finiteAdeleInclusion F L _)) = ev w (finiteAdeleInclusion F L _)
  rw [finiteAdeleInclusion_algebraMap, AutomorphicRepresentationsGL.finiteAdeleTransport_algebraMap]
  exact congrArg (fun z => ev w (algebraMap L _ z)) (QuaternionJacquetLanglands.AdelicConjugation₂.star_alg a))
theorem cu_mem_OI {x : (FiniteAdeles₄ L)ˣ} (h : x ∈ UnitIdeles₂ L) : cu L x ∈ UnitIdeles₂ L :=
  mem_OI_iff_norm_eq_one.2 fun w => (AutomorphicRepresentationsGL.norm_completionTransportEquiv w _).trans (mem_OI_iff_norm_eq_one.1 h _)
def away (w₀ : Pl L) : (FiniteAdeles₄ L)ˣ →* ∀ w : {w : Pl L // w ≠ w₀}, AdelicSymplecticBasics.Fv L w.1 :=
  MonoidHom.pi fun w => (ev w.1).toMonoidHom.comp (Units.coeHom _)
theorem away_cont (w₀ : Pl L) : Continuous (away w₀) :=
  continuous_pi fun w => (AutomorphicRepresentationsGL.ev_cont w.1).comp Units.continuous_val
theorem away_inc {w₀ w₁ : Pl L} (n : w₁ ≠ w₀) (e : w₁.under (𝓞 F) = w₀.under (𝓞 F)) {s t : (FiniteAdeles₄ F)ˣ}
    (h : away w₀ (inc F L s) = away w₀ (inc F L t)) : s = t := Units.ext (AutomorphicRepresentationsGL.ext_ev fun v => by
  obtain ⟨w, m, rfl⟩ : ∃ w : Pl L, w ≠ w₀ ∧ w.under (𝓞 F) = v := by
    obtain ⟨w, rfl⟩ := ex_under (L := L) v
    by_cases m : w = w₀
    · exact ⟨w₁, n, m ▸ e⟩
    · exact ⟨w, m, rfl⟩
  exact (iL w).injective (congrFun h ⟨w, m⟩))
def LocalUnitSubgroup (w : Pl L) : Subgroup (AdelicSymplecticBasics.Fv L w)ˣ where
  carrier := {u | ‖u.val‖ = 1}
  mul_mem' {a b} p q := by simp_all
  one_mem' := by simp
  inv_mem' {a} p := by simp_all
def jU (w : Pl L) : LocalUnitSubgroup w →* (FiniteAdeles₄ L)ˣ := (MonoidHom.snd _ _).comp ((jIH w).comp (LocalUnitSubgroup w).subtype)
theorem ev_jU_of_ne {w w' : Pl L} (h : w' ≠ w) (u : LocalUnitSubgroup w) : ev w' (jU w u).val = 1 :=
  (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (map_one _)
theorem jU_mem_OI {w : Pl L} (u : LocalUnitSubgroup w) : jU w u ∈ UnitIdeles₂ L := mem_OI_iff_norm_eq_one.2 fun w' => by
  by_cases h : w' = w
  · subst h; exact (congrArg _ (AutomorphicRepresentationsGL.ev_update_self _ _ _)).trans u.2
  · rw [ev_jU_of_ne h, NormOneClass.norm_one]
theorem exists_hecke_extending_inv_unramified (hd : Module.finrank F L = 2) (ω : Hecke F) (hω1 : ∀ x, ω.χ (x, 1) = 1) {w₀ w₁ : Pl L} (n : w₁ ≠ w₀)
    (e : w₁.under (𝓞 F) = w₀.under (𝓞 F)) : ∃ χ : Hecke L, (∀ x, χ.χ (x, 1) = 1) ∧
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
  obtain ⟨χ, h1, h2, -⟩ := exists_heckeCharacter_extension ((inc F L).coprod (jU w₀)) (ωf⁻¹.comp (MonoidHom.fst _ _)) B oB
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
      have hαk : ωf (io F α) = 1 := by
        have := ω.triv α
        rwa [LocalCoefficients.BaseChangeRankOne.split, hω1, one_mul] at this
      rw [MonoidHom.mem_ker, map_mul, hαk, one_mul] at yk
      show (ωf t)⁻¹ = 1
      rw [yk, inv_one]
  refine ⟨χ, h1, fun t => by simpa [ωf] using h2 (t, 1), fun u hu => ?_⟩
  have := h2 (1, ⟨u, hu⟩)
  rw [χ.loc_apply]
  exact (show χ.χ (1, jU w₀ ⟨u, hu⟩) = 1 by simpa using this)
end TotallyRealModularity.IdeleCharacterExtension₃
