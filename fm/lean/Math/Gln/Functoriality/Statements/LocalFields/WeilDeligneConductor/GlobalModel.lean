import Gln.Functoriality.Statements.LocalFields.WeilDeligneConductor.Defs
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.IsometricExtensions
open NumberField LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions IsDedekindDomain
noncomputable section
namespace WeilDeligneDictionary
namespace GaloisExtensionGlobalModel

theorem approx {k : Type} [Field k] [NumberField k] {v : HeightOneSpectrum (𝓞 k)} {a : v.adicCompletion k}
    (ha : Valued.v a ≤ 1) (n : ℤ) :
    ∃ b : 𝓞 k, Valued.v (algebraMap k (v.adicCompletion k) (b : k) - a) ≤ WithZero.exp n := by
  have hc : a ∈ closure (Set.range fun b : 𝓞 k => algebraMap k (WeilDeligneTheory.F.FinitePlaceCompletion v) (b : k)) :=
    WeilDeligneTheory.F.int_dense isClosed_closure (fun b => subset_closure (Set.mem_range_self (f := fun b : 𝓞 k => algebraMap k (WeilDeligneTheory.F.FinitePlaceCompletion v) (b : k)) b)) ha
  have ho : IsOpen ((fun y => y - a) ⁻¹' {y : WeilDeligneTheory.F.FinitePlaceCompletion v | Valued.v y ≤ WithZero.exp n}) :=
    (WeilDeligneTheory.F.open_le v n).preimage (continuous_sub_right a)
  obtain ⟨_, hy, b, rfl⟩ := mem_closure_iff.1 hc _ ho (by
    show Valued.v (a - a) ≤ _
    simp)
  exact ⟨b, hy⟩

variable {x y : LF}

theorem spec_mul (z w : x.Kb) : closureAbs x (z * w) = closureAbs x z * closureAbs x w := by
  let _ := spectralNorm.normedField x.K x.Kb
  exact norm_mul z w

theorem spec_pow (z : x.Kb) (m : ℕ) : closureAbs x (z ^ m) = closureAbs x z ^ m := by
  let _ := spectralNorm.normedField x.K x.Kb
  exact norm_pow z m

theorem small (e : Ext x y) {δ : ℝ} (hδ : 0 < δ) : ∃ t : y.K, t ≠ 0 ∧
    ∀ c : y.K, ‖c‖ ≤ ‖t‖ → closureAbs x (e.b.symm (algebraMap y.K y.Kb c)) < δ := by
  obtain ⟨π, h0, h1⟩ := NormedField.exists_norm_lt_one y.K
  have hπ : π ≠ 0 := norm_pos_iff.1 h0
  set s := e.b.symm (algebraMap y.K y.Kb π) with hs
  have hr : closureAbs x s < 1 := by
    refine (LocalCorrespondence.model_extension_aux_holds x y e s).1 ?_
    rw [hs, RingEquiv.apply_symm_apply, spectralNorm_extends]
    exact h1
  have hr0 : 0 ≤ closureAbs x s := spectralNorm_nonneg _
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ hr
  refine ⟨π ^ (m + 1), pow_ne_zero _ hπ, fun c hc => ?_⟩
  set c' := c / π ^ m with hc'
  have e1 : c = π ^ m * c' := by
    rw [hc', mul_div_cancel₀ _ (pow_ne_zero _ hπ)]
  have h2 : ‖c'‖ < 1 := by
    rw [hc', norm_div, norm_pow, div_lt_one (pow_pos h0 _)]
    rw [norm_pow, pow_succ] at hc
    calc ‖c‖ ≤ ‖π‖ ^ m * ‖π‖ := hc
      _ < ‖π‖ ^ m * 1 := mul_lt_mul_of_pos_left h1 (pow_pos h0 _)
      _ = ‖π‖ ^ m := mul_one _
  have h3 : closureAbs x (e.b.symm (algebraMap y.K y.Kb c')) < 1 := by
    refine (LocalCorrespondence.model_extension_aux_holds x y e _).1 ?_
    rw [RingEquiv.apply_symm_apply, spectralNorm_extends]
    exact h2
  rw [e1, map_mul, map_mul, map_pow, map_pow, ← hs, spec_mul, spec_pow]
  calc closureAbs x s ^ m * closureAbs x (e.b.symm (algebraMap y.K y.Kb c')) ≤ closureAbs x s ^ m * 1 :=
        mul_le_mul_of_nonneg_left h3.le (pow_nonneg hr0 _)
    _ = closureAbs x s ^ m := mul_one _
    _ < δ := hm

theorem val_le (e : Ext x y) {u : x.Kb} {a : y.K} (ha : e.b u = algebraMap y.K y.Kb a) (hu : closureAbs x u ≤ 1) :
    ‖a‖ ≤ 1 := by
  have := LocalCorrespondence.ExtensionUniformizerNorm.fwd_le e hu
  rwa [ha, spectralNorm_extends] at this

end GaloisExtensionGlobalModel
end WeilDeligneDictionary

namespace WeilDeligneDictionary
namespace GaloisExtensionGlobalModel

theorem le_of_gal {k k' : Fld} (h : Gal k' ≤ Gal k) : k ≤ k' :=
  fun a ha => mem_of_fixed fun _ hg => mem_Gal.1 (h hg) a ha

theorem loc_sup {P : Ideal Zb} {k0 N0 : Fld} (hk : k0 ≤ N0) (hN : (Gal N0).Normal) :
    Dec P ⊓ (AutomorphyLiftingStatement.loc k0 P ⊔ Gal N0) = AutomorphyLiftingStatement.loc k0 P := by
  refine le_antisymm (fun g hg => ?_) fun g hg => Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, Subgroup.mem_sup_left hg⟩
  obtain ⟨hgD, hg2⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨d, hd, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg2
  have hd' := Subgroup.mem_inf.1 hd
  have hnD : n ∈ Dec P := by
    have : n = d⁻¹ * (d * n) := by group
    rw [this]
    exact mul_mem (inv_mem hd'.1) hgD
  exact mul_mem hd (Subgroup.mem_inf.2 ⟨hnD, Gal_anti hk hn⟩)

theorem conj_sup {A B H : Subgroup G} (hH : H.Normal) (hB : ∀ a ∈ A, ∀ b ∈ B, a * b * a⁻¹ ∈ B) :
    ∀ g ∈ A ⊔ H, ∀ h ∈ B ⊔ H, g * h * g⁻¹ ∈ B ⊔ H := by
  intro g hg h hh
  obtain ⟨d, hd, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  obtain ⟨a, ha, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hh
  have e : d * n * (a * m) * (d * n)⁻¹ = (d * a * d⁻¹) * (d * (a⁻¹ * n * a * m * n⁻¹) * d⁻¹) := by group
  rw [e]
  refine mul_mem (Subgroup.mem_sup_left (hB d hd a ha)) (Subgroup.mem_sup_right (hH.conj_mem _ ?_ d))
  exact mul_mem (mul_mem (hH.conj_mem' n hn a) hm) (inv_mem hn)

variable {x : LF}

theorem exists_model_of_decomposition_eq (M0 : LocalFieldModel x) (k' : Fld) (hk' : FiniteDimensional ℚ k') (hk0 : M0.pt.k ≤ k')
    (hD : (WeilDeligneTheory.ptP k' hk' M0.pt.P M0.pt.max).D = M0.pt.D) :
    ∃ M : LocalFieldModel x, M.pt.k = k' ∧ M.pt.D = M0.pt.D ∧ M.ι = M0.ι := by
  set p' := WeilDeligneTheory.ptP k' hk' M0.pt.P M0.pt.max with hp'def
  have hle : M0.pt.IsLocalExtension p' := ⟨hk0, rfl⟩
  obtain ⟨e', hp'⟩ := LocalCorrespondence.Fin0.up x M0.pt M0.c M0.ι p' M0.pre hle
  obtain ⟨f0, hf0, -⟩ := WeilDeligneTheory.F.ext M0.pt p' hle
  have hexc : ∀ a, e'.f (M0.c a) = f0 a :=
    (LocalCorrespondence.Fin0.exc WeilDeligneDictionary.Fin1.ovFact x (lf p'.v) e' M0 (hp'.toModel₂ LocalCorrespondence.Fin0.dw3) hle (fun _ => rfl)).1 f0 hf0
  have hbij := LocalLanglandsCorrespondence.tr.bij hle hD.symm hf0
  have hsurj : Function.Surjective e'.f := fun b => by
    obtain ⟨a, rfl⟩ := hbij.2 b
    exact ⟨M0.c a, hexc a⟩
  have hdeg : e'.deg = 1 := by
    let _ := e'.f.toAlgebra
    let φ : x.K ≃ₐ[x.K] (lf p'.v).K := AlgEquiv.ofBijective (Algebra.ofId x.K (lf p'.v).K) ⟨e'.f.injective, hsurj⟩
    show Module.finrank x.K (lf p'.v).K = 1
    rw [← φ.toLinearEquiv.finrank_eq, Module.finrank_self]
  obtain ⟨c, -, hpre⟩ := LocalCorrespondence.Fin0.ex1 x (lf p'.v) e' p' (RingEquiv.refl _) (e'.up M0.ι) hdeg hp'
  have hι : e'.dn (e'.up M0.ι) = M0.ι := RingHom.ext fun q => e'.b.symm_apply_apply _
  rw [hι] at hpre
  exact ⟨hpre.toModel₂ LocalCorrespondence.Fin0.dw3, rfl, hD, rfl⟩

end GaloisExtensionGlobalModel
end WeilDeligneDictionary

namespace WeilDeligneDictionary

theorem kMod : GaloisExtensionModelsExist := by
  intro x L hfd hgal
  obtain ⟨M0⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨z, hz, e, hp, hL⟩ := LocalCorrespondence.Fin0.kr x M0.pt M0.c M0.ι L M0.pre hfd
  obtain ⟨res, hr, -⟩ := LocalCorrespondence.Fin0.dw1 _ _ _ _ M0.pre
  have fixr := fun γ => ArtinMapNormTransport.fix_iff M0 e hp hL LocalCorrespondence.Fin0.dw1 hz res hr γ
  have hzD : z.D ≤ M0.pt.D := fun g hg => by
    simp only [WeilDeligneTheory.Pt.D, AutomorphyLiftingStatement.loc, Subgroup.mem_inf, hz.2] at hg ⊢
    exact ⟨hg.1, Gal_anti hz.1 hg.2⟩
  have hzn : ∀ d ∈ M0.pt.D, ∀ h ∈ z.D, d * h * d⁻¹ ∈ z.D := by
    intro d hd h hh
    have hη : ∀ u ∈ L, (res.symm ⟨h, hzD hh⟩) u = u := (fixr _).2 (by rw [MulEquiv.apply_symm_apply]; exact hh)
    have hn := (InfiniteGalois.normal_iff_isGalois L).2 hgal
    have hmem := hn.conj_mem _ ((IntermediateField.mem_fixingSubgroup_iff _ _).2 hη) (res.symm ⟨d, hd⟩)
    have h2 := (fixr _).1 ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hmem)
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h2
    exact h2
  have : FiniteDimensional ℚ z.k := z.fd
  obtain ⟨N0, hN0, hzN0, nN0⟩ := CharactersWithLocalConditions.exists_normal z.k
  have nrm0 : (Gal N0).Normal := ⟨fun a ha g => nN0 g a ha⟩
  have hk0N0 : M0.pt.k ≤ N0 := hz.1.trans hzN0
  obtain ⟨k', hk', ek'⟩ := AutomorphyLiftingStatement.fld_of_sub (M0.pt.D ⊔ Gal N0) hN0 le_sup_right
  obtain ⟨N, hN, eN⟩ := AutomorphyLiftingStatement.fld_of_sub (z.D ⊔ Gal N0) hN0 le_sup_right
  have hk0 : M0.pt.k ≤ k' := GaloisExtensionGlobalModel.le_of_gal (by rw [ek']; exact sup_le inf_le_right (Gal_anti hk0N0))
  have hzN : z.k ≤ N := GaloisExtensionGlobalModel.le_of_gal (by rw [eN]; exact sup_le inf_le_right (Gal_anti hzN0))
  have hD : (WeilDeligneTheory.ptP k' hk' M0.pt.P M0.pt.max).D = M0.pt.D := by
    show Dec M0.pt.P ⊓ Gal k' = AutomorphyLiftingStatement.loc M0.pt.k M0.pt.P
    rw [ek']
    exact GaloisExtensionGlobalModel.loc_sup hk0N0 nrm0
  have hDN : ∀ g ∈ M0.pt.D, g ∈ Gal N ↔ g ∈ z.D := by
    intro g hg
    have hsup := GaloisExtensionGlobalModel.loc_sup (P := M0.pt.P) hzN0 nrm0
    have hzD' : z.D = AutomorphyLiftingStatement.loc z.k M0.pt.P := by rw [hz.2]
    rw [eN, hzD']
    constructor
    · intro h
      rw [← hsup]
      exact Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, h⟩
    · intro h
      exact Subgroup.mem_sup_left h
  have hgo : GalOver k' N := by
    refine ⟨GaloisExtensionGlobalModel.le_of_gal (by rw [ek', eN]; exact sup_le_sup_right hzD _), ?_⟩
    intro g hg h hh
    rw [ek'] at hg
    rw [eN] at hh ⊢
    exact GaloisExtensionGlobalModel.conj_sup nrm0 hzn g hg h hh
  obtain ⟨M, hMk, -, hMι⟩ := GaloisExtensionGlobalModel.exists_model_of_decomposition_eq M0 k' hk' hk0 hD
  have hθ : ∀ w, (M.θ w : G) = M0.θ w := fun w => ArtinMapNormTransport.g_ext M0.ι fun q => by
    rw [← hMι, M.eq, hMι, M0.eq]
  have hθD : ∀ w, (M0.θ w : G) ∈ M0.pt.D := fun w => by
    have : (res w.1.1 : G) = M0.θ w := ArtinMapNormTransport.g_ext M0.ι fun q => by rw [hr, M0.eq]
    rw [← this]
    exact (res _).2
  refine ⟨M, N, ⟨⟨hN, by rw [hMk]; exact hgo⟩, hfd, hgal, fun w => ?_, fun a => ?_, fun u hu hu1 δ hδ => ?_⟩⟩
  · rw [ArtinMapNormTransport.fix_w M0 e hp hL LocalCorrespondence.Fin0.dw1 hz w, hθ, hDN _ (hθD w)]
  · rw [hMι, ← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    have h1 := (fixr γ).1 ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ)
    have h2 := (hDN _ (res γ).2).2 h1
    rw [← hr, mem_Gal.1 h2 _ a.2]
  · obtain ⟨a0, ha0⟩ := (hL u).1 hu
    have hva : Valued.v a0 ≤ 1 := Valued.toNormedField.norm_le_one_iff.1 (GaloisExtensionGlobalModel.val_le e ha0 hu1)
    obtain ⟨t, ht0, ht⟩ := GaloisExtensionGlobalModel.small e hδ
    obtain ⟨b, hb⟩ := GaloisExtensionGlobalModel.approx hva (WithZero.log (Valued.v t))
    rw [WithZero.exp_log ((Valuation.ne_zero_iff _).2 ht0)] at hb
    have hbN : ((b : z.k) : Qb) ∈ N := hzN (b : z.k).2
    have hint : IsIntegral ℤ (⟨_, hbN⟩ : N) :=
      (RingOfIntegers.isIntegral_coe b).map (IntermediateField.inclusion hzN).toRingHom.toIntAlgHom
    refine ⟨⟨⟨_, hbN⟩, hint⟩, ?_⟩
    show closureAbs x (u - M.ι ((b : z.k) : Qb)) < δ
    have hb2 : e.b (M0.ι ((b : z.k) : Qb)) =
        algebraMap (lf z.v).K (lf z.v).Kb (algebraMap z.k z.K (b : z.k)) := hp.alg (b : z.k)
    have e3 : u - M.ι ((b : z.k) : Qb) =
        e.b.symm (algebraMap (lf z.v).K (lf z.v).Kb (a0 - algebraMap z.k z.K (b : z.k))) := by
      rw [hMι, map_sub, ← ha0, ← hb2, ← map_sub, RingEquiv.symm_apply_apply]
    rw [e3]
    refine ht _ ?_
    rw [norm_sub_rev]
    exact Valued.toNormedField.norm_le_iff.2 hb

end WeilDeligneDictionary
