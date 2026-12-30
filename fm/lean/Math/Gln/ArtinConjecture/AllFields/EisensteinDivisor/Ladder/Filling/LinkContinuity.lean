import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.ArithmeticDefs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FlagFilling.LinkContinuity
open ArtinSoluble Gal IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A R Γ Δ : Type} [CommRing O] [IsCoef p O] [CommRing A] [CA.IsCNL A]
  [CommRing R] [Algebra A R] {S : F.Lev} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ]

scoped instance instIsCNLPadicInt_artinConjecture : CA.IsCNL ℤ_[p] := {}

theorem unit_iff [PComplete p A] (μ : Iwasawa A Γ) : IsUnit (aug A Γ μ) ↔ IsUnit μ := isUnit_map_iff (aug A Γ) μ

theorem exists_factor [IsLocalRing R] [IsArtinianRing R] (hp : (p : R) ∈ maximalIdeal R) {x : Pt O Γ R} (h : x.ContOver A) :
    ∃ (B : Type) (_ : CommRing B) (_ : CA.IsCNL B) (_ : PComplete p B) (_ : Algebra B R) (y : Pt O Γ B), IsLocalHom y ∧ x = y.map (algebraMap B R) ∧
      ∀ (T : Type) [TopologicalSpace T] (f : T → R), IsCont A f → IsCont B f := by
  obtain ⟨y, hy, e⟩ := h
  have pA : (p : A) ∈ maximalIdeal A := by simpa using map_nonunit y _ (PComplete.mem_maximalIdeal p (Iwasawa O Γ))
  have : PComplete p A := .of_mem (maximalIdeal _) pA
  have co : IsAdicComplete (maximalIdeal R) R := complete_of_nilpotent ((isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›)
  let η := x.chr / (y.map (algebraMap A R)).chr
  have one (a : Γ) : (η a : R) - 1 ∈ maximalIdeal R := by
    rw [← Ideal.mul_unit_mem_iff_mem _ ((y.map (algebraMap A R)).chr a).isUnit, sub_mul, ← Units.val_mul, MonoidHom.div_apply, div_mul_cancel, one_mul]
    exact e (of O a)
  let alg := (Pt.ofChr (algebraMap A R) η).toAlgebra
  have : IsScalarTower A (Iwasawa A Γ) R := .of_algebraMap_eq fun a => (Pt.ofChr_algebraMap _ a).symm
  have : IsLocalHom (algebraMap A (Iwasawa A Γ)) := ⟨fun a u => by simpa using u.map (aug A Γ)⟩
  refine ⟨Iwasawa A Γ, _, {}, inferInstance, alg, y.taylor, ⟨fun μ u => hy.1 μ (Pt.aug_taylor y μ ▸ u.map (aug A Γ))⟩, ?_,
    fun T _ f c => c.extend (IsCont.jacobson_le _)⟩
  have : y.taylor.map (algebraMap _ R) = (y.map (algebraMap A R)).twist η := RingHom.ext fun μ => by
    rw [Pt.twist_apply, Pt.taylor_map, Pt.map_apply, Pt.map_apply, Pt.ofChr_mapCoeff]; rfl
  rw [this]
  refine Pt.ext_of_sub_mem (maximalIdeal R) hp (fun μ => ?_) (by rw [Pt.chr_twist _ ⟨_, co, hp, one⟩]; exact (mul_div_cancel _ _).symm)
  rw [← sub_sub_sub_cancel_right _ _ (y.map (algebraMap A R) μ)]
  exact sub_mem (e μ) (Pt.twist_sub_mem _ one μ)

theorem isLocalHom_pull_zp (y : Pt O Γ R) [h : IsLocalHom y] (φ : Δ →ₜ* Γ) : IsLocalHom (y.pull φ).zp := by
  refine ⟨fun μ u => ?_⟩
  have := (h.1 (push O φ (mapCoeff Δ (padicIntHom p O) μ)) u).map (aug O Γ)
  rw [aug_push, aug_mapCoeff] at this
  rw [← unit_iff]
  by_contra k
  obtain ⟨c, e⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.mem_nonunits.1 k)
  rw [e, map_mul, map_natCast] at this
  exact PComplete.mem_maximalIdeal p O (isUnit_of_mul_isUnit_left this)

theorem exists_der [Algebra S.Λ R] (hp : (p : R) = 0) {η} (h : η ∈ S.homs (ZMod p)) : ∃ d : S.Λ → R, (∀ a b, d (a + b) = d a + d b) ∧
    (∀ a b, d (a * b) = algebraMap _ R a * d b + algebraMap _ R b * d a) ∧
    (∀ g, d (of ℤ_[p] (S.toCl g)) = (η g).val * algebraMap S.Λ R (of ℤ_[p] (S.toCl g))) ∧ d S.zeta = algebraMap _ R (S.zetaDifferential η) := by
  have : PComplete p R := .of_mem ⊥ hp
  generalize algebraMap S.Λ R = x
  have f := Fld.Lev.isFn_val h
  refine ⟨fun μ => S.der (Pt.taylor x μ) η, fun a b => ?_, fun a b => ?_, fun g => ?_, (Fld.Lev.apply_zetaMul f x).symm⟩ <;> dsimp only
  · rw [map_add]
    exact moment_add_left _ _ f.continuous
  · have := Fld.Lev.der_mul (Pt.taylor x a) (Pt.taylor x b) h
    rw [hp, zero_dvd_iff, sub_eq_zero] at this
    rw [map_mul, this, Pt.aug_taylor, Pt.aug_taylor]; ring
  · obtain ⟨c, e⟩ := f
    rw [Pt.taylor_of, ← Algebra.smul_def, Fld.Lev.der, e, Fld.Lev.int_comp, moment_smul_left _ c.continuous, measureIntegral_of c.continuous,
      ← show ((η g).val : ℤ_[p]) = c (S.toCl g) from congrFun e g, map_natCast, mul_comm]; rfl

end ArtinAllFields.EisensteinLadder.FlagFilling.LinkContinuity
