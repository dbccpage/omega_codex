import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.VanishingRanges
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.Henselian.AlgebraicallyClosedField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
section
open CategoryTheory Limits AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain
noncomputable section
namespace EtaleCohomologyTheory
instance algebra_localization_algClosure (P : Ideal Zb) [P.IsPrime] : Algebra (UnitarySimilitudeShimura.ClosureValuationRing P) Qb := (UnitarySimilitudeShimura.ClosureValuationRing.toQ P).toAlgebra
namespace Van
variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {X : SmallScheme₂} (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w))
abbrev IntegralModelScheme : SmallScheme₂ := UnitarySimilitudeShimura.bc f v.toO
abbrev SpecialFibreScheme : SmallScheme₂ := UnitarySimilitudeShimura.bc f v.toRes
abbrev GenericFibreScheme₂ : SmallScheme₂ := UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)
def integralModelStructureMap : UnitarySimilitudeShimura.bc f v.toO ⟶ Sp (UnitarySimilitudeShimura.ClosureValuationRing v.P) := pullback.snd _ _
def fs : UnitarySimilitudeShimura.bc f v.toRes ⟶ Sp (UnitarySimilitudeShimura.primeResidueField v.P) := pullback.snd _ _
def fg : UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) ⟶ Sp Qb := pullback.snd _ _
theorem toQ_comp : (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P).comp v.toO = UnitarySimilitudeShimura.LocalizedIntegers.toQ w := by
  apply IsLocalization.ringHom_ext w.asIdeal.primeCompl
  ext a
  simp only [RingHom.comp_apply, UnitarySimilitudeShimura.Over.toO, Localization.localRingHom_to_map, UnitarySimilitudeShimura.ClosureValuationRing.toQ, UnitarySimilitudeShimura.LocalizedIntegers.toQ, UnitarySimilitudeShimura.LocalizedIntegers.toK,
    IsLocalization.lift_eq]
  rfl
theorem spm_toQ_eq_comp : UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) = UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P) ≫ UnitarySimilitudeShimura.spectrumMap₂ v.toO := by
  simp only [UnitarySimilitudeShimura.spectrumMap₂]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, toQ_comp]
theorem spm_toRes_eq_residue_comp_toO : UnitarySimilitudeShimura.spectrumMap₂ v.toRes = UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) ≫ UnitarySimilitudeShimura.spectrumMap₂ v.toO := by
  simp only [UnitarySimilitudeShimura.spectrumMap₂]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
def gη : UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) ⟶ UnitarySimilitudeShimura.bc f v.toO :=
  pullback.map _ _ _ _ (𝟙 X) (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P)) (𝟙 _) (by simp) (by rw [spm_toQ_eq_comp v]; simp)
def gs : UnitarySimilitudeShimura.bc f v.toRes ⟶ UnitarySimilitudeShimura.bc f v.toO :=
  pullback.map _ _ _ _ (𝟙 X) (UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P))) (𝟙 _) (by simp) (by rw [spm_toRes_eq_residue_comp_toO v]; simp)
def ptS (z : UnitarySimilitudeShimura.Pts f v.toRes) : Sp (UnitarySimilitudeShimura.primeResidueField v.P) ⟶ UnitarySimilitudeShimura.bc f v.toRes := pullback.lift z.1 (𝟙 _) (by simpa using z.2)
end Van
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain
noncomputable section
namespace EtaleCohomologyTheory
namespace Van
namespace Tr
variable (P : Ideal Zb) [P.IsMaximal]

theorem algebraMap_Zb_ne_zero {s : Zb} (hs : s ≠ 0) : algebraMap Zb Qb s ≠ 0 := fun h =>
  hs ((map_eq_zero_iff _ RingOfIntegers.coe_injective).1 h)

theorem toQ_mk' (a : Zb) (s : P.primeCompl) :
    UnitarySimilitudeShimura.ClosureValuationRing.toQ P (IsLocalization.mk' (UnitarySimilitudeShimura.ClosureValuationRing P) a s) = algebraMap Zb Qb a / algebraMap Zb Qb s := by
  have hs : algebraMap Zb Qb s ≠ 0 := algebraMap_Zb_ne_zero (fun h => s.2 (h ▸ P.zero_mem))
  rw [UnitarySimilitudeShimura.ClosureValuationRing.toQ, IsLocalization.lift_mk'_spec]
  field_simp

theorem toQ_alg (a : Zb) : UnitarySimilitudeShimura.ClosureValuationRing.toQ P (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) a) = algebraMap Zb Qb a := by
  rw [UnitarySimilitudeShimura.ClosureValuationRing.toQ, IsLocalization.lift_eq]

theorem toQ_inj : Function.Injective (UnitarySimilitudeShimura.ClosureValuationRing.toQ P) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
  have hs : algebraMap Zb Qb s ≠ 0 := algebraMap_Zb_ne_zero (fun h => s.2 (h ▸ P.zero_mem))
  simp only [toQ_mk', div_eq_zero_iff, hs, or_false] at hy
  have : a = 0 := by
    by_contra h; exact algebraMap_Zb_ne_zero h hy
  simp [this]

theorem key (k : Fld) [FiniteDimensional ℚ k] (u v : 𝓞 k)
    (h : algebraMap (𝓞 k) (Localization.AtPrime (P.under (𝓞 k))) u ∣
      algebraMap (𝓞 k) (Localization.AtPrime (P.under (𝓞 k))) v)
    (hu : algebraMap (𝓞 k) Zb u ≠ 0) :
    ∃ y, UnitarySimilitudeShimura.ClosureValuationRing.toQ P y = algebraMap Zb Qb (algebraMap (𝓞 k) Zb v) / algebraMap Zb Qb (algebraMap (𝓞 k) Zb u) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (P.under (𝓞 k)).primeCompl r
  have hs : algebraMap (𝓞 k) Zb s ∉ P := s.2
  have e1 : algebraMap (𝓞 k) (Localization.AtPrime (P.under (𝓞 k))) (v * s) =
      algebraMap (𝓞 k) (Localization.AtPrime (P.under (𝓞 k))) (u * c) := by
    simp only [map_mul] at hr ⊢
    rw [hr, mul_assoc, IsLocalization.mk'_spec]
  have e2 : v * s = u * c := IsLocalization.injective (M := (P.under (𝓞 k)).primeCompl)
    (Localization.AtPrime (P.under (𝓞 k))) (Ideal.primeCompl_le_nonZeroDivisors _) e1
  refine ⟨IsLocalization.mk' (UnitarySimilitudeShimura.ClosureValuationRing P) (algebraMap (𝓞 k) Zb c) (⟨algebraMap (𝓞 k) Zb s, hs⟩ : P.primeCompl), ?_⟩
  rw [toQ_mk']
  have hs0 : algebraMap Zb Qb (algebraMap (𝓞 k) Zb s) ≠ 0 := algebraMap_Zb_ne_zero (fun h => hs (h ▸ P.zero_mem))
  have hu0 : algebraMap Zb Qb (algebraMap (𝓞 k) Zb u) ≠ 0 := algebraMap_Zb_ne_zero hu
  have e3 := congrArg (fun z => algebraMap Zb Qb (algebraMap (𝓞 k) Zb z)) e2
  simp only [map_mul] at e3
  rw [div_eq_div_iff hs0 hu0]
  linear_combination e3.symm

end Tr
end Van
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain
noncomputable section
namespace EtaleCohomologyTheory
namespace Van
namespace Tr
variable (P : Ideal Zb) [P.IsMaximal]

theorem mem_or_inv (x : Qb) : (∃ y, UnitarySimilitudeShimura.ClosureValuationRing.toQ P y = x) ∨ ∃ y, UnitarySimilitudeShimura.ClosureValuationRing.toQ P y = x⁻¹ := by
  by_cases hx : x = 0
  · exact Or.inl ⟨0, by simp [hx]⟩
  let k : Fld := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ k := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have := nf k
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 k)
    (⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ : k)
  have hQ : ∀ z : 𝓞 k, algebraMap Zb Qb (algebraMap (𝓞 k) Zb z) = algebraMap k Qb (algebraMap (𝓞 k) k z) :=
    fun z => rfl
  have hx' : x = algebraMap Zb Qb (algebraMap (𝓞 k) Zb a) / algebraMap Zb Qb (algebraMap (𝓞 k) Zb b) := by
    rw [hQ, hQ, ← map_div₀, hab]; rfl
  have hb0 : algebraMap Zb Qb (algebraMap (𝓞 k) Zb b) ≠ 0 := by
    rw [hQ]; exact (map_ne_zero _).2 (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)
  have ha0 : algebraMap Zb Qb (algebraMap (𝓞 k) Zb a) ≠ 0 := fun h => hx (by rw [hx', h, zero_div])
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 k) (under_ne_bot k P)
    (Localization.AtPrime (P.under (𝓞 k)))
  rcases ValuationRing.dvd_total (algebraMap (𝓞 k) (Localization.AtPrime (P.under (𝓞 k))) a)
    (algebraMap (𝓞 k) (Localization.AtPrime (P.under (𝓞 k))) b) with h | h
  · obtain ⟨y, hy⟩ := key P k a b h (fun h0 => ha0 (by rw [h0, map_zero]))
    exact Or.inr ⟨y, by rw [hy, hx', inv_div]⟩
  · obtain ⟨y, hy⟩ := key P k b a h (fun h0 => hb0 (by rw [h0, map_zero]))
    exact Or.inl ⟨y, by rw [hy, hx']⟩

def VS : ValuationSubring Qb where
  toSubring := (UnitarySimilitudeShimura.ClosureValuationRing.toQ P).range
  mem_or_inv_mem' x := (mem_or_inv P x).imp (fun ⟨y, h⟩ => ⟨y, h⟩) (fun ⟨y, h⟩ => ⟨y, h⟩)

def eqv : UnitarySimilitudeShimura.ClosureValuationRing P ≃+* VS P :=
  RingEquiv.ofBijective ((UnitarySimilitudeShimura.ClosureValuationRing.toQ P).codRestrict (VS P) fun y => ⟨y, rfl⟩)
    ⟨fun _ _ h => toQ_inj P (congrArg Subtype.val h), fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩

theorem alg_eq (y : UnitarySimilitudeShimura.ClosureValuationRing P) : algebraMap (UnitarySimilitudeShimura.ClosureValuationRing P) Qb y = UnitarySimilitudeShimura.ClosureValuationRing.toQ P y := rfl

instance fr : IsFractionRing (UnitarySimilitudeShimura.ClosureValuationRing P) Qb := by
  refine (isLocalization_iff _ _).2 ⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, by rw [toQ_inj P h]⟩⟩
  · refine Ne.isUnit ?_
    rw [alg_eq, Ne, ← map_zero (UnitarySimilitudeShimura.ClosureValuationRing.toQ P)]
    exact fun h => nonZeroDivisors.ne_zero y.2 (toQ_inj P h)
  · by_cases hz : z = 0
    · exact ⟨(0, 1), by simp [hz]⟩
    rcases mem_or_inv P z with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨(y, 1), by simp [alg_eq, hy]⟩
    · have hy0 : y ≠ 0 := fun h => inv_ne_zero hz (by rw [← hy, h, map_zero])
      exact ⟨(1, ⟨y, mem_nonZeroDivisors_of_ne_zero hy0⟩), by simp [alg_eq, hy, hz]⟩

instance vr : ValuationRing (UnitarySimilitudeShimura.ClosureValuationRing P) :=
  (ValuationRing.iff_isInteger_or_isInteger (UnitarySimilitudeShimura.ClosureValuationRing P) Qb).2 fun x =>
    (mem_or_inv P x).imp (fun ⟨y, h⟩ => ⟨y, h⟩) (fun ⟨y, h⟩ => ⟨y, h⟩)

theorem two (𝔭 : Ideal (UnitarySimilitudeShimura.ClosureValuationRing P)) (h𝔭 : 𝔭.IsPrime) : 𝔭 = ⊥ ∨ 𝔭 = IsLocalRing.maximalIdeal (UnitarySimilitudeShimura.ClosureValuationRing P) := by
  by_cases h0 : 𝔭 = ⊥
  · exact Or.inl h0
  right
  have hm := IsLocalization.map_under P.primeCompl (UnitarySimilitudeShimura.ClosureValuationRing P) 𝔭
  set q := Ideal.under Zb 𝔭
  have hq0 : q ≠ ⊥ := fun h => h0 (by rw [← hm, h, Ideal.map_bot])
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq0
  have hc : q.comap (algebraMap ℤ Zb) ≠ ⊥ :=
    CompatibilityTheory.Ideal.comap_ne_bot_of_integral_mem hz0 hz (Algebra.IsIntegral.isIntegral z)
  have : (q.comap (algebraMap ℤ Zb)).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hc
  have hqm : q.IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ) q inferInstance
  have hle : q ≤ P := by
    intro z hz
    by_contra hzP
    exact h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem _ hz
      (IsLocalization.map_units (UnitarySimilitudeShimura.ClosureValuationRing P) (⟨z, hzP⟩ : P.primeCompl)))
  have hqP : q = P := hqm.eq_of_le (Ideal.IsMaximal.ne_top inferInstance) hle
  rw [← hm, hqP, Localization.AtPrime.map_eq_maximalIdeal]

end Tr
theorem res_surj' (P : Ideal Zb) [P.IsMaximal] :
    Function.Surjective fun x : Zb => IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P) (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) x) := by
  intro r
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
  obtain ⟨t, i, hi, ht⟩ := Ideal.IsMaximal.exists_inv (inferInstance : P.IsMaximal) s.2
  refine ⟨a * t, ?_⟩
  simp only
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  have hs := IsLocalization.mk'_spec (UnitarySimilitudeShimura.ClosureValuationRing P) (1 : Zb) s
  rw [map_one] at hs
  have e : algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) (a * t) - IsLocalization.mk' (UnitarySimilitudeShimura.ClosureValuationRing P) a s =
      IsLocalization.mk' (UnitarySimilitudeShimura.ClosureValuationRing P) (1 : Zb) s * algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) (a * t * s - a) := by
    rw [IsLocalization.mk'_eq_mul_mk'_one a s]
    simp only [map_sub, map_mul]
    linear_combination (-(algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) a * algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) t)) * hs
  rw [e]
  refine Ideal.mul_mem_left _ _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff (UnitarySimilitudeShimura.ClosureValuationRing P) P _).2 ?_)
  have : a * t * (s : Zb) - a = -(a * i) := by linear_combination a * ht
  rw [this]
  exact P.neg_mem (P.mul_mem_left a hi)
end Van
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain
noncomputable section
namespace EtaleCohomologyTheory
namespace Van
namespace Tr

theorem map_sq {C : Type*} [Category C] [HasPullbacks C] {X S A B : C} (f : X ⟶ S) (a : A ⟶ S) (b : B ⟶ S)
    (u : A ⟶ A) (m : A ⟶ B) (t : B ⟶ B) (h : u ≫ m = m ≫ t)
    (h₁ : f ≫ 𝟙 S = 𝟙 X ≫ f) (h₂ : a ≫ 𝟙 S = u ≫ a) (h₃ : a ≫ 𝟙 S = m ≫ b) (h₄ : b ≫ 𝟙 S = t ≫ b) :
    pullback.map f a f a (𝟙 X) u (𝟙 S) h₁ h₂ ≫ pullback.map f a f b (𝟙 X) m (𝟙 S) h₁ h₃ =
      pullback.map f a f b (𝟙 X) m (𝟙 S) h₁ h₃ ≫ pullback.map f b f b (𝟙 X) t (𝟙 S) h₁ h₄ := by
  apply pullback.hom_ext <;>
    simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.comp_id, h]

theorem specMap_comp_eq₁₂ {Q R S : Type} [CommRing Q] [CommRing R] [CommRing S] (ψ : Q →+* R) (φ : R →+* S) :
    UnitarySimilitudeShimura.spectrumMap₂ φ ≫ UnitarySimilitudeShimura.spectrumMap₂ ψ = UnitarySimilitudeShimura.spectrumMap₂ (φ.comp ψ) := by
  simp only [UnitarySimilitudeShimura.spectrumMap₂, ← Spec.map_comp]; rfl

variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) (g : G) (hg : g ∈ Dec v.P ⊓ Gal k)
include hg

theorem hP : v.P = v.P.comap (MulSemiringAction.toRingHom G Zb g) := by
  ext x; exact (smul_mem_iff_of_Dec hg.1 x).symm

def gO : UnitarySimilitudeShimura.ClosureValuationRing v.P →+* UnitarySimilitudeShimura.ClosureValuationRing v.P := Localization.localRingHom v.P v.P _ (hP v g hg)

instance gO_local : IsLocalHom (gO v g hg) := Localization.isLocalHom_localRingHom _ _ _ _

theorem galois_fixes_base_field (y : k) : g (y : Qb) = y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg.2 _ y.2

theorem gO_comp_toO : (gO v g hg).comp v.toO = v.toO := by
  apply IsLocalization.ringHom_ext w.asIdeal.primeCompl
  ext a
  simp only [RingHom.comp_apply, UnitarySimilitudeShimura.Over.toO, Localization.localRingHom_to_map, gO]
  congr 1
  apply RingOfIntegers.ext
  rw [MulSemiringAction.toRingHom_apply, coe_smul, coe_alg, galois_fixes_base_field v g hg]

theorem g_toQ : (g : Qb →+* Qb).comp (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) = UnitarySimilitudeShimura.LocalizedIntegers.toQ w := by
  ext y; exact galois_fixes_base_field v g hg (UnitarySimilitudeShimura.LocalizedIntegers.toK w y)

theorem comp_toQ_eq_toQ_comp_gO : (g : Qb →+* Qb).comp (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P) = (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P).comp (gO v g hg) := by
  apply IsLocalization.ringHom_ext v.P.primeCompl
  ext x
  simp only [RingHom.comp_apply, gO, Localization.localRingHom_to_map, UnitarySimilitudeShimura.ClosureValuationRing.toQ, IsLocalization.lift_eq]
  rw [MulSemiringAction.toRingHom_apply]
  exact (coe_smul g x).symm

end Tr

variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {X : SmallScheme₂} {f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)}

theorem gal_sq' (g : G) (hg : g ∈ Dec v.P ⊓ Gal k) : ∃ (σ : UnitarySimilitudeShimura.primeResidueField v.P →+* UnitarySimilitudeShimura.primeResidueField v.P) (ĝ : UnitarySimilitudeShimura.bc f v.toO ⟶ UnitarySimilitudeShimura.bc f v.toO),
    σ.comp v.toRes = v.toRes ∧ (∀ x : Zb, σ (IsLocalRing.residue _ (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) x)) =
      IsLocalRing.residue _ (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) (g • x))) ∧
    UnitarySimilitudeShimura.galMap f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (g : Qb →+* Qb) ≫ gη v f = gη v f ≫ ĝ ∧
    UnitarySimilitudeShimura.galMap f v.toRes σ ≫ gs v f = gs v f ≫ ĝ := by
  have hl := Tr.gO_local v g hg
  set γ := Tr.gO v g hg
  have hO : γ.comp v.toO = v.toO := Tr.gO_comp_toO v g hg
  let σ : UnitarySimilitudeShimura.primeResidueField v.P →+* UnitarySimilitudeShimura.primeResidueField v.P := IsLocalRing.ResidueField.map γ
  have hσ : σ.comp (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) = (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)).comp γ :=
    IsLocalRing.ResidueField.map_comp_residue γ
  have h1 : σ.comp v.toRes = v.toRes := by
    rw [UnitarySimilitudeShimura.Over.toRes, ← RingHom.comp_assoc, hσ, RingHom.comp_assoc, hO]
  refine ⟨σ, UnitarySimilitudeShimura.galMap f v.toO γ, h1, fun x => ?_, ?_, ?_⟩
  · rw [IsLocalRing.ResidueField.map_residue]
    exact congrArg _ (Localization.localRingHom_to_map _ _ _ _ x)
  · rw [UnitarySimilitudeShimura.galMap, dif_pos (Tr.g_toQ v g hg), UnitarySimilitudeShimura.galMap, dif_pos hO, gη]
    apply Tr.map_sq
    rw [Tr.specMap_comp_eq₁₂, Tr.specMap_comp_eq₁₂, Tr.comp_toQ_eq_toQ_comp_gO v g hg]
  · rw [UnitarySimilitudeShimura.galMap, dif_pos h1, UnitarySimilitudeShimura.galMap, dif_pos hO, gs]
    apply Tr.map_sq
    rw [Tr.specMap_comp_eq₁₂, Tr.specMap_comp_eq₁₂, hσ]

end Van
end EtaleCohomologyTheory
end
end
