import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.GaloisReciprocityTransfer
open ArtinGalois.Fam ArtinGalois.Fam.GaloisReciprocityTransfer
open DworkFamily.St (Qb Zb Ql AbsGaloisRat Gal Ine Fld DecompositionGroupAt)
open ArtinGalois.Data (LieOverSamePlace)

def cK (K : Fld) (g : AbsGaloisRat) (hg : ∀ x ∈ K, g x ∈ K) (hg' : ∀ x ∈ K, g⁻¹ x ∈ K) : K ≃+* K where
  toFun x := ⟨g x, hg x x.2⟩
  invFun x := ⟨g⁻¹ x, hg' x x.2⟩
  left_inv x := by ext; exact AlgEquiv.symm_apply_apply g (x : Qb)
  right_inv x := by ext; exact AlgEquiv.apply_symm_apply g (x : Qb)
  map_mul' x y := by ext; exact map_mul g (x : Qb) y
  map_add' x y := by ext; exact map_add g (x : Qb) y

theorem under_smul' (K : Fld) (g : AbsGaloisRat) (hg : ∀ x ∈ K, g x ∈ K) (hg' : ∀ x ∈ K, g⁻¹ x ∈ K)
    (P : Ideal Zb) : (g • P).under (𝓞 K) =
      (P.under (𝓞 K)).comap (RingOfIntegers.mapRingEquiv (cK K g hg hg').symm : 𝓞 K →+* 𝓞 K) := by
  ext x
  rw [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap, Ideal.under,
    Ideal.mem_comap]
  rfl

theorem samePl_smul (K : Fld) (g : AbsGaloisRat) (hg : ∀ x ∈ K, g x ∈ K) (hg' : ∀ x ∈ K, g⁻¹ x ∈ K)
    {P Q : Ideal Zb} (h : LieOverSamePlace K P Q) : LieOverSamePlace K (g • P) (g • Q) := by
  unfold LieOverSamePlace at *
  rw [under_smul' K g hg hg', under_smul' K g hg hg', h]

theorem under_eq_smul (K : Fld) (g : AbsGaloisRat) (hg : ∀ x ∈ K, g x ∈ K) (hg' : ∀ x ∈ K, g⁻¹ x ∈ K)
    {P Q : Ideal Zb} (h : P.under (𝓞 K) = Q.under (𝓞 K)) : (g • P).under (𝓞 K) = (g • Q).under (𝓞 K) :=
  samePl_smul K g hg hg' h

theorem mul_mul_inv_mem_inertia_smul (c h : AbsGaloisRat) (P : Ideal Zb) (hh : h ∈ Ine P) : c * h * c⁻¹ ∈ Ine (c • P) := by
  intro x
  show (c * h * c⁻¹) • x - x ∈ c • P
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul, mul_smul, inv_smul_smul]
  exact hh (c⁻¹ • x)

theorem gal_conj (k : Fld) (c : AbsGaloisRat) (hc : ∀ x ∈ k, c⁻¹ x ∈ k) {g : AbsGaloisRat} (hg : g ∈ Gal k) :
    c * g * c⁻¹ ∈ Gal k := by
  rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff] at *
  intro x hx
  show c (g (c⁻¹ x)) = x
  rw [hg _ (hc x hx)]
  exact AlgEquiv.apply_symm_apply c x

def pl (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] : RamanujanSelberg.Pl k :=
  ⟨P.under _, (CharactersWithLocalConditions.under_max k P).isPrime, CharactersWithLocalConditions.under_ne_bot k P⟩

theorem place_asIdeal_eq_under₂ (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] : (pl k P).asIdeal = P.under (𝓞 k) := rfl

theorem under_mono' {k l : Fld} (h : k ≤ l) {P Q : Ideal Zb} (e : LieOverSamePlace l P Q) : LieOverSamePlace k P Q := by
  unfold LieOverSamePlace at e ⊢
  ext a
  have := SetLike.ext_iff.1 e (⟨⟨(a : Qb), h (a : k).2⟩,
    (IsIntegral.map (IntermediateField.inclusion h).toRingHom.toIntAlgHom a.2)⟩ : 𝓞 l)
  exact this

theorem smul_same' {k : Fld} {g : AbsGaloisRat} (hg : g ∈ Gal k) (P : Ideal Zb) : LieOverSamePlace k (g • P) P := by
  unfold LieOverSamePlace
  ext a
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • algebraMap (𝓞 k) Zb a = algebraMap (𝓞 k) Zb a := by
    apply Subtype.ext
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (inv_mem hg) _ (a : k).2
  rw [this]

end ArtinGaloisProofs.GaloisReciprocityTransfer
