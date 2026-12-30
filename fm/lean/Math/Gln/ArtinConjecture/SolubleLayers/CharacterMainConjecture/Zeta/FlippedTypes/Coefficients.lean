import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.CompleteDiscreteValuationRing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ultrapowers.FaithfulFlatness
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.UniversalProperty
namespace ArtinSoluble.C.Mix
open IsLocalRing
variable {p : ℕ} [Fact p.Prime]

theorem exists_coef_ultra {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (f : A →+* ℂ_[p]) (i : Function.Injective f)
    (le : ∀ a, ‖f a‖ ≤ 1) (un : ∀ a, IsUnit a ↔ ‖f a‖ = 1) (z : ℤ_[p] →+* A) (hz : ∀ a, f (z a) = algebraMap ℚ_[p] ℂ_[p] a) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : Algebra ℤ_[p] W) (_ : Algebra W (𝕌 p)), Coef p W ∧ CA.IsCNL W ∧ PComplete p W ∧
      (∀ c : ℕ → A, ∃ b, Ultra.HasLim (fun m => f (c m)) (algebraMap W (𝕌 p) b)) ∧
      ∀ b, ∃ c : ℕ → A, Ultra.HasLim (fun m => f (c m)) (algebraMap W (𝕌 p) b) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have l := (le π).lt_of_ne (mt (un π).2 hπ.not_isUnit)
  obtain ⟨x, hx, m⟩ := UltraRing.exists_toUltra (fun _ => f) l (fun _ => le) fun _ a h => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 (hπ.maximalIdeal_eq ▸ h)
    rw [map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (le b)
  have c (a : A) : x (algebraMap A _ a) = algebraMap ℂ_[p] _ (f a) := (hx fun _ => a).unique (.const _)
  have I := UltraRing.irreducible hπ
  let zA := ((algebraMap A (UltraRing A)).comp z).toAlgebra
  let xA : Algebra (UltraRing A) (𝕌 p) := x.toAlgebra
  have : FaithfulSMul (UltraRing A) (𝕌 p) := (faithfulSMul_iff_algebraMap_injective _ _).2 <| (injective_iff_map_eq_zero x).2 fun a h =>
    by_contra fun n => by
      obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible n I
      rw [map_mul, map_pow, c] at h
      exact mul_ne_zero (u.isUnit.map x).ne_zero (pow_ne_zero _ ((map_ne_zero _).2 ((map_ne_zero_iff f i).2 hπ.ne_zero))) h
  refine ⟨UltraRing A, inferInstance, inferInstance, zA, xA, ⟨inferInstance,
    UltraRing.mk_surjective.forall.2 fun a => (hx a).norm_le (.of_forall fun _ => le _), fun a h => (m a h).trans_lt l,
    fun a => (c (z a)).trans (congrArg _ (hz a))⟩, ⟨⟩, .of_mem (maximalIdeal _) ?_, fun a => ⟨_, hx a⟩, UltraRing.mk_surjective.forall.2 fun a => ⟨a, hx a⟩⟩
  rw [I.maximalIdeal_eq, Ideal.mem_span_singleton, ← map_natCast (algebraMap A _)]
  refine map_dvd _ (Ideal.mem_span_singleton.1 (hπ.maximalIdeal_eq.le fun h => ?_))
  exact ((Rec.LF.norm_p p ℂ_[p]).trans_lt (inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt))).ne (by simpa only [map_natCast] using (un _).1 h)

theorem exists_coef_wi' (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : Algebra ℤ_[p] W) (_ : Algebra W (𝕌 p)), Coef p W ∧ CA.IsCNL W ∧ PComplete p W ∧
      (∀ c : ℕ → Rec.CompletedUnramifiedIntegers p E, ∃ b, Ultra.HasLim (fun m => (c m : ℂ_[p])) (algebraMap W (𝕌 p) b)) ∧
      ∀ b, ∃ c : ℕ → Rec.CompletedUnramifiedIntegers p E, Ultra.HasLim (fun m => (c m : ℂ_[p])) (algebraMap W (𝕌 p) b) :=
  have := Rec.LF.isDiscreteValuationRing_Wi (p := p) (K := E)
  have := Rec.LF.isInts_completeDVR (p := p) (K := E)
  exists_coef_ultra (Rec.CompletedUnramifiedIntegers p E).subtype Subtype.val_injective (·.2.2) (fun _ => Rec.LF.isUnit_iff)
    (((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict _ fun a => show algebraMap ℚ_[p] ℂ_[p] a ∈ Rec.CompletedUnramifiedIntegers p E from
      ⟨(IsAlgClosed.lift : Rec.Emb p E).commutes a ▸ Rec.LF.emb_mem_Wf _ _, (norm_algebraMap' ℂ_[p] (a : ℚ_[p])).trans_le a.2⟩) fun _ => rfl

end ArtinSoluble.C.Mix
