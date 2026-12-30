import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicHeckeCharacters.PrincipalValues
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology
namespace ArtinGaloisProofs.HeckeCharacterAlgebraicity
open ArtinGalois.Fam.F8B_hk2 ArtinGalois.AutZ

variable {K : Type} [Field K] [NumberField K]

def hcOf (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (hk : IsUnitaryHeckeCharacter₆ c) : HeckeCharacter₂ K where
  χ := Circle.toUnits.comp c
  cont := by
    have h1 : Continuous fun z : (RamanujanSelberg.Ad K)ˣ => ((Circle.toUnits (c z) : ℂˣ) : ℂ) :=
      continuous_subtype_val.comp hk.1
    exact Units.continuous_iff.2 ⟨h1, (h1.inv₀ fun z => (Circle.toUnits (c z)).ne_zero).congr
      fun z => (Units.val_inv_eq_inv_val _).symm⟩
  triv x := by
    show Circle.toUnits (c _) = 1
    rw [hk.2 x, map_one]

theorem c_ofFin_mul (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (a b : (FiniteAdeles₇ K)ˣ) : c (ofFin (a * b)) = c (ofFin a) * c (ofFin b) := by
  rw [ArtinGaloisProofs.LocalIdeleConjugation.ofFin_mul, map_mul]

theorem c_ofFin_pow (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (a : (FiniteAdeles₇ K)ˣ) (n : ℕ) : c (ofFin (a ^ n)) = c (ofFin a) ^ n := by
  rw [← map_pow]
  congr 1
  exact map_pow (Units.map (MonoidHom.inr (InfiniteAdeles₂ K) (FiniteAdeles₇ K))) a n

theorem quot_finite (H : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) (hH : IsOpen (H : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ))
    (hK : ∀ x, ArtinGaloisProofs.LocalIdeleConjugation.prF x ∈ H) : Finite ((AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ ⧸ H) := by
  obtain ⟨C, hC, h⟩ := AutomorphicRepresentationsGL.idele_cpt (K := K)
  have : DiscreteTopology ((AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ ⧸ H) := QuotientGroup.discreteTopology hH
  have hc : Continuous fun x : AutomorphicRepresentationsGL.IdeleGroup₃ K => ((x.2 : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ ⧸ H) :=
    continuous_quotient_mk'.comp continuous_snd
  refine Set.finite_univ_iff.1 (((hC.image hc).finite_of_discrete).subset ?_)
  intro a _
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨q, τ, e⟩ := h (1, y)
  refine ⟨_, e, (QuotientGroup.eq).2 ?_⟩
  have e2 : (AutomorphicRepresentationsGL.principalIdele₂ K q * AutomorphicRepresentationsGL.aI τ * ((1, y) : AutomorphicRepresentationsGL.IdeleGroup₃ K)).2 = ArtinGaloisProofs.LocalIdeleConjugation.prF q * y := by
    refine Units.ext ?_
    simp [AutomorphicRepresentationsGL.principalIdele₂, AutomorphicRepresentationsGL.aI, ArtinGaloisProofs.LocalIdeleConjugation.prF]
  rw [e2]; simpa [mul_inv_rev, mul_comm, mul_left_comm] using H.inv_mem (hK q)

theorem vals_fin (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (hk : IsUnitaryHeckeCharacter₆ c) (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M]
    (hM : ∀ x : Kˣ, (c (ofFin (ArtinGaloisProofs.LocalIdeleConjugation.prF x)) : ℂ) ∈ M) :
    ∃ E : Subfield ℂ, FiniteDimensional ℚ E ∧ ∀ y : (FiniteAdeles₇ K)ˣ, (c (ofFin y) : ℂ) ∈ E := by
  classical
  set μ := hcOf c hk
  set H : Subgroup (FiniteAdeles₇ K)ˣ := (ArtinGaloisProofs.LocalIdeleConjugation.muF μ).ker ⊔ (Units.map (algebraMap K (FiniteAdeles₇ K)).toMonoidHom).range
  have hker : ∀ k ∈ (ArtinGaloisProofs.LocalIdeleConjugation.muF μ).ker, c (ofFin k) = 1 := fun k hk' => by
    have e : Circle.toUnits (c (ofFin k)) = 1 := hk'
    exact Subtype.ext (congrArg Units.val e)
  have hHM : ∀ h ∈ H, (c (ofFin h) : ℂ) ∈ M := fun h hh => by
    obtain ⟨k, hk', r, ⟨x, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 hh
    rw [c_ofFin_mul, hker k hk', one_mul]
    exact hM x
  have hopen : IsOpen (H : Set (FiniteAdeles₇ K)ˣ) :=
    Subgroup.isOpen_mono le_sup_left (ArtinGaloisProofs.LocalIdeleConjugation.hc_open μ)
  have : Finite ((FiniteAdeles₇ K)ˣ ⧸ H) := quot_finite H hopen fun x => Subgroup.mem_sup_right ⟨x, rfl⟩
  set S : Set ℂ := Set.range fun q : (FiniteAdeles₇ K)ˣ ⧸ H => (c (ofFin q.out) : ℂ)
  have : Finite S := (Set.finite_range _).to_subtype
  have hint : ∀ s ∈ S, IsIntegral ℚ s := by
    rintro _ ⟨q, rfl⟩
    refine IsIntegral.of_pow (n := H.index) (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) ?_
    have hm : (c (ofFin (q.out ^ H.index)) : ℂ) ∈ M := hHM _ (H.pow_index_mem _)
    rw [c_ofFin_pow, Circle.coe_pow] at hm
    exact (IntermediateField.isIntegral_iff (x := (⟨_, hm⟩ : M))).1 (IsIntegral.of_finite ℚ (⟨_, hm⟩ : M))
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) := IntermediateField.finiteDimensional_adjoin hint
  set E : IntermediateField ℚ ℂ := M ⊔ IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ E := inferInstance
  refine ⟨E.toSubfield, inferInstance, fun y => ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H y
  have ey : y = ((y : (FiniteAdeles₇ K)ˣ ⧸ H)).out * (h : (FiniteAdeles₇ K)ˣ)⁻¹ := by rw [hh]; group
  rw [ey, c_ofFin_mul, Circle.coe_mul]
  refine E.toSubfield.mul_mem ?_ ?_
  · exact (le_sup_right : IntermediateField.adjoin ℚ S ≤ E)
      (IntermediateField.subset_adjoin ℚ S ⟨(y : (FiniteAdeles₇ K)ˣ ⧸ H), rfl⟩)
  · exact (le_sup_left : M ≤ E) (hHM _ (H.inv_mem h.2))

end ArtinGaloisProofs.HeckeCharacterAlgebraicity
