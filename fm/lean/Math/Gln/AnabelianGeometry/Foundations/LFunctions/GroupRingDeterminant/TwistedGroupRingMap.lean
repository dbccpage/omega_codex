import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.ConstantField
import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.CocycleTrace
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.GeometricSubgroupClosed
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TwistedGroupRingMap
open HE FoxDerivatives UniversalCocycleFamily ConstantField₂
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {O : Type} [CommRing O]
theorem nu [Algebra ℤ_[l] O] (n : ℕ) (h : ¬ l ∣ n) : IsUnit (n : O) := by
  rw [← map_natCast (algebraMap ℤ_[l] O)]
  exact (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h))).map _
def tw {Γ P : Type} [Group Γ] [Group P] (π : Γ →* P) (ψ : Γ →* Oˣ) : Γ →* MonoidAlgebra O P where
  toFun g := MonoidAlgebra.single (π g) (ψ g)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' a b := by simp [MonoidAlgebra.single_mul_single]
variable [Algebra O (PadicAlgClosure₃ l)]
theorem fam [Algebra ℤ_[l] O] [IsScalarTower ℤ_[l] O (PadicAlgClosure₃ l)] (hFG : GeometricProEllGroup) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (H : Subgroup (GK K)) (Z : ValuationSubringSet K) (hH : IsOpenGaloisSubgroup₂ H) (hZ : Z.Finite) (hV : ∃ V ∈ Z, V ≠ ⊤)
    (De : Subgroup H) (hD : ∀ g, g ∈ De ↔ g.1 ∈ barPart p H) (ψ : H →* Oˣ) (ψo : IsOpen (ψ.ker : Set H)) (ψI : ∀ g : H, g.1 ∈ InertiaOff₂ Z → ψ g = 1)
    (a : ℕ) (ha : ¬ l ∣ a) (ψa : ∀ g, ψ g ^ a = 1) {P : Type} [Group P] [Finite P] (hP : IsPGroup l P) (π : De →* P) (πo : IsOpen (π.ker : Set De))
    (πI : ∀ g : De, g.1.1 ∈ InertiaOff₂ Z → π g = 1) : ∃ (J : Type) (_ : Fintype J) (ξ : J → De → MonoidAlgebra O P) (y : J → De),
      UniversalCocycleFamily.Fam l O (tw π (ψ.comp De.subtype)) {g | g.1.1 ∈ InertiaOff₂ Z} ξ y := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  have hc : IsClosed (De : Set H) := by
    obtain ⟨hp, -, _, _, hK⟩ := hB
    convert (geometricSubgroupProfinite_holds p hp ka K hK).1.preimage (continuous_subtype_val (p := (· ∈ H)))
    ext g; exact (hD g).trans (and_iff_right g.2)
  have : CompactSpace De := isCompact_iff_compactSpace.1 hc.isCompact
  let N := (ψ.comp De.subtype).ker
  have No : IsOpen (N : Set De) := ψo.preimage continuous_subtype_val
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen No).isCompact
  let H' := ψ.ker.map H.subtype
  have Ho : IsOpenGaloisSubgroup₂ H' := hH.isOpenMap_subtype_val _ ψo
  have : CompactSpace H' := isCompact_iff_compactSpace.1 (H'.isClosed_of_isOpen Ho).isCompact
  obtain ⟨N', D', _, n1, n2, n3, n4, n5, ⟨F, hF⟩, n6⟩ := hFG l p ka K hB H' Z Ho hZ hV
  let j : N →* H' := (H.subtype.comp (De.subtype.comp N.subtype)).codRestrict _ fun g => ⟨_, g.2, rfl⟩
  have hj : Topology.IsEmbedding j :=
    (Topology.IsEmbedding.subtypeVal.comp (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)).codRestrict _ fun g : N => (j g).2
  obtain rfl : D' = j.range := by
    ext ⟨_, g, hg, rfl⟩
    rw [n2]
    refine ⟨fun h => ⟨⟨⟨g, (hD g).2 ⟨g.2, h.2⟩⟩, hg⟩, rfl⟩, fun ⟨k, hk⟩ => ?_⟩
    rw [← hk]; exact ⟨(j k).2, ((hD _).1 k.1.2).2⟩
  obtain ⟨r, x, hx⟩ := free j hj N' n1 n3 {g | g.1 ∈ InertiaOff₂ Z} (fun g hg => n4 g (Or.inl hg)) (fun g hg h => conj_mem_inertiaOff₂ Z _ hg h) n5 _ (n6 F hF)
  obtain ⟨ξ, hξ⟩ := exists_cocycle_family_of_open_ker (O := O) hx hP (π.comp N.subtype) (πo.preimage continuous_subtype_val) fun g hg => πI _ hg
  have := N.quotient_finite_of_isOpen No
  let _ := Fintype.ofFinite (De ⧸ N)
  obtain ⟨c, hc⟩ := (nu (l := l) (O := O) (Fintype.card (De ⧸ N)) fun h => by
    obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card l h
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    refine ha (hq ▸ orderOf_dvd_of_pow_eq_one ?_)
    rw [← map_pow]; refine (QuotientGroup.eq_one_iff _).2 ?_
    rw [MonoidHom.mem_ker, map_pow]; exact ψa _).exists_left_inv
  refine ⟨_, _, exists_cocycle_family_of_subgroup N No (fun g hg => ψI _ hg) (fun g hg h => by
    have := conj_mem_inertiaOff₂ Z _ hg h.1.1⁻¹
    rw [inv_inv, mul_assoc] at this; exact this) _
    (((FoxDerivatives.lc π πo).prodMk (FoxDerivatives.lc _ No)).comp fun b => MonoidAlgebra.single b.1 b.2.val)
    (fun g hg => by simp [tw, πI g hg, ψI g.1 hg, MonoidAlgebra.one_def]) c hc ξ x ?_⟩
  convert hξ using 2 with g
  have : ψ g.1.1 = 1 := g.2
  simp [tw, this]
  rfl
theorem zc (H : Subgroup (GK K)) (Z : ValuationSubringSet K) (De : Subgroup H) (hD : ∀ g, g ∈ De ↔ g.1 ∈ barPart p H) {d : ℕ} (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d)
    (κ : De → Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)) (hκ : ∀ g, κ g = du f g.1.1) :
    ∃ e : GeometricCocycles₂ p H Z f ≃ₗ[PadicAlgClosure₃ l] CocyclesVanishingOn κ {g | g.1.1 ∈ InertiaOff₂ Z}, ∀ z g, (e z).1 g = z.1 g.1.1 := by
  let ρ : (GK K → Fin d → PadicAlgClosure₃ l) →ₗ[PadicAlgClosure₃ l] (De → Fin d → PadicAlgClosure₃ l) := LinearMap.funLeft _ _ fun g => g.1.1
  have h1 : ∀ z ∈ GeometricCocycles₂ p H Z f, ρ z ∈ CocyclesVanishingOn κ {g | g.1.1 ∈ InertiaOff₂ Z} := by
    refine Submodule.span_le (p := Submodule.comap ρ (CocyclesVanishingOn κ {g | g.1.1 ∈ InertiaOff₂ Z})).2 fun z hz => ⟨hz.1.comp_continuous (f := fun g : De => g.1.1) (by fun_prop) fun g => (hD _).1 g.2,
      fun g hg => hz.2.2.1 _ hg, fun g h => ?_⟩
    rw [hκ]; exact hz.2.2.2 _ ((hD _).1 g.2) _ ((hD _).1 h.2)
  have h2 : ∀ g ∉ barPart p H, ∀ z ∈ GeometricCocycles₂ p H Z f, z g = 0 := fun g hg =>
    Submodule.span_le (p := LinearMap.ker (LinearMap.proj g)).2 fun z hz => hz.2.1 g hg
  let t : barPart p H → De := fun g => ⟨⟨g.1, g.2.1⟩, (hD _).2 g.2⟩
  refine ⟨LinearEquiv.ofBijective (ρ.restrict h1) ⟨(injective_iff_map_eq_zero _).2 fun z hz => Subtype.ext (funext fun g => ?_), fun z => ?_⟩, fun _ _ => rfl⟩
  · by_cases hg : g ∈ barPart p H
    · exact congrFun (congrArg Subtype.val hz) (t ⟨g, hg⟩)
    · exact h2 g hg _ z.2
  refine ⟨⟨fun g => if h : g ∈ barPart p H then z.1 (t ⟨g, h⟩) else 0, Submodule.subset_span ⟨?_, fun g hg => dif_neg hg, fun g hg => ?_, fun g hg h hh => ?_⟩⟩,
    Subtype.ext (funext fun g => dif_pos ((hD _).1 g.2))⟩
  · rw [continuousOn_iff_continuous_restrict]
    refine (z.2.1.comp (g := z.1) (f := t) ((continuous_subtype_val.subtype_mk _).subtype_mk _)).congr fun g => Eq.symm ?_
    exact dif_pos g.2
  · simp only; split_ifs with h
    exacts [z.2.2.1 _ hg, rfl]
  · have := z.2.2.2 (t ⟨g, hg⟩) (t ⟨h, hh⟩)
    rw [hκ] at this
    simp only [dif_pos hg, dif_pos hh]
    exact (dif_pos ((hD _).1 (t ⟨g, hg⟩ * t ⟨h, hh⟩).2)).trans this
theorem rc (H : Subgroup (GK K)) (hH : IsOpenGaloisSubgroup₂ H) (Z : ValuationSubringSet K) {d : ℕ} (σ : H →* Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)) (h : IsLocallyConstant σ)
    (hI : ∀ g : H, g.1 ∈ InertiaOff₂ Z → σ g⁻¹ = 1) : ∃ f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d, IsEllAdicRepUnramifiedOff H Z f ∧ ∀ g : H, f g = (σ g⁻¹)ᵀ := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  obtain ⟨f, hf⟩ : ∃ f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d, ∀ g : H, f g = (σ g⁻¹)ᵀ :=
    ⟨fun g => if h : g ∈ H then (σ (⟨g, h⟩ : H)⁻¹)ᵀ else 0, fun g => dif_pos g.2⟩
  refine ⟨f, ⟨⟨by simpa using hf 1, fun a ha b hb => ?_⟩, ?_, ?_, fun g hg hi => by rw [hf ⟨g, hg⟩, hI _ hi, transpose_one]⟩, hf⟩
  · rw [hf ⟨a, ha⟩, hf ⟨b, hb⟩, ← transpose_mul, ← map_mul, ← _root_.mul_inv_rev]; exact hf (⟨a, ha⟩ * ⟨b, hb⟩)
  · rw [continuousOn_iff_continuous_restrict]
    exact (h.continuous.comp continuous_inv).matrix_transpose.congr fun g => (hf g).symm
  · have := h.range_finite.to_subtype
    refine ⟨IntermediateField.adjoin _ (Set.range fun a : Set.range σ × Fin d × Fin d => a.1.1 a.2.1 a.2.2),
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun g hg i j => ?_⟩
    rw [hf ⟨g, hg⟩]
    exact IntermediateField.subset_adjoin _ _ ⟨(⟨_, _, rfl⟩, j, i), rfl⟩
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TwistedGroupRingMap
