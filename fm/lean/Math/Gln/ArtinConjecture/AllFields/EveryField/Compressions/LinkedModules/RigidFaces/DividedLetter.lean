import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.TaylorCoefficients
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
open ArtinSoluble Iwasawa BlockStep₂
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O O' : Type} [CommRing O] [CommRing O']

theorem exists_divided [CA.IsCNL O] [IsDomain O] [CharP O p] (𝔮 : Ideal O) [𝔮.IsPrime] {L ζ : Iwasawa O (ClassGroupModTorsion S)} {σ ι : Type} [Fintype σ] [Finite ι]
    (mov : Moving (mapCoeff _ (algebraMap O 𝔮.ResidueField) L)) (one : L ∉ augIdeal O .univ ^ 2)
    (ord : mapCoeff _ (algebraMap O 𝔮.ResidueField) ζ ∉ augIdeal _ .univ ^ (Fintype.card σ - 1)) {Z : ι → Iwasawa O (ClassGroupModTorsion S)} (rig : ∀ i, IsRig (Z i) (L * ζ)) :
    ∃ (ℓ g : LocallyConstant (ClassGroupModTorsion S) ℤ →₀ O) (c : O), c ≠ 0 ∧ evalLetters id (integral (L * ζ)) g ∉ 𝔮 ∧
      (∀ φ ∈ ℓ.support, ∀ (x : ClassGroupModTorsion S) (a : σ → ClassGroupModTorsion S), (p : ℤ) ∣ ∑ J : Finset σ, (-1) ^ J.card * φ (x * ∏ v ∈ J, a v)) ∧
      ∀ Y ∈ insert (L * ζ) (Set.range Z), evalLetters id (integral Y) ℓ = c * evalLetters id (integral Y) g := by
  classical
  obtain ⟨r, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) (G := ClassGroupModTorsion S)
  have : CharP (Localization.AtPrime 𝔮) p := .of_ringHom_of_ne_zero (algebraMap O _) p (NeZero.ne p)
  have : CharP 𝔮.ResidueField p := .of_ringHom_of_ne_zero (algebraMap O _) p (NeZero.ne p)
  have red (x : Iwasawa O (ClassGroupModTorsion S)) : mapCoeff _ (IsLocalRing.residue _) (mapCoeff _ (algebraMap O (Localization.AtPrime 𝔮)) x) = mapCoeff _ (algebraMap O 𝔮.ResidueField) x :=
    mapCoeff_mapCoeff ..
  choose G hG using fun i => Div.dvd_of_isRig (L := mapCoeff _ (algebraMap O (Localization.AtPrime 𝔮)) L) (ζ := mapCoeff _ (algebraMap O _) ζ) (Z := mapCoeff _ (algebraMap O _) (Z i))
    (by rwa [red]) (by rw [red]; exact fun z => ord (z ▸ zero_mem _)) (by rw [← map_mul]; exact (rig i).map _)
  rw [Div.mem_pow_iff e] at one ord
  push Not at one ord
  obtain ⟨d, lt, ne⟩ := ord
  rw [coords_mapCoeff, MvPowerSeries.coeff_map, Ne, Ideal.algebraMap_residueField_eq_zero] at ne
  obtain ⟨w, u, hu, hw, m, c, c0, m'⟩ := Div.exists_vector 𝔮 (L := coords O e L) (by rw [← coords_mapCoeff]; exact EmbeddingLike.map_ne_zero_iff.2 (Div.ne_zero mov))
    one (fun i : Option ι => coords O e (i.elim (L * ζ) Z))
    (fun i => coords _ e (i.elim (mapCoeff _ (algebraMap O (Localization.AtPrime 𝔮)) ζ) G)) (fun i => by
      rw [← coords_mapCoeff, ← coords_mapCoeff, ← map_mul]; cases i; exacts [congrArg _ (map_mul _ L ζ), congrArg _ (hG _)]) (d := d) (N := Fintype.card σ) (by omega)
  choose φ hφ using Div.exists_fun O e
  have key {s w} (m : w ∈ Submodule.span O ((fun d (i : Option ι) => MvPowerSeries.coeff d (coords O e (i.elim (L * ζ) Z))) '' s)) :
      ∃ ℓ : LocallyConstant (ClassGroupModTorsion S) ℤ →₀ O, (∀ ψ ∈ ℓ.support, ψ ∈ φ '' s) ∧ ∀ i : Option ι, evalLetters id (integral (i.elim (L * ζ) Z)) ℓ = w i := by
    obtain ⟨ℓ, a, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination O (x := w) (s := φ '' s) (v := fun ψ (i : Option ι) => integral (i.elim (L * ζ) Z) ψ)).1
      (by simpa only [Set.image_image, hφ] using m)
    exact ⟨ℓ, fun _ h => a h, fun i => by simp [evalLetters, Finsupp.linearCombination_apply, Finsupp.sum]⟩
  obtain ⟨g, -, eg⟩ := key m
  obtain ⟨ℓ, s, eℓ⟩ := key m'
  have eq (i) := (eℓ i).trans (congrArg (c * ·) (eg i).symm)
  refine ⟨ℓ, g, c, c0, ?_, fun ψ m x a => ?_, Set.forall_mem_insert.2 ⟨eq none, Set.forall_mem_range.2 fun i => eq (some i)⟩⟩
  · have := hw none
    rw [Option.elim_none, coords_mapCoeff, MvPowerSeries.coeff_map, ← map_mul, ← eg, Option.elim_none] at this
    rw [FaithfulSMul.algebraMap_injective _ _ this]
    exact Ideal.IsPrime.mul_notMem ‹_› hu ne
  obtain ⟨d, lt, rfl⟩ := s ψ m
  have := (Div.mem_pow_iff e).1 (Ideal.mul_mem_left (augIdeal O .univ ^ Fintype.card σ) (of O x) (b := ∏ v, (1 + (-1 : ℤ) • of O (a v))) (by
    rw [← Finset.card_univ, ← Finset.prod_const, ← ker_aug (p := p)]
    exact Ideal.prod_mem_prod fun v _ => by simp)) d lt
  rw [hφ, ← Kernel.int_apply] at this
  simp only [Finset.prod_one_add, Finset.powerset_univ, ← Finset.smul_prod, ← map_prod, Finset.mul_sum, mul_smul_comm, ← map_mul, map_sum, map_zsmul] at this
  rw [← CharP.intCast_eq_zero_iff O]
  simp only [Kernel.int_apply, Div.integral_of (p := p)] at this
  simpa using this

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
