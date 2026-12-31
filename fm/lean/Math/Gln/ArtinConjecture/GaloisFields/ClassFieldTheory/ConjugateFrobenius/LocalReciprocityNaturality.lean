import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.HeckeCharacterProduct
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ClassFieldTheory.ArtinMapComparison
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped NumberField Pointwise
open IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.RamifiedPrimeReciprocity
open DworkFamily.St (Fld Zb AbsGaloisRat)

section nat
variable {p : ℕ} [Fact p.Prime] {k : Fld} [NumberField k]

lemma localSubgroup_eq_comap {j : DworkFamily.St.Qb →+* PadicAlgCl p} {R : Ideal Zb} (h : PadicHodge.Ind j R) :
    PadicHodge.localGaloisComap j k R = (CharactersWithLocalConditions.Gal k).comap (PadicHodge.res j) := by
  ext γ
  simp only [PadicHodge.localGaloisComap, Subgroup.mem_comap, AutomorphyLiftingStatement.loc, Subgroup.mem_inf]
  exact ⟨fun h' => h'.2, fun h' => ⟨LarsenPink.res_dec h γ, h'⟩⟩

lemma isOpen_localSubgroup₄ {j : DworkFamily.St.Qb →+* PadicAlgCl p} {R : Ideal Zb} (h : PadicHodge.Ind j R) :
    IsOpen (PadicHodge.localGaloisComap j k R : Set (PadicHodge.Γ p)) := by
  rw [localSubgroup_eq_comap h]
  exact (CharactersWithLocalConditions.isOpen_Gal k).preimage (LarsenPink.res_cont j)

def cK (j : DworkFamily.St.Qb →+* PadicAlgCl p) (k : Fld) (R : Ideal Zb) : ArtinSoluble.L.PField p :=
  IntermediateField.fixedField (PadicHodge.localGaloisComap j k R)

lemma fixingSubgroup_cK {j : DworkFamily.St.Qb →+* PadicAlgCl p} {R : Ideal Zb} (h : PadicHodge.Ind j R) :
    (cK j k R).fixingSubgroup = PadicHodge.localGaloisComap j k R :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨PadicHodge.localGaloisComap j k R, Subgroup.isClosed_of_isOpen _ (isOpen_localSubgroup₄ h)⟩

lemma finiteDimensional_cK {j : DworkFamily.St.Qb →+* PadicAlgCl p} {R : Ideal Zb} (h : PadicHodge.Ind j R) :
    FiniteDimensional ℚ_[p] (cK j k R) :=
  (InfiniteGalois.isOpen_iff_finite (cK j k R)).1 (by
    show IsOpen ((cK j k R).fixingSubgroup : Set (PadicHodge.Γ p))
    rw [fixingSubgroup_cK h]; exact isOpen_localSubgroup₄ h)

def placeModel (K : ArtinSoluble.L.PField p) {j : DworkFamily.St.Qb →+* PadicAlgCl p} {R : Ideal Zb} (h : PadicHodge.Ind j R) (hR : R.IsMaximal)
    (v : HeightOneSpectrum (𝓞 k)) (hv : R.under (𝓞 k) = v.asIdeal) (hK : PadicHodge.localGaloisComap j k R = K.fixingSubgroup) :
    ArtinSoluble.L.ClassFieldTheory₃.Model K j :=
  ⟨⟨k, inferInstance, v, R, hR, hv⟩, (ClassFieldsTheory.LT.exists_emb (y := ⟨k, inferInstance, v, R, hR, hv⟩) h).choose,
    (ClassFieldsTheory.LT.exists_emb (y := ⟨k, inferInstance, v, R, hR, hv⟩) h).choose_spec, hK⟩

theorem nat_main {Z : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z]
    {θ : ↥(CharactersWithLocalConditions.Gal k) →* Z} (hθ : Continuous θ) (s : AbsGaloisRat)
    (hs1 : ∀ g ∈ CharactersWithLocalConditions.Gal k, s * g * s⁻¹ ∈ CharactersWithLocalConditions.Gal k)
    (hs : ∀ g : CharactersWithLocalConditions.Gal k, ∃ hg : s⁻¹ * (g : AbsGaloisRat) * s ∈ CharactersWithLocalConditions.Gal k, θ ⟨_, hg⟩ = (θ g)⁻¹)
    {j : DworkFamily.St.Qb →+* PadicAlgCl p} {R : Ideal Zb} (h : PadicHodge.Ind j R) (hR : R.IsMaximal)
    (v v' : HeightOneSpectrum (𝓞 k)) (hv : R.under (𝓞 k) = v.asIdeal)
    (hR' : (s⁻¹ • R).IsMaximal) (hv' : (s⁻¹ • R).under (𝓞 k) = v'.asIdeal)
    (a a' : kˣ) (ha : s ((a' : k) : DworkFamily.St.Qb) = ((a : k) : DworkFamily.St.Qb)) :
    WeilDeligneTheory.hecke k θ (WeilDeligneTheory.F.atI v' (Units.map (algebraMap k (v'.adicCompletion k)).toMonoidHom a')) =
      (WeilDeligneTheory.hecke k θ (WeilDeligneTheory.F.atI v (Units.map (algebraMap k (v.adicCompletion k)).toMonoidHom a)))⁻¹ := by
  set j' : DworkFamily.St.Qb →+* PadicAlgCl p := j.comp (s : DworkFamily.St.Qb →+* DworkFamily.St.Qb) with hj'def
  have hj' : ∀ x, j (s x) = j' x := fun x => rfl
  have hInd' : PadicHodge.Ind j' (s⁻¹ • R) := fun z => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, h]
    rfl
  have hloc : PadicHodge.localGaloisComap j' k (s⁻¹ • R) = PadicHodge.localGaloisComap j k R := by
    rw [localSubgroup_eq_comap hInd', localSubgroup_eq_comap h]
    ext γ
    simp only [Subgroup.mem_comap]
    rw [WeilDeligneTheory.S.res_conj hj' γ]
    constructor
    · intro hγ
      have := hs1 _ hγ
      simpa [mul_assoc] using this
    · intro hγ
      exact (hs ⟨_, hγ⟩).1
  have fdK := finiteDimensional_cK (k := k) h
  let X := placeModel (cK j k R) h hR v hv (fixingSubgroup_cK h).symm
  let X' := placeModel (cK j k R) hInd' hR' v' hv' (hloc.trans (fixingSubgroup_cK h).symm)
  let z : (v.adicCompletion k)ˣ := Units.map (algebraMap k (v.adicCompletion k)).toMonoidHom a
  let z' : (v'.adicCompletion k)ˣ := Units.map (algebraMap k (v'.adicCompletion k)).toMonoidHom a'
  let u : (↥(cK j k R))ˣ := X.U z
  have hs0 : ArtinSoluble.L.artin (cK j k R) u = ↑(ArtinSoluble.L.art (cK j k R) u) := (ArtinSoluble.L.mk_art_eq_artin _ u).symm
  obtain ⟨w, hw1, hw2⟩ := X.artin_eq_iff.1 hs0
  obtain ⟨w', hw1', hw2'⟩ := X'.artin_eq_iff.1 hs0
  have eu : (((u : ↥(cK j k R)) : PadicAlgCl p)) = j ((a : k) : DworkFamily.St.Qb) := X.emb.2.2 (a : k)
  have ez : WeilDeligneTheory.weilReciprocityMap X.x w = z := by
    apply Units.ext
    apply X.e.injective
    rw [hw2, eu]
    exact (X.emb.2.2 (a : k)).symm
  have ez' : WeilDeligneTheory.weilReciprocityMap X'.x w' = z' := by
    apply Units.ext
    apply X'.e.injective
    rw [hw2', eu]
    have := X'.emb.2.2 (a' : k)
    rw [← hj', ha] at this
    exact this.symm
  have gw : (w : AbsGaloisRat) ∈ CharactersWithLocalConditions.Gal k := (WeilDeligneTheory.weilGroup_le_loc w.2).2
  have gw' : (w' : AbsGaloisRat) ∈ CharactersWithLocalConditions.Gal k := (WeilDeligneTheory.weilGroup_le_loc w'.2).2
  have e1 := hecke_localReciprocity₃ hθ v R hR hv w ⟨w, gw⟩ rfl
  have e2 := hecke_localReciprocity₃ hθ v' (s⁻¹ • R) hR' hv' w' ⟨w', gw'⟩ rfl
  have ew : (w' : AbsGaloisRat) = s⁻¹ * (w : AbsGaloisRat) * s := by
    rw [hw1', WeilDeligneTheory.S.res_conj hj', ← hw1]
  obtain ⟨hg, hθs⟩ := hs ⟨w, gw⟩
  have : (⟨w', gw'⟩ : CharactersWithLocalConditions.Gal k) = ⟨_, hg⟩ := Subtype.ext ew
  change WeilDeligneTheory.hecke k θ (WeilDeligneTheory.F.atI v' (WeilDeligneTheory.weilReciprocityMap X'.x w')) = θ _ at e2
  change WeilDeligneTheory.hecke k θ (WeilDeligneTheory.F.atI v (WeilDeligneTheory.weilReciprocityMap X.x w)) = θ _ at e1
  rw [ez'] at e2
  rw [ez] at e1
  rw [e2, e1, this, hθs]

end nat
end ArtinGaloisProofs.RamifiedPrimeReciprocity
