import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Hartogs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Padic
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]

open IsLocalRing in
variable (K 𝒢) in
theorem Demushkin₂.exists_hom : ∃ Φ : Iwasawa ℤ_[p] 𝒢 →+* iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K), (∀ g χ, (Φ (Iwasawa.of _ g)).1 χ = χ.toC g) ∧
    (∀ (a : ℤ_[p]) χ, (Φ (algebraMap _ _ a)).1 χ = algebraMap ℚ_[p] ℂ_[p] a) ∧ ∀ χ, ∀ a ∈ maximalIdeal _, ‖(Φ a).1 χ‖ < 1 := by
  let ι : ℤ_[p] →+* CompletedUnramifiedIntegers p K := ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict _ fun a =>
    Subring.mem_inf.2 ⟨show algebraMap ℚ_[p] ℂ_[p] a ∈ _ by simpa using LF.emb_mem_Wf (emb K 1) (algebraMap ℚ_[p] K a), (norm_algebraMap' ℂ_[p] (a : ℚ_[p])).trans_le a.2⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Iwasawa ℤ_[p] 𝒢 →+* iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K), ∀ a χ, (Φ a).1 χ = χ.val (Iwasawa.mapCoeff 𝒢 ι a) :=
    ⟨(RingHom.rangeRestrict _).comp (Iwasawa.mapCoeff 𝒢 ι), fun _ _ => rfl⟩
  have h1 (g χ) : (Φ (Iwasawa.of _ g)).1 χ = χ.toC g := by rw [hΦ, Iwasawa.mapCoeff_of, Char.val_of]
  have h2 (a : ℤ_[p]) (χ) : (Φ (algebraMap _ _ a)).1 χ = algebraMap ℚ_[p] ℂ_[p] a := by
    rw [hΦ, Iwasawa.mapCoeff_algebraMap, Char.val_algebraMap]; rfl
  refine ⟨Φ, h1, h2, fun χ => ?_⟩
  let P : Ideal (Iwasawa ℤ_[p] 𝒢) :=
    { carrier := {a | ‖(Φ a).1 χ‖ < 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simpa using (IsUltrametricDist.norm_add_le_max ((Φ a).1 χ) ((Φ b).1 χ)).trans_lt (max_lt ha hb)
      smul_mem' := fun a b h => by simpa using mul_lt_one_of_nonneg_of_lt_one_right (iwasawaFunctionRing₂.norm_le (Φ a).2 χ) (norm_nonneg _) h }
  have hP (a) : a ∈ P ↔ ‖(Φ a).1 χ‖ < 1 := .rfl
  show maximalIdeal _ ≤ P
  rw [Iwasawa.maximalIdeal_eq]
  refine sup_le (Ideal.map_le_iff_le_comap.2 fun a ha => ?_) (Iwasawa.augIdeal_le.2 fun g _ => ?_)
  · rw [Ideal.mem_comap, hP, h2, norm_algebraMap']; exact PadicInt.mem_nonunits.1 ha
  · simpa [hP, h1] using χ.norm_sub_one g

open IsLocalRing in
theorem Ab.exists_pres (A : Ab K 𝒢) {n : ℕ} (h : Module.finrank ℚ_[p] K = n) : Nonempty (A.Pres n) := by
  classical
  have : Finite (ResidueField (Iwasawa ℤ_[p] 𝒢)) := .of_injective _
    ((PadicInt.residueField (p := p)).injective.comp (ResidueField.map (Iwasawa.aug ℤ_[p] 𝒢 : Iwasawa ℤ_[p] 𝒢 →+* ℤ_[p])).injective)
  have : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact
  obtain ⟨Φ, h1, h2, h3⟩ := Demushkin₂.exists_hom K 𝒢
  let φ (χ : Char p 𝒢) : Iwasawa ℤ_[p] 𝒢 →+* ℂ_[p] := (Pi.evalRingHom _ χ).comp ((Subring.subtype _).comp Φ)
  have E := LocEuler.euler_char (PComplete.mem_maximalIdeal p (Iwasawa ℤ_[p] 𝒢)) K.fixingSubgroup_isOpen
    ((Iwasawa.of ℤ_[p]).comp A.gal.toMonoidHom) fun j => by
      obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar 𝒢 _ (PComplete.mem_maximalIdeal p ℤ_[p]) j
      rw [Iwasawa.maximalIdeal_eq]
      exact (((map_continuous A.gal).tendsto' 1 1 (map_one _)).eventually_mem U.mem_nhds_one).mono fun g => hU _
  rw [← K.finrank_eq_fixingSubgroup_index, h] at E
  have h4 (g : K.fixingSubgroup) : (Φ (Iwasawa.of ℤ_[p] (A.gal g) -
      algebraMap ℤ_[p] _ (cyclotomicCharacter (PadicAlgCl p) p g.1.toRingEquiv))).1 =
        fun χ => χ.toC (A.gal g) - A.eps.toC (A.gal g) := funext fun χ => by
    rw [map_sub, AddSubgroupClass.coe_sub, Pi.sub_apply, h1, h2, sub_right_inj]
    exact (congrArg (fun u : (PadicAlgCl p)ˣ => (u.1 : ℂ_[p])) (A.eps_gal g)).symm
  obtain ⟨x, r, u, hu, hr, H⟩ := Demushkin.exists_pres_field (χ := fun g => Iwasawa.of ℤ_[p] (A.gal g)) E fun g hg =>
    (hg.map (φ A.eps)).ne_zero ((congrFun (h4 g) A.eps).trans (sub_self _))
  refine ⟨h, fun i => x i, fun i => (x i).2, fun χ i => φ χ (r i), fun i => (Φ _).2, ?_,
    fun χ g i => φ χ (if h : g ∈ K.fixingSubgroup then u ⟨g, h⟩ i else 0), fun g i => (Φ _).2, fun χ i => ?_, fun χ c => ?_⟩
  · have := congrArg (fun I => Submodule.map (Algebra.linearMap (iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) (Char p 𝒢 → ℂ_[p])) (Ideal.map Φ I)) hr
    simp only [Ideal.map_span] at this
    simp only [Ideal.span, Submodule.map_span, ← Set.range_comp] at this
    rw [← A.gal_surj.range_comp]
    exact this.trans (congrArg (fun f => Submodule.span _ (Set.range f)) (funext h4))
  · ext j
    rw [dif_pos (x i).2, Subtype.coe_eta, hu]; simp [Pi.single_apply]
  · have h5 (g : K.fixingSubgroup) : φ χ (Iwasawa.of ℤ_[p] (A.gal g)) = A.toGal χ g := by
      rw [toGal, dif_pos g.2]; exact h1 _ _
    refine Iff.trans ?_ ((H ℂ_[p] (φ χ) (fun a => iwasawaFunctionRing₂.norm_le (Φ a).2 χ) (h3 χ) fun g => c g).trans (and_congr .rfl ?_))
    · simp only [h5]
      exact ⟨fun k => ⟨fun a b => k.mul a a.2 b b.2, k.cont.comp_continuous continuous_subtype_val Subtype.prop⟩,
        fun k => ⟨fun a ha b hb => k.1 ⟨a, ha⟩ ⟨b, hb⟩, continuousOn_iff_continuous_restrict.2 k.2⟩⟩
    · exact Subtype.forall.trans (forall₂_congr fun g hg => by simp only [dif_pos hg]; rfl)

end ArtinSoluble.C.Rec
