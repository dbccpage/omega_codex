import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.GlobalLocalStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CharacterTwists
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8k_fwd
set_option linter.unusedSectionVars false
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal)
open ArtinGalois.Fam.F8B_hk2 (IsUnitaryHeckeCharacter₆ uF uC)

section
variable {K : Fld} [NumberField K]

theorem pow_one_of_open (η : Gal K →* ℂˣ) (hη : IsOpen (η.ker : Set (Gal K))) (g : Gal K) :
    ∃ n, 0 < n ∧ η g ^ n = 1 := by
  set H : Subgroup AbsGaloisRat := η.ker.map (Gal K).subtype with hH
  have hGo : IsOpen ((Gal K : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen K
  have hHo : IsOpen (H : Set AbsGaloisRat) := by
    have e : (H : Set AbsGaloisRat) = Subtype.val '' (η.ker : Set (Gal K)) := by
      rw [hH, Subgroup.coe_map]; rfl
    rw [e]; exact hGo.isOpenMap_subtype_val _ hη
  have := Subgroup.quotient_finite_of_isOpen H hHo
  have hi : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨n, hn, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi (g : AbsGaloisRat)
  obtain ⟨y, hy, he⟩ := Subgroup.mem_map.1 hm
  refine ⟨n, hn, ?_⟩
  have : y = g ^ n := Subtype.ext (by simpa using he)
  rw [← map_pow, ← this]; exact hy

theorem norm_one_of_open (η : Gal K →* ℂˣ) (hη : IsOpen (η.ker : Set (Gal K))) (g : Gal K) :
    ‖((η g : ℂˣ) : ℂ)‖ = 1 := by
  obtain ⟨n, hn, h⟩ := pow_one_of_open η hη g
  have h2 : ‖((η g : ℂˣ) : ℂ)‖ ^ n = 1 := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, h]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h2

def toC (η : Gal K →* ℂˣ) (h : ∀ g, ‖((η g : ℂˣ) : ℂ)‖ = 1) : Gal K →* Circle where
  toFun g := ⟨((η g : ℂˣ) : ℂ), by simpa [Submonoid.unitSphere] using h g⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp only [map_mul, Units.val_mul]; rfl

theorem coe_toCircleChar (η : Gal K →* ℂˣ) (h : ∀ g, ‖((η g : ℂˣ) : ℂ)‖ = 1) (g : Gal K) :
    ((toC η h g : Circle) : ℂ) = η g := rfl

theorem continuous_toCircleChar (η : Gal K →* ℂˣ) (h : ∀ g, ‖((η g : ℂˣ) : ℂ)‖ = 1) (hη : IsOpen (η.ker : Set (Gal K))) :
    Continuous (toC η h) := by
  refine continuous_of_continuousAt_one (toC η h) ?_
  refine ContinuousAt.congr (f := fun _ => (1 : Circle)) continuousAt_const ?_
  filter_upwards [hη.mem_nhds (one_mem _)] with a ha
  refine (Circle.ext ?_).symm
  rw [coe_toCircleChar, MonoidHom.mem_ker.1 ha]; simp
end

section
variable {K : Type} [Field K] [NumberField K]

theorem zIh_uC_eq_of_isComplex (w : InfinitePlace K) (hw : w.IsComplex) (z : ℂˣ) :
    ArtinGaloisProofs.b1_b91.adeleUnitsToIdeleHom K (uC w hw z) = ((1, (ArtinGaloisProofs.b1_b91.adeleUnitsToIdeleHom K (uC w hw z)).1.2), 1) := by
  have h0 : ((uC w hw z : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K) = ((ArtinGaloisProofs.HeckeCharacterOfForm.uu _ z : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K) := rfl
  rw [ArtinGaloisProofs.HeckeCharacterOfForm.nonUnitalUnitsMap_val] at h0
  refine Prod.ext (Prod.ext (funext fun r => Units.ext ?_) rfl) (Units.ext ?_)
  · have hne : r.1 ≠ w := fun e => (InfinitePlace.not_isReal_iff_isComplex.2 hw) (e ▸ r.2)
    have h1 : RamanujanSelberg.evI r.1 ((uC w hw z : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K) = 1 := by
      rw [h0, map_add, map_one, add_eq_left]
      exact Pi.single_eq_of_ne hne _
    show (InfinitePlace.Completion.ringEquivRealOfIsReal r.2) (RamanujanSelberg.evI r.1 ((uC w hw z : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K)) = 1
    rw [h1, map_one]
  · show ((uC w hw z : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 = 1
    rw [h0]
    exact add_zero (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ K)

theorem zIh_units_map_eq_prin (u : Kˣ) :
    ArtinGaloisProofs.b1_b91.adeleUnitsToIdeleHom K (Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom u) = WeilDeligneTheory.principalIdele₄ K u := by
  refine Prod.ext (Prod.ext (funext fun r => Units.ext ?_) (funext fun r => Units.ext ?_)) (Units.ext rfl)
  · show InfinitePlace.Completion.extensionEmbeddingOfIsReal r.2 _ = InfinitePlace.embedding_of_isReal r.2 (u : K)
    exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe r.2 _
  · show InfinitePlace.Completion.extensionEmbedding r.1 _ = r.1.embedding (u : K)
    exact InfinitePlace.Completion.extensionEmbedding_coe _ _
end

theorem globHk : HeckeCharOfGaloisChar := by
  intro K _ _ η hη
  have hn := norm_one_of_open η hη
  have hχ : Continuous (toC η hn) := continuous_toCircleChar η hn hη
  obtain ⟨hc, hp, -, hloc⟩ := (WeilDeligneTheory.hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).spec K Circle (toC η hn) hχ
  have hinf := (WeilDeligneTheory.hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr K hχ).2
  refine ⟨(WeilDeligneTheory.hecke K (toC η hn)).comp (ArtinGaloisProofs.b1_b91.adeleUnitsToIdeleHom K), ⟨hc.comp (ArtinGaloisProofs.b1_b91.zIh_cont K), fun u => ?_⟩,
    fun w hw z => ?_, ?_⟩
  · show WeilDeligneTheory.hecke K (toC η hn) (ArtinGaloisProofs.b1_b91.adeleUnitsToIdeleHom K _) = 1
    rw [zIh_units_map_eq_prin]; exact hp u
  · show WeilDeligneTheory.hecke K (toC η hn) (ArtinGaloisProofs.b1_b91.adeleUnitsToIdeleHom K _) = 1
    rw [zIh_uC_eq_of_isComplex]; exact hinf _
  · intro v P hP ho w g hgw
    show ((WeilDeligneTheory.hecke K (toC η hn) (ArtinGaloisProofs.b1_b91.adeleUnitsToIdeleHom K (ArtinGaloisProofs.HeckeCharacterOfForm.uF v _)) : Circle) : ℂ) = _
    rw [ArtinGaloisProofs.b1_b91.adeleUnitsToIdeleHom_uF, hloc v P hP ho w g _ hgw (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele v _)]
    rfl
end ArtinGaloisProofs.F8k_fwd
