import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CuspFormClasses
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.QuadraticSteps
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.b1_b91
open ArtinGalois.Aut ArtinGalois.Data CharactersWithLocalConditions

variable {E F : Fld} {e : ℕ}

theorem gal_conj (hc : CycExt e F E) {g h : G} (hg : g ∈ Gal F) (hh : h ∈ Gal E) : g * h * g⁻¹ ∈ Gal E :=
  mem_Gal.2 fun x hx => by
    show g (h (g⁻¹ x)) = x
    rw [mem_Gal.1 hh _ (hc.2.2.2.1 _ ((Gal F).inv_mem hg) x hx)]
    exact g.apply_symm_apply x

theorem relIndex_cyc [NumberField F] [NumberField E] (hc : CycExt e F E) : (Gal E).relIndex (Gal F) = e := by
  have h1 := IntermediateField.relfinrank_mul_finrank_top (F := ℚ) (A := F) (B := E) hc.1
  have h2 := hc.2.2.1
  have h3 : F.relfinrank E = (Gal E).relIndex (Gal F) := TotallyRealFunctoriality.QuadraticStepLifting.rf hc.1
  have h4 : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [← h3]
  exact mul_right_cancel₀ h4.ne' (((mul_comm _ _).trans ((IntermediateField.finrank_bot_mul_relfinrank hc.1).trans h2)))

theorem exists_char [NumberField F] [NumberField E] (he : e.Prime) (hc : CycExt e F E) :
    ∃ χ : Gal F →* Circle, (∀ g, χ g = 1 ↔ (g : G) ∈ Gal E) ∧ ∀ g, χ g ^ e = 1 := by
  let N := (Gal E).subgroupOf (Gal F)
  have hN : N.Normal := ⟨fun h hh g => gal_conj hc g.2 hh⟩
  have card : Nat.card (Gal F ⧸ N) = e := relIndex_cyc hc
  have : Fact e.Prime := ⟨he⟩
  have hcy : IsCyclic (Gal F ⧸ N) := isCyclic_of_prime_card card
  let i : Multiplicative (ZMod e) ≃* Gal F ⧸ N := card ▸ zmodCyclicMulEquiv hcy
  let c : Multiplicative (ZMod e) →* Circle := (ZMod.toCircle : AddChar (ZMod e) Circle).toMonoidHom
  refine ⟨(c.comp i.symm.toMonoidHom).comp (QuotientGroup.mk' N), fun g => ?_, fun g => ?_⟩
  · have inj : Function.Injective c := fun a b hab =>
      Multiplicative.toAdd.injective (ZMod.injective_toCircle hab)
    constructor
    · intro h
      have h1 : i.symm (QuotientGroup.mk' N g) = 1 := inj (h.trans (map_one c).symm)
      exact (QuotientGroup.eq_one_iff g).1 (i.symm.map_eq_one_iff.1 h1)
    · intro h
      show c (i.symm (QuotientGroup.mk' N g)) = 1
      rw [show QuotientGroup.mk' N g = 1 from (QuotientGroup.eq_one_iff g).2 h, map_one, map_one]
  · rw [← map_pow, MonoidHom.comp_apply, map_pow,
      show (QuotientGroup.mk' N g) ^ e = 1 from card ▸ pow_card_eq_one', map_one]

def zI {K : Type} [Field K] [NumberField K] (z : (RamanujanSelberg.Ad K)ˣ) : WeilDeligneTheory.IdeleGroup₄ K :=
  ((fun w => Units.map ((InfinitePlace.Completion.ringEquivRealOfIsReal w.2).toRingHom.comp (RamanujanSelberg.evI w.1)).toMonoidHom z,
    fun w => Units.map ((InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2).toRingHom.comp
      (RamanujanSelberg.evI w.1)).toMonoidHom z),
    Units.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)).toMonoidHom z)

def adeleUnitsToIdeleHom (K : Type) [Field K] [NumberField K] : (RamanujanSelberg.Ad K)ˣ →* WeilDeligneTheory.IdeleGroup₄ K :=
  MonoidHom.mk' zI fun a b => by
    unfold zI
    simp only [map_mul]
    rfl

theorem zIh_cont (K : Type) [Field K] [NumberField K] : Continuous (adeleUnitsToIdeleHom K) := by
  refine ((continuous_pi fun w => ?_).prodMk (continuous_pi fun w => ?_)).prodMk ?_
  · exact Continuous.units_map _ ((InfinitePlace.Completion.isometryEquivRealOfIsReal w.2).continuous.comp
      ((continuous_apply w.1).comp continuous_fst))
  · exact Continuous.units_map _ ((InfinitePlace.Completion.isometryEquivComplexOfIsComplex w.2).continuous.comp
      ((continuous_apply w.1).comp continuous_fst))
  · exact Continuous.units_map _ continuous_snd

theorem adeleUnitsToIdeleHom_uF {K : Type} [Field K] [NumberField K] (v : RamanujanSelberg.Pl K) (x : (v.adicCompletion K)ˣ) :
    adeleUnitsToIdeleHom K (ArtinGaloisProofs.HeckeCharacterOfForm.uF v x) = WeilDeligneTheory.F.atI v x := by
  have ha := WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele v x
  refine WeilDeligneTheory.F.idele_ext₃ ?_ fun w => ?_
  · rw [ha.1]
    have h1 : ((ArtinGaloisProofs.HeckeCharacterOfForm.uF v x : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 = 1 := by
      rw [ArtinGaloisProofs.HeckeCharacterOfForm.uF, RamanujanSelberg.finitePlaceEmbedding, ← ArtinGaloisProofs.HeckeCharacterOfForm.uu, ArtinGaloisProofs.HeckeCharacterOfForm.nonUnitalUnitsMap_val]
      exact add_zero _
    refine Prod.ext (funext fun r => Units.ext ?_) (funext fun r => Units.ext ?_) <;>
    · have h0 : RamanujanSelberg.evI r.1 ((ArtinGaloisProofs.HeckeCharacterOfForm.uF v x : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K) = 1 := by
        show ((ArtinGaloisProofs.HeckeCharacterOfForm.uF v x : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 r.1 = 1
        rw [h1]; rfl
      show _ = _
      simp [adeleUnitsToIdeleHom, zI, h0]
  · refine Units.ext ?_
    show ((ArtinGaloisProofs.HeckeCharacterOfForm.uF v x : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 w = _
    rw [ArtinGaloisProofs.HeckeCharacterOfForm.uF, RamanujanSelberg.finitePlaceEmbedding, ← ArtinGaloisProofs.HeckeCharacterOfForm.uu, ArtinGaloisProofs.HeckeCharacterOfForm.nonUnitalUnitsMap_val]
    show 1 + RestrictedProduct.single (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) v _ w = _
    by_cases h : w = v
    · subst h
      rw [ha.self, RestrictedProduct.single_eq_same]
      simp
    · rw [ha.ne h, RestrictedProduct.single_eq_of_ne' _ _ (Ne.symm h), add_zero]
      rfl

theorem exists_hecke [NumberField F] [NumberField E] (he : e.Prime) (hc : CycExt e F E) :
    ∃ (χ : Gal F →* Circle) (ψ : (RamanujanSelberg.Ad F)ˣ →* Circle), (∀ g, χ g = 1 ↔ (g : G) ∈ Gal E) ∧ (∀ g, χ g ^ e = 1) ∧
      ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ ψ ∧ ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F), P.IsMaximal → v.asIdeal = P.under (𝓞 F) →
        Ine P ⊓ Gal F ≤ Gal E → ∀ g (hg : IsFrob F P g), ∀ k : ℕ,
          RamanujanSelberg.Sat v (ArtinGaloisProofs.HeckeCharacterOfForm.toG (ψ ^ k)) {((χ ⟨g, hg.1⟩ : Circle) : ℂ) ^ k} := by
  obtain ⟨χ, hχ, hpow⟩ := exists_char he hc
  have ab : WeilDeligneTheory.AbG F E := by
    refine ⟨hc.1, inferInstance, fun a ha b hb => ?_⟩
    have := (hχ ⟨a * b * a⁻¹ * b⁻¹, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).mul_mem ha hb) ((Gal F).inv_mem ha))
      ((Gal F).inv_mem hb)⟩).1
    refine this ?_
    rw [show (⟨a * b * a⁻¹ * b⁻¹, _⟩ : Gal F) = ⟨a, ha⟩ * ⟨b, hb⟩ * (⟨a, ha⟩ : Gal F)⁻¹ * (⟨b, hb⟩ : Gal F)⁻¹ from rfl]
    simp only [map_mul, map_inv]
    rw [mul_comm (χ ⟨a, ha⟩) (χ ⟨b, hb⟩), mul_inv_cancel_right, mul_inv_cancel]
  obtain ⟨ω, ⟨hHk, hA⟩, -, -⟩ := ClassFieldsTheory.recip' F E ab Circle χ hχ
  have hω : Continuous ω := continuous_of_continuousAt_one ω (by
    refine ContinuousAt.congr (f := fun _ => (1 : Circle)) continuousAt_const ?_
    filter_upwards [hHk.1.mem_nhds (one_mem _)] with a ha
    exact (MonoidHom.mem_ker.1 ha).symm)
  refine ⟨χ, ω.comp (adeleUnitsToIdeleHom F), hχ, hpow, ⟨hω.comp (zIh_cont F), fun u => ?_⟩, fun P v hP hv hI g hg k => ?_⟩
  · refine Eq.trans (congrArg ω ?_) (hHk.2 u)
    refine Prod.ext (Prod.ext (funext fun r => Units.ext ?_) (funext fun r => Units.ext ?_)) (Units.ext rfl)
    · show InfinitePlace.Completion.extensionEmbeddingOfIsReal r.2 _ = InfinitePlace.embedding_of_isReal r.2 (u : F)
      exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe r.2 _
    · show InfinitePlace.Completion.extensionEmbedding r.1 _ = r.1.embedding (u : F)
      exact InfinitePlace.Completion.extensionEmbedding_coe _ _
  · have hval : ∀ a, (ω.comp (adeleUnitsToIdeleHom F) ^ k) (ArtinGaloisProofs.HeckeCharacterOfForm.uF v a) = (χ ⟨g, hg.1⟩ ^ WeilDeligneTheory.F.od a) ^ k := fun a => by
      show ω (adeleUnitsToIdeleHom F _) ^ k = _
      rw [adeleUnitsToIdeleHom_uF, hA v P hP hv.symm (fun h hh => (hχ h).2 (hI ⟨hh, h.2⟩)) ⟨g, hg.1⟩ hg a]
    have hK : ∀ t ∈ RamanujanSelberg.KO v 1, ∀ x, ArtinGaloisProofs.HeckeCharacterOfForm.toG (ω.comp (adeleUnitsToIdeleHom F) ^ k) (x * RamanujanSelberg.finitePlaceEmbedding v t) =
        ArtinGaloisProofs.HeckeCharacterOfForm.toG (ω.comp (adeleUnitsToIdeleHom F) ^ k) x := by
      rintro _ ⟨t, rfl⟩ x
      rw [ArtinGaloisProofs.HeckeCharacterOfForm.gl1 t, ArtinGaloisProofs.HeckeCharacterOfForm.map_diagonalUnit, ArtinGaloisProofs.HeckeCharacterOfForm.formOfCharacter_mul]
      have hu : WeilDeligneTheory.F.od (v := v) (Units.map ((v.adicCompletionIntegers F).subtype :
          v.adicCompletionIntegers F →* v.adicCompletion F) (Matrix.GeneralLinearGroup.det t)) = 0 := by
        set u := Matrix.GeneralLinearGroup.det t
        have a : Valued.v ((u : v.adicCompletionIntegers F) : v.adicCompletion F) ≤ 1 := (u : v.adicCompletionIntegers F).2
        have b : Valued.v (((u⁻¹ : _ˣ) : v.adicCompletionIntegers F) : v.adicCompletion F) ≤ 1 :=
          ((u⁻¹ : _ˣ) : v.adicCompletionIntegers F).2
        have ab : Valued.v ((u : v.adicCompletionIntegers F) : v.adicCompletion F) *
            Valued.v (((u⁻¹ : _ˣ) : v.adicCompletionIntegers F) : v.adicCompletion F) = 1 := by
          rw [← map_mul, ← Subring.coe_mul, u.mul_inv]; simp
        have h1 : Valued.v ((u : v.adicCompletionIntegers F) : v.adicCompletion F) = 1 :=
          le_antisymm a (ab.symm.le.trans (mul_le_of_le_one_right' b))
        simp [WeilDeligneTheory.F.od, h1]
      conv_lhs => arg 2; rw [ArtinGaloisProofs.HeckeCharacterOfForm.toG, ← ArtinGaloisProofs.HeckeCharacterOfForm.uF]; erw [hval, hu]
      simp
    refine ⟨rfl, hK, fun ϖ hϖ i hi x => ?_⟩
    interval_cases i
    · rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen v _ (fun t => by rw [ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_zero]; simp) _ hK, ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_zero]
      simp [Multiset.esymm, Multiset.powersetCard_zero_left]
    · rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen v _ (ArtinGaloisProofs.HeckeCharacterOfForm.scalarMatrix_mul_comm₆ _) _ hK, ArtinGaloisProofs.HeckeCharacterOfForm.formOfCharacter_mul]
      have e' : ArtinGaloisProofs.HeckeCharacterOfForm.toG (ω.comp (adeleUnitsToIdeleHom F) ^ k) (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 ϖ)) = ((χ ⟨g, hg.1⟩ : Circle) : ℂ) ^ k := by
        show (((ω.comp (adeleUnitsToIdeleHom F) ^ k) (ArtinGaloisProofs.HeckeCharacterOfForm.uF v ϖ) : Circle) : ℂ) = _
        have ho : WeilDeligneTheory.F.od ϖ = 1 := by
          unfold WeilDeligneTheory.F.od
          rw [show Valued.v (ϖ : v.adicCompletion F) = _ from hϖ, WithZero.log_exp, neg_neg]
        rw [hval, ho, zpow_one]
        exact Circle.coe_pow _ _
      rw [e']
      simp [Multiset.esymm, Multiset.powersetCard_one]
      ring

end ArtinGaloisProofs.b1_b91
