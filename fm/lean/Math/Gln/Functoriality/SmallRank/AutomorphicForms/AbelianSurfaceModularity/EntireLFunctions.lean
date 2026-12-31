import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.FieldTransport
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystem
section
open NumberField IsDedekindDomain Filter CharactersWithLocalConditions
open scoped Classical
noncomputable section
namespace AbelianSurfaceModularity.UnitarySumsOverRat
open AutomorphicRepresentationsGL
def s0 : ℚ ≃+* (⊥ : Fld) := (IntermediateField.botEquiv ℚ Qb).symm.toRingEquiv
theorem bind_univ {r : ℕ} {α : Type} (g : Fin r → α) (F : α → Multiset ℂ) :
    ((Finset.univ : Finset (Fin r)).val.map g).bind F = ∑ i, F (g i) := by
  simp only [Multiset.bind, Multiset.map_map, Multiset.join]
  rfl
theorem dn_tr : ∃ pl : RamanujanSelberg.Pl ℚ ≃ RamanujanSelberg.Pl (⊥ : Fld),
    (∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (s0.symm : (⊥ : Fld) →+* ℚ) x ∈ v.asIdeal) ∧
    ∀ S : RamanujanSelberg.RealIsobaricSum ℚ, S.Unitary → ∃ A : AutomorphicTensorProduct.Isob (⊥ : Fld), AutomorphicTensorProduct.Unit A ∧
      (∀ v a, S.HasIsobaricSatakeParameters v a → AutomorphicTensorProduct.SphI A (pl v) ∧ AutomorphicTensorProduct.satI A (pl v) = a) ∧
      ∀ τ l, S.HasIsobaricInfinitesimalCharacter τ l → BaseChangeAndInduction.isobaricInfinitesimalCharacter A (τ.comp (s0.symm : (⊥ : Fld) →+* ℚ)) = l := by
  obtain ⟨pl, hpl, hT⟩ := RamanujanSelberg.tr (⊥ : Fld) ℚ s0.symm
  refine ⟨pl, hpl, fun S hS => ?_⟩
  have key : ∀ f : RamanujanSelberg.Form ℚ, ∃ p : UC (⊥ : Fld), (∀ v a, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.sph p (pl v) ∧ RamanujanSelberg.sat p (pl v) = a) ∧
      ∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → RamanujanSelberg.inf p (τ.comp (s0.symm : (⊥ : Fld) →+* ℚ)) = l := fun f => by
    obtain ⟨π, -, h1, h2, -⟩ := RamanujanSelberg.dnF ℚ f
    obtain ⟨p, -, h3, h4⟩ := hT π
    exact ⟨p, fun v a ha => ⟨(h4 v).1.2 (h1 v a ha).1, ((h4 v).2.1 (h1 v a ha).1).trans (h1 v a ha).2⟩,
      fun τ l hl => (h3 τ).trans (h2 τ l hl)⟩
  choose P h1 h2 using key
  let g : Fin S.r → AutomorphicTensorProduct.CF (⊥ : Fld) := fun i => ⟨(P (S.f i)).1, (P (S.f i)).2.1⟩
  refine ⟨Finset.univ.val.map g, fun π hπ => ?_, fun v a ⟨b, hb, e⟩ => ⟨fun π hπ => ?_, ?_⟩, fun τ l ⟨b, hb, e⟩ => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
    exact (P (S.f i)).2.2
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
    exact (h1 _ v _ (hb i)).1
  · rw [AutomorphicTensorProduct.satI, bind_univ, e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hS i, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id']
    exact (h1 _ v _ (hb i)).2
  · rw [BaseChangeAndInduction.isobaricInfinitesimalCharacter, bind_univ, e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hS i, Complex.ofReal_zero, add_zero, Multiset.map_id']
    exact h2 _ τ _ (hb i)
theorem placeEquiv_left_inv {pl : RamanujanSelberg.Pl ℚ ≃ RamanujanSelberg.Pl (⊥ : Fld)} {pl' : RamanujanSelberg.Pl (⊥ : Fld) ≃ RamanujanSelberg.Pl ℚ}
    (hpl : ∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (s0.symm : (⊥ : Fld) →+* ℚ) x ∈ v.asIdeal)
    (hpl' : ∀ v x, x ∈ (pl' v).asIdeal ↔ RingOfIntegers.mapRingHom (s0 : ℚ →+* (⊥ : Fld)) x ∈ v.asIdeal) (v) :
    pl' (pl v) = v := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  rw [hpl', hpl]
  have : RingOfIntegers.mapRingHom (s0.symm : (⊥ : Fld) →+* ℚ) (RingOfIntegers.mapRingHom (s0 : ℚ →+* (⊥ : Fld)) x) = x :=
    RingOfIntegers.ext (by simp)
  rw [this]
theorem glue : AbelianSurfaceModularity.T.IsobaricSumGluing := by
  intro T s t S₀ hU hI hA hT
  obtain ⟨pl, hpl, D⟩ := dn_tr
  obtain ⟨A, uA, sA, iA⟩ := D S₀ hU
  obtain ⟨pl', hpl', S, su, ss, si⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.trans s0 A uA
  have hp := placeEquiv_left_inv hpl hpl'
  have ex : ∀ v ∉ T, AutomorphicTensorProduct.SphI A (pl v) ∧ AutomorphicTensorProduct.satI A (pl v) = s v := fun v hv => by
    obtain ⟨S', u', a', b'⟩ := hT v hv
    obtain ⟨B, uB, sB, -⟩ := D S' u'
    have e : B = A := BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ _ B A uB uA (by
      have h := pl.symm.injective.tendsto_cofinite.eventually (hA.and a')
      filter_upwards [h] with u hu
      have e1 := (sA _ _ hu.1).2
      have e2 := (sB _ _ hu.2).2
      rw [Equiv.apply_symm_apply] at e1 e2
      rw [e1, e2])
    subst e
    exact sB v _ b'
  have : Infinite (RamanujanSelberg.Pl ℚ) := CyclicBaseChange.TemperedSystemBasics.infinite_finitePlaces₂
  obtain ⟨v0, h0⟩ := hA.exists
  refine ⟨S, su, ?_, fun τ => ?_, fun v hv => ?_⟩
  · have h1 := EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.rank_of_sat (ss _ (sA v0 _ h0).1)
    rw [(sA v0 _ h0).2] at h1
    exact h1.trans (EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.rank_of_sat h0).symm
  · have h1 := si (τ.comp (s0.symm : (⊥ : Fld) →+* ℚ))
    rw [iA τ t (hI τ), Subsingleton.elim ((τ.comp (s0.symm : (⊥ : Fld) →+* ℚ)).comp (s0 : ℚ →+* (⊥ : Fld))) τ] at h1
    exact h1
  · have h1 := ss _ (ex v hv).1
    rwa [(ex v hv).2, hp] at h1
theorem no_abs {k : Fld} [NumberField k] {A : AutomorphicTensorProduct.Isob k} (hi : ∀ φ, ∀ z ∈ BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ, z.re ≠ 0) :
    ∀ π ∈ A, ∀ t, ¬ RankinSelbergTheory.Du π.f (Hecke.one k).cusp t := by
  rintro ⟨⟨n, π⟩, hn⟩ hm t ⟨h, e⟩
  obtain rfl : n = 1 := h
  let φ : k →+* ℂ := (Classical.arbitrary (InfinitePlace k)).embedding
  have e1 := EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.inf_abs t φ
  rw [show (Hecke.one k).cusp.twAbs (t * Complex.I) = π.dual from e, UnitaryBaseChange.UClW.inf_dual LocalCoefficients.locInf] at e1
  obtain ⟨a, ha, ea⟩ := Multiset.map_eq_singleton.1 e1
  have m : a ∈ BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ := Multiset.mem_bind.2 ⟨_, hm, by show a ∈ π.inf φ; simp [ha]⟩
  have r : a.re = 0 := by have := congrArg Complex.re ea; simpa using this
  exact hi φ a m r
theorem q_eq {pl : RamanujanSelberg.Pl ℚ ≃ RamanujanSelberg.Pl (⊥ : Fld)}
    (hpl : ∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (s0.symm : (⊥ : Fld) →+* ℚ) x ∈ v.asIdeal) (v) :
    SymplecticTransfer.qv (pl v) = RamanujanSelberg.q v := by
  let e : 𝓞 (⊥ : Fld) ≃+* 𝓞 ℚ := RingOfIntegers.mapRingEquiv s0.symm
  have h : v.asIdeal = (pl v).asIdeal.map (e : 𝓞 (⊥ : Fld) →+* 𝓞 ℚ) := by
    have h' : (pl v).asIdeal = v.asIdeal.comap (e : 𝓞 (⊥ : Fld) →+* 𝓞 ℚ) := Ideal.ext (hpl v)
    rw [h']
    exact (Ideal.map_comap_of_surjective _ e.surjective _).symm
  have c := Nat.card_congr (Ideal.quotientEquiv _ _ e h).toEquiv
  show ((Ideal.absNorm (pl v).asIdeal : ℕ) : ℝ) = ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact_mod_cast c
theorem ent : AbelianSurfaceModularity.T.IsobaricLFunctionEntire := by
  intro T s t S hT hU hI hz hS
  obtain ⟨pl, hpl, D⟩ := dn_tr
  obtain ⟨A, uA, sA, iA⟩ := D S hU
  have ht : ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = t := fun φ => by
    have := iA (φ.comp (s0 : ℚ →+* (⊥ : Fld))) t (hI _)
    rwa [RingHom.comp_assoc, show ((s0 : ℚ →+* (⊥ : Fld))).comp (s0.symm : (⊥ : Fld) →+* ℚ) = RingHom.id _ by ext x; simp,
      RingHom.comp_id] at this
  have mem : ∀ u, u ∈ hT.toFinset.image pl ↔ pl.symm u ∈ T := fun u => by
    simp only [Finset.mem_image, Set.Finite.mem_toFinset]
    exact ⟨by rintro ⟨a, h, rfl⟩; simpa using h, fun h => ⟨_, h, by simp⟩⟩
  obtain ⟨L, dL, hL⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.partialLFunction_entire RankinSelbergTheory.Main.part BaseChangeAndInduction.Main.glob (⊥ : Fld) A (hT.toFinset.image pl) uA
    (no_abs fun φ z h => hz z (by rwa [ht] at h)) (fun u hu => by
      have := (sA _ _ (hS _ fun h => hu ((mem u).2 h))).1
      rwa [Equiv.apply_symm_apply] at this)
  refine ⟨L, dL, fun x hx => ?_⟩
  let e : {v // v ∉ T} ≃ {u // u ∉ hT.toFinset.image pl} := pl.subtypeEquiv fun v => not_congr (by simp [mem])
  convert e.hasProd_iff.2 (hL x hx) using 1
  funext v
  show _ = ((AutomorphicTensorProduct.satI A (pl v.1)).map fun α => 1 - α * (SymplecticTransfer.qv (pl v.1) : ℂ) ^ (1 / 2 - x)).prod⁻¹
  rw [(sA _ _ (hS v.1 v.2)).2, q_eq hpl]
end AbelianSurfaceModularity.UnitarySumsOverRat
end
end
section
namespace AbelianSurfaceModularity
theorem glue : T.IsobaricSumGluing := UnitarySumsOverRat.glue
theorem ent : T.IsobaricLFunctionEntire := UnitarySumsOverRat.ent
end AbelianSurfaceModularity
end
