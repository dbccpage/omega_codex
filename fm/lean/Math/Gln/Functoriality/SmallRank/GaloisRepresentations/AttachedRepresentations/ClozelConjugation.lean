import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.FixedFieldOfComplex
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.AdditiveCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.FormalProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.LocalConsequences
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace kc
variable {K : Fld} [NumberField K] {n : ℕ}

theorem esymm_smul (c : ℂ) (s : Multiset ℂ) (j : ℕ) :
    (s.map (c * ·)).esymm j = c ^ j * s.esymm j := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, Function.comp_def]
  rw [← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun t ht => ?_)
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id',
    (Multiset.mem_powersetCard.1 ht).2]

theorem esymm_ring (σ : ℂ ≃+* ℂ) (s : Multiset ℂ) (j : ℕ) :
    (s.map σ).esymm j = σ (s.esymm j) := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, Function.comp_def]
  rw [map_multiset_sum, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun t _ => (map_multiset_prod σ t).symm)

theorem eq_of_esymm {s t : Multiset ℂ} (hc : s.card = t.card) (h : ∀ j, s.esymm j = t.esymm j) : s = t := by
  have e : (s.map fun a => X - C a).prod = (t.map fun a => X - C a).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hc]
    simp only [h]
  simpa using congrArg Polynomial.roots e

end kc
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace kc
variable {K : Fld} [NumberField K] {n : ℕ}

theorem sat_conj {v : AutomorphicTensorProduct.Pl K} (σ : ℂ ≃+* ℂ) (π π' : Cusp K (Fin n)) (ho : Odd n)
    (c : DefiniteUnitaryGroup.IsConjugateRep σ (π.loc v) (π'.loc v)) (h : (π.loc v).Sph) :
    (π'.loc v).Sph ∧ AutomorphicTensorProduct.sat (π'.loc v) = (AutomorphicTensorProduct.sat (π.loc v)).map σ := by
  obtain ⟨e, e1, e2⟩ := id c
  have h' : (π'.loc v).Sph := by
    obtain ⟨y, y0, hy⟩ := h
    exact ⟨e y, fun z => y0 (e.injective (z.trans (map_zero e).symm)), fun k hk => by rw [← e2, hy k hk]⟩
  obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v) h
  obtain ⟨β, hβ⟩ := RankinSelbergTheory.hecke_ex (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π' v) h'
  refine ⟨h', ?_⟩
  rw [AutomorphicTensorProduct.sat_of_hecke hα, AutomorphicTensorProduct.sat_of_hecke hβ]
  refine eq_of_esymm (by simp) fun j => ?_
  rw [esymm_ring]
  exact UnitaryBaseChange.ClozelConjugateForm.hec K v n _ _ α β σ ho c hα hβ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v).1 (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π' v).1 j

theorem hp_conj (σ : ℂ ≃+* ℂ) (π π' : Cusp K (Fin n)) {P : Ideal Zb} (hP : P.IsMaximal) (e : ℕ)
    (h : AutomorphicTensorProduct.sat (π'.loc (pt K P hP).v) = (AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)).map σ) :
    hp π' (e : ℤ) P hP = (hp π (e : ℤ) P hP).map σ.toRingHom := by
  simp only [hp, h, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp

theorem hp_mem (M : Subfield ℂ) (π : Cusp K (Fin n)) {P : Ideal Zb} (hP : P.IsMaximal) (e : ℕ)
    (h : ∀ j, (AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)).esymm j ∈ M) (i : ℕ) : (hp π (e : ℤ) P hP).coeff i ∈ M := by
  set s := AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) with hs
  have e1 : hp π (e : ℤ) P hP = ((s.map (((GaloisComparison.qq K P : ℂ) ^ (e : ℤ)) * ·)).map fun a => X - C a).prod := by
    simp only [hp, Multiset.map_map, Function.comp_def, hs]
  rw [e1]
  by_cases k : i ≤ (s.map (((GaloisComparison.qq K P : ℂ) ^ (e : ℤ)) * ·)).card
  · rw [Multiset.prod_X_sub_C_coeff _ k, esymm_smul]
    refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (mul_mem (pow_mem ?_ _) (h _))
    rw [zpow_natCast]
    exact pow_mem (natCast_mem M _) _
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
    exact zero_mem _

end kc

theorem cLZ (hC : UnitaryBaseChange.ClozelU) : ClozelAlgebraicConjugates := by
  intro n K _ π P₁ rg spl sc
  obtain ⟨_, u⟩ := fd_cm K rg.fd
  obtain ⟨un, _, cs⟩ := rg.conjSelfDual₂
  obtain ⟨a, ha⟩ := rg.ra
  obtain ⟨hP₁, cu⟩ := sc
  have spv : ∀ v : AutomorphicTensorProduct.Pl K, AutomorphyLiftingStatement.conjPlace K v = v → (π.loc v).Sph := fun v hv => by
    have e := ka.place_point_of_place v
    rcases rg.gd _ (WeilDeligneTheory.ptV K v).max with h | ⟨_, h⟩
    · have := (ke.spl_iff K _ (WeilDeligneTheory.ptV K v).max).1 h
      rw [e] at this
      exact absurd ((UnitaryLift.tUnrE K).2 v |>.trans hv) this
    · rwa [e] at h
  obtain ⟨h1, M, fM, hM⟩ := hC K n π a ((UnitaryLift.tUnrE K).1 u) rg.odd rg.one un cs ha
    ⟨(pt K P₁ hP₁).v, by
      have : AutomorphicTensorProduct.cv _ ≠ _ := (ke.spl_iff K _ hP₁).1 spl
      exact fun h => this (((UnitaryLift.tUnrE K).2 _).trans h),
      ⟨by have := rg.one; omega, BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _, LocalHarmonicAnalysis.LinkedSegments.Cu.sc cu⟩⟩ spv
  refine ⟨fun σ => ?_, M.toIntermediateField fun x => SubfieldClass.ratCast_mem M x, ?_, ?_⟩
  · obtain ⟨π', un', cs', w', c1, c2⟩ := h1 σ
    refine ⟨π', ⟨un', inferInstance, cs'⟩, ?_, fun φ => ?_⟩
    · have key : ∀ v : AutomorphicTensorProduct.Pl K, ((π'.loc v).Sph ↔ (π.loc v).Sph) ∧
          ((π.loc v).Sph → AutomorphicTensorProduct.sat (π'.loc v) = (AutomorphicTensorProduct.sat (π.loc v)).map σ) := by
        intro v
        by_cases hs : AutomorphyLiftingStatement.conjPlace K v = v
        · have s := spv _ hs
          obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _) s
          have hβ := c2 _ hs α hα
          refine ⟨iff_of_true hβ.1 s, fun _ => ?_⟩
          rw [AutomorphicTensorProduct.sat_of_hecke hα, AutomorphicTensorProduct.sat_of_hecke hβ, Multiset.map_map]
        · have c := c1 _ hs
          refine ⟨⟨fun h => ?_, fun h => (kc.sat_conj σ π π' rg.odd c h).1⟩, fun h => (kc.sat_conj σ π π' rg.odd c h).2⟩
          obtain ⟨e, e1, e2⟩ := c
          obtain ⟨y, y0, hy⟩ := h
          refine ⟨e.symm y, fun z => y0 (by simpa using congrArg e z), fun k hk => e.injective ?_⟩
          rw [e2, e.apply_symm_apply, hy k hk]
      intro P hP
      refine ⟨⟨fun ⟨_, h⟩ => ⟨hP, (key _).1.2 h⟩, fun ⟨_, h⟩ => ⟨hP, (key _).1.1 h⟩⟩, fun ⟨_, h⟩ => ?_⟩
      exact kc.hp_conj σ π π' hP _ ((key _).2 h)
    · have e1 := (w' φ).2
      have e2 := (ha (σ.symm.toRingHom.comp φ)).2
      rw [e1, e2]
  · exact Module.Finite.of_surjective (M := M) (AddMonoidHom.toRatLinearMap
      (AddMonoidHom.mk' (fun x : M => (⟨x.1, x.2⟩ : M.toIntermediateField fun x => SubfieldClass.ratCast_mem M x)) fun _ _ => rfl))
      fun y => ⟨⟨y.1, y.2⟩, rfl⟩
  · rintro P hP ⟨_, s⟩ i
    refine kc.hp_mem M π hP _ (fun j => ?_) i
    obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _) s
    rw [AutomorphicTensorProduct.sat_of_hecke hα]
    exact hM _ α hα j
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
open AutomorphicTensorProduct (Isob WBC und fd satI cf)

noncomputable section
namespace PolarisedDeformation
namespace b1

theorem wbc_of_wbc_trans {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k''] {h : k ≤ k'} {h' : k' ≤ k''}
    {A : Isob k} {A' : Isob k'} {A'' : Isob k''} (ha : WBC h A A') (hb : WBC (h.trans h') A A'') : WBC h' A' A'' := by
  filter_upwards [hb, BaseChangeAndInduction.eventually_placeUnder (h := h') ha] with w e1 e2
  rw [e1, e2, Multiset.map_map, BaseChangeAndInduction.placeUnder_trans₂ h h' w, BaseChangeAndInduction.fd_trans h h' w]
  congr 1; funext a; simp [pow_mul]

theorem fieldTower_sup_of_le {K K' F : Fld} (hK : Fd K) (hF : Fd F) (le1 : K ≤ F) (h' : FieldTower₃ K K') : FieldTower₃ F (F ⊔ K') := by
  induction h' with
  | refl =>
    rw [sup_eq_left.2 le1]
    exact Relation.ReflTransGen.refl
  | @tail Ki Kj t hs ih =>
    obtain ⟨d, fi, fj, hd, lij, ⟨ξ, hξ, hk, -, -, -⟩, ram⟩ := hs
    have lKi := (ke.fieldTower_isUnramifiedCMField_and_le t hK).2
    have fL : Fd (F ⊔ Ki) := (ke.fieldTower_isUnramifiedCMField_and_le ih hF).1
    have hGL : ∀ {x : G}, x ∈ Gal (F ⊔ Ki) → x ∈ Gal Ki := fun hx => Gal_anti le_sup_right hx
    have eL : F ⊔ Kj = F ⊔ Ki ⊔ Kj := by rw [sup_assoc, sup_eq_right.2 lij]
    rw [eL]
    by_cases triv : ∀ g ∈ Gal (F ⊔ Ki), ξ g = 1
    · have : Kj ≤ F ⊔ Ki := fun x hx => mem_of_fixed fun g hg =>
        mem_Gal.1 ((hk g (hGL hg)).1 (triv g hg)) x hx
      rw [sup_eq_left.2 this]
      exact ih
    · push Not at triv
      obtain ⟨g, hg, hne⟩ := triv
      haveI : Fact d.Prime := ⟨hd⟩
      have ha : Multiplicative.toAdd (ξ g) ≠ 0 := fun h => hne (toAdd_eq_zero.1 h)
      refine ih.tail ⟨d, fL, ke.fd_sup hK fL fj (lKi.trans le_sup_right) (lKi.trans lij), hd, le_sup_left,
        ⟨ξ, fun a ha b hb => hξ a (hGL ha) b (hGL hb), fun x hx => ?_,
          g ^ (Multiplicative.toAdd (ξ g))⁻¹.val, pow_mem hg _, ?_⟩, fun P hP => ?_⟩
      · rw [mem_Gal_sup]
        exact ⟨fun h => ⟨hx, (hk x (hGL hx)).1 h⟩, fun h => (hk x (hGL hx)).2 h.2⟩
      · rw [ke.hom_pow hξ (hGL hg), ← ofAdd_toAdd (ξ g), ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul,
          ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
      · exact (ram P hP).imp (fun hs => ke.spl_mono fi fL le_sup_right hs)
          (fun hI x hx => mem_Gal_sup.2 ⟨hx.2, hI ⟨hx.1, hGL hx.2⟩⟩)

end b1

theorem B.tw : B.Tw := by
  intro K K₁ F hK hF le t
  have t' := b1.fieldTower_sup_of_le hK hF le t
  rw [sup_comm] at t'
  refine ⟨t', (ke.fieldTower_isUnramifiedCMField_and_le t' hF).1, fun X hX _ _ hd g hg => ?_⟩
  obtain ⟨h, hh, e⟩ := hd g (Gal_anti le hg)
  refine ⟨h, mem_Gal_sup.2 ⟨hh, ?_⟩, e⟩
  have : h = g * (h⁻¹ * g)⁻¹ := by group
  rw [this]
  exact mul_mem hg (inv_mem (Gal_anti hX e))

theorem B.dn : B.Dn := by
  intro n K K₁ F _ _ _ π π₁ A le ⟨h, hn, w⟩ ei
  constructor
  · rintro ⟨c, ⟨h', hn', w'⟩, i⟩
    exact ⟨c, ⟨h.trans h', hn, BaseChangeAndInduction.weakBaseChange_trans₃ w w'⟩, fun φ => (i φ).trans (ei φ)⟩
  · rintro ⟨c, ⟨h', hn', w'⟩, i⟩
    exact ⟨c, ⟨le, hn, b1.wbc_of_wbc_trans (h := h) (h' := le) w w'⟩, fun φ => (i φ).trans (ei φ).symm⟩

end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
open AutomorphicTensorProduct (Isob WBC und fd satI cf)

noncomputable section
namespace PolarisedDeformation

theorem B.up (hBc : K.BaseChangeSupercuspidalSplit) (hUp : K.Up) : B.Up := by
  intro n K K₁ F F₁ _ _ _ _ π π₁ A P₁ fF le le₁ tw u u₁ ⟨h, hn, w⟩ ei ⟨c, ⟨h', _, w'⟩, i⟩ sc lo
  obtain ⟨A₁, uA, bc⟩ := hBc n F F₁ A P₁ hn fF tw c.1 sc lo
  have U := hUp n F F₁ A A₁ fF tw c.1 uA bc
  obtain ⟨h'', _, w''⟩ := id bc
  refine ⟨A₁, ⟨U.2.1 c, ⟨le₁, hn, ?_⟩, fun φ => ?_⟩, bc⟩
  · exact b1.wbc_of_wbc_trans (h := h) (h' := le₁) w (BaseChangeAndInduction.weakBaseChange_trans₃ w' w'')
  · rw [U.2.2.1 φ, i φ, ei φ]

theorem B.clz (hC : UnitaryBaseChange.ClozelU) : B.Clz := by
  intro n K _ π P₁ σ rg spl sc
  obtain ⟨_, u⟩ := fd_cm K rg.fd
  obtain ⟨un, _, cs⟩ := rg.conjSelfDual₂
  obtain ⟨a, ha⟩ := rg.ra
  obtain ⟨hP₁, cu⟩ := id sc
  have hn : 0 < n := by have := rg.one; omega
  have spv : ∀ v : AutomorphicTensorProduct.Pl K, AutomorphyLiftingStatement.conjPlace K v = v → (π.loc v).Sph := fun v hv => by
    have e := ka.place_point_of_place v
    rcases rg.gd _ (WeilDeligneTheory.ptV K v).max with h | ⟨_, h⟩
    · have := (ke.spl_iff K _ (WeilDeligneTheory.ptV K v).max).1 h
      rw [e] at this
      exact absurd ((UnitaryLift.tUnrE K).2 v |>.trans hv) this
    · rwa [e] at h
  have nsp : ∀ v : AutomorphicTensorProduct.Pl K, AutomorphicTensorProduct.cv v ≠ v → AutomorphyLiftingStatement.conjPlace K v ≠ v := fun v h e => h (((UnitaryLift.tUnrE K).2 v).trans e)
  obtain ⟨h1, -⟩ := hC K n π a ((UnitaryLift.tUnrE K).1 u) rg.odd rg.one un cs ha
    ⟨(pt K P₁ hP₁).v, nsp _ ((ke.spl_iff K _ hP₁).1 spl), ⟨hn, BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _, LocalHarmonicAnalysis.LinkedSegments.Cu.sc cu⟩⟩ spv
  obtain ⟨π', un', cs', w', c1, c2⟩ := h1 σ
  refine ⟨π', ⟨un', inferInstance, cs'⟩, ?_, fun φ => ?_, fun P sP ⟨hP, cuP⟩ => ?_⟩
  · have key : ∀ v : AutomorphicTensorProduct.Pl K, ((π'.loc v).Sph ↔ (π.loc v).Sph) ∧
        ((π.loc v).Sph → AutomorphicTensorProduct.sat (π'.loc v) = (AutomorphicTensorProduct.sat (π.loc v)).map σ) := by
      intro v
      by_cases hs : AutomorphyLiftingStatement.conjPlace K v = v
      · have s := spv _ hs
        obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _) s
        have hβ := c2 _ hs α hα
        refine ⟨iff_of_true hβ.1 s, fun _ => ?_⟩
        rw [AutomorphicTensorProduct.sat_of_hecke hα, AutomorphicTensorProduct.sat_of_hecke hβ, Multiset.map_map]
      · have c := c1 _ hs
        refine ⟨⟨fun h => ?_, fun h => (kc.sat_conj σ π π' rg.odd c h).1⟩, fun h => (kc.sat_conj σ π π' rg.odd c h).2⟩
        obtain ⟨e, e1, e2⟩ := c
        obtain ⟨y, y0, hy⟩ := h
        refine ⟨e.symm y, fun z => y0 (by simpa using congrArg e z), fun k hk => e.injective ?_⟩
        rw [e2, e.apply_symm_apply, hy k hk]
    intro P hP
    refine ⟨⟨fun ⟨_, h⟩ => ⟨hP, (key _).1.2 h⟩, fun ⟨_, h⟩ => ⟨hP, (key _).1.1 h⟩⟩, fun ⟨_, h⟩ => ?_⟩
    exact kc.hp_conj σ π π' hP _ ((key _).2 h)
  · have e1 := (w' φ).2
    have e2 := (ha (σ.symm.toRingHom.comp φ)).2
    rw [e1, e2]
  · have s' : AutomorphicRepresentationsGL.SC (π'.loc (pt K P hP).v) := UnitaryBaseChange.ClozelConjugateForm.sc_aut (c1 _ (nsp _ ((ke.spl_iff K _ hP).1 sP)))
      ⟨hn, BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _, LocalHarmonicAnalysis.LinkedSegments.Cu.sc cuP⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨hP, LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal inferInstance s'.2.1 s'.2.2⟩

end PolarisedDeformation
end
end
