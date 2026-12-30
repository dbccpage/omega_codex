import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.QuadraticBaseChange
import Gln.AutomorphicForms.GeneralLinear.Proofs.CharacterExtension.LocalDeterminants

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.NormCharacterAtPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Rx GeneralLinearForms.JacquetShalikaBound
open GeneralLinearForms.Proofs₂.CharacterExtensionDeterminants (components_det_finitePlace_scalar)

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k']

def localIdele₂ (v : Pl k) (t : (v.adicCompletion k)ˣ) : (Ad k)ˣ := GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1)

def lu (X : Ext k k') (w : Pl k') (v : Pl k) (h : w.under (𝓞 k) = v) (t : (v.adicCompletion k)ˣ) : (w.adicCompletion k')ˣ :=
  Units.map (X.loc w v h).toMonoidHom t

theorem valuation_localLift_uniformizer (X : Ext k k') (w : Pl k') (v : Pl k) (h : w.under (𝓞 k) = v) (t : (v.adicCompletion k)ˣ)
    (hr : w.asIdeal.ramificationIdx (𝓞 k) = 1) (ht : Valued.v t.val = WithZero.exp (-(1 : ℤ))) :
    Valued.v (lu X w v h t).val = WithZero.exp (-(1 : ℤ)) := by
  show Valued.v (X.loc w v h t.val) = _
  rw [X.val, hr, pow_one, ht]

theorem pinf_idl_eq_one (C : AdelicGLComponentProperties k 1) (v : Pl k) (t : (v.adicCompletion k)ˣ) : pinf (localIdele₂ v t).val = 1 := (components_det_finitePlace_scalar C v t).1
theorem component_localIdele_self₂ (C : AdelicGLComponentProperties k 1) (v : Pl k) (t : (v.adicCompletion k)ˣ) : pv v (localIdele₂ v t).val = t.val := (components_det_finitePlace_scalar C v t).2.1
theorem pv_idl_eq_one_of_ne (C : AdelicGLComponentProperties k 1) (v : Pl k) (t : (v.adicCompletion k)ˣ) (w : Pl k) (h : w ≠ v) : pv w (localIdele₂ v t).val = 1 :=
  (components_det_finitePlace_scalar C v t).2.2 w h
theorem lu_val_eq_loc (X : Ext k k') (w : Pl k') (v : Pl k) (h : w.under (𝓞 k) = v) (t : (v.adicCompletion k)ˣ) :
    (lu X w v h t).val = X.loc w v h t.val := rfl

theorem key1 (B : AdeleComponentProperties k') (C : AdelicGLComponentProperties k 1) (C' : AdelicGLComponentProperties k' 1) (X : Ext k k') (v : Pl k) (w : Pl k')
    (hw : w.under (𝓞 k) = v) (hall : ∀ x : Pl k', x.under (𝓞 k) = v → x = w) (t : (v.adicCompletion k)ˣ) :
    X.ιu (localIdele₂ v t) = localIdele₂ w (lu X w v hw t) := by
  refine Units.ext (B.ext _ _ ?_ fun x => ?_)
  · show pinf (X.ι (localIdele₂ v t).val) = _
    rw [X.inf, pinf_idl_eq_one C, pinf_idl_eq_one C', map_one]
  · show pv x (X.ι (localIdele₂ v t).val) = _
    by_cases hx : x = w
    · subst hx
      rw [X.fin x v hw, component_localIdele_self₂ C, component_localIdele_self₂ C', lu_val_eq_loc]
    · have hv : x.under (𝓞 k) ≠ v := fun h => hx (hall x h)
      rw [X.fin x _ rfl, pv_idl_eq_one_of_ne C _ _ _ hv, pv_idl_eq_one_of_ne C' _ _ _ hx, map_one]

theorem key2 (B : AdeleComponentProperties k') (C : AdelicGLComponentProperties k 1) (C' : AdelicGLComponentProperties k' 1) (X : Ext k k') (v : Pl k) (w w' : Pl k') (hne : w ≠ w')
    (hw : w.under (𝓞 k) = v) (hw' : w'.under (𝓞 k) = v) (hall : ∀ x : Pl k', x.under (𝓞 k) = v → x = w ∨ x = w')
    (t : (v.adicCompletion k)ˣ) :
    X.ιu (localIdele₂ v t) = localIdele₂ w (lu X w v hw t) * localIdele₂ w' (lu X w' v hw' t) := by
  refine Units.ext (B.ext _ _ ?_ fun x => ?_)
  · show pinf (X.ι (localIdele₂ v t).val) = pinf ((localIdele₂ w (lu X w v hw t)).val * (localIdele₂ w' (lu X w' v hw' t)).val)
    rw [X.inf, map_mul, pinf_idl_eq_one C, pinf_idl_eq_one C', pinf_idl_eq_one C', map_one, mul_one]
  · show pv x (X.ι (localIdele₂ v t).val) = pv x ((localIdele₂ w (lu X w v hw t)).val * (localIdele₂ w' (lu X w' v hw' t)).val)
    rw [map_mul]
    by_cases hx : x = w
    · subst hx
      rw [X.fin x v hw, component_localIdele_self₂ C, component_localIdele_self₂ C', pv_idl_eq_one_of_ne C' _ _ _ hne, mul_one, lu_val_eq_loc]
    · by_cases hx' : x = w'
      · subst hx'
        rw [X.fin x v hw', component_localIdele_self₂ C, component_localIdele_self₂ C', pv_idl_eq_one_of_ne C' _ _ _ hx, one_mul, lu_val_eq_loc]
      · have hv : x.under (𝓞 k) ≠ v := fun h => (hall x h).elim hx hx'
        rw [X.fin x _ rfl, pv_idl_eq_one_of_ne C _ _ _ hv, pv_idl_eq_one_of_ne C' _ _ _ hx, pv_idl_eq_one_of_ne C' _ _ _ hx', map_one, mul_one]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.AdelesLocallyCompact → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.QuadraticExtensionDatumExists → RankinSelbergIntegrals.SatakeTheoryBasicProperties → RankinSelbergIntegrals.St_chi →
    RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → Rx.IdeleCharacterExtension₂ → Rx.CharacterCuspidalSystem → Rq.St_sig → QuadraticExtensionDataOffLargeSets → QuadraticBaseChangeHeckeCharacter := by
  intro _ _ hplumb hadl hbas hcmp hdat hapi hchi _ hextI hchF hsig hvq k k' _ _ _ _ _ h2 S l hc
  have ak := hadl k
  have ak' := hadl k'
  obtain ⟨χ, hχ, hχv, -⟩ := hchi k S l hc
  obtain ⟨X, -⟩ := hdat k k' h2
  obtain ⟨μ, hμ, hμχ⟩ := hextI k k' X χ hχ
  obtain ⟨S'', e, hS'', he⟩ := hchF k' μ hμ
  obtain ⟨κ, σ, T0, hq⟩ := hvq k k' h2
  refine ⟨S ∪ T0 ∪ S''.image (fun w => w.under (𝓞 k)), fun S₁ hS₁ S₁' hov => ?_⟩
  have Q := hq S₁ (fun x hx => hS₁ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))) S₁' hov
  have A := hapi k'
  have hsub : S'' ⊆ S₁' := fun w hw => (hov w).mpr (hS₁ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)))
  have c1 : satakeSystemTheory.Cusp S₁' (ch e) := A.mono _ _ _ hsub hS''
  have c2 : satakeSystemTheory.Cusp S₁' (ch fun w => e (Hk.gal σ w)) :=
    hsig k k' σ S₁' S₁' (ch e) (fun w hw h => hw ((hov w).mpr (Q.und w ▸ (hov _).mp h))) c1
  refine A.congr _ _ _ (fun w hw => ?_) (A.tw _ _ _ c1 c2)
  have hv1 : w.under (𝓞 k) ∉ S₁ := fun h => hw ((hov w).mpr h)
  have hvS : w.under (𝓞 k) ∉ S := fun h => hv1 (hS₁ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hσ1 : Hk.gal σ w ∉ S₁' := fun h => hv1 (Q.und w ▸ (hov _).mp h)
  obtain ⟨t, ht⟩ := (hplumb k 1 (w.under (𝓞 k))).1
  have h1 : χ (localIdele₂ _ t) = l (w.under (𝓞 k)) ^ (1 : ℤ) := hχv _ hvS t 1 ht
  have hE : ∀ x : Pl k', x ∉ S₁' → ∀ hx : x.under (𝓞 k) = w.under (𝓞 k), μ (localIdele₂ x (lu X.toExt x _ hx t)) = e x := fun x hx hxv => by
    have := he x (fun h => hx (hsub h)) (lu X.toExt x _ hxv t) 1 (valuation_localLift_uniformizer _ _ _ _ _ (Q.ram x hx) ht)
    rw [zpow_one] at this
    exact this
  rw [zpow_one, ← hμχ, MonoidHom.comp_apply] at h1
  show ({e w} : Multiset ℂ).map (· * e (Hk.gal σ w)) = {characterBaseChange k' l w}
  rw [Multiset.map_singleton]
  congr 1
  unfold characterBaseChange
  rcases Q.law _ hv1 with ⟨hκ, a, b, hab, hall, fa, fb⟩ | ⟨-, a, hall, fa⟩
  · have hne := Q.sp w hw hκ
    have hf : w.asIdeal.inertiaDeg (𝓞 k) = 1 := by
      rcases (hall w).mp rfl with h | h <;> rw [h] <;> assumption
    have hall' : ∀ x : Pl k', x.under (𝓞 k) = w.under (𝓞 k) → x = w ∨ x = Hk.gal σ w := fun x hx => by
      rcases (hall w).mp rfl with h | h <;> rcases (hall (Hk.gal σ w)).mp (Q.und w) with h' | h' <;>
        rcases (hall x).mp hx with h'' | h'' <;> simp_all
    rw [key2 (hbas k') (hcmp k 1) (hcmp k' 1) X.toExt _ w (Hk.gal σ w) hne.symm rfl (Q.und w) hall' t, map_mul,
      hE w hw rfl, hE _ hσ1 (Q.und w)] at h1
    rw [hf, pow_one, h1]
  · have hwa : w = a := (hall w).mp rfl
    have hσ : Hk.gal σ w = w := ((hall _).mp (Q.und w)).trans hwa.symm
    rw [key1 (hbas k') (hcmp k 1) (hcmp k' 1) X.toExt _ w rfl (fun x hx => ((hall x).mp hx).trans hwa.symm) t, hE w hw rfl] at h1
    rw [hσ, hwa, fa, ← hwa, h1, sq]

end GeneralLinearForms.Proofs₂.NormCharacterAtPlace
