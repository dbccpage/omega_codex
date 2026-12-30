import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.EqualDeterminants
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.AugmentationDecomposition PadicSections.G.UnramifiedCoefficients PadicSections.G.Evaluation₅ PadicSections.G.EqualDeterminants
namespace PadicSections.G
theorem augmentation_smul {O A : Type} [CommRing O] (a : O) (u : MonoidAlgebra O A) :
    ((a • u).coeff.sum fun _ c => c) = a * u.coeff.sum fun _ c => c := by
  rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.mul_sum]; rfl
theorem groupRingUnits_implication_holds : PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius.GroupRingUnitsImplication := by
  intro hN hM g1 g3 g4 l _ O _ _ si h _ _ G _ _ _ _ _ De F hF R _ _ d ρ ⟨c, hc⟩ hρ
  let δ₀ : (∀ i, G i) →* Rˣ := Matrix.GeneralLinearGroup.det.comp ρ
  let δ := δ₀.rangeRestrict
  have hδ : ρ.ker ≤ δ.ker := fun g hg => Subtype.ext (by
    show Matrix.GeneralLinearGroup.det (ρ g) = 1
    rw [show ρ g = 1 from hg, map_one])
  have : Finite ((∀ i, G i) ⧸ ρ.ker) := Subgroup.quotient_finite_of_isOpen _ hρ
  have : Finite δ₀.range := Finite.of_surjective (QuotientGroup.lift _ δ hδ) fun a => by
    obtain ⟨g, rfl⟩ := δ₀.rangeRestrict_surjective a; exact ⟨g, rfl⟩
  let k := O ⧸ Ideal.span {(l : O)}
  have : Nontrivial k := Ideal.Quotient.nontrivial_iff.2 h.2.2.2.1.ne_top
  have hk : (l : k) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(l : O)})), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let S := MonoidAlgebra k δ₀.range
  let σ : δ₀.range →* Sˣ := (MonoidAlgebra.of k δ₀.range).toHomUnits
  let ρ' : (∀ i, G i) →* (Matrix (Fin d) (Fin d) R × S)ˣ :=
    (((Units.coeHom _).comp ρ).prod ((Units.coeHom _).comp (σ.comp δ))).toHomUnits
  obtain ⟨N, hN', H⟩ := main hN hM g1 g3 g4 h hF (c + 1) (fun x => Prod.ext
      (by rw [Prod.smul_fst, ← Nat.cast_smul_eq_nsmul R]; simp [pow_succ, hc])
      (by rw [Prod.smul_snd, ← Nat.cast_smul_eq_nsmul k]; simp [hk])) ρ'
    (Subgroup.isOpen_mono (fun g hg => Units.ext (Prod.ext (congrArg Units.val hg) (by
      show (σ (δ g)).1 = 1
      rw [show δ g = 1 from hδ hg, map_one, Units.val_one]))) hρ)
  have hle : N.toSubgroup ≤ ρ.ker := fun g hg => Units.ext (congrArg (fun z : (Matrix (Fin d) (Fin d) R × S)ˣ => z.1.1) (hN' hg))
  refine ⟨N, hle, fun u u' su ⟨a, ha⟩ hdet => ?_⟩
  have e1 : MonoidAlgebra.mapDomainAlgHom O O δ u = MonoidAlgebra.mapDomainAlgHom O O δ u' := by
    rw [← sub_eq_zero]
    refine sep (inj h) _ fun χ => ?_
    let f := IsScalarTower.toAlgHom O (PadicAlgCl l) (Matrix (Fin 1) (Fin 1) (PadicAlgCl l))
    have := hdet 1 ((Units.map (f : _ →* _)).comp (χ.comp δ)) fun g hg => by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply, show δ g = 1 from hδ (hle hg), map_one, map_one]
    rw [ev_eq, ev_eq, ← algHom_monoidAlgebraLiftUnits (m := χ.comp δ) f (fun _ => rfl), ← algHom_monoidAlgebraLiftUnits (m := χ.comp δ) f (fun _ => rfl)] at this
    rw [map_sub, monoidAlgebraLiftUnits_mapDomain, monoidAlgebraLiftUnits_mapDomain, sub_eq_zero]
    simpa [f, Matrix.algebraMap_matrix_apply] using this
  have ha' : a.1 = u'.coeff.sum fun _ c => c := by
    rw [ha, ← aug_dom δ u, ← aug_dom δ u']
    exact congrArg (fun v : MonoidAlgebra O δ₀.range => v.coeff.sum fun _ c => c) e1
  obtain ⟨g, hu, hg⟩ := H ((a⁻¹).1 • u) ((a⁻¹).1 • u')
    (fun g hg => su g (by simp only [Finset.mem_union]; exact Or.inl (Finsupp.support_smul hg)))
    (fun g hg => su g (by simp only [Finset.mem_union]; exact Or.inr (Finsupp.support_smul hg)))
    (by rw [augmentation_smul, ← ha, Units.inv_mul]) (by rw [augmentation_smul, ← ha', Units.inv_mul])
    (fun d' τ hτ => by
      have := hdet d' τ hτ
      rw [ev_eq, ev_eq] at *
      rw [map_smul, map_smul, Matrix.det_smul_of_tower, Matrix.det_smul_of_tower, this])
    (R × S) (Matrix.detMonoidHom.prodMap (MonoidHom.id S))
  have p1 : ∀ v, (monoidAlgebraLiftUnits O ρ' v).1 = monoidAlgebraLiftUnits O ρ v := fun v => algHom_monoidAlgebraLiftUnits (m := ρ') (m' := ρ) (AlgHom.fst O (Matrix (Fin d) (Fin d) R) S) (fun _ => rfl) v
  have p2 : ∀ v, (monoidAlgebraLiftUnits O ρ' v).2 = monoidAlgebraLiftUnits O (σ.comp δ) v := fun v => algHom_monoidAlgebraLiftUnits (m := ρ') (m' := σ.comp δ) (AlgHom.snd O (Matrix (Fin d) (Fin d) R) S) (fun _ => rfl) v
  have h1 : (monoidAlgebraLiftUnits O ρ' _).1.det = (monoidAlgebraLiftUnits O ρ' _).1.det * (δ₀ g).1 := congrArg Prod.fst hg
  have h2 : (monoidAlgebraLiftUnits O ρ' _).2 = (monoidAlgebraLiftUnits O ρ' _).2 * (σ (δ g)).1 := congrArg Prod.snd hg
  have h3 : (monoidAlgebraLiftUnits O ρ' ((a⁻¹).1 • u)).2 = (monoidAlgebraLiftUnits O ρ' ((a⁻¹).1 • u')).2 := by
    rw [p2, p2, map_smul, map_smul, ← monoidAlgebraLiftUnits_mapDomain, ← monoidAlgebraLiftUnits_mapDomain, e1]
  have h4 : (σ (δ g)).1 = 1 := (hu.map (MonoidHom.snd _ S)).mul_left_cancel (h2.symm.trans (h3.trans (mul_one _).symm))
  have h5 : δ g = 1 := MonoidAlgebra.of_injective (R := k) (h4.trans (map_one _).symm)
  have h6 : δ₀ g = 1 := congrArg Subtype.val h5
  rw [h6, Units.val_one, mul_one, p1, p1, map_smul, map_smul] at h1
  have h7 : ∀ X : Matrix (Fin d) (Fin d) R, X = a.1 • (a⁻¹).1 • X := fun X => by rw [smul_smul, Units.mul_inv, one_smul]
  rw [ev_eq, ev_eq, h7 (monoidAlgebraLiftUnits O ρ u), h7 (monoidAlgebraLiftUnits O ρ u'), Matrix.det_smul_of_tower, Matrix.det_smul_of_tower a.1, h1]
end PadicSections.G
