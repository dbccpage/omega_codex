import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IsomorphismStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.ModelsAndCentres
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.GenusTwoExample

noncomputable section
namespace ProPGrothendieck.OpenImageReduction
open IntermediateField
theorem proPIsomorphismUniquelyGeometric_holds : ProPIsomorphismUniquelyGeometric := by
  intro p _ P K Ω Ω' E _ _ _ _ _ _ _ _ L _ L' _ C C' e _ _ _ _ i j p2 pP sp a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 ov
  obtain ⟨A, hA, uA⟩ := ModelsAndCentres.dn_mod a1 a3
  obtain ⟨B, hB, uB⟩ := ModelsAndCentres.dn_mod b1 b3
  have oi : IsOpen (i.range : Set E) := i.range_eq_top.2 a5 ▸ isOpen_univ
  have o1 : ∀ s t, j s = i t → ∀ x y : algebraicClosure K Ω, (y : Ω) = t x → (e.symm y : Ω') = s (e.symm x) := fun s t h x y u => by
    have := ov t s h.symm (e.symm x) (restrictToConstants L' s (e.symm x)) rfl
    rw [e.apply_symm_apply, ← u] at this
    exact congrArg Subtype.val (e.symm_apply_eq.2 (Subtype.ext this).symm)
  obtain ⟨f, ⟨θ, t1, t2, t3⟩, uf⟩ := hs_main p P K Ω Ω' E L L' C' A e i j p2 pP sp hA b1 b2 b3 b4 b5 b6 b7 a4 oi (fun V a b s c => a6.ge (uA P V a b s c)) ov
  obtain ⟨g, ⟨η, n1, n2, n3⟩, -⟩ := hs_main p P K Ω' Ω E L' L C B e.symm j i p2 pP sp hB a1 a2 a3 a4 a5 a6 a7 b4 (j.range_eq_top.2 b5 ▸ isOpen_univ)
    (fun V a b s c => b6.ge (uB P V a b s c)) o1
  let Θ := AlgEquiv.ofBijective θ ⟨θ.toRingHom.injective, .of_comp (ModelsAndCentres.dn_bij ((hs_tr L).symm.trans a2) (θ.comp η)).2⟩
  have k : f.comp g = .id K L := (hs_main p P K Ω Ω E L L C A .refl i i p2 pP sp hA a1 a2 a3 a4 a5 a6 a7 a4 oi (fun V a b s c => a6.ge (uA P V a b s c))
    fun s t h x y u => by
      obtain ⟨v, -, w⟩ := a6.le (i.eq_iff.1 h)
      exact u.trans (t.symm_apply_eq.1 ((DFunLike.congr_fun w _).symm.trans ((hs_mem _).1 v.2 _ (mem_algebraicClosure_iff.1 x.2)))).symm).unique
    ⟨θ.comp η, fun x => (congrArg θ (n1 x)).trans ((t1 _).trans (congrArg Subtype.val (e.apply_symm_apply x))), fun z => (congrArg θ (n2 z)).trans (t2 _), fun s t h => by
      let u : Ω' ≃ₐ[L'] Ω' := .ofRingEquiv (f := (Θ.toRingEquiv.trans s.toRingEquiv).trans Θ.symm.toRingEquiv) fun z =>
        Θ.symm_apply_eq.2 ((congrArg s (t2 z)).trans ((s.commutes (f z)).trans (t2 z).symm))
      exact (n3 u t fun x => Θ.eq_symm_apply.2 (h x)).trans (t3 s u fun x => Θ.apply_symm_apply _)⟩
    ⟨.id K Ω, fun _ => rfl, fun _ => rfl, fun s t h => congrArg i (AlgEquiv.ext h)⟩
  exact ⟨.ofBijective f ⟨f.toRingHom.injective, fun z => ⟨g z, DFunLike.congr_fun k z⟩⟩, ⟨Θ, t1, t2, t3⟩,
    fun f' ⟨θ', h⟩ => AlgEquiv.ext fun z => (DFunLike.congr_fun (uf f' ⟨θ', h⟩) z :)⟩
theorem proPIsomorphismUniquelyGeometric_and_example : ProPIsomorphismUniquelyGeometric ∧ ProSigmaSurfaceGroups.MemJ := ⟨proPIsomorphismUniquelyGeometric_holds, ProSigmaSurfaceGroups.puncturedGenusTwo_example⟩
end ProPGrothendieck.OpenImageReduction
