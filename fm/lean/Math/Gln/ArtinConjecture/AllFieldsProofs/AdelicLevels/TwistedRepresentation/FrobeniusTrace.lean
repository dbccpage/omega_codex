import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.GaloisRepresentations
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.CentralCharacterUnits
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.TowerOfLevels
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter

noncomputable section
open ArtinSoluble ArtinSoluble.L NumberField Polynomial
namespace ArtinAllFieldsProofs.TwistedDualRep.Tr
variable {p : ℕ} [Fact p.Prime] {k : DworkFamily.St.Fld} [NumberField k] {ι : PadicAlgCl p ≃+* ℂ}

theorem trace_mul_unip {n : ℕ} {A U : Matrix (Fin n) (Fin n) ℂ} (hc : Commute A U) (hU : IsNilpotent (U - 1)) :
    (A * U).trace = A.trace := by
  have h : IsNilpotent (A * (U - 1)) := (hc.sub_right (Commute.one_right A)).isNilpotent_mul_left hU
  have := Matrix.isNilpotent_trace_of_isNilpotent h
  rw [mul_sub, mul_one, Matrix.trace_sub, isNilpotent_iff_eq_zero, sub_eq_zero] at this
  exact this

theorem aux {n : ℕ} {x : LocalCorrespondence.LF} {V R : LocalCorrespondence.WD x n} {X Y U : GL (Fin n) ℂ} (hXN : V.N * X.val = X.val * R.N)
    (hXρ : ∀ w, V.ρ w * X.val = X.val * R.ρ w) (hN : V.N = 0) (hU : IsNilpotent (U.val - 1)) {Φ : x.W}
    (hUc : Commute U.val (R.ρ Φ)) (s : PadicAlgCl p) {M : GL (Fin n) (PadicAlgCl p)}
    (e1 : M.val.map ι * Y.val = Y.val * (R.ρ Φ * U.val * IsNilpotent.exp (ι s • R.N))) (m : ℕ) :
    ι ((M ^ m).val.trace) = ((V.ρ Φ) ^ m).trace := by
  have n0 : R.N = 0 := X.mul_right_inj.1 (hXN.symm.trans (by rw [hN, zero_mul, mul_zero]))
  rw [n0, smul_zero, IsNilpotent.exp_zero, mul_one] at e1
  have q : M.val.map ι = Y.val * (R.ρ Φ * U.val) * Y⁻¹.val := (Units.eq_mul_inv_iff_mul_eq Y).2 e1
  have e2 : ι ((M ^ m).val.trace) = ((M.val.map ι) ^ m).trace := by
    rw [Units.val_pow_eq_pow_val, ← RingEquiv.coe_toRingHom, AddMonoidHom.map_trace, Matrix.map_pow]
  have eR : R.ρ Φ = X⁻¹.val * V.ρ Φ * X.val := by rw [mul_assoc, hXρ, ← mul_assoc, Units.inv_mul, one_mul]
  rw [e2, q, Units.conj_pow, Matrix.trace_units_conj, hUc.symm.mul_pow, trace_mul_unip (hUc.symm.pow_pow m m) ?_,
    eR, Units.conj_pow', Matrix.trace_units_conj']
  rw [← geom_sum_mul]
  exact (Commute.sum_left _ _ _ fun i _ => ((Commute.refl U.val).pow_left i).sub_right (Commute.one_right _)).isNilpotent_mul_left hU

set_option maxHeartbeats 800000 in
theorem core {f : RamanujanSelberg.Form k} {ρ : DworkFamily.St.Rep p f.n} (h : ArtinGalois.Aut.Belongs ι f ρ)
    {P : Ideal DworkFamily.St.Zb} (hP : P.IsMaximal) (W : Z.Weil k ⟨P, hP⟩ (WeilDeligneTheory.ptP k inferInstance P hP).v)
    (np : (p : 𝓞 k) ∉ (WeilDeligneTheory.ptP k inferInstance P hP).v.asIdeal) {a : Multiset ℂ}
    (hs : RamanujanSelberg.Sat (WeilDeligneTheory.ptP k inferInstance P hP).v f.φ a) :
    ∃ F, DworkFamily.St.IsFrob k P F ∧ ∀ N : ℤ, ι (((ρ F⁻¹) ^ N).val.trace) = (a.map (· ^ N)).sum := by
  classical
  obtain ⟨ar, ε, r, hL⟩ := RegularReciprocity.LocalGlobal₂.locSan.1.2.2.1
  obtain ⟨⟨V, par⟩, -, sat⟩ := (ArtinSoluble.X.Fr.TowLev.smo k f.n f.φ f.pos ⟨f.cusp, h.1⟩).1 ar ε r hL (WeilDeligneTheory.ptP k inferInstance P hP).v
  obtain ⟨unr, hroots⟩ := (sat V a par).1 ⟨f.φ, Submodule.subset_span ⟨h.1, f.cusp, Filter.Eventually.of_forall fun _ _ h => h⟩, f.cusp.ne, hs⟩
  obtain ⟨σ, loc, X, hXN, hXρ⟩ := par
  obtain ⟨Φ, t, U, Y, hΦ, -, -, -, hU, hUc, -, e⟩ := (h.2.2.2 ar ε r hL _ σ W.i loc W.isOver).1 np
  refine ⟨(W.θ Φ)⁻¹, Z.PadicHeckeCharacter.isFrob_iff.1 (W.frob Φ hΦ), fun N => ?_⟩
  rw [inv_inv]
  let A : (Matrix (Fin f.n) (Fin f.n) ℂ)ˣ := V.ρ.toHomUnits Φ
  let M : GL (Fin f.n) (PadicAlgCl p) := Units.map ι.symm.toRingHom.mapMatrix.toMonoidHom A
  have hMι : ∀ m : ℕ, ι ((M ^ m).val.trace) = ((V.ρ Φ) ^ m).trace := fun m => by
    rw [← map_pow, show ((Units.map ι.symm.toRingHom.mapMatrix.toMonoidHom) (A ^ m)).val =
      (A ^ m).val.map ι.symm.toRingHom from rfl]
    simp [Matrix.trace, A]
  have hcp : (V.ρ Φ).charpoly = (a.map fun z => Polynomial.X - C z).prod := by
    rw [← hroots Φ hΦ]
    exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _))
  have h0 : (0 : ℂ) ∉ a := fun m => by
    rw [← hroots Φ hΦ] at m
    have := (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).1 m
    rw [IsRoot, ← coeff_zero_eq_eval_zero] at this
    have d := Matrix.det_eq_sign_charpoly_coeff (V.ρ Φ)
    rw [this, mul_zero] at d
    exact ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero d
  have hM : M.val.charpoly = ((a.map fun z => Polynomial.X - C z).prod).map ι.symm.toRingHom := by
    rw [← hcp]; exact Matrix.charpoly_map _ _
  have hsum := (RegularReciprocity.basic.ms.2.2 p f.n ι M a h0).1.1 hM
  have key : (ρ (W.θ Φ)).val.charpoly = ((a.map fun z => Polynomial.X - C z).prod).map ι.symm.toRingHom := by
    refine (RegularReciprocity.basic.ms.2.2 p f.n ι (ρ (W.θ Φ)) a h0).1.2 fun m hm => ?_
    rw [← hsum m hm, hMι]
    refine aux (Y := Y) hXN hXρ unr.1 hU (hUc Φ) (t 1) ?_ m
    have e1 := e 1 1 (W.θ Φ) rfl (by simpa using W.img Φ)
    simpa [LocalCorrespondence.LF.nrm] using e1
  exact ((RegularReciprocity.basic.ms.2.2 p f.n ι (ρ (W.θ Φ)) a h0).2 key).2 N

end ArtinAllFieldsProofs.TwistedDualRep.Tr
