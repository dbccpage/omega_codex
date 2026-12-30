import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FinitePlaceLemmas

open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.DualFactorisationAtPlaces

section mat
variable {R : Type} [CommRing R] {n : ℕ}

theorem transposeInv_mul_eq (g h : GL (Fin n) R) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := by
  apply Units.ext
  show ((g * h)⁻¹).valᵀ = (g⁻¹).valᵀ * (h⁻¹).valᵀ
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

theorem th_mul (g x : GL (Fin n) R) : th (g * x) = th g * transposeInverse₃ x := by
  unfold th; rw [transposeInv_mul_eq]; group

theorem transposeInv_one_eq : transposeInverse₃ (1 : GL (Fin n) R) = 1 := by
  apply Units.ext
  show ((1 : GL (Fin n) R)⁻¹).valᵀ = 1
  simp

theorem map_transposeInv_eq {R' : Type} [CommRing R'] (f : R →+* R') (g : GL (Fin n) R) : GeneralLinearGroup.map f (transposeInverse₃ g) = transposeInverse₃ (GeneralLinearGroup.map f g) := by
  apply Units.ext
  show (f.mapMatrix (g⁻¹).valᵀ) = ((GeneralLinearGroup.map f g)⁻¹).valᵀ
  rw [← map_inv]
  ext a b
  rfl

theorem map_longWeyl {R' : Type} [CommRing R'] (f : R →+* R') : GeneralLinearGroup.map f (wl n : GL (Fin n) R) = wl n := by
  apply Units.ext
  ext a b
  show f ((1 : Matrix (Fin n) (Fin n) R) (Fin.revPerm a) b) = (1 : Matrix (Fin n) (Fin n) R') (Fin.revPerm a) b
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem map_th (hmat : ReductionTheory.St_mat) {R' : Type} [CommRing R'] (f : R →+* R') (g : GL (Fin n) R) : GeneralLinearGroup.map f (th g) = th (GeneralLinearGroup.map f g) := by
  unfold th
  rw [map_mul, map_mul, map_transposeInv_eq, map_longWeyl, ((hmat R n).map R' f).2.2.1]
  congr 3
  funext i
  simp
end mat

theorem main : AdelicAnalysis.St_cmp → AdelicAnalysis.St_bas → ReductionTheory.St_mat → WhittakerOfDualFunction → DualWhittakerFactorisation := by
  intro hcmp _ hmat hdco k _ _ _ n c P Φ W κ hc hi hFP
  have hC := hcmp k n
  have hW : ∀ g, co c 0 (Φ ∘ transposeInverse₃) g = co c 0 Φ (th g) := by
    intro g
    rw [(hdco k n c Φ hc hi g).1, (hdco k n c Φ hc hi _).2]
    unfold th; rw [mul_assoc]
  have hj : ∀ (u : Pl k) (x : GL (Fin n) (u.adicCompletion k)), transposeInverse₃ (finitePlaceEmbedding u x : G k n) = finitePlaceEmbedding u (transposeInverse₃ x) := by
    intro u x
    apply hC.ext
    · show GeneralLinearGroup.map pinf _ = _
      rw [map_transposeInv_eq]
      show transposeInverse₃ (glInfiniteComponent (finitePlaceEmbedding u x)) = glInfiniteComponent _
      rw [(hC.jF u x).1, (hC.jF u _).1, transposeInv_one_eq]
    · intro w
      show GeneralLinearGroup.map (pv w) _ = _
      rw [map_transposeInv_eq]
      show transposeInverse₃ (gv w (finitePlaceEmbedding u x)) = gv w _
      by_cases hw : w = u
      · subst hw; rw [(hC.jF w x).2.1, (hC.jF w _).2.1]
      · rw [(hC.jF u x).2.2 w hw, (hC.jF u _).2.2 w hw, transposeInv_one_eq]
  refine ⟨fun h => ?_, fun u hu x h => ?_⟩
  · rw [hW, hFP.1]
    congr 1
    refine Finset.prod_congr rfl fun u _ => ?_
    show W u (gv u (th h)) = W u (th (gv u h))
    congr 1
    exact map_th hmat (pv u) h
  · show κ (th (h * finitePlaceEmbedding u x)) = κ (th h)
    rw [th_mul, hj, hFP.2 u hu]

end GeneralLinearForms.Proofs₂.DualFactorisationAtPlaces
