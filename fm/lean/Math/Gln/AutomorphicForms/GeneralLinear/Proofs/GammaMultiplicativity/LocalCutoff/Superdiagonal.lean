import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalCutoff.BlockDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.LogDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffVectorConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

open GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem dec (hb : St_bas) (hm : St_mat) {u : Pl k} {m : ℕ} (m0 : 0 < m) {t₀ : u.adicCompletion k} (t1 : ‖t₀‖ ≤ 1) {b η : GL (Fin (m + 1)) (u.adicCompletion k)} {h : GL (Fin m) (u.adicCompletion k)}
    (hU : Uni b) (hη : η ∈ PrincipalCongruenceSubgroup₉ u (m + 1) t₀) (e : up m.le_succ h = b * η) :
    ∃ b' η' : GL (Fin m) (u.adicCompletion k), Uni b' ∧ η' ∈ PrincipalCongruenceSubgroup₉ u m t₀ ∧ h = b' * η' ∧ ∃ x : u.adicCompletion k, ‖x‖ ≤ ‖t₀‖ ∧ sup 0 b = sup 0 b' + x := by
  obtain ⟨b', η', h1, h2, h3, h4, h5⟩ := dec_alg hm m0 hU e
  have o : ∀ i j : Fin m, (1 : Matrix (Fin m) (Fin m) (u.adicCompletion k)) i j = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (u.adicCompletion k)) i.castSucc j.castSucc := by
    intro i j; simp [Matrix.one_apply, Fin.ext_iff]
  refine ⟨b', η', h1, kl_of (hb k) t₀ _ ‖t₀‖ t1 le_rfl (fun i j => ?_) (fun i j => ?_), h2, -η.val ⟨m - 1, by omega⟩ (Fin.last m), ?_, by rw [h5]; ring⟩
  · rw [Matrix.sub_apply, h3, o, ← Matrix.sub_apply]; exact hη.2 _ _
  · rw [Matrix.sub_apply, h4, o, ← Matrix.sub_apply]; exact kl_inv (hb k) _ η hη _ _
  · rw [norm_neg]
    have := hη.2 ⟨m - 1, by omega⟩ (Fin.last m)
    rwa [Matrix.sub_apply, Matrix.one_apply_ne (by intro h1; have := Fin.ext_iff.1 h1; simp at this; omega), sub_zero] at this

theorem up_kl (hb : St_bas) (hm : St_mat) {u : Pl k} {m : ℕ} {t : u.adicCompletion k} (t1 : ‖t‖ ≤ 1) {κ : GL (Fin m) (u.adicCompletion k)} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ u m t) : up m.le_succ κ ∈ PrincipalCongruenceSubgroup₉ u (m + 1) t := by
  have key : ∀ X : GL (Fin m) (u.adicCompletion k), (∀ a b, ‖(X.val - 1) a b‖ ≤ ‖t‖) → ∀ a b, ‖((up m.le_succ X).val - 1) a b‖ ≤ ‖t‖ := by
    intro X hX a b
    rw [Matrix.sub_apply, up_val hm]
    split_ifs with h1 h2
    · have := hX ⟨a, h1.1⟩ ⟨b, h1.2⟩
      rw [Matrix.sub_apply] at this
      have e : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (u.adicCompletion k)) a b = (1 : Matrix (Fin m) (Fin m) (u.adicCompletion k)) ⟨a, h1.1⟩ ⟨b, h1.2⟩ := by
        simp [Matrix.one_apply, Fin.ext_iff]
      rw [e]; exact this
    · subst h2; simp
    · simp [Matrix.one_apply_ne h2]
  refine kl_of (hb k) t _ ‖t‖ t1 le_rfl (key κ hκ.2) ?_
  rw [← map_inv]; exact key _ (kl_inv (hb k) _ κ hκ)

theorem sup_one {R : Type} [CommRing R] (p n : ℕ) : sup p (1 : GL (Fin n) R) = 0 := by
  unfold sup
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · exact Matrix.one_apply_ne (by intro e; rw [e] at h; omega)
  · rfl

theorem exists_idele_supported_at (hc : St_cmp) (hm : St_mat) (u : Pl k) (τ : (u.adicCompletion k)ˣ) : ∃ M : (Ad k)ˣ, pinf M.val = 1 ∧ pv u M.val = τ.val ∧ ∀ w ≠ u, pv w M.val = 1 := by
  have J := (hc k 1).jF u (blockScalarDiagonal 1 τ)
  refine ⟨GeneralLinearGroup.det (finitePlaceEmbedding u (blockScalarDiagonal 1 τ) : G k 1), ?_, ?_, fun w hw => ?_⟩
  · have : (GeneralLinearGroup.det (glInfiniteComponent (finitePlaceEmbedding u (blockScalarDiagonal 1 τ) : G k 1))).val = pinf (GeneralLinearGroup.det (finitePlaceEmbedding u (blockScalarDiagonal 1 τ) : G k 1)).val := by
      simp only [GeneralLinearGroup.val_det_apply]; exact (RingHom.map_det _ _).symm
    rw [← this, J.1]; simp
  · have : (GeneralLinearGroup.det (gv u (finitePlaceEmbedding u (blockScalarDiagonal 1 τ) : G k 1))).val = pv u (GeneralLinearGroup.det (finitePlaceEmbedding u (blockScalarDiagonal 1 τ) : G k 1)).val := by
      simp only [GeneralLinearGroup.val_det_apply]; exact (RingHom.map_det _ _).symm
    rw [← this, J.2.1, GeneralLinearForms.Proofs₂.TorusLaurentExpansion.det_partialScalar₃ hm le_rfl, pow_one]
  · have : (GeneralLinearGroup.det (gv w (finitePlaceEmbedding u (blockScalarDiagonal 1 τ) : G k 1))).val = pv w (GeneralLinearGroup.det (finitePlaceEmbedding u (blockScalarDiagonal 1 τ) : G k 1)).val := by
      simp only [GeneralLinearGroup.val_det_apply]; exact (RingHom.map_det _ _).symm
    rw [← this, J.2.2 w hw]; simp

theorem mirabolic_of_components₂ (hb : St_bas) {p : ℕ} {g : G k n} (h1 : IsUnipotentFromRow p (glInfiniteComponent g)) (h2 : ∀ w, IsUnipotentFromRow p (gv w g)) : IsUnipotentFromRow p g := by
  intro a b ha hab
  refine (hb k).ext _ _ ?_ fun w => ?_
  · have := h1 a b ha hab
    rw [show pinf (g.val a b) = (glInfiniteComponent g).val a b from rfl, this]; split_ifs <;> simp
  · have := h2 w a b ha hab
    rw [show pv w (g.val a b) = (gv w g).val a b from rfl, this]; split_ifs <;> simp

theorem mirabolic_one {R : Type} [CommRing R] (p n : ℕ) : IsUnipotentFromRow p (1 : GL (Fin n) R) := fun a b _ _ => by simp [Matrix.one_apply]

theorem sup_on (hb : St_bas) (hm : St_mat) {u : Pl k} {y : G k n} (hy : IsTrivialOffPlaces {u} y) : sup 0 y = ev u (sup 0 (gv u y)) := by
  have M := fun (R' : Type) [CommRing R'] (f : Ad k →+* R') => (((hm (Ad k) n).map R' f).2.2.2 y).2.1 0
  have E := (hb k).ev u (sup 0 (gv u y))
  refine (hb k).ext _ _ ?_ fun w => ?_
  · rw [E.1, ← M _ pinf]; show sup 0 (glInfiniteComponent y) = 0; rw [hy.1, sup_one]
  · by_cases hw : w = u
    · subst hw; rw [E.2.1, ← M _ (pv w)]; rfl
    · rw [E.2.2 w hw, ← M _ (pv w)]; show sup 0 (gv w y) = 0
      rw [hy.2 w (by simpa using hw), sup_one]

end GeneralLinearForms.Proofs₂.CutoffVectorConstruction
