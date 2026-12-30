import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WhittakerProducts
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Shintani.AllPlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.MaximalCompact

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalFunctionProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.MirabolicFactorization

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem loc' {v : Pl k} (hq : 2 ≤ q v) (hsh : ShintaniFormula₂) (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n)
    (hp1 : ∀ x y : Ad k, psi (x + y) = psi x * psi y) (hp0 : psi (0 : Ad k) = 1)
    (W : G k n → ℂ) (c : k) (D : (Ad k)ˣ) (ϖ : (v.adicCompletion k)ˣ) (a : Multiset ℂ) (hD : IsDif D) (hϖ : Unif v ϖ)
    (ha : a.prod ≠ 0) (hS : Sat v W a)
    (hE : ∀ u g, Uni u → W (finitePlaceEmbedding v u * g) = psi (algebraMap k _ c * sup 0 (finitePlaceEmbedding v u : G k n)) * W g) (t : Fin n → (Ad k)ˣ) (g : G k n)
    (hB : ∀ i : Fin n, i.val + 1 < n → ‖pv v (algebraMap k _ c * (rt t i).val)‖ = ‖pv v D.val‖) (hg : gv v g ∈ KO v n) :
    Pieri a (fun l => W (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) * (√(q v) : ℂ) ^ twoRhoPairing l) := by
  obtain ⟨ι, hι, hj⟩ := exists_nonUnitalRingHom_jFin_eq_emb v n
  have hDv : pv v D.val ≠ 0 := (Units.map (pv v).toMonoidHom D).ne_zero
  obtain ⟨e, he1, he2⟩ := ex_e (fun i => Units.map (pv v).toMonoidHom (t i)) (pv v (algebraMap k _ c)) (pv v D.val) hDv
    (fun i hi => by
      have := hB i hi
      rw [map_mul] at this; rw [← unitsMap_root]; exact this)
  have hek := diagonalUnits_mem_maximalCompact hc v e he1
  let ψl : AddChar (v.adicCompletion k) ℂ :=
    { toFun := fun x => psi (D.val * ev v x)
      map_zero_eq_one' := by rw [← hι, map_zero, mul_zero, hp0]
      map_add_eq_mul' := fun x y => by rw [← hι, map_add, mul_add, hp1, hι, hι] }
  have hψ : ∀ x, ψl x = psi (D.val * ev v x) := fun _ => rfl
  have hP := hsh k v n ϖ ψl (fun y => W (dg t * g * finitePlaceEmbedding v ((gv v g)⁻¹ * dg e * y))) a hϖ ?_ ?_ hS.1 ha ?_ ?_ ?_
  · convert hP using 3 with l
    rw [key2 hc, map_mul, ← mul_assoc, hS.2.1 _ hg, mul_assoc (gv v g)⁻¹ (dg e), diagonalUnits_comm₂, ← mul_assoc, map_mul _ _ (dg e),
      ← mul_assoc, hS.2.1 _ hek]
  · intro x hx
    have := (hD.2.2 v 1).2 (by simp) x (((hb.nrm v x).1).2 hx)
    rwa [one_mul] at this
  · by_contra H
    push Not at H
    have h1 : ‖(ϖ.val)⁻¹‖ ≤ 1 := (hD.2.2 v (ϖ.val)⁻¹).1 fun x hx => by
      have := H x (((hb.nrm v x).1).1 hx)
      rwa [hψ, div_eq_inv_mul] at this
    have h2 : ‖ϖ.val‖ = q v ^ (-1 : ℤ) := ((hb.nrm v ϖ.val).2.1 1).1 hϖ
    rw [norm_inv, h2, _root_.zpow_neg_one, inv_inv] at h1
    linarith
  · intro u y hu
    rw [key1 hc, hE _ _ (conj_uni _ _ hu), hψ, hj, emb_sup, hι, ev_mul hb,
      conj_sup _ u _ _ he2, ← ev_mul hb]
  · intro x hx y
    rw [← mul_assoc, map_mul, ← mul_assoc, hS.2.1 x hx]
  · intro i hi y
    have h3 := hS.2.2 ϖ hϖ i hi (dg t * g * finitePlaceEmbedding v ((gv v g)⁻¹ * dg e * y))
    have h4 : ∀ h : GL (Fin n) (v.adicCompletion k), dg t * g * finitePlaceEmbedding v ((gv v g)⁻¹ * dg e * (y * h)) =
        dg t * g * finitePlaceEmbedding v ((gv v g)⁻¹ * dg e * y) * finitePlaceEmbedding v h := fun h => by
      rw [← mul_assoc, map_mul, ← mul_assoc]
    simp only [h4]
    exact h3

theorem ux (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h : Valued.v (π : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have ne : (π : v.adicCompletion k) ≠ 0 := fun e => by rw [e, map_zero] at h; exact WithZero.exp_ne_zero.symm h
  exact ⟨Units.mk0 _ ne, h⟩

theorem spherical_unipotent_equivariant (hc : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {a : Sys k} {sh : G k n → ℂ} (H : IsSphericalWhittakerOff 1 S a sh) {v : Pl k} (hv : v ∉ S)
    (u : GL (Fin n) (v.adicCompletion k)) (g : G k n) (hu : Uni u) :
    sh (finitePlaceEmbedding v u * g) = psi (algebraMap k _ (1 : k) * sup 0 (finitePlaceEmbedding v u : G k n)) * sh g := by
  obtain ⟨ι, hι, hj⟩ := exists_nonUnitalRingHom_jFin_eq_emb v n
  have := H.typ (finitePlaceEmbedding v u) g (by rw [hj]; exact emb_uni _ _ hu) (hc.jF v u).1
    (fun w hw => (hc.jF v u).2.2 w (fun e => hv (e ▸ hw)))
  rwa [Int.cast_one] at this

theorem spherical_unipotent_equivariant_local (hc : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {a : Sys k} {sh : G k n → ℂ} (H : IsSphericalWhittakerOff 1 S a sh) {v : Pl k} (hv : v ∉ S)
    (u : GL (Fin n) (v.adicCompletion k)) (g : G k n) (hu : Uni u) :
    sh (finitePlaceEmbedding v u * g) = psi (ev v (sup 0 u)) * sh g := by
  obtain ⟨ι, hι, hj⟩ := exists_nonUnitalRingHom_jFin_eq_emb v n
  rw [spherical_unipotent_equivariant hc H hv u g hu, map_one, one_mul, hj, emb_sup, hι]

theorem spherical_invariant_maximalCompact (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {a : Sys k} {sh : G k n → ℂ} (H : IsSphericalWhittakerOff 1 S a sh)
    {x : G k n} (h1 : glInfiniteComponent x = 1) (h2 : ∀ v ∈ S, gv v x = 1) (hk : ∀ v, gv v x ∈ KO v n) (y : G k n) : sh (y * x) = sh y := by
  have L : Lev ((S : Set (Pl k))ᶜ) 1 sh := by
    refine hc.lev _ _ _ H.cont fun v hv y' g hy => ?_
    have e : y' = finitePlaceEmbedding v (gv v y') := by
      refine hc.ext _ _ ?_ fun w => ?_
      · rw [(hc.jF v _).1]
        exact Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
      · by_cases hw : w = v
        · subst hw; rw [(hc.jF w _).2.1]
        · rw [(hc.jF v _).2.2 w hw]; exact hy.2.1 w (by simpa using hw)
    rw [e]
    exact (H.sat v (by simpa using hv)).1.2.1 _ (hy.2.2 v).1 g
  refine L x y ⟨by rw [h1]; simp, fun v hv => h2 v (by simpa using hv), fun v => ⟨hk v, fun i j => ?_⟩⟩
  rw [Units.val_one, map_one, norm_one]
  exact GeneralLinearForms.Proofs₂.EisensteinShintaniFormula.norm_sub_one_entry_le_one_of_mem_maximalCompact hb hc (hk v) i j

end GeneralLinearForms.Proofs₂.SphericalFunctionProduct
