import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceTestFunction.CongruenceCondition
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain ArtinGalois.PW ArtinGaloisProofs.F8B_cen
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitSupportComparison
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

def ev (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+* w.adicCompletion k where
  toFun a := a.2 w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cpt_val {N : ℕ} (w : RamanujanSelberg.Pl k) (s : RamanujanSelberg.G k N) : (ArtinGalois.AutomorphicAnalyticInputs.cpt w s).val = s.val.map (ev w) := rfl

theorem cpt_inv_val {N : ℕ} (w : RamanujanSelberg.Pl k) (s : RamanujanSelberg.G k N) :
    (ArtinGalois.AutomorphicAnalyticInputs.cpt w s⁻¹).val = (ArtinGalois.AutomorphicAnalyticInputs.cpt w s).val⁻¹ := by
  rw [map_inv, Matrix.coe_units_inv]

theorem lowMinor_map {w : RamanujanSelberg.Pl k} (f : RamanujanSelberg.Ad k →+* w.adicCompletion k) {N : ℕ} (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))
    (r : ℕ) (h : r ≤ N) : ArtinGalois.KA.lowMinor (M.map f) r h =
      f (Matrix.of fun i j : Fin r => M ⟨N - r + i.val, by omega⟩ ⟨j.val, by omega⟩).det := by
  unfold ArtinGalois.KA.lowMinor
  rw [RingHom.map_det]; rfl

theorem lowMinor_smul {R : Type} [Field R] {N : ℕ} (z : R) (M : Matrix (Fin N) (Fin N) R)
    (r : ℕ) (h : r ≤ N) : ArtinGalois.KA.lowMinor (z • M) r h = z ^ r * ArtinGalois.KA.lowMinor M r h := by
  unfold ArtinGalois.KA.lowMinor
  have e : (Matrix.of fun i j : Fin r => (z • M) ⟨N - r + i.val, by omega⟩ ⟨j.val, by omega⟩) =
      z • Matrix.of fun i j : Fin r => M ⟨N - r + i.val, by omega⟩ ⟨j.val, by omega⟩ := by
    ext i j; rfl
  rw [e, Matrix.det_smul, Fintype.card_fin]

theorem cg_of_norm {v w : RamanujanSelberg.Pl k} (f : RamanujanSelberg.Ad k →+* w.adicCompletion k) (g : RamanujanSelberg.Ad k →+* v.adicCompletion k)
    (hfg : ∀ x, ‖f x‖ = ‖g x‖) {N : ℕ} (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (q a : ℕ)
    (h : PlaceCongruenceCondition (M.map g) q a) : PlaceCongruenceCondition (M.map f) q a := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i j => ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.map_apply, hfg]; exact h1 i j
  · have e1 : (M.map f).det = f M.det := (RingHom.map_det f M).symm
    have e2 : (M.map g).det = g M.det := (RingHom.map_det g M).symm
    rw [e1, hfg, ← e2]; exact h2
  · have e : ∀ {u : RamanujanSelberg.Pl k} (φ : RamanujanSelberg.Ad k →+* u.adicCompletion k), M.map φ - 1 = (M - 1).map φ := fun φ => by
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_one]
    have := h3 i j
    rw [e g, Matrix.map_apply] at this
    rw [e f, Matrix.map_apply, hfg]
    exact this

variable (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c)
include hc

theorem nc1 (w : RamanujanSelberg.Pl k) (x : RamanujanSelberg.Ad k) : ‖ev w (c x)‖ = ‖ev (conjOf w) x‖ := ArtinGaloisProofs.a12_conj.c_norm c hc x w

theorem nc2 (w : RamanujanSelberg.Pl k) (x : RamanujanSelberg.Ad k) : ‖ev (conjOf w) (c x)‖ = ‖ev w x‖ := by
  have := ArtinGaloisProofs.a12_conj.c_norm c hc x (conjOf w)
  rwa [ArtinGaloisProofs.g1true.conjOf_conjOf] at this

theorem cg_bar (w : RamanujanSelberg.Pl k) {N : ℕ} (U : RamanujanSelberg.G k N) (q a : ℕ)
    (h : PlaceCongruenceCondition (ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf w) U).val q a) :
    PlaceCongruenceCondition (ArtinGalois.AutomorphicAnalyticInputs.cpt w (Matrix.GeneralLinearGroup.map c.toRingHom U)).val q a :=
  cg_of_norm ((ev w).comp c.toRingHom) (ev (conjOf w)) (fun x => nc1 c hc w x) U.val q a h

theorem eq_conj_inv_of_mul_conj_eq_one {N : ℕ} {s : RamanujanSelberg.G k N} (hs : s * Matrix.GeneralLinearGroup.map c.toRingHom s = 1) :
    s = Matrix.GeneralLinearGroup.map c.toRingHom s⁻¹ := by
  have e : Matrix.GeneralLinearGroup.map c.toRingHom s = s⁻¹ := eq_inv_of_mul_eq_one_right hs
  rw [← e]
  apply Units.ext
  ext i j
  show s.val i j = c (c (s.val i j))
  rw [ArtinGaloisProofs.a12_conj.c_invol c hc]

theorem component_conjOf_val_of_mul_conj_eq_one {N : ℕ} {s : RamanujanSelberg.G k N} (hs : s * Matrix.GeneralLinearGroup.map c.toRingHom s = 1) (w : RamanujanSelberg.Pl k) :
    (ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf w) s).val = (s⁻¹).val.map ((ev (conjOf w)).comp c.toRingHom) := by
  conv_lhs => rw [eq_conj_inv_of_mul_conj_eq_one c hc hs]
  rfl

theorem norm_component_conjOf_eq_norm_inv_entry {N : ℕ} {s : RamanujanSelberg.G k N} (hs : s * Matrix.GeneralLinearGroup.map c.toRingHom s = 1) (w : RamanujanSelberg.Pl k)
    (i j : Fin N) : ‖(ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf w) s).val i j‖ = ‖(ArtinGalois.AutomorphicAnalyticInputs.cpt w s).val⁻¹ i j‖ := by
  rw [component_conjOf_val_of_mul_conj_eq_one c hc hs, ← cpt_inv_val, cpt_val, Matrix.map_apply, Matrix.map_apply]
  exact nc2 c hc w _

theorem norm_lowMinor_conjOf_eq_norm_lowMinor_inv {N : ℕ} {s : RamanujanSelberg.G k N} (hs : s * Matrix.GeneralLinearGroup.map c.toRingHom s = 1) (w : RamanujanSelberg.Pl k)
    (r : ℕ) (h : r ≤ N) :
    ‖ArtinGalois.KA.lowMinor (ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf w) s).val r h‖ = ‖ArtinGalois.KA.lowMinor (ArtinGalois.AutomorphicAnalyticInputs.cpt w s).val⁻¹ r h‖ := by
  rw [component_conjOf_val_of_mul_conj_eq_one c hc hs, ← cpt_inv_val, cpt_val, lowMinor_map, lowMinor_map]
  exact nc2 c hc w _

theorem exists_unitary_idele_at_split_place (w : RamanujanSelberg.Pl k) (hsp : conjOf w ≠ w) (z0 : (w.adicCompletion k)ˣ) :
    ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * c z.val = 1 ∧ (∀ u, u ≠ w → u ≠ conjOf w → z.val.2 u = 1) ∧ z.val.1 = 1 ∧
      z.val.2 w = z0 ∧ ‖z.val.2 (conjOf w)‖ = ‖(z0 : w.adicCompletion k)⁻¹‖ := by
  obtain ⟨y, hy, hyn⟩ := ArtinGaloisProofs.CentralCharacterTotallyReal.c_loc c hc w z0
  have hcc : Units.map c.toMonoidHom (loc (conjOf w) y) = loc w z0 := by
    rw [← hy]
    apply Units.ext
    show c (c _) = _
    rw [ArtinGaloisProofs.a12_conj.c_invol c hc]
  have hsnd : ∀ u, (loc w z0 * loc (conjOf w) y⁻¹).val.2 u =
      RestrictedProduct.mulSingle (fun u : RamanujanSelberg.Pl k => u.adicCompletionIntegers k) w (z0 : w.adicCompletion k) u *
      RestrictedProduct.mulSingle (fun u : RamanujanSelberg.Pl k => u.adicCompletionIntegers k) (conjOf w)
        ((y⁻¹ : ((conjOf w).adicCompletion k)ˣ) : (conjOf w).adicCompletion k) u := fun u => rfl
  refine ⟨loc w z0 * loc (conjOf w) y⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · have e : c (loc w z0 * loc (conjOf w) y⁻¹).val = (Units.map c.toMonoidHom (loc w z0 * loc (conjOf w) y⁻¹)).val := rfl
    rw [e, map_inv, map_mul, map_inv, hy, hcc, ← Units.val_mul]
    rw [show loc w z0 * (loc (conjOf w) y)⁻¹ * (loc (conjOf w) y * (loc w z0)⁻¹) = 1 by group]
    rfl
  · intro u h1 h2
    rw [hsnd, RestrictedProduct.mulSingle_eq_of_ne _ _ h1, RestrictedProduct.mulSingle_eq_of_ne _ _ h2, mul_one]
  · show (1 : InfiniteAdeleRing k) * 1 = 1
    exact mul_one 1
  · rw [hsnd, RestrictedProduct.mulSingle_eq_same, RestrictedProduct.mulSingle_eq_of_ne _ _ hsp.symm, mul_one]
  · rw [hsnd, RestrictedProduct.mulSingle_eq_same, RestrictedProduct.mulSingle_eq_of_ne _ _ hsp, one_mul,
      Units.val_inv_eq_inv_val, norm_inv, norm_inv, hyn]
end ArtinGaloisProofs.SplitSupportComparison
