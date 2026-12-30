import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralAutomorphy.WeilGroupDensity
set_option autoImplicit false
open DworkFamily.St
open scoped NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.DihedralAutomorphy

theorem map_mulVec' {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (A : Matrix (Fin n) (Fin n) (Ql p))
    (y : Fin n → Ql p) : (fun j => ι ((A *ᵥ y) j)) = A.map ι *ᵥ (fun j => ι (y j)) := by
  funext j
  exact RingHom.map_mulVec (ι : Ql p →+* ℂ) A y j

def padicTransportSubmodule {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (X : GL (Fin n) ℂ) (T : Submodule ℂ (Fin n → ℂ)) :
    Submodule (Ql p) (Fin n → Ql p) where
  carrier := {y | (fun j => ι (y j)) ∈ T.map X.val.mulVecLin}
  add_mem' {a b} ha hb := by
    change (fun j => ι (((a : Fin n → Ql p) + b) j)) ∈ T.map X.val.mulVecLin
    have e : (fun j => ι (((a : Fin n → Ql p) + b) j)) = (fun j => ι (a j)) + (fun j => ι (b j)) := by
      funext j; simp
    rw [e]; exact Submodule.add_mem _ ha hb
  zero_mem' := by
    change (fun j => ι ((0 : Fin n → Ql p) j)) ∈ T.map X.val.mulVecLin
    have e : (fun j => ι ((0 : Fin n → Ql p) j)) = 0 := by funext j; simp
    rw [e]; exact Submodule.zero_mem _
  smul_mem' c y hy := by
    change (fun j => ι ((c • (y : Fin n → Ql p)) j)) ∈ T.map X.val.mulVecLin
    have e : (fun j => ι ((c • (y : Fin n → Ql p)) j)) = ι c • (fun j => ι (y j)) := by funext j; simp
    rw [e]; exact Submodule.smul_mem _ _ hy

theorem mem_padicTransportSubmodule {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (X : GL (Fin n) ℂ) (T : Submodule ℂ (Fin n → ℂ))
    (y : Fin n → Ql p) : y ∈ padicTransportSubmodule ι X T ↔ ∃ x ∈ T, X.val *ᵥ x = fun j => ι (y j) := by
  show (fun j => ι (y j)) ∈ T.map X.val.mulVecLin ↔ _
  rw [Submodule.mem_map]; rfl

theorem back {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (z : Fin n → ℂ) :
    (fun j => ι ((fun j => ι.symm (z j)) j)) = z := by
  funext j; simp

theorem X_cancel {n : ℕ} (X : GL (Fin n) ℂ) {x x' : Fin n → ℂ} (h : X.val *ᵥ x = X.val *ᵥ x') : x = x' := by
  have := congrArg (fun z => (X⁻¹).val *ᵥ z) h
  simpa [Matrix.mulVec_mulVec] using this

theorem irr_of {F : Fld} [NumberField F] {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (ρ : Rep p n)
    (hρ : IsRep F ρ) {v : RamanujanSelberg.Pl F} {i : Qb →+* (LocalCorrespondence.lf v).Kb} {P : Ideal Zb} (hP : P.IsMaximal)
    (θ : (LocalCorrespondence.lf v).W ≃* WeilDeligneTheory.WW F P) (himg : ∀ w, RegularReciprocity.St.IsWeilGroupImage i w (θ w).1)
    (hirr : AutomorphyLiftingStatement.Irr (AutomorphyLiftingStatement.loc F P) ρ) (hn : 0 < n) (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (hW : RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0) :
    V.Irr := by
  obtain ⟨Φ, t, u, X, hΦ, -, -, -, hu, hcomm, huN, hmain⟩ := hW
  have rel : ∀ g ∈ WeilDeligneTheory.WW F P, ∃ (w : (LocalCorrespondence.lf v).W) (m : ℤ) (c : ℂ),
      (ρ g).val.map ι * X.val = X.val * (V.ρ w * (u ^ m).val * IsNilpotent.exp (c • V.N)) := by
    intro g hg
    set w := θ.symm ⟨g, hg⟩ with hwdef
    have hgw : RegularReciprocity.St.IsWeilGroupImage i w g := by
      have := himg w
      rwa [hwdef, MulEquiv.apply_symm_apply] at this
    have ha : LocalCorrespondence.LF.deg (Φ ^ (LocalCorrespondence.LF.deg w) * w) = 0 := by
      rw [ArtinGaloisProofs.UnipotentCharpolySatake.deg_mul, ArtinGaloisProofs.UnipotentCharpolySatake.deg_zpow, hΦ]; ring
    have hw : Φ ^ (-LocalCorrespondence.LF.deg w) * (Φ ^ (LocalCorrespondence.LF.deg w) * w) = w := by
      rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
    have := hmain (-LocalCorrespondence.LF.deg w) _ g ha (hw.symm ▸ hgw)
    rw [hw, nrm_zero, one_smul] at this
    exact ⟨w, _, _, this⟩
  have INV : ∀ T : Submodule ℂ (Fin n → ℂ), (∀ w, ∀ x ∈ T, V.ρ w *ᵥ x ∈ T) → (∀ x ∈ T, u.val *ᵥ x ∈ T) →
      (∀ x ∈ T, (u⁻¹).val *ᵥ x ∈ T) → (∀ x ∈ T, V.N *ᵥ x ∈ T) → T = ⊥ ∨ T = ⊤ := by
    intro T hTρ hTu hTu' hTN
    have hS : ∀ g ∈ WeilDeligneTheory.WW F P, ∀ y ∈ padicTransportSubmodule ι X T, (ρ g).val *ᵥ y ∈ padicTransportSubmodule ι X T := by
      intro g hg y hy
      obtain ⟨x, hx, hxy⟩ := (mem_padicTransportSubmodule ι X T y).1 hy
      obtain ⟨w, m, c, e⟩ := rel g hg
      refine (mem_padicTransportSubmodule ι X T _).2 ⟨(V.ρ w * (u ^ m).val * IsNilpotent.exp (c • V.N)) *ᵥ x, ?_, ?_⟩
      · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact hTρ w _ (zpow_inv T u hTu hTu' m _ (exp_inv T V.nil c hTN x hx))
      · rw [map_mulVec', ← hxy, Matrix.mulVec_mulVec, ← e, ← Matrix.mulVec_mulVec]
    have hloc := dens ρ hρ hP (padicTransportSubmodule ι X T) hS
    rcases hirr (padicTransportSubmodule ι X T) hloc with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      have hy : (fun j => ι.symm ((X.val *ᵥ x) j)) ∈ padicTransportSubmodule ι X T :=
        (mem_padicTransportSubmodule ι X T _).2 ⟨x, hx, (back ι _).symm⟩
      rw [h, Submodule.mem_bot] at hy
      have h0 : X.val *ᵥ x = X.val *ᵥ 0 := by
        rw [Matrix.mulVec_zero, ← back ι (X.val *ᵥ x), hy]
        funext j; simp
      exact (Submodule.mem_bot _).2 (X_cancel X h0)
    · right
      rw [eq_top_iff]
      intro x _
      have hy : (fun j => ι.symm ((X.val *ᵥ x) j)) ∈ padicTransportSubmodule ι X T := by rw [h]; trivial
      obtain ⟨x', hx', e⟩ := (mem_padicTransportSubmodule ι X T _).1 hy
      rw [back] at e
      rwa [X_cancel X e] at hx'
  have hN0 : V.N = 0 := by
    have hnrm : ∀ w : (LocalCorrespondence.lf v).W, LocalCorrespondence.LF.nrm 1 w ≠ 0 := fun w => by
      have hq : ((LocalCorrespondence.lf v).q : ℂ) ≠ 0 := by
        have : 1 < (LocalCorrespondence.lf v).q := NumberField.HeightOneSpectrum.one_lt_absNorm v
        exact_mod_cast (show (LocalCorrespondence.lf v).q ≠ 0 by omega)
      simp only [LocalCorrespondence.LF.nrm]
      intro h
      rw [Complex.cpow_eq_zero_iff] at h
      exact hq h.1
    rcases INV (LinearMap.ker V.N.mulVecLin)
      (fun w x hx => by
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
        have e := congrArg (fun M => M *ᵥ x) (V.rel w)
        simp only [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, Matrix.smul_mulVec] at e
        exact (smul_eq_zero.1 e.symm).resolve_left (hnrm w))
      (fun x hx => by
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
        rw [Matrix.mulVec_mulVec, ← huN.eq, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero])
      (fun x hx => by
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
        have hc : Commute (u⁻¹).val V.N := (Commute.units_inv_left huN)
        rw [Matrix.mulVec_mulVec, ← hc.eq, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero])
      (fun x hx => by
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
        rw [hx, Matrix.mulVec_zero]) with h | h
    · exact absurd h (ker_ne_bot hn V.nil)
    · exact eq_zero_of_ker h
  have hu1 : u.val = 1 := by
    rcases INV (LinearMap.ker (u.val - 1).mulVecLin)
      (fun w x hx => by
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
          sub_eq_zero] at hx ⊢
        rw [Matrix.mulVec_mulVec, (hcomm w).eq, ← Matrix.mulVec_mulVec, hx])
      (fun x hx => by
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
          sub_eq_zero] at hx ⊢
        rw [hx, hx])
      (fun x hx => by
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
          sub_eq_zero] at hx ⊢
        have e : (u⁻¹).val *ᵥ x = x := by
          conv_lhs => rw [← hx]
          rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
        rw [e, hx])
      (fun x hx => by
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, hN0, Matrix.zero_mulVec] at hx ⊢
        simp) with h | h
    · exact absurd h (ker_ne_bot hn hu)
    · exact sub_eq_zero.1 (eq_zero_of_ker h)
  refine ⟨hn, fun S hS => INV S hS (fun x hx => by rw [hu1, Matrix.one_mulVec]; exact hx)
    (fun x hx => by
      have : (u⁻¹).val = 1 := by rw [← Units.inv_mul u, hu1, mul_one]
      rw [this, Matrix.one_mulVec]; exact hx)
    (fun x hx => by rw [hN0, Matrix.zero_mulVec]; exact S.zero_mem)⟩

end ArtinGaloisProofs.DihedralAutomorphy
