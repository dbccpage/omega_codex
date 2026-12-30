import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.IrreduciblePullback
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.FullSupport
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing MvPowerSeries

namespace TameTaylorWilesSystems.Kw
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

omit [Fact l.Prime] in
lemma tr_map {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (M : Matrix (Fin n) (Fin n) A) :
    ψ M.trace = (M.map ψ).trace := by simp [Matrix.trace, map_sum]

omit [Fact l.Prime] in
lemma tr_conj {A : Type} [CommRing A] (X S : GL (Fin n) A) : (X * S * X⁻¹).val.trace = S.val.trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_mul]

omit [Fact l.Prime] in
lemma map_pow' {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (M : Matrix (Fin n) (Fin n) A) (e : ℕ) :
    (M ^ e).map ψ = (M.map ψ) ^ e := by
  rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]

omit [Fact l.Prime] in
lemma conj_pow' {A : Type} [CommRing A] (X S : GL (Fin n) A) (e : ℕ) : (X * S * X⁻¹) ^ e = X * S ^ e * X⁻¹ := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, ih, pow_succ]; group
end TameTaylorWilesSystems.Kw

namespace TameTaylorWilesSystems
open Kw in
theorem kWloc : T.KhareWintenbergerFiniteInertiaFamily := by
  intro l n e _ E k P ρb R ρ y K fd _ U hpow htr
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ, IsFrob k P φ := by have := K.1; have := K.2.1; exact WeilDeligneTheory.ex_frob k P
  have hφl : φ ∈ loc k P := frob_loc K.1 K.2.1 hφ
  obtain ⟨⟨σ, hσ⟩, hL⟩ := (alg.ptInt l E R y fd).2.2 n (loc k P) ρb ρ U.1
  have hσL := hL σ hσ
  obtain ⟨E₁, fd₁, hE₁⟩ := alg.defFld l n (loc k P) σ (goodLoc l k P Fact.out K.1 K.2.1) hσL.1
  have fd' : FiniteDimensional ℚ_[l] ↥(E ⊔ E₁) := fd_sup' fd fd₁
  have h : E ≤ E ⊔ E₁ := le_sup_left
  obtain ⟨σE, p, hh, hc⟩ := alg.lift_self fd' hσL.1 fun g hg i j => (le_sup_right : E₁ ≤ E ⊔ E₁) (hE₁ g hg i j)
  have hs : IsLift (E ⊔ E₁) (loc k P) ρb (maximalIdeal (alg.self _ fd').R) σE := lift_of hσL p hh hc
  have key : ∀ g ∈ loc k P, (ρ g).val.map y = (σE g).val.map (OE (E ⊔ E₁)).subtype := fun g hg => by
    ext i j
    have e1 := congrArg (fun u : GL (Fin n) (Ql l) => u.val i j) (hσ g hg)
    have e3 := congrArg (fun u : GL (Fin n) (Ol l) => u.val i j) (p g hg)
    change y ((ρ g).val i j) = ((σE g).val i j : Ql l)
    refine e1.trans ?_
    change (((σ g).val i j : Ol l) : Ql l) = _
    rw [← e3]; rfl
  obtain ⟨dC, dW, zC, wW, F, hd, hF, hz, liW, liZ⟩ :=
    bases_ex (E ⊔ E₁) (fun g => (σE g).val) (Ine P ⊓ Gal k : Set G)
  obtain ⟨ρt, hl, h2, h3⟩ := fam_lift fd' K hφ (over_up h (TameRingComponents.over_of U.1)) hs
    (Sum.elim 0 wW) (Sum.elim zC 0) fun j g hg => by
      rcases j with j | j
      · exact hz j g hg
      · simp
  obtain ⟨f, hf, -, hfρ⟩ := f_ex h fd fd' U hl
  have hcc := cc_fam fd' K hφ hs _ _ hl h2 h3
  have hI : PolarisedDeformation.van R (famPts h fd' f hf) ≤ RingHom.ker f := fun r hr => by
    by_contra hne
    obtain ⟨a, ha⟩ := PolarisedDeformation.ca2.ps_pt fd' (Fin dC ⊕ Fin dW) hne
    exact ha (PolarisedDeformation.ca1.mem_van.1 hr _ ⟨a, rfl⟩)
  have inZ : ∀ r, f r = 0 → r ∈ PolarisedDeformation.van R (famPts h fd' f hf) := fun r hr =>
    PolarisedDeformation.ca1.mem_van.2 fun _ ⟨θ, hθ⟩ => by
      rw [← hθ]; change θ (f r) = 0; rw [hr, map_zero]
  let x0 : (mvPowerSeriesCompleteLocal fd' (Fin dC ⊕ Fin dW)).R →ₐ[OE (E ⊔ E₁)] Ql l :=
    ⟨(OE (E ⊔ E₁)).subtype.comp (cc fd' _), fun o => by simp [cc_C]; rfl⟩
  have hy : resPt h f hf x0 = y := alg.pt_uniq fd (closed_loc k P) U (σ := σ) (σ' := σ) (fun g hg => by
      refine Matrix.GeneralLinearGroup.ext fun i j => ?_
      have e2 := congrArg (fun u : GL (Fin n) (OE (E ⊔ E₁)) => u.val i j) (hcc g hg)
      have e3 := congrArg (fun u : GL (Fin n) (Ol l) => u.val i j) (p g hg)
      change ((cc fd' _ (f ((ρ g).val i j)) : OE (E ⊔ E₁)) : Ql l) = (((σ g).val i j : Ol l) : Ql l)
      rw [← e3, show f ((ρ g).val i j) = (ρt g).val i j from congrArg (fun u => u.val i j) (hfρ g hg)]
      exact congrArg (fun x : OE (E ⊔ E₁) => (x : Ql l)) e2) hσ fun _ _ => rfl
  refine ⟨famPts h fd' f hf, ⟨x0, hy⟩, gIrr_famPts h fd' f hf, ?_, fun y' hy' g hg => ?_⟩
  · have := dim_fam h fd' zC wW F hF liW liZ f hf
      (fun g hg a b => congrArg (fun u => u.val a b) (hfρ g hg)) hcc h2 h3 hφl hI
    rwa [hd] at this
  · have gl := TameRingComponents.ile hg
    have k' : (ρ g).val.map (y : R.R →+* Ql l) = (σE g).val.map (OE (E ⊔ E₁)).subtype := key g gl
    have pe : σE g ^ e = 1 := by
      have a := hpow g hg
      rw [Units.val_pow_eq_pow_val] at a
      have a' : ((ρ g).val ^ e).map (y : R.R →+* Ql l) = 1 := a
      rw [map_pow', k'] at a'
      refine Units.ext (Matrix.map_injective (f := (OE (E ⊔ E₁)).subtype) Subtype.val_injective ?_)
      show ((σE g ^ e).val).map (OE (E ⊔ E₁)).subtype = ((1 : GL (Fin n) (OE (E ⊔ E₁))).val).map _
      rw [Units.val_pow_eq_pow_val, map_pow', a', Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    have fe : ∀ a b, f (((ρ g ^ e).val - 1) a b) = 0 := fun a b => by
      have e1 : Matrix.GeneralLinearGroup.map f (ρ g ^ e) = 1 := by
        rw [map_pow, show Matrix.GeneralLinearGroup.map f (ρ g) = ρt g from hfρ g gl, h3 g hg, conj_pow',
          push, ← map_pow, pe, map_one, mul_one, mul_inv_cancel]
      have : (Matrix.GeneralLinearGroup.map f (ρ g ^ e)).val a b =
          (1 : GL (Fin n) (mvPowerSeriesCompleteLocal fd' (Fin dC ⊕ Fin dW)).R).val a b := congrArg (fun u => u.val a b) e1
      rw [Matrix.sub_apply, map_sub, show f ((ρ g ^ e).val a b) = (Matrix.GeneralLinearGroup.map f (ρ g ^ e)).val a b from rfl, this]
      by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
    obtain ⟨o, ho⟩ := htr g hg
    have ft : f ((ρ g).val.trace - algebraMap (OE E) R.R o) = 0 := by
      have t1 : y (ρ g).val.trace = ((σE g).val.trace : Ql l) := by
        have a1 : (y : R.R →+* Ql l) (ρ g).val.trace = ((ρ g).val.map (y : R.R →+* Ql l)).trace :=
          tr_map _ _
        have a2 := tr_map (OE (E ⊔ E₁)).subtype (σE g).val
        rw [k', ← a2] at a1
        exact a1
      have e4 : (σE g).val.trace = inc h o := Subtype.ext (t1.symm.trans ho)
      rw [map_sub, hf, tr_map, show (ρ g).val.map f = (ρt g).val from congrArg Units.val (hfρ g gl), h3 g hg,
        tr_conj, ← e4]
      change (((σE g).val.map (algebraMap _ _)).trace) - _ = 0
      rw [← tr_map, sub_self]
    refine ⟨Matrix.ext fun a b => ?_, ?_⟩
    · have := hy' (inZ _ (fe a b))
      rw [RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero] at this
      rw [Matrix.map_apply, this]
      by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
    · have := hy' (inZ _ ft)
      rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
      rw [this, ho, AlgHom.commutes]; rfl
end TameTaylorWilesSystems
