import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.ReductionToOnePrime
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius
open AutomorphicTensorProduct (Isob)
open AutomorphicRepresentationsGL (Hecke IsGaloisCharacterOfHecke)
open PolarisedDeformation (pt)
variable {l : ℕ} [Fact l.Prime] {M : Fld} [NumberField M]

theorem qv_pt_eq_qP (P : Ideal Zb) (hP : P.IsMaximal) : (SymplecticTransfer.qv (pt M P hP).v : ℝ) = (normOfPlaceUnder M P : ℝ) := by
  have := TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.residueCard_cast_eq_of_over (K := M) (w := (pt M P hP).v) (P := P) ⟨hP, rfl⟩
  exact_mod_cast this.symm

theorem unr_of_rc {ι : Ql l ≃+* ℂ} {χ : Hecke M} {μ : G → Ql l} (hc : IsGaloisCharacterOfHecke ι χ μ) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hi : ∀ g ∈ Ine P ⊓ Gal M, μ g = 1) : χ.Unr (pt M P hP).v := by
  refine PolarisedDeformation.quotientKrullDim.local_unramified_iff_unramified.1 fun u hu => ?_
  obtain ⟨w, rfl⟩ := LocalCoefficients.wlf.rc.surj (AutomorphicRepresentationsGL.ptk M P hP) u
  have v := SymplecticTransfer.norm_of_val _ (LocalCoefficients.wlf.rc.val (AutomorphicRepresentationsGL.ptk M P hP) w)
  have q1 := (WeilDeligneTheory.weil.phi (AutomorphicRepresentationsGL.ptk M P hP)).2.2.1
  have d0 : WeilDeligneTheory.deg M P (w : G) = 0 := by
    have e : (SymplecticTransfer.qv (pt M P hP).v : ℝ) ^ WeilDeligneTheory.deg M P (w : G) = 1 := v.symm.trans hu
    have h1 : (1 : ℝ) < SymplecticTransfer.qv (pt M P hP).v := by
      rw [qv_pt_eq_qP]; exact_mod_cast q1
    exact (zpow_eq_one_iff_right₀ (by linarith) h1.ne').1 e
  have m : (w : G) ∈ Ine P ⊓ Gal M := ((WeilDeligneTheory.weil.ker (AutomorphicRepresentationsGL.ptk M P hP) w w.2).1).1 d0
  have := hc.2 P hP hl w
  rw [hi _ m, map_one] at this
  exact Units.ext this.symm

theorem abs_half (v : AutomorphicTensorProduct.Pl M) :
    (((Hecke.abs M (1 / 2)).loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = (((√(SymplecticTransfer.qv v : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [Hecke.loc_apply]
  show ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v _) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = _
  rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ v).le)]
  congr 1
  rw [Real.inv_rpow (SymplecticTransfer.residueCard_pos₃ v).le, Real.sqrt_eq_rpow]

theorem hf_unif (χ : Hecke M) (v : AutomorphicTensorProduct.Pl M) : (((hf χ).loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) =
    (((√(SymplecticTransfer.qv v : ℝ))⁻¹ : ℝ) : ℂ) * ((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) := by
  rw [hf, LocalCoefficients.Lift.mul_loc, Units.val_mul, abs_half, mul_comm]

theorem hf_unr {χ : Hecke M} {v : AutomorphicTensorProduct.Pl M} (u : χ.Unr v) : (hf χ).Unr v := fun x hx => by
  rw [hf, LocalCoefficients.Lift.mul_loc, u x hx, one_mul, Hecke.loc_apply]
  apply Units.ext
  simp [Hecke.abs, Hecke.mk', AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, hx]

theorem ex_frob (P : Ideal Zb) (hP : P.IsMaximal) : ∃ φ, IsFrob M P φ := by
  have p := WeilDeligneTheory.weil.phi (AutomorphicRepresentationsGL.ptk M P hP)
  refine ⟨(WeilDeligneTheory.Phi M P)⁻¹, ((WeilDeligneTheory.weil.ker (AutomorphicRepresentationsGL.ptk M P hP) _ (inv_mem p.1)).2).1 ?_⟩
  rw [WeilDeligneTheory.weil_deg_inv₂ WeilDeligneTheory.weil (AutomorphicRepresentationsGL.ptk M P hP) p.1, p.2.1]
  rfl

theorem hf_val {ι : Ql l ≃+* ℂ} {χ : Hecke M} {μ : G → Ql l} (hc : IsGaloisCharacterOfHecke ι χ μ) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hi : ∀ g ∈ Ine P ⊓ Gal M, μ g = 1) {φ : G} (hφ : IsFrob M P φ) :
    (hf χ).Unr (pt M P hP).v ∧ (((hf χ).loc (pt M P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) =
      (((√(normOfPlaceUnder M P : ℝ))⁻¹ : ℝ) : ℂ) * ι (μ φ⁻¹) := by
  have u := unr_of_rc hc hP hl hi
  refine ⟨hf_unr u, ?_⟩
  obtain ⟨p1, p2⟩ := AutomorphicRepresentationsGL.frob_phi WeilDeligneTheory.weil inferInstance hP hφ
  have mi := hc.1.1
  have q1 : μ φ⁻¹ = μ (WeilDeligneTheory.Phi M P) := by
    have a := hi _ p2
    rw [mi _ hφ.1 _ p1] at a
    have b := mi _ (inv_mem hφ.1) _ hφ.1
    rw [inv_mul_cancel, hc.1.2.1] at b
    calc μ φ⁻¹ = μ φ⁻¹ * (μ φ * μ (WeilDeligneTheory.Phi M P)) := by rw [a, mul_one]
      _ = _ := by rw [← mul_assoc, ← b, one_mul]
  refine (hf_unif χ (pt M P hP).v).trans ?_
  rw [qv_pt_eq_qP, q1]
  exact congrArg _ (PolarisedDeformation.quotientKrullDim.rc_phi hc hP hl u).symm

end EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter
open scoped Classical Matrix
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius
open AutomorphicTensorProduct (Isob)
open AutomorphicRepresentationsGL (Hecke IsGaloisCharacterOfHecke)
open PolarisedDeformation (pt)
variable {l : ℕ} [Fact l.Prime] {M : Fld} [NumberField M]

def jj (ι : Ql l ≃+* ℂ) : ℤ_[l] →+* ℂ := (ι : Ql l →+* ℂ).comp ((Ol l).subtype.comp (zO l))

theorem th_inv {H : Subgroup G} {θ : G → ℤ_[l]ˣ} (h : IsHom H θ) {g : G} (hg : g ∈ H) : θ g⁻¹ = (θ g)⁻¹ := by
  have h1 : θ 1 = 1 := by
    have := h 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  have := h g⁻¹ (H.inv_mem hg) g hg
  rw [inv_mul_cancel, h1] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem hf_th {ι : Ql l ≃+* ℂ} {η : Hecke M} {θ : G → ℤ_[l]ˣ}
    (hc : IsGaloisCharacterOfHecke ι η fun g => zO l ((θ g)⁻¹ : ℤ_[l]ˣ)) (hθ : IsHom (Gal M) θ) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hi : ∀ g ∈ Ine P ⊓ Gal M, θ g = 1) {φ : G} (hφ : IsFrob M P φ) :
    (hf η).Unr (pt M P hP).v ∧ (((hf η).loc (pt M P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) =
      (((√(normOfPlaceUnder M P : ℝ))⁻¹ : ℝ) : ℂ) * jj ι (θ φ : ℤ_[l]) := by
  have := hf_val hc hP hl (fun g hg => by simp [hi g hg]) hφ
  refine ⟨this.1, this.2.trans ?_⟩
  rw [th_inv hθ hφ.1, inv_inv]
  rfl

theorem tr_det {A : Type} [CommRing A] (X r : GL (Fin 2) A) {a b : A} (h : (X * r * X⁻¹).val = !![a, 0; 0, b]) :
    r.val.trace = a + b ∧ r.val.det = a * b := by
  have e : (X * r * X⁻¹).val = X.val * r.val * (X⁻¹).val := rfl
  have i : (X⁻¹).val * X.val = 1 := by rw [← Units.val_mul]; simp
  constructor
  · have := congrArg Matrix.trace h
    rw [e, Matrix.trace_mul_comm, ← mul_assoc, i, one_mul] at this
    simpa [Matrix.trace_fin_two] using this
  · have j : X.val * (X⁻¹).val = 1 := by rw [← Units.val_mul]; simp
    have := congrArg Matrix.det h
    rw [e, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, j, Matrix.det_one, one_mul] at this
    simpa [Matrix.det_fin_two] using this

theorem eq_one_of_conj_eq_diagonal {A : Type} [CommRing A] (X r : GL (Fin 2) A) {a b : Aˣ} (h : (X * r * X⁻¹).val = !![(a : A), 0; 0, (b : A)])
    (h1 : r = 1) : a = 1 ∧ b = 1 := by
  subst h1
  have e : (X * 1 * X⁻¹).val = 1 := by simp
  rw [e] at h
  constructor
  · exact Units.ext (by simpa using (congrFun (congrFun h 0) 0).symm)
  · exact Units.ext (by simpa using (congrFun (congrFun h 1) 1).symm)

theorem vals (ι : Ql l ≃+* ℂ) {q : ℕ} (hq : 0 < q) {t t' : ℤ_[l]} {a : ℤ} (h1 : t + t' = a) (h2 : t * t' = q) :
    ((((√(q : ℝ))⁻¹ : ℝ) : ℂ) * jj ι t) * ((((√(q : ℝ))⁻¹ : ℝ) : ℂ) * jj ι t') = 1 ∧
    ((√(q : ℝ) : ℝ) : ℂ) * ((((√(q : ℝ))⁻¹ : ℝ) : ℂ) * jj ι t + (((√(q : ℝ))⁻¹ : ℝ) : ℂ) * jj ι t') = a := by
  have s0 : (√(q : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hq)).ne'
  have s1 : ((√(q : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s0
  have s2 : ((√(q : ℝ) : ℝ) : ℂ) ^ 2 = q := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; simp
  have e1 : jj ι t + jj ι t' = a := by rw [← map_add, h1, map_intCast]
  have e2 : jj ι t * jj ι t' = q := by rw [← map_mul, h2, map_natCast]
  push_cast
  constructor
  · rw [mul_mul_mul_comm, e2, ← s2]
    field_simp
  · rw [← mul_add, ← e1]
    field_simp

theorem sph_hf {χ : Hecke M} {v : AutomorphicTensorProduct.Pl M} (u : χ.Unr v) : (χ.cusp.loc v).Sph :=
  (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc χ _)).2 u

theorem case_eq (hT : EllipticTateModule.T.TateModuleGoodReduction) {K : Fld} [NumberField K] {W : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[l]} {θ θ' : G → ℤ_[l]ˣ}
    (hO : IsEllipticCurveOver K W) (hTa : Tate K W e ρ) (hθ : IsHom (Gal K) θ) (hθ' : IsHom (Gal K) θ') (X : GL (Fin 2) ℤ_[l])
    (hX : ∀ g ∈ Gal K, (X * ρ g * X⁻¹).val = !![(θ g : ℤ_[l]), 0; 0, (θ' g : ℤ_[l])]) {ι : Ql l ≃+* ℂ} {η η' : Hecke K}
    (hc : IsGaloisCharacterOfHecke ι η fun g => zO l ((θ g)⁻¹ : ℤ_[l]ˣ)) (hc' : IsGaloisCharacterOfHecke ι η' fun g => zO l ((θ' g)⁻¹ : ℤ_[l]ˣ))
    (P : Ideal Zb) (hP : P.IsMaximal) (a : ℤ) (hg : GoodAt K W P a) (hl : (l : Zb) ∉ P) :
    AutomorphicTensorProduct.SphI ({AutomorphicTensorProduct.cf (hf η).cusp one_pos, AutomorphicTensorProduct.cf (hf η').cusp one_pos} : Isob K) (pt K P hP).v ∧
      ∃ α β : ℂ, AutomorphicTensorProduct.satI ({AutomorphicTensorProduct.cf (hf η).cusp one_pos, AutomorphicTensorProduct.cf (hf η').cusp one_pos} : Isob K) (pt K P hP).v = {α, β} ∧
        α * β = 1 ∧ (√(normOfPlaceUnder K P) : ℝ) * (α + β) = a := by
  obtain ⟨un, fr⟩ := hT l K W e ρ P a hO hTa hP hg hl
  obtain ⟨φ, hφ⟩ : ∃ φ, IsFrob K P φ := ex_frob P hP
  obtain ⟨t1, t2, -⟩ := fr φ hφ
  obtain ⟨d1, d2⟩ := tr_det X (ρ φ) (hX φ hφ.1)
  have ine : ∀ g ∈ Ine P ⊓ Gal K, θ g = 1 ∧ θ' g = 1 := fun g hg => eq_one_of_conj_eq_diagonal X (ρ g) (hX g hg.2) (un g hg)
  obtain ⟨u, x⟩ := hf_th hc hθ hP hl (fun g hg => (ine g hg).1) hφ
  obtain ⟨u', x'⟩ := hf_th hc' hθ' hP hl (fun g hg => (ine g hg).2) hφ
  have v := vals ι (q_pos K P hP) (d1.symm.trans t1) (d2.symm.trans t2)
  refine ⟨fun π m => ?_, _, _, ?_, v.1, v.2⟩
  · rcases Multiset.mem_cons.1 m with rfl | m
    · exact sph_hf u
    · rw [Multiset.mem_singleton.1 m]; exact sph_hf u'
  · have s1 := PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton (hf η) u
    have s2 := PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton (hf η') u'
    rw [x] at s1
    rw [x'] at s2
    simp only [AutomorphicTensorProduct.satI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
    rw [s1, s2]
    rfl

end EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius
end
end
