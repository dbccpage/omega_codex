import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.TotallyRealClosure
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.DegreeOnePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SplitPlaceIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Existence
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter
open scoped Classical Matrix
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius
open AutomorphicRepresentationsGL (Hecke IsGaloisCharacterOfHecke)
open PolarisedDeformation (pt)
variable {l : ℕ} [Fact l.Prime] {K L : Fld}

theorem gal_le (h : K ≤ L) : Gal L ≤ Gal K := fun _ hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (h hx)

theorem ex_ne (hN : EllipticTateModule.T.AbelianInertiaImages) {θ θ' : G → ℤ_[l]ˣ} (hsp : SplC l L)
    (hr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      (∀ g ∈ Ine P, θ g = ez l g ∧ θ' g = 1) ∨ ∀ g ∈ Ine P, θ g = 1 ∧ θ' g = ez l g) :
    ∃ h ∈ Gal L, θ h ≠ θ' h := by
  obtain ⟨P, hP, hl⟩ := _root_.TotallyRealFunctoriality.V4.ex_P (Fact.out : l.Prime)
  obtain ⟨g, hg, e⟩ := hN.2.1 l P hP hl (-1)
  have n : (-1 : ℤ_[l]ˣ) ≠ 1 := fun c => by
    have c' : ((-1 : ℤ_[l]ˣ) : ℤ_[l]) = 1 := by rw [c]; rfl
    have : (2 : ℤ_[l]) = 0 := by
      have : (-1 : ℤ_[l]) = 1 := by simpa using c'
      linear_combination -this
    exact two_ne_zero this
  refine ⟨g, hsp P hP hl (Ideal.inertia_le_stabilizer _ hg), fun c => ?_⟩
  rcases hr P hP hl with h | h
  · obtain ⟨a, b⟩ := h g hg
    exact n (by rw [← e, ← a, c, b])
  · obtain ⟨a, b⟩ := h g hg
    exact n (by rw [← e, ← b, ← c, a])

theorem conj_mem {hQ : IsQuadraticExtensionFld K L} {g h : G} (hg : g ∈ Gal K) (gL : g ∉ Gal L) (hh : h ∈ Gal L) : g * h * g⁻¹ ∈ Gal L := by
  have le := gal_le hQ.le
  refine hQ.two _ (mul_mem hg (le hh)) _ (inv_mem hg) (fun c => gL ?_) (fun c => gL ?_)
  · simpa using mul_mem c (inv_mem hh)
  · simpa using inv_mem c

theorem map_inv' {A : Type} [Group A] {H : Subgroup G} {r : G → A} (h : IsHom H r) {g : G} (hg : g ∈ H) :
    r g⁻¹ = (r g)⁻¹ := by
  have h1 : r 1 = 1 := by
    have := h 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  have := h g⁻¹ (H.inv_mem hg) g hg
  rw [inv_mul_cancel, h1] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem inertia_inf_gal_le_of_unram {P : Ideal Zb} {ρ : Rep 2 ℤ_[l]} {θ θ' : G → ℤ_[l]ˣ} (hQ : IsQuadraticExtensionFld K L) (hρ : IsHom (Gal K) ρ)
    (X : GL (Fin 2) ℤ_[l]) (hX : ∀ g ∈ Gal L, (X * ρ g * X⁻¹).val = !![(θ g : ℤ_[l]), 0; 0, (θ' g : ℤ_[l])])
    (hs : ∀ s ∈ Gal K, s ∉ Gal L → ∀ g ∈ Gal L, θ' g = θ (s * g * s⁻¹)) (h₀ : ∃ h ∈ Gal L, θ h ≠ θ' h)
    (un : Unram K P ρ) : Ine P ⊓ Gal K ≤ Gal L := by
  intro g hg
  by_contra gL
  obtain ⟨h, hh, n⟩ := h₀
  have le := gal_le hQ.le
  have gK := hg.2
  have m := conj_mem (hQ := hQ) gK gL hh
  have r1 : ρ g = 1 := un g hg
  have e : ρ (g * h * g⁻¹) = ρ h := by
    rw [hρ _ (mul_mem gK (le hh)) _ (inv_mem gK), hρ _ gK _ (le hh), map_inv' hρ gK, r1]
    simp
  have a := hX _ m
  rw [e, hX h hh] at a
  have a0 := congrFun (congrFun a 0) 0
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val', Matrix.cons_val_fin_one] at a0
  exact n (Units.ext (a0.trans (congrArg _ (hs g gK gL h hh).symm)))

theorem conj_tr {A : Type} [CommRing A] (X r : GL (Fin 2) A) :
    (X * r * X⁻¹).val.trace = r.val.trace ∧ (X * r * X⁻¹).val.det = r.val.det := by
  have e : (X * r * X⁻¹).val = X.val * r.val * (X⁻¹).val := rfl
  have i : (X⁻¹).val * X.val = 1 := by rw [← Units.val_mul]; simp
  have j : X.val * (X⁻¹).val = 1 := by rw [← Units.val_mul]; simp
  constructor
  · rw [e, Matrix.trace_mul_comm, ← mul_assoc, i, one_mul]
  · rw [e, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, j, Matrix.det_one, one_mul]

theorem inert {ρ : Rep 2 ℤ_[l]} {θ θ' : G → ℤ_[l]ˣ} (hQ : IsQuadraticExtensionFld K L) (hρ : IsHom (Gal K) ρ) (hθ : IsHom (Gal L) θ)
    (X : GL (Fin 2) ℤ_[l]) (hX : ∀ g ∈ Gal L, (X * ρ g * X⁻¹).val = !![(θ g : ℤ_[l]), 0; 0, (θ' g : ℤ_[l])])
    (hs : ∀ s ∈ Gal K, s ∉ Gal L → ∀ g ∈ Gal L, θ' g = θ (s * g * s⁻¹)) (h₀ : ∃ h ∈ Gal L, θ h ≠ θ' h)
    {φ : G} (hK : φ ∈ Gal K) (hL : φ ∉ Gal L) {a : ℤ} {q : ℕ} (t : (ρ φ).val.trace = a) (d : (ρ φ).val.det = q) :
    a = 0 ∧ (θ (φ * φ) : ℤ_[l]) = -q := by
  obtain ⟨h, hh, n⟩ := h₀
  have le := gal_le hQ.le
  have m2 : φ * φ ∈ Gal L := hQ.two _ hK _ hK hL hL
  set R : G → GL (Fin 2) ℤ_[l] := fun g => X * ρ g * X⁻¹ with hR
  have Rm : ∀ a ∈ Gal K, ∀ b ∈ Gal K, R (a * b) = R a * R b := fun a ha b hb => by
    simp only [hR]; rw [hρ a ha b hb]; group
  have m1 := conj_mem (hQ := hQ) hK hL hh
  have m3 := conj_mem (hQ := hQ) hK hL m1
  have e1 : θ (φ * h * φ⁻¹) = θ' h := (hs φ hK hL h hh).symm
  have e2 : θ' (φ * h * φ⁻¹) = θ h := by
    rw [hs φ hK hL _ m1]
    have : φ * (φ * h * φ⁻¹) * φ⁻¹ = (φ * φ) * h * (φ * φ)⁻¹ := by group
    rw [this, hθ _ (mul_mem m2 hh) _ (inv_mem m2), hθ _ m2 _ hh, map_inv' hθ m2]
    simp [mul_comm]
  have c : R φ * R h = R (φ * h * φ⁻¹) * R φ := by
    rw [← Rm _ hK _ (le hh), ← Rm _ (le m1) _ hK]
    congr 1; group
  have a2 := hX _ m1
  rw [e1, e2] at a2
  have c' : (R φ).val * !![(θ h : ℤ_[l]), 0; 0, (θ' h : ℤ_[l])] = !![(θ' h : ℤ_[l]), 0; 0, (θ h : ℤ_[l])] * (R φ).val :=
    calc _ = (R φ).val * (R h).val := by rw [show (R h).val = _ from hX h hh]
      _ = (R φ * R h).val := rfl
      _ = (R (φ * h * φ⁻¹) * R φ).val := congrArg Units.val c
      _ = (R (φ * h * φ⁻¹)).val * (R φ).val := rfl
      _ = _ := by rw [show (R (φ * h * φ⁻¹)).val = _ from a2]
  obtain ⟨D, hD⟩ : ∃ D, D = (R φ).val := ⟨_, rfl⟩
  rw [← hD] at c'
  have c00 := congrFun (congrFun c' 0) 0
  have c11 := congrFun (congrFun c' 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at c00 c11
  have ne : (θ h : ℤ_[l]) - θ' h ≠ 0 := fun z => n (Units.ext (sub_eq_zero.1 z))
  have D0 : D 0 0 = 0 := by
    have : D 0 0 * ((θ h : ℤ_[l]) - θ' h) = 0 := by linear_combination c00
    exact (mul_eq_zero.1 this).resolve_right ne
  have D1 : D 1 1 = 0 := by
    have : D 1 1 * ((θ h : ℤ_[l]) - θ' h) = 0 := by linear_combination -c11
    exact (mul_eq_zero.1 this).resolve_right ne
  obtain ⟨ct, cd⟩ := conj_tr X (ρ φ)
  have tr0 : (a : ℤ_[l]) = 0 := by
    rw [← t, ← ct, show (X * ρ φ * X⁻¹).val = D from hD.symm, Matrix.trace_fin_two, D0, D1, add_zero]
  have det0 : -(D 0 1 * D 1 0) = q := by
    rw [← d, ← cd, show (X * ρ φ * X⁻¹).val = D from hD.symm, Matrix.det_fin_two, D0, D1]; ring
  refine ⟨by exact_mod_cast tr0, ?_⟩
  have s : !![(θ (φ * φ) : ℤ_[l]), 0; 0, (θ' (φ * φ) : ℤ_[l])] = D * D :=
    calc _ = (R (φ * φ)).val := (hX _ m2).symm
      _ = (R φ * R φ).val := congrArg Units.val (Rm φ hK φ hK)
      _ = _ := by rw [Units.val_mul, ← hD]
  have s0 := congrFun (congrFun s 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at s0
  rw [s0, D0, ← det0]
  ring

theorem qP_eq_qP_pow_fd {K L : Fld} [NumberField K] [NumberField L] (h : K ≤ L) (P : Ideal Zb) (hP : P.IsMaximal) :
    normOfPlaceUnder L P = normOfPlaceUnder K P ^ AutomorphicTensorProduct.fd h (pt L P hP).v := by
  have := BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h (pt L P hP).v
  rw [TotallyRealModularity.EulerPolynomialCoefficients.placeBelow_placeOfPrime h P hP, qv_pt_eq_qP, qv_pt_eq_qP] at this
  exact_mod_cast this

theorem isFrob_mul_self_of_inert {K L : Fld} [NumberField K] [NumberField L] (hQ : IsQuadraticExtensionFld K L) {P : Ideal Zb} (hP : P.IsMaximal) {φ : G}
    (hφ : IsFrob K P φ) (h2 : normOfPlaceUnder L P = normOfPlaceUnder K P ^ 2) : φ ∉ Gal L ∧ IsFrob L P (φ * φ) := by
  let x := AutomorphicRepresentationsGL.ptk K P hP
  let y := AutomorphicRepresentationsGL.ptk L P hP
  have hle : x.IsLocalExtension y := ⟨hQ.le, rfl⟩
  obtain ⟨e1, f, f0, e2, e3, -⟩ := WeilDeligneTheory.weil.sub x y hle
  have q1 : 1 < normOfPlaceUnder K P := (WeilDeligneTheory.weil.phi x).2.2.1
  have ff : f = 2 := by
    have : normOfPlaceUnder K P ^ f = normOfPlaceUnder K P ^ 2 := e2.symm.trans h2
    exact Nat.pow_right_injective q1 this
  subst ff
  have m1 : φ ∈ x.W := Subgroup.subset_closure hφ
  have d1 : WeilDeligneTheory.deg K P φ = 1 := ((WeilDeligneTheory.weil.ker x φ m1).2).2 hφ
  have nL : φ ∉ Gal L := fun c => by
    have my : φ ∈ y.W := e1 ▸ ⟨m1, c⟩
    have := e3 φ my
    have d : WeilDeligneTheory.deg K P φ = 2 * WeilDeligneTheory.deg L P φ := by exact_mod_cast this
    omega
  refine ⟨nL, ?_⟩
  have m2 : φ * φ ∈ Gal L := hQ.two _ hφ.1 _ hφ.1 nL nL
  have my : φ * φ ∈ y.W := e1 ▸ ⟨mul_mem m1 m1, m2⟩
  have d2 : WeilDeligneTheory.deg K P (φ * φ) = 2 := by
    have := WeilDeligneTheory.weil.mul x φ m1 φ m1
    show WeilDeligneTheory.deg K P (φ * φ) = 2
    rw [show WeilDeligneTheory.deg K P (φ * φ) = WeilDeligneTheory.deg K P φ + WeilDeligneTheory.deg K P φ from this, d1]; rfl
  have d3 : WeilDeligneTheory.deg L P (φ * φ) = 1 := by
    have := e3 _ my
    have d : WeilDeligneTheory.deg K P (φ * φ) = 2 * WeilDeligneTheory.deg L P (φ * φ) := by exact_mod_cast this
    omega
  exact ((WeilDeligneTheory.weil.ker y _ my).2).1 d3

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
open AutomorphicRepresentationsGL (Hecke IsGaloisCharacterOfHecke CycExt)
open PolarisedDeformation (pt)
open AutomorphicTensorProduct (Isob)
open LocalHarmonicAnalysis.LinkedSegments (Cl supp)
open WeilDeligneTheory (ptV)
open BaseChangeAndInduction (ch nu lch)
variable {M : Fld} [NumberField M]

theorem re_small {q : ℝ} (h1 : 1 < q) {z : ℂ} (a : ‖(q : ℂ) ^ (-z)‖ ^ 2 < q) (b : ‖((q : ℂ) ^ (-z))⁻¹‖ ^ 2 < q) :
    |z.re| < 1 / 2 := by
  have q0 : 0 < q := by linarith
  have n : ‖(q : ℂ) ^ (-z)‖ = q ^ (-z.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos q0]; simp
  rw [norm_inv, n, ← Real.rpow_neg q0.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul q0.le] at b
  rw [n, ← Real.rpow_natCast, ← Real.rpow_mul q0.le] at a
  have a' := (Real.rpow_lt_rpow_left_iff h1).1 (a.trans_eq (Real.rpow_one q).symm)
  have b' := (Real.rpow_lt_rpow_left_iff h1).1 (b.trans_eq (Real.rpow_one q).symm)
  push_cast at a' b'
  rw [abs_lt]; constructor <;> linarith

theorem one_lt_qv₃ (v : AutomorphicTensorProduct.Pl M) : 1 < (SymplecticTransfer.qv v : ℝ) := by
  have := qv_pt_eq_qP (M := M) (ptV M v).P (ptV M v).max
  rw [LocalLanglandsCorrespondence.pg.place_point_of_placePoint] at this
  rw [this]
  exact_mod_cast (WeilDeligneTheory.weil.phi (AutomorphicRepresentationsGL.ptk M (ptV M v).P (ptV M v).max)).2.2.1

theorem unr_z {χ : Hecke M} (uχ : χ.cusp.Unitary) {w : AutomorphicTensorProduct.Pl M} (u : χ.Unr w) : ∃ z : ℂ, |z.re| < 1 / 2 ∧
    lch χ w = nu (ptV M w) z ∧ (SymplecticTransfer.qv w : ℂ) ^ (-z) = ((χ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) := by
  obtain ⟨z, hz⟩ := BaseChangeAndInduction.Ai.unr_nu (PolarisedDeformation.quotientKrullDim.local_unramified_iff_unramified.2 u)
  have e : (SymplecticTransfer.qv w : ℂ) ^ (-z) = ((χ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) := by
    have := AutomorphicTensorProduct.TensorLocalData.nu_unif (x := ptV M w) z
    rw [← hz] at this
    exact this.symm
  refine ⟨z, ?_, hz, e⟩
  have s := PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton χ u
  have m : ((χ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) ∈ AutomorphicTensorProduct.sat (χ.cusp.loc w) := by rw [s]; simp
  obtain ⟨c1, c2⟩ := ((BaseChangeAndInduction.Main.exponentBounds_holds M 1 χ.cusp w one_pos uχ).1 (sph_hf u)).1 _ m
  rw [← e] at c1 c2
  exact re_small (one_lt_qv₃ w) c1 c2

theorem supI_singleton_hecke (χ : Hecke M) (w : AutomorphicTensorProduct.Pl M) :
    AutomorphicTensorProduct.isobaricSupport ({AutomorphicTensorProduct.cf χ.cusp one_pos} : Isob M) w = {ch (lch χ w)} := by
  simp only [AutomorphicTensorProduct.isobaricSupport, Multiset.singleton_bind]
  exact BaseChangeAndInduction.QuadraticCharacterInduction.supp_hecke χ w

variable {K L : Fld} [NumberField K] [NumberField L] {s : G} {σ : L ≃+* L} {ξ : Hecke K}

theorem split_sat (C : CycExt K L 2 s σ ξ) {χ : Hecke L} {A : Isob K} (uA : AutomorphicTensorProduct.Unit A)
    (ex : BaseChangeAndInduction.ExactInductionAtSplit C.le {AutomorphicTensorProduct.cf χ.cusp one_pos} A) {v : AutomorphicTensorProduct.Pl K} (hsp : AutomorphicTensorProduct.SplitIn C.le v) {w₁ w₂ : AutomorphicTensorProduct.Pl L}
    (hne : w₁ ≠ w₂) (ho : BaseChangeAndInduction.ov C.le v = {w₁, w₂}) {z₁ z₂ : ℂ} (b₁ : |z₁.re| < 1 / 2) (b₂ : |z₂.re| < 1 / 2)
    (e₁ : lch χ w₁ = nu (ptV L w₁) z₁) (e₂ : lch χ w₂ = nu (ptV L w₂) z₂) :
    AutomorphicTensorProduct.SphI A v ∧ AutomorphicTensorProduct.satI A v = {(SymplecticTransfer.qv v : ℂ) ^ (-z₁), (SymplecticTransfer.qv v : ℂ) ^ (-z₂)} := by
  have pl := AutomorphicTensorProduct.places K L 2 s σ ξ C Nat.prime_two v
  have hex : ∀ w ∈ BaseChangeAndInduction.ov C.le v, ∃ e, BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl C.le) v w e := fun w hw =>
    ((pl.2.2.2.2.2.1 w ((pl.1 w).1 hw)).2.2.2 hsp).2
  choose e he using hex
  let p : ∀ w : AutomorphicTensorProduct.Pl L, Cl (ptV L w) → Cl (ptV K v) := fun w =>
    if h : w ∈ BaseChangeAndInduction.ov C.le v then BaseChangeAndInduction.pull (e w h).toRingHom else fun _ => ch 1
  have hp : ∀ w (h : w ∈ BaseChangeAndInduction.ov C.le v), p w = BaseChangeAndInduction.pull (e w h).toRingHom := fun w h => dif_pos h
  have S := ex v p fun w h => ⟨e w h, he w h, hp w h⟩
  have im : ∀ w (h : w ∈ BaseChangeAndInduction.ov C.le v) z, lch χ w = nu (ptV L w) z →
      (AutomorphicTensorProduct.isobaricSupport ({AutomorphicTensorProduct.cf χ.cusp one_pos} : Isob L) w).map (p w) = {ch (nu (ptV K v) z)} := fun w h z hz => by
    rw [supI_singleton_hecke, hz, Multiset.map_singleton, hp w h,
      BaseChangeAndInduction.QuadraticBaseChangeDatum.nu_pull' (BaseChangeAndInduction.splE_incl (he w h) (BaseChangeAndInduction.SplitPlaceTransport.residueDegree_eq_one_of_localIso (he w h)))]
  have m₁ : w₁ ∈ BaseChangeAndInduction.ov C.le v := by rw [ho]; simp
  have m₂ : w₂ ∈ BaseChangeAndInduction.ov C.le v := by rw [ho]; simp
  rw [ho, Finset.sum_pair hne, im w₁ (ho ▸ m₁) z₁ e₁, im w₂ (ho ▸ m₂) z₂ e₂] at S
  have S' : AutomorphicTensorProduct.isobaricSupport A v = ({z₁, z₂} : Multiset ℂ).map fun z => ch (nu _ z) := S
  have hZ : ∀ z ∈ ({z₁, z₂} : Multiset ℂ), |z.re| < 1 / 2 := fun z hz => by
    rcases Multiset.mem_cons.1 hz with rfl | hz
    · exact b₁
    · rw [Multiset.mem_singleton.1 hz]; exact b₂
  exact ⟨BaseChangeAndInduction.SplitPlaceTransport.mem_sph BaseChangeAndInduction.Main.glob hZ S', BaseChangeAndInduction.SplitPlaceTransport.sat_of_sup BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds uA hZ S'⟩

end EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter
open scoped Classical Matrix Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius
open AutomorphicRepresentationsGL (Hecke IsGaloisCharacterOfHecke CycExt)
open PolarisedDeformation (pt)
open AutomorphicTensorProduct (Isob)
open LocalHarmonicAnalysis.LinkedSegments (Cl supp)
open WeilDeligneTheory (ptV)
open BaseChangeAndInduction (ch nu lch)
variable {l : ℕ} [Fact l.Prime] {K L : Fld} [NumberField K] [NumberField L] {s : G} {σ : L ≃+* L} {ξ : Hecke K}

structure Dat (K L : Fld) [NumberField L] (W : WeierstrassCurve Qb) (e) (ρ : Rep 2 ℤ_[l]) (θ θ' : G → ℤ_[l]ˣ)
    (ι : Ql l ≃+* ℂ) (η : Hecke L) : Prop where
  O : IsEllipticCurveOver K W
  T : Tate K W e ρ
  Q : IsQuadraticExtensionFld K L
  hom : IsHom (Gal K) ρ
  th : IsHom (Gal L) θ
  th' : IsHom (Gal L) θ'
  dg : ∃ X : GL (Fin 2) ℤ_[l], ∀ g ∈ Gal L, (X * ρ g * X⁻¹).val = !![(θ g : ℤ_[l]), 0; 0, (θ' g : ℤ_[l])]
  sw : ∀ s ∈ Gal K, s ∉ Gal L → ∀ g ∈ Gal L, θ' g = θ (s * g * s⁻¹)
  ne : ∃ h ∈ Gal L, θ h ≠ θ' h
  rc : IsGaloisCharacterOfHecke ι η fun g => zO l ((θ g)⁻¹ : ℤ_[l]ˣ)

theorem under_smul {g : G} (hg : g ∈ Gal L) (P : Ideal Zb) : (g • P).under (𝓞 L) = P.under (𝓞 L) := by
  ext x
  simp only [Ideal.under_def, Ideal.mem_comap]
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : g⁻¹ • (algebraMap (𝓞 L) Zb x) = algebraMap (𝓞 L) Zb x := by
    apply NumberField.RingOfIntegers.ext
    exact mem_Gal.1 (inv_mem hg) _ (x : L).2
  rw [e]

theorem frob_conj {P : Ideal Zb} {φ g : G} (hφ : IsFrob L P φ) (m : g * φ * g⁻¹ ∈ Gal L)
    (qe : normOfPlaceUnder L (g • P) = normOfPlaceUnder L P) : IsFrob L (g • P) (g * φ * g⁻¹) := by
  refine ⟨m, fun x => ?_⟩
  show (g * φ * g⁻¹) • x - x ^ normOfPlaceUnder L (g • P) ∈ g • P
  rw [qe]
  have := Ideal.smul_mem_pointwise_smul g _ P (hφ.2 (g⁻¹ • x))
  have e : g • (φ • g⁻¹ • x - (g⁻¹ • x) ^ Nat.card (𝓞 L ⧸ P.under (𝓞 L))) = (g * φ * g⁻¹) • x - x ^ normOfPlaceUnder L P := by
    rw [smul_sub, smul_pow', smul_inv_smul, mul_smul, mul_smul]
    rfl
  rwa [e] at this

theorem case_split (hT : EllipticTateModule.T.TateModuleGoodReduction) (hB : EllipticTateModule.T.GoodReductionBasics) {W e} {ρ : Rep 2 ℤ_[l]} {θ θ' : G → ℤ_[l]ˣ} {ι : Ql l ≃+* ℂ} {η : Hecke L}
    (D : Dat K L W e ρ θ θ' ι η) (C : CycExt K L 2 s σ ξ) (uχ : (hf η).cusp.Unitary) {A : Isob K} (uA : AutomorphicTensorProduct.Unit A)
    (ex : BaseChangeAndInduction.ExactInductionAtSplit C.le {AutomorphicTensorProduct.cf (hf η).cusp one_pos} A) (P : Ideal Zb) (hP : P.IsMaximal) (a : ℤ) (hg : GoodAt K W P a)
    (hl : (l : Zb) ∉ P) (hsp : AutomorphicTensorProduct.SplitIn C.le (pt K P hP).v) :
    AutomorphicTensorProduct.SphI A (pt K P hP).v ∧ ∃ α β : ℂ, AutomorphicTensorProduct.satI A (pt K P hP).v = {α, β} ∧ α * β = 1 ∧ (√(normOfPlaceUnder K P) : ℝ) * (α + β) = a := by
  have le := C.le
  obtain ⟨X, hX⟩ := D.dg
  have gl := gal_le le
  have h1 : AutomorphicTensorProduct.und C.le (pt L P hP).v = (pt K P hP).v := TotallyRealModularity.EulerPolynomialCoefficients.placeBelow_placeOfPrime C.le P hP
  have pl := AutomorphicTensorProduct.places K L 2 s σ ξ C Nat.prime_two (pt K P hP).v
  have f1 : AutomorphicTensorProduct.fd C.le (pt L P hP).v = 1 := ((pl.2.2.2.2.2.1 _ h1).2.2.2 hsp).1
  have qe : normOfPlaceUnder L P = normOfPlaceUnder K P := by rw [qP_eq_qP_pow_fd C.le P hP, f1, pow_one]
  have card : (BaseChangeAndInduction.ov C.le (pt K P hP).v).card = 2 := by
    have e1 : {w | AutomorphicTensorProduct.und C.le w = (pt K P hP).v} = ↑(BaseChangeAndInduction.ov C.le (pt K P hP).v) := by
      ext w; exact (pl.1 w).symm
    have e2 : {w | AutomorphicTensorProduct.und C.le w = (pt K P hP).v}.ncard = K.relfinrank L := hsp
    rw [e1, Set.ncard_coe_finset, AutomorphicTensorProduct.relfinrank_cyc C Nat.prime_two] at e2
    exact e2
  obtain ⟨a₁, b₁, hab, ho⟩ := Finset.card_eq_two.1 card
  have m₁ : (pt L P hP).v ∈ BaseChangeAndInduction.ov C.le (pt K P hP).v := (pl.1 _).2 h1
  obtain ⟨w₂, hne, ho'⟩ : ∃ w₂, (pt L P hP).v ≠ w₂ ∧ BaseChangeAndInduction.ov C.le (pt K P hP).v = {(pt L P hP).v, w₂} := by
    rw [ho] at m₁
    rcases Finset.mem_insert.1 m₁ with e' | e'
    · exact ⟨b₁, e' ▸ hab, by rw [ho, e']⟩
    · have e'' := Finset.mem_singleton.1 e'
      exact ⟨a₁, e'' ▸ hab.symm, by rw [ho, e'', Finset.pair_comm]⟩
  have hw₂ : AutomorphicTensorProduct.und C.le w₂ = (pt K P hP).v := (pl.1 w₂).1 (by rw [ho']; simp)
  have fw₂ : AutomorphicTensorProduct.fd C.le w₂ = 1 := ((pl.2.2.2.2.2.1 _ hw₂).2.2.2 hsp).1
  obtain ⟨Q, hQ, rfl⟩ : ∃ Q hQ, (pt L Q hQ).v = w₂ := ⟨_, _, LocalLanglandsCorrespondence.pg.place_point_of_placePoint w₂⟩
  have vv : (pt K Q hQ).v = (pt K P hP).v := (TotallyRealModularity.EulerPolynomialCoefficients.placeBelow_placeOfPrime C.le Q hQ).symm.trans hw₂
  obtain ⟨gK, gQ⟩ := WeilDeligneTheory.weil.mv (pt K P hP) (pt K Q hQ) le_rfl ((pt K Q hQ).ov.trans (congrArg _ vv))
  obtain ⟨g, hgd⟩ : ∃ g, g = WeilDeligneTheory.mv (pt K P hP) (pt K Q hQ) := ⟨_, rfl⟩
  rw [← hgd] at gK gQ
  change Q = g • P at gQ
  have gL : g ∉ Gal L := fun c => hne (HeightOneSpectrum.ext (by
    have e3 : Q.under (𝓞 L) = P.under (𝓞 L) := by rw [gQ]; exact under_smul c P
    exact (pt L P hP).ov.symm.trans (e3.symm.trans (pt L Q hQ).ov)))
  obtain ⟨un, fr⟩ := hT l K W e ρ P a D.O D.T hP hg hl
  obtain ⟨φ, hφ⟩ : ∃ φ, IsFrob L P φ := ex_frob P hP
  have hφK : IsFrob K P φ := ⟨gl hφ.1, fun x => by
    have := hφ.2 x
    show φ • x - x ^ normOfPlaceUnder K P ∈ P
    rw [← qe]; exact this⟩
  obtain ⟨t1, t2, -⟩ := fr φ hφK
  obtain ⟨d1, d2⟩ := tr_det X (ρ φ) (hX φ hφ.1)
  have ine : ∀ g ∈ Ine P ⊓ Gal L, θ g = 1 := fun g hg =>
    (eq_one_of_conj_eq_diagonal X (ρ g) (hX g hg.2) (un g ⟨hg.1, gl hg.2⟩)).1
  obtain ⟨u₁, x₁⟩ := hf_th D.rc D.th hP hl ine hφ
  have gd : GoodAt K W Q a := by rw [gQ]; exact ((hB K W D.O).2 P a hP hg).2.1 g gK
  have hlQ : (l : Zb) ∉ Q := by
    have e' : g⁻¹ • (l : Zb) = (l : Zb) := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) l
    rw [gQ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, e']
    exact hl
  obtain ⟨un', -⟩ := hT l K W e ρ Q a D.O D.T hQ gd hlQ
  have ineQ : ∀ g ∈ Ine Q ⊓ Gal L, θ g = 1 := fun g hg =>
    (eq_one_of_conj_eq_diagonal X (ρ g) (hX g hg.2) (un' g ⟨hg.1, gl hg.2⟩)).1
  have mφ := conj_mem (hQ := D.Q) gK gL hφ.1
  have qQ : normOfPlaceUnder L Q = normOfPlaceUnder L P := by
    have := BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree C.le (pt L Q hQ).v
    rw [hw₂, fw₂, pow_one, qv_pt_eq_qP, qv_pt_eq_qP] at this
    rw [qe]
    exact_mod_cast this
  have fQ : IsFrob L Q (g * φ * g⁻¹) := by
    have := frob_conj hφ mφ (by rw [← gQ]; exact qQ)
    rwa [← gQ] at this
  obtain ⟨u₂, x₂⟩ := hf_th D.rc D.th hQ hlQ ineQ fQ
  rw [← D.sw g gK gL φ hφ.1] at x₂
  obtain ⟨z₁, b₁', e₁, y₁⟩ := unr_z uχ u₁
  obtain ⟨z₂, b₂', e₂, y₂⟩ := unr_z uχ u₂
  obtain ⟨sph, sat⟩ := split_sat C uA ex hsp hne ho' b₁' b₂' e₁ e₂
  have q1 : (SymplecticTransfer.qv (pt L P hP).v : ℝ) = SymplecticTransfer.qv (pt K P hP).v := by rw [qv_pt_eq_qP, qv_pt_eq_qP, qe]
  have q2 : (SymplecticTransfer.qv (pt L Q hQ).v : ℝ) = SymplecticTransfer.qv (pt K P hP).v := by rw [qv_pt_eq_qP, qv_pt_eq_qP, qQ, qe]
  have A1 : ((SymplecticTransfer.qv (pt K P hP).v : ℝ) : ℂ) ^ (-z₁) = (((√(normOfPlaceUnder K P : ℝ))⁻¹ : ℝ) : ℂ) * jj ι (θ φ : ℤ_[l]) := by
    rw [← q1, y₁, x₁, qe]
  have A2 : ((SymplecticTransfer.qv (pt K P hP).v : ℝ) : ℂ) ^ (-z₂) = (((√(normOfPlaceUnder K P : ℝ))⁻¹ : ℝ) : ℂ) * jj ι (θ' φ : ℤ_[l]) := by
    rw [← q2, y₂, x₂, qQ, qe]
  have V := vals ι (q_pos K P hP) (d1.symm.trans t1) (d2.symm.trans t2)
  refine ⟨sph, _, _, sat, ?_, ?_⟩
  · rw [A1, A2]; exact V.1
  · rw [A1, A2]; exact V.2

theorem inert_sat (C : CycExt K L 2 s σ ξ) {χ : Hecke L} {A : Isob K} (uχ : χ.cusp.Unitary) (uA : AutomorphicTensorProduct.Unit A)
    (wai : AutomorphicTensorProduct.IsWeakAutomorphicInduction C.le {AutomorphicTensorProduct.cf χ.cusp one_pos} A) {v : AutomorphicTensorProduct.Pl K} {w : AutomorphicTensorProduct.Pl L} (ho : BaseChangeAndInduction.ov C.le v = {w}) (hu : ξ.Unr v)
    (hs : (lch ξ v (SymplecticTransfer.unif v) : ℂ) = -1) {z : ℂ} (b : |z.re| < 1 / 2) (e : lch χ w = nu (ptV L w) z) :
    AutomorphicTensorProduct.SphI A v ∧ AutomorphicTensorProduct.satI A v = {(SymplecticTransfer.qv v : ℂ) ^ (-z), -(SymplecticTransfer.qv v : ℂ) ^ (-z)} := by
  have pl := AutomorphicTensorProduct.places K L 2 s σ ξ C Nat.prime_two v
  have hw : AutomorphicTensorProduct.und C.le w = v := (pl.1 w).1 (by rw [ho]; simp)
  have uB : AutomorphicTensorProduct.Unit ({AutomorphicTensorProduct.cf χ.cusp one_pos} : Isob L) := fun π m => by
    rw [Multiset.mem_singleton.1 m]; exact uχ
  have cn : BaseChangeAndInduction.cN C.le w (nu (ptV K v) z) = nu (ptV L w) z := (pl.2.2.2.2.2.1 w hw).2.2.1 z
  have S := ((BaseChangeAndInduction.Main.locN K L 2 s σ ξ C Nat.prime_two v w ho).2 _ A uB uA wai).1 {nu (ptV K v) z}
    (fun c m => by rw [Multiset.mem_singleton.1 m]; exact BaseChangeAndInduction.nu_cont _)
    (by rw [supI_singleton_hecke, e, Multiset.map_singleton, cn])
  obtain ⟨z₀, hz₀⟩ := BaseChangeAndInduction.Ai.unr_nu (PolarisedDeformation.quotientKrullDim.local_unramified_iff_unramified.2 hu)
  have v₀ : (SymplecticTransfer.qv v : ℂ) ^ (-z₀) = -1 := by
    have := AutomorphicTensorProduct.TensorLocalData.nu_unif (x := ptV K v) z₀
    rw [← show lch ξ v = nu (ptV K v) z₀ from hz₀] at this
    exact this.symm.trans hs
  have r₀ : z₀.re = 0 := by
    have q0 : (0 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.residueCard_pos₃ v
    have n := congrArg norm v₀
    rw [Complex.norm_cpow_eq_rpow_re_of_pos q0] at n
    simp only [Complex.neg_re, norm_neg, norm_one] at n
    have h0 : -z₀.re * Real.log (SymplecticTransfer.qv v) = 0 := by rw [← Real.log_rpow q0, n, Real.log_one]
    have h1 := Real.log_pos (one_lt_qv₃ v)
    have := (mul_eq_zero.1 h0).resolve_right h1.ne'
    linarith
  have S' : AutomorphicTensorProduct.isobaricSupport A v = ({z + z₀, z} : Multiset ℂ).map fun t => ch (nu _ t) := by
    rw [S, Multiset.singleton_bind, show (Finset.range 2).val = {1, 0} by decide]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    rw [PolarisedDeformation.kc.nu_add, ← show lch ξ v = nu (ptV K v) z₀ from hz₀,
      show lch ξ v ^ 1 = lch ξ v from pow_one _, show lch ξ v ^ 0 = 1 from pow_zero _,
      show nu (ptV K v) z * 1 = nu (ptV K v) z from MonoidHom.ext fun x => by simp]
  have hZ : ∀ t ∈ ({z + z₀, z} : Multiset ℂ), |t.re| < 1 / 2 := fun t ht => by
    rcases Multiset.mem_cons.1 ht with rfl | ht
    · simpa [r₀] using b
    · rw [Multiset.mem_singleton.1 ht]; exact b
  refine ⟨BaseChangeAndInduction.SplitPlaceTransport.mem_sph BaseChangeAndInduction.Main.glob hZ S', ?_⟩
  rw [BaseChangeAndInduction.SplitPlaceTransport.sat_of_sup BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds uA hZ S']
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  rw [BaseChangeAndInduction.SupportCharacterSeparation.qPow_neg_add, v₀, mul_neg_one]
  exact Multiset.pair_comm _ _

theorem case_inert (hT : EllipticTateModule.T.TateModuleGoodReduction) {W e} {ρ : Rep 2 ℤ_[l]} {θ θ' : G → ℤ_[l]ˣ} {ι : Ql l ≃+* ℂ} {η : Hecke L}
    (D : Dat K L W e ρ θ θ' ι η) (C : CycExt K L 2 s σ ξ) (uχ : (hf η).cusp.Unitary) {A : Isob K} (uA : AutomorphicTensorProduct.Unit A)
    (wai : AutomorphicTensorProduct.IsWeakAutomorphicInduction C.le {AutomorphicTensorProduct.cf (hf η).cusp one_pos} A) (P : Ideal Zb) (hP : P.IsMaximal) (a : ℤ) (hg : GoodAt K W P a)
    (hl : (l : Zb) ∉ P) (hu : ξ.Unr (pt K P hP).v) (f2 : AutomorphicTensorProduct.fd C.le (pt L P hP).v = 2)
    (ho : BaseChangeAndInduction.ov C.le (pt K P hP).v = {(pt L P hP).v}) (hs : (lch ξ (pt K P hP).v (SymplecticTransfer.unif _) : ℂ) = -1) :
    AutomorphicTensorProduct.SphI A (pt K P hP).v ∧ ∃ α β : ℂ, AutomorphicTensorProduct.satI A (pt K P hP).v = {α, β} ∧ α * β = 1 ∧ (√(normOfPlaceUnder K P) : ℝ) * (α + β) = a := by
  obtain ⟨X, hX⟩ := D.dg
  have gl := gal_le C.le
  have q2 : normOfPlaceUnder L P = normOfPlaceUnder K P ^ 2 := by rw [qP_eq_qP_pow_fd C.le P hP, f2]
  obtain ⟨φ, hφ⟩ : ∃ φ, IsFrob K P φ := ex_frob P hP
  obtain ⟨nL, fr2⟩ := isFrob_mul_self_of_inert D.Q hP hφ q2
  obtain ⟨un, fr⟩ := hT l K W e ρ P a D.O D.T hP hg hl
  obtain ⟨t1, t2, -⟩ := fr φ hφ
  obtain ⟨a0, th2⟩ := inert D.Q D.hom D.th X hX D.sw D.ne hφ.1 nL t1 t2
  have ine : ∀ g ∈ Ine P ⊓ Gal L, θ g = 1 := fun g hg =>
    (eq_one_of_conj_eq_diagonal X (ρ g) (hX g hg.2) (un g ⟨hg.1, gl hg.2⟩)).1
  obtain ⟨u, x⟩ := hf_th D.rc D.th hP hl ine fr2
  obtain ⟨z, b, e₁, y⟩ := unr_z uχ u
  obtain ⟨sph, sat⟩ := inert_sat C uχ uA wai ho hu hs b e₁
  have qpos := q_pos K P hP
  have hq0 : ((normOfPlaceUnder K P : ℝ) : ℂ) ≠ 0 := by exact_mod_cast qpos.ne'
  have val : ((SymplecticTransfer.qv (pt L P hP).v : ℝ) : ℂ) ^ (-z) = -1 := by
    rw [y, x, th2, q2, map_neg, map_natCast]
    have : √(((normOfPlaceUnder K P ^ 2 : ℕ) : ℝ)) = normOfPlaceUnder K P := by
      push_cast; exact Real.sqrt_sq (by positivity)
    rw [this]
    have hq' : ((normOfPlaceUnder K P : ℕ) : ℂ) ≠ 0 := by exact_mod_cast qpos.ne'
    push_cast
    field_simp
  have qq : (SymplecticTransfer.qv (pt L P hP).v : ℝ) = (SymplecticTransfer.qv (pt K P hP).v : ℝ) ^ 2 := by
    rw [qv_pt_eq_qP, qv_pt_eq_qP, q2]; push_cast; rfl
  rw [qq, BaseChangeAndInduction.SplitPlaceTransport.cpow_fd (SymplecticTransfer.residueCard_pos₃ _)] at val
  refine ⟨sph, _, _, sat, ?_, ?_⟩
  · linear_combination -val
  · rw [a0]; simp


end EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius
end
end
