import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.Steps
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.GaloisProperties
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.FamilyExistence
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open Polynomial Lines
section
variable {G n A : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing A] (ρ : Det G n A) (g : G)

theorem natDegree_poly : (ρ.poly g).natDegree ≤ Fintype.card n := natDegree_le_iff_coeff_eq_zero.2 fun i h =>
  ρ.identity (fun ρ => (ρ.poly g).coeff i) (fun _ => 0) (by simp) fun {B} _ r => by
    nontriviality B
    rw [Det.of_poly, ← Matrix.reverse_charpoly]
    exact coeff_eq_zero_of_natDegree_lt ((reverse_natDegree_le _).trans_lt (by simpa))

theorem reflect_inv : ∃ a, (ρ.poly g⁻¹).reflect (Fintype.card n) = C a * ρ.poly g := by
  refine ⟨(-1) ^ Fintype.card n * ρ.det g⁻¹, ext fun i => ?_⟩
  rw [coeff_C_mul]
  refine ρ.identity (fun ρ => ((ρ.poly g⁻¹).reflect (Fintype.card n)).coeff i) (fun ρ => (-1) ^ Fintype.card n * ρ.det g⁻¹ * (ρ.poly g).coeff i) (by simp) ?_
  intro B _ r
  obtain _ | _ := subsingleton_or_nontrivial B
  · exact Subsingleton.elim _ _
  have := Matrix.charpoly_inv (r g) ((Group.isUnit g).map r)
  rw [← Matrix.det_nonsing_inv, Matrix.inv_eq_left_inv (B := r g⁻¹) (by rw [← map_mul, inv_mul_cancel, map_one]), ← C_1, ← C_neg, ← C_pow, ← C_mul] at this
  rw [Det.of_poly, D.FamilyExistence₇.charpolyRev_eq, reflect_reflect, this, coeff_C_mul, Det.det_of]; rfl
end

variable {p : ℕ} [Fact p.Prime] {S : R.Setting p} {Y : R.Family S} {ρ : Det S.GK (ZMod p) Y.𝕋} {g : 𝔾 p}

theorem root_sq (hA : R.FamilyAxisAndDeterminant Y ρ) (hF : g ∈ S.F) (hE : g ∉ S.E.E) {γ : S.GK} (e : γ = g * g) {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    (f : Y.𝕋 →+* O) (h0 : f (((ρ.poly γ).reflect p).eval 1) = 0) (h1 : f (((ρ.poly γ).reflect p).derivative.eval 1) ≠ 0) : (ρ.poly γ).eval 1 = 0 := by
  obtain ⟨c, q⟩ := reflect_inv ρ γ
  obtain ⟨a, b⟩ := D.FamilyExistence₇.reflect_at_one _ _ (natDegree_poly ρ γ)
  rw [← hA.conj_dual g hF hE, show S.conjGaloisGroupK g hF γ = γ from Subtype.ext (by simp [e, mul_assoc])] at q
  rw [ZMod.card] at a b q
  by_contra n
  have s : (ρ.poly γ).reflect p = ρ.poly γ := by
    rw [q, eval_C_mul, mul_eq_right₀ n] at a
    rw [q, a, C_1, one_mul]
  rw [s] at b h0 h1
  simpa [h0, h1] using congrArg f b

variable (Y ρ g) in
structure IsPivot (B : Base p) (γ : S.GK) : Prop where
  mem : ∃ q ∉ S.pR, γ.1 ∈ q.D
  eps : eps p γ = 1
  ell : B.ell γ = 0
  root : ((ρ.poly γ).reflect p).eval 1 = 0
  simple : Y.origin (((ρ.poly γ).reflect p).derivative.eval 1) ≠ 0
  above : ∀ (S' : R.Setting p) (Y' : R.Family S') f, Y.IsBaseChange Y' f → S'.K = S.K ⊓ S'.F → S'.pR = S.pR → S'.E.E = S.E.E → ∀ a ∈ S.K, a * g * a⁻¹ ∈ S'.F →
    S'.IsNontrivialInGamma (a * γ * a⁻¹) ∧ ∀ ρ, R.IsRho Y' ρ → R.FamilyAxisAndDeterminant Y' ρ → (ρ.poly (inK _ (a * γ * a⁻¹))).eval 1 = 0

theorem exists_pivot {B : Base p} (E : S.E.E = B.LimitFieldOfE) (hρ : R.IsRho Y ρ) (hA : R.FamilyAxisAndDeterminant Y ρ) (hF : g ∈ S.F) (hE : g ∉ S.E.E) (ε : eps p g = -1)
    (good : S.IsNontrivialInGamma (g * g)) {U} (reg : D.FamilyExistence₇.RegAt ρ U ⟨_, good.1⟩ (RingHom.ker Y.origin)) : ∃ γ, IsPivot Y ρ g B γ := by
  obtain ⟨γ, eγ, -, h0, h1⟩ : ∃ γ : S.GK, γ = g * g ∧ D.FamilyExistence₇.RegAt ρ U γ (RingHom.ker Y.origin) := ⟨_, by rfl, reg⟩
  clear reg
  rw [← eγ] at good
  rw [ZMod.card, RingHom.mem_ker] at h0 h1
  obtain ⟨x, mem, x1, ram⟩ := exists_frob S.isGoodModulus_basePlaces.toIsPrimeSet good.1
  have r0 : x ∈ ramKer S.K S.pR := by simpa using ram _ le_rfl S.K_fixed 1 (one_mem _)
  have lev {S : R.Setting p} {x : 𝔾 p} (h : x ∈ ramKer S.K.toSubgroup S.pR) : x ∈ S.levelKer S.pR := Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right h)
  lift x to S.GK using ramKer_le _ _ r0
  have e := hρ.level γ x (lev r0)
  refine ⟨γ * x, mem, ?_, ?_, ?_, by rwa [e], fun S' Y' f bc eK eR eE a ha gF => ?_⟩
  · have : eps p x = 1 := by change Cheb.padicCyclotomicCharacter₂ p (toAbsoluteGalois p x) = 1; rw [x1, map_one]
    simp [eγ, ε, this]
  · rw [← B.ell_fixed, Subgroup.coe_mul, map_mul, x1, mul_one, B.ell_fixed, eγ]
    simpa [mul_assoc, Base.sign, ← E, hE, CharZero.eq_neg_self_iff] using B.ell_conj g (g * g)
  · rw [e, (D.FamilyExistence₇.reflect_at_one _ _ ((natDegree_poly ρ γ).trans (ZMod.card p).le)).1]
    exact root_sq hA hF hE eγ _ h0 h1
  have aF := S.K_le_F ha
  have sq : a * γ * a⁻¹ = a * g * a⁻¹ * (a * g * a⁻¹) := by rw [eγ, conj_mul]
  have m : a * γ * a⁻¹ ∈ S'.K := by rw [eK]; exact ⟨S.conj_mem_K aF γ.2, by rw [sq]; exact mul_mem gF gF⟩
  have r := ram _ bc.le S'.K_fixed a ha
  rw [← eR] at r
  rw [Subgroup.coe_mul, ← conj_mul]
  have gd := good_mul (good_up bc.le bc.c_eq m ((S.goodElt_conj aF).2 good)) r
  refine ⟨gd, fun ρ' h hA' => ?_⟩
  have e : (ρ'.poly ⟨_, m⟩).map f = ρ.poly (⟨a, ha⟩ * γ * ⟨a, ha⟩⁻¹) := congrArg (·.poly ⟨_, m⟩) (hA.baseChange _ _ _ bc ρ' h)
  rw [ρ.poly_mul_comm, inv_mul_cancel_left] at e
  simp only [← e, reflect_map, derivative_map, eval_one_map, ← RingHom.comp_apply] at h0 h1
  rw [inK_of_mem (K := S'.K.toSubgroup) gd.1, ← MulMemClass.mk_mul_mk S'.K.toSubgroup _ _ m (ramKer_le _ _ r), h.level _ _ (lev r)]
  refine root_sq hA' gF ?_ sq _ h0 h1
  rwa [eE, mul_mem_cancel_right (inv_mem (S.K_le_E ha)), mul_mem_cancel_left (S.K_le_E ha)]

end ArtinSoluble.L.Crys.CrystallineJets
