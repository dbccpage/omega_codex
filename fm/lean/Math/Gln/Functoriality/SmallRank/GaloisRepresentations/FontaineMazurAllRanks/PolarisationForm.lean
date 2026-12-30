import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.InvariantForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Polarisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ChoiceOfFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.ResidualHypothesis
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.IntertwiningFormSchur
open PolarisedDeformation DworkFamily

variable {n p : ℕ} [Fact p.Prime]

lemma conj_mem_gal_of_cm₅ {F : Fld} [NumberField F] [IsCMField F] {s g : G} (hs : s ∈ Gal (kp F)) (ho : s ∉ Gal F)
    (hg : g ∈ Gal F) : s * g * s⁻¹ ∈ Gal F := by
  have le : Gal F ≤ Gal (kp F) := Gal_anti inf_le_left
  have h1 : s * g ∉ Gal F := fun h => ho (by simpa using mul_mem h (inv_mem hg))
  have h2 : s⁻¹ ∉ Gal F := fun h => ho (by simpa using inv_mem h)
  exact AutomorphyLifting.X.HodgeTatePolarisationCM.two_cm F (mul_mem hs (le hg)) (inv_mem hs) h1 h2

theorem exA {F : Fld} [NumberField F] [IsCMField F] (hn : 0 < n) {r : Rep n (Ol p)} (hr : IsHom (Gal F) r)
    (hp : Pol (kp F) F (eps p) (gen r)) (hi : Irr (Gal F) (gen r)) {s : G} (hs : s ∈ Gal (kp F)) (ho : s ∉ Gal F) :
    ∃ A : GL (Fin n) (Ql p), ∀ g ∈ Gal F,
      eps p g ^ (n - 1) • ((gen r (s * g * s⁻¹)).val * A.val * (gen r g).valᵀ) = A.val := by
  have hh : IsHom (Gal F) (gen r) := hr.gen
  have nm : ∀ g ∈ Gal F, s * g * s⁻¹ ∈ Gal F := fun g hg => conj_mem_gal_of_cm₅ hs ho hg
  have nm' : ∀ g ∈ Gal F, s⁻¹ * g * s ∈ Gal F := fun g hg => by
    simpa using conj_mem_gal_of_cm₅ (inv_mem hs) (fun h => ho (by simpa using inv_mem h)) hg
  let c : G → (Ql p)ˣ := fun g => Units.mk0 (eps p g ^ (n - 1)) (pow_ne_zero _ (AutomorphicRepresentationsGL.eps_ne g))
  have c2 : ∀ a b, c (a * b) = c a * c b := fun a b => Units.ext (by simp [c, GaloisComparison.eps_mul, mul_pow])
  have h1 : IsHom (Gal F) (fun g => ReductionRationality.sc n (c g) * gen r (s * g * s⁻¹)) := fun a ha b hb => by
    have e : s * (a * b) * s⁻¹ = (s * a * s⁻¹) * (s * b * s⁻¹) := by group
    simp only [e, hh _ (nm a ha) _ (nm b hb), c2]
    apply Units.ext
    simp [ReductionRationality.sc, smul_smul, mul_assoc, Units.val_mul, mul_comm]
  have h2 : IsHom (Gal F) (fun g => ReductionRationality.tI (gen r g)) := fun a ha b hb => by
    simp only [hh a ha b hb, ReductionRationality.inverseTranspose_mul₈]
  have tr : ∀ g ∈ Gal F, (ReductionRationality.sc n (c g) * gen r (s * g * s⁻¹)).val.trace =
      (ReductionRationality.tI (gen r g)).val.trace := fun g hg => by
    have := hp s hs ho g hg
    simp only [ReductionRationality.sc, ReductionRationality.tI, Units.val_mul, Units.val_mk, smul_mul_assoc, one_mul, Matrix.trace_smul,
      Matrix.trace_transpose]
    rw [← hh.inv hg]
    simpa [c] using this
  obtain ⟨X, hX⟩ := brauer_nesbitt hn h1 h2 (ReductionRationality.irr_conj hi nm' c) (ReductionRationality.irreducible_inverseTranspose hn hh hi) tr
  refine ⟨X⁻¹, fun g hg => ?_⟩
  have e' : ReductionRationality.sc n (c g) * gen r (s * g * s⁻¹) = X⁻¹ * ReductionRationality.tI (gen r g) * X := by
    have := hX g hg
    simp only at this
    rw [this]; group
  have e := congrArg Units.val e'
  simp only [ReductionRationality.sc, Units.val_mul, smul_mul_assoc, one_mul] at e
  have e3 : eps p g ^ (n - 1) • (gen r (s * g * s⁻¹)).val = X⁻¹.val * (ReductionRationality.tI (gen r g)).val * X.val := e
  have e4 : X.val * X⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e5 : (ReductionRationality.tI (gen r g)).val * (gen r g).valᵀ = 1 := inv_tr _
  rw [← smul_mul_assoc, ← smul_mul_assoc, e3, Matrix.mul_assoc (X⁻¹.val * _), e4, Matrix.mul_one, Matrix.mul_assoc,
    e5, Matrix.mul_one]

def ec (p : ℕ) [Fact p.Prime] (g : G) : kl p := ZMod.castHom (dvd_refl p) (kl p) (modCyclotomicCharacter p g : ZMod p)

lemma ec_ne_zero (g : G) : ec p g ≠ 0 := (_root_.map_ne_zero _).2 (modCyclotomicCharacter p g).ne_zero

local instance : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl

lemma frobenius_ec_pow_prime_pow (a : ℕ) (g : G) : ec p g ^ (p ^ a) = ec p g := by
  have : Fact p.Prime := inferInstance
  rw [ec, ← map_pow, ZMod.pow_card_pow]

lemma Om_modCyclotomicCharacter (g : G) : ActsOnRootsOfUnityByPow p g (modCyclotomicCharacter p g : ZMod p) := fun _ hz => modCyclotomicCharacter_spec₂ g hz

lemma natCast_val_eq_ec_of_Om {g : G} {b : ZMod p} (h : ActsOnRootsOfUnityByPow p g b) : ((b.val : ℕ) : kl p) = ec p g := by
  rw [ReductionRationality.cast_val, ec, ReductionRationality.actsOnRootsOfUnityByPow_unique₂ h (Om_modCyclotomicCharacter g)]

theorem exBar {H : Subgroup G} (hn : 0 < n) {r : Rep n (Ol p)} {s : G} (A : GL (Fin n) (Ql p))
    (hA : ∀ g ∈ H, eps p g ^ (n - 1) • ((gen r (s * g * s⁻¹)).val * A.val * (gen r g).valᵀ) = A.val) :
    ∃ B : Matrix (Fin n) (Fin n) (kl p), B ≠ 0 ∧
      Sol H (fun g => ec p g ^ (n - 1)) (fun g => red r (s * g * s⁻¹)) (red r) B ∧
      (A.valᵀ = A.val → Bᵀ = B) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set J := A.val with hJ
  have d : J ≠ 0 := fun e => Matrix.GeneralLinearGroup.det_ne_zero A (by rw [← hJ, e, Matrix.det_zero])
  obtain ⟨⟨a, b⟩, -, m⟩ := Finset.univ.exists_max_image (fun x : Fin n × Fin n => ‖J x.1 x.2‖) Finset.univ_nonempty
  have j0 : J a b ≠ 0 := fun e => d (by
    rw [show J = 0 from Matrix.ext fun i j => norm_le_zero_iff.1 (by simpa [e] using m (i, j) (by simp))])
  let J0 : Matrix (Fin n) (Fin n) (Ol p) := Matrix.of fun i j => ⟨J i j / J a b, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    rw [norm_div]; exact div_le_one_of_le₀ (m (i, j) (by simp)) (norm_nonneg _))⟩
  have e0 : (algebraMap (Ol p) (Ql p)).mapMatrix J0 = (J a b)⁻¹ • J := by
    ext i j; simp [J0, div_eq_inv_mul]
  have inj : Function.Injective ((algebraMap (Ol p) (Ql p)).mapMatrix (m := Fin n)) :=
    fun _ _ h => Matrix.map_injective Subtype.val_injective h
  let rr := (IsLocalRing.residue (Ol p)).mapMatrix (m := Fin n)
  refine ⟨rr J0, fun e => ?_, fun g hg => ?_, fun hs => ?_⟩
  · have := congrFun (congrFun e a) b
    have e1 : J0 a b = 1 := Subtype.ext (div_self j0)
    simp [rr, e1] at this
  · obtain ⟨x, x1, x2⟩ := eps_res (l := p) g
    have q : x ^ (n - 1) • ((r (s * g * s⁻¹)).val * J0 * (r g).valᵀ) = J0 := inj (by
      have t : (algebraMap (Ol p) (Ql p)).mapMatrix ((r g).valᵀ) = (gen r g).valᵀ := by
        ext i j; rfl
      have t' : (algebraMap (Ol p) (Ql p)).mapMatrix ((r (s * g * s⁻¹)).val) = (gen r (s * g * s⁻¹)).val := by
        ext i j; rfl
      have sm : ∀ M : Matrix (Fin n) (Fin n) (Ol p), (algebraMap (Ol p) (Ql p)).mapMatrix (x ^ (n - 1) • M) =
          eps p g ^ (n - 1) • (algebraMap (Ol p) (Ql p)).mapMatrix M := fun M => by
        ext i j
        simp [← x1]
      rw [sm, map_mul, map_mul, t, t', e0, Matrix.mul_smul, Matrix.smul_mul, smul_comm]
      exact congrArg _ (hA g hg))
    have q' := congrArg rr q
    have sm : ∀ M : Matrix (Fin n) (Fin n) (Ol p), rr (x ^ (n - 1) • M) = ec p g ^ (n - 1) • rr M := fun M => by
      ext i j
      simp [rr, ec, ← x2]
    rw [sm, map_mul, map_mul] at q'
    refine Eq.trans ?_ q'
    have t : rr ((r g).valᵀ) = (red r g).valᵀ := by ext i j; rfl
    have t' : rr ((r (s * g * s⁻¹)).val) = (red r (s * g * s⁻¹)).val := by ext i j; rfl
    rw [t, t']
  · ext i j
    have := congrFun (congrFun hs i) j
    simp only [Matrix.transpose_apply] at this
    simp [rr, J0, this]

end DworkFamily.FontaineMazurAllRanks.IntertwiningFormSchur
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.IntertwiningFormSchur
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X

variable {n p : ℕ} [Fact p.Prime]

local instance : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl

def residualCharacter (ψ : G → (Ol p)ˣ) (g : G) : (kl p)ˣ := Units.map (residue (Ol p)).toMonoidHom (ψ g)

lemma psb_val_eq_residue (ψ : G → (Ol p)ˣ) (g : G) : (residualCharacter ψ g : kl p) = residue (Ol p) (ψ g : Ol p) := rfl

lemma psb_cyclotomic_relation {ψ : G → (Ol p)ˣ} {g h : G} {m : ℕ}
    (e : eps p g ^ m * (((ψ g : Ol p) : Ql p) * ((ψ h : Ol p) : Ql p)) = 1) :
    ec p g ^ m * ((residualCharacter ψ g : kl p) * (residualCharacter ψ h : kl p)) = 1 := by
  obtain ⟨x, x1, x2⟩ := eps_res (l := p) g
  have e1 : x ^ m * ((ψ g : Ol p) * (ψ h : Ol p)) = 1 := Subtype.ext (by
    simpa [← x1] using e)
  have := congrArg (residue (Ol p)) e1
  simpa [psb_val_eq_residue, ec, x2] using this

lemma inv_val {y x : GL (Fin n) (kl p)} {u : kl p} (u0 : u ≠ 0) (h : y.val = u • x.val) :
    y⁻¹.val = u⁻¹ • x⁻¹.val := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [h, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ u0, one_smul, ← Units.val_mul, mul_inv_cancel,
    Units.val_one]

lemma polarisation_solves_residual_equation {N : ℕ} {H : Subgroup G} {r : Rep n (Ol p)} {ψ : G → (Ol p)ˣ} {s : G} (hn : 0 < n) (hN : n < N)
    (hψ : ∀ g ∈ H, eps p g ^ (N - n - 1) * (((ψ g : Ol p) : Ql p) * ((ψ (s * g * s⁻¹) : Ol p) : Ql p)) = 1)
    {J : GL (Fin n) (kl p)}
    (hJ : ∀ g ∈ H, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b → ((b.val : ℕ) : kl p) ^ (N - 2) •
      (red (TensorProductLifting.tw r ψ) (s * g * s⁻¹)).val = J.val * ((red (TensorProductLifting.tw r ψ) g)⁻¹.val)ᵀ * J⁻¹.val) :
    Sol H (fun g => ec p g ^ (n - 1)) (fun g => red r (s * g * s⁻¹)) (red r) J.val := fun g hg => by
  have h := hJ g hg _ (Om_modCyclotomicCharacter g)
  have hu := InitialDataFieldChoice.red_tw_val r ψ g
  have hv := InitialDataFieldChoice.red_tw_val r ψ (s * g * s⁻¹)
  have hi := inv_val (InitialDataFieldChoice.res_ne (ψ g)) hu
  rw [natCast_val_eq_ec_of_Om (Om_modCyclotomicCharacter g), hv, hi] at h
  set u := residue (Ol p) (ψ g : Ol p) with hu'
  set v := residue (Ol p) (ψ (s * g * s⁻¹) : Ol p) with hv'
  set R' := (red r (s * g * s⁻¹)).val
  set R := red r g
  have hc : ec p g ^ (N - n - 1) * (u * v) = 1 := psb_cyclotomic_relation (hψ g hg)
  have ee : ec p g ^ (N - 2) = ec p g ^ (N - n - 1) * ec p g ^ (n - 1) := by
    rw [← pow_add]; congr 1; omega
  have h2 := congrArg (· * (J.val * R.valᵀ)) h
  beta_reduce at h2
  have h3 : J⁻¹.val * (J.val * R.valᵀ) = R.valᵀ := by
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have l : (ec p g ^ (N - 2) • v • R') * (J.val * R.valᵀ) = (ec p g ^ (N - 2) * v) • (R' * J.val * R.valᵀ) := by
    rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  have rr : (J.val * (u⁻¹ • R⁻¹.val)ᵀ * J⁻¹.val) * (J.val * R.valᵀ) = u⁻¹ • J.val := by
    rw [Matrix.mul_assoc _ (J⁻¹.val), h3, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      inv_tr, Matrix.mul_one]
  rw [l, rr] at h2
  have h4 := congrArg (u • ·) h2
  beta_reduce at h4
  rw [smul_smul, smul_smul, mul_inv_cancel₀ (InitialDataFieldChoice.res_ne (ψ g)), one_smul] at h4
  refine Eq.trans ?_ h4
  show ec p g ^ (n - 1) • _ = _
  congr 1
  rw [ee]
  calc ec p g ^ (n - 1) = (ec p g ^ (N - n - 1) * (u * v)) * ec p g ^ (n - 1) := by rw [hc, one_mul]
    _ = _ := by ring

end DworkFamily.FontaineMazurAllRanks.IntertwiningFormSchur

namespace DworkFamily.FontaineMazurAllRanks
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X IntertwiningFormSchur

theorem residualTwistRationalModel_holds : ResidualTwistRationalModel := by
  intro N n p f a _ F _ _ L r ψ h3 hN hp2 hnp ha haf h2 hpw hFL fd rep pol sym fixr hψ1 hψ ok
  have hn : 0 < n := by omega
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  have le : Gal L ≤ Gal F := Gal_anti hFL
  have hom : IsHom (Gal F) r := rep.1
  have homb : IsHom (Gal L) (red r) := fun x hx y hy => by
    simp only [red, hom x (le hx) y (le hy), map_mul]
  have irrL : Irr (Gal L) (red r) := fun V hV => ok.irr V fun x hx v hv => by
    rw [InitialDataFieldChoice.red_tw_val, Matrix.smul_mulVec]
    exact V.smul_mem _ (hV x hx v hv)
  have irrF : Irr (Gal F) (red r) := fun V hV => irrL V fun x hx v hv => hV x (le hx) v hv
  have irrG : Irr (Gal F) (gen r) :=
    ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.lat n p F inferInstance).2 (Gal F) r r hom hom ⟨1, fun g _ => by simp⟩).2 irrF
  have hd1 : n * (p ^ a - 1) ∣ p ^ f - 1 := Dvd.dvd.trans ⟨4 * n, by ring⟩ hpw
  have hd2 : 2 * (p ^ a - 1) ∣ p ^ f - 1 := Dvd.dvd.trans ⟨2 * n ^ 2, by ring⟩ hpw
  have hc0 : ∀ g ∈ Gal L, ec p g ^ (n - 1) ≠ 0 := fun g _ => pow_ne_zero _ (ec_ne_zero g)
  have core : Even n → ∀ s ∈ Gal (kp L), s ∉ Gal L → GreenbergWilesCohomology.Conj s →
      ∃ B : Matrix (Fin n) (Fin n) (kl p), IsUnit B.det ∧ Bᵀ = B ∧ C.Fix (p ^ a) B ∧
        Sol (Gal L) (fun g => ec p g ^ (n - 1)) (fun g => red r (s * g * s⁻¹)) (red r) B := by
    intro ev s hs ho hc
    have sF : s ∈ Gal (kp F) := kb.conj_mem hc
    have oF : s ∉ Gal F := AutomorphyLifting.X.HodgeTatePolarisationCM.complexConj_not_mem_gal_of_isCMField₂ F hc
    obtain ⟨A, hA⟩ := exA hn hom pol irrG sF oF
    obtain ⟨B, b0, bs, bt⟩ := exBar hn A hA
    have bt' := bt (sym ev s sF hc A hA)
    have bL : Sol (Gal L) (fun g => ec p g ^ (n - 1)) (fun g => red r (s * g * s⁻¹)) (red r) B :=
      fun g hg => bs g (le hg)
    have ub := unit_of_sol hc0 irrL b0 bL
    have fS := sol_frob (p := p) (a := a) (fun g _ => by rw [← pow_mul, mul_comm, pow_mul, frobenius_ec_pow_prime_pow])
      (fun g hg => fixr g (le hg)) (fun g hg => fixr _ (conj_mem_gal_of_cm₅ sF oF (le hg))) bL
    obtain ⟨b, hb⟩ := sol_uniq hn hc0 irrL bL fS ub
    obtain ⟨t, t0, ht⟩ := frob_scale ha b0 hb
    refine ⟨t • B, ?_, ?_, ht, fun g hg => ?_⟩
    · rw [Matrix.det_smul]
      exact (IsUnit.mk0 _ (pow_ne_zero _ t0)).mul ub
    · rw [Matrix.transpose_smul, bt']
    · have := bL g hg
      simp only at this ⊢
      conv_rhs => rw [← this]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      rw [smul_comm]
  have uniq : Even n → ∀ s ∈ Gal (kp L), s ∉ Gal L → GreenbergWilesCohomology.Conj s → ∀ Jm : GL (Fin n) (kl p),
      (∀ g ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b →
        ((b.val : ℕ) : kl p) ^ (N - 2) • (red (TensorProductLifting.tw r ψ) (s * g * s⁻¹)).val =
          Jm.val * ((red (TensorProductLifting.tw r ψ) g)⁻¹.val)ᵀ * Jm⁻¹.val) →
      ∃ (B : Matrix (Fin n) (Fin n) (kl p)) (c : kl p), c ≠ 0 ∧ IsUnit B.det ∧ Bᵀ = B ∧ C.Fix (p ^ a) B ∧
        Jm.val = c • B := by
    intro ev s hs ho hc Jm hJ
    obtain ⟨B, u, bt, bf, bs⟩ := core ev s hs ho hc
    obtain ⟨c, hc'⟩ := sol_uniq hn hc0 irrL bs (polarisation_solves_residual_equation hn hN (hψ s hs ho) hJ) u
    refine ⟨B, c, ?_, u, bt, bf, hc'⟩
    rintro rfl
    have := Matrix.GeneralLinearGroup.det_ne_zero Jm
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    apply Matrix.GeneralLinearGroup.det_ne_zero Jm
    rw [hc', zero_smul, Matrix.det_zero]
  refine ⟨ok.hom, ok.sm, ⟨red r, residualCharacter ψ, homb, fun g hg => fix_mono (fixr g (le hg)) haf,
    fun g _ => InitialDataFieldChoice.red_tw_val r ψ g, fun g hg => ?_⟩, ok.irr, ok.pol, ?_, ?_⟩
  · exact root_fix hn ha (Matrix.GeneralLinearGroup.det_ne_zero _) (det_fix (fixr g (le hg))) hd1
  · intro ev s hs ho hc Jm hJ
    obtain ⟨B, c, -, -, bt, -, e⟩ := uniq ev s hs ho hc Jm hJ
    rw [e, Matrix.transpose_smul, bt]
  · intro ev s hs ho hc Jm hJ μ hμ
    obtain ⟨B, c, c0, u, -, bf, e⟩ := uniq ev s hs ho hc Jm hJ
    rw [e, smul_smul] at hμ ⊢
    exact det_sq ev ha haf hd2 bf u (mul_ne_zero μ.ne_zero c0) hμ

end DworkFamily.FontaineMazurAllRanks
end
end
