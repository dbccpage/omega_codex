import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.OrdinaryFamily
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.FlatFamily
section
open scoped Matrix Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar V van IsGeometricallyIrreducibleSet quotientKrullDim Pt)
open TotallyRealModularity.OrdinaryLocalFamily
open TotallyRealModularity.SerreNebentypus (eO eZ IsTeichmullerCharacter)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.NebentypusUnramifiedTwist
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def eW (w : G → ℤ_[l]ˣ) (E : Cf l) (g : G) : (OE E)ˣ := eU E g * Units.map (padicIntInclusion₂ E : ℤ_[l] →* OE E) (w g)

theorem coe_twistedCyclotomicUnit₂ (w : G → ℤ_[l]ˣ) (E : Cf l) (g : G) : (eW w E g : OE E) = eO w E g := rfl

theorem isHom_twistedCyclotomicUnit₂ {H : Subgroup G} {w : G → ℤ_[l]ˣ} (hw : IsHom H w) : IsHom H (eW w E) := fun a ha b hb => by
  simp only [eW, eU_map_mul, hw a ha b hb, map_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem twistedCyclotomic_eq_of_character_eq_one {w : G → ℤ_[l]ˣ} {g : G} (h : w g = 1) : eO w E g = integralCyclotomicChar E g := by
  have : eW w E g = eU E g := by simp [eW, h]
  rw [← coe_twistedCyclotomicUnit₂, this]; rfl

theorem eO_pow_sub_one_eq_one {w : G → ℤ_[l]ˣ} {g : G} (h : integralCyclotomicChar E g = 1) (hw : w g ^ (l - 1) = 1) : eO w E g ^ (l - 1) = 1 := by
  have h1 : eU E g = 1 := Units.ext h
  have h2 : eW w E g ^ (l - 1) = 1 := by rw [eW, h1, one_mul, ← map_pow, hw, map_one]
  rw [← coe_twistedCyclotomicUnit₂, ← Units.val_pow_eq_pow_val, h2, Units.val_one]

def dW (w : G → ℤ_[l]ˣ) {R : CompleteNoetherianLocalAlgebra E} (ρ : Rep 2 R.R) (g : G) : R.Rˣ :=
  Units.map (algebraMap (OE E) R.R : OE E →* R.R) (eW w E g) * Matrix.GeneralLinearGroup.det (ρ g)

theorem coe_twistedCyclotomicMulDet (w : G → ℤ_[l]ˣ) {R : CompleteNoetherianLocalAlgebra E} (ρ : Rep 2 R.R) (g : G) :
    (dW w ρ g : R.R) = algebraMap _ R.R (eO w E g) * (ρ g).val.det := rfl

theorem isHom_twistedCyclotomicMulDet {w : G → ℤ_[l]ˣ} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R} {H : Subgroup G} (hw : IsHom H w) (hρ : IsHom H ρ) :
    IsHom H (dW w ρ) := fun a ha b hb => by
  simp only [dW, isHom_twistedCyclotomicUnit₂ hw a ha b hb, hρ a ha b hb, map_mul]
  exact mul_mul_mul_comm _ _ _ _

def pu {R : CompleteNoetherianLocalAlgebra E} (d : G → R.Rˣ) (g : G) : R.Rˣ :=
  (unit_of R (principalSqrt_sub_one_mem R (((d g)⁻¹ : R.Rˣ) : R.R))).unit

theorem coe_sqrtInvUnit {R : CompleteNoetherianLocalAlgebra E} (d : G → R.Rˣ) (g : G) : (pu d g : R.R) = rt R (((d g)⁻¹ : R.Rˣ) : R.R) := rfl

theorem pu_sub_one_mem_ideal (h2 : l ≠ 2) {R : CompleteNoetherianLocalAlgebra E} {d : G → R.Rˣ} {g : G} (hm : (d g : R.R) - 1 ∈ maximalIdeal R.R)
    {I : Ideal R.R} (hI : (d g : R.R) - 1 ∈ I) : (pu d g : R.R) - 1 ∈ I :=
  rt_sub_one_mem_ideal h2 R (inv_sub _ hm) (inv_sub _ hI)

theorem pu_mul_pu_mul_eq_one (h2 : l ≠ 2) {R : CompleteNoetherianLocalAlgebra E} {d : G → R.Rˣ} {g : G} (hm : (d g : R.R) - 1 ∈ maximalIdeal R.R) :
    (pu d g : R.R) * pu d g * d g = 1 := by
  rw [coe_sqrtInvUnit, principalSqrt_mul_self h2 R (inv_sub _ hm), Units.inv_mul]

theorem isHom_pu (h2 : l ≠ 2) {R : CompleteNoetherianLocalAlgebra E} {d : G → R.Rˣ} {H : Subgroup G} (hd : IsHom H d)
    (hm : ∀ g ∈ H, (d g : R.R) - 1 ∈ maximalIdeal R.R) : IsHom H (pu d) := fun a ha b hb => Units.ext (by
  rw [Units.val_mul, coe_sqrtInvUnit, coe_sqrtInvUnit, coe_sqrtInvUnit, hd a ha b hb, mul_inv, Units.val_mul,
    principalSqrt_mul h2 R (inv_sub _ (hm a ha)) (inv_sub _ (hm b hb))])

theorem twistedCyclotomicMulDet_sub_one_mem_maximalIdeal {w : G → ℤ_[l]ˣ} {R : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρb : Rep 2 (kl l)} {ρ : Rep 2 R.R}
    (hρ : IsLift E H ρb (maximalIdeal R.R) ρ) (hres : ∀ g ∈ H, rs E (eO w E g) * (ρb g).val.det = 1) :
    ∀ g ∈ H, (dW w ρ g : R.R) - 1 ∈ maximalIdeal R.R := fun g hg => by
  have h1 : (rr R).mapMatrix (ρ g).val = (ρb g).val := by
    ext i j
    obtain ⟨o, a, b⟩ := hρ.red g hg i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← b]
    exact (residueMap_eq_iff_sub_mem_maximalIdeal R).2 a
  rw [← ker_residueMap, RingHom.mem_ker, map_sub, coe_twistedCyclotomicMulDet, map_mul, residueMap_algebraMap₃, RingHom.map_det, h1, hres g hg, map_one, sub_self]

theorem twistedCyclotomicMulDet_sub_one_mem_pow_near_one (fd : FiniteDimensional ℚ_[l] E) {w : G → ℤ_[l]ˣ} {R : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρ : Rep 2 R.R}
    (hw : IsOpenKernelHom H w) (hc : Cont H (maximalIdeal R.R) ρ) (N : ℕ) : ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ H →
      (dW w ρ g : R.R) - 1 ∈ maximalIdeal R.R ^ N := by
  obtain ⟨U, hU, h1⟩ := hc N
  obtain ⟨U', hU', h2⟩ := eps_cong R fd N
  obtain ⟨K, fK, hK⟩ := hw.2
  have hGK : ((Gal K : Subgroup G) : Set G) ∈ nhds (1 : G) :=
    (IntermediateField.fixingSubgroup_isOpen K).mem_nhds (one_mem _)
  refine ⟨U ∩ U' ∩ (Gal K : Subgroup G), Filter.inter_mem (Filter.inter_mem hU hU') hGK, fun g hg hH => ?_⟩
  have e := h1 g hg.1.1 hH
  have hdet : (ρ g).val.det - 1 ∈ maximalIdeal R.R ^ N := det_one_mem e
  have : (dW w ρ g : R.R) - 1 = (algebraMap _ R.R (integralCyclotomicChar E g) - 1) * (ρ g).val.det + ((ρ g).val.det - 1) := by
    rw [coe_twistedCyclotomicMulDet, twistedCyclotomic_eq_of_character_eq_one (hK g ⟨hH, hg.2⟩)]; ring
  rw [this]
  exact add_mem (Ideal.mul_mem_right _ _ (h2 g hg.1.2)) hdet

theorem twistedCyclotomicMulDet_sub_one_mem_detIdeal {w : G → ℤ_[l]ˣ} {H : Subgroup G} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R} {g : G} (hg : g ∈ H) :
    (dW w ρ g : R.R) - 1 ∈ SerreNebentypus.dI w H R ρ := Ideal.subset_span ⟨g, hg, rfl⟩

theorem retr : SerreNebentypus.T.Retr := by
  intro l _ w E F P ρb R ρ Z e h2 hT fdF hP fd hU hres hZ hk hI
  have hF : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := fdF }
  have hL := hU.1
  have hdm := twistedCyclotomicMulDet_sub_one_mem_maximalIdeal hL hres
  have hdc := twistedCyclotomicMulDet_sub_one_mem_pow_near_one fd hT.fz hL.cont
  have hpm : ∀ g, (pu (dW w ρ) g : R.R) - 1 ∈ maximalIdeal R.R := fun g => principalSqrt_sub_one_mem R _
  have hph : IsHom (loc F P) (pu (dW w ρ)) := isHom_pu h2 (isHom_twistedCyclotomicMulDet hT.fz.1 hL.hom) hdm
  have hp1 : pu (dW w ρ) 1 = 1 := by
    have := hph 1 (loc F P).one_mem 1 (loc F P).one_mem
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have hpc : ∀ N : ℕ, ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ loc F P → (pu (dW w ρ) g : R.R) - 1 ∈ maximalIdeal R.R ^ N := fun N => by
    obtain ⟨U, hU, h⟩ := hdc N
    exact ⟨U, hU, fun g hg hgH => pu_sub_one_mem_ideal h2 (hdm g hgH) (h g hg hgH)⟩
  obtain ⟨τ, hτ, -⟩ := hU.2 R (TensorProductLifting.tw ρ (pu (dW w ρ))) (tw_lift hL hph hpc hpm)
  have hτm : ∀ g ∈ loc F P, ∀ i j, τ ((ρ g).val i j) = (pu (dW w ρ) g : R.R) * (ρ g).val i j := fun g hg i j => by
    have h1 := congrArg (fun u : GL (Fin 2) R.R => u.val i j) (hτ g hg)
    simp only [push_val, tw_val, Matrix.smul_apply, smul_eq_mul] at h1
    exact h1
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have hφH : φ ∈ loc F P := LocalLiftingRing.B.frob_loc fdF hP hφ
  have hJ : van R Z ⊔ Ideal.span (Set.range fun _ : Unit => (pu (dW w ρ) φ : R.R) - 1) ≤ maximalIdeal R.R :=
    sup_le (van_le_max hZ.1) (Ideal.span_le.2 (by rintro _ ⟨_, rfl⟩; exact hpm φ))
  set J := van R Z ⊔ Ideal.span (Set.range fun _ : Unit => (pu (dW w ρ) φ : R.R) - 1) with hJd
  have hIH : ∀ σ ∈ Ine P ⊓ Gal F, σ ∈ loc F P := fun σ hσ => ⟨Ideal.inertia_le_stabilizer P hσ.1, hσ.2⟩
  have hine : ∀ σ ∈ Ine P ⊓ Gal F, (pu (dW w ρ) σ : R.R) - 1 ∈ van R Z := fun σ hσ =>
    pu_sub_one_mem_ideal h2 (hdm σ (hIH σ hσ)) (hI (twistedCyclotomicMulDet_sub_one_mem_detIdeal hσ))
  have hpJ : ∀ g ∈ loc F P, (pu (dW w ρ) g : R.R) - 1 ∈ J := fun g hg => mem_of_all hJ fun N => by
    obtain ⟨U, hU, h⟩ := hpc N
    obtain ⟨K, fK, hK⟩ := nhds_Gal hU
    obtain ⟨a, σ, u, hσ, hu, huK, rfl⟩ := (LocalLiftingRing.unr F P φ fdF hP hφ).1 K fK g hg
    have hσH := hIH σ hσ
    have h1 : (pu (dW w ρ) σ : R.R) - 1 ∈ J ⊔ maximalIdeal R.R ^ N := Ideal.mem_sup_left (Ideal.mem_sup_left (hine σ hσ))
    have h3 : (pu (dW w ρ) φ : R.R) - 1 ∈ J ⊔ maximalIdeal R.R ^ N :=
      Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨(), rfl⟩))
    have h4 : (pu (dW w ρ) u : R.R) - 1 ∈ J ⊔ maximalIdeal R.R ^ N := Ideal.mem_sup_right (h u (hK huK) hu)
    rw [hph _ ((loc F P).mul_mem hσH ((loc F P).pow_mem hφH a)) _ hu, hph _ hσH _ ((loc F P).pow_mem hφH a),
      hom_pow hph hp1 hφH a, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]
    exact one_mul_mem (one_mul_mem h1 (one_pow_mem h3 a)) h4
  let π : R.R →ₐ[OE E] (quotientCompleteLocal R J hJ).R := Ideal.Quotient.mkₐ (OE E) J
  have hπ : ∀ g ∈ loc F P, π (pu (dW w ρ) g : R.R) = 1 := fun g hg => by
    have : π ((pu (dW w ρ) g : R.R) - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hpJ g hg)
    rwa [map_sub, map_one, sub_eq_zero] at this
  have hu := (hU.2 (quotientCompleteLocal R J hJ) (push (π : R.R →+* _) ρ) (lift_push (𝔠 := maximalIdeal (quotientCompleteLocal R J hJ).R) hU.1 π fun r hr => map_max π hr)).unique
    (y₁ := π.comp τ) (y₂ := π) (fun g hg => Units.ext (by
      ext i j
      simp only [push_val]
      show π (τ _) = _
      rw [hτm g hg, map_mul, hπ g hg, one_mul]; rfl)) (fun _ _ => rfl)
  have hker : ∀ x, τ x - x ∈ J := fun x => Ideal.Quotient.eq.1 (DFunLike.congr_fun hu x)
  have hvan : van R ((fun y : Pt R => y.comp τ) '' Z) ≤ J := fun x hx => by
    have h1 : τ x ∈ van R Z := mem_van.2 fun y hy => mem_van.1 hx _ ⟨y, hy, rfl⟩
    have h5 : τ x - (τ x - x) = x := by ring
    rw [← h5]
    exact sub_mem (Ideal.mem_sup_left h1 : τ x ∈ J) (hker x)
  refine ⟨_, gIrr_image hZ τ, ?_, ?_, ?_⟩
  · have h3 := PolarisedDeformation.ca1.kd_le_kd_sup_span_add_card (I := van R Z) (fun _ : Unit => (pu (dW w ρ) φ : R.R) - 1) (fun _ => hpm φ)
    obtain ⟨n, hn⟩ := PolarisedDeformation.ca1.exists_nat_eq_kd_of_ne_top (A := R) (I := J) (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hJ)
    rw [← hJd, hn] at h3
    refine le_trans ?_ (PolarisedDeformation.ca1.quotientKrullDim_antitone hvan)
    rw [hn]
    have h4 : ((e + 2 : ℕ) : WithBot ℕ∞) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
      simpa using hk.trans h3
    have h5 : e + 2 ≤ n + 1 := by exact_mod_cast h4
    exact_mod_cast (by omega : e + 1 ≤ n)
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    refine mem_van.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 : (ρ g).val.map τ = (pu (dW w ρ) g : R.R) • (ρ g).val := by
      ext i j; exact hτm g hg i j
    have h3 : τ (ρ g).val.det = ((ρ g).val.map τ).det := (τ : R.R →+* R.R).map_det _
    have h4 : τ (algebraMap _ R.R (eO w E g) * (ρ g).val.det - 1) = 0 := by
      rw [map_sub, map_mul, AlgHom.commutes, map_one, h3, h1, Matrix.det_smul, Fintype.card_fin, pow_two, sub_eq_zero]
      have := pu_mul_pu_mul_eq_one h2 (hdm g hg)
      rw [coe_twistedCyclotomicMulDet] at this
      linear_combination this
    show y (τ _) = 0
    rw [h4, map_zero]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨ψ, hψ, hv⟩ := pt_char fd y hph hpc hpm
    refine ⟨y, hy, ψ, hψ, fun g hg => Units.ext (Subtype.ext ?_), fun g hg => ?_⟩
    · have h1 := mem_van.1 (hine g hg) y hy
      rw [map_sub, map_one, sub_eq_zero] at h1
      rw [hv g (hIH g hg), h1]; rfl
    · ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      show y (τ _) = _
      rw [hτm g hg, map_mul, hv g hg]

end TotallyRealModularity.NebentypusUnramifiedTwist
end
end
section
open scoped Matrix Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar V van IsGeometricallyIrreducibleSet quotientKrullDim Pt)
open TotallyRealModularity.OrdinaryLocalFamily
open TotallyRealModularity.SerreNebentypus (eO eZ IsTeichmullerCharacter)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.NebentypusUnramifiedTwist
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem residue_twistedCyclotomic_eq (A : CompleteNoetherianLocalAlgebra E) (i : ZMod l →+* kl l) (w : G → ℤ_[l]ˣ) (g : G) : rs E (eO w E g) = i (eZ w g) := by
  show rs E (integralCyclotomicChar E g * padicIntInclusion₂ E (w g : ℤ_[l])) = i (eb l g * PadicInt.toZMod (w g : ℤ_[l]))
  rw [map_mul, map_mul, residue_cyclotomic_eq_modCyclotomic A i, ← residueMap_algebraMap₃ A (padicIntInclusion₂ E _)]
  exact congrArg _ (residue_padicIntMap_eq_toZMod A i _)

theorem residue_twistedCyclotomic_mul_det_eq_one (A : CompleteNoetherianLocalAlgebra E) (i : ZMod l →+* kl l) {w : G → ℤ_[l]ˣ} {H : Subgroup G} {s : Rep 2 (ZMod l)}
    (h : ∀ g ∈ H, eZ w g * (s g).val.det = 1) : ∀ g ∈ H, rs E (eO w E g) * (push i s g).val.det = 1 := fun g hg => by
  have e1 : (push i s g).val.det = i (s g).val.det := (i.map_det _).symm
  rw [e1, residue_twistedCyclotomic_eq A i, ← map_mul, h g hg, map_one]

theorem not_dvd_mul (h5 : 5 ≤ l) {e : ℕ} (he : ¬ l ∣ e) : ¬ l ∣ e * (l - 1) := fun h => by
  rcases (Nat.Prime.dvd_mul Fact.out).1 h with h | h
  · exact he h
  · have := Nat.le_of_dvd (by omega) h
    omega

theorem locAOf : SerreNebentypus.T.LocAOf := by
  intro hKW hMin hRe l _ w E F P i s R ρ h5 hT hA fd hs hdet hU ⟨e, hle, hpe⟩
  have hl2 : l ≠ 2 := by omega
  have hres := residue_twistedCyclotomic_mul_det_eq_one R i hdet
  have hov : Over E (loc F P) (push i s) :=
    ⟨IsHom.push _ hs.1, TameTaylorWilesSystems.TameRingComponents.smooth_push_of_smooth _ (Kb.smooth_of_openKernel hs), fun g _ a b => ⟨((s g).val a b).val, by
      rw [map_natCast, ← map_natCast i, ZMod.natCast_zmod_val]; rfl⟩⟩
  have hpow : ∀ g ∈ Ine P ⊓ Gal F, push i s g ^ e = 1 := fun g hg => by
    have := congrArg (Matrix.GeneralLinearGroup.map i) (hpe g hg)
    simpa [push] using this
  have hIH : ∀ σ ∈ Ine P ⊓ Gal F, σ ∈ loc F P := fun σ hσ => ⟨Ideal.inertia_le_stabilizer P hσ.1, hσ.2⟩
  obtain ⟨σ, hσ, hσe⟩ := hMin l 2 e E F P _ (alg.self E fd) hA fd hle hov hpow
  obtain ⟨f, hf, -⟩ := hU.2 _ σ hσ
  let j : (alg.self E fd).R →ₐ[OE E] Ql l := Algebra.ofId (OE E) (Ql l)
  let y : Pt R := j.comp f
  have hy : ∀ g ∈ loc F P, Matrix.GeneralLinearGroup.map (y : R.R →+* Ql l) (ρ g) =
      Matrix.GeneralLinearGroup.map (j : (alg.self E fd).R →+* Ql l) (σ g) := fun g hg => by
    rw [← hf g hg]; rfl
  have hp : ∀ g ∈ Ine P ⊓ Gal F, (ρ g ^ e).val.map y = 1 := fun g hg => by
    have h1 : Matrix.GeneralLinearGroup.map (y : R.R →+* Ql l) (ρ g ^ e) = 1 := by
      rw [map_pow, hy g (hIH g hg), ← map_pow, hσe g hg, map_one]
    exact congrArg Units.val h1
  have htr : ∀ g ∈ Ine P ⊓ Gal F, ∃ o : OE E, y (ρ g).val.trace = (o : Ql l) := fun g hg =>
    ⟨(σ g).val.trace, by
      have h1 := congrArg Units.val (hy g (hIH g hg))
      have h2 : y (ρ g).val.trace = ((ρ g).val.map y).trace := tr_map (y : R.R →+* Ql l) _
      rw [h2]
      refine (congrArg Matrix.trace h1).trans ?_
      exact (tr_map (j : (alg.self E fd).R →+* Ql l) _).symm⟩
  obtain ⟨Z, hyZ, hZ, hk, hZp⟩ := hKW l 2 e E F P _ R ρ y hA fd (Nat.pos_of_ne_zero fun z => hle (z ▸ dvd_zero l)) hU hp htr
  have hIe : ∀ g ∈ Ine P ⊓ Gal F, ∀ a b, ((ρ g).val ^ e - 1) a b ∈ van R Z := fun g hg a b => mem_van.2 fun y' hy' => by
    have h1 := (hZp y' (fun r hr => (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 hr y') hy')) g hg).1
    have h2 := congrFun (congrFun h1 a) b
    simp only [Matrix.map_apply, Units.val_pow_eq_pow_val] at h2
    simp only [Matrix.sub_apply, map_sub, h2]
    simp [Matrix.one_apply, apply_ite y]
  have hI : SerreNebentypus.dI w (Ine P ⊓ Gal F) R ρ ≤ van R Z := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    have e1 : integralCyclotomicChar E g = 1 := Subtype.ext (LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hA.2.1 hA.2.2 hg.1)
    have h1 := twistedCyclotomicMulDet_sub_one_mem_maximalIdeal hU.1 hres g (hIH g hg)
    rw [coe_twistedCyclotomicMulDet] at h1
    show _ ∈ van R Z
    refine sc_one R (not_dvd_mul h5 hle) h1 ?_
    have e2 : (algebraMap (OE E) R.R (eO w E g)) ^ (l - 1) = 1 := by
      rw [← map_pow, eO_pow_sub_one_eq_one e1 (hT.ord g (hIH g hg)), map_one]
    rw [mul_pow, pow_mul' _ e (l - 1), e2, one_pow, one_mul, pow_mul]
    refine one_pow_mem ?_ _
    rw [← Matrix.det_pow]
    exact det_one_mem (hIe g hg)
  obtain ⟨Z₀, h1, h2, h3, h4⟩ := hRe l w E F P _ R ρ Z 3 hl2 hT hA.1 hA.2.1 fd hU hres hZ (by simpa using hk) hI
  refine ⟨Z₀, h1, by simpa using h2, h3, fun y₀ hy₀ g hg hsg => ?_⟩
  obtain ⟨y₁, hy₁, ψ, -, hψ1, hψ2⟩ := h4 y₀ hy₀
  have hb : push i s g = 1 := by rw [push, hsg, map_one]
  have hm := mat_one R hle (map_residue_eq_one_of_isLift hU.1 (hIH g hg) hb) (hIe g hg)
  have e1 : (ρ g).val.map y₁ = 1 := by
    ext a b
    have := mem_van.1 (hm a b) y₁ hy₁
    simp only [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    simp [this, Matrix.one_apply, apply_ite y₁]
  rw [hψ2 g (hIH g hg), hψ1 g hg, e1]
  simp

end TotallyRealModularity.NebentypusUnramifiedTwist
end
end
section
open scoped Matrix Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar V van IsGeometricallyIrreducibleSet quotientKrullDim Pt)
open TotallyRealModularity.OrdinaryLocalFamily
open TotallyRealModularity.SerreNebentypus (eO eZ IsTeichmullerCharacter)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.NebentypusUnramifiedTwist
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem rs_eO_mul_det_dl_eq_one (A : CompleteNoetherianLocalAlgebra E) (i : ZMod l →+* kl l) {w : G → ℤ_[l]ˣ} {H : Subgroup G} {r : Rep 2 (ZMod l)}
    (h : ∀ g ∈ H, (r g).val.det = eZ w g) : ∀ g ∈ H, rs E (eO w E g) * (KhareWintenbergerLifts.dl i r g).val.det = 1 := fun g hg => by
  have e1 : (KhareWintenbergerLifts.dl i r g).val.det = i ((r g)⁻¹.val).det := by
    have : (KhareWintenbergerLifts.dl i r g).val = (((r g)⁻¹.val)ᵀ).map i := rfl
    rw [this, ← Matrix.det_transpose ((r g)⁻¹.val), i.map_det]
    rfl
  have e2 : (r g).val.det * ((r g)⁻¹.val).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [e1, residue_twistedCyclotomic_eq A i, ← h g hg, ← map_mul, e2, map_one]

theorem locLOf : SerreNebentypus.T.LocLOf := by
  intro hFL hBR hBE hDE hRe hCr
  obtain ⟨C₁, hC₁⟩ := hFL 2 1
  obtain ⟨C₂, hC₂⟩ := hCr
  refine ⟨max (max C₁ C₂) 2, fun l _ w E F P i r R ρ hC fdF hP hl hdec fd lar hT hw hr hdet hord hU => ?_⟩
  have h1 : C₁ < l := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hC
  have h2 : C₂ < l := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hC
  have hl2 : l ≠ 2 := (lt_of_le_of_lt (le_max_right _ _) hC).ne'
  have t : At l F P := ⟨fdF, hP, hl⟩
  obtain ⟨⟨σ₀, hσ₀, cσ₀, dσ₀⟩, hdet1⟩ := hC₂ l F P i r h2 fdF hP hl hdec hr (fun g hg => by
    rw [hdet g ⟨Ideal.inertia_le_stabilizer P hg, hdec (Ideal.inertia_le_stabilizer P hg)⟩]
    simp [SerreNebentypus.eZ, hw g hg]) hord
  have sit : PerfectRingCohomology.UniversalLiftingRingData F P E _ R ρ := ⟨t, fd, lar, hU⟩
  obtain ⟨J, qJ, -⟩ := hBR 2 l F P E _ R ρ 1 sit
  have hpt : ∀ (x : Pt R) σ, IsPt (loc F P) ρ (x : R.R →+* Ql l) σ → (x ∈ V R J ↔ TameTaylorWilesSystems.Box 2 1 F P σ) :=
    fun x σ hx => qJ.pts x σ hx
  have hex : ∀ x : Pt R, ∃ σ, IsPt (loc F P) ρ (x : R.R →+* Ql l) σ := fun x =>
    ((ptInt l E R x fd).2.2 2 _ _ ρ hU.1).1
  have hlift : ∀ (x : Pt R) σ, IsPt (loc F P) ρ (x : R.R →+* Ql l) σ → σ ∈ Lifts (loc F P) (KhareWintenbergerLifts.dl i r) :=
    fun x σ hx => ((ptInt l E R x fd).2.2 2 _ _ ρ hU.1).2 σ hx
  have hbox0 : TameTaylorWilesSystems.Box 2 1 F P σ₀ := ⟨cσ₀, _, dσ₀, fun j _ a ha => by
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha
    have := b.2
    exact ⟨by positivity, by norm_cast; omega⟩⟩
  obtain ⟨y₀, py₀, -⟩ := (LocalLiftingRing.regIff alg l 2 E (loc F P) _ R ρ fd (LocalLiftingRing.goodLoc l F P Fact.out fdF hP) hU).1 σ₀ hσ₀
  have hZne : (V R J).Nonempty := ⟨y₀, (hpt y₀ σ₀ py₀).2 hbox0⟩
  have hZe : V R J = {y : Pt R | ∃ σ, IsPt (loc F P) ρ (y : R.R →+* Ql l) σ ∧ TameTaylorWilesSystems.Box 2 1 F P σ} := by
    ext x; obtain ⟨σ, hσ⟩ := hex x
    exact ⟨fun h => ⟨σ, hσ, (hpt x σ hσ).1 h⟩, fun ⟨σ', a, b⟩ => (hpt x σ' a).2 b⟩
  obtain ⟨hG, μ, hμ, hdR⟩ := hC₁ l E F P _ R ρ _ h1 t hdec fd hU hZe hZne
  have L := BreuilKisin.deformationRing_hypotheses_holds.L
  have hη : ∀ σ ∈ Lifts (loc F P) (KhareWintenbergerLifts.dl i r), TameTaylorWilesSystems.Box 2 1 F P σ → PadicHodge.D.dR 2 l F P σ (PerfectRingCohomology.eta l 2) := fun σ hσ hb => by
    have e1 := (L.uniq 2 l F P σ₀ _ _ t hσ₀.1 dσ₀).1 (hdR σ₀ hσ₀ hbox0)
    exact (L.uniq 2 l F P σ _ _ t hσ.1 (hdR σ hσ hb)).2 fun j hj => (e1 j hj).symm
  have hV : V R (van R (V R J)) = V R J := PolarisedDeformation.th3.V_van J
  have qD : IsQuot (loc F P) R ρ (PadicHodge.D.S F F P (PerfectRingCohomology.eta l 2)) (van R (V R J)) := by
    refine ⟨(Ideal.isRadical_iff_quotient_reduced _).1 fun r ⟨n, hn⟩ => PolarisedDeformation.ca1.mem_van.2 fun y hy =>
      eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact PolarisedDeformation.ca1.mem_van.1 hn y hy), PolarisedDeformation.th3.quotientEllTorsionFree_van _, fun x σ hx => ?_⟩
    change x ∈ V R (van R (V R J)) ↔ _
    rw [hV, hpt x σ hx]
    refine ⟨fun hb => ⟨hη σ (hlift x σ hx) hb, hb.1⟩, fun hs => ⟨hs.2, _, hs.1, fun j _ z hz => ?_⟩⟩
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hz
    have := b.2
    exact ⟨by positivity, by norm_cast; omega⟩
  have hPr : (van R (V R J)).IsPrime := PolarisedDeformation.ca1.van_prime hG
  have hB := hBE 2 l F P E _ R ρ J _ sit qJ qD
  have hk := hDE 2 l F P E _ R ρ _ _ sit qD _ ⟨⟨hPr, le_rfl⟩, fun _ h _ => h.2⟩
  have hdeg := deg_pos (l := l) fdF hP hl
  have hk6 : ((4 + 2 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim R (van R (V R J)) := by
    rw [hk, hB.1]
    have : 4 + 2 ≤ 2 ^ 2 + PerfectRingCohomology.deg l F P * (2 * (2 - 1) / 2) + 1 := by
      norm_num; omega
    exact_mod_cast this
  have hres := rs_eO_mul_det_dl_eq_one R i hdet
  have hIH : ∀ σ ∈ Ine P ⊓ Gal F, σ ∈ loc F P := fun σ hσ => ⟨Ideal.inertia_le_stabilizer P hσ.1, hσ.2⟩
  have hI : SerreNebentypus.dI w (Ine P ⊓ Gal F) R ρ ≤ van R (V R J) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    refine mem_van.2 fun y hy => ?_
    obtain ⟨σ, hσ⟩ := hex y
    have e1 := hdet1 σ (hlift y σ hσ) ((hpt y σ hσ).1 hy) g hg.1
    have e2 : y (ρ g).val.det = (gen σ g).val.det := by
      have := (y : R.R →+* Ql l).map_det (ρ g).val
      rw [← hσ g (hIH g hg)]
      exact this
    have e3 : y (algebraMap _ R.R (integralCyclotomicChar E g)) = eps l g := y.commutes _
    rw [twistedCyclotomic_eq_of_character_eq_one (hw g hg.1), map_sub, map_mul, map_one, e2, e3, e1, sub_self]
  obtain ⟨Z₀, g0, k0, d0, c0⟩ := hRe l w E F P _ R ρ _ 4 hl2 hT fdF hP fd hU hres hG hk6 hI
  refine ⟨Z₀, g0, by simpa using k0, d0, ?_⟩
  have hJZ : J ≤ van R Z₀ := fun r hr => mem_van.2 fun y hy => by
    obtain ⟨y₁, hy₁, ψ, hψ, hu, he⟩ := c0 y hy
    obtain ⟨σ₁, p₁⟩ := hex y₁
    obtain ⟨σ₂, p₂⟩ := hex y
    have hb : TameTaylorWilesSystems.Box 2 1 F P σ₂ := box_twist t (hlift _ _ p₂).1 (hlift _ _ p₁).1 hψ hu (fun g hg => by
      rw [← p₂ g hg, ← p₁ g hg]; exact he g hg) ((hpt y₁ σ₁ p₁).1 hy₁)
    exact (hpt y σ₂ p₂).2 hb hr
  intro y hy σ hσ
  exact (hpt y σ hσ).1 fun r hr => hy (hJZ hr)

end TotallyRealModularity.NebentypusUnramifiedTwist
end
end
section
namespace TotallyRealModularity.SerreNebentypus
theorem retr : T.Retr := NebentypusUnramifiedTwist.retr
theorem locAOf : T.LocAOf := NebentypusUnramifiedTwist.locAOf
theorem locLOf : T.LocLOf := NebentypusUnramifiedTwist.locLOf
end TotallyRealModularity.SerreNebentypus
end
