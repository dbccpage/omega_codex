import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
section

open scoped TensorProduct Matrix Classical
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W Ideal Matrix

namespace BreuilKisin.DeRhamFieldPoint
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem trans_abs {R : Type} [CommRing R] {t u : R} (ht : t ∈ nonZeroDivisors R) (g : R →+* R)
    (hg : g t = u * t) {P Q P' P₂ ρ ρ' r : Matrix (Fin n) (Fin n) R} {c d : ℕ}
    (h : P * Q = t ^ c • 1) (h1 : ρ * P.map g = P * r) (h2 : ρ' * P'.map g = P' * r)
    (h3 : ρ * P₂.map g = u ^ d • P₂) :
    ρ' * (P' * (Q * P₂)).map g = u ^ (c + d) • (P' * (Q * P₂)) := by
  have e : r * (Q * P₂).map g = u ^ (c + d) • (Q * P₂) := by
    refine GaloisInvariantsOfPeriods.left_cancel (pow_mem ht c) h ?_
    have e1 : (t ^ c • P₂).map g = (u ^ c * t ^ c) • P₂.map g := by
      ext i j; simp [hg, mul_pow]
    rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc P Q, h, Matrix.smul_mul, Matrix.one_mul, e1, Matrix.mul_smul, h3,
      smul_smul, smul_smul]
    congr 1; ring
  rw [Matrix.map_mul, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, e, Matrix.mul_smul]

theorem inv_abs {R : Type} [CommRing R] {t : R} (ht : t ∈ nonZeroDivisors R)
    {P Q P' Q' P₂ Q₂ : Matrix (Fin n) (Fin n) R} {c c' d : ℕ}
    (h : P * Q = t ^ c • 1) (h' : P' * Q' = t ^ c' • 1) (h2 : P₂ * Q₂ = t ^ d • 1) :
    P' * (Q * P₂) * (Q₂ * P * Q') = t ^ (d + c + c') • 1 := by
  have : P' * (Q * P₂) * (Q₂ * P * Q') = P' * (Q * ((P₂ * Q₂) * P)) * Q' := by
    simp only [Matrix.mul_assoc]
  rw [this, h2, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, GaloisInvariantsOfPeriods.swap (pow_mem ht c) h]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h', smul_smul, pow_add]

section
variable {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
  (x : A →ₐ[ℤ_[p]] A')
theorem map_mul_map_eq_tB_pow_smul_one {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} {c : ℕ}
    (h : P * Q = tB p A ^ c • (1 : Matrix (Fin n) (Fin n) _)) :
    P.map (mx x).B * Q.map (mx x).B = tB p A' ^ c • (1 : Matrix (Fin n) (Fin n) _) := by
  rw [← Matrix.map_mul, h]
  ext i j
  by_cases e : i = j <;> simp [e, coeffMap_period_t, Matrix.one_apply]
theorem map_act {C : Type} [CommRing C] (f : C →+* A) (g : Γ p) (ρ : Matrix (Fin n) (Fin n) C)
    (P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) :
    (ρ.map ((aB A).comp f) * P.map (gB A g)).map (mx x).B =
      ρ.map ((aB A').comp (x.toRingHom.comp f)) * (P.map (mx x).B).map (gB A' g) := by
  rw [Matrix.map_mul]
  congr 1
  · ext i j; exact GaloisInvariantsOfPeriods.B_a (mx x) _
  · ext i j; exact coeffMap_galois_comm x g _
end

theorem rep_of {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ}
    {o : OE E →ₐ[ℤ_[p]] OE E'} {δ : Dat lam o} {H N : Subgroup (Γ p)} {ρ} (ho : IsOpen (H : Set (Γ p)))
    (h : Hom H ρ) (hN : GalOn δ N ρ) : IsRepL H (toL ρ) :=
  isRepL_of ho h fun k => by
    obtain ⟨U, a, b⟩ := hN.cont k
    exact ⟨U ⊓ N, a.inter hN.op, fun g hg _ => b g hg.1 hg.2⟩

theorem up {H N : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) (le : N ≤ H) (d : DeR N ρ) :
    DeR H ρ ∧ ∀ γ M, HasHT H ρ γ M ↔ HasHT N ρ γ M := by
  have h1 := ((local_admissibility_laws p).desc n H N ρ le h).1 d
  refine ⟨h1, fun γ M => ?_⟩
  simpa using (((local_admissibility_laws p).res n H N ρ ρ 1 1 d.1.1 (fun g hg => by simpa using le hg)
    (fun g _ => by simp)).2.2.2.1 ((local_admissibility_laws p).hodgeTateOfDeRham n H ρ h1)).2 γ M
end
end BreuilKisin.DeRhamFieldPoint

namespace BreuilKisin
open DeRhamFieldPoint
theorem fPt (p : ℕ) [Fact p.Prime] : T.FPt p := by
  intro E E' _ le n H ρ x δ' ρ' ho fin act hom gal
  have R := real' (bdRPlusProperties_holds p) W.crysMax (local_admissibility_laws p)
  have ry := rep_of ho hom gal
  have rx := rep_of ho x.hom x.gal
  obtain ⟨-, dy, wy⟩ := R n E E' le x.lam δ' x.N ρ' fin gal
  obtain ⟨-, dx, wx⟩ := R n E E le_rfl x.lam x.δ x.N ρ ‹_› x.gal
  obtain ⟨dy', hy⟩ := up ry x.le dy
  obtain ⟨-, hx⟩ := up rx x.le dx
  refine ⟨ry, dy', fun γ M h => ?_, fun H' hH' h => ?_⟩
  · let σ : Sg E := (γ⁻¹ : Γ p).toAlgHom.comp E.val
    have hσ : ∀ a : E, γ (σ a) = a := fun a => γ.apply_symm_apply _
    have e := Multiset.ext.2 fun i => ((hx γ M).1 h i).trans (wx γ σ hσ i).symm
    exact (hy γ M).2 (e ▸ wy γ σ hσ)
  · obtain ⟨F, hF, P₂, Q₂, c, d, finF, h1, h2⟩ := (W.crysMax n E H' ρ ‹_› h.1).1 h
    have finL : FiniteDimensional ℚ_[p] (E' ⊔ F : PadicCoeffField p) := IntermediateField.finiteDimensional_sup _ _
    have hM := max _ (nat.fin _ finL).1
    let a : OE E' →ₐ[ℤ_[p]] OE (E' ⊔ F) := inc le_sup_left
    let b : OE F →ₐ[ℤ_[p]] OE (E' ⊔ F) := inc le_sup_right
    let o : OE E →ₐ[ℤ_[p]] OE (E' ⊔ F) := a.comp (inc le)
    refine (W.crysMax n E' H' ρ' fin ⟨h.1.1, fun a ha b hb => ry.2.1 a (hH' ha) b (hH' hb),
      ry.2.2.mono hH'⟩).2 ⟨E' ⊔ F, le_sup_left, _, _, _, x.δ.c + d, finL,
        inv_abs hM.t_nzd (map_mul_map_eq_tB_pow_smul_one o x.δ.PQ) (map_mul_map_eq_tB_pow_smul_one a δ'.PQ) (map_mul_map_eq_tB_pow_smul_one b h1), fun g hg => ?_⟩
    refine trans_abs hM.t_nzd (gB _ g) (hM.t_σ g) (map_mul_map_eq_tB_pow_smul_one o x.δ.PQ)
      (ρ := (ρ g).val.map ((aB _).comp o.toRingHom)) (r := (x.r g).val.map (mx o).B) ?_ ?_ ?_
    · refine (map_act o (RingHom.id _) g _ _).symm.trans ?_
      exact (congrArg (·.map (mx o).B) (x.act g (hH' hg))).trans Matrix.map_mul
    · refine (map_act a (RingHom.id _) g _ _).symm.trans ?_
      refine ((congrArg (·.map (mx a).B) (act g (hH' hg))).trans Matrix.map_mul).trans ?_
      congr 1
      ext i j; exact mx_B_mx_B_eq_comp _ _ _
    · refine (map_act b (inc hF).toRingHom g _ _).symm.trans ?_
      refine (congrArg (·.map (mx b).B) (h2 g hg)).trans ?_
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow]
      exact congrArg (· ^ d * _) (GaloisInvariantsOfPeriods.B_i (mx b) _)
end BreuilKisin
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal Matrix

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace BreuilKisin.LimitsOfData
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem xi_pow_dvd_of_xB_pow_dvd_aD (h : ℕ) (r : Ainf p) (e : xiBdRPlus p ^ h ∣ aD p r) : xi p ^ h ∣ r := by
  induction h generalizing r with
  | zero => simp
  | succ h ih =>
    obtain ⟨r, rfl⟩ := xi_dvd_of_xi_dvd_ainfToBdRPlus ((dvd_pow_self _ h.succ_ne_zero).trans e)
    rw [map_mul, pow_succ'] at e
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih r ((mul_dvd_mul_iff_left xB_ne_zero).1 e))
abbrev zC : ℤ_[p] →+* ℂ_[p] := algebraMap _ _
abbrev complexIntegersInclusion : PadicComplexIntegers₃ p →+* ℂ_[p] := (𝓞_ℂ_[p]).subtype

set_option maxHeartbeats 600000 in
theorem sen (hU : T.CrystallineUniformBound p) (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (h : ℕ) : ∃ η : PadicComplexIntegers₃ p, η ≠ 0 ∧
    ∀ (N : ℕ) (ρ : Γ p → GL (Fin N) ℤ_[p]), IsCrystallineWithBasis K.fixingSubgroup ρ h →
      ∃ (Θ : Matrix (Fin N) (Fin N) (PadicComplexIntegers₃ p)) (M : GL (Fin N) ℂ_[p]) (lam : Fin N → ℕ),
        (∀ g ∈ K.fixingSubgroup, (ρ g).val.map (zC (p := p)) * M.val.map (σC g) *
          diagonal (fun l => eC g ^ lam l) = M.val) ∧
        Θ.map (complexIntegersInclusion (p := p)) * M.val = M.val * diagonal fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - lam l) := by
  obtain ⟨c, hc⟩ := hU K h inferInstance
  obtain ⟨D, D1, D2, c₀, D3⟩ := der K h
  obtain ⟨u, hu⟩ := (Z.associated_tBdRPlus_xi (p := p)).symm
  obtain ⟨k, r₀, d₀, e₀⟩ := D_bdd (u.val ^ h) 1
  have e1 : (p : ℂ_[p]) ^ k * thD p u ^ h = θ p r₀ := by
    rw [← map_pow]; exact th_bd e₀
  have u0 : thD p u ≠ 0 := (G.D_unit _).1 u.isUnit
  have p0 := p_ne_zero (p := p)
  refine ⟨p ^ (h + 1 + c₀ + c) * θ p r₀, fun e => ?_, fun N ρ hρ => ?_⟩
  · have := congrArg Subtype.val e
    push_cast at this
    rw [← e1] at this
    exact mul_ne_zero (pow_ne_zero _ p0) (mul_ne_zero (pow_ne_zero _ p0) (pow_ne_zero _ u0)) this
  obtain ⟨P₀, Q₀, h1, h2, h3⟩ := hc N ρ hρ
  obtain ⟨P, hP⟩ : ∃ P, P = P₀.map (ιp (p := p)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Q₀.map (ιp (p := p)) := ⟨_, rfl⟩
  have a1 : ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (ιp.comp (aB (p := p) ℤ_[p])) * P.map (σDp g) = P :=
    fun g hg => by
      have := congrArg (·.map (ιp (p := p))) (h1 g hg)
      simp only [Matrix.map_mul] at this
      have e : (P₀.map (ιp (p := p))).map (σDp g) = (P₀.map (gB ℤ_[p] g)).map (ιp (p := p)) := by
        ext; exact (ιp_σ _ _).symm
      rw [hP, e]
      rw [RingHom.coe_comp, ← Matrix.map_map]
      exact this
  have a2 : P * Q = ((p : BdRPlus p) ^ c * Z.tD p ^ h) • (1 : Matrix _ _ _) := by
    rw [hP, hQ, ← Matrix.map_mul, h2, map_smul', Matrix.map_one _ (map_zero _) (map_one _)]
    simp [Z.tD]
  obtain ⟨v, hv⟩ := ((G.isUnit_p_bdRPlus (p := p)).pow c).mul (u.isUnit.pow h) |>.exists_right_inv
  obtain ⟨G, M, lam, ⟨G, rfl⟩, g1, g2, ⟨M, rfl⟩⟩ := core_aux (Z.tD p) Z.associated_tBdRPlus_xi Z.galois_tBdRPlus_eq_cyclotomic_mul N h _ P (v • Q)
    K.fixingSubgroup_isOpen (by
      rw [Matrix.mul_smul, a2, smul_smul, ← hu]; congr 1; linear_combination xiBdRPlus p ^ h * hv)
    fun g hg => ⟨GeneralLinearGroup.map (ιp.comp (aB (p := p) ℤ_[p])) (ρ g), a1 g hg⟩
  have eP : P = M⁻¹.val * (diagonal (fun l => Z.tD p ^ lam l) * G.val.map (fD p)) := by
    rw [← g2, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have gK : ∀ i j, G.val i j ∈ K := fun i j => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    exact fun g hg => congrFun (congrFun (g1 g hg) i) j
  have b1 : ∀ l j, Z.tD p ^ lam l * (G.val.map (fD p) * Q) l j = p ^ c * Z.tD p ^ h * M.val l j := fun l j => by
    have := congrArg (· * Q) g2
    simp only [Matrix.mul_assoc, a2, Matrix.mul_smul, Matrix.mul_one] at this
    rw [← diagonal_mul (fun l => Z.tD p ^ lam l), ← this]; rfl
  have le : ∀ l, lam l ≤ h := fun l => by
    by_contra! lt
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt lt
    have := congrFun (congrFun M.mul_inv l) l
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have e : Z.tD p ^ h * (p : BdRPlus p) ^ c = Z.tD p ^ h * (Z.tD p * ∑ j, Z.tD p ^ s *
        (G.val.map (fD p) * Q) l j * M⁻¹.val j l) := by
      rw [← mul_one (_ * _ ^ c), ← this]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := b1 l j
      rw [hs] at this
      linear_combination (-M⁻¹.val j l) * this
    have := congrArg (thD p) (mul_left_cancel₀ (pow_ne_zero _ Z.tBdRPlus_ne_zero) e)
    rw [map_mul, th_t, zero_mul, map_pow, map_natCast] at this
    exact pow_ne_zero _ p0 this
  have b2 : ∀ l j, ∃ y, Z.tD p ^ lam l * D ((G.val.map (fD p) * Q) l j) = xiBdRPlus p ^ h * y ∧
      thD p y = p ^ c * thD p u ^ h * ((h : ℂ_[p]) - lam l) * thD p (M.val l j) := fun l j => by
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (le l)
    have e : (G.val.map (fD p) * Q) l j = xiBdRPlus p ^ s * (p ^ c * u.val ^ s * M.val l j) :=
      mul_left_cancel₀ (pow_ne_zero (lam l) Z.tBdRPlus_ne_zero) (by rw [b1, hs, ← hu]; ring)
    obtain ⟨w, hw⟩ := D2 s (by omega) (p ^ c * u.val ^ s * M.val l j)
    refine ⟨s * p ^ c * u.val ^ h * M.val l j + xiBdRPlus p * u.val ^ lam l * w, ?_, ?_⟩
    · rw [e, sub_eq_iff_eq_add.1 hw, hs, ← hu]; ring
    · simp only [map_add, map_mul, map_pow, map_natCast, thetaBdR_xi, hs]; push_cast; ring
  choose Y y1 y2 using b2
  have b3 : P * Q.map D = xiBdRPlus p ^ h • (M⁻¹.val * of Y) := by
    have : G.val.map (fD p) * Q.map D = (G.val.map (fD p) * Q).map D := by
      ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, D1 _ (gK _ _)]
    rw [eP, Matrix.mul_assoc, Matrix.mul_assoc, this, ← Matrix.mul_smul]
    congr 1; ext i j; rw [diagonal_mul]; exact y1 i j
  have b4 : ∀ i j, ∃ z : PadicComplexIntegers₃ p, (z : ℂ_[p]) = p ^ (h + 1 + c₀) * thD p ((M⁻¹.val * of Y) i j) := fun i j => by
    have : Bd (h + 1) (h + 1 + c₀) ((P * Q.map D) i j) := by
      rw [Matrix.mul_apply]
      refine Bd.sum fun l _ => ?_
      obtain ⟨z, hz⟩ := (h3 i l).1
      obtain ⟨z', hz'⟩ := (h3 l j).2
      simp only [hP, hQ, Matrix.map_apply, hz, hz', pow_zero, one_mul]
      exact (ι_bd _ z).mul (D3 z')
    obtain ⟨r, d, e⟩ := this
    rw [b3, Matrix.smul_apply, smul_eq_mul] at e
    obtain ⟨r, rfl⟩ := xi_pow_dvd_of_xB_pow_dvd_aD h r ⟨p ^ (h + 1 + c₀) * (M⁻¹.val * of Y) i j - xiBdRPlus p * d, by
      linear_combination -e⟩
    refine ⟨θ p r, (th_bd (κ := 0) (d := d) (mul_left_cancel₀ (pow_ne_zero h xB_ne_zero) ?_)).symm⟩
    rw [map_mul, map_pow] at e
    linear_combination e
  choose Z hZ using b4
  refine ⟨of fun i j => p ^ k * Z i j, GeneralLinearGroup.map (thD p) M⁻¹, lam, fun g hg => ?_, ?_⟩
  · have e := a1 g hg
    have gG : (G.val.map (fD p)).map (σDp g) = G.val.map (fD p) := by
      conv_rhs => rw [← g1 g hg]
      ext; exact galois_algClosureToBdRPlus _ _
    rw [eP, Matrix.map_mul, Matrix.map_mul, gG, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      diagonal_map (map_zero _)] at e
    replace e := (G.isUnit.map (fD p).mapMatrix).mul_right_cancel e
    ext i j
    have := congrFun (congrFun e i) j
    simp only [mul_diagonal, map_pow, PadicHodge.Z.galois_tBdRPlus_eq_cyclotomic_mul, mul_pow, ← mul_assoc] at this
    have := congrArg (thD p) (mul_right_cancel₀ (pow_ne_zero _ PadicHodge.Z.tBdRPlus_ne_zero) this)
    rw [mul_diagonal]
    simp only [Matrix.mul_apply, map_mul, map_sum, map_pow, thetaBdR_algClosureToBdRPlus, Matrix.map_apply, thetaBdR_galois,
      show ∀ a, (ιp.comp (aB (p := p) ℤ_[p])) a = _ from ι_aB] at this
    exact this
  · have e : (of fun i j => p ^ k * Z i j).map (complexIntegersInclusion (p := p)) = M⁻¹.val.map (thD p) *
        (diagonal (fun l => complexIntegersInclusion ((p : PadicComplexIntegers₃ p) ^ (h + 1 + c₀ + c) * θ p r₀) * ((h : ℂ_[p]) - lam l)) *
          M.val.map (thD p)) := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [diagonal_mul, Matrix.map_apply, of_apply, map_mul, map_pow, map_natCast]
      rw [show complexIntegersInclusion (Z i j) = _ from hZ i j, show complexIntegersInclusion (θ p r₀) = _ from e1.symm]
      simp only [Matrix.mul_apply, map_sum, map_mul, of_apply, y2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    change _ * M⁻¹.val.map (thD p) = M⁻¹.val.map (thD p) * _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

theorem comm {N : ℕ} {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (r : Γ p → Matrix (Fin N) (Fin N) ℂ_[p])
    (M : GL (Fin N) ℂ_[p]) (lam : Fin N → ℕ) (f : ℕ → ℂ_[p]) (Θ T : Matrix (Fin N) (Fin N) ℂ_[p])
    (h1 : ∀ g ∈ H, r g * M.val.map (σC g) * diagonal (fun l => eC g ^ lam l) = M.val)
    (h2 : Θ * M.val = M.val * diagonal fun l => f (lam l)) (h3 : ∀ g, T.map (σC g) = T)
    (h4 : ∀ g ∈ H, r g * T = T * r g) : Θ * T = T * Θ := by
  obtain ⟨X, hX⟩ : ∃ X, M.val * X = T * M.val := ⟨M⁻¹.val * (T * M.val), by simp⟩
  have key : ∀ a b, lam a ≠ lam b → X a b = 0 := fun a b hab =>
    (tate H ho _).2 (lam a - lam b) (by omega) fun g hg => by
      have e1 := congrArg (·.map (σC g)) hX
      simp only [Matrix.map_mul, h3] at e1
      have hu : IsUnit (r g * M.val.map (σC g)) := isUnit_of_mul_isUnit_left ((h1 g hg).symm ▸ M.isUnit)
      have e2 : X.map (σC g) * diagonal (fun l => eC g ^ lam l) = diagonal (fun l => eC g ^ lam l) * X :=
        hu.mul_left_cancel (by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1 g hg, hX, Matrix.mul_assoc (r g), e1,
            ← Matrix.mul_assoc, h4 g hg, Matrix.mul_assoc T, Matrix.mul_assoc T, h1 g hg])
      have := congrFun (congrFun e2 a) b
      rw [mul_diagonal, diagonal_mul] at this
      rw [coe_epsL_zpow_eq_eC_zpow, zpow_sub₀ (cyclotomicCharacter_padicComplex_ne_zero g), zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
        eq_div_iff (pow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g))]
      exact this
  have e3 : (diagonal fun l => f (lam l)) * X = X * diagonal fun l => f (lam l) := by
    ext a b
    rw [mul_diagonal, diagonal_mul]
    by_cases h : lam a = lam b
    · rw [h, mul_comm]
    · simp [key a b h]
  refine M.isUnit.mul_right_cancel ?_
  rw [Matrix.mul_assoc, ← hX, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, e3, ← Matrix.mul_assoc, hX,
    Matrix.mul_assoc, Matrix.mul_assoc, h2]

theorem sub_basis {F : Type} [Field F] {n N : ℕ} (W : Matrix (Fin n) (Fin N) F) (R : Matrix (Fin N) (Fin n) F)
    (h : W * R = 1) : ∃ s : Fin n → Fin N, IsUnit (W.submatrix id s) := by
  have e : (W * R).det = ∑ f : Fin n → Fin N, (W.submatrix id f).det * ∏ i, R (f i) i := by
    simp only [det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ,
      submatrix_apply, id, Finset.sum_mul, Finset.prod_mul_distrib, mul_assoc]
    rw [Finset.sum_comm]
  by_contra! h0
  rw [h, det_one, Finset.sum_eq_zero fun f _ => ?_] at e
  · exact one_ne_zero e
  · have := h0 f
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at this
    rw [this, zero_mul]
end
end BreuilKisin.LimitsOfData
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal Matrix

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace BreuilKisin.LimitsOfData
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {d n : ℕ}
  (e : Module.Basis (Fin d) ℤ_[p] A)

theorem restrictScalarsMatrix_mul₂ (a b : Matrix (Fin n) (Fin n) A) : rM e (a * b) = rM e a * rM e b := by
  simp only [rM, ← LinearMap.toMatrix_comp, toLin'_mul]; rfl
theorem exists_sum_rM_mul_uM_eq_one : ∃ E : Fin d → Matrix (Fin n) (Fin (n * d)) ℤ_[p],
    ∑ k, rM e (e k • (1 : Matrix (Fin n) (Fin n) A)) * (uM e n * E k) = 1 := by
  refine ⟨fun k => LinearMap.toMatrix (bb n e) (Pi.basisFun _ _) ((e.coord k).compLeft _), ?_⟩
  simp only [rM, uM, ← LinearMap.toMatrix_comp, ← map_sum]
  rw [← LinearMap.toMatrix_id (bb n e)]
  congr 1
  refine LinearMap.ext fun v => funext fun i => ?_
  simp [smul_mulVec, -Algebra.smul_def]
  simpa only [Algebra.smul_def, mul_comm] using e.sum_repr (v i)
section
variable {F : Type} [CommRing F] (φ : A →+* F) (z : ℤ_[p] →+* F) (hφ : ∀ a, φ (algebraMap _ _ a) = z a)
def psi (n : ℕ) : Matrix (Fin n) (Fin (n * d)) F := of fun i s => φ (bb n e s i)
include hφ
theorem psi_mat {V ι : Type} [AddCommGroup V] [Module ℤ_[p] V] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ_[p] V) (L : V →ₗ[ℤ_[p]] (Fin n → A)) (i j) :
    (psi e φ n * (LinearMap.toMatrix b (bb n e) L).map z) i j = φ (L (b j) i) := by
  conv_rhs => rw [← (bb n e).sum_repr (L (b j))]
  simp [psi, Matrix.mul_apply, LinearMap.toMatrix_apply, Algebra.smul_def, hφ, mul_comm]
theorem psi_r (a : Matrix (Fin n) (Fin n) A) : psi e φ n * (rM e a).map z = a.map φ * psi e φ n := by
  ext i j
  rw [rM, psi_mat e φ z hφ]
  simp [psi, Matrix.mul_apply, mulVec, dotProduct]
theorem psi_u : psi e φ n * (uM e n).map z = 1 := by
  ext i j
  rw [uM, psi_mat e φ z hφ]
  by_cases h : i = j <;> simp [h, one_apply, Pi.single_apply]
theorem psi_comm (Θ : Matrix (Fin (n * d)) (Fin (n * d)) F)
    (h : ∀ a : A, Θ * (rM e (a • (1 : Matrix (Fin n) (Fin n) A))).map z = (rM e (a • 1)).map z * Θ) :
    psi e φ n * Θ * (uM e n).map z * psi e φ n = psi e φ n * Θ := by
  obtain ⟨E, hE⟩ := exists_sum_rM_mul_uM_eq_one (n := n) e
  have h1 := congrArg z.mapMatrix hE
  simp only [map_sum, map_one, RingHom.mapMatrix_apply, Matrix.map_mul] at h1
  have h2 : ∀ (a : A) {κ : Type} (X : Matrix (Fin (n * d)) κ F),
      psi e φ n * ((rM e (a • (1 : Matrix (Fin n) (Fin n) A))).map z * X) = φ a • (psi e φ n * X) := fun a _ X => by
    rw [← Matrix.mul_assoc, psi_r e φ z hφ, map_smul', Matrix.map_one _ (map_zero _) (map_one _), Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul]
  have h3 : psi e φ n = ∑ k, φ (e k) • (E k).map z := by
    rw [← Matrix.mul_one (psi e φ n), ← h1]
    simp only [Matrix.mul_sum, h2]
    simp only [← Matrix.mul_assoc, psi_u e φ z hφ, Matrix.one_mul]
  conv_rhs => rw [← Matrix.mul_one Θ, ← h1]
  nth_rw 2 [h3]
  simp only [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Matrix.mul_assoc Θ, h, Matrix.mul_assoc (Matrix.map _ _) Θ, h2]
  simp only [Matrix.mul_smul, Matrix.mul_assoc]
end

theorem pt (hO : T.Ops p) (hU : T.CrystallineUniformBound p) (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (h : ℕ) : ∃ η : PadicComplexIntegers₃ p, η ≠ 0 ∧
    ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (n : ℕ) (ρ : Γ p → GL (Fin n) A), FF p A → Coef p A →
      IsCrystallineWithBasis K.fixingSubgroup ρ h → ∃ S : ℤ → A ⊗[ℤ_[p]] PadicComplexIntegers₃ p, ∀ (x : A →+* Qp p) (δ : Γ p) (ψ : A →ₐ[ℤ_[p]] PadicComplexIntegers₃ p),
        (∀ a, complexIntegersInclusion (ψ a) = W.cI δ (x a)) → ∃ a : Fin n → ℤ, W.HasWeightEigenbasis₂ (psh x ρ) δ a ∧ ∀ z : ℤ,
          Algebra.TensorProduct.productMap ψ (AlgHom.id _ _) (S z) = ∏ l, η * ((z - h + a l : ℤ) : PadicComplexIntegers₃ p) := by
  obtain ⟨η, h0, hs⟩ := sen hU K h
  refine ⟨η, h0, fun A _ _ n ρ ff co adm => ?_⟩
  obtain ⟨d, ⟨e⟩⟩ := exists_basis_of_isFiniteFlatAlgebra ff
  obtain ⟨ρ₀, r1, r2, -⟩ := res e hO co ρ K.fixingSubgroup h
  obtain ⟨Θ, M, lam, s1, s2⟩ := hs _ ρ₀ (r2 adm)
  simp only [r1] at s1
  let iL : A →+* A ⊗[ℤ_[p]] PadicComplexIntegers₃ p := Algebra.TensorProduct.includeLeftRingHom
  let iR' : PadicComplexIntegers₃ p →+* A ⊗[ℤ_[p]] PadicComplexIntegers₃ p := (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := A)).toRingHom
  let T : Matrix (Fin n) (Fin n) (A ⊗[ℤ_[p]] PadicComplexIntegers₃ p) :=
    psi e iL n * Θ.map iR' * (uM e n).map (algebraMap ℤ_[p] (A ⊗[ℤ_[p]] PadicComplexIntegers₃ p))
  refine ⟨fun z => (iR' (η * z) • (1 : Matrix (Fin n) (Fin n) (A ⊗[ℤ_[p]] PadicComplexIntegers₃ p)) - T).det, fun x δ ψ hψ => ?_⟩
  let φ : A →+* ℂ_[p] := complexIntegersInclusion.comp ψ.toRingHom
  have hφ : ∀ a, φ (algebraMap _ _ a) = zC a := fun a => (congrArg complexIntegersInclusion (ψ.commutes a)).trans (coe_algebraMap_padicComplexIntegers a)
  have zσ : ∀ g {a b : Type} (X : Matrix a b ℤ_[p]), (X.map (zC (p := p))).map (σC g) = X.map zC := fun g _ _ X => by
    ext; exact galois_padicComplex_fix_padicInt g _
  have c1 := psi_comm e φ zC hφ (Θ.map complexIntegersInclusion) fun a => comm K.fixingSubgroup_isOpen _ M lam
    (fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - l)) _ _ s1 s2 (fun g => zσ g _) fun g _ => by
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← restrictScalarsMatrix_mul₂, ← restrictScalarsMatrix_mul₂]; simp
  obtain ⟨s, m, hm⟩ := sub_basis (psi e φ n * M.val) (M⁻¹.val * (uM e n).map zC) (by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M.val, Units.mul_inv, Matrix.one_mul, psi_u e φ zC hφ])
  have sub : ∀ (X : Matrix (Fin n) (Fin n) ℂ_[p]) (Y Y' : Matrix (Fin n) (Fin (n * d)) ℂ_[p]) (f f' : _ → ℂ_[p]),
      X * Y * diagonal f = Y' * diagonal f' → X * Y.submatrix id s * diagonal (fun l => f (s l)) =
        Y'.submatrix id s * diagonal fun l => f' (s l) := fun X Y Y' f f' h => by
    ext i j
    have := congrFun (congrFun h i) (s j)
    simp only [mul_diagonal] at this ⊢
    exact this
  obtain ⟨U, u1, u2⟩ := open_fin (P := fun (z : Fin n × Fin (n * d)) g =>
    g (δ⁻¹ (x (bb n e z.2 z.1))) = δ⁻¹ (x (bb n e z.2 z.1))) fun _ => open_stab _
  refine ⟨fun l => lam (s l), ⟨K.fixingSubgroup ⊓ U, m, K.fixingSubgroup_isOpen.inter u1, fun g hg => ?_⟩,
    fun z => Subtype.val_injective ?_⟩
  · have e1 : (psi e φ n).map (σC g) = psi e φ n := by
      ext i j
      simp only [psi, Matrix.map_apply, of_apply, φ, RingHom.comp_apply]
      erw [hψ]
      exact (σC_coe g _).trans (congrArg _ (u2 g hg.2 (i, j)))
    have e2 : (psh x ρ g).val.map (W.cI δ) = (ρ g).val.map φ := by ext; exact (hψ _).symm
    have := sub ((ρ g).val.map φ) ((psi e φ n * M.val).map (σC g)) (psi e φ n * M.val) (fun l => eC g ^ lam l)
      (fun _ => 1) (by
        rw [Matrix.map_mul, e1, ← Matrix.mul_assoc, ← psi_r e φ zC hφ, diagonal_one, Matrix.mul_one,
          Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (diagonal _), s1 g hg.1])
    rw [diagonal_one, Matrix.mul_one, ← hm] at this
    rw [e2, hm, ← submatrix_map, ← hm]
    simpa using this
  · have := sub (psi e φ n * Θ.map complexIntegersInclusion * (uM e n).map zC) (psi e φ n * M.val) (psi e φ n * M.val) (fun _ => 1)
      (fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - lam l)) (by rw [diagonal_one, Matrix.mul_one, ← Matrix.mul_assoc, c1, Matrix.mul_assoc, s2, Matrix.mul_assoc])
    rw [diagonal_one, Matrix.mul_one, ← hm] at this
    let π : A ⊗[ℤ_[p]] PadicComplexIntegers₃ p →+* ℂ_[p] := complexIntegersInclusion.comp (Algebra.TensorProduct.productMap ψ (AlgHom.id _ _)).toRingHom
    change π (det _) = complexIntegersInclusion _
    have p1 : ∀ b, π (iR' b) = complexIntegersInclusion b := fun b => by simp [π, iR']
    have p2 : (psi e iL n).map π = psi e φ n := by ext; simp [π, iL, psi, φ]
    have p3 : (Θ.map iR').map π = Θ.map complexIntegersInclusion := by ext; exact p1 _
    have p4 : ((uM e n).map (algebraMap _ _)).map π = (uM e n).map zC := by
      ext; exact (congrArg complexIntegersInclusion (AlgHom.commutes _ _)).trans (coe_algebraMap_padicComplexIntegers _)
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub _ (map_sub _), map_smul', Matrix.map_mul,
      Matrix.map_mul, p1, p2, p3, p4, Matrix.map_one _ (map_zero _) (map_one _)]
    refine mul_right_cancel₀ ((isUnit_iff_isUnit_det _).1 m.isUnit).ne_zero ?_
    rw [← det_mul, Matrix.sub_mul, this, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_one m.val,
      ← Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, det_mul, mul_comm,
      smul_one_eq_diagonal, diagonal_sub, det_diagonal, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [map_mul, map_intCast]; push_cast; ring

theorem tensor_eq_zero_of_forall_productMap_eq_zero {ι : Type} (ff : FF p A) (x : ι → A →ₐ[ℤ_[p]] Qp p) (hx : ∀ a, (∀ i, x i a = 0) → a = 0)
    (ψ : ι → Γ p → A →ₐ[ℤ_[p]] PadicComplexIntegers₃ p) (hψ : ∀ i δ a, complexIntegersInclusion (ψ i δ a) = W.cI δ (x i a)) (w : A ⊗[ℤ_[p]] PadicComplexIntegers₃ p)
    (h : ∀ i δ, Algebra.TensorProduct.productMap (ψ i δ) (AlgHom.id _ _) w = 0) : w = 0 := by
  obtain ⟨d, ⟨e⟩⟩ := exists_basis_of_isFiniteFlatAlgebra ff
  obtain ⟨z, rfl⟩ : ∃ z : Fin d → PadicComplexIntegers₃ p, w = ∑ k, e k ⊗ₜ z k := by
    clear h
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      refine ⟨fun k => e.repr a k • b, ?_⟩
      conv_lhs => rw [← e.sum_repr a, TensorProduct.sum_tmul]
      simp only [TensorProduct.smul_tmul]
    | add a b ha hb =>
      obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := hb
      exact ⟨u + v, by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  suffices z = 0 by simp [this]
  have h1 : ∀ i, ∑ k, x i (e k) ⊗ₜ[ℚ_[p]] complexIntegersInclusion (z k) = 0 := fun i => ev_inj cA fun δ => by
    have := congrArg complexIntegersInclusion (h i δ⁻¹)
    simp only [map_sum, Algebra.TensorProduct.productMap_apply_tmul, map_mul, hψ, map_zero] at this
    simp only [map_sum, ev_tmul, map_zero]
    exact this
  refine funext fun k => Subtype.val_injective ((Module.forall_dual_apply_eq_zero_iff ℚ_[p] (complexIntegersInclusion (z k))).1 fun μ => ?_)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) fun k => μ (complexIntegersInclusion (z k))
  choose c hc using hb
  have := Fintype.linearIndependent_iff.1 e.linearIndependent c (hx _ fun i => by
    have := congrArg (fun t => (b : ℤ_[p]) • TensorProduct.rid ℚ_[p] (Qp p) (μ.lTensor _ t)) (h1 i)
    simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero, smul_zero, Finset.smul_sum,
      ← smul_assoc, ← hc, algebraMap_smul] at this
    simpa using this) k
  have h2 := hc k
  rw [this, map_zero] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_left (nonZeroDivisors.ne_zero b.2)
end
end BreuilKisin.LimitsOfData
end
section

open IsLocalRing Ideal PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink
open scoped Matrix

namespace BreuilKisin.PointClosedness
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
noncomputable def cz (a : ℤ) (g : Γ p) : ℤ_[p] :=
  ((cyclotomicCharacter (Qp p) p g.toRingEquiv ^ a : ℤ_[p]ˣ) : ℤ_[p])
theorem cyclotomicZPow_add (a b : ℤ) (g : Γ p) : cz (a + b) g = cz a g * cz b g := by
  rw [cz, cz, cz, zpow_add, Units.val_mul]
theorem cyclotomicZPow_zero (g : Γ p) : cz 0 g = 1 := by rw [cz, zpow_zero, Units.val_one]
theorem cyclotomicZPow_mul (a : ℤ) (g h : Γ p) : cz a (g * h) = cz a g * cz a h := by
  rw [cz, cz, cz, ← Units.val_mul, ← mul_zpow, ← map_mul]; rfl
theorem exists_open_subgroup_p_pow_dvd_cz_sub_one (a : ℤ) (k : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, (p : ℤ_[p]) ^ k ∣ cz a g - 1 := by
  have h1 : Continuous fun g : Γ p => cz a g :=
    Units.continuous_val.comp ((cyclotomicCharacter.continuous p ℚ_[p] (Qp p)).zpow a)
  have h2 := h1.continuousAt (x := 1) (Metric.closedBall_mem_nhds _
    (show (0 : ℝ) < (p : ℝ) ^ (-k : ℤ) from zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _))
  obtain ⟨K, hK, h3⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h2
  refine ⟨K.fixingSubgroup, K.fixingSubgroup_isOpen, fun g hg => ?_⟩
  have h4 := h3 hg
  have e : cz a (1 : Γ p) = 1 := by
    rw [cz, show (1 : Γ p).toRingEquiv = 1 from rfl, map_one, one_zpow, Units.val_one]
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, e] at h4
  exact mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 h4)

section
variable {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
  {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) A}
theorem tw_val (a : ℤ) (ρ : Γ p → GL (Fin n) A) (g) :
    (tw a ρ g).val = algebraMap ℤ_[p] A (cz a g) • (ρ g).val := by
  ext i j; simp [tw, cz, Matrix.GeneralLinearGroup.scalar, -Units.val_zpow_eq_zpow_val, -map_zpow]
theorem tw_val_apply (a : ℤ) (ρ : Γ p → GL (Fin n) A) (g i j) :
    (tw a ρ g).val i j = algebraMap ℤ_[p] A (cz a g) * (ρ g).val i j := by rw [tw_val]; rfl
theorem tw_tw (a : ℤ) (ρ : Γ p → GL (Fin n) A) : tw a (tw (-a) ρ) = ρ := by
  funext g; ext i j
  rw [tw_val_apply, tw_val_apply, ← mul_assoc, ← map_mul, ← cyclotomicZPow_add, add_neg_cancel, cyclotomicZPow_zero, map_one, one_mul]
theorem psh_tw (f : A →+* A') (hf : ∀ z : ℤ_[p], f (algebraMap _ _ z) = algebraMap _ _ z) (a : ℤ)
    (ρ : Γ p → GL (Fin n) A) : psh f (tw a ρ) = tw a (psh f ρ) := by
  funext g; ext i j
  rw [tw_val_apply, ← hf]
  exact (congrArg f (tw_val_apply a ρ g i j)).trans (map_mul _ _ _)
theorem psh_detTwist (f : A →+* A') (hf : ∀ z : ℤ_[p], f (algebraMap _ _ z) = algebraMap _ _ z) (h : ℕ)
    (ρ : Γ p → GL (Fin n) A) : psh f (dualCyclotomicTwist h ρ) = dualCyclotomicTwist h (psh f ρ) := by
  rw [dualCyclotomicTwist, dualCyclotomicTwist, psh_tw f hf]
  congr 1
omit [Algebra ℤ_[p] A] [Algebra ℤ_[p] A'] in
theorem psh_psh {A'' : Type} [CommRing A''] (f : A →+* A') (f' : A' →+* A'')
    (ρ : Γ p → GL (Fin n) A) : psh f' (psh f ρ) = psh (f'.comp f) ρ := rfl
theorem hom_tw (h : Hom H ρ) (a : ℤ) : Hom H (tw a ρ) := fun x hx y hy => Units.ext (by
  rw [Units.val_mul, tw_val, tw_val, tw_val, h x hx y hy, cyclotomicZPow_mul, map_mul]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.val_mul])
theorem isPadicContinuousAtOne_tw (h : IsPadicContinuousAtOne H ρ) (a : ℤ) : IsPadicContinuousAtOne H (tw a ρ) := fun k => by
  obtain ⟨U, o, hU⟩ := h k
  obtain ⟨V, o', hV⟩ := exists_open_subgroup_p_pow_dvd_cz_sub_one (p := p) a k
  refine ⟨U ⊓ V, o.inter o', fun g hg hH i j => ?_⟩
  have h1 := map_dvd (algebraMap ℤ_[p] A) (hV g hg.2)
  have h2 := hU g hg.1 hH i j
  rw [map_pow, map_natCast, map_sub, map_one] at h1
  convert dvd_add (h1.mul_right ((ρ g).val i j)) h2 using 1
  rw [Matrix.sub_apply, Matrix.sub_apply, tw_val_apply]; ring
theorem admS_imp_adm1 {h : ℕ} (a : IsCrystallineWithBasis H ρ h) : TPowMemSpanInvariants H ρ h := ⟨n, a⟩
end
theorem toL_tw_val {E : PadicCoeffField p} (a : ℤ) (ρ : Γ p → GL (Fin n) (OE E)) (g) :
    (toL (tw a ρ) g).val = ((epsL g ^ a : (Qp p)ˣ) : Qp p) • (toL ρ g).val := by
  ext i j
  have : ((epsL g ^ a : (Qp p)ˣ) : Qp p) = algebraMap ℤ_[p] _ (cz a g) := by
    rw [epsL, ← map_zpow]; rfl
  rw [this]
  exact congrArg Subtype.val (tw_val_apply a ρ g i j)

def SL (H H' : Subgroup (Γ p)) (M : Γ p → Multiset ℤ) (τ : LRep p n) : Prop :=
  Crys H' τ ∧ DeR H τ ∧ ∀ γ, HasHT H τ γ (M γ)
variable {H H' : Subgroup (Γ p)} {M : Γ p → Multiset ℤ} {τ τ' : LRep p n}
theorem SL.congr (le : H' ≤ H) (e : ∀ g ∈ H, τ' g = τ g) (s : SL H H' M τ) : SL H H' M τ' :=
  have r := local_properties_restrict_iso (local_admissibility_laws p) (H := H) (ρ := τ) (ρ' := τ') s.2.1.1.1 le_rfl (X := 1) (by simpa using e)
  ⟨(local_properties_restrict_iso (local_admissibility_laws p) s.1.1.1 le_rfl (X := 1) (by simpa using fun g hg => e g (le hg))).1 s.1,
    r.2.2.1 s.2.1, fun γ => ((r.2.2.2.1 ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ s.2.1)).2 _ _).1 (s.2.2 γ)⟩
theorem SL.twist (c : ℤ)
    (e : ∀ g, (τ' g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (τ g).val) (s : SL H H' M τ) :
    SL H H' (fun γ => (M γ).map (· - c)) τ' :=
  ⟨((local_admissibility_laws p).twist n _ _ _ c fun g _ => e g).1 s.1, ((local_admissibility_laws p).twist n _ _ _ c fun g _ => e g).2.2.1 s.2.1,
    fun γ => hasHT_of_epsL_zpow_twist (local_admissibility_laws p) c (fun g _ => e g) (s.2.2 γ)⟩
theorem SL.tw_iff {E : PadicCoeffField p} (a : ℤ) (ρ : Γ p → GL (Fin n) (OE E)) :
    SL H H' M (toL ρ) ↔ SL H H' (fun γ => (M γ).map (· + a)) (toL (tw (-a) ρ)) :=
  ⟨fun s => by simpa using s.twist (-a) (toL_tw_val _ ρ), fun s => by
    have := s.twist a (toL_tw_val a _)
    rw [tw_tw] at this
    simpa [Multiset.map_map] using this⟩
theorem SL.res (le : H' ≤ H) (s : SL H H' M τ) : SL H' H' M τ :=
  have r := local_properties_restrict_iso (local_admissibility_laws p) (H := H) (ρ := τ) (ρ' := τ) s.1.1.1 le (X := 1) (by simp)
  ⟨s.1, r.2.2.1 s.2.1, fun γ => ((r.2.2.2.1 ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ s.2.1)).2 _ _).1 (s.2.2 γ)⟩
theorem SL.desc (le : H' ≤ H) (r : IsRepL H τ) (c : Crys H' τ) (w : ∀ γ, HasHT H' τ γ (M γ)) :
    SL H H' M τ :=
  have d := ((local_admissibility_laws p).desc n H H' τ le r).1 ((local_admissibility_laws p).cris_dR _ _ _ c)
  ⟨c, d, fun γ => (((local_properties_restrict_iso (local_admissibility_laws p) (ρ := τ) (ρ' := τ) c.1.1 le (X := 1) (by simp)).2.2.2.1
    ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ d)).2 _ _).2 (w γ)⟩
theorem SL.like (le : H' ≤ H) (s : SL H H' M τ) (l : Like H τ τ') : SL H H' M τ' :=
  ⟨l.2.2 _ le s.1, l.1, fun γ => l.2.1 _ _ (s.2.2 γ)⟩

variable {P : Ideal Zb} {j : Qb →+* Qp p} {k k' : Fld}
noncomputable abbrev wt (h : LocalLiftingRing.HodgeTateWeightFamily p) (j : Qb →+* Qp p) (γ : Γ p) : Multiset ℤ := h ((γ : Qp p →+* Qp p).comp j)
theorem locH_anti₂ (le : k ≤ k') : localGaloisComap j k' P ≤ localGaloisComap j k P := fun _ a => loc_mono le a
theorem S_iff (hj : Ind j P) (fd : FiniteDimensional ℚ k) (fd' : FiniteDimensional ℚ k') (le : k ≤ k')
    {h : LocalLiftingRing.HodgeTateWeightFamily p} {σ : Rep n (Ol p)} (e : ∀ g ∈ localGaloisComap j k P, τ g = localPullbackRep j σ g) :
    D.S k k' P h σ ↔ SL (localGaloisComap j k P) (localGaloisComap j k' P) (wt h j) τ :=
  ⟨fun s => SL.congr (locH_anti₂ le) e ⟨s.2.2 j hj, (s.1.2 j hj).1, deRhamWithHodgeTateWeights.ht s.1 hj⟩, fun s =>
    have s' := s.congr (locH_anti₂ le) fun g hg => (e g hg).symm
    ⟨deRham_of_one_embedding (local_admissibility_laws p) hj fd s'.2.1 s'.2.2, cris_one (local_admissibility_laws p) hj fd' s'.1⟩⟩

theorem wt_dep {E : PadicCoeffField p} (hj : Ind j P) (L : LocalLiftingRing.Large E k P) {h : LocalLiftingRing.HodgeTateWeightFamily p} (d : LocalLiftingRing.Dep k P h)
    (γ γ' : Γ p) (e : ∀ a ∈ E, γ⁻¹ a = γ'⁻¹ a) : wt h j γ = wt h j γ' :=
  d _ _ (Ind.gal hj γ) (Ind.gal hj γ') fun a ha => by
    have := e _ (L _ (Ind.gal hj γ) a ha)
    change γ.symm (γ (j a)) = γ'.symm (γ (j a)) at this
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.eq_symm_apply] at this
    exact this.symm
theorem wt_bdd {E : PadicCoeffField p} (fd : FiniteDimensional ℚ_[p] E)
    (d : ∀ γ γ' : Γ p, (∀ a ∈ E, γ⁻¹ a = γ'⁻¹ a) → M γ = M γ') :
    ∃ a : ℕ, ∀ γ, ∀ i ∈ M γ, 0 ≤ i + a ∧ i + a ≤ (2 * a : ℕ) := by
  let r : Γ p → Sg E := fun γ => (γ⁻¹ : Γ p).toAlgHom.comp E.val
  have f : (Set.range M).Finite := by
    refine (Set.finite_range fun s : Sg E => M (Function.invFun r s)).subset ?_
    rintro _ ⟨γ, rfl⟩
    exact ⟨r γ, d _ _ fun a ha => DFunLike.congr_fun (Function.invFun_eq ⟨γ, rfl⟩ : r _ = r γ) ⟨a, ha⟩⟩
  obtain ⟨a, ha⟩ := ((f.biUnion fun m _ => m.toFinset.finite_toSet).image Int.natAbs).bddAbove
  refine ⟨a, fun γ i hi => ?_⟩
  have := ha ⟨i, Set.mem_biUnion ⟨γ, rfl⟩ (by simpa using hi), rfl⟩
  omega
theorem SL.adm (hI : T.Int p) {E : PadicCoeffField p} (fd : FiniteDimensional ℚ_[p] E)
    {ρ : Γ p → GL (Fin n) (OE E)} (s : SL H H' M (toL ρ)) (le : H' ≤ H) {h : ℕ}
    (b : ∀ γ, ∀ i ∈ M γ, 0 ≤ i ∧ i ≤ h) : IsCrystallineWithBasis H' ρ h :=
  (hI E n h H' ρ fd s.1.1).2 ⟨s.1, fun γ i hi => b γ i (by
    rw [← (s.res le).2.2 γ i] at hi; exact Multiset.count_ne_zero.1 hi)⟩
end BreuilKisin.PointClosedness
end
section

open IsLocalRing Ideal PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink

namespace BreuilKisin.PointClosedness
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p}
def eO (E : PadicCoeffField p) : OE E ≃+* LocalLiftingRing.OE E where
  toFun a := ⟨a, LocalLiftingRing.mem_coefficientRing_iff.2 a.2⟩
  invFun a := ⟨a, LocalLiftingRing.mem_coefficientRing_iff.1 a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
@[reducible] def padicIntAlgebra₂ (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : Algebra ℤ_[p] R.R :=
  ((algebraMap (LocalLiftingRing.OE E) R.R).comp ((eO E).toRingHom.comp (algebraMap _ _))).toAlgebra
attribute [local instance] padicIntAlgebra₂
def oR (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : OE E →ₐ[ℤ_[p]] R.R :=
  ⟨(algebraMap (LocalLiftingRing.OE E) R.R).comp (eO E).toRingHom, fun _ => rfl⟩
structure FiniteExtensionPoint (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) where
  F : PadicCoeffField p
  le : E ≤ F
  fd : FiniteDimensional ℚ_[p] F
  x : R.R →ₐ[ℤ_[p]] OE F
  comp : x.comp (oR R) = inc le
variable {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} {ρb : Rep n (kl p)} {P : Ideal Zb} {j : Qb →+* Qp p}
  {k k' : Fld}
def FiniteExtensionPoint.pt (z : FiniteExtensionPoint R) : R.R →ₐ[LocalLiftingRing.OE E] Ql p :=
  ⟨(OE z.F).val.toRingHom.comp z.x.toRingHom, fun o =>
    congrArg Subtype.val (DFunLike.congr_fun z.comp ((eO E).symm o))⟩
theorem FiniteExtensionPoint.pt_apply (z : FiniteExtensionPoint R) (r) : z.pt r = (z.x r : Qp p) := rfl
theorem FiniteExtensionPoint.ker (z : FiniteExtensionPoint R) : RingHom.ker z.pt = RingHom.ker z.x :=
  Ideal.ext fun _ => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
theorem ffO (fd : FiniteDimensional ℚ_[p] E) : FF p (OE E) := ⟨inferInstance, inferInstance⟩
theorem coef_integers_of_finiteDimensional (fd : FiniteDimensional ℚ_[p] E) : Coef p (OE E) := (nat.fin E fd).1
theorem O_nil {a : OE E} (h : ‖(a : Qp p)‖ < 1) : ∃ m, (p : OE E) ∣ a ^ m := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (LocalLiftingRing.l_ne (l := p))) h
  obtain ⟨c, hc⟩ := LocalLiftingRing.dvd_of_norm (a := (p : LocalLiftingRing.OE E)) (b := eO E a ^ m) (by simpa using LocalLiftingRing.l_ne)
    (by rw [SubmonoidClass.coe_pow, norm_pow]; exact hm.le)
  exact ⟨m, (eO E).symm c, by simpa using congrArg (eO E).symm hc⟩
theorem FiniteExtensionPoint.nil (z : FiniteExtensionPoint R) : ∀ r ∈ maximalIdeal R.R, ∃ m, (p : OE z.F) ∣ z.x.toRingHom r ^ m :=
  fun _ hr => O_nil (LocalLiftingRing.pt_lt z.pt hr)

theorem exists_finiteExtensionPoint_pt_eq (t : LocalLiftingRing.At p k P) (fd : FiniteDimensional ℚ_[p] E) (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ)
    (x : R.R →ₐ[LocalLiftingRing.OE E] Ql p) : ∃ z : FiniteExtensionPoint R, z.pt = x := by
  obtain ⟨⟨σ, hσ⟩, h2⟩ := (LocalLiftingRing.ptInt p E R x fd).2.2 n _ ρb ρ u.1
  obtain ⟨E₁, f₁, h₁⟩ := LocalLiftingRing.defFld p n _ σ (LocalLiftingRing.goodLoc p k P Fact.out t.1 t.2.1) (h2 σ hσ).1
  have fd' := LocalLiftingRing.fd_sup' fd f₁
  obtain ⟨c, c1, c0, hc⟩ := LocalLiftingRing.pt_pow R x
  have mem : ∀ r, x r ∈ E ⊔ E₁ := fun r => by
    have cl : IsClosed ((E ⊔ E₁ : PadicCoeffField p) : Set (Qp p)) :=
      (E ⊔ E₁).toSubalgebra.toSubmodule.closed_of_finiteDimensional
    refine cl.closure_subset (Metric.mem_closure_iff.2 fun ε he => ?_)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one he c1
    obtain ⟨a, ha, e⟩ := LocalLiftingRing.A.univ_gen fd u r N
    refine ⟨x a, ?_, by rw [dist_eq_norm, ← map_sub]; exact (hc N _ e).trans_lt hN⟩
    clear e
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨g, hg, a, b, rfl⟩ := hy
      have := h₁ g hg a b
      rw [← hσ g hg] at this
      exact (le_sup_right : E₁ ≤ _) this
    | algebraMap o => rw [AlgHom.commutes]; exact (le_sup_left : E ≤ _) o.2.1
    | add a b _ _ u v => rw [map_add]; exact add_mem u v
    | mul a b _ _ u v => rw [map_mul]; exact mul_mem u v
  exact ⟨⟨E ⊔ E₁, le_sup_left, fd', ⟨x.toRingHom.codRestrict (OE (E ⊔ E₁)) fun r =>
    ⟨mem r, LocalLiftingRing.pt_le R x r⟩, fun a => Subtype.ext (x.commutes _)⟩,
    AlgHom.ext fun a => Subtype.ext (x.commutes _)⟩, rfl⟩

abbrev rG (j : Qb →+* Qp p) (ρ : Rep n R.R) : Γ p → GL (Fin n) R.R := fun g => ρ (res j g)
def FiniteExtensionPoint.Gd (z : FiniteExtensionPoint R) (ρ : Rep n R.R) (j : Qb →+* Qp p) (k k' : Fld) (P : Ideal Zb) (h : LocalLiftingRing.HodgeTateWeightFamily p) :
    Prop := SL (localGaloisComap j k P) (localGaloisComap j k' P) (wt h j) (toL (psh z.x.toRingHom (rG j ρ)))
theorem FiniteExtensionPoint.iff (z : FiniteExtensionPoint R) (hj : Ind j P) (fd : FiniteDimensional ℚ k) (fd' : FiniteDimensional ℚ k')
    (le : k ≤ k') {h : LocalLiftingRing.HodgeTateWeightFamily p} {σ : Rep n (Ol p)}
    (e : LocalLiftingRing.IsPt (loc k P) ρ (z.pt : R.R →+* Ql p) σ) : D.S k k' P h σ ↔ z.Gd ρ j k k' P h :=
  S_iff hj fd fd' le fun _ hg => e _ hg
theorem mem_IS (t : LocalLiftingRing.At p k P) (fd : FiniteDimensional ℚ_[p] E)
    (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ) (hj : Ind j P) (fd' : FiniteDimensional ℚ k') (le : k ≤ k')
    {h : LocalLiftingRing.HodgeTateWeightFamily p} {r : R.R} :
    r ∈ CrystallineQuotientIdeal R ρ k k' P h ↔ ∀ z : FiniteExtensionPoint R, z.Gd ρ j k k' P h → z.x r = 0 := by
  rw [CrystallineQuotientIdeal, mem_sInf]
  constructor
  · intro a z hz
    obtain ⟨σ, hσ⟩ := ((LocalLiftingRing.ptInt p E R z.pt fd).2.2 n _ ρb ρ u.1).1
    exact a ⟨z.pt, σ, hσ, (z.iff hj t.1 fd' le hσ).2 hz, z.ker.symm⟩
  · rintro a _ ⟨x, σ, hσ, s, rfl⟩
    obtain ⟨z, rfl⟩ := exists_finiteExtensionPoint_pt_eq t fd u x
    rw [z.ker]; exact a z ((z.iff hj t.1 fd' le hσ).1 s)
theorem FiniteExtensionPoint.Gd.dep {z : FiniteExtensionPoint R} (t : LocalLiftingRing.At p k P) (fd : FiniteDimensional ℚ_[p] E)
    (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ) (hj : Ind j P) (fd' : FiniteDimensional ℚ k') (le : k ≤ k')
    {h : LocalLiftingRing.HodgeTateWeightFamily p} (s : z.Gd ρ j k k' P h) : LocalLiftingRing.Dep k P h :=
  have ⟨_, hσ⟩ := ((LocalLiftingRing.ptInt p E R z.pt fd).2.2 n _ ρb ρ u.1).1
  dep_of_dR (local_admissibility_laws p) ((z.iff hj t.1 fd' le hσ).2 s).1

section
variable {C : Type} [CommRing C] (f : R.R →+* C)
theorem hom_psh_rG_of_isHom (u : IsHom (loc k P) ρ) : Hom (localGaloisComap j k P) (psh f (rG j ρ)) := fun a ha b hb => by
  simp only [psh, rG, map_mul, u _ ha _ hb]
theorem Cts_psh_rG (u : LocalLiftingRing.Cont (loc k P) (maximalIdeal R.R) ρ)
    (h : ∀ r ∈ maximalIdeal R.R, ∃ m, (p : C) ∣ f r ^ m) : IsPadicContinuousAtOne (localGaloisComap j k P) (psh f (rG j ρ)) :=
  fun m => by
    obtain ⟨N, hN⟩ := pow_dvd p _ f h m
    obtain ⟨U, hU, e⟩ := u N
    have : res j ⁻¹' U ∈ nhds (1 : Γ p) :=
      (res_cont j).continuousAt.preimage_mem_nhds (by rwa [map_one])
    obtain ⟨K, hK, h3⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 this
    refine ⟨K.fixingSubgroup, K.fixingSubgroup_isOpen, fun g hg hH a b => ?_⟩
    convert hN N le_rfl _ (e _ (h3 hg) hH a b) using 1
    rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, Matrix.one_apply, Matrix.one_apply, apply_ite f,
      map_one, map_zero]; rfl
theorem map_algebraMap_padicInt₃ [Algebra ℤ_[p] C] (c : Coef p C) (z : ℤ_[p]) :
    f (algebraMap _ _ z) = algebraMap _ _ z :=
  have := c.2
  DFunLike.congr_fun (padicInt_ringHom_ext_of_isHausdorff (f.comp (algebraMap _ _)) (algebraMap _ _)) z
end
theorem FiniteExtensionPoint.rep (z : FiniteExtensionPoint R) (hj : Ind j P) (fd : FiniteDimensional ℚ k)
    (u : LocalLiftingRing.IsLift E (loc k P) ρb (maximalIdeal R.R) ρ) (a : ℤ) :
    IsRepL (localGaloisComap j k P) (toL (tw a (psh z.x.toRingHom (rG j ρ)))) :=
  G.isRepL_of (isOpen_localGaloisSubgroup hj k) (hom_tw (hom_psh_rG_of_isHom _ u.hom) a) (isPadicContinuousAtOne_tw (Cts_psh_rG _ u.cont z.nil) a)

theorem isFiniteFlatAlgebra_quotient_inf_ker {ι : Type} (z : ι → FiniteExtensionPoint R) (F : Finset ι) :
    FF p (R.R ⧸ F.inf fun i => RingHom.ker (z i).x) := by
  let f : R.R →ₐ[ℤ_[p]] ∀ i : F, OE (z i).F := AlgHom.pi fun i => (z i).x
  have e : (F.inf fun i => RingHom.ker (z i).x) = RingHom.ker f := Ideal.ext fun r => by
    simp [Submodule.mem_finsetInf, RingHom.mem_ker, f, funext_iff]
  rw [e]
  have := fun i => (z i).fd
  have inj := Ideal.kerLiftAlg_injective f
  have : Module.Finite ℤ_[p] (R.R ⧸ RingHom.ker f) :=
    .of_injective (Ideal.kerLiftAlg f).toLinearMap inj
  have : Module.IsTorsionFree ℤ_[p] (R.R ⧸ RingHom.ker f) :=
    inj.moduleIsTorsionFree _ fun a b => map_smul (Ideal.kerLiftAlg f) a b
  exact ⟨‹_›, inferInstance⟩
end
end BreuilKisin.PointClosedness
end
section

open IsLocalRing Ideal PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink

namespace BreuilKisin.PointClosedness
attribute [local instance] padicIntAlgebra₂
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl p)} {P : Ideal Zb} {j : Qb →+* Qp p} {k k' : Fld} {h : LocalLiftingRing.HodgeTateWeightFamily p}

theorem sep_inf {ι : Type} (z : ι → FiniteExtensionPoint R) (F : Finset ι) {I : Ideal R.R}
    (e : I = F.inf fun i => RingHom.ker (z i).x) (a : R.R ⧸ I) (ha : a ≠ 0) :
    ∃ (i : ι) (x : (R.R ⧸ I) →ₐ[ℤ_[p]] OE (z i).F),
      x.toRingHom.comp (Ideal.Quotient.mk I) = (z i).x.toRingHom ∧ x a ≠ 0 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  have : ¬ ∀ i ∈ F, r ∈ RingHom.ker (z i).x := fun c =>
    ha (Ideal.Quotient.eq_zero_iff_mem.2 (e ▸ Submodule.mem_finsetInf.2 c))
  push Not at this
  obtain ⟨i, hi, c⟩ := this
  exact ⟨i, Ideal.Quotient.liftₐ I (z i).x fun a ha => Submodule.mem_finsetInf.1 (e ▸ ha) i hi,
    RingHom.ext fun _ => rfl, c⟩

theorem tower (hF : T.Fn p) (hSq : T.RectangularToSquare p) (hI : T.Int p) (hO : T.Ops p) (t : LocalLiftingRing.At p k P)
    (fd : FiniteDimensional ℚ_[p] E) (L : LocalLiftingRing.Large E k P) (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ)
    (hj : Ind j P) (fd' : FiniteDimensional ℚ k') (le : k ≤ k') {z₀ : FiniteExtensionPoint R}
    (h₀ : z₀.Gd ρ j k k' P h) : ∃ (a : ℕ) (I : ℕ → Ideal R.R),
    (∀ m, IsCrystallineWithBasis (localGaloisComap j k' P) (psh (Ideal.Quotient.mk (I m)) (tw (-a) (rG j ρ))) (2 * a)) ∧
    (∀ m, IsCrystallineWithBasis (localGaloisComap j k' P) (psh (Ideal.Quotient.mk (I m)) (dualCyclotomicTwist (2 * a) (tw (-a) (rG j ρ)))) (2 * a)) ∧
    (∀ m, Sep ((Ideal.Quotient.mkₐ ℤ_[p] (I m)).comp (oR R)) fun _ x =>
      SL (localGaloisComap j k' P) (localGaloisComap j k' P) (fun γ => (wt h j γ).map (· + (a : ℤ)))
        (toL (psh (x.toRingHom.comp (Ideal.Quotient.mk (I m))) (tw (-a) (rG j ρ))))) ∧
    I 0 ≠ ⊤ ∧ ∀ (C : Type) [CommRing C] [Algebra ℤ_[p] C] (f : R.R →ₐ[ℤ_[p]] C), FF p C →
      (∀ r ∈ maximalIdeal R.R, ∃ m, (p : C) ∣ f.toRingHom r ^ m) →
      CrystallineQuotientIdeal R ρ k k' P h ≤ RingHom.ker f.toRingHom → Tower R.R C I f := by
  classical
  obtain ⟨a, ha⟩ := wt_bdd fd (wt_dep hj L (h₀.dep t fd u hj fd' le))
  let z : {z : FiniteExtensionPoint R // z.Gd ρ j k k' P h} → FiniteExtensionPoint R := Subtype.val
  have n0 : RingHom.ker z₀.x ≠ ⊤ := RingHom.ker_ne_top _
  choose F hF' using chevalley_finset_inf_le_iInf_sup_pow R (fun i => RingHom.ker (z i).x) ⟨z₀, h₀⟩ n0
  obtain ⟨F', mo, m0, mF⟩ : ∃ F' : ℕ → Finset {z : FiniteExtensionPoint R // z.Gd ρ j k k' P h},
      (∀ m m', m ≤ m' → F' m ⊆ F' m') ∧ ⟨z₀, h₀⟩ ∈ F' 0 ∧ ∀ N, F N ⊆ F' N :=
    ⟨fun m => insert ⟨z₀, h₀⟩ ((Finset.range (m + 1)).biUnion F), fun m m' e =>
      Finset.insert_subset_insert _ (Finset.biUnion_subset_biUnion_of_subset_left _
        (Finset.range_mono (by omega))), Finset.mem_insert_self _ _, fun N i hi =>
      Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨N, by simp, hi⟩)⟩
  let I := fun m => (F' m).inf fun i => RingHom.ker (z i).x
  have ff : ∀ m, FF p (R.R ⧸ I m) := fun m => isFiniteFlatAlgebra_quotient_inf_ker z _
  have sl : ∀ i, SL (localGaloisComap j k P) (localGaloisComap j k' P) (fun γ => (wt h j γ).map (· + (a : ℤ)))
      (toL (psh (z i).x.toRingHom (tw (-a) (rG j ρ)))) := fun i => by
    rw [psh_tw _ (z i).x.commutes]; exact (SL.tw_iff _ _).1 i.2
  have ad : ∀ i, IsCrystallineWithBasis (localGaloisComap j k' P) (psh (z i).x.toRingHom (tw (-a) (rG j ρ))) (2 * a) := fun i =>
    (sl i).adm hI (z i).fd (locH_anti₂ le) fun γ b hb => by
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
      exact ha γ c hc
  have q : ∀ m (c : ℤ_[p]), Ideal.Quotient.mk (I m) (algebraMap _ _ c) = algebraMap _ _ c :=
    fun _ _ => rfl
  have A1 : ∀ m, IsCrystallineWithBasis (localGaloisComap j k' P) (psh (Ideal.Quotient.mk (I m)) (tw (-a) (rG j ρ))) (2 * a) :=
    fun m => by
      refine hSq _ n _ _ _ (ff m) ?_ (isOpen_localGaloisSubgroup hj k') ?_ ?_
      · refine ⟨fun c hc => by_contra fun c0 => ?_⟩
        obtain ⟨i, x, -, e⟩ := sep_inf z _ rfl c c0
        exact e (hc.map x).eq_zero
      · refine hO.pts _ n _ _ _ (ff m) fun c hc => ?_
        obtain ⟨i, x, e, e'⟩ := sep_inf z _ rfl c hc
        exact ⟨(z i).F, x, (z i).fd, e', by rw [psh_psh, e]; exact admS_imp_adm1 (ad i)⟩
      · refine hO.pts _ n _ _ _ (ff m) fun c hc => ?_
        obtain ⟨i, x, e, e'⟩ := sep_inf z _ rfl c hc
        refine ⟨(z i).F, x, (z i).fd, e', ?_⟩
        rw [psh_detTwist _ x.commutes, psh_psh, e]
        exact admS_imp_adm1 (hO.dual _ n _ _ _ (coef_integers_of_finiteDimensional (z i).fd) (ad i))
  have an : Antitone I := fun m m' e r hr => Submodule.mem_finsetInf.2 fun i hi =>
    Submodule.mem_finsetInf.1 hr i (mo m m' e hi)
  have n1 : I 0 ≤ RingHom.ker z₀.x := fun r hr => Submodule.mem_finsetInf.1 hr ⟨z₀, h₀⟩ m0
  refine ⟨a, I, A1, fun m => ?_, fun m c hc => ?_, ne_top_of_le_ne_top n0 n1,
    fun C _ _ f fC nil hf => ⟨an, ff, fC, fun b => ?_⟩⟩
  · rw [psh_detTwist _ (q m)]
    exact hO.dual _ n _ _ _ (hF _ (ff m)).1 (A1 m)
  · obtain ⟨i, x, e, e'⟩ := sep_inf z _ rfl c hc
    refine ⟨(z i).F, (z i).le, x, (z i).fd, AlgHom.ext fun o => ?_, e', ?_⟩
    · exact (DFunLike.congr_fun e _).trans (DFunLike.congr_fun (z i).comp o)
    · have := (sl i).res (locH_anti₂ le)
      rw [← e] at this
      exact this
  · obtain ⟨N, hN⟩ := pow_dvd p _ _ nil b
    refine ⟨N, fun r hr => ?_⟩
    have h1 : I N ≤ (F N).inf fun i => RingHom.ker (z i).x := Finset.inf_mono (mF N)
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 (hF' N (h1 hr))
    have : f s = 0 := hf ((mem_IS t fd u hj fd' le).2 fun y hy => mem_iInf.1 hs ⟨y, hy⟩)
    rw [map_add, this, zero_add]
    exact hN N le_rfl w hw

theorem adm1_of_subsingleton {C : Type} [CommRing C] [Algebra ℤ_[p] C] [Subsingleton C] (H : Subgroup (Γ p))
    (τ : Γ p → GL (Fin n) C) (a : ℕ) : TPowMemSpanInvariants H τ a :=
  have := (aB (p := p) C).codomain_trivial
  ⟨0, 0, 0, fun _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩

theorem lim2 (hL : T.Lim p) {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) {I : ℕ → Ideal R.R}
    {τ : Γ p → GL (Fin n) R.R} {a : ℤ} {b : ℕ}
    (h1 : ∀ m, IsCrystallineWithBasis H (psh (Ideal.Quotient.mk (I m)) (tw a τ)) b)
    (h2 : ∀ m, IsCrystallineWithBasis H (psh (Ideal.Quotient.mk (I m)) (dualCyclotomicTwist b (tw a τ))) b)
    {C : Type} [CommRing C] [Algebra ℤ_[p] C] {f : R.R →ₐ[ℤ_[p]] C} (w : Tower R.R C I f) :
    TPowMemSpanInvariants H (tw a (psh f.toRingHom τ)) b ∧ TPowMemSpanInvariants H (dualCyclotomicTwist b (tw a (psh f.toRingHom τ))) b := by
  rw [← psh_tw _ f.commutes, ← psh_detTwist _ f.commutes]
  exact ⟨hL _ _ I f n b H _ o w h1, hL _ _ I f n b H _ o w h2⟩

theorem closed (hF : T.Fn p) (hSq : T.RectangularToSquare p) (hI : T.Int p) (hO : T.Ops p) (hL : T.Lim p)
    (hT : T.LimitHodgeTateWeights₂ p) (t : LocalLiftingRing.At p k P)
    (fd : FiniteDimensional ℚ_[p] E) (L : LocalLiftingRing.Large E k P) (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ)
    (hj : Ind j P) (fd' : FiniteDimensional ℚ k') (le : k ≤ k') (z : FiniteExtensionPoint R)
    (hz : CrystallineQuotientIdeal R ρ k k' P h ≤ RingHom.ker z.x) : z.Gd ρ j k k' P h := by
  by_cases e : ∃ z₀ : FiniteExtensionPoint R, z₀.Gd ρ j k k' P h
  swap
  · exact absurd (hz ((mem_IS t fd u hj fd' le (r := 1)).2 fun y hy => (e ⟨y, hy⟩).elim))
      ((ne_top_iff_one _).1 (RingHom.ker_ne_top _))
  obtain ⟨z₀, h₀⟩ := e
  obtain ⟨a, I, A1, A2, S, n0, tw'⟩ := tower hF hSq hI hO t fd L u hj fd' le h₀
  have w := tw' _ z.x (ffO z.fd) z.nil hz
  have o := isOpen_localGaloisSubgroup hj k'
  obtain ⟨b1, b2⟩ := lim2 hL o A1 A2 w
  have ad := hSq _ n _ _ _ (ffO z.fd) inferInstance o b1 b2
  have r := z.rep hj t.1 u.1 (-a)
  have r' : IsRepL (localGaloisComap j k' P) _ := ⟨o, fun x hx y hy => r.2.1 x (locH_anti₂ le hx) y (locH_anti₂ le hy),
    r.2.2.mono (locH_anti₂ le)⟩
  refine (SL.tw_iff a _).2 (SL.desc (locH_anti₂ le) r ((hI _ n _ _ _ z.fd r').1 ad).1 ?_)
  rw [← psh_tw _ z.x.commutes] at r' ad ⊢
  exact hT _ E z.F z.le (oR R) I z.x n _ _ _ _ z.fd z.comp w
    (fun γ γ' c => by rw [wt_dep hj L (h₀.dep t fd u hj fd' le) γ γ' c]) A1
    (fun m c hc => let ⟨E', l, x, a1, a2, a3, a4⟩ := S m c hc; ⟨E', l, x, a1, a2, a3, a4.1.1, a4.2.2⟩)
    ⟨0, n0⟩ r' ad
end BreuilKisin.PointClosedness

namespace BreuilKisin
open PointClosedness
attribute [local instance] padicIntAlgebra₂
theorem cl (hF : ∀ (p : ℕ) [Fact p.Prime], T.Fn p) (hSq : ∀ (p : ℕ) [Fact p.Prime], T.RectangularToSquare p)
    (hI : ∀ (p : ℕ) [Fact p.Prime], T.Int p) (hO : ∀ (p : ℕ) [Fact p.Prime], T.Ops p)
    (hL : ∀ (p : ℕ) [Fact p.Prime], T.Lim p) (hT : ∀ (p : ℕ) [Fact p.Prime], T.LimitHodgeTateWeights₂ p) : T.Cl := by
  intro n p _ k k' P E ρb R ρ h t fd L u le fd'
  obtain ⟨j, hj⟩ := exists_ind t.2.1 t.2.2
  have m := fun r => mem_IS (h := h) (r := r) t fd u hj fd' le
  refine ⟨⟨(isRadical_iff_quotient_reduced _).1 fun r ⟨b, hb⟩ => (m r).2 fun z hz => ?_,
    fun r hr => (m r).2 fun z hz => ?_, fun x σ hσ => ?_⟩, fun j hj => ?_⟩
  · have := (m _).1 hb z hz
    rw [map_pow] at this
    exact eq_zero_of_pow_eq_zero this
  · have := (m _).1 hr z hz
    rw [map_mul, map_natCast] at this
    exact (coef_integers_of_finiteDimensional z.fd).1 _ this
  · obtain ⟨z, rfl⟩ := exists_finiteExtensionPoint_pt_eq t fd u x
    rw [z.iff hj t.1 fd' le hσ, z.ker]
    exact ⟨closed (hF p) (hSq p) (hI p) (hO p) (hL p) (hT p) t fd L u hj fd' le z,
      fun s r hr => (m r).1 hr z s⟩
  by_cases e : ∃ z₀ : FiniteExtensionPoint R, z₀.Gd ρ j k k' P h
  · obtain ⟨z₀, h₀⟩ := e
    obtain ⟨a, I, A1, A2, -, -, w⟩ := tower (hF p) (hSq p) (hI p) (hO p) t fd L u hj fd' le h₀
    refine ⟨a, 2 * a, fun C _ _ f ff nil hf => ?_⟩
    obtain ⟨f', rfl⟩ : ∃ f' : R.R →ₐ[ℤ_[p]] C, f'.toRingHom = f := ⟨⟨f, map_algebraMap_padicInt₃ f (hF p C ff).1⟩, rfl⟩
    exact lim2 (hL p) (isOpen_localGaloisSubgroup hj k') A1 A2 (w C f' ff nil hf)
  · refine ⟨0, 0, fun C _ _ f _ _ hf => ?_⟩
    have : f 1 = 0 := hf ((mem_IS t fd u hj fd' le (r := 1)).2 fun y hy => (e ⟨y, hy⟩).elim)
    have := subsingleton_of_zero_eq_one (this.symm.trans (map_one f))
    exact ⟨adm1_of_subsingleton _ _ _, adm1_of_subsingleton _ _ _⟩
end BreuilKisin
end
section

open IsLocalRing Ideal PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink

namespace BreuilKisin.PointClosedness
attribute [local instance] padicIntAlgebra₂
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl p)} {P : Ideal Zb} {j : Qb →+* Qp p} {k k' k'' : Fld} {h : LocalLiftingRing.HodgeTateWeightFamily p}

theorem bdd_fin {C C₁ : Type} [CommRing C] [Algebra ℤ_[p] C] [CommRing C₁] [Module.Finite ℤ_[p] C]
    (o : OE E →ₐ[ℤ_[p]] C) (q : C →+* C₁) : Bdd (q.comp o.toRingHom) q := by
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := C)
  refine ⟨m, fun i => q (b i), fun a => ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hb ▸ Submodule.mem_top (x := a))
  refine ⟨fun i => algebraMap _ _ (c i), ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Algebra.smul_def, map_mul, ← o.commutes]; rfl

theorem ext_A (t : LocalLiftingRing.At p k P) (fd : FiniteDimensional ℚ_[p] E) (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ)
    (hj : Ind j P) (z : FiniteExtensionPoint R) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (oA : OE z.F →ₐ[ℤ_[p]] A)
    (cA : Coef p A) {τ : Γ p → GL (Fin n) A} (h1 : Hom (localGaloisComap j k P) τ) (h2 : IsPadicContinuousAtOne (localGaloisComap j k P) τ)
    (h3 : ∀ g ∈ localGaloisComap j k P, ∀ a b, (p : A) ∣ (τ g).val a b - oA (z.x ((rG j ρ g).val a b))) :
    ∃ F : R.R →ₐ[ℤ_[p]] A, F.comp (oR R) = oA.comp (inc z.le) ∧
      (∀ r ∈ maximalIdeal R.R, ∃ m, (p : A) ∣ F.toRingHom r ^ m) ∧
      ∀ g ∈ localGaloisComap j k P, psh F.toRingHom (rG j ρ) g = τ g := by
  let : Algebra (LocalLiftingRing.OE z.F) A := (oA.toRingHom.comp (eO z.F).symm.toRingHom).toAlgebra
  obtain ⟨ϖ, -, w1, w2⟩ := LocalLiftingRing.unif z.fd
  have := t.1
  have := cA.2
  have lam : ∀ o : LocalLiftingRing.OE z.F, ‖(o : Ql p)‖ < 1 → algebraMap _ A o ∈ span {algebraMap _ A ϖ} :=
    fun o ho => mem_span_singleton.2 (map_dvd _ (w2 o ho))
  have pm : (p : A) ∈ span {algebraMap _ A ϖ} := by simpa using lam p LocalLiftingRing.norm_natCast_coefficientRing_lt_one
  have pl : span {(p : A)} ≤ span {algebraMap _ A ϖ} := (span_singleton_le_iff_mem _).2 pm
  obtain ⟨m, hm⟩ := O_nil (a := (eO z.F).symm ϖ) w1
  have hm' : (p : A) ∣ algebraMap _ A ϖ ^ m := by
    have := map_dvd oA hm
    rwa [map_natCast, map_pow] at this
  have c : IsAdicComplete (span {algebraMap _ A ϖ}) A := compl_of m (by
    rw [span_singleton_pow, span_singleton_le_span_singleton, pow_succ]; exact hm'.mul_right _) pl
  have e := Function.leftInverse_invFun (res_inj j)
  obtain ⟨F, f1, f2, f3⟩ := LocalLiftingRing.A.alg.ext z.le fd (LocalLiftingRing.B.closed_loc k P) u c lam
    (σ := fun g => τ (Function.invFun (res j) g))
    ⟨loc_all hj fun x hx => loc_all hj fun y hy => by
      simp only [← map_mul (res j), e x, e y, e (x * y)]; exact h1 x hx y hy, fun N => by
      obtain ⟨U, o, hU⟩ := h2 N
      obtain ⟨k₁, -, f₁, le⟩ := sub_fld hj k o
      refine ⟨_, LocalLiftingRing.Gal_nhds k₁ f₁, fun g hg hg' a b => ?_⟩
      obtain ⟨γ, rfl⟩ := res_surj hj.max hj hg'.1
      rw [e γ]
      refine pow_right_mono pl N ?_
      rw [span_singleton_pow, mem_span_singleton]
      exact hU γ (le ((mem_localGaloisSubgroup_iff hj).2 hg)) hg' a b, loc_all hj fun g hg a b => by
      obtain ⟨o, o1, o2⟩ := u.1.red _ hg a b
      refine ⟨LocalLiftingRing.inc z.le o, ?_, o2⟩
      rw [e g]
      have := lam (eO _ (z.x _)) (LocalLiftingRing.pt_lt z.pt o1)
      rw [map_sub, map_sub, map_sub] at this
      have i : eO z.F (z.x (algebraMap _ _ o)) = LocalLiftingRing.inc z.le o := Subtype.ext (z.pt.commutes o)
      rw [i] at this
      have := add_mem (pl (mem_span_singleton.2 (h3 g hg a b))) this
      convert this using 1
      exact (sub_add_sub_cancel _ _ _).symm⟩
  refine ⟨⟨F, map_algebraMap_padicInt₃ F cA⟩, AlgHom.ext fun o => f1 _, fun r hr => ⟨m, ?_⟩, fun g hg => ?_⟩
  · exact hm'.trans (pow_dvd_pow_of_dvd (mem_span_singleton.1 (f2 r hr)) m)
  · exact (f3 _ hg).trans (congrArg τ (e g))

theorem uniq (fd : FiniteDimensional ℚ_[p] E) (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ) (hj : Ind j P)
    {E' : PadicCoeffField p} (fd' : FiniteDimensional ℚ_[p] E') {A A' C : Type} [CommRing A] [CommRing A']
    [CommRing C] {o : OE E' →+* C} {F : A →+* C} {F' : A' →+* C} (b : Bdd o F) (b' : Bdd o F')
    {f : R.R →+* A} {f' : R.R →+* A'} (a : ∀ r ∈ maximalIdeal R.R, ∃ m, (p : A) ∣ f r ^ m)
    (a' : ∀ r ∈ maximalIdeal R.R, ∃ m, (p : A') ∣ f' r ^ m)
    (e : ∀ x, F (f (oR R x)) = F' (f' (oR R x)))
    (e' : ∀ g ∈ localGaloisComap j k P, ∀ x y, F (f ((rG j ρ g).val x y)) = F' (f' ((rG j ρ g).val x y))) (r) :
    F (f r) = F' (f' r) := by
  have := (coef_integers_of_finiteDimensional fd').2
  have : IsNoetherianRing (OE E') := .of_finite ℤ_[p] _
  refine sub_eq_zero.1 (bdd_haus (p := p) b b' fun m => ?_)
  obtain ⟨N, hN⟩ := pow_dvd p _ f a m
  obtain ⟨N', hN'⟩ := pow_dvd p _ f' a' m
  obtain ⟨s, hs, d⟩ := LocalLiftingRing.A.univ_gen fd u r (max N N')
  obtain ⟨c, hc⟩ := hN _ (le_max_left _ _) _ d
  obtain ⟨c', hc'⟩ := hN' _ (le_max_right _ _) _ d
  have : F (f s) = F' (f' s) := by
    clear d hc hc'
    induction hs using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨g, hg, x, y, rfl⟩ := hy
      obtain ⟨γ, rfl⟩ := res_surj hj.max hj hg.1
      exact e' γ hg x y
    | algebraMap o => exact e ((eO E).symm o)
    | add a b _ _ u v => simp only [map_add, u, v]
    | mul a b _ _ u v => simp only [map_mul, u, v]
  refine ⟨c, c', ?_⟩
  have h1 := congrArg F hc
  have h2 := congrArg F' hc'
  simp only [map_sub, map_mul, map_pow, map_natCast] at h1 h2
  rw [mul_sub, ← h1, ← h2, this]; ring

theorem key (cl : T.Cl) (hSq : T.RectangularToSquare p) (hLoc : T.Loc p) (t : LocalLiftingRing.At p k P)
    (fd : FiniteDimensional ℚ_[p] E) (L : LocalLiftingRing.Large E k P) (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ)
    (le' : k ≤ k') (fd' : FiniteDimensional ℚ k') (le'' : k ≤ k'') (fd'' : FiniteDimensional ℚ k'')
    (z : FiniteExtensionPoint R) {C : Type} [CommRing C] [Algebra ℤ_[p] C] {o : OE z.F →ₐ[ℤ_[p]] C}
    {y : C →ₐ[ℤ_[p]] OE z.F} (th : Thick o y) (f : R.R →ₐ[ℤ_[p]] C)
    (fo : f.comp (oR R) = o.comp (inc z.le)) (fy : y.toRingHom.comp f.toRingHom = z.x.toRingHom)
    (g' : CrystallineQuotientIdeal R ρ k k' P h ≤ RingHom.ker z.x) (g'' : CrystallineQuotientIdeal R ρ k k'' P h ≤ RingHom.ker f.toRingHom)
    {B C₁ : Type} [CommRing B] [CommRing C₁] (φ : B →+* C₁) (oB : OE z.F →+* B) (q : C →+* C₁)
    (b1 : IsUnit (p : B)) (b2 : Function.Surjective φ) (b3 : ∀ b, φ b = 0 → IsNilpotent b)
    (b4 : φ.comp oB = q.comp o.toRingHom) : ∃ f' : R.R →+* B, (∀ r, φ (f' r) = q (f r)) ∧
      (∀ a, f' (oR R a) = oB (inc z.le a)) ∧ CrystallineQuotientIdeal R ρ k k' P h ≤ RingHom.ker f' := by
  obtain ⟨j, hj⟩ := exists_ind t.2.1 t.2.2
  have := t.1
  have fy' : ∀ r, y (f r) = z.x r := fun r => DFunLike.congr_fun fy r
  have gd : z.Gd ρ j k k' P h := by
    obtain ⟨σ, hσ⟩ := ((LocalLiftingRing.ptInt p E R z.pt fd).2.2 n _ ρb ρ u.1).1
    exact (z.iff hj t.1 fd' le' hσ).1
      (((cl n p k k' P E ρb R ρ h t fd L u le' fd').1.pts _ σ hσ).1 (z.ker ▸ g'))
  obtain ⟨a, h₀, hc⟩ := (cl n p k k'' P E ρb R ρ h t fd L u le'' fd'').2 j hj
  have nil : ∀ r ∈ maximalIdeal R.R, ∃ m, (p : C) ∣ f.toRingHom r ^ m := fun r hr => by
    obtain ⟨m, c, hc⟩ := z.nil r hr
    obtain ⟨N, hN⟩ := th.nil (f r ^ m - p * o c) (by
      have : y (o c) = c := DFunLike.congr_fun th.sec c
      rw [map_sub, map_pow, map_mul, map_natCast, fy', this]; exact sub_eq_zero.2 hc)
    have := sub_dvd_pow_sub_pow (f r ^ m) (f r ^ m - p * o c) N
    rw [hN, sub_zero, sub_sub_cancel, ← pow_mul] at this
    exact ⟨_, (dvd_mul_right _ _).trans this⟩
  have ey : psh y.toRingHom (tw (-a) (psh f.toRingHom (rG j ρ))) =
      tw (-a) (psh z.x.toRingHom (rG j ρ)) := by rw [psh_tw _ y.commutes, psh_psh, fy]
  obtain ⟨c1, c2⟩ := hc _ z.x.toRingHom (ffO z.fd) z.nil fun r hr =>
    (fy' r).symm.trans ((congrArg y (g'' hr)).trans (map_zero y))
  obtain ⟨A, _, _, oA, ρA, a1, a2, a3, a4, a5, a6⟩ := hLoc z.F n h₀ _ _ C o y
    (tw (-a) (psh f.toRingHom (rG j ρ))) z.fd (isOpen_localGaloisSubgroup hj k) (isOpen_localGaloisSubgroup hj k'') (locH_anti₂ le'') th
    (hom_tw (hom_psh_rG_of_isHom _ u.1.hom) _) (isPadicContinuousAtOne_tw (Cts_psh_rG _ u.1.cont nil) _) (hc C _ th.ff nil g'').1
    (by rw [ey]; exact hSq _ n _ _ _ (ffO z.fd) inferInstance (isOpen_localGaloisSubgroup hj k'') c1 c2)
  have inv : ∀ g, cz (a : ℤ) g * cz (-a) g = (1 : ℤ_[p]) := fun g => by
    rw [← cyclotomicZPow_add, add_neg_cancel, cyclotomicZPow_zero]
  obtain ⟨F₀, f1, f2, f3⟩ := ext_A t fd u hj z oA a1 (hom_tw a2 a) (isPadicContinuousAtOne_tw a3 a) fun g hg b c => by
    have := (a4 g hg b c).mul_left (algebraMap ℤ_[p] A (cz a g))
    rw [tw_val_apply, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, mul_sub, ← mul_assoc, ← map_mul,
      inv, map_one, one_mul] at this
    rw [tw_val_apply, ← fy']; exact this
  obtain ⟨F, F1, F2, F3⟩ := a6 B C₁ φ oB q b1 b2 b3 b4
  have F1' : ∀ x, F (oA x) = oB x := fun x => DFunLike.congr_fun F1 x
  have f1' : ∀ x, F₀ (oR R x) = oA (inc z.le x) := fun x => DFunLike.congr_fun f1 x
  have b4' : ∀ x, φ (oB x) = q (o x) := fun x => DFunLike.congr_fun b4 x
  have := th.ff.1
  refine ⟨F.comp F₀.toRingHom, uniq (F := φ.comp F) fd u hj z.fd ?_ (bdd_fin o q) f2 nil
    (fun x => ?_) fun g hg b c => ?_, fun x => (congrArg F (f1' x)).trans (F1' _), fun r hr => ?_⟩
  · obtain ⟨m, b, hb⟩ := F2
    refine ⟨m, fun i => φ (b i), fun x => (hb x).imp fun c e => ?_⟩
    rw [RingHom.comp_apply, e, map_sum, ← b4]
    simp only [map_mul, RingHom.comp_apply]
  · change φ (F (F₀ _)) = q (f _)
    rw [f1', F1', b4']
    exact congrArg q (DFunLike.congr_fun fo x).symm
  · have e1 : F₀ ((rG j ρ g).val b c) = (tw a ρA g).val b c :=
      congrArg (fun u => u.val b c) (f3 g hg)
    have e2 : φ (F ((ρA g).val b c)) = q ((tw (-a) (psh f.toRingHom (rG j ρ)) g).val b c) :=
      congrArg (fun u => u.val b c) (F3 g hg)
    change φ (F (F₀ _)) = q (f _)
    rw [e1, tw_val_apply, map_mul, map_mul, e2, ← oA.commutes, F1', b4', o.commutes, ← map_mul, tw_val_apply,
      ← mul_assoc, ← map_mul, inv, map_one, one_mul]
    rfl
  · have : F₀ r = 0 := by_contra fun c => by
      obtain ⟨E', l, x, x1, x2, x3, -, x4⟩ := a5 _ c
      refine x3 ((mem_IS t fd u hj fd' le').1 hr ⟨E', z.le.trans l, x1, x.comp F₀,
        AlgHom.ext fun s => (congrArg x (f1' s)).trans (DFunLike.congr_fun x2 _)⟩ ?_)
      have s := (SL.tw_iff a _).1 gd
      rw [← ey] at s
      have s' := s.like (locH_anti₂ le') x4
      rw [← tw_tw (-a) (psh x.toRingHom ρA), neg_neg, ← psh_tw _ x.commutes a] at s'
      exact ((SL.tw_iff a _).2 s').congr (locH_anti₂ le') fun g hg =>
        congrArg (fun u => Matrix.GeneralLinearGroup.map (OE E').val.toRingHom
          (Matrix.GeneralLinearGroup.map x.toRingHom u)) (f3 g hg)
    exact (congrArg F this).trans (map_zero F)
end BreuilKisin.PointClosedness
end
section

open IsLocalRing Ideal PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink
open scoped TensorProduct

namespace BreuilKisin.PointClosedness
attribute [local instance] padicIntAlgebra₂
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl p)} {P : Ideal Zb} {j : Qb →+* Qp p} {k k' k'' : Fld} {h : LocalLiftingRing.HodgeTateWeightFamily p}

theorem isFiniteFlatAlgebra_quotient_ker_of_pow_le {O T C : Type} [CommRing O] [CommRing T] [CommRing C] [Algebra ℤ_[p] O]
    [Algebra ℤ_[p] T] [IsNoetherianRing T] [Module.Finite ℤ_[p] O] (o : O →ₐ[ℤ_[p]] T) (y : T →+* O)
    (hy : ∀ a, y (o a) = a) (g : T →+* C) (hp : IsUnit (p : C)) {N : ℕ}
    (hN : RingHom.ker y ^ N ≤ RingHom.ker g) : FF p (T ⧸ RingHom.ker g) := by
  let := o.toRingHom.toAlgebra
  have : IsScalarTower ℤ_[p] O T := .of_algebraMap_eq fun a => (o.commutes a).symm
  have := fin_quot y hy hN
  have : Module.Finite ℤ_[p] (T ⧸ RingHom.ker g) := .trans O _
  have : Module.IsTorsionFree ℤ_[p] (T ⧸ RingHom.ker g) := .of_smul_eq_zero fun r m e => by
    refine or_iff_not_imp_left.2 fun r0 => ?_
    obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective m
    have e' : g (algebraMap _ _ r * m) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.1 ((Algebra.smul_def r _).symm.trans e)
    have : IsUnit (g (algebraMap _ _ r)) := by
      rw [PadicInt.unitCoeff_spec r0, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast]
      exact (((Units.isUnit _).map _).map _).mul (hp.pow _)
    rw [map_mul, this.mul_right_eq_zero] at e'
    exact Ideal.Quotient.eq_zero_iff_mem.2 e'
  exact ⟨‹_›, inferInstance⟩

theorem key2 (cl : T.Cl) (hSq : T.RectangularToSquare p) (hLoc : T.Loc p) (t : LocalLiftingRing.At p k P)
    (fd : FiniteDimensional ℚ_[p] E) (L : LocalLiftingRing.Large E k P) (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ)
    (le' : k ≤ k') (fd' : FiniteDimensional ℚ k') (le'' : k ≤ k'') (fd'' : FiniteDimensional ℚ k'')
    (z : FiniteExtensionPoint R) {A : Type} [CommRing A] [Algebra ℤ_[p] A] [IsNoetherianRing A]
    (o : OE z.F →ₐ[ℤ_[p]] A) (y : A →ₐ[ℤ_[p]] OE z.F) (ι : R.R →ₐ[ℤ_[p]] A) (yo : ∀ a, y (o a) = a)
    (io : ∀ a, ι (oR R a) = o (inc z.le a)) (yi : ∀ r, y (ι r) = z.x r)
    (g' : CrystallineQuotientIdeal R ρ k k' P h ≤ RingHom.ker z.x)
    {B C₁ : Type} [CommRing B] [CommRing C₁] (φ : B →+* C₁) (oB : OE z.F →+* B) (g : A →+* C₁)
    {N : ℕ} (h1 : RingHom.ker y.toRingHom ^ N ≤ RingHom.ker g) (h2 : ∀ a, g a = 0 → y a = 0)
    (g'' : ∀ r ∈ CrystallineQuotientIdeal R ρ k k'' P h, g (ι r) = 0)
    (b1 : IsUnit (p : B)) (b2 : Function.Surjective φ) (b3 : ∀ b, φ b = 0 → IsNilpotent b)
    (b4 : ∀ a, φ (oB a) = g (o a)) : ∃ f' : R.R →+* B, (∀ r, φ (f' r) = g (ι r)) ∧
      (∀ a, f' (oR R a) = oB (inc z.le a)) ∧ CrystallineQuotientIdeal R ρ k k' P h ≤ RingHom.ker f' := by
  have := z.fd
  refine key cl hSq hLoc t fd L u le' fd' le'' fd'' z (o := (Ideal.Quotient.mkₐ ℤ_[p] _).comp o)
    (y := Ideal.Quotient.liftₐ (RingHom.ker g) y h2)
    ⟨isFiniteFlatAlgebra_quotient_ker_of_pow_le o y.toRingHom yo g (by simpa using b1.map φ) h1, AlgHom.ext yo, fun c hc => ?_⟩
    ((Ideal.Quotient.mkₐ ℤ_[p] _).comp ι) (AlgHom.ext fun a => congrArg (Ideal.Quotient.mk _) (io a))
    (RingHom.ext yi) g' (fun r hr => Ideal.Quotient.eq_zero_iff_mem.2 (g'' r hr)) φ oB
    (RingHom.kerLift g) b1 b2 b3 (RingHom.ext b4)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact ⟨N, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (h1 (pow_mem_pow hc N))⟩

theorem exists_baseChange_point_prime_eq_comap {Z O₀ O S : Type} [CommRing Z] [CommRing O₀] [CommRing O] [CommRing S] [Algebra Z O₀]
    [Algebra Z O] [Algebra Z S] [IsNoetherianRing S] [Module.Finite Z O] [IsDomain O₀] [IsBezout O₀]
    [IsDomain O] (i : O₀ →ₐ[Z] O) (hi : Function.Injective i) (s : O₀ →ₐ[Z] S) (x : S →ₐ[Z] O)
    (hx : ∀ a, x (s a) = i a) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra Z A)
      (_ : IsNoetherianRing A) (o : O →ₐ[Z] A) (y : A →ₐ[Z] O) (ι : S →ₐ[Z] A), (∀ a, y (o a) = a) ∧
      (∀ a, ι (s a) = o (i a)) ∧ (∀ r, y (ι r) = x r) ∧ ∀ 𝔮 : Ideal S, 𝔮.IsPrime →
        𝔮 ≤ RingHom.ker x → ∃ Q ≤ RingHom.ker y.toRingHom, Q.IsPrime ∧ 𝔮 = Q.comap ι.toRingHom := by
  let := i.toRingHom.toAlgebra
  let := s.toRingHom.toAlgebra
  have : IsScalarTower Z O₀ O := .of_algebraMap_eq fun a => (i.commutes a).symm
  have : IsScalarTower Z O₀ S := .of_algebraMap_eq fun a => (s.commutes a).symm
  have : Module.Finite O₀ O := .of_restrictScalars_finite Z _ _
  have : Module.IsTorsionFree O₀ O := Module.isTorsionFree_iff_algebraMap_injective.2 hi
  have : Module.Flat O₀ O := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 this)
  let y : S ⊗[O₀] O →ₐ[O₀] O := Algebra.TensorProduct.productMap ⟨x.toRingHom, hx⟩ (AlgHom.id _ _)
  have y1 : ∀ r, y (r ⊗ₜ 1) = x r := fun r => by simp [y]
  have y2 : ∀ a, y (1 ⊗ₜ a) = a := fun r => by simp [y]
  refine ⟨S ⊗[O₀] O, inferInstance, inferInstance, .of_finite S _,
    Algebra.TensorProduct.includeRight.restrictScalars Z, y.restrictScalars Z,
    IsScalarTower.toAlgHom Z S _, y2, fun a => (Algebra.TensorProduct.tmul_one_eq_one_tmul a), y1,
    fun 𝔮 hq le => ?_⟩
  have := RingHom.ker_isPrime x
  have := RingHom.ker_isPrime (y.restrictScalars Z).toRingHom
  have : (RingHom.ker (y.restrictScalars Z).toRingHom).LiesOver (RingHom.ker x) :=
    ⟨Ideal.ext fun r => by rw [RingHom.mem_ker, ← y1]; rfl⟩
  obtain ⟨Q, a, b, c⟩ := Ideal.exists_ideal_le_liesOver_of_le
    (RingHom.ker (y.restrictScalars Z).toRingHom) le
  exact ⟨Q, a, b, c.over⟩

theorem isBezout_ringOfIntegers (E : PadicCoeffField p) : IsBezout (OE E) :=
  have : ValuationRing (OE E) := ValuationRing.iff_dvd_total.2 ⟨fun a b => by
    have d : ∀ a b : OE E, ‖(b : Qp p)‖ ≤ ‖(a : Qp p)‖ → a ∣ b := fun a b e => by
      by_cases h : (a : Qp p) = 0
      · rw [h, norm_zero, norm_le_zero_iff] at e
        exact ⟨0, Subtype.ext (by simpa using e)⟩
      · simpa using map_dvd (eO E).symm (LocalLiftingRing.dvd_of_norm (a := eO E a) (b := eO E b) h e)
    exact (le_total _ _).imp (d a b) (d b a)⟩
  inferInstance

theorem comp_le (cl : T.Cl) (hSq : T.RectangularToSquare p) (hLoc : T.Loc p) (t : LocalLiftingRing.At p k P)
    (fd : FiniteDimensional ℚ_[p] E) (L : LocalLiftingRing.Large E k P) (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ)
    (le' : k ≤ k') (fd' : FiniteDimensional ℚ k') (le'' : k ≤ k'') (fd'' : FiniteDimensional ℚ k'')
    (z : FiniteExtensionPoint R) (g' : CrystallineQuotientIdeal R ρ k k' P h ≤ RingHom.ker z.x) {𝔮 : Ideal R.R} (hq : 𝔮.IsPrime)
    (q1 : CrystallineQuotientIdeal R ρ k k'' P h ≤ 𝔮) (q2 : 𝔮 ≤ RingHom.ker z.x) : CrystallineQuotientIdeal R ρ k k' P h ≤ 𝔮 := by
  have := z.fd
  have := isBezout_ringOfIntegers E
  obtain ⟨A, _, _, _, o, y, ι, yo, io, yi, gd⟩ := exists_baseChange_point_prime_eq_comap (inc z.le) (Subalgebra.inclusion_injective _)
    (oR R) z.x fun a => DFunLike.congr_fun z.comp a
  obtain ⟨Q, Q1, Q2, rfl⟩ := gd 𝔮 hq q2
  have := RingHom.ker_isPrime y.toRingHom
  generalize e : RingHom.ker y.toRingHom = 𝔭 at this Q1
  intro r hr
  obtain ⟨c, c1, c2⟩ := loc_krull 𝔭 Q (r := ι r) fun N => by
    let J := (Q ⊔ 𝔭 ^ (N + 1)).map (algebraMap A (Localization.AtPrime 𝔭))
    let g := (Ideal.Quotient.mk J).comp (algebraMap A (Localization.AtPrime 𝔭))
    have hg : ∀ a, g a = 0 ↔ algebraMap A (Localization.AtPrime 𝔭) a ∈ J := fun a =>
      Ideal.Quotient.eq_zero_iff_mem
    have pu : IsUnit (p : Localization.AtPrime 𝔭 ⧸ J) := by
      have : (p : A) ∈ 𝔭.primeCompl := fun c => by
        have c' : y (p : A) = 0 := (e.symm ▸ c : (p : A) ∈ RingHom.ker y.toRingHom)
        rw [map_natCast] at c'
        exact LocalLiftingRing.l_ne (l := p) (by simpa using congrArg Subtype.val c')
      simpa using (IsLocalization.map_units (Localization.AtPrime 𝔭) ⟨_, this⟩).map
        (Ideal.Quotient.mk J)
    obtain ⟨f', a, -, b⟩ := key2 cl hSq hLoc t fd L u le' fd' le'' fd'' z o y ι yo io yi g'
      (RingHom.id _) (g.comp o.toRingHom) g (N := N + 1)
      (fun a ha => (hg a).2 (mem_map_of_mem _ (mem_sup_right (e ▸ ha))))
      (fun a ha => by
        have : J ≤ maximalIdeal _ := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]
          exact map_mono (sup_le Q1 (pow_le_self N.succ_ne_zero))
        have := (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔭 a).1 (this ((hg a).1 ha))
        rwa [← e] at this)
      (fun s hs => (hg _).2 (mem_map_of_mem _ (mem_sup_left (q1 hs)))) pu Function.surjective_id
      (fun b hb => (show b = 0 from hb).symm ▸ IsNilpotent.zero) fun _ => rfl
    exact (hg _).1 ((a r).symm.trans (b hr))
  exact (Q2.mem_or_mem c2).resolve_left fun a => c1 (Q1 a)

theorem artinian_exists_forall_ideal_pow_eq_bot {F B : Type} [Field F] [CommRing B] [Algebra F B] (a : LiftingRingComputation.IsArtinLocalAlgebra F B) :
    ∃ N, ∀ I : Ideal B, I ≠ ⊤ → I ^ N = ⊥ := by
  obtain ⟨_, _, -⟩ := a
  have := IsArtinianRing.of_finite F B
  obtain ⟨N, hN⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal B).1 this
  exact ⟨N, fun I hI => le_bot_iff.1 ((pow_right_mono (le_maximalIdeal hI) N).trans hN.le)⟩

theorem liftingRing_quotient_formallySmooth (cl : T.Cl) (hSq : T.RectangularToSquare p) (hLoc : T.Loc p) (t : LocalLiftingRing.At p k P)
    (fd : FiniteDimensional ℚ_[p] E) (L : LocalLiftingRing.Large E k P) (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ)
    (le' : k ≤ k') (fd' : FiniteDimensional ℚ k') : LocalLiftingRing.FSmooth E (R.R ⧸ CrystallineQuotientIdeal R ρ k k' P h) := by
  intro B C _ _ _ _ aB aC φ hφ f hf
  obtain ⟨N, hN⟩ := artinian_exists_forall_ideal_pow_eq_bot aC
  obtain ⟨M, hM⟩ := artinian_exists_forall_ideal_pow_eq_bot aB
  obtain ⟨-, _, ⟨π⟩⟩ := aC
  let g := f.comp (Ideal.Quotient.mk _)
  have hg : ∀ o : LocalLiftingRing.OE E, π (g (algebraMap _ _ o)) = ⟨o, o.2.1⟩ := fun o =>
    (congrArg π (hf o)).trans (π.commutes _)
  let x : R.R →ₐ[LocalLiftingRing.OE E] Ql p := ⟨E.val.toRingHom.comp (π.toRingHom.comp g), fun o =>
    congrArg Subtype.val (hg o)⟩
  let z : FiniteExtensionPoint R := ⟨E, le_rfl, fd, ⟨x.toRingHom.codRestrict (OE E) fun r =>
    ⟨(π (g r)).2, LocalLiftingRing.pt_le R x r⟩, fun a => Subtype.ext (x.commutes _)⟩,
    AlgHom.ext fun a => Subtype.ext (x.commutes _)⟩
  have zx : ∀ r, z.x r = 0 ↔ π (g r) = 0 := fun r =>
    ⟨fun e => Subtype.ext (congrArg (fun a : OE E => (a : Qp p)) e),
      fun e => Subtype.ext (congrArg (fun a : E => (a : Qp p)) e)⟩
  have g0 : ∀ r ∈ CrystallineQuotientIdeal R ρ k k' P h, g r = 0 := fun r hr =>
    (congrArg f (Ideal.Quotient.eq_zero_iff_mem.2 hr)).trans (map_zero f)
  obtain ⟨f', a, b, c⟩ := key2 cl hSq hLoc t fd L u le' fd' le' fd' z (oR R) z.x (AlgHom.id _ _)
    (fun a => DFunLike.congr_fun z.comp a) (fun _ => rfl) (fun _ => rfl)
    (fun r hr => (zx r).2 (by rw [g0 r hr, map_zero])) (φ : B →+* C)
    ((algebraMap E B).comp ((LocalLiftingRing.A.oe E).comp (eO E).toRingHom)) g (N := N)
    (fun r hr => by
      have : RingHom.ker z.x.toRingHom ≤ (RingHom.ker π).comap g := fun s hs => (zx s).1 hs
      have := le_comap_pow g N (pow_right_mono this N hr)
      rwa [hN _ (RingHom.ker_ne_top π)] at this)
    (fun r hr => (zx r).2 (by rw [hr, map_zero])) g0
    (by simpa using (IsUnit.mk0 (p : E) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).map
          (algebraMap E B)) hφ
    (fun b hb => ⟨M, by
      have := pow_mem_pow (show b ∈ RingHom.ker φ from hb) M
      rwa [hM _ (RingHom.ker_ne_top φ)] at this⟩)
    fun a => (φ.commutes _).trans (hf _).symm
  exact ⟨Ideal.Quotient.lift _ f' c, fun o => b ((eO E).symm o), Ideal.Quotient.ringHom_ext
    (RingHom.ext a)⟩

theorem p_notMem {S : Rep n (Ol p) → Prop} {I 𝔮 : Ideal R.R} (q : LocalLiftingRing.IsQuot (loc k P) R ρ S I)
    (m : 𝔮 ∈ I.minimalPrimes) : (p : R.R) ∉ 𝔮 := fun c =>
  have ⟨y, a, b⟩ := exists_mul_mem_of_mem_minimalPrimes m c
  a (q.tf y b)
theorem IS_le {I : Ideal R.R} (fd : FiniteDimensional ℚ_[p] E)
    (u : LocalLiftingRing.IsLift E (loc k P) ρb (maximalIdeal R.R) ρ)
    (q : LocalLiftingRing.IsQuot (loc k P) R ρ (D.S k k' P h) I) : CrystallineQuotientIdeal R ρ k k' P h ≤ I := fun r hr => by
  rw [← ((isRadical_iff_quotient_reduced _).2 q.red).radical, ← sInf_minimalPrimes, mem_sInf]
  refine fun 𝔮 m => by_contra fun c => ?_
  obtain ⟨x, a, b⟩ := (LocalLiftingRing.dens p E R fd).1 𝔮 m.1.1 (p_notMem q m) r c
  obtain ⟨σ, hσ⟩ := ((LocalLiftingRing.ptInt p E R x fd).2.2 n _ ρb ρ u).1
  exact b (mem_sInf.1 hr ⟨x, σ, hσ, (q.pts x σ hσ).1 (m.1.2.trans a), rfl⟩)
end BreuilKisin.PointClosedness

namespace BreuilKisin
open PointClosedness
theorem kisin_potentially_crystalline_lifting_rings_of (cl : T.Cl) (hSq : ∀ (p : ℕ) [Fact p.Prime], T.RectangularToSquare p)
    (hLoc : ∀ (p : ℕ) [Fact p.Prime], T.Loc p) : LocalLiftingRing.CrystallineQuotientRingExists PadicHodge.D := by
  intro n p _ k P E ρb R ρ h fk hP hp fd L u k' le' fd'
  have t : LocalLiftingRing.At p k P := ⟨fk, hP, hp⟩
  have q := (cl n p k k' P E ρb R ρ h t fd L u le' fd').1
  refine ⟨_, q, liftingRing_quotient_formallySmooth cl (hSq p) (hLoc p) t fd L u le' fd', fun _ k'' I le'' fd'' q'' 𝔮 m => ?_⟩
  have le : I ≤ CrystallineQuotientIdeal R ρ k k' P h := fun r hr => mem_sInf.2 (by
    rintro _ ⟨x, σ, a, s, rfl⟩
    exact (q''.pts x σ a).2 ⟨s.1, cris_res (local_admissibility_laws p) fd'' (loc_mono le'')
      (iso_of_eq fun _ _ => rfl) s.2⟩ hr)
  obtain ⟨x, a, -⟩ := (LocalLiftingRing.dens p E R fd).1 𝔮 m.1.1 (p_notMem q m) 1
    ((ne_top_iff_one _).1 m.1.1.ne_top)
  obtain ⟨z, rfl⟩ := exists_finiteExtensionPoint_pt_eq t fd u x
  rw [z.ker] at a
  exact ⟨⟨m.1.1, le.trans m.1.2⟩, fun 𝔮' ⟨b, c⟩ d => m.2 ⟨b, comp_le cl (hSq p) (hLoc p) t fd L u le'
    fd' (le'.trans le'') fd'' z (m.1.2.trans a) b ((IS_le fd u.1 q'').trans c) (d.trans a)⟩ d⟩
end BreuilKisin
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal Matrix

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace BreuilKisin.LimitsOfData
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def cO (E : PadicCoeffField p) (δ : Γ p) : OE E →ₐ[ℤ_[p]] PadicComplexIntegers₃ p where
  toRingHom := ((W.cI δ).comp (OE E).val.toRingHom).codRestrict _ fun a => (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by
    change ‖((δ⁻¹ a : Qp p) : ℂ_[p])‖ ≤ 1
    rw [PadicComplex.norm_extends, norm_gal]; exact a.2.2)
  commutes' a := Subtype.ext (by
    rw [coe_algebraMap_padicComplexIntegers]
    change ((δ⁻¹ (algebraMap ℚ_[p] _ a) : Qp p) : ℂ_[p]) = _
    rw [AlgEquiv.commutes]; rfl)
theorem cO_val (E : PadicCoeffField p) (δ : Γ p) (a) : complexIntegersInclusion (cO E δ a) = ((δ⁻¹ a : Qp p) : ℂ_[p]) := rfl

section
variable {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A'] {n h : ℕ}
  {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) A}
theorem adm1_psh_of_admS (a : IsCrystallineWithBasis H ρ h) (x : A →ₐ[ℤ_[p]] A') : TPowMemSpanInvariants H (psh x.toRingHom ρ) h := by
  obtain ⟨P, Q, h1, h2⟩ := a
  refine ⟨n, P.map (mx x).B, Q.map (mx x).B, fun g hg => ?_, ?_⟩
  · conv_rhs => rw [← h1 g hg, Matrix.map_mul]
    congr 1
    · ext i j; exact (x_aB x _).symm
    · ext i j; exact (coeffMap_galois_comm x g _).symm
  · rw [← Matrix.map_mul, h2, map_smul', map_pow, coeffMap_period_t, Matrix.map_one _ (map_zero _) (map_one _)]
theorem isFiniteFlatAlgebra_of_jointly_injective {A'' : Type} [CommRing A''] [Algebra ℤ_[p] A''] (q : A →ₐ[ℤ_[p]] A') (y : A →ₐ[ℤ_[p]] A'')
    (h : ∀ a, q a = 0 → y a = 0 → a = 0) (f1 : FF p A') (f2 : FF p A'') : FF p A := by
  have := f1.1; have := f1.2; have := f2.1; have := f2.2
  have inj : Function.Injective (q.prod y).toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun a e => h a (congrArg Prod.fst e) (congrArg Prod.snd e)
  have := Module.Finite.of_injective _ inj
  have : Module.IsTorsionFree ℤ_[p] A := inj.moduleIsTorsionFree _ (map_smul _)
  exact ⟨‹_›, inferInstance⟩
end

theorem multiset_eq_of_forall_prod_map_eq {M M' : Multiset ℤ} {h : ℕ} {η : PadicComplexIntegers₃ p} (h0 : η ≠ 0) (hc : M.card = M'.card)
    (e : ∀ z : ℤ, (M.map fun a => η * ((z - h + a : ℤ) : PadicComplexIntegers₃ p)).prod =
      (M'.map fun a => η * ((z - h + a : ℤ) : PadicComplexIntegers₃ p)).prod) : M = M' := by
  have e1 : ∀ z : ℤ, (M.map fun a => z - (h - a)).prod = (M'.map fun a => z - (h - a)).prod := fun z => by
    have := e z
    simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hc] at this
    have := mul_left_cancel₀ (pow_ne_zero _ h0) this
    refine Int.cast_injective (α := PadicComplexIntegers₃ p) ?_
    simp only [← eq_intCast (Int.castRingHom (PadicComplexIntegers₃ p)), map_multiset_prod, Multiset.map_map, Function.comp_def,
      sub_sub_eq_add_sub] at this ⊢
    simpa only [sub_add_eq_add_sub] using this
  have e2 : ((M.map fun a => (h : ℤ) - a).map fun a => Polynomial.X - Polynomial.C a).prod =
      ((M'.map fun a => (h : ℤ) - a).map fun a => Polynomial.X - Polynomial.C a).prod :=
    Polynomial.funext fun z => by
      simpa [Polynomial.eval_multiset_prod] using e1 z
  have := congrArg Polynomial.roots e2
  rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this
  exact Multiset.map_injective sub_right_injective this

theorem ex_eps (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (γ : Γ p) : ∃ (ι : Type) (_ : Fintype ι) (b : ι → OE E)
    (c : ι → PadicComplexIntegers₃ p), (∀ i, cO E γ (b i) ≠ c i) ∧ ∀ δ : Γ p, (∀ a ∈ E, δ⁻¹ a = γ⁻¹ a) ∨ ∃ i, cO E δ (b i) = c i := by
  classical
  let r : Γ p → Sg E := fun δ => ((δ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp E.val
  have : ∀ τ : {τ : Sg E // τ ≠ r γ ∧ ∃ δ, r δ = τ}, ∃ (b : OE E) (c : PadicComplexIntegers₃ p), cO E γ b ≠ c ∧
      ∀ δ, r δ = τ → cO E δ b = c := by
    rintro ⟨_, h1, δ, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, r δ a ≠ r γ a := by
      by_contra! h; exact h1 (AlgHom.ext h)
    obtain ⟨n, y, hy⟩ := C_surj (((a : Qp p)) : ℂ_[p])
    have hn : ‖((p : Qp p) ^ n * a)‖ ≤ 1 := by
      rw [← PadicComplex.norm_extends]
      have := (mem_padicComplexInt_iff_norm_le_one₃ _).1 y.2
      rw [show (y : ℂ_[p]) = _ from hy.symm] at this
      simpa [PadicComplex.coe_eq] using this
    let b : OE E := ⟨p ^ n * a, mul_mem (pow_mem (natCast_mem _ _) _) a.2, hn⟩
    refine ⟨b, cO E δ b, fun e => ha ?_, fun δ' e => Subtype.ext ?_⟩
    · have : γ⁻¹ ((p : Qp p) ^ n * a) = δ⁻¹ ((p : Qp p) ^ n * a) := coe_inj (congrArg complexIntegersInclusion e)
      simp only [map_mul, map_pow, map_natCast] at this
      exact (mul_left_cancel₀ (pow_ne_zero n (show (p : Qp p) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)) this).symm
    · exact congrArg (fun t : Qp p => (t : ℂ_[p])) (AlgHom.congr_fun e ⟨b, b.2.1⟩)
  choose b c h1 h2 using this
  refine ⟨_, Fintype.ofFinite _, b, c, h1, fun δ => ?_⟩
  by_cases h : r δ = r γ
  · exact .inl fun a ha => AlgHom.congr_fun h ⟨a, ha⟩
  · exact .inr ⟨⟨r δ, h, δ, rfl⟩, h2 _ δ rfl⟩
end
end BreuilKisin.LimitsOfData

namespace BreuilKisin
open LimitsOfData
variable {p : ℕ} [Fact p.Prime]
theorem typ (hF : T.Fn p) (hS : T.RectangularToSquare p) (hO : T.Ops p) (hU : T.CrystallineUniformBound p) : T.LimitHodgeTateWeights₂ p := by
  intro R _ _ E E' le o I f n h H ρ M fd hf tw hM adm sep ⟨m₀, hm₀⟩ rep admy γ
  obtain ⟨K, _, rfl⟩ := (trans p).fixed H rep.1
  have : FiniteDimensional ℚ_[p] E := FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap
    (IntermediateField.inclusion_injective le)
  obtain ⟨η, h0, hpt⟩ := pt hO hU K h
  obtain ⟨ι, _, b, c, b1, b2⟩ := ex_eps E γ
  have key : ∀ m, ∃ a : Fin n → ℤ, HasHT K.fixingSubgroup (toL (psh f.toRingHom ρ)) γ (Finset.univ.val.map a) ∧
      (I m ≠ ⊤ → (M γ).card = n) ∧ ∀ (z : ℤ) (k : ℕ), (∀ r ∈ I m, (p : OE E') ^ k ∣ f r) → (p : PadicComplexIntegers₃ p) ^ k ∣
        (∏ i, (cO E γ (b i) - c i)) * (∏ l, η * ((z - h + a l : ℤ) : PadicComplexIntegers₃ p) -
          ((M γ).map fun a => η * ((z - h + a : ℤ) : PadicComplexIntegers₃ p)).prod) := fun m => by
    let J := I m ⊓ RingHom.ker f
    let q : (R ⧸ J) →ₐ[ℤ_[p]] R ⧸ I m := Ideal.Quotient.factorₐ ℤ_[p] inf_le_left
    let y : (R ⧸ J) →ₐ[ℤ_[p]] OE E' := Ideal.Quotient.liftₐ J f fun _ h => h.2
    have inj : ∀ a, q a = 0 → y a = 0 → a = 0 := fun a h1 h2 => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨Ideal.Quotient.eq_zero_iff_mem.1 h1, h2⟩
    have ff := isFiniteFlatAlgebra_of_jointly_injective q y inj (tw.ff m) tw.ffA
    have pts : ∀ a : R ⧸ J, a ≠ 0 → ∃ (F : PadicCoeffField p) (x : (R ⧸ J) →ₐ[ℤ_[p]] OE F), FiniteDimensional ℚ_[p] F ∧ x a ≠ 0 ∧
        TPowMemSpanInvariants K.fixingSubgroup (psh x.toRingHom (psh (Ideal.Quotient.mk J) ρ)) h ∧
        TPowMemSpanInvariants K.fixingSubgroup (psh x.toRingHom (dualCyclotomicTwist h (psh (Ideal.Quotient.mk J) ρ))) h := fun a ha => by
      by_cases h1 : q a = 0
      · refine ⟨E', y, fd, fun h2 => ha (inj a h1 h2), ⟨n, admy⟩, ?_⟩
        rw [PointClosedness.psh_detTwist _ y.commutes]
        exact ⟨n, hO.dual _ _ _ _ _ (hF _ tw.ffA).1 admy⟩
      · obtain ⟨F, -, x, f1, -, f2, -⟩ := sep m _ h1
        refine ⟨F, x.comp q, f1, f2, adm1_psh_of_admS (adm m) x, ?_⟩
        have := adm1_psh_of_admS (hO.dual _ _ _ _ _ (hF _ (tw.ff m)).1 (adm m)) x
        rw [PointClosedness.psh_detTwist _ x.commutes] at this
        rw [PointClosedness.psh_detTwist _ (x.comp q).commutes]
        exact this
    have red : IsReduced (R ⧸ J) := ⟨fun a ha => by_contra fun h0 => by
      obtain ⟨F, x, -, h1, -⟩ := pts a h0
      exact h1 (ha.map x).eq_zero⟩
    have ad := hS _ n h _ _ ff red rep.1
      (hO.pts _ n h _ _ ff fun a ha => let ⟨F, x, a1, a2, a3, _⟩ := pts a ha; ⟨F, x, a1, a2, a3⟩)
      (hO.pts _ n h _ _ ff fun a ha => let ⟨F, x, a1, a2, _, a3⟩ := pts a ha; ⟨F, x, a1, a2, a3⟩)
    obtain ⟨S, hS⟩ := hpt _ n _ ff (hF _ ff).1 ad
    obtain ⟨a, a1, a2⟩ := hS ((OE E').val.toRingHom.comp y.toRingHom) γ ((cO E' γ).comp y) fun _ => rfl
    choose F lF x x1 x2 x3 x4 x5 using fun (a : {a : R ⧸ I m // a ≠ 0}) => sep m a.1 a.2
    have hx : ∀ i δ, ∃ a : Fin n → ℤ, M δ = Finset.univ.val.map a ∧ ∀ z : ℤ, Algebra.TensorProduct.productMap
        ((cO _ δ).comp ((x i).comp q)) (AlgHom.id _ _) (S z) = ∏ l, η * ((z - h + a l : ℤ) : PadicComplexIntegers₃ p) := fun i δ => by
      obtain ⟨a, a1, a2⟩ := hS ((OE _).val.toRingHom.comp ((x i).comp q).toRingHom) δ
        ((cO _ δ).comp ((x i).comp q)) fun _ => rfl
      exact ⟨a, W.hasHodgeTateWeights_unique (x5 i δ) (W.HasWeightEigenbasis₂.has a1 (x4 i)), a2⟩
    refine ⟨a, W.HasWeightEigenbasis₂.has a1 rep, fun hm => ?_, fun z k hk => ?_⟩
    · obtain ⟨a, e, -⟩ := hx ⟨1, fun e => hm (Ideal.Quotient.zero_eq_one_iff.1 e.symm)⟩ γ
      simp [e]
    let w : (R ⧸ J) ⊗[ℤ_[p]] PadicComplexIntegers₃ p := (∏ i, (Ideal.Quotient.mk J (o (b i)) ⊗ₜ 1 - 1 ⊗ₜ c i)) *
      (S z - 1 ⊗ₜ ((M γ).map fun a => η * ((z - h + a : ℤ) : PadicComplexIntegers₃ p)).prod)
    have w0 : Algebra.TensorProduct.map q (AlgHom.id ℤ_[p] (PadicComplexIntegers₃ p)) w = 0 := by
      refine tensor_eq_zero_of_forall_productMap_eq_zero (tw.ff m) (fun i => (OE _).val.comp (x i))
        (fun a ha => by_contra fun h => x3 ⟨a, h⟩ (Subtype.ext (ha ⟨a, h⟩))) (fun i δ => (cO _ δ).comp (x i))
        (fun _ _ _ => rfl) _ fun i δ => ?_
      have e : ∀ t, Algebra.TensorProduct.productMap ((cO _ δ).comp (x i)) (AlgHom.id _ _)
          (Algebra.TensorProduct.map q (AlgHom.id ℤ_[p] (PadicComplexIntegers₃ p)) t) = Algebra.TensorProduct.productMap
            ((cO _ δ).comp ((x i).comp q)) (AlgHom.id _ _) t := fun t => by
        induction t using TensorProduct.inductionOn with
        | tmul => simp
        | add u v hu hv => simp only [map_add, hu, hv]
      obtain ⟨a, a1, a2⟩ := hx i δ
      rw [e, map_mul, map_prod, map_sub, a2]
      rcases b2 δ with h | ⟨j, hj⟩
      · rw [← hM δ γ h, a1, Multiset.map_map]
        refine mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
        rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]; rfl
      · refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j) ?_) _
        simp only [map_sub, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, one_mul, AlgHom.id_apply]
        rw [← hj, sub_eq_zero]
        exact congrArg (cO _ δ) (AlgHom.congr_fun (x2 i) (b j))
    obtain ⟨v, hv⟩ := (rTensor_exact (PadicComplexIntegers₃ p) (LinearMap.exact_subtype_ker_map q.toLinearMap)
      (Ideal.Quotient.factor_surjective inf_le_left) w).1 w0
    have dv : (p : PadicComplexIntegers₃ p) ^ k ∣ Algebra.TensorProduct.productMap ((cO E' γ).comp y) (AlgHom.id _ _) w := by
      rw [← hv]
      clear hv
      induction v using TensorProduct.inductionOn with
      | tmul r s =>
        obtain ⟨r, hr⟩ := r
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        refine Dvd.dvd.mul_right ?_ _
        have := map_dvd (cO E' γ) (hk r (Ideal.Quotient.eq_zero_iff_mem.1 hr))
        rw [map_pow, map_natCast] at this
        exact this
      | add u v hu hv => simp only [map_add]; exact dvd_add hu hv
    rw [map_mul, map_prod, map_sub, a2] at dv
    simp only [map_sub, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, one_mul,
      AlgHom.id_apply] at dv
    convert dv using 4 with i
    exact (congrArg (cO _ γ) (AlgHom.congr_fun hf (b i))).symm
  choose a k1 k2 k3 using key
  rw [multiset_eq_of_forall_prod_map_eq (M := M γ) (M' := Finset.univ.val.map (a 0)) (h := h) h0 (by simp [k2 m₀ hm₀]) fun z => ?_]
  · exact k1 0
  refine (sub_eq_zero.1 ((mul_eq_zero.1 (haus_dvd (p : PadicComplexIntegers₃ p) fun k => ?_)).resolve_left
    (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => sub_ne_zero.2 (b1 i)))).symm
  obtain ⟨m, hm⟩ := tw.powDvdOfMemIdeal k
  rw [W.hasHodgeTateWeights_unique (k1 0) (k1 m), Multiset.map_map]
  exact k3 m z k hm
end BreuilKisin
end
