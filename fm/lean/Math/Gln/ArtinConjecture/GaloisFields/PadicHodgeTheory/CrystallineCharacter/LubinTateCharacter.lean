import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineCharacter.TeichmullerLift
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.LocalCharacters
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.SatakeTransport
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.OpenSubgroupCharacters
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory PadicHodge
open DeRhamReciprocity.F.CharacterPowersCrystalline DeRhamReciprocity.F.RankOneUnitsFromValues

noncomputable section
namespace ArtinGaloisProofs.TameCrystallineCharacter
variable {p : ℕ} [Fact p.Prime]

theorem kappa_one {x : Pt} {j : Qb →+* Ql p} {e : x.K →+* Ql p} (he : ClassFieldsTheory.T.Emb x j e) {ψ : Γ p → x.K}
    (c : ClassFieldsTheory.LA.Ch (localGaloisComap j x.k x.P) fun γ => e (ψ γ)) (wT : (LocalCoefficients.Gal.TT p)ˣ)
    (w2 : ∀ g ∈ localGaloisComap j x.k x.P, LocalCoefficients.Gal.sg g wT.val = e (ψ g) • wT.val)
    (rcI : ∀ γ (w : x.W), (w : G) = res j γ → (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → ψ γ = weilReciprocityMap x w)
    [Fintype (Γ p ⧸ localGaloisComap j x.k x.P)] :
    ∀ g ∈ localGaloisComap j x.k x.P, Deg g 0 0 →
      ClassFieldsTheory.LA.ep g * (∏ q : Γ p ⧸ localGaloisComap j x.k x.P, (Quotient.out q : Γ p) (e (ψ g)))⁻¹ = 1 := by
  intro g hg hd
  have hL := PadicHodge.local_admissibility_laws p
  have o := ClassFieldsTheory.LA.opH he
  let H := localGaloisComap j x.k x.P
  let Nu : Γ p → Qp p := fun g => ∏ q : Γ p ⧸ H, (Quotient.out q : Γ p) (e (ψ g))
  have cNu : ClassFieldsTheory.LA.Ch H Nu := ClassFieldsTheory.LA.isContinuousCharacterOn_prod _ _ fun q _ => c.gal _
  let φN : Γ p → Qp p := fun g => (∏ q ∈ (Finset.univ : Finset (Γ p ⧸ H)), (Quotient.out q : Γ p) (e (ψ g)) ^ (1 : ℕ))⁻¹
  have cN1 : ClassFieldsTheory.LA.Ch H fun g => ∏ q ∈ (Finset.univ : Finset (Γ p ⧸ H)), (Quotient.out q : Γ p) (e (ψ g)) ^ (1 : ℕ) :=
    ClassFieldsTheory.LA.isContinuousCharacterOn_prod _ _ fun q _ => character_pow₃ (c.gal _) 1
  have crN : Crys H (dgL fun _ : Fin 1 => unitOfValue φN) :=
    ⟨isRep_rankOne_units_of_character o cN1.inv, adm_prod Finset.univ H (fun q => (Quotient.out q : Γ p)) (fun _ => 1)
      (fun g => e (ψ g)) wT w2 fun g hg => cN1.ne hg⟩
  let κ : Γ p → Qp p := fun g => ClassFieldsTheory.LA.ep g * (Nu g)⁻¹
  have κne : ∀ g ∈ H, κ g ≠ 0 := fun g hg => mul_ne_zero (epsL g).ne_zero (inv_ne_zero (cNu.ne hg))
  have crκ : Crys H (SemistableCompatibility.ch1 (unitOfValue κ)) := by
    refine ((hL.twist 1 H (dgL fun _ : Fin 1 => unitOfValue φN) (SemistableCompatibility.ch1 (unitOfValue κ)) 1 fun g hg => ?_).1) crN
    apply m1_ext
    rw [Matrix.smul_apply, diag_rank_one_entry, diag_rank_one_entry, coe_unitOfValue (κne g hg), coe_unitOfValue (cN1.inv.ne hg)]
    simp [κ, φN, Nu, smul_eq_mul, ClassFieldsTheory.LA.ep]
  obtain ⟨hw, hhw⟩ := SemistableCompatibility.ConjugationStepCharacters.wt_of_crys hL crκ
  let bp : Γ p ⧸ H → ℤ := fun _ => 1
  let bm : Γ p ⧸ H → ℤ := fun _ => -1
  have crp := crys bp he c wT w2
  have crm := crys bm he c wT w2
  let n : ℕ := Mx bp
  have n0 : 0 < n := by
    simp only [n, Mx, bp, Int.natAbs_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
    exact Fintype.card_pos_iff.2 ⟨QuotientGroup.mk 1⟩
  have Mp : Mx bp = n := rfl
  have Mm : Mx bm = n := by simp [n, Mx, bp, bm]
  have mpm : ∀ q, mm bp q + mm bm q = 2 * n := fun q => by
    have a1 : (mm bp q : ℤ) = 1 + n := by rw [natCast_mm_eq_add_Mx, Mp]
    have a2 : (mm bm q : ℤ) = -1 + n := by rw [natCast_mm_eq_add_Mx, Mm]
    omega
  have pw : ∀ k : ℕ, Crys H (SemistableCompatibility.ch1 (unitOfValue κ ^ k)) ∧ ∀ γ, HasHT H (SemistableCompatibility.ch1 (unitOfValue κ ^ k)) γ {(k : ℤ) * hw γ} := by
    intro k
    induction k with
    | zero =>
      have e1 : ∀ g ∈ H, SemistableCompatibility.ch1 (unitOfValue κ ^ 0) g = (1 : LRep p 1) g := fun g _ => by
        apply Units.ext; apply m1_ext
        simp [SemistableCompatibility.ch1, dgL]
      have T := hL.triv 1 H o
      have C := congr_on H o e1
      have htl : IsHodgeTateLocal H (1 : LRep p 1) := hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ T.1)
      refine ⟨C.1 T.1, fun γ => ?_⟩
      have := (C.2.2 htl γ _).1 (T.2 γ)
      simpa using this
    | succ k ih =>
      have M := SemistableCompatibility.ConjugationStepCharacters.chr_mul hL ih.1 crκ (γ := 1) (a := 0) (b := 0)
      have e1 : (fun g => (unitOfValue κ ^ k) g * unitOfValue κ g) = unitOfValue κ ^ (k + 1) := by
        funext g; simp [pow_succ]
      refine ⟨by rw [← e1]; exact M.1, fun γ => ?_⟩
      have := (SemistableCompatibility.ConjugationStepCharacters.chr_mul hL ih.1 crκ (γ := γ) (a := (k : ℤ) * hw γ) (b := hw γ)).2 (ih.2 γ) (hhw γ)
      rw [e1] at this
      convert this using 2
      push_cast; ring
  have eqH : ∀ g ∈ H, unitOfValue (cv e bp ψ) g * unitOfValue (cv e bm ψ) g = (unitOfValue κ ^ (2 * n)) g := by
    intro g hg
    apply Units.ext
    simp only [Units.val_mul, Pi.pow_apply, Units.val_pow_eq_pow_val]
    rw [coe_unitOfValue (characterValue_ne_zero₄ bp he c hg), coe_unitOfValue (characterValue_ne_zero₄ bm he c hg), coe_unitOfValue (κne g hg)]
    simp only [cv, fv, Mp, Mm, κ, Nu]
    have hprod : (∏ q : Γ p ⧸ H, (Quotient.out q : Γ p) (e (ψ g)) ^ mm bp q) *
        (∏ q : Γ p ⧸ H, (Quotient.out q : Γ p) (e (ψ g)) ^ mm bm q) =
        (∏ q : Γ p ⧸ H, (Quotient.out q : Γ p) (e (ψ g))) ^ (2 * n) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun q _ => by rw [← pow_add, mpm q]
    rw [mul_pow, inv_pow, ← hprod, mul_inv, two_mul, pow_add]
    ring_nf
    rfl
  have C2 := congr_on H o (ρ := SemistableCompatibility.ch1 (unitOfValue κ ^ (2 * n)))
    (ρ' := SemistableCompatibility.ch1 fun g => unitOfValue (cv e bp ψ) g * unitOfValue (cv e bm ψ) g) fun g hg => by
      apply Units.ext; apply m1_ext
      rw [diag_rank_one_entry, diag_rank_one_entry]
      exact congrArg Units.val (eqH g hg)
  have h0 : ∀ γ, hw γ = 0 := fun γ => by
    have htl : IsHodgeTateLocal H (SemistableCompatibility.ch1 (unitOfValue κ ^ (2 * n))) := hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ (pw (2 * n)).1)
    have a1 := (C2.2.2 htl γ _).1 ((pw (2 * n)).2 γ)
    have a2 := (SemistableCompatibility.ConjugationStepCharacters.chr_mul hL crp crm (γ := γ) (a := 1) (b := -1)).2
      (by simpa [bp] using DeRhamReciprocity.F.LocalCharacterHodgeTate.ht bp he c wT w2 rcI γ)
      (by simpa [bm] using DeRhamReciprocity.F.LocalCharacterHodgeTate.ht bm he c wT w2 rcI γ)
    have := SemistableCompatibility.ConjugationStepCharacters.hodgeTateWeights_unique a1 a2
    rw [Multiset.singleton_inj] at this
    have n2 : ((2 * n : ℕ) : ℤ) ≠ 0 := by positivity
    have : ((2 * n : ℕ) : ℤ) * hw γ = 0 := by rw [this]; ring
    exact (mul_eq_zero.1 this).resolve_left n2
  have u := PhiModuleTheory.P.WeightZeroCharacterUnramified.unr_one crκ (fun γ => by simpa [h0 γ] using hhw γ) hg hd
  rw [diag_rank_one_entry, coe_unitOfValue (κne g hg)] at u
  exact u

theorem lt_ex (Mf : Fld) (fd : FiniteDimensional ℚ Mf) (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P)
    (j : Qb →+* Ql p) (hj : PadicHodge.Ind j P) (w : (Qb →+* Ql p) → ℤ)
    (hw : ∀ σ σ' : Qb →+* Ql p, (∀ x ∈ Mf, σ x = σ' x) → w σ = w σ')
    (hK : ∀ ζ : Qp p, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → (∀ γ ∈ localGaloisComap j Mf P, γ ζ = ζ) → ∀ Sg : Finset (Γ p),
      (∀ γ : Γ p, ∃ γ' ∈ Sg, γ'⁻¹ * γ ∈ localGaloisComap j Mf P) →
      (∀ γ ∈ Sg, ∀ γ' ∈ Sg, γ'⁻¹ * γ ∈ localGaloisComap j Mf P → γ = γ') →
        ∏ γ ∈ Sg, (γ ζ) ^ (w ((γ : Qp p →+* Qp p).comp j)) = 1) :
    ∃ χ : Γ p → (Qp p)ˣ, Crys (localGaloisComap j Mf P) (SemistableCompatibility.ch1 χ) ∧
      (∀ γ : Γ p, HasHT (localGaloisComap j Mf P) (SemistableCompatibility.ch1 χ) γ {-(w ((γ : Qp p →+* Qp p).comp j))}) ∧
      ∀ g ∈ localGaloisComap j Mf P, Deg g 0 0 → ‖((χ g : (Qp p)ˣ) : Qp p) - 1‖ < 1 := by
  let x : Pt := WeilDeligneTheory.ptP Mf fd P hP
  obtain ⟨e, he⟩ := ClassFieldsTheory.LT.exists_emb (y := x) hj
  obtain ⟨π, ψ, f, wT, c, rc, -, -, w2⟩ := LocalCoefficients.Gal.lt_char he
  have o := ClassFieldsTheory.LA.opH he
  have : Finite (Γ p ⧸ localGaloisComap j x.k x.P) := Subgroup.quotient_finite_of_isOpen _ o
  letI := Fintype.ofFinite (Γ p ⧸ localGaloisComap j x.k x.P)
  have rcI := eq_localReciprocity_on_inertia rc
  let a : (Qb →+* Ql p) → ℤ := fun j' => -w j'
  have ha : ∀ j', ∀ g ∈ Gal x.k, a (j'.comp (g : Qb →+* Qb)) = a j' := fun j' g hg => by
    simp only [a, neg_inj]
    exact hw _ _ fun y hy => by
      exact congrArg j' ((mem_fixingSubgroup_iff _).1 hg y hy)
  let b : Γ p ⧸ localGaloisComap j x.k x.P → ℤ := fun q => a (((Quotient.out q : Γ p) : Qp p →+* Qp p).comp j)
  have hb : ∀ γ : Γ p, b (QuotientGroup.mk γ) = -(w ((γ : Qp p →+* Qp p).comp j)) := fun γ => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (localGaloisComap j x.k x.P) γ
    simp only [b]
    rw [hh]
    exact DeRhamReciprocity.F.AlgebraicCharacterPurity.GaloisCharacterFromLocal.CharacterDeterminantCosetWeight.wt_coset x.k x.P a ha γ h h.2
  have cr := crys b he c wT w2
  refine ⟨unitOfValue (cv e b ψ), cr, fun γ => ?_, ?_⟩
  · have := DeRhamReciprocity.F.LocalCharacterHodgeTate.ht b he c wT w2 rcI γ
    rwa [hb γ] at this
  intro g hg hd
  have κ1 := kappa_one he c wT w2 rcI g hg hd
  have hI : res j g ∈ Ine P := ((PadicHodge.trans p).ine P j g hj).2 hd
  have hII : res j g ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P := ⟨hI, hg.2⟩
  have hW : res j g ∈ x.W := (LocalCoefficients.wlf.weil.le x).1 hII
  let ww : x.W := ⟨res j g, hW⟩
  have hψ : ψ g = weilReciprocityMap x ww := rcI g ww rfl hII
  have hv : Valued.v ((weilReciprocityMap x ww : x.Kˣ) : x.K) = 1 := TotallyRealModularity.EllipticConductor.InertiaQuotientCharacters.ArtinConductorCharacter.rec_unit ww hII
  obtain ⟨r, hr⟩ := ClassFieldsTheory.LT.exO (x := x) hv.le
  have ny : ‖e (ψ g)‖ = 1 := by
    have u1 : IsUnit r := ClassFieldsTheory.LT.unit_iff.2 (by rw [hr]; exact hv)
    have := (ClassFieldsTheory.LA.unit_of he.2.1).1 u1
    rw [ClassFieldsTheory.LA.norm_integerEmbedding_eq, hr, ← hψ] at this
    exact this
  have hq := PhiModuleTheory.X.WildConductorPower.unit_pow_q x _ hv
  have nyq : ‖e (ψ g) ^ (x.q - 1) - 1‖ < 1 := by
    obtain ⟨r', hr'⟩ := ClassFieldsTheory.LT.exO (x := x) (hq.trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega))
    have nu : ¬ IsUnit r' := fun h => by
      have := ClassFieldsTheory.LT.unit_iff.1 h
      rw [hr'] at this
      rw [this] at hq
      have : (WithZero.exp (0 : ℤ) : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1) := by
        rwa [WithZero.exp_zero]
      rw [WithZero.exp_le_exp] at this
      omega
    have l1 := ClassFieldsTheory.LT.norm_integerEmbedding_le_one he.2.1 r'
    have l2 : ‖ClassFieldsTheory.LT.io e r'‖ ≠ 1 := fun h => nu ((ClassFieldsTheory.LA.unit_of he.2.1).2 h)
    have := lt_of_le_of_ne l1 l2
    rw [ClassFieldsTheory.LA.norm_integerEmbedding_eq, hr', map_sub, map_pow, map_one, ← hψ] at this
    exact this
  have two := ClassFieldsTheory.LT.two_le x
  have hN : 0 < x.q - 1 := by omega
  have hcop : Nat.Coprime (x.q - 1) p := by
    have hd := PhiModuleTheory.X.WildConductorPower.p_dvd_q x hp
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)]
    intro h
    have h1 : p ∣ (x.q - 1) + 1 := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ x.q)]
    have h2 := (Nat.dvd_add_right h).1 h1
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 h2)
  obtain ⟨ζ, hζN, hyζ⟩ := teich_ex hN nyq
  have nζ : ‖ζ‖ = 1 := by
    have := congrArg norm hζN
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 this
  have ζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at nζ; exact zero_ne_one nζ
  have fixζ : ∀ γ ∈ localGaloisComap j Mf P, γ ζ = ζ := fun γ hγ => by
    have fy : γ (e (ψ g)) = e (ψ g) := (ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes he).1 hγ (ψ g)
    have n1 : ‖γ ζ - ζ‖ < 1 := by
      have e1 : γ ζ - ζ = γ (ζ - e (ψ g)) + (e (ψ g) - ζ) := by rw [map_sub, fy]; ring
      rw [e1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hyζ)
      rw [PadicHodge.norm_gal, norm_sub_rev]; exact hyζ
    have r1 : (γ ζ * ζ⁻¹) ^ (x.q - 1) = 1 := by
      rw [mul_pow, ← map_pow, hζN, map_one, one_mul, inv_pow, hζN, inv_one]
    have r2 : ‖γ ζ * ζ⁻¹ - 1‖ < 1 := by
      rw [show γ ζ * ζ⁻¹ - 1 = (γ ζ - ζ) * ζ⁻¹ by field_simp, norm_mul, norm_inv, nζ, inv_one, mul_one]
      exact n1
    have := root_one hcop r1 r2
    field_simp at this
    exact this
  let Sg : Finset (Γ p) := Finset.univ.image fun q : Γ p ⧸ localGaloisComap j x.k x.P => (Quotient.out q : Γ p)
  have oe : ∀ q : Γ p ⧸ localGaloisComap j x.k x.P, (QuotientGroup.mk (Quotient.out q) : Γ p ⧸ localGaloisComap j x.k x.P) = q :=
    fun q => Quotient.out_eq q
  have oinj : Function.Injective fun q : Γ p ⧸ localGaloisComap j x.k x.P => (Quotient.out q : Γ p) := fun q q' h => by
    have := congrArg (fun γ : Γ p => (QuotientGroup.mk γ : Γ p ⧸ localGaloisComap j x.k x.P)) h
    simp only at this
    rwa [oe, oe] at this
  have KR := hK ζ ⟨x.q - 1, hN, hζN⟩ fixζ Sg (fun γ => ⟨Quotient.out (QuotientGroup.mk γ : Γ p ⧸ localGaloisComap j x.k x.P),
      Finset.mem_image_of_mem _ (Finset.mem_univ _), QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩)
    (fun γ hγ γ' hγ' h => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hγ
      obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hγ'
      have : (QuotientGroup.mk (Quotient.out q') : Γ p ⧸ localGaloisComap j x.k x.P) = QuotientGroup.mk (Quotient.out q) :=
        QuotientGroup.eq.2 h
      rw [oe, oe] at this
      rw [this])
  rw [Finset.prod_image fun q _ q' _ h => oinj h] at KR
  have cvv : cv e b ψ g = ∏ q : Γ p ⧸ localGaloisComap j x.k x.P,
      ((Quotient.out q : Γ p) (e (ψ g))) ^ (w (((Quotient.out q : Γ p) : Qp p →+* Qp p).comp j)) := by
    have ne : ∀ q : Γ p ⧸ localGaloisComap j x.k x.P, (Quotient.out q : Γ p) (e (ψ g)) ≠ 0 := fun q =>
      (c.gal _).ne hg
    have sp := prod_split (fun q : Γ p ⧸ localGaloisComap j x.k x.P => (Quotient.out q : Γ p) (e (ψ g))) ne b (Mx b)
      (fun q => mm b q) (fun q => natCast_mm_eq_add_Mx b q)
    have k1 : ClassFieldsTheory.LA.ep g = ∏ q : Γ p ⧸ localGaloisComap j x.k x.P, (Quotient.out q : Γ p) (e (ψ g)) := by
      have nne : (∏ q : Γ p ⧸ localGaloisComap j x.k x.P, (Quotient.out q : Γ p) (e (ψ g))) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun q _ => ne q
      have := κ1
      field_simp at this
      exact this
    calc cv e b ψ g = ClassFieldsTheory.LA.ep g ^ Mx b *
        (∏ q : Γ p ⧸ localGaloisComap j x.k x.P, ((Quotient.out q : Γ p) (e (ψ g))) ^ mm b q)⁻¹ := rfl
      _ = _ := ?_
    rw [sp, k1, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun q _ => ne q)),
      one_mul, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [← zpow_neg]
    simp only [b, a, neg_neg]
  rw [coe_unitOfValue (characterValue_ne_zero₄ b he c hg), cvv]
  let t : Qp p := e (ψ g) * ζ⁻¹
  have nt : ‖t - 1‖ < 1 := by
    rw [show t - 1 = (e (ψ g) - ζ) * ζ⁻¹ by simp only [t]; field_simp, norm_mul, norm_inv, nζ, inv_one, mul_one]
    exact hyζ
  have split : ∀ q : Γ p ⧸ localGaloisComap j x.k x.P, (Quotient.out q : Γ p) (e (ψ g)) =
      (Quotient.out q : Γ p) ζ * (Quotient.out q : Γ p) t := fun q => by
    rw [← map_mul]; simp only [t]; congr 1; field_simp
  have hne : ∀ q : Γ p ⧸ localGaloisComap j x.k x.P, (Quotient.out q : Γ p) ζ ≠ 0 := fun q => by
    rw [Ne, map_eq_zero]; exact ζ0
  have hnt : ∀ q : Γ p ⧸ localGaloisComap j x.k x.P, (Quotient.out q : Γ p) t ≠ 0 := fun q => by
    rw [Ne, map_eq_zero]; simp only [t]; exact mul_ne_zero (ne_of_apply_ne norm (by rw [ny, norm_zero]; norm_num)) (inv_ne_zero ζ0)
  simp only [split, mul_zpow]
  rw [Finset.prod_mul_distrib, KR, one_mul]
  refine near_prod _ _ fun q _ => near_zpow ?_ _
  rw [show (Quotient.out q : Γ p) t - 1 = (Quotient.out q : Γ p) (t - 1) by rw [map_sub, map_one], PadicHodge.norm_gal]
  exact nt

end ArtinGaloisProofs.TameCrystallineCharacter
