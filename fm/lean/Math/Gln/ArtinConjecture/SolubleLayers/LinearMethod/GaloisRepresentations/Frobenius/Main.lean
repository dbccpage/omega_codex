import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Frobenius.EulerFactorDivides
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Frobenius.KatzDeterminant
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Nonvanishing.KatzDeterminant
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.FrobeniusPolynomials
noncomputable section
namespace ArtinSoluble.L.Rep.Frob
open R hiding Setting
open IsLocalRing Iwasawa R.Nine
open Polynomial (aeval)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Set (Place p)} {w : Place p} {φ : D.GK} {A : Type} [CommRing A]

theorem det_eq_aeval {B ν : Type} [CommRing B] [Algebra A B] [Fintype ν] [DecidableEq ν] {N : Matrix ν ν B} (M : Matrix ν ν A) (t : B)
    (h : ∀ i j, N i j = t * algebraMap A B (M i j)) : (1 - N).det = aeval t M.charpolyRev := by
  rw [Matrix.charpolyRev, AlgHom.map_det, map_sub, map_one]
  congr 2; ext i j
  simp only [h, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]

variable [CA.IsCNL A] [PComplete p A] {ρ : MatRep D.GK (ZMod p) A} (hρ : R.Main.IsLift D.toR (maximalIdeal A) ρ)
  (hw : w ∉ D.R) (hg : D.Good w) (hd : w.IsDeep D.K) (hφ : w.IsFrob D.K φ) (hℓ : D.B.ell φ = 0)
include hρ hw hg hd hφ hℓ

theorem exists_inFitt (b : Bool) : ∃ (S T : _) (_ : IsFiniteZpModule p (Cl D.K.toSubgroup S)), Levels S T w φ ∧
    IsFreeFamily p ![toCl _ S φ, toCl _ S (D.cK φ)] ∧ ∃ z, InFitt (D.univ ρ b S) T z ∧ ∃ y ∉ wall A (toCl _ S φ),
      z ∣ aeval (of A (toCl _ S φ)) (ρ.twist (D.branch A b) φ).charpolyRev * y := by
  obtain ⟨S, hl, hc, hwS, hgen, hfree, hXi⟩ := exists_general hw hg hd hφ
  have hS := hl.toIsGoodModulus
  have fin := R.Main.zpFinite_proPClassGroup hS.toIsPrimeSet
  have : CA.IsCNL (Iwasawa A (Cl D.K.toSubgroup S)) := {}
  have hcw := good_deep_smul ⟨hg, hd⟩ D.c_mem_F
  have hS₁ := goodModulus_union hS (w.isPrimeSet_prime _) (good_prime hg hd)
  have hS₂ := goodModulus_union hS₁ ((D.c • w).isPrimeSet_prime _) (good_prime hcw.1 hcw.2)
  have hw' : D.c • w ∉ S ∪ w.prime D.K := fun h => h.elim (fun h => hwS (hc.mem_of_c_smul hS.stable _ h)) hg.c_notMem_prime
  have hφ' : (D.c • w).IsFrob D.K (D.cK φ) :=
    hφ.conj fun x => ⟨fun h => by simpa [mul_assoc] using D.conj_mem_K (inv_mem D.c_mem_F) h, D.conj_mem_K D.c_mem_F⟩
  have le : S ⊆ S ∪ w.prime D.K ∪ (D.c • w).prime D.K := fun v hv => .inl (.inl hv)
  refine ⟨S, _, fin, ⟨le, hS.pPlaces_subset, hgen, hl.mono hS₂ le, ?_,
    ⟨.inl (.inr (Place.mem_prime_self _ _)), fun h => h.elim hg.1 hw⟩, hφ, hℓ⟩, hfree, ?_⟩
  · rintro v ((hv | ⟨g, hg, rfl⟩) | ⟨g, hg, rfl⟩)
    · exact .inl (.inl (hc v hv))
    · exact .inr ⟨_, D.conj_mem_K D.c_mem_F hg, by simp [mul_smul]⟩
    · exact .inl (.inr ⟨D.c * g * D.c⁻¹ * (D.c * D.c), mul_mem (D.conj_mem_K D.c_mem_F hg)
        (D.mem_Kω.mp (D.K1_le_Kω (D.N_le_K1 D.c_sq))).1, by simp [mul_smul]⟩)
  have hE : D.K ≤ D.E.E := R.Main.side_le D.toR false
  have hW := R.Main.isRep_univ D.toR (hρ.isRep hS.toIsModulus) hS.toIsPrimeSet b
  have eul (g) : (1 - D.univ ρ b S g).det = _ := det_eq_aeval (ρ.twist (D.branch A b) g) (of A (toCl _ S g)) fun _ _ => rfl
  obtain ⟨e, he, H⟩ := exists_katz (wall A (toCl _ S φ)) (hW.mono le) (.tilde hE hS₂.toIsLevel) fun v hv => by
    obtain ⟨g, hg, hK, n⟩ := D.B.exists_ell_ne D.K hv.1
    have l := (D.B.hasEll_cl (L := D.K) hS.pPlaces_subset).ellOn_apply
    have l0 := (l φ).trans (congrArg _ hℓ)
    have l1 : _ ≠ (1 : Multiplicative ℚ_[p]) := (l ⟨g, hK⟩).trans_ne n
    refine ⟨⟨g, hK⟩, v.I_le_D hg, ?_, ?_⟩ <;> generalize (⟨g, hK⟩ : D.GK) = g at l1
    · rw [eul]; exact aeval_notMem_wall _ l0 l1 (charpolyRev_coeff_zero _)
    · rw [det_eq_aeval ((ρ.twist (D.branch A b)).tate A g) (of A (toCl _ S g⁻¹)) fun i j => ?_]
      · exact aeval_notMem_wall _ l0 (by rwa [map_inv, map_inv, inv_ne_one]) (charpolyRev_coeff_zero _)
      · rw [MatRep.tate_apply, MatRep.tate_apply, epsChar_extend (PComplete.mem_maximalIdeal p A), ← map_epsChar (Algebra.ofId A _)]
        simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
        exact mul_left_comm _ (of A _) (algebraMap A _ _)
  rw [ZMod.card] at H
  refine ⟨_, @H, _, Ideal.IsPrime.mul_notMem inferInstance he (Ideal.IsPrime.mul_notMem inferInstance
    (x := (1 - D.univ ρ b S (D.cK φ)).det) (y := (D.univ ρ b S).SelmerDeterminant (Iwasawa A (Cl D.K.toSubgroup S)) D.E S) ?_ ?_), ?_⟩
  · obtain ⟨l, l1, l0⟩ := hfree 1
    rw [eul]; exact aeval_notMem_wall l (l0 0 (by decide)) (l1.trans_ne (by simp)) (charpolyRev_coeff_zero _)
  · have := charP_residueField A (Fact.out : p.Prime)
    refine notMem_wall_of_dvd (ZMod.castHom dvd_rfl _) (hXi b.toNat)
      ((R.Main.selDet_univ_map D.toR (hρ.isRep hS.toIsModulus) (.xi hE hS.toIsLevel) (residue A) b).symm.dvd.trans ?_)
    have h := R.Main.selDet_univ_map D.toR (ρ := D.PermutationModuleBar (ZMod p)) (D.V_isRep 1 (by simp) (by simp) hS.pPlaces_subset)
      (.xi hE hS.toIsLevel) (ZMod.castHom dvd_rfl (ResidueField A)) b
    rw [R.Main.permutationModuleBar_map, show D.univ (D.PermutationModuleBar (ZMod p)) b S = D.VbarUniversalTwist (ZMod p) S b.toNat by
      ext g i j
      by_cases e : i = D.act g j <;> cases b <;> simp [MatRep.twistBy_apply, R.Setting.VbarUniversalTwist, R.Setting.PermutationModuleBar, R.Setting.V_apply, e]] at h
    rw [hρ.residual]; exact h.dvd
  · rw [mul_left_comm, ← eul]
    refine mul_dvd_mul_left _ ((Selmer.XiTilde_eq_Xi D.p_ne_two hE hS₂.toIsLevel (hW.mono le) fun v hv => ?_).dvd.trans ?_)
    · have h := D.isFrob_someFrob D.K le_rfl v
      exact ⟨hS₂.deep v hv.1 hv.2, _, h,
        (R.Main.isPrimitive_det D.toR hS.toIsLevel b ((D.good_iff hv.2 h).1 (hS₂.good v hv.1 hv.2))).mem_nonZeroDivisors⟩
    · rw [← Ideal.mem_span_singleton, Selmer.span_Xi_insert D.p_ne_two hE hS₁.toIsLevel (hW.mono Set.subset_union_left) hw' hφ',
        Ideal.mem_span_singleton, mul_left_comm]
      exact mul_dvd_mul_left _ (Ideal.span_singleton_le_span_singleton.1 (Selmer.span_Xi_insert D.p_ne_two hE hS.toIsLevel hW hwS hφ).ge)

theorem charpolyRev_eq {F : Polynomial A} (h0 : F.coeff 0 = 1) (hdeg : F.natDegree ≤ p)
    (hres : F.map (residue A) = (D.PermutationModuleBar _ φ).charpolyRev)
    (h : ∀ b S T [IsFiniteZpModule p (Cl D.K.toSubgroup S)], Levels S T w φ → ∀ z, InFitt (D.univ ρ b S) T z →
      aeval (of A (toCl _ S φ)) (F.comp (.C (D.branch A b φ : A) * .X)) ∣ z) : (ρ φ).charpolyRev = F := by
  have key (b) : aeval (1 + .X : PowerSeries A) (F.comp (.C (D.branch A b φ : A) * .X)) ∣
      aeval (1 + .X : PowerSeries A) (ρ.twist (D.branch A b) φ).charpolyRev := by
    obtain ⟨S, T, _, l, hfree, z, hz, y, hy, d⟩ := exists_inFitt hρ hw hg hd hφ hℓ b
    obtain ⟨f, -, hf⟩ := deform hfree (aug A _) (fun _ => 1 + .X) (by simp)
    have := map_dvd f (dvd_of_notMem_wall hy ((h b S T l z hz).trans d))
    rwa [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, show f (of A (toCl _ S φ)) = 1 + .X by simpa using hf 0] at this
  simp only [MatRep.twist_apply, Amitsur.charpolyRev_smul, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at key
  have := charP_residueField A (Fact.out : p.Prime)
  obtain ⟨a, b, hab⟩ := charpolyRev_permutationModuleBar_dvd D.toR (ResidueField A) φ
  obtain ⟨h1, h2⟩ := charpolyRev_lead ((Group.isUnit φ).map (D.PermutationModuleBar (ResidueField A)))
  rw [ZMod.card, ← hres] at h2
  replace hdeg := hdeg.antisymm (h2.ge.trans Polynomial.natDegree_map_le)
  rw [← hres, Polynomial.leadingCoeff, h2, Polynomial.coeff_map] at h1
  refine eq_of_dvd_branches (e := ((D.ω φ : ℤ) : A)) (a := a) (b := b)
    ((residue_ne_zero_iff_isUnit _).mp (by rw [map_ofNat]; exact Ring.two_ne_zero ((ringChar.eq _ p).trans_ne D.p_ne_two)))
    ((Int.units_eq_one_or (D.ω φ)).imp (by simp [·]) (by simp [·])) (by rw [Polynomial.leadingCoeff, hdeg]; exact .of_map _ _ h1)
    (by rw [(charpolyRev_lead ((Group.isUnit φ).map ρ)).2, ZMod.card, hdeg]) h0 (charpolyRev_coeff_zero _) (by rwa [hres, map_intCast]) ?_
  rintro _ (rfl | rfl); exacts [key false, key true]

omit hρ hw hg hd hφ hℓ in
theorem map_H {X : Slice D.toR} (hax : (X.H w).map (Ideal.Quotient.mk X.𝔓) = (X.V φ).charpolyRev) {k : Type} [Field k]
    (f : X.Λ →+* k) [IsLocalHom f] : (X.H w).map f = (D.PermutationModuleBar k φ).charpolyRev := by
  let g : X.Λbar →+* k := Ideal.Quotient.lift _ f fun a ha => by_contra fun e => X.𝔓_le ha (IsUnit.of_map f a (isUnit_iff_ne_zero.2 e))
  have : IsLocalHom g := ⟨Ideal.Quotient.mk_surjective.forall.2 fun a h => (IsUnit.of_map f a h).map _⟩
  have e : X.V.map g = D.PermutationModuleBar k := by
    rw [Slice.V, D.V_map, D.V_map]
    refine congrArg D.V (MonoidHom.ext fun x => Units.ext (by_contra fun e => Moduli.axis_sub_one X x (IsUnit.of_map g _ ?_)))
    rw [map_sub, map_one]; exact (sub_ne_zero.2 e).isUnit
  rw [← e, MatRep.map_apply, Amitsur.charpolyRev_map, ← hax, Polynomial.map_map]; rfl

omit hρ in
theorem frob {X : Slice D.toR} [X.Principal] {Y : SelmerModules X} {θ} (P : Split Y θ) (hX : HeckeLaws X) (M : Y.Lift) (hk : ∀ b, Kills (θ true b)) :
    (M.V φ).charpolyRev = (((X.H w).map (algebraMap X.Λ (Iwasawa X.Λ D.Γ))).comp (.C (of X.Λ (D.toΓ φ)) * .X)).map (algebraMap _ _) := by
  have : CA.IsCNL M.A := {}
  have n : w ∉ D.pR := fun h => h.elim hg.1 hw
  refine charpolyRev_eq M.isLift hw hg hd hφ hℓ ?_ (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_) ?_
    fun b S T _ h z hz => (dvd_of_eq ?_).trans (Frob.euler_dvd P hX M (hk b) h hz)
  · simp only [Polynomial.coeff_map, Polynomial.comp_C_mul_X_coeff, hX.H_coeff_zero w n, map_one, pow_zero, mul_one]
  · simp only [Polynomial.coeff_map, Polynomial.comp_C_mul_X_coeff, map_zero, zero_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt ((hX.H_natDegree w n).trans_lt hk)]
  · have := (residue_eq_zero_iff _).2 (map_nonunit (algebraMap _ M.A) (of X.Λ (D.toΓ φ) - 1) (R.Divides.of_sub_one_mem _))
    simp only [map_sub, map_one, sub_eq_zero] at this
    simp only [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, this, map_one, one_mul, Polynomial.comp_X]
    rw [Polynomial.map_map, Polynomial.map_map]
    exact map_H (hX.H_axis w n φ hφ) _
  · simp only [Polynomial.aeval_def, Polynomial.eval₂_comp, Polynomial.eval₂_map, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    rw [mul_left_comm, D.map_branch]; rfl

end ArtinSoluble.L.Rep.Frob
