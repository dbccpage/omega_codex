import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalTrace.PrincipalSeriesTrace
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.UnramifiedCharacters
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.Specialization
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.LFactorZero
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.loctrin
open ArtinGalois.PrincipalSeriesJacquet (PS rr cK)
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem unif_a {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) : RamanujanSelberg.Unif x.v (a x Φ) := by
  have h1 := (ha x).2.1 Φ
  rw [hΦ] at h1
  have hz : Valued.v ((a x Φ : x.Kˣ) : x.K) ≠ 0 := (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v ((a x Φ : x.Kˣ) : x.K) = WithZero.exp k := ⟨_, (WithZero.exp_log hz).symm⟩
  rw [FinitePlace.norm_def, hk, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero] at h1
  have hq : (1 : ℝ) < x.q := ArtinGaloisProofs.l4.q_gt x
  show Valued.v _ = WithZero.exp (-1 : ℤ)
  rw [hk]
  congr 1
  refine zpow_right_injective₀ (by linarith) hq.ne' (Eq.trans ?_ h1)
  simp [LocalCorrespondence.LF.q, WithZero.exp]

theorem exists_chars {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (U : Fin n → LocalCorrespondence.WD x 1) :
    ∃ C : Fin n → (x.Kˣ →* ℂˣ), ∀ k, ArtinGalois.PrincipalSeriesJacquet.ChU a (U k) (C k) := by
  have h : ∀ k, ∃ c : x.Kˣ →* ℂˣ, ArtinGalois.PrincipalSeriesJacquet.ChU a (U k) c := fun k => by
    obtain ⟨σk, hk⟩ := hL.2.2.surj x 1 (U k)
    obtain ⟨ω, -, hω⟩ := LocalCorrespondence.generic_induced_data_holds.auxiliary_fact₂ _ 1 σk
    exact ⟨ω, fun g => by rw [← ArtinGaloisProofs.F8B_tor.iso_one hk g, ← hL.2.2.cc _ 1 σk ω hω g, Matrix.det_fin_one]⟩
  exact ⟨fun k => (h k).choose, fun k => (h k).choose_spec⟩

theorem N_zero {V V' : LocalCorrespondence.WD x n} {U : Fin n → LocalCorrespondence.WD x 1} (hi : LocalCorrespondence.WD.Iso V' V) (hU : LocalCorrespondence.WD.IsSum U 0 V) :
    V'.N = 0 ∧ LocalCorrespondence.WD.IsSum U 0 (ArtinGalois.ParahoricJacquetModule.forgetMonodromy V') := by
  have hUN : ∀ k, (U k).N = 0 := fun k => by
    obtain ⟨e, he⟩ := (U k).nil
    ext i j
    have h2 : ∀ e : ℕ, ((U k).N ^ e) 0 0 = (U k).N 0 0 ^ e := fun e => by
      induction e with
      | zero => simp
      | succ e ih => rw [pow_succ, Matrix.mul_apply, pow_succ]; simp [ih]
    have := h2 e
    rw [he, Matrix.zero_apply] at this
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, Matrix.zero_apply]
    exact eq_zero_of_pow_eq_zero this.symm
  obtain ⟨h1, j, htop, hj⟩ := hU
  have hVN : V.N = 0 := by
    have h : V.N.mulVecLin = 0 := by
      rw [← LinearMap.ker_eq_top, eq_top_iff, ← htop, iSup_le_iff]
      rintro k _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, (hj k).1, hUN,
        Matrix.mul_zero, Matrix.zero_mulVec]
    exact Matrix.toLin'.injective (by simpa [Matrix.toLin'_apply'] using h)
  obtain ⟨X, hX1, hX2⟩ := hi
  rw [hVN, zero_mul, eq_comm, Units.mul_right_eq_zero] at hX1
  refine ⟨hX1, h1, fun k => (X⁻¹).val * j k, ?_, fun k => ⟨?_, fun w => ?_⟩⟩
  · have h : ∀ k, LinearMap.range ((X⁻¹).val * j k).mulVecLin =
        Submodule.map (X⁻¹).val.mulVecLin (LinearMap.range (j k).mulVecLin) := fun k => by
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
    simp only [h, ← Submodule.map_iSup, htop, Submodule.map_top, LinearMap.range_eq_top]
    exact fun y => ⟨X.val *ᵥ y, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]⟩
  · simp [ArtinGalois.ParahoricJacquetModule.forgetMonodromy, hUN]
  · have h := (hj k).2 w
    show V'.ρ w * ((X⁻¹).val * j k) = LocalCorrespondence.LF.nrm ((0 : Fin n → ℂ) k) w • ((X⁻¹).val * j k * (U k).ρ w)
    have e : V'.ρ w * (X⁻¹).val = (X⁻¹).val * V.ρ w := by
      rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hX2 w, mul_assoc, Units.mul_inv, mul_one]
    rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_assoc]

variable {σ : LocalCorrespondence.Irr x n} {M : ℕ} {C : Fin n → (x.Kˣ →* ℂˣ)} {ϖ : x.Kˣ}

theorem Wf_bot (hu : RamanujanSelberg.Unif x.v ϖ) (hM : 1 ≤ M) (hC : ¬ Triv C M) : PrincipalSeriesFixedVectors (x := x) C M = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => funext fun y => ?_
  rw [Triv] at hC; push Not at hC
  obtain ⟨i, z, hz, hne⟩ := hC
  obtain ⟨b, hb, k, hk, rfl⟩ := iwasawa_decomposition₅ y
  rw [principalSeries_apply_borel_mul (principalSeriesFixedVectors_le_principalSeries hu hf) hb]
  refine mul_eq_zero.2 (Or.inr ?_)
  let d : Fin n → x.Kˣ := Function.update 1 i z
  have hd : d ∈ T1 x n M hM := fun j => by
    by_cases h : j = i
    · subst h; simpa only [d, Function.update_self] using hz
    · simp [d, h]
  have h1 := hf (dg d) (dg_mem_Bor d) k 1 (one_mem _)
  have h2 := hf 1 (one_mem _) k (k⁻¹ * dg d * k) (by simpa using conj_mem_Kc (inv_mem hk) (dg_mem_Kc hM hd))
  rw [mul_one] at h1
  rw [one_mul, chi_id, one_mul, show k * (k⁻¹ * dg d * k) = dg d * k by group, h1] at h2
  have h3 : chi C (dg d) = (C i z : ℂ) := by
    rw [chi, normalisedDiagonalCharacter, Finset.prod_eq_single i (fun j _ hj => by simp [d, hj, diagonalGL_val₆, cK]) (by simp), diagonalGL_val₆,
      Matrix.diagonal_apply_eq, cK_coe_units]
    simp [d, norm_one_of_v (v_one_of hM hz)]
  rw [h3] at h2
  by_contra hf0
  exact hne (Units.ext (mul_right_cancel₀ hf0 (h2.trans (one_mul _).symm)))

theorem fix_equiv (hu : RamanujanSelberg.Unif x.v ϖ) {S : Set (GL (Fin n) x.K)} (hS : ∀ g, g ∈ S ↔ g ∈ PrincipalCongruenceSubgroup₈ M)
    (hcomp : ArtinGalois.PrincipalSeriesJacquet.Comp C 1 fun _ => σ) (Rs : Finset (GL (Fin n) x.K)) (cf : GL (Fin n) x.K → ℂ)
    (A : Module.End ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ S)) (hA : ∀ v, (A v : σ.V) = ∑ g ∈ Rs, cf g • σ.π g (v : σ.V)) :
    Module.finrank ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ S) = Module.finrank ℂ (PrincipalSeriesFixedVectors C M) ∧ ∃ A' : Module.End ℂ (PrincipalSeriesFixedVectors C M),
      (∀ f : PrincipalSeriesFixedVectors C M, ∀ y, (A' f).1 y = ∑ g ∈ Rs, cf g * f.1 (y * g)) ∧
      LinearMap.trace ℂ _ A = LinearMap.trace ℂ _ A' := by
  obtain ⟨W, h0, h1, h2⟩ := hcomp
  obtain ⟨-, -, hst, T, hT1, hT2, hT3⟩ := h2 0
  simp only [Fin.castSucc_zero, h0] at hT2
  rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, h1] at hst hT1 hT2 hT3
  have hinj : ∀ f ∈ PS C, T f = 0 → f = 0 := fun f hf h => (Submodule.mem_bot ℂ).1 ((hT2 f hf).1 h)
  have hfix : ∀ f : PrincipalSeriesFixedVectors C M, T f.1 ∈ ArtinGalois.Fam.FixedVectorsOfSet σ S := fun f => by
    simp only [ArtinGalois.Fam.FixedVectorsOfSet, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    intro g hg
    obtain ⟨hf1, hf2⟩ := (mem_Wf hu).1 f.2
    rw [Module.End.one_apply, ← hT3 g _ hf1, hf2 g ((hS g).1 hg)]
  let E : PrincipalSeriesFixedVectors C M →ₗ[ℂ] ArtinGalois.Fam.FixedVectorsOfSet σ S :=
    { toFun := fun f => ⟨T f.1, hfix f⟩
      map_add' := fun f f' => Subtype.ext (map_add T _ _)
      map_smul' := fun c f => Subtype.ext (map_smul T c _) }
  have hb : Function.Bijective E := by
    refine ⟨fun f f' h => ?_, fun v => ?_⟩
    · have h' : T (f.1 - f'.1) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h
      exact Subtype.ext (sub_eq_zero.1 (hinj _ (sub_mem ((mem_Wf hu).1 f.2).1 ((mem_Wf hu).1 f'.2).1) h'))
    · obtain ⟨f, hf, hfv⟩ : (v : σ.V) ∈ T '' (PS C : Set (GL (Fin n) x.K → ℂ)) := by rw [hT1]; trivial
      have hv := v.2
      simp only [ArtinGalois.Fam.FixedVectorsOfSet, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv
      refine ⟨⟨f, (mem_Wf hu).2 ⟨hf, fun u hu' => sub_eq_zero.1 (hinj _ (sub_mem (hst u f hf) hf) ?_)⟩⟩, Subtype.ext hfv⟩
      rw [map_sub, hT3 u f hf, hfv, hv u ((hS u).2 hu'), Module.End.one_apply, sub_self]
  let e := LinearEquiv.ofBijective E hb
  refine ⟨e.finrank_eq.symm, e.symm.conj A, fun f y => ?_, (LinearMap.trace_conj' A e.symm).symm⟩
  have hf1 := ((mem_Wf hu).1 f.2).1
  have h : T ((e.symm.conj A f).1) = T (∑ g ∈ Rs, cf g • rr (x := x) (n := n) g f.1) := by
    have h' : (e (e.symm.conj A f) : σ.V) = A (e f) := by simp [LinearEquiv.conj_apply]
    refine h'.trans ?_
    rw [hA, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, hT3 g _ hf1]; rfl
  have hd := hinj _ (sub_mem ((mem_Wf hu).1 (e.symm.conj A f).2).1
    (Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (hst g _ hf1))) (by rw [map_sub, h, sub_self])
  rw [sub_eq_zero.1 hd, Finset.sum_apply]
  rfl

theorem local_trace (hu : RamanujanSelberg.Unif x.v ϖ) (hM : 1 ≤ M) {S : Set (GL (Fin n) x.K)} (hS : ∀ g, g ∈ S ↔ g ∈ PrincipalCongruenceSubgroup₈ M)
    {m : Fin n → ℤ} (hm : StrictAnti m) {C0 : Fin n → (x.Kˣ →* ℂˣ)} (hC0 : Triv C0 M)
    (hcomp : ArtinGalois.PrincipalSeriesJacquet.Comp C 1 fun _ => σ) [Fintype (TorusClasses x n M hM)] [Fintype (UnipotentClasses x n M m)]
    (A : Module.End ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ S))
    (hA : ∀ v, (A v : σ.V) = ∑ g ∈ CosetRepresentativeSet hM ϖ m, cx ϖ C0 M m g • σ.π g (v : σ.V)) :
    LinearMap.trace ℂ _ A = (Nat.card (TorusClasses x n M hM) : ℂ) * qp x (gap m / 2) / (Nat.card (FixedVectorBasisIndex x n M) : ℂ) *
      (Module.finrank ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ S) : ℂ) *
      ∑ w : Equiv.Perm (Fin n) with (∀ i (z : x.Kˣ), Valued.v (z : x.K) = 1 → C (w i) z = C0 i z),
        ∏ i, ((C (w i) ϖ : ℂ)) ^ m i := by
  obtain ⟨hd, A', hA', htr⟩ := fix_equiv hu hS hcomp _ _ A hA
  rw [htr, hd]
  by_cases hC : Triv C M
  · haveI := finite_Om (x := x) (n := n) M hu
    haveI := Fintype.ofFinite (FixedVectorBasisIndex x n M)
    haveI : Nonempty (FixedVectorBasisIndex x n M) := ⟨Quotient.mk (omS x n M) ⟨1, one_mem _⟩⟩
    rw [trace_main hu hC hC0 hm A' hA', finrank_Wf hM hC, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  · have h := Wf_bot (x := x) hu hM hC
    haveI : Subsingleton (PrincipalSeriesFixedVectors C M) := by rw [h]; infer_instance
    rw [Module.finrank_zero_of_subsingleton, Subsingleton.elim A' 0, map_zero]
    simp

end ArtinGaloisProofs.loctrin
