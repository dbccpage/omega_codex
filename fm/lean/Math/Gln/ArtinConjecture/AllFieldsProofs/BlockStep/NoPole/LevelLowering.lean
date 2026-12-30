import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.Compression
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.Divisor
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.EulerMeasure
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.FlatBasic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NoPoleAtZeros
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.EF.BlockStep₂
variable {p n h : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O k : Type} [CommRing O] [CA.IsCNL O] [PComplete p O] [Field k]
  [IsDomain O] [IsDiscreteValuationRing O] [Algebra O k] [IsFractionRing O k] {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ} {g : F.G}
  {Z : ZetaOperators h F O} {c : k} {μ : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T)} {e : List (Name S) →₀ k}

theorem commute_wordEval_of_commute_letters {ι : Type} {v : ι → Matrix (Fin h) (Fin h) k} {M : Matrix (Fin h) (Fin h) k} (hv : ∀ ν, Commute M (v ν))
    (P : List ι →₀ k) : Commute M (evalWords id v P) := by
  unfold evalWords Finsupp.sum
  refine Commute.sum_right _ _ _ fun w _ => Commute.smul_right (Commute.list_prod_right _ _ fun y hy => ?_) _
  obtain ⟨ν, -, rfl⟩ := List.mem_map.1 hy
  exact hv ν

theorem der_push {B T T' : F.Lev} (le : B ≤ T) (le' : T ≤ T') {χ'' : F.G →* Oˣ} (pairB : IsPair B ρ χ'')
    {π : ClassGroupModTorsion T' →ₜ* ClassGroupModTorsion T} (hπ : ∀ g, π (toG T' g) = toG T g) (b : Iwasawa O (ClassGroupModTorsion T')) :
    der χ'' (push O π b) 1 = der χ'' b 1 := by
  classical
  obtain ⟨ev, hev1, hev, -⟩ := pairB.exists_eval le
  obtain ⟨ev', hev1', hev', -⟩ := pairB.exists_eval (le.trans le')
  obtain ⟨r, -, cc, -⟩ := exists_coords (p := p) T'
  have hout : ∀ y : ClassGroupModTorsion T', toG T' (ClassGroupModTorsion.out y) = y := fun y => Function.surjInv_eq (toG_surjective T') y
  have hF : ∀ y : ClassGroupModTorsion T', ev (push O π (of O y)) = ((χ''⁻¹ (ClassGroupModTorsion.out y) : Oˣ) : O) := by
    intro y; rw [push_of, ← hout y, hπ, hev1, hout]
  have hF' : ∀ y : ClassGroupModTorsion T', ev' (of O y) = ((χ''⁻¹ (ClassGroupModTorsion.out y) : Oˣ) : O) := by
    intro y; conv_lhs => rw [← hout y]
    rw [hev1']
  have key : (ev : Iwasawa O (ClassGroupModTorsion T) →+* O).comp (push O π : Iwasawa O (ClassGroupModTorsion T') →+* Iwasawa O (ClassGroupModTorsion T)) = (ev' : Iwasawa O (ClassGroupModTorsion T') →+* O) := by
    apply ringHom_ext_basis cc (IsLocalRing.maximalIdeal O)
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom, RingHom.coe_coe]
      rw [hF]
      have hs := (IsLocalRing.mem_maximalIdeal _).2 (pairB.small (ClassGroupModTorsion.out (cc.symm (Multiplicative.ofAdd (Pi.single i 1)))))
      have : ((χ''⁻¹ (ClassGroupModTorsion.out (cc.symm (Multiplicative.ofAdd (Pi.single i 1)))) : Oˣ) : O) - 1 =
          -((χ''⁻¹ (ClassGroupModTorsion.out (cc.symm (Multiplicative.ofAdd (Pi.single i 1)))) : Oˣ) : O) *
            ((χ'' (ClassGroupModTorsion.out (cc.symm (Multiplicative.ofAdd (Pi.single i 1)))) : O) - 1) := by
        rw [MonoidHom.inv_apply, neg_mul, mul_sub, Units.inv_mul, mul_one]; ring
      rw [this]
      exact Ideal.mul_mem_left _ _ hs
    · intro a; simp
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom, RingHom.coe_coe]
      rw [hF, hF']
  rw [hev, hev']
  exact DFunLike.congr_fun key b

theorem push_mu_ne_zero (H : Hyp S ρ χ g Z c μ e) {T : F.Lev} (good : IsGood S T ρ χ) {w : Place p} (hw : w ∉ T)
    (goodw : IsGood S (T.add w) ρ χ) {π : ClassGroupModTorsion (T.add w) →ₜ* ClassGroupModTorsion T} (hπ : ∀ g, π (toG _ g) = toG T g) : push O π (μ (T.add w)) ≠ 0 := by
  classical
  haveI := (iwasawa_isDomain_and_uniqueFactorization p O T).1
  have le : S ≤ T := good.toIsDeepModulus.toDeepLE.le
  set φ : F.G := ArtinSoluble.D.frob F.K w
  have fr : w.IsFrob F.G φ := ArtinSoluble.D.isFrob_frob F.K w
  have hxa := xi_add (H.pair.rep.mono le) hw fr hπ
  have hμw := (H.hμ (T.add w) goodw.toIsDeepModulus).map (push O π)
  refine (Associated.ne_zero_iff (hμw.trans hxa)).2 (mul_ne_zero ?_ ?_)
  · obtain ⟨ev, hev1, -, -⟩ := H.pair.exists_eval le
    intro h0
    have h1 := congrArg ev h0
    rw [map_zero, ← AlgHom.coe_toRingHom, RingHom.map_det, map_sub, map_one] at h1
    have htw : (ev : Iwasawa O (ClassGroupModTorsion T) →+* O).mapMatrix (ρ.twistBy (toG T) φ) = ((χ⁻¹ φ : Oˣ) : O) • ρ φ := by
      ext a b
      simp [MatRep.twistBy, MatRep.twist_apply, MatRep.base, MatRep.map_apply, hev1]
    rw [htw] at h1
    have h2 : (1 : Matrix (Fin n) (Fin n) O) - ((χ⁻¹ φ : Oˣ) : O) • ρ φ = ((χ⁻¹ φ : Oˣ) : O) • (Matrix.scalar (Fin n) ((χ φ : Oˣ) : O) - ρ φ) := by
      rw [smul_sub, Matrix.scalar_apply]
      congr 1
      ext a b
      by_cases hab : a = b
      · subst hab; simp [Matrix.one_apply, Matrix.diagonal_apply, MonoidHom.inv_apply]
      · simp [Matrix.one_apply, Matrix.diagonal_apply, hab]
    rw [h2, Matrix.det_smul, ← Matrix.eval_charpoly] at h1
    have hwin : w ∈ T.add w := Or.inr (Place.mem_prime_self _ w)
    have hwS : w ∉ S := fun h => hw (le h)
    exact (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (goodw.euler w hwin hwS φ fr)) h1
  · obtain ⟨-, η, hη⟩ := good.simple H.pair H.zero H.sm
    obtain ⟨ev, -, -, hD⟩ := H.pair.exists_eval le
    obtain ⟨D, hD1, -⟩ := hD η
    intro h0
    rw [h0, hD1, map_zero] at hη
    exact hη rfl

theorem step_down (H : Hyp S ρ χ g Z c μ e) {B T : F.Lev} (le : B ≤ T) {χ'' : F.G →* Oˣ} (pairB : IsPair B ρ χ'')
    (good : IsGood S T ρ χ) {w : Place p} (hw : w ∉ T) (goodw : IsGood S (T.add w) ρ χ)
    (hT : RegAt (T.add w) Z (evalWords id (lets Z c) e) χ'') : RegAt T Z (evalWords id (lets Z c) e) χ'' := by
  classical
  intro A _ j x hj loc
  haveI := (iwasawa_isDomain_and_uniqueFactorization p O T).1
  obtain ⟨ev, hev1, hev, -⟩ := pairB.exists_eval le
  haveI hprime : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime _
  obtain ⟨jA, hjA⟩ := exists_field_map_to_localization (k := k) ev
  have hunits : ∀ y : (RingHom.ker ev).primeCompl, IsUnit (x y) := by
    intro y; apply loc; rw [hev]; exact fun h => y.2 ((RingHom.mem_ker).2 h)
  set φA : (Localization.AtPrime (RingHom.ker ev)) →+* A := IsLocalization.lift hunits
  have hφx : ∀ b, φA (algebraMap _ (Localization.AtPrime (RingHom.ker ev)) b) = x b := IsLocalization.lift_eq hunits
  have hφj : ∀ y, φA (jA y) = j y := by
    intro y
    have : φA.comp jA = j := IsLocalization.ringHom_ext (nonZeroDivisors O) (RingHom.ext fun a => by
      simp only [RingHom.coe_comp, Function.comp_apply, ← hjA, hφx, hj])
    exact congrArg (fun f : k →+* A => f y) this
  set E0 := evalWords id (lets Z c) e
  suffices hA : E0.map jA * (Z T).map (algebraMap _ (Localization.AtPrime (RingHom.ker ev))) * E0.map jA ∣ E0.map jA * (Z T).map (algebraMap _ (Localization.AtPrime (RingHom.ker ev))) by
    have := map_dvd φA.mapMatrix hA
    have e1 : φA.mapMatrix (E0.map jA) = E0.map j := by ext r s; simp [hφj]
    have e2 : φA.mapMatrix ((Z T).map (algebraMap _ (Localization.AtPrime (RingHom.ker ev)))) = (Z T).map x := by ext r s; simp [hφx]
    simp only [map_mul] at this
    rwa [e1, e2] at this
  have leTT : T ≤ T.add w := fun v hv => Or.inl hv
  obtain ⟨π, hπ⟩ := exists_lower leTT
  set x' : Iwasawa O (ClassGroupModTorsion (T.add w)) →+* (Localization.AtPrime (RingHom.ker ev)) := (algebraMap _ (Localization.AtPrime (RingHom.ker ev))).comp (push O π : Iwasawa O (ClassGroupModTorsion (T.add w)) →+* Iwasawa O (ClassGroupModTorsion T))
  have hj' : ∀ a, x' (algebraMap O _ a) = jA (algebraMap O k a) := by
    intro a
    show algebraMap _ _ (push O π (algebraMap O _ a)) = _
    rw [AlgHom.commutes]; exact hjA a
  have loc' : ∀ b, der χ'' b 1 ≠ 0 → IsUnit (x' b) := by
    intro b hb
    rw [← der_push le leTT pairB hπ b, hev] at hb
    exact isUnit_localization_of_eval_ne_zero ev _ hb
  obtain ⟨C, hC⟩ := hT (Localization.AtPrime (RingHom.ker ev)) jA x' hj' loc'
  obtain ⟨ℋ, hℋc, hℋ⟩ := H.fib.euler
  set φ : F.G := ArtinSoluble.D.frob F.K w
  have fr : w.IsFrob F.G φ := ArtinSoluble.D.isFrob_frob F.K w
  obtain ⟨nn, aa, -, hmeas⟩ := euler_meas hℋ good.toIsDeepModulus hw goodw.toIsDeepModulus fr hπ
  have hZw := hmeas (Localization.AtPrime (RingHom.ker ev)) jA (algebraMap _ (Localization.AtPrime (RingHom.ker ev))) (fun a => hjA a)
  set P := ∑ i, (algebraMap _ (Localization.AtPrime (RingHom.ker ev)) (of O (toG T φ))) ^ i.1 • (aa i).1.map jA
  have hZw' : (Z (T.add w)).map x' = P * (Z T).map (algebraMap _ (Localization.AtPrime (RingHom.ker ev))) := hZw
  have hcomm : Commute P (E0.map jA) := by
    refine Commute.sum_left _ _ _ fun i _ => Commute.smul_left ?_ _
    have h1 : Commute (aa i).1 E0 := commute_wordEval_of_commute_letters (fun ν => Commute.smul_right ((hℋc _ (aa i).2).2 ν) c) e
    exact h1.map jA.mapMatrix
  obtain ⟨m, a₀, b₀, ζ, hab, hba, hζ, htri⟩ := compress H
  set α := a₀.map jA
  set β := b₀.map jA
  have hEab : E0.map jA = α * β := by rw [show E0 = a₀ * b₀ from hab.symm, Matrix.map_mul]
  have hβα : β * α = 1 := by
    show b₀.map jA * a₀.map jA = 1
    rw [← Matrix.map_mul, hba]; exact Matrix.map_one _ (map_zero _) (map_one _)
  set Zs := (Z T).map (algebraMap _ (Localization.AtPrime (RingHom.ker ev)))
  set Zw := (Z (T.add w)).map x'
  have hjalg : ∀ a, algebraMap _ (Localization.AtPrime (RingHom.ker ev)) (algebraMap O (Iwasawa O (ClassGroupModTorsion T)) a) = jA (algebraMap O k a) := fun a => hjA a
  have triT := htri T good (Localization.AtPrime (RingHom.ker ev)) jA (algebraMap _ (Localization.AtPrime (RingHom.ker ev))) hjalg
  have triW := htri (T.add w) goodw (Localization.AtPrime (RingHom.ker ev)) jA x' hj'
  have detT : (β * Zs * α).det = ∏ i, jA (c⁻¹ * ζ i) * algebraMap _ (Localization.AtPrime (RingHom.ker ev)) (μ T) := by
    rw [Matrix.det_of_isUpperTriangular]
    · exact Finset.prod_congr rfl fun i _ => by rw [triT i i le_rfl, if_pos rfl]
    · intro i i' hlt
      rw [triT i i' (le_of_lt hlt), if_neg (show i' ≠ i from ne_of_lt hlt)]
  have detW : (β * Zw * α).det = ∏ i, jA (c⁻¹ * ζ i) * x' (μ (T.add w)) := by
    rw [Matrix.det_of_isUpperTriangular]
    · exact Finset.prod_congr rfl fun i _ => by rw [triW i i le_rfl, if_pos rfl]
    · intro i i' hlt
      rw [triW i i' (le_of_lt hlt), if_neg (show i' ≠ i from ne_of_lt hlt)]
  have hζ0 : ∀ i, ζ i ≠ 0 := by
    intro i h0
    have := congrFun hζ i
    rw [Pi.pow_apply, h0, zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt), Pi.one_apply] at this
    exact zero_ne_one this
  have hinj : Function.Injective (algebraMap (Iwasawa O (ClassGroupModTorsion T)) (Localization.AtPrime (RingHom.ker ev))) :=
    IsLocalization.injective (Localization.AtPrime (RingHom.ker ev)) (Ideal.primeCompl_le_nonZeroDivisors (RingHom.ker ev))
  have detW0 : (β * Zw * α).det ≠ 0 := by
    rw [detW]
    refine Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero ?_ ?_
    · exact (map_ne_zero jA).2 (mul_ne_zero (inv_ne_zero H.hc) (hζ0 i))
    · show algebraMap _ (Localization.AtPrime (RingHom.ker ev)) (push O π (μ (T.add w))) ≠ 0
      rw [Ne, ← map_zero (algebraMap (Iwasawa O (ClassGroupModTorsion T)) (Localization.AtPrime (RingHom.ker ev)))]
      exact fun h => push_mu_ne_zero H good hw goodw hπ (hinj h)
  set Pc := β * P * α
  have hβP : β * P = Pc * β := by
    calc β * P = (β * α) * β * P := by rw [hβα, Matrix.one_mul]
      _ = β * ((α * β) * P) := by simp only [Matrix.mul_assoc]
      _ = β * (P * (α * β)) := by rw [← hEab, hcomm.eq]
      _ = Pc * β := by simp only [Pc, Matrix.mul_assoc]
  have hKw : β * Zw * α = Pc * (β * Zs * α) := by
    rw [show Zw = P * Zs from hZw', ← Matrix.mul_assoc β P, hβP]; simp only [Matrix.mul_assoc]
  have hPc0 : Pc.det ≠ 0 := by
    intro h0; apply detW0; rw [hKw, Matrix.det_mul, h0, zero_mul]
  have hβα' : ∀ Y : Matrix (Fin m) (Fin h) (Localization.AtPrime (RingHom.ker ev)), β * (α * Y) = Y := fun Y => by rw [← Matrix.mul_assoc, hβα, Matrix.one_mul]
  have hβP' : ∀ Y : Matrix (Fin h) (Fin h) (Localization.AtPrime (RingHom.ker ev)), β * (P * Y) = Pc * (β * Y) := fun Y => by rw [← Matrix.mul_assoc, hβP, Matrix.mul_assoc]
  have h1 : β * (E0.map jA * Zw) = β * (E0.map jA * Zw * E0.map jA * C) := congrArg (fun M => β * M) hC
  rw [hEab, show Zw = P * Zs from hZw'] at h1
  simp only [Matrix.mul_assoc, hβα', hβP'] at h1
  have h3 := congrArg (fun M => Pc.adjugate * M) h1
  simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h3
  have h4 : β * Zs = β * (Zs * (α * (β * C))) := by
    ext r s
    have := congrFun (congrFun h3 r) s
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    simpa only [Matrix.mul_assoc] using mul_left_cancel₀ hPc0 this
  refine ⟨C, ?_⟩
  rw [hEab]
  simp only [Matrix.mul_assoc]
  rw [h4]

end ArtinAllFieldsProofs.NoPoleAtZeros
