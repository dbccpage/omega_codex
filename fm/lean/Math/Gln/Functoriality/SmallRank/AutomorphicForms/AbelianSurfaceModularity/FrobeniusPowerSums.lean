import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.Defs
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.DisjointQuadraticSteps
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.FrobeniusSquareRoots
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.MonodromyDeterminant
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleTower
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (normOfPlaceUnder)
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace AbelianSurfaceModularity
namespace ModularSumsAndInduction
variable {k k' : Fld} [NumberField k] [NumberField k'] {l n : ℕ} [Fact l.Prime]
theorem frob_up (le : k ≤ k') {Q : Ideal Zb} [Q.IsMaximal] {φ : G} {f : ℕ} (hφ : IsFrob k Q φ)
    (U : Ine Q ⊓ Gal k ≤ Gal k') (hq : normOfPlaceUnder k' Q = normOfPlaceUnder k Q ^ f) : IsFrob k' Q (φ ^ f) := by
  obtain ⟨ψ, hψ⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := k') Q inferInstance
  have hp : ∀ x : Zb, φ ^ f • x - x ^ normOfPlaceUnder k' Q ∈ Q := fun x => by
    rw [hq]; exact PolarisedDeformation.ke.frob_pow hφ f x
  have hk : ψ ∈ Gal k := Gal_anti le hψ.1
  have hu : φ ^ f * ψ⁻¹ ∈ Ine Q ⊓ Gal k := by
    refine Subgroup.mem_inf.2 ⟨fun x => ?_, mul_mem (pow_mem hφ.1 f) (inv_mem hk)⟩
    have a := hp (ψ⁻¹ • x)
    have b := hψ.2 (ψ⁻¹ • x)
    rw [smul_inv_smul] at b
    change x - _ ^ normOfPlaceUnder k' Q ∈ Q at b
    have := sub_mem a b
    rw [sub_sub_sub_cancel_right] at this
    rw [mul_smul]
    exact this
  have : φ ^ f = (φ ^ f * ψ⁻¹) * ψ := by group
  exact ⟨this ▸ mul_mem (U hu) hψ.1, hp⟩
theorem dvd_of_mem (le : k ≤ k') {Q : Ideal Zb} [Q.IsMaximal] {φ : G} {f j : ℕ} (hφ : IsFrob k Q φ)
    (U : Ine Q ⊓ Gal k ≤ Gal k') (hq : normOfPlaceUnder k' Q = normOfPlaceUnder k Q ^ f) (hf : 0 < f) (h1 : 1 < normOfPlaceUnder k Q)
    (hj : φ ^ j ∈ Gal k') : f ∣ j := by
  have hF := (frob_up le hφ U hq).1
  have hd0 : 0 < Nat.gcd j f := Nat.gcd_pos_of_pos_right _ hf
  have hd : φ ^ Nat.gcd j f ∈ Gal k' := by
    have : φ ^ ((Nat.gcd j f : ℕ) : ℤ) = (φ ^ j) ^ (Nat.gcdA j f) * (φ ^ f) ^ (Nat.gcdB j f) := by
      rw [Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul]; simp
    rw [← zpow_natCast, this]
    exact mul_mem (zpow_mem hj _) (zpow_mem hF _)
  have h2 : normOfPlaceUnder k' Q ≤ normOfPlaceUnder k Q ^ Nat.gcd j f :=
    PolarisedDeformation.ke.qq_le_of_smul_sub_pow_mem hd (fun x => PolarisedDeformation.ke.frob_pow hφ _ x) (Nat.one_lt_pow hd0.ne' h1)
  rw [hq] at h2
  have h3 := (Nat.pow_le_pow_iff_right h1).1 h2
  have h4 := Nat.le_of_dvd hf (Nat.gcd_dvd_right j f)
  have : Nat.gcd j f = f := le_antisymm h4 h3
  exact this ▸ Nat.gcd_dvd_left j f
theorem charpoly_frobenius_eq_of_unramified {r : Rep n (Ql l)} (hR : IsHom (Gal k') r) {Q Q' : Ideal Zb} [Q'.IsMaximal] (s : Same k' Q Q')
    (u : Unram k' Q' r) {φ ψ : G} (hφ : IsFrob k' Q φ) (hψ : IsFrob k' Q' ψ) :
    (r φ).val.charpoly = (r ψ).val.charpoly := by
  obtain ⟨x, hx, rfl⟩ := s
  have f' : IsFrob k' (x • Q) (x * φ * x⁻¹) := EllipticTateModule.TeichmullerQuadraticTwisting.frob_conj hx hφ
  have i := ClassFieldsTheory.A.frob_eq f' hψ
  have m : x * φ * x⁻¹ ∈ Gal k' := f'.1
  have ri : r ((x * φ * x⁻¹)⁻¹ * ψ) = 1 := u _ (Subgroup.mem_inf.2 ⟨i, mul_mem (inv_mem m) hψ.1⟩)
  have e : r ψ = r (x * φ * x⁻¹) := by
    have : ψ = (x * φ * x⁻¹) * ((x * φ * x⁻¹)⁻¹ * ψ) := by group
    rw [this, hR _ m _ (mul_mem (inv_mem m) hψ.1), ri, mul_one]
  have e2 : r ψ = r x * r φ * (r x)⁻¹ := by
    rw [e, hR _ (mul_mem hx hφ.1) _ (inv_mem hx), hR _ hx _ hφ.1, hR.inv hx]
  rw [e2, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
theorem tr_pow_roots (ι : Ql l ≃+* ℂ) (A : Matrix (Fin n) (Fin n) (Ql l)) (j : ℕ) :
    (((A.charpoly.map ι.toRingHom).roots).map (· ^ j)).sum = ι (A ^ j).trace := by
  rw [← Matrix.charpoly_map, ← AutomorphicRepresentationsGL.tr_pow]
  show (ι.toRingHom.mapMatrix A ^ j).trace = _
  rw [← map_pow]
  simp [Matrix.trace, map_sum]
theorem qP_eq_absNorm (v : RamanujanSelberg.Pl k) {Q : Ideal Zb} (e : Q.under (𝓞 k) = v.asIdeal) : normOfPlaceUnder k Q = Ideal.absNorm v.asIdeal := by
  unfold normOfPlaceUnder
  rw [e, Ideal.absNorm_apply, Submodule.cardQuot_apply]
theorem isCMField_of_isCMSubfield (h : IsCMSubfield₂ k') : IsCMField k' := by
  obtain ⟨F, hF, hq, hc⟩ := h
  obtain ⟨⟨c, -, hcc⟩, hall, -⟩ := EllipticTateModule.InertPlaceTraceZero.exists_field_rootsOfUnity_sq_eq_one F hF
  have g : TotallyRealFunctoriality.V4.Good k' := by
    refine ⟨fun a b ha hb => ?_, fun a ha x hx => ?_⟩
    · have := hq.two a (hall a ha) b (hall b hb) (hc a ha) (hc b hb)
      rwa [inv_eq_of_mul_eq_one_left (TotallyRealModularity.SmoothingRotationAverages.cc_sq ha)]
    · refine mem_of_fixed fun g hg => ?_
      have t := EllipticTateModule.TeichmullerQuadraticTwisting.q_conj hq (hall a ha) (hc a ha) hg
      have t2 := Gal_anti (le_refl _) t
      have e := CharactersWithLocalConditions.mem_Gal.1 (show a⁻¹ * g * a ∈ Gal k' by
        rw [inv_eq_of_mul_eq_one_left (TotallyRealModularity.SmoothingRotationAverages.cc_sq ha)]
        have := EllipticTateModule.TeichmullerQuadraticTwisting.q_conj hq (hall a ha) (hc a ha) hg
        rwa [inv_eq_of_mul_eq_one_left (TotallyRealModularity.SmoothingRotationAverages.cc_sq ha)] at this) x hx
      have := congrArg a e
      simpa using this
  exact TotallyRealFunctoriality.V4.cm_of_good k' g hcc (hc c hcc)
end ModularSumsAndInduction
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (normOfPlaceUnder)
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace AbelianSurfaceModularity
namespace ModularSumsAndInduction
theorem fib_card {α : Type} {d : ℕ} (W : Finset α) (π : Fin d → α) (f : α → ℕ) (hm : ∀ i, π i ∈ W)
    (hs : ∑ w ∈ W, f w = d) (hl : ∀ w ∈ W, f w ≤ (Finset.univ.filter (π · = w)).card) :
    ∀ w ∈ W, (Finset.univ.filter (π · = w)).card = f w := by
  have e : ∑ w ∈ W, f w = ∑ w ∈ W, (Finset.univ.filter (π · = w)).card := by
    rw [hs, ← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := W) (f := π) (fun i _ => hm i)]; simp
  exact fun w hw => ((Finset.sum_eq_sum_iff_of_le hl).1 e w hw).symm
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {l n n' : ℕ} [Fact l.Prime]
theorem card_idx {d : ℕ} {σ : Fin d → G} (hσ : ∀ i, σ i ∈ Gal k) (hu : ∀ g ∈ Gal k, ∃! i, (σ i)⁻¹ * g ∈ Gal k') :
    (Gal k').relIndex (Gal k) = d := by
  let m : Fin d → Gal k ⧸ (Gal k').subgroupOf (Gal k) := fun i => QuotientGroup.mk ⟨σ i, hσ i⟩
  have bij : Function.Bijective m := by
    refine ⟨fun i j e => ?_, fun x => ?_⟩
    · have e2 : (σ i)⁻¹ * σ j ∈ Gal k' := by simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.1 e
      exact (hu (σ j) (hσ j)).unique e2 (by simp)
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨i, hi, -⟩ := hu g g.2
      exact ⟨i, QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using hi)⟩
  rw [Subgroup.relIndex, Subgroup.index, ← Nat.card_congr (Equiv.ofBijective m bij), Nat.card_fin]
theorem sum_fd {v : AutomorphicTensorProduct.Pl k} (hu : AutomorphicTensorProduct.UnrIn h v) : ∑ w ∈ BaseChangeAndInduction.ov h v, AutomorphicTensorProduct.fd h w = (Gal k').relIndex (Gal k) := by
  have s : {w : AutomorphicTensorProduct.Pl k' | AutomorphicTensorProduct.und h w = v} = ((BaseChangeAndInduction.ov h v : Finset _) : Set _) := by
    ext w; simp only [Set.mem_ofPred_eq, Finset.mem_coe, AutomorphicTensorProduct.mem_placesOver₅]
  have := hu
  unfold AutomorphicTensorProduct.UnrIn at this
  rwa [s, finsum_mem_coe_finset, (CharactersWithLocalConditions.relfinrank_eq h).1] at this
theorem placeUnder_eq_of_under_eq {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {Q : Ideal Zb} (hw : Q.under (𝓞 k') = w.asIdeal)
    (hv : Q.under (𝓞 k) = v.asIdeal) : AutomorphicTensorProduct.und h w = v := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  haveI : IsScalarTower k k' Qb := .of_algebraMap_eq fun _ => rfl
  refine (AutomorphicTensorProduct.placeBelow_eq_iff₃ h w v).2 ?_
  rw [← hw, Ideal.under_under, hv]
theorem under_of {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {Q : Ideal Zb} (hw : Q.under (𝓞 k') = w.asIdeal)
    (hu : AutomorphicTensorProduct.und h w = v) : Q.under (𝓞 k) = v.asIdeal := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  haveI : IsScalarTower k k' Qb := .of_algebraMap_eq fun _ => rfl
  rw [← (AutomorphicTensorProduct.placeBelow_eq_iff₃ h w v).1 hu, ← hw, Ideal.under_under]
theorem q_up {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {Q : Ideal Zb} (hw : Q.under (𝓞 k') = w.asIdeal)
    (hu : AutomorphicTensorProduct.und h w = v) : normOfPlaceUnder k' Q = normOfPlaceUnder k Q ^ AutomorphicTensorProduct.fd h w := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have : w.asIdeal.LiesOver v.asIdeal := ⟨((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w v).1 hu).symm⟩
  rw [qP_eq_absNorm w hw, qP_eq_absNorm v (under_of h hw hu), BaseChangeAndInduction.Q.fd_eq h w]
  exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal).symm
theorem q_gt (v : AutomorphicTensorProduct.Pl k) {Q : Ideal Zb} (e : Q.under (𝓞 k) = v.asIdeal) : 1 < normOfPlaceUnder k Q := by
  rw [qP_eq_absNorm v e]
  have h0 := (Ideal.absNorm_eq_zero_iff (I := v.asIdeal)).not.2 v.ne_bot
  have h1 := (Ideal.absNorm_eq_one_iff (I := v.asIdeal)).not.2 v.isPrime.ne_top
  omega
theorem under_eq_place_asIdeal (K : Fld) [NumberField K] (Q : Ideal Zb) (hQ : Q.IsMaximal) : Q.under (𝓞 K) = (TotallyRealModularity.pl K Q hQ).asIdeal :=
  (PolarisedDeformation.pt K Q hQ).ov
theorem ex_idx {d : ℕ} {σ : Fin d → G} (hu : ∀ g ∈ Gal k, ∃! i, (σ i)⁻¹ * g ∈ Gal k') {P R : Ideal Zb} [P.IsMaximal] [R.IsMaximal]
    (e : P.under (𝓞 k) = R.under (𝓞 k)) : ∃ i, ((σ i)⁻¹ • P).under (𝓞 k') = R.under (𝓞 k') := by
  obtain ⟨g, hg, rfl⟩ := trans_primes k P R e
  obtain ⟨i, hi, -⟩ := hu g⁻¹ (inv_mem hg)
  refine ⟨i, ?_⟩
  have := EllipticTateModule.TeichmullerQuadraticTwisting.under_smul (F := k') (P := g • P) hi
  rwa [mul_smul, inv_smul_smul] at this
theorem tr_formula (ι : Ql l ≃+* ℂ) {r : Rep n (Ql l)} {r' : Rep n' (Ql l)} (hr : IsHom (Gal k') r') {d : ℕ} {σ : Fin d → G}
    (hσ : ∀ i, σ i ∈ Gal k) (hu : ∀ g ∈ Gal k, ∃! i, (σ i)⁻¹ * g ∈ Gal k')
    (ht : ∀ g ∈ Gal k, (r g).val.trace = ∑ i, if (σ i)⁻¹ * g * σ i ∈ Gal k' then (r' ((σ i)⁻¹ * g * σ i)).val.trace else 0)
    {P : Ideal Zb} [P.IsMaximal] {φ : G} (hφ : IsFrob k P φ) {v : AutomorphicTensorProduct.Pl k} (hv : P.under (𝓞 k) = v.asIdeal)
    (hur : AutomorphicTensorProduct.UnrIn h v) (U : ∀ Q : Ideal Zb, Q.IsMaximal → Q.under (𝓞 k) = v.asIdeal → Unram k' Q r')
    (Pw : AutomorphicTensorProduct.Pl k' → Ideal Zb) (φw : AutomorphicTensorProduct.Pl k' → G)
    (hw : ∀ w ∈ BaseChangeAndInduction.ov h v, (Pw w).IsMaximal ∧ (Pw w).under (𝓞 k') = w.asIdeal ∧ IsFrob k' (Pw w) (φw w)) (j : ℕ) :
    ι (r (φ ^ j)).val.trace = ∑ w ∈ BaseChangeAndInduction.ov h v, (AutomorphicTensorProduct.fd h w : ℂ) * if AutomorphicTensorProduct.fd h w ∣ j then
      ((((r' (φw w)).val.charpoly.map ι.toRingHom).roots).map (· ^ (j / AutomorphicTensorProduct.fd h w))).sum else 0 := by
  have hmax : ∀ i, ((σ i)⁻¹ • P).IsMaximal := fun i => Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb _)
  let π : Fin d → AutomorphicTensorProduct.Pl k' := fun i => TotallyRealModularity.pl k' _ (hmax i)
  have hov : ∀ i, ((σ i)⁻¹ • P).under (𝓞 k') = (π i).asIdeal := fun i => under_eq_place_asIdeal k' _ _
  have hvi : ∀ i, ((σ i)⁻¹ • P).under (𝓞 k) = v.asIdeal := fun i => (EllipticTateModule.TeichmullerQuadraticTwisting.under_smul (inv_mem (hσ i))).trans hv
  have hund : ∀ i, AutomorphicTensorProduct.und h (π i) = v := fun i => placeUnder_eq_of_under_eq h (hov i) (hvi i)
  have hm : ∀ i, π i ∈ BaseChangeAndInduction.ov h v := fun i => AutomorphicTensorProduct.mem_placesOver₅.2 (hund i)
  let y : Fin d → G := fun i => (σ i)⁻¹ * φ * σ i
  have hy : ∀ i, IsFrob k ((σ i)⁻¹ • P) (y i) := fun i => by
    simpa [y] using EllipticTateModule.TeichmullerQuadraticTwisting.frob_conj (inv_mem (hσ i)) hφ
  have ey : ∀ i a, (σ i)⁻¹ * φ ^ a * σ i = y i ^ a := fun i a => by
    simpa [y] using (conj_pow (a := (σ i)⁻¹) (b := φ) (i := a)).symm
  have key : ∀ i a, y i ^ a ∈ Gal k' → AutomorphicTensorProduct.fd h (π i) ∣ a := fun i a ha => by
    haveI := hmax i
    exact dvd_of_mem h (hy i) (BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn h hur (hvi i)) (q_up h (hov i) (hund i)) (BaseChangeAndInduction.fd_pos h _) (q_gt v (hvi i)) ha
  have hl : ∀ w ∈ BaseChangeAndInduction.ov h v, AutomorphicTensorProduct.fd h w ≤ (Finset.univ.filter (π · = w)).card := by
    intro w hw'
    obtain ⟨m1, m2, m3⟩ := hw w hw'
    haveI := m1
    obtain ⟨i, hi⟩ := ex_idx hu (P := P) (R := Pw w) (hv.trans (under_of h m2 (AutomorphicTensorProduct.mem_placesOver₅.1 hw')).symm)
    have hpi : π i = w := IsDedekindDomain.HeightOneSpectrum.ext ((hov i).symm.trans (hi.trans m2))
    have ex : ∀ a : ℕ, ∃ i', (σ i')⁻¹ * (φ ^ a * σ i) ∈ Gal k' := fun a =>
      (hu _ (mul_mem (pow_mem hφ.1 a) (hσ i))).exists
    choose idx hidx using ex
    have hfix : ∀ a : ℕ, φ ^ a • P = P := fun a => pow_mem (WeilDeligneTheory.frob_loc hφ).1 a
    have same : ∀ a, π (idx a) = w := fun a => by
      have := EllipticTateModule.TeichmullerQuadraticTwisting.under_smul (F := k') (P := (σ i)⁻¹ • P) (hidx a)
      rw [mul_smul, mul_smul, smul_inv_smul, hfix] at this
      exact IsDedekindDomain.HeightOneSpectrum.ext ((hov _).symm.trans (this.trans ((hov i).trans (by rw [hpi]))))
    have inj : ∀ a b, a ≤ b → b < AutomorphicTensorProduct.fd h w → idx a = idx b → a = b := by
      intro a b hab hb e
      have m := mul_mem (inv_mem (hidx a)) (hidx b)
      rw [e] at m
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
      have e2 : ((σ (idx (a + c)))⁻¹ * (φ ^ a * σ i))⁻¹ * ((σ (idx (a + c)))⁻¹ * (φ ^ (a + c) * σ i)) = y i ^ c := by
        rw [← ey, pow_add]; group
      rw [e2] at m
      have := key i _ m
      rw [hpi] at this
      have := Nat.eq_zero_of_dvd_of_lt this (by omega)
      omega
    calc AutomorphicTensorProduct.fd h w = (Finset.range (AutomorphicTensorProduct.fd h w)).card := by simp
      _ ≤ _ := Finset.card_le_card_of_injOn idx (fun a _ => by simp [same a]) (fun a ha b hb e => by
        have ha' := Finset.mem_range.1 ha
        have hb' := Finset.mem_range.1 hb
        rcases le_total a b with c | c
        · exact inj a b c hb' e
        · exact (inj b a c ha' e.symm).symm)
  have hc := fib_card (BaseChangeAndInduction.ov h v) π (AutomorphicTensorProduct.fd h) hm (by rw [sum_fd h hur, card_idx hσ hu]) hl
  let c : AutomorphicTensorProduct.Pl k' → ℂ := fun w => if AutomorphicTensorProduct.fd h w ∣ j then
    ((((r' (φw w)).val.charpoly.map ι.toRingHom).roots).map (· ^ (j / AutomorphicTensorProduct.fd h w))).sum else 0
  have ht2 : ∀ i, ι (if (σ i)⁻¹ * φ ^ j * σ i ∈ Gal k' then (r' ((σ i)⁻¹ * φ ^ j * σ i)).val.trace else 0) = c (π i) := by
    intro i
    rw [ey]
    haveI := hmax i
    obtain ⟨m1, m2, m3⟩ := hw _ (hm i)
    haveI := m1
    have hF := frob_up h (hy i) (BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn h hur (hvi i)) (q_up h (hov i) (hund i))
    by_cases hd : AutomorphicTensorProduct.fd h (π i) ∣ j
    · obtain ⟨m, hmj⟩ := id hd
      have e : y i ^ j = (y i ^ AutomorphicTensorProduct.fd h (π i)) ^ m := by rw [← pow_mul, ← hmj]
      have hmem : y i ^ j ∈ Gal k' := e ▸ pow_mem hF.1 m
      have hdiv : j / AutomorphicTensorProduct.fd h (π i) = m := by rw [hmj]; exact Nat.mul_div_cancel_left m (BaseChangeAndInduction.fd_pos h _)
      simp only [c]
      rw [if_pos hmem, if_pos hd, hdiv, e, hr.pow hF.1, Units.val_pow_eq_pow_val, ← tr_pow_roots,
        charpoly_frobenius_eq_of_unramified hr (trans_primes k' _ _ (m2.trans (hov i).symm)) (U _ (hmax i) (hvi i)) m3 hF]
    · simp only [c]
      rw [if_neg (fun hmem => hd (key i j hmem)), if_neg hd, map_zero]
  rw [ht (φ ^ j) (pow_mem hφ.1 j), map_sum]
  calc _ = ∑ i, c (π i) := Finset.sum_congr rfl fun i _ => ht2 i
    _ = ∑ w ∈ BaseChangeAndInduction.ov h v, ∑ i ∈ Finset.univ.filter (π · = w), c (π i) :=
      (Finset.sum_fiberwise_of_maps_to (fun i _ => hm i) _).symm
    _ = _ := Finset.sum_congr rfl fun w hw' => by
      rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), Finset.sum_const, hc w hw', nsmul_eq_mul]
end ModularSumsAndInduction
end AbelianSurfaceModularity
end
end
