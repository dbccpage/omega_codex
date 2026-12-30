import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LargeSplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.TameCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.HeckeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.PrescribedCompletionTower
open PolarisedDeformation

lemma prime_uniq {P : Ideal Zb} (hP : P.IsMaximal) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (a : (p : Zb) ∈ P) (b : (q : Zb) ∈ P) : p = q := by
  by_contra hne
  have hc : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hne)
  obtain ⟨u, v, e⟩ := hc.map (Int.castRingHom Zb)
  simp only [eq_intCast, Int.cast_natCast] at e
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ P.add_mem (P.mul_mem_left _ a) (P.mul_mem_left _ b)))

lemma prime_in {P : Ideal Zb} (hP : P.IsMaximal) (n : ℕ) (hn : 0 < n) (h : (n : Zb) ∈ P) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (p : Zb) ∈ P := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have n1 : n ≠ 1 := by
      rintro rfl
      exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h))
    obtain ⟨k, hk⟩ := Nat.minFac_dvd n
    have pp := Nat.minFac_prime n1
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hkn : k < n := by
      have := pp.two_le
      rw [hk]; nlinarith
    have e : (n : Zb) = (n.minFac : Zb) * (k : Zb) := by
      rw [← Nat.cast_mul, ← hk]
    rw [e] at h
    rcases hP.isPrime.mem_or_mem h with a | b
    · exact ⟨_, pp, Nat.minFac_le hn, a⟩
    · obtain ⟨p, h1, h2, h3⟩ := ih k hkn hk0 b
      exact ⟨p, h1, by omega, h3⟩

lemma frobenius_pow_notMem_gal_cyclotomic {K : Fld} {P : Ideal Zb} (fd : FiniteDimensional ℚ K) (hP : P.IsMaximal) {f j m : ℕ} [NeZero m]
    (hj0 : 0 < j) (hjf : j < f) (hm : m + 1 = GaloisComparison.qq K P ^ f) {φ : G} (hφ : IsFrob K P φ) :
    φ ^ j ∉ Gal (cyc m) := by
  have := hP
  intro hin
  have hq := WeilDeligneTheory.one_lt_residueCard₁₃ K P
  have out := kf.out_cyc fd hP (by omega : f ≠ 0) hm
  have hv : ((ClassFieldsTheory.R.ep m φ : (ZMod m)ˣ) : ZMod m) = GaloisComparison.qq K P := ClassFieldsTheory.R.modCyclotomicChar_frobenius out hφ
  have h := ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 hin
  rw [map_pow] at h
  have := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val, hv, Units.val_one, ← Nat.cast_pow, ← Nat.cast_one,
    ZMod.natCast_eq_natCast_iff] at this
  have h1 : 1 ≤ GaloisComparison.qq K P ^ j := Nat.one_le_pow _ _ (by omega)
  have h2 := (Nat.modEq_iff_dvd' h1).1 this.symm
  have h3 : GaloisComparison.qq K P ≤ GaloisComparison.qq K P ^ j := Nat.le_self_pow hj0.ne' _
  have h4 := Nat.le_of_dvd (by omega) h2
  have h5 : GaloisComparison.qq K P ^ j < GaloisComparison.qq K P ^ f := Nat.pow_lt_pow_right hq hjf
  omega

lemma fin_ge {K K₁ : Fld} {P : Ideal Zb} (fd : FiniteDimensional ℚ K) (fd₁ : FiniteDimensional ℚ K₁)
    (hP : P.IsMaximal) {f m : ℕ} [NeZero m] (hm : m + 1 = GaloisComparison.qq K P ^ f) {φ : G} (hφ : IsFrob K P φ)
    (hd : φ ∈ Dec P) (hl : loc K₁ P ≤ Gal (cyc m)) : f ≤ Module.finrank ℚ K₁ := by
  let e : Fin f → (K₁ →ₐ[ℚ] Qb) := fun i => ((φ ^ i.val : G) : Qb →ₐ[ℚ] Qb).comp K₁.val
  have inj : Function.Injective e := by
    have key : ∀ i j : Fin f, i.val < j.val → e i ≠ e j := by
      intro i j hij he
      have fix : φ ^ (j.val - i.val) ∈ Gal K₁ := mem_Gal.2 fun x hx => by
        have h1 := DFunLike.congr_fun he ⟨x, hx⟩
        have h2 : (φ ^ i.val) x = (φ ^ j.val) x := h1
        rw [show j.val = i.val + (j.val - i.val) by omega, pow_add] at h2
        have h3 : (φ ^ i.val) x = (φ ^ i.val) ((φ ^ (i.val + (j.val - i.val) - i.val)) x) := by
          simpa using h2
        have := (φ ^ i.val).injective h3
        simpa using this.symm
      exact frobenius_pow_notMem_gal_cyclotomic fd hP (by omega) (by have := j.2; omega) hm hφ
        (hl (Subgroup.mem_inf.2 ⟨pow_mem hd _, fix⟩))
    intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e) : i.val ≠ j.val) with a | a
    · exact key i j a h
    · exact key j i a h.symm
  have := Fintype.card_le_of_injective e inj
  rwa [Fintype.card_fin, AlgHom.card] at this

lemma not_same_smul_or_not_same_smul {K K' : Fld} (hK : Fd K) (hK' : Fd K') (le : K ≤ K') {P : Ideal Zb} (hloc : loc K P ≤ Gal K')
    {x z : G} (hxK : x ∈ Gal K) (hzK : z ∈ Gal K) (hx : x ∉ Gal K') (hz : z ∉ Gal K')
    (hxz : x * z⁻¹ ∉ Gal K') : ¬ Same (kp K') P (x • P) ∨ ¬ Same (kp K') P (z • P) := by
  by_contra hcon
  simp only [not_or, not_not] at hcon
  obtain ⟨⟨h₁, a₁, e₁⟩, ⟨h₂, a₂, e₂⟩⟩ := hcon
  have sub1 : Gal (kp K') ≤ Gal (kp K) := Gal_anti (hu.totally_real_subfield_mono le)
  have sub2 : Gal K ≤ Gal (kp K) := Gal_anti inf_le_left
  have sub3 : Gal K' ≤ Gal (kp K') := Gal_anti inf_le_left
  have key : ∀ {w h : G}, w ∈ Gal K → h ∈ Gal (kp K') → w • P = h • P → w ∉ Gal K' →
      h⁻¹ * w ∈ Dec P ∧ h⁻¹ * w ∈ Gal (kp K) ∧ h⁻¹ * w ∉ Gal K := by
    intro w h hw hh e nw
    have d : h⁻¹ * w ∈ Dec P := by
      show (h⁻¹ * w) • P = P
      rw [mul_smul, e, inv_smul_smul]
    refine ⟨d, mul_mem (inv_mem (sub1 hh)) (sub2 hw), fun m => nw ?_⟩
    have y := hloc (Subgroup.mem_inf.2 ⟨d, m⟩)
    have : w ∈ Gal (kp K') := by
      simpa using mul_mem hh (sub3 y)
    exact hu.cm_key hK hK' le (Subgroup.mem_inf.2 ⟨this, hw⟩)
  obtain ⟨d₁, g₁, n₁⟩ := key hxK a₁ e₁ hx
  obtain ⟨d₂, g₂, n₂⟩ := key hzK a₂ e₂ hz
  have t := hK.1.two _ g₁ _ (inv_mem g₂) n₁ (fun m => n₂ (by simpa using inv_mem m))
  have y := hloc (Subgroup.mem_inf.2 ⟨mul_mem d₁ (inv_mem d₂), t⟩)
  refine hxz (hu.cm_key hK hK' le (Subgroup.mem_inf.2 ⟨?_, mul_mem hxK (inv_mem hzK)⟩))
  have := mul_mem (mul_mem a₁ (sub3 y)) (inv_mem a₂)
  have e : h₁ * (h₁⁻¹ * x * (h₂⁻¹ * z)⁻¹) * h₂⁻¹ = x * z⁻¹ := by group
  rwa [e] at this

lemma qq_le_qq_of_field_le {K K' : Fld} (fd : FiniteDimensional ℚ K') (le : K ≤ K') {P : Ideal Zb} (hP : P.IsMaximal) :
    GaloisComparison.qq K P ≤ GaloisComparison.qq K' P := by
  have := hP
  have h1 := WeilDeligneTheory.one_lt_residueCard₁₃ K' P
  rw [mh1.qq_eq_card_range_rf, mh1.qq_eq_card_range_rf]
  rw [mh1.qq_eq_card_range_rf] at h1
  have : Finite (mh1.rf K' P).range := Nat.finite_of_card_ne_zero (by omega)
  exact Nat.card_le_card_of_injective (Subring.inclusion (mh1.residueMap_range_mono le)) (Subring.inclusion_injective _)

theorem field_condition_of_tower {l N : ℕ} {K K' : Fld} (h : IsDefiniteUnitaryBaseField l N K) (t : FieldTower₃ K K') : IsDefiniteUnitaryBaseField l N K' := by
  obtain ⟨fd', le⟩ := ke.fieldTower_isUnramifiedCMField_and_le t h.fd
  have sm : ∀ {P : Ideal Zb}, Spl K P → Spl K' P := fun s => hu.spl_mono h.fd fd' le s
  refine ⟨fd', fun P hP hl => ?_, fun P hP => ?_, ?_⟩
  · obtain ⟨a, P', m, l', n⟩ := h.ell P hP hl
    exact ⟨sm a, P', m, l', fun ⟨g, hg, e⟩ => n ⟨g, Gal_anti (hu.totally_real_subfield_mono le) hg, e⟩⟩
  · rcases h.q P hP with a | a
    · exact .inl (sm a)
    · exact .inr (a.trans (qq_le_qq_of_field_le fd'.1.fd le hP))
  · have := h.d
    have f1 := fd'.1.fd
    have := LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
      (IntermediateField.inclusion le).injective
    have := h.d
    omega

theorem exists_tower_enlarge_split (hFl : PolarisedDeformation.K.Fl) {K X N : Fld} (hK : Fd K) (fX : FiniteDimensional ℚ X) (gX : GalOver (kp K) X)
    (fN : FiniteDimensional ℚ N) (gN : GalOver ⊥ N) {S Z : Set (Ideal Zb)} {B : Finset ℕ}
    (hS : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P) (hZ : ∀ P ∈ Z, P.IsMaximal ∧ ¬ Off B P)
    (inv : ∀ P ∈ S, ∀ g ∈ Gal (kp K), g • P ∈ S) (invZ : ∀ P ∈ Z, ∀ g ∈ Gal (kp K), g • P ∈ Z)
    (dj : ∀ P ∈ Z, P ∉ S) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ LinearlyDisjointFromGalois K K₁ X ∧
      (∀ P ∈ S, Spl K₁ P ∧ loc K₁ P = loc K P) ∧ ∀ P ∈ Z, Spl K₁ P ∧ loc K₁ P ≤ Gal N := by
  obtain ⟨T, r, t, c⟩ := mh1.reps_of hFl hK.1.tr.1 (S := S ∪ Z) (B := B) (fun P hP => hP.elim (hS P) (hZ P))
  obtain ⟨K₁, h1, h2, h3, h4, h5⟩ := hFl.1 K X T (fun P => if P ∈ S then ⊥ else N) hK fX gX r
    (fun P _ => by
      by_cases hP : P ∈ S
      · rw [if_pos hP]; exact ⟨inferInstance, fun g _ h _ => Gal_bot _⟩
      · rw [if_neg hP]; exact ⟨fN, fun g _ h hh => gN.2 g (Gal_bot g) h hh.2⟩)
  refine ⟨K₁, h1, h2, h4, fun P hP => ?_, fun P hP => ?_⟩
  · obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (c P (Or.inl hP))
    have QS : Q ∈ S := by simpa using inv _ hP g⁻¹ (inv_mem hg)
    obtain ⟨a, b⟩ := h5 Q hQ g hg
    simp only [QS, if_true] at b
    refine ⟨a, Subgroup.ext fun x => ?_⟩
    rw [mh1.loc_smul hK.1 hg]
    have := b (g⁻¹ * x * g)
    simp only [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at this
    exact this.trans ⟨fun h => h.1, fun h => ⟨h, Gal_bot _⟩⟩
  · obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (c P (Or.inr hP))
    have QS : Q ∉ S := dj Q (by simpa using invZ _ hP g⁻¹ (inv_mem hg))
    obtain ⟨a, b⟩ := h5 Q hQ g hg
    simp only [QS, if_false] at b
    refine ⟨a, fun x hx => ?_⟩
    have h1 := (b (g⁻¹ * x * g)).1 (by simpa [mul_assoc] using hx)
    have h2 := gN.2 g (Gal_bot g) _ h1.2
    simpa [mul_assoc] using h2

end AutomorphyLifting.PrescribedCompletionTower
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting
open PolarisedDeformation PolarisedDeformation.th3

theorem iharaAvoidanceParahoricOddRank_of (hPA : PolarisedDeformation.GaloisPatchingTheorem) (hS2 : AutomorphyLifting.SystemLargePrime) (hCI : PolarisedDeformation.C.CopIrr) (hCF : PolarisedDeformation.C.CopFlat) (hRw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing)
    (hFL : TameTaylorWilesSystems.T.FontaineLaffailleIrreducible) (hTD : TameTaylorWilesSystems.T.TameRingSpecialFibreDimension) (hChi : TameTaylorWilesSystems.T.Chi) (hIA : TameTaylorWilesSystems.T.ParahoricIharaAvoidance) (hTG : TameTaylorWilesSystems.T.TameGal)
    (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hDL : PerfectRingCohomology.T.DimLe) (hDE : PerfectRingCohomology.T.DimEq) : AutomorphyLifting.IharaAvoidanceParahoricOddRank := by
  intro a
  obtain ⟨C₁, hC₁⟩ := hS2 a
  obtain ⟨C₂, hC₂⟩ := hFL a (a - 1)
  refine ⟨C₁ + C₂ + a, fun l _ K _ ι π' R' Y hk hBf hLrg hY hB => ?_⟩
  have hl1 : C₁ < l := by have := hLrg.1; omega
  have hl2 : C₂ < l := by have := hLrg.1; omega
  have hla : a < l := by have := hLrg.1; omega
  have ha : 0 < a := by have := hk.one; omega
  have fK : FiniteDimensional ℚ K := hk.fd.1.fd
  obtain ⟨T, hYT, hTr, hCov, hTm⟩ := th2.exists_representatives_cover_ell fK hY.dv Y.T
    (fun P hP => ⟨hY.reps.1 P hP, .inl (T_U hP)⟩) hY.reps.2
  have hCov' : Cov l K T (∅ ∪ Y.U K) := by rwa [Set.empty_union]
  have hTm' : ∀ P ∈ T, P.IsMaximal ∧ (P ∈ (∅ : Set (Ideal Zb)) ∪ Y.U K ∨ (l : Zb) ∈ P) := by
    rwa [Set.empty_union]
  have hne : T.Nonempty := by
    obtain ⟨P, hP, hlP⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have := ((hCov P hP).1 fun P' hP' => by simp [h0] at hP').2
    exact this hlP
  obtain ⟨E₀, fE₀, hE₀⟩ := hC₁ l K ι π' R' Y T hk hBf ⟨hl1, hLrg.2⟩ hY hYT hCov
  let sh : Ideal Zb → Fld := fun _ => K
  let Xs : Ideal Zb → GL (Fin a) (kl l) := fun _ => 1
  let ψs : Ideal Zb → Fin a → G → (kl l)ˣ := fun _ _ _ => 1
  have hsh : ∀ P ∈ (∅ : Set (Ideal Zb)), ShD K P (red R') (sh P) (Xs P) (ψs P) := fun P hP => hP.elim
  classical
  obtain ⟨E₀', hle, fE₀', hmem⟩ := exists_finiteDimensional_ge_mem E₀ fE₀ (Y.T.biUnion fun P => Finset.univ.image (Y.c P))
  obtain ⟨E₁, hle1, fE₁, hE₁⟩ := exists_adequate_large_coeffField hk hB hY.dv hTr hCov' hTm' hne E₀' fE₀' Xs
  have hFLi : FLi l a := fun E k P ρb R ρ Z => hC₂ l E k P ρb R ρ Z hl2
  have key : ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E → ∃ (d : ℕ)
      (M₀ : Bool → HeckeModule E (Gal K) a (Fin d → OE E)), (∀ b x, ∃ π, Out ι π' π ((M₀ b).r x) ∅ (Y.U K) ∅ ∧
        Y.Lev ι b π) ∧
      (∀ b σ, GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) σ → (∀ P ∈ T, Y.S K b P σ) →
        (b = true → ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen σ (Y.τ P)).val) →
          ∃ z, AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen ((M₀ b).r z))) ∧
      ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), PolarisedTaylorWilesLift (kp K) K T (red R') (TaylorWilesData₂.nil E) A r →
        (∀ P ∈ T, ((l : Zb) ∈ P ∨ P ∈ Y.T) → Lim (loc K P) (red R') A r (Y.S K false P)) →
        ∀ g ∈ Gal K, ∀ i, IsIntegral (OE E) ((r g).val.charpoly.coeff i) := fun E hE fE => by
    obtain ⟨hRes, hAdq, hLar, hXr⟩ := hE₁ E hE fE
    obtain ⟨d, M₀, hSys, hOut⟩ := hE₀ E (hle.trans (hle1.trans hE)) hRes
    exact ⟨d, M₀, hOut, core hPA hCI hCF hRw hTD hChi hIA hTG hBR hDL hDE hFLi fK hY hla ha hLrg.2
      hk.ell hTr hYT hTm' sh Xs ψs hsh fE hRes hAdq hLar hXr (fun P hP j => hle1.trans hE
        (hmem _ (Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩))) hSys⟩
  refine ⟨fun b R hT hS hE => ?_, E₁, fE₁, fun E hE fE A r hl polarization_condition hunr hLim => ?_⟩
  · obtain ⟨d, M₀, hOut, hA, -⟩ := key E₁ le_rfl fE₁
    obtain ⟨γ, hγ⟩ := lift_iso hT.iso
    have hG := gpt_cj_of_red_eq hT hCov hγ
    obtain ⟨z, hz⟩ := hA b (cj γ R) hG (fun P hP => S_iso hY b fK (hTm P hP).1
      (hT.rep.mono inf_le_right) (isRep_conjRep₂ (hT.rep.mono inf_le_right) γ) (Iso.gen (iso_conjRep₂ γ R))
      (hS P (hTm P hP).1)) fun hb P hP => by
        have := exact_conj_matrix (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) γ) (hE hb P hP)
        simpa [gen, cj, map_mul, map_inv] using this
    obtain ⟨π, hπ, hL⟩ := hOut b z
    exact ⟨π, out_iso hπ hT.rep ((Iso.gen (iso_conjRep₂ γ R)).trans hz).symm, hL⟩
  · obtain ⟨d, M₀, -, -, hB'⟩ := key E hE fE
    refine hB' A r ⟨hl, polarization_condition, fun P hP hO _ g hg => hunr P hP (fun h => ((hCov P hP).1 hO).1 h)
      ((hCov P hP).1 hO).2 g hg, fun i => i.elim0⟩ fun P hP h => hLim P (hTm P hP).1 h


namespace PrescribedCompletionTower

theorem exists_disjoint_tower_with_field_condition (hFl : PolarisedDeformation.K.Fl) {l : ℕ} (N : ℕ) {K X : Fld} (lp : l.Prime) (hK : Fd K)
    (fX : FiniteDimensional ℚ X) (gX : GalOver (kp K) X) :
    ∃ K', FieldTower₃ K K' ∧ LinearlyDisjointFromGalois (kp K) (kp K') X ∧ LinearlyDisjointFromGalois K K' X ∧ IsDefiniteUnitaryBaseField l N K' ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal K' := by
  have fK : FiniteDimensional ℚ K := hK.1.fd
  let B₀ : Finset ℕ := insert l (Finset.range ((N + 1) ^ 2 + 1))
  obtain ⟨p₀, hge, hp₀⟩ := Nat.exists_infinite_primes (l + (N + 1) ^ 2 + 2)
  obtain ⟨P₀, mP₀, hP₀⟩ := AutomorphyLiftingStatement.exists_over hp₀
  have := mP₀
  have hq := WeilDeligneTheory.one_lt_residueCard₁₃ K P₀
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = GaloisComparison.qq K P₀ ^ (N + 4) :=
    ⟨GaloisComparison.qq K P₀ ^ (N + 4) - 1, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))⟩
  have m0 : 0 < m := by
    have : GaloisComparison.qq K P₀ ≤ GaloisComparison.qq K P₀ ^ (N + 4) := Nat.le_self_pow (by omega) _
    omega
  have : NeZero m := ⟨m0.ne'⟩
  let S : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B₀ P}
  have offB : ∀ {P : Ideal Zb}, ¬ Off B₀ P → ¬ Off (insert p₀ B₀) P := fun h o =>
    h fun p hp => o p (Finset.mem_insert_of_mem hp)
  have nS : P₀ ∉ S := fun h => h.2 fun p hp pp a => by
    have e := prime_uniq mP₀ pp hp₀ a hP₀
    subst e
    simp only [B₀, Finset.mem_insert, Finset.mem_range] at hp
    omega
  obtain ⟨K₁, hT, hF, hD1, hD2, hSp, hZl⟩ := mm1.enlarge2 hFl hK fX gX (fd_cyc m0) (mm1.galOver_cyc m)
    (S := S) (Z := {P₀}) (B := insert p₀ B₀) (fun P hP => ⟨hP.1, offB hP.2⟩)
    (fun P hP => by
      obtain rfl : P = P₀ := hP
      exact ⟨mP₀, fun o => o p₀ (Finset.mem_insert_self _ _) hp₀ hP₀⟩)
    (fun P hP g _ => ⟨LocalLiftingRing.smul_max g hP.1, fun o => hP.2 fun p hp pp a => o p hp pp (mh1.nat_mem_smul.2 a)⟩)
  have hloc := hZl P₀ rfl nS
  have le := hu.le_of_fieldTower₂ hT
  have f₁ : FiniteDimensional ℚ K₁ := hF.1.fd
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P₀
  have hφl : φ ∈ loc K P₀ := LocalLiftingRing.frob_loc fK mP₀ hφ
  have hd : φ ∈ Dec P₀ := (Subgroup.mem_inf.1 hφl).1
  have notin : ∀ j, 0 < j → j < N + 4 → φ ^ j ∉ Gal K₁ := fun j a b h =>
    frobenius_pow_notMem_gal_cyclotomic fK mP₀ a b hm hφ (hloc (Subgroup.mem_inf.2 ⟨pow_mem hd j, h⟩))
  have hS : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → P ∈ S := fun P hP hl =>
    ⟨hP, fun o => o l (Finset.mem_insert_self _ _) lp hl⟩
  have hlocl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal K₁ := fun P hP hl g hg => by
    rw [← (hSp P (hS P hP hl)).2] at hg
    exact (Subgroup.mem_inf.1 hg).2
  refine ⟨K₁, hT, hD1, hD2, ⟨hF, fun P hP hl => ⟨(hSp P (hS P hP hl)).1, ?_⟩, fun P hP => ?_, ?_⟩, hlocl⟩
  · have n1 : φ ∉ Gal K₁ := by simpa using notin 1 (by omega) (by omega)
    have n2 : φ * φ ∉ Gal K₁ := by simpa [pow_two] using notin 2 (by omega) (by omega)
    have n3 : φ * (φ * φ)⁻¹ ∉ Gal K₁ := fun h => n1 (by simpa using inv_mem h)
    have φK := hφ.1
    rcases not_same_smul_or_not_same_smul hK hF le (hlocl P hP hl) φK (mul_mem φK φK) n1 n2 n3 with a | a
    · exact ⟨_, LocalLiftingRing.smul_max _ hP, mh1.nat_mem_smul.2 hl, a⟩
    · exact ⟨_, LocalLiftingRing.smul_max _ hP, mh1.nat_mem_smul.2 hl, a⟩
  · by_cases hP' : P ∈ S
    · exact .inl (hSp P hP').1
    · refine .inr ?_
      have off : Off B₀ P := by
        by_contra o
        exact hP' ⟨hP, o⟩
      have := hP
      have h1 := WeilDeligneTheory.one_lt_residueCard₁₃ K₁ P
      have qin : (GaloisComparison.qq K₁ P : Zb) ∈ P := WeilDeligneTheory.F.q_mem (WeilDeligneTheory.ptP K₁ f₁ P hP)
      obtain ⟨p, pp, ple, pin⟩ := prime_in hP _ (by omega) qin
      by_contra hlt
      exact off p (Finset.mem_insert_of_mem (Finset.mem_range.2 (by omega))) pp pin
  · exact fin_ge fK f₁ mP₀ hm hφ hd hloc

end PrescribedCompletionTower

namespace T
theorem bfF (hFl : PolarisedDeformation.K.Fl) : AutomorphyLifting.T.BfF := fun l N K lp =>
  ⟨fun K' h t => PrescribedCompletionTower.field_condition_of_tower h t, fun N' hN h => ⟨h.fd, h.ell, fun P hP => (h.q P hP).imp id fun a =>
      (Nat.pow_le_pow_left (by omega) 2).trans a, by have := h.d; omega⟩,
    fun X hK fX gX => PrescribedCompletionTower.exists_disjoint_tower_with_field_condition hFl N lp hK fX gX⟩

theorem tow (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) : AutomorphyLifting.T.Tow := by
  intro l n _ K N R B B' hK rep fN hdis
  obtain ⟨X, fX, gX, KX, h1X, cX, hX⟩ := hIm l n K R hK rep
  have gXk : GalOver (kp K) X := ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  obtain ⟨N₀, fN₀, leN, nN⟩ := CharactersWithLocalConditions.exists_normal N
  have gN : GalOver ⊥ N₀ := ⟨bot_le, fun g _ h hh => nN g h hh⟩
  have offL : ∀ {P : Ideal Zb} {C D : Finset ℕ}, C ⊆ D → ¬ Off C P → ¬ Off D P := fun s h o =>
    h fun p hp => o p (s hp)
  have inv : ∀ (C : Finset ℕ) (P : Ideal Zb), P.IsMaximal ∧ ¬ Off C P → ∀ g : G,
      (g • P).IsMaximal ∧ ¬ Off C (g • P) := fun C P hP g =>
    ⟨LocalLiftingRing.smul_max g hP.1, fun o => hP.2 fun p hp pp a => o p hp pp (mh1.nat_mem_smul.2 a)⟩
  obtain ⟨K₁, hT, hF, hD, hS, hZ⟩ := PrescribedCompletionTower.exists_tower_enlarge_split hFl hK fX gXk fN₀ gN
    (S := {P | P.IsMaximal ∧ ¬ Off B' P}) (Z := {P | P.IsMaximal ∧ ¬ Off B P}) (B := B ∪ B')
    (fun P hP => ⟨hP.1, offL Finset.subset_union_right hP.2⟩)
    (fun P hP => ⟨hP.1, offL Finset.subset_union_left hP.2⟩)
    (fun P hP g _ => inv _ P hP g) (fun P hP g _ => inv _ P hP g)
    (fun P hP hP' => by
      have o1 := hP.2
      have o2 := hP'.2
      simp only [Off, not_forall] at o1 o2
      obtain ⟨p, a, pp, b⟩ := o1
      obtain ⟨q, c, qq, d⟩ := o2
      have e := PrescribedCompletionTower.prime_uniq hP.1 pp qq (not_not.1 b) (not_not.1 d)
      subst e
      exact Finset.disjoint_left.1 hdis a c)
  have le := hu.le_of_fieldTower₂ hT
  obtain ⟨i1, -, i3⟩ := hX X K₁ le_rfl le hD
  refine ⟨K₁, hT, hF, fun P hP o => ?_, fun P hP o => ?_, fun hB => ?_, fun hr => ?_⟩
  · obtain ⟨a, b⟩ := hZ P ⟨hP, o⟩
    exact ⟨a, b.trans (Gal_anti leN)⟩
  · obtain ⟨a, b⟩ := hS P ⟨hP, o⟩
    refine ⟨a, fun g hg => ?_⟩
    rw [← b] at hg
    exact (Subgroup.mem_inf.1 hg).2
  · refine ⟨i3 hB.1, ?_, fun h z hz => le (hB.2.2 h z hz)⟩
    rw [i1]
    exact hB.2.1
  · have hom := rep.1.red
    intro V hV
    refine hr V fun g hg => ?_
    obtain ⟨h, hh, e⟩ := hD g hg
    have hhK : h ∈ Gal K := Gal_anti le hh
    have eK : h⁻¹ * g ∈ Gal K := mul_mem (inv_mem hhK) hg
    have := hom h hhK _ eK
    rw [mul_inv_cancel_left, h1X _ e, mul_one] at this
    rw [this]
    exact hV h hh
end T
end AutomorphyLifting

end
end
