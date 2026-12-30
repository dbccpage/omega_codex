import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.BigImage
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.BigImageStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.BigImageChebotarev
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.ResidualFullImage
open scoped Classical Matrix Pointwise
noncomputable section
namespace MoretBaillyTheory.BigImageEllipticCurve

theorem bigImageUniform_aux (hCh : CharactersWithLocalConditions.Chebotarev) (hH : AutomorphyLiftingStatement.Hermite) (hX : EllipticTateModule.T.TateModuleExistence) (hB : EllipticTateModule.T.GoodReductionBasics) (hT : EllipticTateModule.T.TateModuleGoodReduction)
    (hD : EllipticTateModule.T.TateDeterminantCyclotomic) (hO : EllipticTateModule.T.OrdinaryUnramifiedQuotient) (h5 : EllipticTateModule.T.FiveTorsionSplitOrdinary) (hR : EllipticTateModule.T.CyclotomicPowerReciprocity) (hI : EllipticTateModule.T.AbelianInertiaImages) (hS : EllipticTateModule.T.SplitPrimesBoundedPPart)
    (hK : EllipticTateModule.T.HalfCartanSubgroups) : MoretBaillyTheory.T.BigImageUniform := by
  intro k W hTR ov hnD
  have hfd := hTR.1
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  obtain ⟨⟨B, hgood⟩, -⟩ := hB k W ov
  refine ⟨B, fun c => ?_⟩
  have h5f : FiniteDimensional ℚ (tf k W 5) := ((hX k W ov).2.2.2.1 5 (by norm_num)).1
  obtain ⟨c0, hc0⟩ := hS.1 (tf k W 5) ∅ h5f
  obtain ⟨p, hp, hpb, hpS, -⟩ := hc0 (5 + B.sup id)
  obtain ⟨P₀, hP₀, hpP⟩ := exists_over hp
  obtain ⟨a, ha⟩ := hgood P₀ hP₀ (off_big hP₀ hp hpP (by omega))
  obtain ⟨hq, hna, hlt⟩ := h5 k W p P₀ a ov hp (by omega) hpS hP₀ hpP ha
  have hne : P₀.under (𝓞 k) ≠ ⊥ := fun e => by
    have : (p : 𝓞 k) ∈ P₀.under (𝓞 k) := by
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hpP
    rw [e, Ideal.mem_bot] at this
    exact hp.ne_zero (by exact_mod_cast this)
  obtain ⟨h, π, h0, hspan⟩ := principal k hfd _ hne
  obtain ⟨M, M0, hMB⟩ := bound k hfd B c
  have hm0 : 0 < 2 * M * h := by positivity
  obtain ⟨s, hs, hL⟩ := lucas a p (Nat.prime_iff_prime_int.1 hp) hna hlt (2 * M * h) hm0
  obtain ⟨ba, hba⟩ := avoid k hTR π (2 * M) s ((p : ℤ) ^ (2 * M * h)) hs
  obtain ⟨C, hC⟩ := hK
  obtain ⟨NK, hNK, hher⟩ := hH k B 2 hfd
  have hb : ∀ K : Fld, ∃ b' : ℕ, K ≤ NK → k ≤ K → k.relfinrank K = 2 →
      ∀ (l : ℕ) [Fact l.Prime] (r : G → GL (Fin 2) (ZMod l)), b' < l → ResidualRepBasisProperties k W r →
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) →
      (∀ g ∈ Gal k, g ∉ Gal K → ad (r g).val) → False := fun K => by
    by_cases h : K ≤ NK ∧ k ≤ K ∧ k.relfinrank K = 2
    · have fK : FiniteDimensional ℚ K := Module.Finite.of_injective
        (IntermediateField.inclusion h.1).toLinearMap (IntermediateField.inclusion h.1).injective
      obtain ⟨b', hb'⟩ := dihedral_quadratic_field_false_of_lt hI hfd hnD hgood fK h.2.1 h.2.2
      exact ⟨b', fun _ _ _ => hb'⟩
    · exact ⟨0, fun a1 a2 a3 => (h ⟨a1, a2, a3⟩).elim⟩
  choose bK hbK using hb
  obtain ⟨bm, hbm⟩ := ((fin_fld NK hNK).image bK).bddAbove
  obtain ⟨b0, hb0⟩ := nat_bound hP₀
  refine ⟨5 + B.sup id + ba + C + bm + b0, fun l _ hlb hsp5 hcl => ?_⟩
  have hl : l.Prime := Fact.out
  have hspk : SplC l k := fun P a b => (hsp5 P a b).trans (Gal_anti le_sup_left)
  have hord : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a, GoodAt k W P a ∧ ¬ (l : ℤ) ∣ a := by
    intro P hP hlP
    obtain ⟨a, ha⟩ := hgood P hP (off_big hP hl hlP (by omega))
    exact ⟨a, ha, (h5 k W l P a ov hl (by omega) hsp5 hP hlP ha).2.1⟩
  refine ⟨hord, fun e ρ ht => ?_⟩
  obtain ⟨P, hP, hlP⟩ := exists_over hl
  obtain ⟨a1, ha1, hna1⟩ := hord P hP hlP
  obtain ⟨X, x1, x2, -⟩ := hO l k W e ρ P a1 ov ht hP ha1 hlP hna1
  let Z := Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := l)) X
  have pk := residualRepBasisProperties_of_ordinary hX hT hD hO ov ht hord Z
  have hv : ∀ g, (Z * md ρ g * Z⁻¹).val = (X * ρ g * X⁻¹).val.map PadicInt.toZMod := fun g => by
    have : Z * md ρ g * Z⁻¹ = Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := l)) (X * ρ g * X⁻¹) := by
      rw [map_mul, map_mul, map_inv]; rfl
    rw [this]; rfl
  have hcy : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ d : (ZMod l)ˣ, ∃ g ∈ Ine P, um l (ez l g) = d := by
    intro P hP hlP d
    obtain ⟨u, hu⟩ := um_surjective d
    obtain ⟨g, hg, e⟩ := hI.2.1 l P hP hlP u
    exact ⟨g, hg, by rw [show ez l g = u from e]; exact hu⟩
  have half : ∀ d : (ZMod l)ˣ, ∃ h ∈ img pk.hom, h.val 1 0 = 0 ∧ h.val 1 1 = 1 ∧ h.val 0 0 = d := by
    intro d
    obtain ⟨g, hg, e⟩ := hcy P hP hlP d
    have hk : g ∈ Gal k := (Ine_le_Dec P).trans (hspk P hP hlP) hg
    have v10 : (Z * md ρ g * Z⁻¹).val 1 0 = 0 := by
      rw [hv, Matrix.map_apply, x1 g ⟨Ine_le_Dec P hg, hk⟩, map_zero]
    have v11 : (Z * md ρ g * Z⁻¹).val 1 1 = 1 := by
      rw [hv, Matrix.map_apply, x2 g ⟨hg, hk⟩, map_one]
    have dd := pk.det g hk
    rw [e, Matrix.det_fin_two, v10, v11] at dd
    exact ⟨_, ⟨g, hk, rfl⟩, v10, v11, by simpa using dd⟩
  rcases (hC l (img pk.hom) (by omega)).1 half with hi | ⟨X', hX'⟩
  · exact full_of hD ov ht (Z := Z) fun s hs => by
      obtain ⟨g, hg, e⟩ := hi s hs
      exact ⟨g, hg, e⟩
  exfalso
  have pk' := residualRepBasisProperties_of_ordinary hX hT hD hO ov ht hord (X' * Z)
  let r' : G → GL (Fin 2) (ZMod l) := fun g => X' * Z * md ρ g * (X' * Z)⁻¹
  have hr' : ∀ g, r' g = X' * (Z * md ρ g * Z⁻¹) * X'⁻¹ := fun g => by
    simp only [r', mul_inv_rev, mul_assoc]
  have nB : ¬ ∀ g ∈ Gal k, (r' g).val 1 0 = 0 :=
    noB pk' hI hR hfd hspk rfl hP₀ ha (hb0 l hl (by omega)) hq hspan hL (hba l (by omega)) hgood hMB
      (fun p' h1 h2 => hcl p' h1 h2)
  rcases hX' with st | dd
  · exact nB fun g hg => by
      rw [hr']; exact st _ ⟨g, hg, rfl⟩
  · have hda : ∀ g ∈ Gal k, dg (r' g).val ∨ ad (r' g).val := fun g hg => by
      rw [hr']; exact (dd _ ⟨g, hg, rfl⟩).imp And.symm id
    have hne : ∃ g ∈ Gal k, ¬ dg (r' g).val := by
      by_contra hn
      simp only [not_exists, not_and, not_not] at hn
      exact nB fun g hg => (hn g hg).2
    obtain ⟨K, fK, hkK, h2, hun, had⟩ := exK pk' hfd hspk (by omega) hgood hcy hda hne
    have hKN : K ≤ NK := hher K fK hkK h2.le hun
    have := hbm (Set.mem_image_of_mem bK hKN)
    exact hbK K hKN hkK h2 l r' (by omega) pk' hun had

end MoretBaillyTheory.BigImageEllipticCurve
end
end
section
namespace MoretBaillyTheory
theorem bigImageUniform_of (hCh : CharactersWithLocalConditions.Chebotarev) (hH : AutomorphyLiftingStatement.Hermite) (hX : EllipticTateModule.T.TateModuleExistence) (hB : EllipticTateModule.T.GoodReductionBasics) (hT : EllipticTateModule.T.TateModuleGoodReduction)
    (hD : EllipticTateModule.T.TateDeterminantCyclotomic) (hO : EllipticTateModule.T.OrdinaryUnramifiedQuotient) (h5 : EllipticTateModule.T.FiveTorsionSplitOrdinary) (hR : EllipticTateModule.T.CyclotomicPowerReciprocity) (hI : EllipticTateModule.T.AbelianInertiaImages) (hS : EllipticTateModule.T.SplitPrimesBoundedPPart)
    (hK : EllipticTateModule.T.HalfCartanSubgroups) : MoretBaillyTheory.T.BigImageUniform :=
  BigImageEllipticCurve.bigImageUniform_aux hCh hH hX hB hT hD hO h5 hR hI hS hK
theorem bigImageChebotarev_of_bigImageUniform (hCh : CharactersWithLocalConditions.Chebotarev) (hI : EllipticTateModule.T.AbelianInertiaImages) (hu : MoretBaillyTheory.T.BigImageUniform) : MoretBaillyTheory.T.BigImageChebotarev :=
  BigImageEllipticCurve.bigImageChebotarev_aux hCh hI hu
end MoretBaillyTheory
end
section
namespace MoretBaillyTheory
open EllipticTateModule EllipticTateModule.L
theorem bigImageUniform_holds : T.BigImageUniform :=
  bigImageUniform_of cheb WeilDeligneTheory.hermite L.existenceProperty L.goodReductionBasics₂ L.tateModuleGoodReduction₂ L.tateDeterminantCyclotomic_holds L.ordinaryUnramifiedQuotient_holds L.fiveTorsionSplitOrdinary_holds EllipticTateModule.rec EllipticTateModule.ine (EllipticTateModule.sel cheb) EllipticTateModule.dck
theorem bigImageChebotarev_holds : T.BigImageChebotarev := bigImageChebotarev_of_bigImageUniform cheb EllipticTateModule.ine bigImageUniform_holds
end MoretBaillyTheory
end
section
open WeierstrassCurve
open EllipticTateModule (Pt xc E1 IsIntegralUnitDiscriminant Gd IsResidueEmbedding red pm)
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.EllipticPointReduction
section gen
variable {K K' Γ : Type} [Field K] [Field K'] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {π : K → K'}

lemma some_congr {W : WeierstrassCurve K'} {x x' y y' : K'} (hx : x = x') (hy : y = y')
    (h : W.toAffine.Nonsingular x y) (h' : W.toAffine.Nonsingular x' y') :
    (.some x y h : Pt W) = .some x' y' h' := by
  subst hx; subst hy; rfl

lemma reduction_eq_iff_valuation_sub_lt_one₂ (h : IsResidueEmbedding v π) {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : π x = π y ↔ v (x - y) < 1 := by
  have hd : v (x - y) ≤ 1 := (Valuation.map_sub v x y).trans (max_le hx hy)
  have h1 : π x = π (x - y) + π y := by rw [← h.add _ _ hd hy, sub_add_cancel]
  rw [← h.ker _ hd, h1]
  simp

lemma tor_zero {W : WeierstrassCurve K} (hi : IsIntegralUnitDiscriminant v W) {n : ℕ} (hn : v n = 1) {P : Pt W}
    (hP : n • P = 0) (hE : E1 v P) : P = 0 := by
  rcases hE with h | h
  · exact h
  · exfalso
    have h1 := (EllipticTateModule.fg K Γ v W P P hi (Or.inr h) (Or.inr h)).2.2.2.2 (n : ℤ) (by simpa using hn)
    have h2 : ((n : ℤ) • P) = 0 := by rw [natCast_zsmul]; exact hP
    rw [h2] at h1
    have h3 : xc (0 : Pt W) = 0 := rfl
    rw [h3, inv_zero, map_zero, map_inv₀, eq_comm, inv_eq_zero] at h1
    rw [h1] at h
    exact not_lt_of_ge zero_le' (h.trans_le' zero_le_one)

def reductionAddHom {W : WeierstrassCurve K} {W' : WeierstrassCurve K'} (h : Gd v π W W') : Pt W →+ Pt W' :=
  AddMonoidHom.mk' (red v π W W') (EllipticTateModule.L.red K K' Γ v π W W' h).2.1

lemma rH_apply_eq_red {W : WeierstrassCurve K} {W' : WeierstrassCurve K'} (h : Gd v π W W') (P : Pt W) :
    reductionAddHom h P = red v π W W' P := rfl

lemma red_inj {W : WeierstrassCurve K} {W' : WeierstrassCurve K'} (h : Gd v π W W') {n : ℕ}
    (hn : v n = 1) {P Q : Pt W} (hP : n • P = 0) (hQ : n • Q = 0)
    (e : red v π W W' P = red v π W W' Q) : P = Q := by
  have h0 : reductionAddHom h (P - Q) = 0 := by rw [map_sub, rH_apply_eq_red, rH_apply_eq_red, e, sub_self]
  have h1 : E1 v (P - Q) := ((EllipticTateModule.L.red K K' Γ v π W W' h).2.2.1 _).1 h0
  have h2 : n • (P - Q) = 0 := by rw [nsmul_sub, hP, hQ, sub_self]
  exact sub_eq_zero.1 (tor_zero h.int hn h2 h1)

lemma red_surj [IsAlgClosed K] [IsAlgClosed K'] {W : WeierstrassCurve K} {W' : WeierstrassCurve K'}
    (h : Gd v π W W') {n : ℕ} (h0 : n ≠ 0) (hn : v n = 1) (hK : (n : K) ≠ 0) (hK' : (n : K') ≠ 0)
    (hΔ : W.Δ ≠ 0) {Q : Pt W'} (hQ : n • Q = 0) : ∃ P : Pt W, n • P = 0 ∧ red v π W W' P = Q := by
  have hΔ' := (EllipticTateModule.L.red K K' Γ v π W W' h).1
  obtain ⟨-, -, c1⟩ := EllipticTateModule.L.n1 K W n hΔ h0
  obtain ⟨-, f2, c2⟩ := EllipticTateModule.L.n1 K' W' n hΔ' h0
  let f : {P : Pt W // n • P = 0} → {Q : Pt W' // n • Q = 0} :=
    fun P => ⟨reductionAddHom h P.1, by rw [← map_nsmul, P.2, map_zero]⟩
  have hf : Function.Injective f := fun P P' e =>
    Subtype.ext (red_inj h hn P.2 P'.2 (congrArg Subtype.val e))
  have hb := hf.bijective_of_nat_card_le (by rw [c1 hK, c2 hK'])
  obtain ⟨P, hP⟩ := hb.2 ⟨Q, hQ⟩
  exact ⟨P.1, P.2, congrArg Subtype.val hP⟩

lemma partner [IsAlgClosed K] [IsAlgClosed K'] {A B : WeierstrassCurve K} {W' : WeierstrassCurve K'}
    (hA : Gd v π A W') (hB : Gd v π B W') {n : ℕ} (h0 : n ≠ 0) (hn : v n = 1) (hK : (n : K) ≠ 0)
    (hK' : (n : K') ≠ 0) (hΔ : B.Δ ≠ 0) {P : Pt A} (hP : n • P = 0) :
    ∃ Q : Pt B, n • Q = 0 ∧ red v π B W' Q = red v π A W' P :=
  red_surj hB h0 hn hK hK' hΔ (by rw [← rH_apply_eq_red hA, ← map_nsmul, hP, map_zero])

lemma red_some {W : WeierstrassCurve K} {W' : WeierstrassCurve K'} (h : Gd v π W W') {x y : K}
    (hn : W.toAffine.Nonsingular x y) (hx : v x ≤ 1) :
    v y ≤ 1 ∧ ∃ h', red v π W W' (.some x y hn) = .some (π x) (π y) h' :=
  (EllipticTateModule.L.red K K' Γ v π W W' h).2.2.2.1 x y hn hx

lemma not_E1 {W : WeierstrassCurve K} {W' : WeierstrassCurve K'} (h : Gd v π W W') {P : Pt W}
    (hP : red v π W W' P ≠ 0) : ¬ E1 v P := fun e =>
  hP (((EllipticTateModule.L.red K K' Γ v π W W' h).2.2.1 P).2 e)

lemma reduction_pointMap_eq_of_reduction_eq {A B : WeierstrassCurve K} {W' : WeierstrassCurve K'} (hA : Gd v π A W') (hB : Gd v π B W')
    (g : K →+* K) (hg : Function.Injective g) (hv : ∀ z, v (g z) = v z) (hAg : A.map g = A)
    (hBg : B.map g = B) {n : ℕ} (hn : v n = 1) {P : Pt A} {Q : Pt B} (hP : n • P = 0) (hQ : n • Q = 0)
    (e : red v π A W' P = red v π B W' Q) :
    red v π A W' (pm A A g P) = red v π B W' (pm B B g Q) := by
  have kA := (EllipticTateModule.L.red K K' Γ v π A W' hA).2.2.1
  have kB := (EllipticTateModule.L.red K K' Γ v π B W' hB).2.2.1
  by_cases h0 : red v π A W' P = 0
  · have hP0 : P = 0 := tor_zero hA.int hn hP ((kA P).1 h0)
    have hQ0 : Q = 0 := tor_zero hB.int hn hQ ((kB Q).1 (e ▸ h0))
    subst hP0; subst hQ0
    exact e
  · have h0' : red v π B W' Q ≠ 0 := e ▸ h0
    have nA := not_E1 hA h0
    have nB := not_E1 hB h0'
    rcases P with _ | ⟨x, y, hn₁⟩
    · exact absurd (Or.inl rfl) nA
    rcases Q with _ | ⟨x', y', hn₂⟩
    · exact absurd (Or.inl rfl) nB
    have hx : v x ≤ 1 := not_lt.1 fun c => nA (Or.inr c)
    have hx' : v x' ≤ 1 := not_lt.1 fun c => nB (Or.inr c)
    obtain ⟨hy, s₁, e₁⟩ := red_some hA hn₁ hx
    obtain ⟨hy', s₂, e₂⟩ := red_some hB hn₂ hx'
    rw [e₁, e₂] at e
    have ex : π x = π x' := by injection e
    have ey : π y = π y' := by injection e
    have m₁ : A.toAffine.Nonsingular (g x) (g y) := by
      have := (WeierstrassCurve.Affine.map_nonsingular (W := A.toAffine) (f := g) (hf := hg) (x := x) (y := y)).2 hn₁
      have e₀ : A.toAffine.map g = A.toAffine := hAg
      rwa [e₀] at this
    have m₂ : B.toAffine.Nonsingular (g x') (g y') := by
      have := (WeierstrassCurve.Affine.map_nonsingular (W := B.toAffine) (f := g) (hf := hg) (x := x') (y := y')).2 hn₂
      have e₀ : B.toAffine.map g = B.toAffine := hBg
      rwa [e₀] at this
    have p₁ : pm A A g (.some x y hn₁) = .some (g x) (g y) m₁ := dif_pos m₁
    have p₂ : pm B B g (.some x' y' hn₂) = .some (g x') (g y') m₂ := dif_pos m₂
    rw [p₁, p₂]
    obtain ⟨-, t₁, f₁⟩ := red_some hA m₁ (by rwa [hv])
    obtain ⟨-, t₂, f₂⟩ := red_some hB m₂ (by rwa [hv])
    rw [f₁, f₂]
    have qx := (reduction_eq_iff_valuation_sub_lt_one₂ hA.rd hx hx').1 ex
    have qy := (reduction_eq_iff_valuation_sub_lt_one₂ hA.rd hy hy').1 ey
    refine some_congr ((reduction_eq_iff_valuation_sub_lt_one₂ hA.rd (by rwa [hv]) (by rwa [hv])).2 ?_)
      ((reduction_eq_iff_valuation_sub_lt_one₂ hA.rd (by rwa [hv]) (by rwa [hv])).2 ?_) _ _
    · rw [← map_sub, hv]; exact qx
    · rw [← map_sub, hv]; exact qy
end gen
end MoretBaillyTheory.EllipticPointReduction
end
end
