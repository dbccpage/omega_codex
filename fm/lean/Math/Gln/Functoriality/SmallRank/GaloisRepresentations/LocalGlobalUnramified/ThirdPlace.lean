import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.Untwisting
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystemTheorems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory
open UnitaryLift (cP)
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace LocalGlobalTorsion.T.UnramifiedGluing
variable {F : Fld} [NumberField F] [IsCMField F]

theorem same_of_eq (hc : PolarisedDeformation.CM (PolarisedDeformation.kp F) F) {w : TameTaylorWilesSystems.Pl F} {P P' : Ideal Zb} (o : TameTaylorWilesSystems.Ov w P) (o' : TameTaylorWilesSystems.Ov w P') :
    Same (PolarisedDeformation.kp F) P P' := by
  have := o.1; have := o'.1
  obtain ⟨g, hg, e⟩ := trans_primes F P P' (o.2.trans o'.2.symm)
  exact ⟨g, Gal_anti hc.le hg, e⟩

theorem same_place_of_conj (hc : PolarisedDeformation.CM (PolarisedDeformation.kp F) F) {w : TameTaylorWilesSystems.Pl F} {P P' : Ideal Zb} (o : TameTaylorWilesSystems.Ov w P)
    (o' : TameTaylorWilesSystems.Ov (cP (E := F) w) P') : Same (PolarisedDeformation.kp F) P P' := by
  obtain ⟨s, hs, hk⟩ := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.exists_s F
  rw [PolarisedDeformation.kb.maximalReal_eq_maximalReal F] at hs
  have := o.1; have := o'.1
  have o2 := TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_conjPlace_smul o hs hk
  have := o2.1
  obtain ⟨g, hg, e⟩ := trans_primes F (s • P) P' (by rw [o2.2, o'.2, UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply])
  exact ⟨g * s, mul_mem (Gal_anti hc.le hg) hs, by rw [mul_smul, e]⟩

theorem third {l : ℕ} (hc : PolarisedDeformation.CM (PolarisedDeformation.kp F) F) {P P' : Ideal Zb} (hP : P.IsMaximal) (hP' : P'.IsMaximal)
    (hl : (l : Zb) ∈ P) (hl' : (l : Zb) ∈ P') (hn : ¬ Same (PolarisedDeformation.kp F) P P') (w₀ : TameTaylorWilesSystems.Pl F) :
    ∃ w₁ ∈ UnitaryTraceFormula.ovP F l, w₁ ≠ w₀ ∧ w₁ ≠ cP (E := F) w₀ := by
  have := hP; have := hP'
  let w : TameTaylorWilesSystems.Pl F := PolarisedDeformation.pt F P hP |>.v
  let w' : TameTaylorWilesSystems.Pl F := PolarisedDeformation.pt F P' hP' |>.v
  have o : TameTaylorWilesSystems.Ov w P := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_iff_exists w P).2 ⟨hP, rfl⟩
  have o' : TameTaylorWilesSystems.Ov w' P' := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_iff_exists w' P').2 ⟨hP', rfl⟩
  have m : w ∈ UnitaryTraceFormula.ovP F l := by
    change (l : 𝓞 F) ∈ w.asIdeal
    rw [← o.2]; exact (nat_mem_under F P l).2 hl
  have m' : w' ∈ UnitaryTraceFormula.ovP F l := by
    change (l : 𝓞 F) ∈ w'.asIdeal
    rw [← o'.2]; exact (nat_mem_under F P' l).2 hl'
  have n1 : w' ≠ w := fun e => hn (same_of_eq hc o (e ▸ o'))
  have n2 : w' ≠ cP (E := F) w := fun e => hn (same_place_of_conj hc o (e ▸ o'))
  have cc : ∀ v : TameTaylorWilesSystems.Pl F, cP (E := F) (cP (E := F) v) = v := fun v => AutomorphyLiftingStatement.cPl_cPl v
  by_cases a : w₀ = w
  · exact ⟨w', m', a ▸ n1, a ▸ n2⟩
  by_cases b : w₀ = cP (E := F) w
  · exact ⟨w', m', by rw [b]; exact n2, by rw [b, cc]; exact n1⟩
  · exact ⟨w, m, fun e => a e.symm, fun e => b (by rw [e, cc])⟩
end LocalGlobalTorsion.T.UnramifiedGluing
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T
open GaloisCharacterChoice

namespace CyclotomicUnitValue
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

lemma unit_of (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) (t : A.Rˣ) {o : OE E} (ho : (t : A.R) = algebraMap _ _ o) :
    ∃ b : (OE E)ˣ, t = Units.map (algebraMap (OE E) A.R).toMonoidHom b := by
  obtain ⟨-, -, -, -, i, -, mm⟩ := LocalLiftingRing.oEx l E fd
  have ou : IsUnit o := by
    by_contra h
    have m1 := A.lam o ((mm o).1 ((mem_maximalIdeal _).2 h))
    rw [← ho] at m1
    exact (mem_maximalIdeal _).1 m1 (Units.isUnit _)
  obtain ⟨b, rfl⟩ := ou
  exact ⟨b, Units.ext ho⟩

lemma eps_val (g : G) : ((cyclotomicCharacterUnit E g : OE E) : Ql l) = eps l g := rfl
end CyclotomicUnitValue
open CyclotomicUnitValue

theorem localTwistCharacterCrystalline_holds : LocalTwistCharacterCrystalline := by
  intro l _ E' F _ _ A Θ P k fd fin hP hl hI hk hΘG hlc val hi
  have hF : FiniteDimensional ℚ F := inferInstance
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have hf := B.frob_loc hF hP hφ
  obtain ⟨o, ho⟩ := val φ hf
  obtain ⟨b, hb⟩ := unit_of fd A (Θ φ) ho
  obtain ⟨u, u1, u2, u3, u4⟩ := ex_unr fd hF hP hφ (b * cyclotomicCharacterUnit E' φ ^ k)
  let ψ' : G → (OE E')ˣ := fun g => (cyclotomicCharacterUnit E' g)⁻¹ ^ k * u g
  let χ : G → (Ol l)ˣ := fun g => Units.map (integersToAlgClosureIntegers E').toMonoidHom (ψ' g)
  have hχ : χ = fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-(k : ℤ)) * Units.map (integersToAlgClosureIntegers E').toMonoidHom (u g) := funext fun g => by
    simp only [χ, ψ', map_mul, map_pow, map_inv, integersToAlgClosureIntegers_cyclotomicCharacterUnit, zpow_neg, zpow_natCast, inv_pow]
  have cu : TensorProductLifting.IsCh (loc F P) fun g => Units.map (integersToAlgClosureIntegers E').toMonoidHom (u g) :=
    isCh_of_isHom_of_continuous (fun a ha c hc => by simp only [u1 a ha c hc, map_mul]) fun ε he => by
      obtain ⟨N, fN, hN⟩ := u4 ε he
      exact ⟨N, fN, hN⟩
  have cχ : TensorProductLifting.IsCh (loc F P) χ := by
    rw [hχ]
    exact WeilDeligneTheory.A.isWeilCharacter_mul (WeilDeligneTheory.A.isWeilCharacter_zpow WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter _) cu
  have rψ : IsRep (loc F P) (PolarisedDeformation.c1 χ) := TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => cχ
  have hiχ : ∀ g ∈ Ine P ⊓ Gal F, χ g = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-(k : ℤ)) := fun g hg => by
    rw [hχ]
    simp [u3 g hg]
  have hΘ : IsHom (loc F P) Θ := fun a ha c hc => hΘG a ha.2 c hc.2
  let Z : G → A.Rˣ := fun g => Units.map (algebraMap (OE E') A.R).toMonoidHom (ψ' g)
  have hψ' : IsHom (loc F P) ψ' := fun a ha c hc => by
    simp only [ψ', u1 a ha c hc, cyclotomicCharacterUnit_mul, mul_inv, mul_pow]
    exact mul_mul_mul_comm _ _ _ _
  have hZ : IsHom (loc F P) Z := fun a ha c hc => by simp only [Z, hψ' a ha c hc, map_mul]
  have Zφ : Z φ = Θ φ := by
    have : ψ' φ = b := by
      simp only [ψ', u2, inv_pow]
      rw [mul_comm b, inv_mul_cancel_left]
    simp only [Z, this, hb]
  have Zi : ∀ σ ∈ Ine P ⊓ Gal F, Z σ = Θ σ := fun σ hσ => by
    have e' : Θ σ * Units.map (algebraMap (OE E') A.R).toMonoidHom (cyclotomicCharacterUnit E' σ) ^ k = 1 := Units.ext (hi σ hσ)
    rw [eq_inv_of_mul_eq_one_left e']
    simp [Z, ψ', u3 σ hσ]
  have := fin
  obtain ⟨t, ht⟩ := nil_l (l := l) A
  obtain ⟨N₂, f₂, h₂⟩ := B.near' rψ (ε := ‖(l : Ql l)‖ ^ t) (pow_pos (norm_pos_iff.2 B.p_ne) t)
  obtain ⟨N₁, f₁, h₁⟩ := hlc
  refine ⟨ψ', PolarisedDeformation.c1 χ, rψ, fun g => gen_c1 χ g, box_of hF hP hl cχ hk hiχ, fun g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨a, σ, v, s1, s2, s3, rfl⟩ := (LocalLiftingRing.unr F P φ hF hP hφ).1 (N₁ ⊔ N₂) (fd_sup f₁ f₂) g hg
    have Θv : Θ v = 1 := by
      have := h₁ 1 (one_mem _) v s2.2 (Gal_sup_le_left s3)
      rwa [one_mul, hΘ.one] at this
    have Zv : Z v = 1 := by
      have n := h₂ v s2 (Gal_sup_le_right s3) 0 0
      rw [Matrix.sub_apply, gen_c1] at n
      have z := alg_zero (E := E') ht ((ψ' v : OE E') - 1) (by simpa [χ, integersToAlgClosureIntegers] using n)
      rw [map_sub, map_one, sub_eq_zero] at z
      exact Units.ext z
    have m1 := B.mem_loc_of_mem_inertia s1
    have m2 := pow_mem hf a
    have key : Θ (σ * φ ^ a * v) = Z (σ * φ ^ a * v) := by
      rw [hΘ _ (mul_mem m1 m2) _ s2, hΘ _ m1 _ m2, hΘ.pow hf, hZ _ (mul_mem m1 m2) _ s2, hZ _ m1 _ m2, hZ.pow hf,
        Θv, Zv, Zi σ s1, Zφ]
    exact congrArg Units.val key
  · have e : ψ' g * cyclotomicCharacterUnit E' g ^ k = 1 := by simp [ψ', u3 g hg]
    have e2 := congrArg (fun x : (OE E')ˣ => ((x : OE E') : Ql l)) e
    simpa [eps_val] using e2
end LocalGlobalTorsion.T
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.AdmissibleCharacterExistence

noncomputable section
namespace LocalGlobalTorsion.UnramifiedAdmissibleExistence
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

theorem res_of {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}
    (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) (w : Pl F) (h₁ : w ∉ D.B) (h₂ : cP (E := F) w ≠ w) (P : Ideal Zb) (φ : G)
    (o : TameTaylorWilesSystems.Ov w P) (f : IsFrob F P φ) : Rsd c.T (c.ev (D.t w)) (ρb φ⁻¹).val.trace := by
  rw [← hP.abr w h₁ h₂ P φ o f]
  exact hP.pc.res w h₁ h₂

theorem exists_admissibleChar_of_chebotarev {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {c : Pc D E'} {w₀ : Pl F} {X Z Av : Finset (Pl F)}
    {χ : ∀ w : Pl F, Fv w → (OE E')ˣ} (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X)
    (hth : ∃ (θ : RC F (OE E')) (R : Finset (Pl F)) (q : Pl F), (∀ w ∈ Z, ∀ y, y ≠ 0 → θ.loc w y = χ w y) ∧
      (∀ w ∈ R, w ∈ Av → w ∈ Z ∨ cP (E := F) w ∈ Z) ∧ q ∈ R ∧ q ∉ Av ∧ ¬ θ.Unr q ∧ θ.Unr (cP (E := F) q) ∧
      Base c X θ R ∧ Tw ρb X θ R)
    (hgen : ∀ (θ : RC F (OE E')) (R : Finset (Pl F)), UnramifiedPieceHypotheses ι ρb ab c w₀ X → Base c X θ R → Tw ρb X θ R → AdmissibleGenericity c X θ R)
    (hnoc : ∀ (θ : RC F (OE E')) (R : Finset (Pl F)), UnramifiedPieceHypotheses ι ρb ab c w₀ X → Base c X θ R → NoncongruenceProperty c X θ R) :
    ∃ (θ : RC F (OE E')) (R : Finset (Pl F)) (q : Pl F), (∀ w ∈ Z, ∀ y, y ≠ 0 → θ.loc w y = χ w y) ∧
      (∀ w ∈ R, w ∈ Av → w ∈ Z ∨ cP (E := F) w ∈ Z) ∧ q ∈ R ∧ q ∉ Av ∧ ¬ θ.Unr q ∧ θ.Unr (cP (E := F) q) ∧
      Adm c X θ R ∧ Adm c X θ.sq R := by
  obtain ⟨θ, R, q, h1, h2, h3, h4, h5, h6, hb, htw⟩ := hth
  exact ⟨θ, R, q, h1, h2, h3, h4, h5, h6, adm_mk hb (hgen θ R hP hb htw) (hnoc θ R hP hb),
    adm_mk (base_sq hb) (hgen _ R hP (base_sq hb) (tw_sq htw)) (hnoc _ R hP (base_sq hb))⟩

def ThetaExU : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (ab : Pl F → kl l) (c : Pc D E') (w₀ : Pl F) (X Z Av : Finset (Pl F)) (χ : ∀ w : Pl F, Fv w → (OE E')ˣ),
  UnramifiedPieceHypotheses ι ρb ab c w₀ X → Disjoint Z X → (∀ w ∈ Z, w ∉ UnitaryTraceFormula.ovP F l) → (∀ w ∈ Z, cP (E := F) w ≠ w) →
  (∀ w ∈ Z, ∃ n : ℕ, n.Prime ∧ n ≠ 2 ∧ n ≠ l ∧ (∀ y, χ w y ^ n = 1) ∧ (∀ y z, y ≠ 0 → z ≠ 0 → χ w (y * z) = χ w y * χ w z) ∧
    ∀ y, Valued.v (y - 1) < 1 → χ w y = 1) →
  ∃ (θ : RC F (OE E')) (R : Finset (Pl F)) (q : Pl F), (∀ w ∈ Z, ∀ y, y ≠ 0 → θ.loc w y = χ w y) ∧
    (∀ w ∈ R, w ∈ Av → w ∈ Z ∨ cP (E := F) w ∈ Z) ∧ q ∈ R ∧ q ∉ Av ∧ ¬ θ.Unr q ∧ θ.Unr (cP (E := F) q) ∧
    Base c X θ R ∧ Tw ρb X θ R
def GenExU : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (ab : Pl F → kl l) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (θ : RC F (OE E')) (R : Finset (Pl F)),
  UnramifiedPieceHypotheses ι ρb ab c w₀ X → Base c X θ R → Tw ρb X θ R → AdmissibleGenericity c X θ R
def NocExU : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (ab : Pl F → kl l) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (θ : RC F (OE E')) (R : Finset (Pl F)),
  UnramifiedPieceHypotheses ι ρb ab c w₀ X → Base c X θ R → NoncongruenceProperty c X θ R

theorem admExU_of (h1 : ThetaExU) (h2 : GenExU) (h3 : NocExU) : T.AdmExU := by
  intro l _ ι E E' F _ _ D ρb ab c w₀ X Z Av χ hP hZX hZl hZc hχ
  exact exists_admissibleChar_of_chebotarev hP (h1 l ι E E' F D ρb ab c w₀ X Z Av χ hP hZX hZl hZc hχ)
    (fun θ R hP hb ht => h2 l ι E E' F D ρb ab c w₀ X θ R hP hb ht) (fun θ R hP hb => h3 l ι E E' F D ρb ab c w₀ X θ R hP hb)

end LocalGlobalTorsion.UnramifiedAdmissibleExistence
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedFrobeniusForm
open LocalGlobalTorsion.T.TwistedTraceFamily
def FrobeniusCharacterValues : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (ab : Pl F → kl l) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (θ : RC F (OE E'))
  (Θ : G → c.T.Rˣ) (s : G) (e : G → c.T.Rˣ) (w : Pl F) (P : Ideal Zb) (φ : G), UnramifiedPieceHypotheses ι ρb ab c w₀ X →
  IsArtinGaloisCharacter F Θ (c.eta θ) → s ∈ Gal (PolarisedDeformation.kp F) → s ∉ Gal F → IsHom (Gal F) e → IsInvSqCyclotomic E' e → w ∉ D.B ∪ X →
  cP (E := F) w ≠ w → θ.Unr w → θ.Unr (cP (E := F) w) → TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
  algebraMap (OE E') c.T.R (PolarisedDeformation.integralCyclotomicChar E' φ⁻¹) * (qw w : c.T.R) = 1 ∧ Θ φ⁻¹ = c.eta θ w (D.ϖ w) ∧
  (cjT s Θ e φ⁻¹ : c.T.R) = (qw w : c.T.R) ^ 2 * (((c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)))⁻¹ : c.T.Rˣ) : c.T.R)
def InertV : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (ab : Pl F → kl l) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (θ : RC F (OE E'))
  (Θ : G → c.T.Rˣ) (s : G) (e : G → c.T.Rˣ) (v : Pl F) (P : Ideal Zb) (n : G), UnramifiedPieceHypotheses ι ρb ab c w₀ X →
  IsArtinGaloisCharacter F Θ (c.eta θ) → s ∈ Gal (PolarisedDeformation.kp F) → s ∉ Gal F → IsHom (Gal F) e → IsInvSqCyclotomic E' e → v ∉ X →
  v ∉ UnitaryTraceFormula.ovP F l → cP (E := F) v ∉ UnitaryTraceFormula.ovP F l → cP (E := F) v ≠ v → TameTaylorWilesSystems.Ov v P → n ∈ Ine P ⊓ Gal F →
  Valued.v (TameTaylorWilesSystems.rc v P n) = 1 ∧ (Θ n : c.T.R) = algebraMap (OE E') c.T.R (θ.loc v (TameTaylorWilesSystems.rc v P n) : OE E') ∧ e n = 1 ∧
  (θ.Unr (cP (E := F) v) → cjT s Θ e n = 1)
def TraceInertiaInvariance₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (ab : Pl F → kl l) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (θ : RC F (OE E'))
  (R : Finset (Pl F)) (Θ : G → c.T.Rˣ) (J : Type) (r : J → Rep 4 (Ol l)) (σ : J → D.S →+* Ol l) (t : G → c.T.R)
  (v : Pl F) (P : Ideal Zb) (n g : G), UnramifiedPieceHypotheses ι ρb ab c w₀ X → GaloisFamily ι c w₀ X θ R Θ r σ t → v ∉ D.Y ∪ X ∪ R →
  v ∉ UnitaryTraceFormula.ovP F l → cP (E := F) v ∉ UnitaryTraceFormula.ovP F l → TameTaylorWilesSystems.Ov v P → n ∈ Ine P ⊓ Gal F → g ∈ Gal F → t (g * n) = t g
end LocalGlobalTorsion.T.UnramifiedFrobeniusForm
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open scoped Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedUntwistWeights
variable {l : ℕ} [Fact l.Prime]

theorem wt_nu {F : Fld} {P : Ideal Zb} {c : ℕ} (fd : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    {χ : G → (Ol l)ˣ} (hc : TensorProductLifting.IsCh (loc F P) χ)
    (hi : ∀ g ∈ Ine P ⊓ Gal F, χ g = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-(c : ℤ))) :
    PadicHodge.cris 1 l F P (WeilDeligneTheory.r1 χ) ∧ PadicHodge.deRhamWithHodgeTateWeights 1 l F P (WeilDeligneTheory.r1 χ) fun _ => {(c : ℤ)} := by
  obtain ⟨c', d⟩ := AutomorphicRepresentationsGL.LB.cyclotomicPowRep_crystalline_deRham PadicHodge.padicHodgeFacts_holds fd (-(c : ℤ)) hP hl
  have t : LocalLiftingRing.At l F P := ⟨fd, hP, hl⟩
  have := PadicHodge.laws'.ine 1 l F P (fun _ => χ) (fun _ g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-(c : ℤ))) t (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => hc)
    (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => WeilDeligneTheory.A.isWeilCharacter_zpow WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter _) (fun _ g hg => hi g hg) c'
  have h2 := this.2 _ d
  simp only [neg_neg] at h2
  exact ⟨this.1, h2⟩

theorem untwist_consecutive_weights {k : Fld} {P : Ideal Zb} {c : ℕ} (hat : LocalLiftingRing.At l k P) {ν : G → (Ol l)ˣ} {s s' : Rep 2 (Ol l)}
    (cν : PadicHodge.cris 1 l k P (WeilDeligneTheory.r1 ν)) (dν : PadicHodge.deRhamWithHodgeTateWeights 1 l k P (WeilDeligneTheory.r1 ν) fun _ => {(c : ℤ)})
    (e' : ∀ g ∈ AutomorphyLiftingStatement.loc k P, (s' g).val = (ν g : Ol l) • (s g).val) (c' : PadicHodge.cris 2 l k P s')
    (d' : PadicHodge.deRhamWithHodgeTateWeights 2 l k P s' fun _ => {(c : ℤ), (c : ℤ) + 1}) :
    TameTaylorWilesSystems.Box 2 1 k P s ∧ PadicHodge.deRhamWithHodgeTateWeights 2 l k P s fun _ => {0, 1} := by
  obtain ⟨ci, di⟩ := CrystallineUntwisting.crystalline_deRham_inv_character hat cν dν
  have e'' : ∀ g ∈ AutomorphyLiftingStatement.loc k P, (s g).val = (((ν g)⁻¹ : (Ol l)ˣ) : Ol l) • (s' g).val := fun g hg => by
    rw [e' g hg, smul_smul, Units.inv_mul, one_smul]
  obtain ⟨cs, d⟩ := CrystallineUntwisting.crystalline_deRham_twist hat ci c' e'' d' di
  have z : ((({(c : ℤ), (c : ℤ) + 1} : Multiset ℤ).bind fun x =>
      (({(c : ℤ)} : Multiset ℤ).map fun a => -a).map (x + ·))) = {0, 1} := by
    simp [Multiset.insert_eq_cons]
  have D : PadicHodge.deRhamWithHodgeTateWeights 2 l k P s fun _ => {0, 1} := by
    simp only [z] at d
    exact d
  exact ⟨⟨cs, _, D, fun j _ a ha => by
    have : a = 0 ∨ a = 1 := by simpa using ha
    rcases this with rfl | rfl <;> simp⟩, D⟩

theorem body {l : ℕ} [Fact l.Prime] {E : Cf l} {k : Fld} {T : CompleteNoetherianLocalAlgebra E} {P : Ideal Zb}
    {ρb ρb' : Rep 2 (kl l)} {ρ : Rep 2 T.R} {ψ : G → (OE E)ˣ} {ψ₁ : Rep 1 (Ol l)} {c : ℕ} (hS : Std k T) (hat : At l k P)
    (hψ₁ : IsRep (loc k P) ψ₁) (hψ : ∀ g, (gen ψ₁ g).val 0 0 = ((ψ g : OE E) : Ql l))
    (hi : ∀ g ∈ Ine P ⊓ Gal k, ((ψ g : OE E) : Ql l) * eps l g ^ c = 1)
    (hρb : ∀ g, (ρb' g).val = rs E (ψ g) • (ρb g).val)
    (hc : Cov (loc k P) ρb' (fun s => TameTaylorWilesSystems.Box 2 3 k P s ∧ PadicHodge.D.dR 2 l k P s fun _ => {(c : ℤ), (c : ℤ) + 1}) T
      (twistAux₂ (fun g => Units.map (algebraMap (OE E) T.R).toMonoidHom (ψ g)) ρ)) :
    Cov (loc k P) ρb (fun s => TameTaylorWilesSystems.Box 2 1 k P s ∧ PadicHodge.D.dR 2 l k P s fun _ => {0, 1}) T ρ := by
  obtain ⟨Cc, f, σ', sf, fin, L, pf, rd, pts⟩ := hc
  let ν : G → (Ol l)ˣ := fun g => Units.map (coefficientRingInclusion₂ E).toMonoidHom (ψ g)
  have e1 : ψ₁ = WeilDeligneTheory.r1 ν := by
    funext g
    apply Units.ext
    ext i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    refine (hψ g).trans ?_
    simp only [TensorProductLifting.dg, Matrix.diagonal_apply_eq]
    rfl
  subst e1
  have ch := WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 hψ₁
  have hψh : IsHom (loc k P) ψ := fun x hx y hy => by
    apply Units.ext
    apply Subtype.ext
    exact congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (ch.1 x hx y hy)
  have ha : IsHom (loc k P) fun g => (ψ g)⁻¹ := fun x hx y hy => by
    simp only [hψh x hx y hy, mul_inv]
  have hcc : ContinuousOn (fun g => ((((ψ g)⁻¹ : (OE E)ˣ) : OE E) : Ql l)) (loc k P) := (WeilDeligneTheory.A.isWeilCharacter_inv ch).2
  have lσ := CrystallineUntwisting.lift_tw Cc (fun g => (ψ g)⁻¹) ha hcc (ρb := ρb) L (fun g _ => by
    rw [hρb g, smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul])
  have hν : ∀ g ∈ Ine P ⊓ Gal k, ν g = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-(c : ℤ)) := fun g hg => by
    have h1 : ν g * WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ c = 1 := Units.ext (Subtype.ext (by
      have := hi g hg
      rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter] at this
      simp only [ν, coefficientRingInclusion₂, Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe,
        Units.val_one, Subring.coe_one]
      exact this))
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left h1
  obtain ⟨cν, dν⟩ := wt_nu hat.1 hat.2.1 hat.2.2 ch hν
  refine ⟨Cc, f, _, sf, fin, lσ, fun g hg => ?_, rd, fun y s hp => ?_⟩
  · apply Units.ext
    ext i j
    have t' : f ((σ' g).val i j) = algebraMap _ T.R (ψ g : OE E) * (ρ g).val i j :=
      congrArg (fun M : GL (Fin 2) T.R => M.val i j) (pf g hg)
    show f (algebraMap _ _ (((ψ g)⁻¹ : (OE E)ˣ) : OE E) * (σ' g).val i j) = (ρ g).val i j
    rw [map_mul, AlgHom.commutes, t', ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · have hp' : IsPt (loc k P) σ' (y : Cc.R →+* Ql l) (twistAux₂ ν s) := fun g hg => by
      apply Units.ext
      ext i j
      have t' : y (algebraMap _ _ (((ψ g)⁻¹ : (OE E)ˣ) : OE E) * (σ' g).val i j) = (((s g).val i j : Ol l) : Ql l) :=
        congrArg (fun M : GL (Fin 2) (Ql l) => M.val i j) (hp g hg)
      rw [map_mul, AlgHom.commutes] at t'
      have u : ((ψ g : OE E) : Ql l) * algebraMap (OE E) (Ql l) (((ψ g)⁻¹ : (OE E)ˣ) : OE E) = 1 :=
        congrArg Subtype.val (Units.mul_inv (ψ g))
      show y ((σ' g).val i j) = ((ψ g : OE E) : Ql l) * (((s g).val i j : Ol l) : Ql l)
      rw [← t', ← mul_assoc, u, one_mul]
    obtain ⟨bx, dx⟩ := pts y _ hp'
    exact untwist_consecutive_weights hat cν dν (s' := twistAux₂ ν s) (fun g _ => rfl) bx.1 dx
end LocalGlobalTorsion.T.UnramifiedUntwistWeights
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace LocalGlobalTorsion.T

theorem fontaineLaffailleUntwistCover_holds : FontaineLaffailleUntwistCover := by
  intro l _ E k T P ρb ρb' ρ ψ ψ₁ c hS hat hψ₁ hψ hb hi hρ hρb hc
  exact UnramifiedUntwistWeights.body hS hat hψ₁ hψ hi hρb hc
end LocalGlobalTorsion.T
end
end
