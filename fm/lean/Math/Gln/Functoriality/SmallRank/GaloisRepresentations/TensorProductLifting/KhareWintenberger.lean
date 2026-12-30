import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ResidualData
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.DecompositionGroupRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.FromGaloisCohomology
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.PatchingBaseChanges
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ChoiceOfPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Transfer
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KummerCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.HodgeTateWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.HarrisTrick
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.RegularTensorWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Induction
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.Completion
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.TypeDimension
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.LocalLifts
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)
open Matrix.GeneralLinearGroup (map)

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l n : ℕ} [Fact l.Prime]

section
variable {c e' k₁ i₁ : ℕ} {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin c → G} {ι : Ql l ≃+* ℂ} {wt : Fin c → ℤ} {D : Set (Ideal Zb)} {θW : G → (Ol l)ˣ}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {A : Cusp L (Fin n)}

namespace Kx
variable (x : Kx l n c e' k₁ i₁ K L M Mt L₂ σ ι wt D θW W χ π r A)
include x

theorem exists_integral_monomial_model {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) (eW : ∀ g ∈ Gal L, ∀ i j, (gen W g).val i j ∈ E) :
    ∃ WO : Rep c (OE E), IsLift E (Gal L) (red W) (maximalIdeal (OE E)) WO ∧ (∀ g ∈ Gal L, map (coefficientRingInclusion₂ E) (WO g) = W g) ∧
      (∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
        integralCyclotomicChar E g ^ (2 * e') * (WO (s * g * s⁻¹)).val.trace = (WO g⁻¹).val.trace) ∧
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal L, WO g = 1) ∧
      ∀ h ∈ Gal Mt, ∃ a : Fin c → (OE E)ˣ, (WO h).val = Matrix.diagonal fun j => (a j : OE E) := by
  obtain ⟨WO, lW, en⟩ := exists_lift_of_entries_mem fE (H := Gal L) (W := W) (ρb := red W) ⟨x.fil.rep, fun _ _ => rfl⟩ eW
  have toW : ∀ g ∈ Gal L, map (coefficientRingInclusion₂ E) (WO g) = W g := fun g hg =>
    Units.ext (Matrix.ext fun i j => Subtype.ext (en g hg i j))
  have cv : ∀ y ∈ Gal L, (((WO y).val.trace : OE E) : Ql l) = (gen W y).val.trace := fun y hy => by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [show (((∑ i, (WO y).val i i : OE E)) : Ql l) = ∑ i, (((WO y).val i i : OE E) : Ql l) from map_sum (OE E).subtype _ _]
    exact Finset.sum_congr rfl fun i _ => en y hy i i
  have inj : ∀ {a b : GL (Fin c) (OE E)}, map (coefficientRingInclusion₂ E) a = map (coefficientRingInclusion₂ E) b → a = b := fun {a b} h => by
    apply Units.ext
    ext i j
    have := congrArg (fun u : GL (Fin c) (Ol l) => u.val i j) h
    exact congrArg (fun z : Ol l => (z : Ql l)) this
  have off : ∀ h ∈ Gal Mt, ∀ i j, i ≠ j → (WO h).val i j = 0 := fun h hh i j hij => by
    apply Subtype.ext
    rw [en h (x.leM hh) i j]
    have := x.W_diag hh hij
    simp [gen, this]
  have dg : ∀ h ∈ Gal Mt, (WO h).val = Matrix.diagonal fun j => (WO h).val j j := fun h hh => by
    ext i j
    by_cases z : i = j
    · subst z; simp
    · simp [Matrix.diagonal_apply, z, off h hh i j z]
  have w1 : WO 1 = 1 := by
    have := lW.hom 1 (one_mem _) 1 (one_mem _)
    simpa using this
  have mulj : ∀ h ∈ Gal Mt, ∀ j, (WO h).val j j * (WO h⁻¹).val j j = 1 := fun h hh j => by
    have e := lW.hom h (x.leM hh) _ (x.leM (inv_mem hh))
    rw [mul_inv_cancel, w1] at e
    have e2 := congrArg (fun u : GL (Fin c) (OE E) => u.val j j) e
    simp only [Units.val_one, Matrix.one_apply_eq, Units.val_mul] at e2
    rw [dg h hh, dg _ (inv_mem hh), Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at e2
    exact e2.symm
  refine ⟨WO, lW, toW, fun s hs hn g hg => ?_, fun P hP d hl g hg => ?_, fun h hh => ?_⟩
  · have h1 := x.fil.pol s hs hn g hg
    have hsg := mh1.conj_mem_gal_of_cm_kp x.fL.1 hs hg
    apply Subtype.ext
    rw [show (((integralCyclotomicChar E g ^ (2 * e') * (WO (s * g * s⁻¹)).val.trace : OE E)) : Ql l) = eps l g ^ (2 * e') * (((WO (s * g * s⁻¹)).val.trace : OE E) : Ql l) from rfl,
      cv _ hsg, cv _ (inv_mem hg)]
    exact h1
  · apply inj
    rw [toW g hg.2, map_one]
    have := (x.fil.out P hP d).2.2 hl g hg
    rw [this]
  · refine ⟨fun j => ⟨(WO h).val j j, (WO h⁻¹).val j j, mulj h hh j, ?_⟩, dg h hh⟩
    have := mulj _ (inv_mem hh) j
    simpa using this

theorem app (hK0 : KhareWintenbergerGaloisForm) (hKW : TameTaylorWilesSystems.T.KhareWintenbergerFiniteInertiaFamily) (hS : PolarisedDeformation.K.Sim) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hDE : PerfectRingCohomology.T.DimEq) (hGt : PolarisedDeformation.K.InertialTypeCompatibility)
    (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll)
    (hFL : ∀ (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R)
      (Z : Set (Pt R)), At l k P → Dec P ≤ Gal k → FiniteDimensional ℚ_[l] E →
      IsUniv E (loc k P) ρb R ρ →
      Z = {y : Pt R | ∃ σ, IsPt (loc k P) ρ (y : R.R →+* Ql l) σ ∧ TameTaylorWilesSystems.Box n (c * (n - 1)) k P σ} →
      Z.Nonempty → IsGeometricallyIrreducibleSet R Z ∧ ∃ μ : Fin n → ℕ, (∀ i, μ i ≤ c * (n - 1)) ∧ ∀ σ ∈ Lifts (loc k P) ρb,
        TameTaylorWilesSystems.Box n (c * (n - 1)) k P σ → PadicHodge.D.dR n l k P σ fun _ => Finset.univ.val.map fun i => (μ i : ℤ))
    {w : Ideal Zb} {T T₁ : Finset (Ideal Zb)} {ρw : Rep n (Ol l)} {Y : TameTypeData l (n * c)} {E₀ : Cf l} (mw : w.IsMaximal)
    (lw : (l : Zb) ∉ w) (wD : w ∉ D) (Dw : Dec w ≤ Gal K) (rT : GreenbergWilesCohomology.Reps (kp K) T) (wT : w ∈ T) (tS : ∀ P ∈ T, P ∈ Sw l K D w)
    (cT : ∀ P ∈ Sw l K D w, ∃ Q ∈ T, ∃ g ∈ Gal (kp K), P = g • Q) (ir : Irr (Gal K ⊓ Gal (cyc l)) (red r))
    (Dl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K)
    (cr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K P r ∧ PadicHodge.D.dR n l K P r (hodgeTateArithProgression l n c))
    (hw : ρw ∈ Lifts (loc K w) (red r)) (iw : ∀ g ∈ Ine w ⊓ Gal K, ρw g ^ l = 1) (cy : ∃ g ∈ Gal K, g ∉ Gal (cyc l))
    (ok : Y.Ok L D (red (tn r W))) (eU : Y.U L = Zs K w)
    (hSg : ∀ P, (P ∈ T₁ ∨ P ∈ Y.T) → ∃ Q ∈ T, ∃ s ∈ Gal K, P = s • Q ∧ ∀ τy, IsRep (loc K Q) τy → SatisfiesLocalLiftConditions l K D w c r ρw Q τy →
      ∀ X, Y.S L false P (tn (cj X (cs s τy)) W))
    (mP : ∀ P, (P ∈ T₁ ∨ P ∈ Y.T) → P.IsMaximal) (f₀ : FiniteDimensional ℚ_[l] E₀)
    (hI : ∀ E, E₀ ≤ E → FiniteDimensional ℚ_[l] E → ∀ (A : CompleteNoetherianLocalAlgebra E) (R : Rep (n * c) A.R),
      IsLift E (Gal L) (red (tn r W)) (maximalIdeal A.R) R → Pol (kp L) L (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) R →
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ D ∪ Y.U L → (l : Zb) ∉ P → Unram L P R) →
      (∀ P, (P ∈ T₁ ∨ P ∈ Y.T) → Lim (loc L P) (red (tn r W)) A R (Y.S L false P)) →
      ∀ g ∈ Gal L, ∀ i, IsIntegral (OE E) ((R g).val.charpoly.coeff i)) :
    ∃ ρ, GPt (kp K) K T (red r) (Fin.elim0 : Fin 0 → Ideal Zb) ρ ∧
      ∀ Q ∈ T, ∃ γ : GL (Fin n) (Ol l), SatisfiesLocalLiftConditions l K D w c r ρw Q (cj γ ρ) := by
  have fK := x.fK
  have fL := x.fL
  have kL := x.kL
  obtain ⟨E, le, fE, eR, eW, eP, lar⟩ := x.exists_large_coeffField_entries_mem (T := T) f₀ mw hw.1
  obtain ⟨rO, lrO, enR⟩ := exists_lift_of_entries_mem fE (H := Gal K) (W := r) (ρb := red r) ⟨x.att.1, fun _ _ => rfl⟩ eR
  have toR : ∀ g ∈ Gal K, map (coefficientRingInclusion₂ E) (rO g) = r g := fun g hg =>
    Units.ext (Matrix.ext fun i j => Subtype.ext (enR g hg i j))
  have rsR : ∀ g ∈ Gal K, map (rs E) (rO g) = red r g := fun g hg => by
    simp only [red]
    rw [← toR g hg]
    apply Units.ext
    ext i j
    rfl
  have ent : ∀ g ∈ Gal K, ∀ i j, (red r g).val i j ∈ (rs E).range := fun g hg i j => by
    rw [← rsR g hg]
    exact ⟨_, rfl⟩
  obtain ⟨WO, lWO, toW, pW, uW, dW⟩ := x.exists_integral_monomial_model fE eW
  have res := x.res hG hLo fE rT wT tS cT Dw ir ent
  have lq : ∀ Q : T, _ := fun Q : T => x.locQ hKW hS hBR hDE hGt hLo hFL fE mw lw wD (tS Q.1 Q.2)
    (th2.over_mono res.ovr loc_le) (lar Q.1 Q.2) Dl (fun g hg e => (rT.2 w wT Q.1 Q.2 ⟨g, hg, e⟩).symm) cr
    (fun g hg => sum_mem fun i _ => eR g hg i i) hw iw
    (fun g hg => sum_mem fun i _ => eP g (th3.mem_loc_of_mem_inertia₂ hg) i i)
  choose Rv ρv Z e hU G1 G2 He Hg using lq
  have sum := sum_ge (K := K) e He (degGe fK.1.fd fun P hP hl => cT P (.inr (.inr ⟨hP, hl⟩)))
  have eRed : red (tn r W) = tn (red r) (red W) := funext fun g => mt1.red_tensor r W g
  have hI' := hI E le fE
  rw [eRed] at hI'
  have hb : n - 1 + 2 * e' = n * c - 1 := by
    have := x.hE
    obtain ⟨t, ht⟩ := x.on
    obtain ⟨t', ht'⟩ := x.on.mul x.odd_auxiliary_degree
    omega
  have fin := fin_core (D' := D ∪ Y.U L) (Ps := fun P => P ∈ T₁ ∨ P ∈ Y.T) (S := fun P => Y.S L false P) (Mt := Mt)
    Rv ρv Z hU hI' fK fL kL lWO pW hb (fun P hP d hl => uW P hP (fun z => d (.inl z)) hl)
    (fun P hP d hl Q hQ hs => by
      obtain ⟨g, hg, rfl⟩ := hs
      rcases tS Q hQ with h | ⟨g', hg', rfl⟩ | h
      · exact d (.inl (x.dv.inv _ h g hg))
      · refine d (.inr ?_)
        rw [eU]
        exact ⟨g * g', mul_mem hg hg', by rw [mul_smul]⟩
      · exact hl (mh1.nat_mem_smul.2 h.2))
    (fun P hP' => by
      obtain ⟨Q, hQ, s, hs, eP', hg⟩ := hSg P hP'
      refine ⟨⟨Q, hQ⟩, s, rO s, hs, rsR s hs, eP' ▸ x.conj_loc hs, fun y hy σ' p => ?_⟩
      have yv : y ∈ V _ (van _ (Z ⟨Q, hQ⟩)) := fun t ht => ca1.mem_van.1 ht y hy
      obtain ⟨τy, pτ⟩ := ((BreuilKisin.deformationRing_hypotheses_holds.a.ptInt l E _ y fE).2.2 n _ _ _ (hU ⟨Q, hQ⟩).1).1
      have pe := pt_eq (H := loc L P) (H₀ := loc K Q) (eP' ▸ x.conj_loc hs) (fun g hg => toW g hg.2) p pτ
      exact S_eq ok fL.1.fd (mP P hP') pe (hg τy (((BreuilKisin.deformationRing_hypotheses_holds.a.ptInt l E _ y fE).2.2 n _ _ _ (hU ⟨Q, hQ⟩).1).2 τy pτ).1
        (Hg ⟨Q, hQ⟩ y yv τy pτ) _))
    dW (ke.fieldTower_isUnramifiedCMField_and_le (hu.harrisFields_fieldTower x.har) fL).1.1.fd x.leM x.c0 x.att.1.1.red
  obtain ⟨ρ, gp, lc⟩ := hK0 l n E (kp K) K T (red r) Rv ρv Z e res x.l2 cy hU (fun P => ⟨G1 P, G2 P⟩) sum fin
  refine ⟨ρ, gp, fun Q hQ => ?_⟩
  obtain ⟨γ, y, hy, hp⟩ := lc ⟨Q, hQ⟩
  exact ⟨γ, Hg ⟨Q, hQ⟩ y hy _ hp⟩
end Kx
end

end mk1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)
open Matrix.GeneralLinearGroup (map)

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l n : ℕ} [Fact l.Prime]

lemma frob_not {K : Fld} {w : Ideal Zb} {φ : G} (mw : w.IsMaximal) (lw : (l : Zb) ∉ w) (fr : IsFrob K w φ)
    (hq : ¬ GaloisComparison.qq K w ≡ 1 [MOD l]) : φ ∉ Gal (cyc l) := fun h => by
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under w
  have : NeZero (l : Qb) := ⟨by exact_mod_cast (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l Qb)
    (Polynomial.degree_cyclotomic_pos l Qb (Fact.out : l.Prime).pos).ne.symm
  have hz' : IsPrimitiveRoot z l := (Polynomial.isRoot_cyclotomic_iff).1 hz
  have h1 : φ z = z ^ GaloisComparison.qq K w :=
    LocalLiftingRing.B.pow_fix mw hp hpP (LocalLiftingRing.B.cop_l lw hp hpP) hz'.pow_eq_one fr.2
  have h2 : φ z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h z
    (IntermediateField.subset_adjoin _ _ hz'.pow_eq_one)
  have hz0 : z ≠ 0 := hz'.ne_zero (Fact.out : l.Prime).ne_zero
  have hz1 : z ≠ 1 := fun e => by
    have := hz'.pow_eq_one_iff_dvd 1
    rw [pow_one] at this
    exact (Fact.out : l.Prime).one_lt.ne' (Nat.dvd_one.1 (this.1 e))
  have hq1 : 1 ≤ GaloisComparison.qq K w := by
    by_contra h0
    rw [Nat.lt_one_iff.1 (not_le.1 h0), pow_zero] at h1
    exact hz1 (h2.symm.trans h1)
  have h3 : z ^ (GaloisComparison.qq K w - 1) = 1 := by
    have e : z ^ (GaloisComparison.qq K w - 1) * z = 1 * z := by
      rw [← pow_succ, Nat.sub_add_cancel hq1, ← h1, h2, one_mul]
    exact mul_right_cancel₀ hz0 e
  exact hq ((Nat.modEq_iff_dvd' hq1).2 (hz'.dvd_of_pow_eq_one _ h3)).symm

theorem exists_local_lift_of_type {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} {w : Ideal Zb} {φ : G} {c : kl l} {θ : G → ℂˣ}
    (n0 : 0 < n) (mw : w.IsMaximal) (lw : (l : Zb) ∉ w) (Dw : Dec w ≤ Gal K) (fr : IsFrob K w φ)
    (ho : orderOf (GaloisComparison.qq K w : ZMod l) = n) (cp : (red r φ).val.charpoly = X ^ n - Polynomial.C c) (tm : Tm K w l θ)
    (rep : IsRep (loc K w) r) (uw : Unram K w (red r)) :
    ∃ ρw : Rep n (Ol l), ρw ∈ Lifts (loc K w) (red r) ∧ InT ι K w ρw (charPowerOrbit n (GaloisComparison.qq K w) θ) := by
  have lp : l.Prime := Fact.out
  obtain ⟨p, hp, hpw⟩ := CharactersWithLocalConditions.exists_prime_under w
  have IK : ∀ {g : G}, g ∈ Ine w → g ∈ Ine w ⊓ Gal K := fun h => ⟨h, Dw (Ideal.inertia_le_stabilizer w h)⟩
  haveI : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have e0 : GaloisComparison.qq K w = GaloisComparison.qq ⊥ w := mh1.residueCard_eq_of_split₂ bot_le mw fun g hg => Dw hg.1
  have qeq : GaloisComparison.qq K w = p := e0.trans (card_bot hp mw hpw)
  let pl : G → (Ql l)ˣ := pull ι θ
  have plv : ∀ g, ((pl g : (Ql l)ˣ) : Ql l) = ι.symm (θ g : ℂ) := fun _ => rfl
  let θ' : G → (Ql l)ˣ := fun g => if g ∈ Ine w then pl g else 1
  have θi : ∀ {g : G}, g ∈ Ine w → θ' g = pl g := fun h => if_pos h
  have tame : Tame w l θ' := by
    refine ⟨fun a ha b hb => ?_, fun g => ?_, ?_, ?_⟩
    · rw [θi (mul_mem ha hb), θi ha, θi hb]
      apply Units.ext
      simp only [plv, Units.val_mul, ← map_mul, tm.1 a (IK ha) b (IK hb)]
    · by_cases h : g ∈ Ine w
      · rw [θi h]
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, plv, ← map_pow, ← Units.val_pow_eq_pow_val, tm.2.2.1 g (IK h)]
        simp
      · have : θ' g = 1 := if_neg h
        rw [this, one_pow]
    · obtain ⟨g, hg, o⟩ := tm.2.2.2
      refine ⟨g, hg.1, fun z => ?_⟩
      rw [θi hg.1] at z
      have z' : (θ g : ℂ) = 1 := by
        have := congrArg Units.val z
        rw [plv] at this
        simpa using congrArg ι this
      have : θ g = 1 := Units.ext z'
      rw [this, orderOf_one] at o
      exact lp.one_lt.ne o
    · obtain ⟨N, fN, hN⟩ := tm.2.1
      refine ⟨N, fN, fun g hg => ?_⟩
      rw [θi hg.1]
      apply Units.ext
      rw [plv, hN g (IK hg.1) hg.2]
      simp
  have ho' : orderOf (p : ZMod l) = n := qeq ▸ ho
  have c0 : c ≠ 0 := fun z => by
    rw [z] at cp
    have h1 := Matrix.det_eq_sign_charpoly_coeff (red r φ).val
    rw [cp] at h1
    simp [coeff_X_pow, n0.ne] at h1
    exact (Matrix.GeneralLinearGroup.det (red r φ)).ne_zero (by simpa using h1)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq c n0
  have β0 : β ≠ 0 := fun z => by
    rw [z, zero_pow n0.ne'] at hβ
    exact c0 hβ.symm
  have p0 : (p : ZMod l) ≠ 0 := fun z => by
    have := pow_orderOf_eq_one (p : ZMod l)
    rw [ho', z, zero_pow n0.ne'] at this
    exact zero_ne_one this
  have ndvd : n ∣ l - 1 := ho' ▸ ZMod.orderOf_dvd_card_sub_one p0
  have nl : n < l := lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt lp.one_lt) ndvd) (Nat.sub_lt lp.pos one_pos)
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have : NeZero (n : kl l) := ⟨fun z => by
    have := (CharP.cast_eq_zero_iff (kl l) l n).1 z
    exact absurd (Nat.le_of_dvd n0 this) (by omega)⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n (kl l))
    (Polynomial.degree_cyclotomic_pos n (kl l) n0).ne.symm
  have hz' : IsPrimitiveRoot z n := (Polynomial.isRoot_cyclotomic_iff).1 hz
  have fb : IsFrob ⊥ w φ := ⟨Gal_bot φ, fun y => by
    have := fr.2 y
    have e1 : Nat.card (𝓞 (⊥ : Fld) ⧸ w.under (𝓞 (⊥ : Fld))) = Nat.card (𝓞 K ⧸ w.under (𝓞 K)) := e0.symm
    rwa [e1]⟩
  obtain ⟨ρ₁, r₁, ⟨Xb, hXb⟩, ⟨Y, hY⟩⟩ := WeilDeligneTheory.indLift n l w p K θ' r φ β z mw hp hpw Dw ho' tame rep uw fb β0
    hz'.eq_orderOf.symm fun j => by
      rw [cp]
      have hzj : (z ^ j) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz'.pow_eq_one, one_pow]
      simp [IsRoot, mul_pow, hβ, hzj]
  obtain ⟨X, hX⟩ := th2.gl_lift Xb
  have xX : ∀ g, gen (cj X ρ₁) g = map (algebraMap (Ol l) (Ql l)) X * gen ρ₁ g * (map (algebraMap (Ol l) (Ql l)) X)⁻¹ := fun g => by
    simp [gen, cj, map_mul, map_inv]
  refine ⟨cj X ρ₁, ⟨isRep_conjRep₂ r₁ X, fun g hg => ?_⟩, ?_⟩
  · rw [red_conjRep₂, hX, hXb g hg]; rfl
  · refine ⟨fun (j : Fin n) g => ((θ g ^ GaloisComparison.qq K w ^ j.val : ℂˣ) : ℂ), Y * (map (algebraMap (Ol l) (Ql l)) X)⁻¹, ?_, fun g hg => ?_⟩
    · exact mh1.fin_map n fun j g => ((θ g ^ GaloisComparison.qq K w ^ j : ℂˣ) : ℂ)
    · have e1 : Y * (map (algebraMap (Ol l) (Ql l)) X)⁻¹ * gen (cj X ρ₁) g * (Y * (map (algebraMap (Ol l) (Ql l)) X)⁻¹)⁻¹ = Y * gen ρ₁ g * Y⁻¹ := by
        rw [xX]; group
      rw [e1, hY g hg, θi hg.1, qeq]
      ext i j
      by_cases z : i = j
      · subst z
        simp only [Matrix.map_apply, Matrix.diagonal_apply_eq, Units.val_pow_eq_pow_val, plv, map_pow]
        simp
      · simp [Matrix.diagonal_apply, z]

end mk1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)
open Matrix.GeneralLinearGroup (map)

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l n : ℕ} [Fact l.Prime]

lemma tr_orb {ι : Ql l ≃+* ℂ} {K : Fld} {w : Ideal Zb} {ρ : Rep n (Ol l)} {q : ℕ} {θ : G → ℂˣ}
    (h : InT ι K w ρ (charPowerOrbit n q θ)) (hom : IsHom (Ine w ⊓ Gal K) ρ) :
    ∀ g ∈ Ine w ⊓ Gal K, (gen ρ g).val.trace = ∑ j : Fin n, ι.symm ((θ g ^ q ^ j.val : ℂˣ) : ℂ) := fun g hg => by
  obtain ⟨χ, Y, e1, e2⟩ := h
  obtain ⟨f, hf, sf⟩ := chi_hom hom e2
  have e3 : ∑ j, χ j g = ∑ j : Fin n, ((θ g ^ q ^ j.val : ℂˣ) : ℂ) := by
    have a := congrArg (fun M => (M.map (fun ξ : G → ℂ => ξ g)).sum) e1
    simp only [Multiset.map_map, charPowerOrbit, Function.comp] at a
    rw [← mh1.fin_map n (fun j => ((θ g ^ q ^ j : ℂˣ) : ℂ))] at a
    exact a
  apply ι.injective
  rw [map_sum]
  simp only [RingEquiv.apply_symm_apply]
  rw [← e3]
  exact (sf ⟨g, hg⟩).symm

section
variable {c e' k₁ i₁ : ℕ} {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin c → G} {ι : Ql l ≃+* ℂ} {wt : Fin c → ℤ} {D : Set (Ideal Zb)} {θW : G → (Ol l)ˣ}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {A : Cusp L (Fin n)}

namespace Kx
variable (x : Kx l n c e' k₁ i₁ K L M Mt L₂ σ ι wt D θW W χ π r A)
include x

theorem local_condition_of_good_place (hS : PolarisedDeformation.K.Sim) {w : Ideal Zb} {T T₁ Yt : Finset (Ideal Zb)} {ρw : Rep n (Ol l)} {τ : Ideal Zb → G}
    {cc : Ideal Zb → Fin n → Ql l} {sY : Ideal Zb → G} {θ : G → ℂˣ} (wT : w ∈ T)
    (h₁ : ∀ P ∈ T₁, P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∃ Q ∈ T, ∃ s ∈ Gal K, P = s • Q)
    (hY : ∀ P ∈ Yt, sY P ∈ Gal K ∧ P = sY P • w ∧ τ P ∈ Ine P ⊓ Gal L ∧ orderOf (θ ((sY P)⁻¹ * τ P * sY P)) = l ∧
      ∀ j : Fin n, cc P j = ι.symm ((θ ((sY P)⁻¹ * τ P * sY P) ^ GaloisComparison.qq K w ^ j.val : ℂˣ) : ℂ))
    (dZ : IsSplitPlaceSetAwayFromEll l L (Zs K w)) (dis : Disjoint D (Zs K w)) (iT : InT ι K w ρw (charPowerOrbit n (GaloisComparison.qq K w) θ))
    (hw : IsRep (loc K w) ρw) (tm : Tm K w l θ) (ho : orderOf (GaloisComparison.qq K w : ZMod l) = n) :
    ∀ P, (P ∈ T₁ ∨ P ∈ (mkY Yt τ cc : TameTypeData l (n * c)).T) → ∃ Q ∈ T, ∃ s ∈ Gal K, P = s • Q ∧ ∀ τy, IsRep (loc K Q) τy →
      SatisfiesLocalLiftConditions l K D w c r ρw Q τy → ∀ X, (mkY Yt τ cc : TameTypeData l (n * c)).S L false P (tn (cj X (cs s τy)) W) := by
  have inZ : ∀ P ∈ Yt, P ∈ Zs K w := fun P hP => ⟨sY P, Gal_anti inf_le_left (hY P hP).1, (hY P hP).2.1⟩
  rintro P (h | h)
  · obtain ⟨mP, hl, Q, hQ, s, hs, rfl⟩ := h₁ P h
    have lQ : (l : Zb) ∈ Q := mh1.nat_mem_smul.1 hl
    exact ⟨Q, hQ, s, hs, rfl, fun τy _ gd X => ⟨fun _ => x.S_l hS hs mP hl (gd.1 lQ).1 (gd.1 lQ).2 X,
      fun hT => (dZ.ne _ (inZ _ hT) hl).elim⟩⟩
  · obtain ⟨a, e, ht, ord, cv⟩ := hY P h
    have hZ := inZ P h
    refine ⟨w, wT, sY P, a, e, fun τy rτ gd X => ⟨fun z => (dZ.ne _ hZ z).elim, fun hT => ?_⟩⟩
    have mP := dZ.max _ hZ
    have hl := dZ.ne _ hZ
    have nD : P ∉ D := fun z => Set.disjoint_left.1 dis z hZ
    generalize sY P = s at *
    subst e
    generalize hg₀ : s⁻¹ * τ (s • w) * s = g₀ at *
    have g₀I : g₀ ∈ Ine w ⊓ Gal K := hg₀ ▸ ⟨mem_Ine_smul.1 ht.1,
      (Gal K).mul_mem ((Gal K).mul_mem ((Gal K).inv_mem a) (Gal_anti x.kL ht.2)) a⟩
    obtain ⟨ai0, aN0⟩ := pow_pow_injective_and_pow_eq_one (ι := ι) ord ho
    have ecc : cc (s • w) = fun j : Fin n => ι.symm ((θ g₀ ^ GaloisComparison.qq K w ^ j.val : ℂˣ) : ℂ) := funext cv
    have trw := tr_orb iT fun a ha b hb => hw.1 a (th3.mem_loc_of_mem_inertia₂ ha) b (th3.mem_loc_of_mem_inertia₂ hb)
    have gh : IsHom (loc K w) (gen τy) := fun a ha b hb => by
      simp only [gen]; rw [rτ.1 a ha b hb, map_mul]
    have hXg : gen τy g₀ ^ l = 1 := (gd.2.2 rfl g₀ g₀I).1
    have htr : ∀ t : ℕ, ((gen τy g₀ ^ t).val).trace = ∑ j, cc (s • w) j ^ t := fun t => by
      rcases t with - | k
      · simp
      · have hg₁ : g₀ ^ (k + 1) ∈ Ine w ⊓ Gal K := pow_mem g₀I _
        rw [← pow_hom gh (th3.mem_loc_of_mem_inertia₂ g₀I) k, (gd.2.2 rfl _ hg₁).2, trw _ hg₁, pow_hom tm.1 g₀I k]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ecc, ← map_pow, ← Units.val_pow_eq_pow_val, pow_right_comm]
    have goal : TameTaylorWilesSystems.JordanTypeEquations (fun _ : Fin n => c) (cc (s • w)) (gen (tn (cj X (cs s τy)) W) (τ (s • w))).val :=
      x.S_w a ht mP nD hl X (cc _) (ecc ▸ ai0) (fun j => by rw [ecc]; exact aN0 j) (by rw [hg₀]; exact hXg)
        (by rw [hg₀]; exact htr)
    exact goal
end Kx
end

end mk1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)
open Matrix.GeneralLinearGroup (map)

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l n : ℕ} [Fact l.Prime]

lemma tr_gen_conj {s g : G} {ρ : Rep n (Ol l)} {H : Subgroup G} (h : IsHom H ρ) (hs : s ∈ H) (hg : g ∈ H) :
    (gen ρ (s⁻¹ * g * s)).val.trace = (gen ρ g).val.trace := by
  have hh : IsHom H (gen ρ) := fun a ha b hb => by
    simp only [gen]; rw [h a ha b hb, map_mul]
  rw [hom_conj hh hs hg, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.one_mul]

lemma eps_ne (g : G) : eps l g ≠ 0 := by
  obtain ⟨θ, h⟩ := mh1.exists_eps (l := l) 1
  have := h g
  exact fun z => by simp [z] at this

lemma tr_move {K : Fld} {ρ₁ ρ₂ : Rep n (Ol l)} (fK : CM (kp K) K) (r₁ : IsHom (Gal K) ρ₁) (r₂ : IsHom (Gal K) ρ₂)
    (p₁ : Pol (kp K) K (eps l) (gen ρ₁)) (p₂ : Pol (kp K) K (eps l) (gen ρ₂)) {Q : Ideal Zb} {s : G} (hs : s ∈ Gal (kp K))
    (h : ∀ g ∈ Ine Q ⊓ Gal K, (gen ρ₁ g).val.trace = (gen ρ₂ g).val.trace) :
    ∀ g ∈ Ine (s • Q) ⊓ Gal K, (gen ρ₁ g).val.trace = (gen ρ₂ g).val.trace := fun g hg => by
  have yK : s⁻¹ * g * s ∈ Gal K := by
    have := mh1.conj_mem_gal_of_cm_kp fK (inv_mem hs) hg.2
    simpa using this
  have hy : s⁻¹ * g * s ∈ Ine Q ⊓ Gal K := ⟨mem_Ine_smul.1 hg.1, yK⟩
  by_cases hK : s ∈ Gal K
  · rw [← tr_gen_conj r₁ hK hg.2, ← tr_gen_conj r₂ hK hg.2]
    exact h _ hy
  · have e : s * (s⁻¹ * g * s) * s⁻¹ = g := by group
    have a := p₁ s hs hK _ yK
    have b := p₂ s hs hK _ yK
    rw [e] at a b
    have hyi : (s⁻¹ * g * s)⁻¹ ∈ Ine Q ⊓ Gal K := inv_mem hy
    rw [h _ hyi, ← b] at a
    exact mul_left_cancel₀ (pow_ne_zero _ (eps_ne _)) a
end mk1

open mk1 in
theorem M.kw (hK0 : KhareWintenbergerGaloisForm) (hL2 : L2r) (hF : H.Fill) (hS : K.Sim) (hFl : K.Fl) (hBc : K.BaseChangeSupercuspidalSplit) (hLo : K.Lo) (hIm : H.ImUp)
    (hG : K.GaloisCompatibilityAwayFromEll) (hInd : H.Ind) (hShp : H.TensorShapeAtDivisionPlaces) (hUp : K.Up) (hAt : K.At) (hGt : K.InertialTypeCompatibility) (hAdq : H.TensorAdequacy) (hUn : H.Uninducing)
    (hDe : K.DescentAlongOneStep) (hTG : TameTaylorWilesSystems.T.TameGal) (hKW : TameTaylorWilesSystems.T.KhareWintenbergerFiniteInertiaFamily) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hDE : PerfectRingCohomology.T.DimEq) (hFLi : TameTaylorWilesSystems.T.FontaineLaffailleIrreducible)
    (hHtw : M.Htw) : M.Kw := by
  intro n m k a
  obtain ⟨C₁, h₁⟩ := hL2 (n * (m ^ a * k))
  obtain ⟨C₂, h₂⟩ := hFLi n ((m ^ a * k) * (n - 1))
  refine ⟨C₁ + C₂ + m ^ a * k + 2, fun l _ K _ ι π r D w φ c θ hn hm m2 mn hk ok km kn a2 an lrg dg kD residueCard_pow_not_modEq_one fm att ss im ir
    mw wD lw Dw fr ho cp tm => ?_⟩
  have lp : l.Prime := Fact.out
  have hlC := lrg.1
  have oc : Odd (m ^ a * k) := (hm.odd_of_ne_two m2).pow.mul ok
  have lc : ¬ l ∣ m ^ a * k := Nat.not_dvd_of_pos_of_lt oc.pos (by omega)
  have l2 : l ≠ 2 := by omega
  have Dl := lrg.2
  have cr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K P r ∧ PadicHodge.D.dR n l K P r (hodgeTateArithProgression l n (m ^ a * k)) := fun P hP hl => by
    have := hHtw l n m k a K ι π r D hn hm m2 mn hk ok km kn a2 an (fun z => (lc z).elim) dg kD fm att ss P hP hl
    exact ⟨this.1.1, this.2 (fun z => (l2 z).elim) im ir fun z => (lc z).elim⟩
  have uw : Unram K w (red r) := by
    obtain ⟨P', h', -, f⟩ := mh1.two_far dg.2.1 mw
    have sc : IsSupercuspidalAt₂ π P' := by
      obtain ⟨e, ϑ, -, -, -, it⟩ := fm.ty P' h'
      exact (hLo n K π P' hn.pos fm.rg.fd fm.rg.conjSelfDual₂.1).2.2.2.2.2.2.2.2.1 e ϑ it
    have cmp := (hG l n K ι π P' fm.rg (dg.1.spl _ h') sc (dg.1.ne _ h')).1 r att ss
    have oth : HasOtherSupercuspidalPlace l π w := ⟨P', dg.1.spl _ h', sc, dg.1.ne _ h', f⟩
    exact fun g hg => mt1.red_one ((((cmp.2 w mw oth).1 lw).1 (fm.sph w mw wD (Set.notMem_empty _))).1 g hg)
  obtain ⟨L, M, Mt, L₂, iL, iM, σ, θW, W, χ, wt, e', A, T, x, rT, wT, tS, cT, dZ, zf, lr⟩ :=
    stage1 hF hS hFl hBc hLo hIm hn hm m2 mn hk ok km kn a2 an lc l2 Dl dg kD residueCard_pow_not_modEq_one fm att ss im ir mw wD lw Dw uw
  have dis : Disjoint D (Zs K w) := Set.disjoint_left.2 fun P hP ⟨g, hg, e⟩ => by
    have := x.dv.inv P hP g⁻¹ (inv_mem hg)
    rw [e] at this
    simp at this
    exact wD this
  obtain ⟨Yt, τ, cc, sY, ok', eU, wY, hYf⟩ := x.exists_type_character_data hTG lw wT rT dZ dis zf lr tm ho
  obtain ⟨B', kn', big, div, tyI⟩ := x.known hInd hLo hG hShp hUp hAt hGt hAdq
  obtain ⟨T₀, -, h0, p0, c0⟩ := th2.exists_representatives_superset (th2.finiteDimensional_kp₂ x.fL.1.fd) (fun P => P.IsMaximal ∧ (l : Zb) ∈ P) {l}
    (fun P hP => ⟨hP.1, fun o => o l (by simp) lp hP.2⟩) ∅ (by simp) (by simp)
  have r0 : GreenbergWilesCohomology.Reps (kp L) T₀ := ⟨fun P hP => (h0 P hP).1, p0⟩
  obtain ⟨T₁, r1, f1, c1, b1, -⟩ := reps_K x.fK x.fL x.kL r0 (T := T) fun P hP => cT P (.inr (.inr (h0 P hP)))
  have hT₁ : ∀ P ∈ T₁, P.IsMaximal ∧ (l : Zb) ∈ P := fun P hP => by
    obtain ⟨P', h', g, hg, rfl⟩ := b1 P hP
    exact ⟨smul_max g (h0 _ h').1, mh1.nat_mem_smul.2 (h0 _ h').2⟩
  have cov : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ¬ GreenbergWilesCohomology.Out (kp L) T₁ P := fun P hP hl z => by
    obtain ⟨P', h', b⟩ := c0 P ⟨hP, hl⟩
    obtain ⟨P'', h'', b'⟩ := c1 P' h'
    exact z P'' h'' (b'.trans b)
  have lrgL : Lrg C₁ l L := mt1.lrg_of_loc_le ⟨by omega, Dl⟩ fun P hP hl => x.localGroupLeGaloisGroupOfMem P hP hl
  obtain ⟨h2, E₀, f₀, hI⟩ := h₁ l L ι B' (tn r W) D (mkY Yt τ cc) T₁ kn' x.two lrgL ok' big div r1 (fun P hP => (hT₁ P hP).2) cov
  obtain ⟨ρw, hw, iT⟩ := exists_local_lift_of_type x.n0 mw lw Dw fr ho cp tm (x.att.1.mono loc_le) uw
  have iw : ∀ g ∈ Ine w ⊓ Gal K, ρw g ^ l = 1 := pow_eq_one_of_inertialType (ι := ι) iT fun ξ hξ g hg => by
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hξ
    have := tm.2.2.1 g hg
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, this, one_pow]
    rfl
  have hq : ¬ GaloisComparison.qq K w ≡ 1 [MOD l] := fun z => by
    have e := (ZMod.natCast_eq_natCast_iff (GaloisComparison.qq K w) 1 l).2 z
    rw [e] at ho
    simp at ho
    exact hn.one_lt.ne ho
  have cy : ∃ g ∈ Gal K, g ∉ Gal (cyc l) := ⟨φ, fr.1, frob_not mw lw fr hq⟩
  have sg := x.local_condition_of_good_place (r := r) hS wT (T₁ := T₁) (fun P hP => ⟨(hT₁ P hP).1, (hT₁ P hP).2, f1 P hP⟩) hYf dZ dis iT hw.1 tm ho
  have inZ : ∀ P ∈ Yt, P ∈ Zs K w := fun P hP => ⟨sY P, Gal_anti inf_le_left (hYf P hP).1, (hYf P hP).2.1⟩
  have mP : ∀ P, (P ∈ T₁ ∨ P ∈ (mkY Yt τ cc : TameTypeData l (n * (m ^ a * k))).T) → P.IsMaximal := by
    rintro P (h | h)
    · exact (hT₁ P h).1
    · exact dZ.max _ (inZ P h)
  obtain ⟨ρ, gp, lc'⟩ := x.app hK0 hKW hS hBR hDE hGt hLo hG (fun E k P ρb R ρ Z => h₂ l E k P ρb R ρ Z (by omega))
    mw lw wD Dw rT wT tS cT ir Dl cr hw iw cy ok' eU sg mP f₀ hI
  have rep := gp.lift.1
  have eq := gp.lift.2
  have unrZ : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ Zs K w → (l : Zb) ∉ P → Unram K P ρ := fun P hP d z hl g hg => by
    refine gp.unr P hP (fun Q hQ hs => ?_) (fun i => i.elim0) g hg
    obtain ⟨g', hg', rfl⟩ := hs
    rcases tS Q hQ with h | ⟨g'', hg'', rfl⟩ | h
    · exact d (x.dv.inv _ h g' hg')
    · exact z ⟨g' * g'', mul_mem hg' hg'', by rw [mul_smul]⟩
    · exact hl (mh1.nat_mem_smul.2 h.2)
  have hSρ : ∀ P, (P ∈ T₁ ∨ P ∈ (mkY Yt τ cc : TameTypeData l (n * (m ^ a * k))).T) → (mkY Yt τ cc : TameTypeData l (n * (m ^ a * k))).S L false P (tn ρ W) := fun P hP => by
    obtain ⟨Q, hQ, s, hs, e, hh⟩ := sg P hP
    obtain ⟨γ, gd⟩ := lc' Q hQ
    have S0 := hh (cj γ ρ) (isRep_conjRep₂ (rep.mono loc_le) γ) gd (ρ s * γ⁻¹)
    refine S_eq ok' x.fL.1.fd (mP P hP) (fun g hg => tensor_congr_apply ?_ rfl) S0
    have gK : g ∈ Gal K := Gal_anti x.kL hg.2
    simp only [cj, cs]
    rw [hom_conj rep.1 hs gK]
    group
  obtain ⟨A₂, rgA, attA, infA, lA⟩ := x.aut hUn hAt kn' tyI ok'.dv h2 rep gp.pol eq
    (fun P hP h hl => unrZ P hP (fun z => h (.inl z)) (fun z => h (.inr (eU ▸ z))) hl) hSρ
  have irρ : Irr (Gal L ⊓ Gal (cyc l)) (red ρ) := mt1.irr_congr (fun g hg => (eq g (Gal_anti x.kL hg.1)).symm) x.irL
  have splZ : ∀ P ∈ Zs K w, Spl K P := by
    rintro _ ⟨g, hg, rfl⟩ y hy
    have := mh1.conj_mem_gal_of_cm_kp x.fK.1 hg (Dw (mem_Dec_smul.1 hy.1))
    simpa [mul_assoc] using this
  have mD : ∀ P ∈ D, P.IsMaximal := x.dv.max
  obtain ⟨π'', rg'', att'', sc''⟩ := x.desc hDe hUp hGt rep gp.pol irρ rgA attA (fun P hP => ((lA P (mD P hP)).2.1 hP).1)
    (fun P hP => by
      by_cases h : P ∈ D
      · exact .inl (x.dv.spl P h)
      · by_cases h' : P ∈ Zs K w
        · exact .inl (splZ P h')
        · exact .inr ((lA P hP).1 h (eU ▸ h')))
    (fun P hP hs => unrZ P hP (fun z => hs (x.dv.spl P z)) (fun z => hs (splZ P z)) fun z => hs (x.ell P hP z))
  have irKr : Irr (Gal K ⊓ Gal (cyc l)) (red ρ) := mt1.irr_congr (fun g hg => (eq g (show g ∈ Gal K from hg.1)).symm) ir
  have irK : Irr (Gal K) (gen ρ) := (TensorProductLifting.irr_gen irKr).mono inf_le_left
  have hom : IsHom (Gal K) ρ := rep.1
  have hTr : ∀ P ∈ D, ∀ g ∈ Ine P ⊓ Gal K, (gen ρ g).val.trace = (gen r g).val.trace := fun P hP => by
    obtain ⟨Q, hQ, s, hs, rfl⟩ := cT P (.inl hP)
    have qD : Q ∈ D := by
      have := x.dv.inv _ hP s⁻¹ (inv_mem hs)
      simpa using this
    obtain ⟨γ, gd⟩ := lc' Q hQ
    refine tr_move x.fK.1 hom x.att.1.1 gp.pol (x.cmp hG hLo).1 hs fun g hg => ?_
    rw [← th2.trace_gen_conjRep γ ρ g]
    exact gd.2.1 qD g hg
  obtain ⟨γw, gw⟩ := lc' w wT
  have hTw : ∀ g ∈ Ine w ⊓ Gal K, (gen ρ g).val.trace = (gen ρw g).val.trace := fun g hg => by
    rw [← th2.trace_gen_conjRep γw ρ g]
    exact (gw.2.2 rfl g hg).2
  have wZ : w ∈ Zs K w := ⟨1, one_mem _, by simp⟩
  obtain ⟨ap, pot, dty, sph⟩ := x.concl hAt hUp hGt hLo rep rg'' att'' sc'' irK rgA attA infA
    (fun P hP d z => (lA P hP).1 d (eU ▸ z)) (fun P hP => ((lA P (mD P hP)).2.1 hP).2)
    unrZ hTr mw lw ((lA w mw).2.2 wD (zf w wZ).2.1 wY) (zf w wZ).1 iT
    (fun a ha b hb => hw.1.1 a (th3.mem_loc_of_mem_inertia₂ ha) b (th3.mem_loc_of_mem_inertia₂ hb)) hTw
  have cop : l.Coprime (GaloisComparison.qq K w) := by
    refine (Nat.Prime.coprime_iff_not_dvd lp).2 fun z => ?_
    have e : (GaloisComparison.qq K w : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 z
    rw [e] at ho
    have := pow_orderOf_eq_one (0 : ZMod l)
    rw [ho, zero_pow hn.ne_zero] at this
    exact zero_ne_one this
  exact ⟨π'', ρ, rg'', ap, att'', ⟨1, fun g hg => by rw [eq g hg]; simp⟩, ⟨tm, cop, ho, pot⟩, dty,
    fun P hP d ns => sph P hP d fun ⟨g, hg, e⟩ => ns ⟨g, hg, e⟩⟩
end PolarisedDeformation
end
end
section

namespace PolarisedDeformation
structure InR : Prop where
  sys1 : MinimalTaylorWilesSystem
  sys2 : IharaAvoidanceSystems
  g4 : G4
  cong1 : IwahoriTamePrincipalCongruence
  w2 : W2
  cor64 : PrimeRankTameTypeExistence
  rw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing
  ia : TameTaylorWilesSystems.T.ParahoricIharaAvoidance
  flirr : TameTaylorWilesSystems.T.FontaineLaffailleIrreducible
  fontaineLaffailleTame : TameTaylorWilesSystems.T.FontaineLaffailleTameWeights
theorem l2_main (h : IharaAvoidanceSystems) (hw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing) (hf : TameTaylorWilesSystems.T.FontaineLaffailleIrreducible) (hi : TameTaylorWilesSystems.T.ParahoricIharaAvoidance) : L2 :=
  l2 patchMain h C.copIrr C.copFlat hw hf TameTaylorWilesSystems.TameRingJordanTypes.tDim TameTaylorWilesSystems.chi hi TameTaylorWilesSystems.tameGal PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.dimLe PerfectRingCohomology.dimEq
theorem l2r_of_iharaAvoidanceSystems (h : IharaAvoidanceSystems) (hw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing) (hf : TameTaylorWilesSystems.T.FontaineLaffailleIrreducible) (hi : TameTaylorWilesSystems.T.ParahoricIharaAvoidance) : L2r :=
  l2r patchMain h C.copIrr C.copFlat hw hf TameTaylorWilesSystems.TameRingJordanTypes.tDim TameTaylorWilesSystems.chi hi TameTaylorWilesSystems.tameGal PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.dimLe PerfectRingCohomology.dimEq
structure ChainHypotheses : Prop where
  S : IsobaricInputs
  R : InR
  g : GaloisRepresentationAtSplitPlace
  clz : ClozelAlgebraicConjugates
  de : K.DescentAlongOneStep
  lg : K.WeakTensorLocalConsequences
  auxiliaryTerm₂₃ : hu.UMt
  fill : H.Fill
namespace ChainHypotheses
variable (X : ChainHypotheses)
include X
theorem attachedProperties_of_chain : K.At := X.S.attachedRepresentation_of_galois X.g
theorem gt : K.InertialTypeCompatibility := X.S.gt X.g
theorem galoisCompatibilityAwayFromEll₂ : K.GaloisCompatibilityAwayFromEll := X.S.gal2 X.g
theorem inductionIwahoriLevel₂ : H.InductionIwahoriLevel := H.indU (da.aiT X.S.sp) X.S.baseChangeExists_holds X.attachedProperties_of_chain X.S.up X.S.lo X.de X.gt
theorem ind : H.Ind := H.ind (da.aiT X.S.sp) X.S.baseChangeExists_holds X.attachedProperties_of_chain X.S.up X.S.lo X.de X.gt
theorem uninducing_holds : H.Uninducing := H.uninduction_of_inputs X.auxiliaryTerm₂₃ X.attachedProperties_of_chain X.S.up X.gt X.de
theorem pbc : M.Pbc := mh2.pbc X.attachedProperties_of_chain X.S.baseChangeExists_holds X.S.up X.lg
theorem tensor_lifting_descent_of_inputs : M.Pde := mh2.tensor_lifting_descent X.g X.attachedProperties_of_chain X.S.up X.S.lo X.lg X.de X.S.baseChangeSupercuspidalSplit_holds X.gt K.tyIrr
theorem tensorPropertyAutInvariant_holds : M.TensorPropertyAutInvariant := mh2.conjugateAction_of_clozel X.g X.clz X.attachedProperties_of_chain X.S.lo X.lg
theorem htw : M.Htw := M.htw flMain X.S.baseChangeSupercuspidalSplit_holds X.attachedProperties_of_chain X.S.up X.S.lo X.galoisCompatibilityAwayFromEll₂ X.gt K.sim X.fill X.ind H.shp
  H.adequate₂ H.imUp (l1_main X.R.sys1 X.R.rw)
theorem hs : M.HarrisStepTensorProduct := M.hs flMain X.S.baseChangeSupercuspidalSplit_holds X.attachedProperties_of_chain X.S.up X.S.lo X.galoisCompatibilityAwayFromEll₂ X.gt K.sim X.lg X.fill X.ind H.shp
  H.adequate₂ H.imUp X.uninducing_holds (l1r_of_minimalTaylorWilesSystem X.R.sys1 X.R.rw) X.htw X.pbc X.tensor_lifting_descent_of_inputs
theorem tensor_lifting_transfer_of_inputs : M.Trn := M.tensor_product_transfer X.fill K.sim flMain X.inductionIwahoriLevel₂ X.S.lo X.galoisCompatibilityAwayFromEll₂ H.shp X.S.up X.S.baseChangeSupercuspidalSplit_holds X.attachedProperties_of_chain X.gt
  H.imUp X.ind X.lg X.pbc H.adequate₂ X.uninducing_holds TameTaylorWilesSystems.tameGal X.R.g4 (l2_main X.R.sys2 X.R.rw X.R.flirr X.R.ia)
theorem move : M.Move := M.move flMain X.S.kill X.S.up X.attachedProperties_of_chain X.S.baseChangeSupercuspidalSplit_holds X.S.lo X.gt K.tyIrr X.htw H.p92
  irrTMain X.pbc X.tensor_lifting_transfer_of_inputs X.tensor_lifting_descent_of_inputs
theorem link : M.Link := M.link flMain X.S.kill X.S.up X.attachedProperties_of_chain X.S.baseChangeSupercuspidalSplit_holds X.S.lo X.gt K.tyIrr X.galoisCompatibilityAwayFromEll₂ X.htw
  H.p92 irrTMain H.imUp X.R.w2 X.hs X.pbc X.tensor_lifting_descent_of_inputs
theorem kw : M.Kw := M.kw khareWintenberger_galois_form (l2r_of_iharaAvoidanceSystems X.R.sys2 X.R.rw X.R.flirr X.R.ia) X.fill K.sim flMain
  X.S.baseChangeSupercuspidalSplit_holds X.S.lo H.imUp X.galoisCompatibilityAwayFromEll₂ X.ind H.shp X.S.up X.attachedProperties_of_chain X.gt H.adequate₂ X.uninducing_holds X.de TameTaylorWilesSystems.tameGal TameTaylorWilesSystems.kWloc
  PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.dimEq X.R.flirr X.htw
theorem main (c : M.Core) : M.Main := M.main X.tensor_lifting_transfer_of_inputs X.hs X.htw X.tensor_lifting_descent_of_inputs c H.p92 irrTMain H.imUp flMain
  X.attachedProperties_of_chain X.S.baseChangeSupercuspidalSplit_holds X.S.up X.S.lo X.gt X.S.kill X.lg X.R.cong1 X.R.w2 X.g
theorem tt (c : M.Core) (s : Seed) (a : AutomorphicTensorProduct.WeakProductFinitePlacesNonunitary) (b : AutomorphicTensorProduct.SupportCharsFromGamma) (p : BaseChangeAndInduction.PatchI) : AutomorphicTensorProduct.TT :=
  tT (X.main c) X.tensor_lifting_descent_of_inputs s X.S.up X.S.lo X.lg X.S.baseChangeSupercuspidalSplit_holds AutomorphicTensorProduct.fl.quad a b AutomorphicTensorProduct.fl.places X.S.glob p X.S.desc
    X.S.bc X.S.locS X.S.wops X.S.smo
end ChainHypotheses
end PolarisedDeformation
end
