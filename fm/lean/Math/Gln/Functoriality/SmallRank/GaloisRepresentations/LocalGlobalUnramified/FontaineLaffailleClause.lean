import Gln.Functoriality.SmallRank.ClassFieldTheory.AdmissibleCharacters.UnramifiedTheta
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.TameCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.SphericalInertiaTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.IwahoriInertia.TraceCongruence
import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.TracesOfPowers
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnramifiedGradedModules
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.FullSupport
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main
import Gln.Functoriality.SmallRank.ClassFieldTheory.AdmissibleCharacters.Places
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.TwistHodgeTateWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.UnitaryDatum
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LiftingTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.RegularFunctions
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedPiece
open LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem psi_o (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) {w : Pl F} {y : Fv w} (hy : y ≠ 0) :
    ∃ o o' : OE E', ((c.ψ.loc w y : c.T.Rˣ) : c.T.R) = algebraMap _ _ o ∧
      (((c.ψ.loc w y)⁻¹ : c.T.Rˣ) : c.T.R) = algebraMap _ _ o' := by
  obtain ⟨o, ho⟩ := hP.pc.val (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 y hy)).2
  obtain ⟨o', ho'⟩ := hP.pc.val ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 y hy)).2)⁻¹
  refine ⟨o, o', ?_, ?_⟩
  · rw [loc_nz _ w hy]; exact ho
  · rw [loc_nz _ w hy, ← map_inv]; exact ho'

theorem tw_pre (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) {w : Pl F} (hT : TWp D ρb w) (hTc : TWp D ρb (cP (E := F) w)) (α β : OE E')
    (hα : (α : Ql l) = D.u w) (hαβ : α * β = 1) :
    ∃ (u : (OE E')ˣ) (o₁ oc uc βc : OE E'), u ^ 53 = 1 ∧
      ((c.ψ.loc w (D.ϖ w) : c.T.Rˣ) : c.T.R) = algebraMap _ _ o₁ ∧
      (((c.ψ.loc (cP (E := F) w) (D.ϖ (cP (E := F) w)))⁻¹ : c.T.Rˣ) : c.T.R) = algebraMap _ _ oc ∧
      (uc : Ql l) = D.u (cP (E := F) w) ∧ uc * βc = 1 ∧
      (Function.Injective fun i => rs E' ((![o₁ * u * α, o₁ * u * β, oc * uc, oc * βc] : Fin 4 → OE E') i)) ∧
      ∀ i, rs E' ((![o₁ * u * α, o₁ * u * β, oc * uc, oc * βc] : Fin 4 → OE E') i) ≠ 0 := by
  obtain ⟨ζ, hζ⟩ := hP.ζ
  have hok := hP.ok
  have hb := hP.big
  have n1 : ((D.ϖ w : (Fv w)ˣ) : Fv w) ≠ 0 := Units.ne_zero _
  have n2 : ((D.ϖ (cP (E := F) w) : (Fv (cP (E := F) w))ˣ) : Fv (cP (E := F) w)) ≠ 0 := Units.ne_zero _
  obtain ⟨o₁, -, h1, -⟩ := psi_o hP n1
  obtain ⟨-, oc, -, h2⟩ := psi_o hP n2
  have he : rs E' o₁ ≠ 0 := residue_ne_zero_of_unit_eq_algebraMap h1
  have hf : rs E' oc ≠ 0 := residue_ne_zero_of_unit_eq_algebraMap h2
  obtain ⟨v, hv⟩ : ∃ v : OE E, D.u (cP (E := F) w) * v = 1 := (hok.un _).exists_right_inv
  let uc : OE E' := ⟨D.u (cP (E := F) w), ⟨hP.le (D.u (cP (E := F) w)).2.1, (D.u (cP (E := F) w)).2.2⟩⟩
  let βc : OE E' := ⟨v, ⟨hP.le v.2.1, v.2.2⟩⟩
  have hucβ : uc * βc = 1 := Subtype.ext (by
    have := congrArg (Subtype.val) hv
    simpa using this)
  have hr12 : rs E' α * rs E' β = 1 := by rw [← map_mul, hαβ, map_one]
  have hs12 : rs E' uc * rs E' βc = 1 := by rw [← map_mul, hucβ, map_one]
  have hr1 : rs E' α ≠ 0 := left_ne_zero_of_mul_eq_one hr12
  have hr2 : rs E' β ≠ 0 := right_ne_zero_of_mul_eq_one hr12
  have hs1 : rs E' uc ≠ 0 := left_ne_zero_of_mul_eq_one hs12
  have hs2 : rs E' βc ≠ 0 := right_ne_zero_of_mul_eq_one hs12
  have hrr : rs E' α ≠ rs E' β := fun h => hT.2.1 (by
    rw [residue_eq_of_coe_eq₃ (E := E) (E' := E') hα.symm, sq]; nth_rewrite 2 [h]; exact hr12)
  have hss : rs E' uc ≠ rs E' βc := fun h => hTc.2.1 (by
    rw [residue_eq_of_coe_eq₃ (E := E) (E' := E') (o' := uc) rfl, sq]; nth_rewrite 2 [h]; exact hs12)
  have hz1 : rs E' ζ ^ 53 = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨a, ha⟩ := ex_a (rs E' ζ) hz1 (rs_ne_one_of_isPrimitiveRoot_53 hζ (by omega))
    {rs E' oc * rs E' uc / (rs E' o₁ * rs E' α), rs E' oc * rs E' uc / (rs E' o₁ * rs E' β),
      rs E' oc * rs E' βc / (rs E' o₁ * rs E' α), rs E' oc * rs E' βc / (rs E' o₁ * rs E' β)} Finset.card_le_four
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  obtain ⟨a1, a2, a3, a4⟩ := ha
  have hz0 : rs E' ζ ≠ 0 := fun h => by rw [h] at hz1; simp at hz1
  have hza : rs E' ζ ^ a ≠ 0 := pow_ne_zero _ hz0
  let uz : (OE E')ˣ := (hζ.isUnit (by norm_num)).unit
  have huz : (uz : OE E') = ζ := (hζ.isUnit (by norm_num)).unit_spec
  have hu53 : (uz ^ a) ^ 53 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    have : uz ^ 53 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, huz, hζ.pow_eq_one, Units.val_one])
    rw [this, one_pow]
  have hu : rs E' ((uz ^ a : (OE E')ˣ) : OE E') = rs E' ζ ^ a := by
    rw [Units.val_pow_eq_pow_val, huz, map_pow]
  have cross : ∀ x y : kl l, rs E' o₁ * rs E' ζ ^ a * x = rs E' oc * y → x ≠ 0 →
      rs E' ζ ^ a = rs E' oc * y / (rs E' o₁ * x) := fun x y h hx => by
    rw [eq_div_iff (mul_ne_zero he hx), ← h]; ring
  have hmul : ∀ x : OE E', rs E' (o₁ * ((uz ^ a : (OE E')ˣ) : OE E') * x) = rs E' o₁ * rs E' ζ ^ a * rs E' x := fun x => by
    rw [map_mul, map_mul, hu]
  refine ⟨uz ^ a, o₁, oc, uc, βc, hu53, h1, h2, rfl, hucβ, ?_, ?_⟩
  · refine injective_fin_four_of_ne _ ?_ ?_ ?_ ?_ ?_ ?_
    · show rs E' (o₁ * _ * α) ≠ rs E' (o₁ * _ * β)
      rw [hmul, hmul]
      exact fun h => hrr (mul_left_cancel₀ (mul_ne_zero he hza) h)
    · show rs E' (o₁ * _ * α) ≠ rs E' (oc * uc)
      rw [hmul, map_mul]
      exact fun h => a1 (cross _ _ h hr1)
    · show rs E' (o₁ * _ * α) ≠ rs E' (oc * βc)
      rw [hmul, map_mul]
      exact fun h => a3 (cross _ _ h hr1)
    · show rs E' (o₁ * _ * β) ≠ rs E' (oc * uc)
      rw [hmul, map_mul]
      exact fun h => a2 (cross _ _ h hr2)
    · show rs E' (o₁ * _ * β) ≠ rs E' (oc * βc)
      rw [hmul, map_mul]
      exact fun h => a4 (cross _ _ h hr2)
    · show rs E' (oc * uc) ≠ rs E' (oc * βc)
      rw [map_mul, map_mul]
      exact fun h => hss (mul_left_cancel₀ hf h)
  · intro i
    fin_cases i
    · show rs E' (o₁ * _ * α) ≠ 0
      rw [hmul]; exact mul_ne_zero (mul_ne_zero he hza) hr1
    · show rs E' (o₁ * _ * β) ≠ 0
      rw [hmul]; exact mul_ne_zero (mul_ne_zero he hza) hr2
    · show rs E' (oc * uc) ≠ 0
      rw [map_mul]; exact mul_ne_zero hf hs1
    · show rs E' (oc * βc) ≠ 0
      rw [map_mul]; exact mul_ne_zero hf hs2

end LocalGlobalTorsion.T.UnramifiedPiece
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedPiece
open LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem det_one (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) {w : Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) (hlP : (l : Zb) ∉ P)
    (hq : qw w ≡ 1 [MOD l]) {φ : G} (hφ : IsFrob F P φ) : (ρb φ⁻¹).val.det = 1 := by
  have h1 : rs E (PolarisedDeformation.integralCyclotomicChar E φ) = 1 := by
    rw [rs_cyclotomic_frobenius_eq_qq E hO.1 hlP hφ, qq_eq_qw_of_over hO]; exact q_one E hq
  have h2 := hP.res.det φ⁻¹ (inv_mem hφ.1)
  rwa [rs_epsO_inv_eq_one E h1, one_mul] at h2

theorem tw (hadm : AdmExU) (hgf : GaloisFamilyExistsUnramified) (hq : QuoOf) (hgu : GaloisIwahoriEigenvectorWeilRep) (htw : InertiaCharacterCoordinates) {ρ : Rep 2 c.T.R} {Zc : Finset (Pl F)}
    (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) (hco : CoreOut ι ρb c w₀ X ρ Zc) (hXB : Disjoint X D.B) (hZB : Disjoint Zc D.B) :
    ∀ w, TWp D ρb w → TWp D ρb (cP (E := F) w) → ∀ P φ (α β : OE E'), TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
      (α : Ql l) = D.u w → α * β = 1 →
      TaylorWilesSplitCondition F P φ⁻¹ α β c.T ρ (fun g => c.ev (D.s (D.d w 0 (TameTaylorWilesSystems.rc w P g)))) fun g => c.ev (D.s (D.d w 1 (TameTaylorWilesSystems.rc w P g))) := by
  intro w hT hTc P φ α β hO hφ hα hαβ
  have hok := hP.ok
  have hwY : w ∈ D.Y := hok.sub.1 hT.1
  have hwcY : cP (E := F) w ∈ D.Y := hok.sub.1 hTc.1
  obtain ⟨-, hcw, hwl⟩ := hok.cj.2 w hwY
  obtain ⟨-, hcwc, hwcl⟩ := hok.cj.2 _ hwcY
  have hlP : (l : Zb) ∉ P := fun h => hwl (mem_placesOver_of_liesOver hO h)
  have hq1 := hok.q w hwY
  have hB : ∀ v ∈ ({w, cP (E := F) w} : Finset (Pl F)), v ∈ D.B := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hok.sub.2.1 hwY
    · exact hok.sub.2.1 hwcY
  have hwX : w ∉ X := fun h => Finset.disjoint_left.1 hXB h (hB w (by simp))
  obtain ⟨u, o₁, oc, uc, βc, hu53, hψ1, hψ2, huc, hucβ, hinj, hnz⟩ := tw_pre hP hT hTc α β hα hαβ
  obtain ⟨d⟩ := run hadm hgf hq hP hco {w, cP (E := F) w} (Zc ∪ D.Y) (chi w u)
    (Finset.disjoint_left.2 fun v hv hvX => Finset.disjoint_left.1 hXB hvX (hB v hv))
    (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hwl
      · exact hwcl)
    (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hcw
      · exact hcwc)
    (fun v _ => ⟨53, by norm_num, by norm_num, by have := hP.big; omega, prescribedChar_pow_mul_tame w u 53 hu53 v⟩)
    Finset.subset_union_left Finset.subset_union_right
    (fun v hv => ⟨fun h => Finset.disjoint_left.1 hZB hv (hB v h), fun h => Finset.disjoint_left.1 hZB hv (by
      have := hok.cj.1 _ (hB _ h)
      rwa [show cP (E := F) (cP (E := F) v) = v from AutomorphyLiftingStatement.cPl_cPl v] at this)⟩)
  have hθw : ∀ y, y ≠ 0 → d.θ.loc w y = u ^ vl y := fun y hy =>
    (d.pres w (by simp) y hy).trans (chi_self w u y)
  have hθc : ∀ y, y ≠ 0 → d.θ.loc (cP (E := F) w) y = 1 := fun y hy =>
    (d.pres _ (by simp) y hy).trans (chi_ne u hcw y)
  have hu1 : d.θ.Unr w := fun y hy => by rw [hθw y (v_ne' hy), addValuation_eq_zero_of_valued_eq_one hy, zpow_zero]
  have hu2 : d.θ.Unr (cP (E := F) w) := fun y hy => hθc y (v_ne' hy)
  let oη : OE E' := o₁ * (u : OE E')
  let oα : Fin 4 → OE E' := ![o₁ * u * α, o₁ * u * β, oc * uc, oc * βc]
  have heta : ((c.eta d.θ w (D.ϖ w) : c.T.Rˣ) : c.T.R) = algebraMap _ _ oη := by
    rw [Pc.eta, hθw _ (Units.ne_zero _), vl_uniformizer_eq_one (hok.unif w), zpow_one, Units.val_mul, hψ1, map_mul]; rfl
  have hetac : (((c.eta d.θ (cP (E := F) w) (D.ϖ (cP (E := F) w)))⁻¹ : c.T.Rˣ) : c.T.R) = algebraMap _ _ oc := by
    rw [Pc.eta, hθc _ (Units.ne_zero _), map_one, mul_one]; exact hψ2
  have hβ : (D.u w : Ql l) * β = 1 := by
    rw [← hα]; exact congrArg Subtype.val hαβ
  have hβc : (D.u (cP (E := F) w) : Ql l) * βc = 1 := by
    rw [← huc]; exact congrArg Subtype.val hucβ
  have hps : ∀ j, ∃ (κ : Fv w ≃+* Fv (cP (E := F) w)) (cc : Fin 4 → Ql l), (∀ z, Valued.v (κ z) = Valued.v z) ∧
      TameTaylorWilesSystems.PSg w P (d.r j) (D.ϖ w) (iwahoriCharacterGL4 D d.θ (d.σ j) w κ) cc ∧ ∀ i, ‖cc i - ((oα i : OE E') : Ql l)‖ < 1 := fun j => by
    obtain ⟨Pi, hcoh, -, -, -, haty, hss, -, hfr⟩ := d.gf.pi j
    refine principalSeries_at_tame_place hgu hok hP.res.bs.2.1 hO hlP hcw hT.1 hTc.1 hq1 d.adm.tame hu1 hu2 hcoh
      ⟨d.gf.fam.rep j, hss, hfr⟩ (haty w hwY) oα β βc hβ hβc ?_ ?_ ?_ ?_ hinj hnz
    · rw [map_mul, heta, hP.pc.alg (D.u w) α hα.symm, LocalLiftingRing.A.residueMap_algebraMap₃, LocalLiftingRing.A.residueMap_algebraMap₃, ← map_mul]; rfl
    · rw [heta, LocalLiftingRing.A.residueMap_algebraMap₃, ← map_mul]; rfl
    · rw [hetac, hP.pc.alg (D.u _) uc huc.symm, LocalLiftingRing.A.residueMap_algebraMap₃, LocalLiftingRing.A.residueMap_algebraMap₃, ← map_mul]; rfl
    · rw [hetac, LocalLiftingRing.A.residueMap_algebraMap₃, ← map_mul]; rfl
  have hrc := TameTaylorWilesSystems.T.rc F w P hO
  obtain ⟨φ', hφl, hφr, -, -⟩ := hrc.2.1 (D.ϖ w)
  have hϖ0 : TameTaylorWilesSystems.rc w P φ' ≠ 0 := by rw [hφr]; exact Units.ne_zero _
  have hΘφ : ((d.Θ φ' : c.T.Rˣ) : c.T.R) = algebraMap _ _ oη := by
    rw [d.gf.art.2.2 w P φ' hO hφl hϖ0, hφr]; exact heta
  have hi := frob_coset hO hφ (hok.unif w) hφr
  have hφF : φ' ∈ Gal F := hφl.2
  have hφinv : φ⁻¹ ∈ Gal F := inv_mem hφ.1
  have hρφ : (ρ φ⁻¹).val = (ρ φ').val * (ρ (φ'⁻¹ * φ⁻¹)).val := by
    have := hco.lift.hom φ' hφF _ hi.2
    rw [mul_inv_cancel_left] at this
    rw [this, Units.val_mul]
  have hΘ1 : ∀ g ∈ Ine P ⊓ Gal F, d.Θ g = 1 :=
    eq_one_on_inertia_of_unramified_via_artin d.gf.art hO (eta_one (hP.pc.unr w hwX hwl) hu1)
  have hd : ∀ (k : Fin 2) y, Valued.v y = 1 → LocalLiftingRing.A.rr c.T (c.ev (D.s (D.d w k y))) = 1 := fun k y hy => by
    rw [residueMap_eq_of_isResidue (hP.pc.dia _), hok.one w k y hy]
  have hr12 : rs E' α * rs E' β = 1 := by rw [← map_mul, hαβ, map_one]
  have hunr := (hT.2.2 P φ hO hφ).1
  have hroot := (hT.2.2 P φ hO hφ).2
  rw [residue_eq_of_coe_eq₃ (E := E) (E' := E') hα.symm] at hroot
  have hred : mr c.T (ρ φ').val = (ρb φ⁻¹).val := by
    have a := matrixReduction_eq_of_isLift hco.lift hφinv
    have b := matrixReduction_eq_of_isLift hco.lift hi.2
    rw [hunr _ hi, Units.val_one] at b
    rw [hρφ, map_mul, b, mul_one] at a
    exact a
  have hdet := det_one hP hO hlP hq1 hφ
  have htr := tr_of_root _ hdet hr12 hroot
  have hTr : (twistAux₂ d.Θ ρ φ').val.trace - algebraMap _ c.T.R (oα 0 + oα 1) ∈ maximalIdeal c.T.R := by
    refine mem_maximalIdeal_of_residueMap_eq_zero ?_
    rw [map_sub, val_twist_eq_smul₂, Matrix.trace_smul, smul_eq_mul, map_mul, residueMap_trace_eq_trace_reduction, hred, htr, hΘφ, LocalLiftingRing.A.residueMap_algebraMap₃, LocalLiftingRing.A.residueMap_algebraMap₃]
    show _ - rs E' (o₁ * u * α + o₁ * u * β) = 0
    rw [map_add, map_mul _ (o₁ * _) α, map_mul _ (o₁ * _) β]
    ring
  have hDet : (twistAux₂ d.Θ ρ φ').val.det - algebraMap _ c.T.R (oα 0 * oα 1) ∈ maximalIdeal c.T.R := by
    refine mem_maximalIdeal_of_residueMap_eq_zero ?_
    rw [map_sub, val_twist_eq_smul₂, Matrix.det_smul, map_mul, rr_det_eq_det_mr, hred, hdet, map_pow, hΘφ, LocalLiftingRing.A.residueMap_algebraMap₃, LocalLiftingRing.A.residueMap_algebraMap₃]
    show _ - rs E' ((o₁ * u * α) * (o₁ * u * β)) = 0
    have hoη : rs E' oη = rs E' o₁ * rs E' (u : OE E') := map_mul _ _ _
    simp only [map_mul, Fintype.card_fin, mul_one, hoη]
    linear_combination (-(rs E' o₁ * rs E' (u : OE E')) ^ 2) * hr12
  have hC := htw l E' F c.T D.S d.J (fun z => c.ev (D.s z)) d.t d.r (fun j => d.σ j) (twistAux₂ d.Θ ρ)
    (conjugateTwistBlock d.s d.Θ d.e ρ) w P φ' (D.ϖ w) oα (fun i g => D.d w i (TameTaylorWilesSystems.rc w P g)) (std hP) d.gf.fam d.blk
    (cont_twist₂ hco.lift.cont d.gf.art.1 d.gf.art.2.1) hO hlP (hok.unif w) hφl hφr hinj (fun j => by
      obtain ⟨κ, cc, -, hps', hn⟩ := hps j
      refine ⟨iwahoriCharacterGL4 D d.θ (d.σ j) w κ, cc, hps', hn, fun g hg => ?_⟩
      have hv := hrc.1 g hg
      exact ⟨by simp [iwahoriCharacterGL4, hu1 _ hv], by simp [iwahoriCharacterGL4, hu1 _ hv]⟩) hTr hDet
  exact tw_untwist hC hΘ1 hρφ hi (hd 0 _ (hrc.1 _ hi)) (hd 1 _ (hrc.1 _ hi))
    (by rw [hΘφ, LocalLiftingRing.A.residueMap_algebraMap₃, ← map_mul]; rfl) (by rw [hΘφ, LocalLiftingRing.A.residueMap_algebraMap₃, ← map_mul]; rfl)

end LocalGlobalTorsion.T.UnramifiedPiece
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedTwistGalois
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

theorem theta_eps (hD : D.Ok) {T : CompleteNoetherianLocalAlgebra E'} (fin : Finite T.R) (cyc : RC F T.R)
    (hun : ∀ w ∉ UnitaryTraceFormula.ovP F l, cyc.Unr w ∧ (cyc.loc w (D.ϖ w) : T.R) = qw w) {Θ : G → T.Rˣ}
    (hΘ : IsArtinGaloisCharacter F Θ cyc.loc) :
    ∀ g ∈ Gal F, (Θ g : T.R) * algebraMap (OE E') T.R (PolarisedDeformation.integralCyclotomicChar E' g) = 1 := by
  intro g hg
  have hε := (LocalGlobalTorsion.T.TwistedTraceFamily.epsF_holds₂ l E' T (Gal F) fin).2.2
  let s : Set G := {x | ∃ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w) (φ : G), (w ∉ D.B ∧ cP (E := F) w ≠ w) ∧
    IsFrob F v.P φ ∧ x = φ⁻¹}
  have d : Dns (Gal F) id s := by
    refine ⟨?_, by simpa [s] using LocalGlobalTorsion.T.LocalGlobalInterpolation.dens (F := F) D.B⟩
    rintro _ ⟨w, v, φ, -, hφ, rfl⟩
    exact inv_mem hφ.1
  obtain ⟨i, hi, e⟩ := LocalGlobalTorsion.LocallyConstantGluing₂.dnsPt d (LocalGlobalTorsion.LocallyConstantGluing₂.lcPair hΘ.2.1 hε) hg
  simp only [id, Prod.mk.injEq] at e
  rw [← e.1, ← e.2]
  obtain ⟨w, v, φ, ⟨hwB, -⟩, hφ, rfl⟩ := hi
  have hO : TameTaylorWilesSystems.Ov w v.P := ⟨v.2, v.3.symm⟩
  have hl : w ∉ UnitaryTraceFormula.ovP F l := fun h => hwB (hD.sub.2.2 h)
  obtain ⟨hU, hq⟩ := hun w hl
  have hv := (TameTaylorWilesSystems.T.rc F w v.P hO).2.2.2 φ hφ
  have n0 : TameTaylorWilesSystems.rc w v.P φ⁻¹ ≠ 0 := fun e => by
    rw [e, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm
  have hf : φ⁻¹ ∈ loc F v.P := inv_mem (LocalLiftingRing.B.frob_loc inferInstance hO.1 hφ)
  have hu : Valued.v (((Units.mk0 _ n0 : (Fv w)ˣ)) : Fv w) = Valued.v ((D.ϖ w : (Fv w)ˣ) : Fv w) := by
    rw [Units.val_mk0, hv]; exact (hD.unif w).symm
  have h1 := ModularityOverCMFields.CharacterValuesAtFrobenius.loc_eq cyc hU _ _ hu
  rw [Units.val_mk0] at h1
  have e1 : algebraMap (OE E') T.R (PolarisedDeformation.integralCyclotomicChar E' φ⁻¹) * (qw w : T.R) = 1 := by
    have := congrArg (algebraMap (OE E') T.R) (ModularityOverCMFields.CharacterValuesAtFrobenius.eps_q (E' := E') hO hl hφ)
    simpa using this
  rw [hΘ.2.2 w v.P φ⁻¹ hO hf n0, h1, hq, mul_comm]
  exact e1

theorem ellU_galois (hcft : RayClassGaloisCharacters) (hD : D.Ok) {c : Pc D E'} {ab} {w₀ : Pl F} {X : Finset (Pl F)}
    (h : c.IsUnramifiedTwistPiece ab w₀ X) (_hfd : FiniteDimensional ℚ_[l] E') :
    ∀ w ∈ UnitaryTraceFormula.ovP F l, w ≠ w₀ → w ≠ cP (E := F) w₀ → ∃ k ≤ 2, ∀ P, TameTaylorWilesSystems.Ov w P →
      ∀ g ∈ Ine P ⊓ Gal F, (c.ψ.loc w (TameTaylorWilesSystems.rc w P g) : c.T.R) * algebraMap _ c.T.R (PolarisedDeformation.integralCyclotomicChar E' g) ^ k = 1 := by
  intro w hw h0 h1
  obtain ⟨cyc, -, hun, hk⟩ := h.ellU
  obtain ⟨Θ, hΘ⟩ := hcft F c.T.R cyc h.fin
  obtain ⟨k, hk2, H⟩ := hk w hw h0 h1
  refine ⟨k, hk2, fun P hO g hg => ?_⟩
  have hl : g ∈ loc F P := TameTaylorWilesSystems.TameInertiaGenerator.W_loc hO (TameTaylorWilesSystems.TameInertiaGenerator.I_W hO hg)
  have hv := (TameTaylorWilesSystems.T.rc F w P hO).1 g hg
  have e := theta_eps hD h.fin cyc hun hΘ g hg.2
  rw [H _ hv, ← hΘ.2.2 w P g hO hl (ModularityOverCMFields.ArtinMapInertia.rc_ne hO hg), Units.val_pow_eq_pow_val, ← mul_pow, e, one_pow]
end LocalGlobalTorsion.T.UnramifiedTwistGalois
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open scoped Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedUntwistWeights
variable {l : ℕ} [Fact l.Prime]

theorem same_wt (hFL : TotallyRealModularity.FontaineLaffaille.FontaineLaffailleIrreducibleUnramified) {n h : ℕ} {E : Cf l} {k : Fld} {P : Ideal Zb} {ρb : Rep n (kl l)} {s₁ s₂ : Rep n (Ol l)}
    (hl : 4 * h + 7 ≤ l) (hat : At l k P) (hI : Ine P ≤ Gal k) (fE : FiniteDimensional ℚ_[l] E)
    (ov : Over E (loc k P) ρb) (L₁ : s₁ ∈ Lifts (loc k P) ρb) (L₂ : s₂ ∈ Lifts (loc k P) ρb)
    (b₁ : TameTaylorWilesSystems.Box n h k P s₁) (b₂ : TameTaylorWilesSystems.Box n h k P s₂) :
    ∃ μ : HodgeTateWeightFamily l, PadicHodge.D.dR n l k P s₁ μ ∧ PadicHodge.D.dR n l k P s₂ μ := by
  obtain ⟨E', hle, fE', hL, -⟩ := PolarisedDeformation.th2.exE E fE {(k, P)} (by simpa using hat.1) ∅ (by simp)
  have lar : Large E' k P := hL (k, P) (by simp)
  have ov' := ov.mono hle
  obtain ⟨R, ρu, U⟩ := LocalLiftingRing.univ_exists l n E' k P ρb fE' hat.1 hat.2.1 ov'
  have sit : PerfectRingCohomology.UniversalLiftingRingData k P E' ρb R ρu := ⟨hat, fE', lar, U⟩
  obtain ⟨J, qJ, -, ι, fι, μ, I, hI', hJ, -⟩ := PerfectRingCohomology.boxCrystallineQuotientExists_holds n l k P E' ρb R ρu h sit
  have good := goodLoc l k P Fact.out hat.1 hat.2.1
  obtain ⟨y₁, hy₁⟩ := LocalLiftingRing.A.alg.pt_ex fE' good U L₁
  obtain ⟨y₂, hy₂⟩ := LocalLiftingRing.A.alg.pt_ex fE' good U L₂
  let Z : Set (PolarisedDeformation.Pt R) := {y | ∃ σ, IsPt (loc k P) ρu (y : R.R →+* Ql l) σ ∧ TameTaylorWilesSystems.Box n h k P σ}
  have hG : PolarisedDeformation.IsGeometricallyIrreducibleSet R Z := hFL n h l E' k P ρb R ρu Z hl hat hI fE' U rfl ⟨y₁, s₁, hy₁, b₁⟩
  have hPr := PolarisedDeformation.ca1.van_prime hG
  have hJv : J ≤ PolarisedDeformation.van R Z := fun r hr => PolarisedDeformation.ca1.mem_van.2 fun y hy => by
    obtain ⟨σ, hσ, hb⟩ := hy
    exact (qJ.pts y σ hσ).2 hb hr
  obtain ⟨i, hi⟩ : ∃ i, I i ≤ PolarisedDeformation.van R Z := by
    have := Fintype.ofFinite ι
    have h0 : Finset.univ.inf I ≤ PolarisedDeformation.van R Z := by
      rw [Finset.inf_univ_eq_iInf, ← hJ]; exact hJv
    obtain ⟨i, -, h⟩ := (Ideal.IsPrime.inf_le' hPr).1 h0
    exact ⟨i, h⟩
  have a₁ := ((hI' i).pts y₁ s₁ hy₁).1 fun r hr => PolarisedDeformation.ca1.mem_van.1 (hi hr) y₁ ⟨s₁, hy₁, b₁⟩
  have a₂ := ((hI' i).pts y₂ s₂ hy₂).1 fun r hr => PolarisedDeformation.ca1.mem_van.1 (hi hr) y₂ ⟨s₂, hy₂, b₂⟩
  exact ⟨μ i, a₁.1, a₂.1⟩
end LocalGlobalTorsion.T.UnramifiedUntwistWeights
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedPiece
open LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem roots_j (hiw : GaloisInertiaSeparatedBlocks) (hL : ∀ v ∈ UnitaryTraceFormula.ovP F l, cP (E := F) v ≠ v)
    (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) {ρ : Rep 2 c.T.R} {Z Av : Finset (Pl F)} {χ : ∀ w : Pl F, Fv w → (OE E')ˣ}
    (d : GaloisFamilyData ι c w₀ X ρ Z Av χ) {w : Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) (hlP : (l : Zb) ∉ P) (hwY : w ∈ D.Y)
    (hθc : ∀ y, y ≠ 0 → d.θ.loc (cP (E := F) w) y = 1) {y₀ : Fv w} (hy₀ : Valued.v y₀ = 1)
    (hz : rs E' (d.θ.loc w y₀ : OE E') ≠ 1) (j : d.J) :
    ∀ g ∈ Ine P ⊓ Gal F, ∃ b₂ b₃ : Ol l, residue (Ol l) b₂ = 1 ∧ residue (Ol l) b₃ = 1 ∧ (d.r j g).val.charpoly =
      (Polynomial.X - C (toIntegersAlgClosure (d.θ.loc w (TameTaylorWilesSystems.rc w P g) : OE E') * d.σ j (D.d w 0 (TameTaylorWilesSystems.rc w P g)))) *
      (Polynomial.X - C (toIntegersAlgClosure (d.θ.loc w (TameTaylorWilesSystems.rc w P g) : OE E') * d.σ j (D.d w 1 (TameTaylorWilesSystems.rc w P g)))) *
      (Polynomial.X - C b₂) * (Polynomial.X - C b₃) := by
  have hok := hP.ok
  obtain ⟨-, hcw, hwl⟩ := hok.cj.2 w hwY
  obtain ⟨Pi, hcoh, hsi, hsph, -, hat, hss, -, hfr⟩ := d.gf.pi j
  obtain ⟨κ, yv, hκ, hy0, hyI, -⟩ := hat w hwY
  have hres : ∀ (v : Pl F) (i : Fin 2) (y : Fv v), Valued.v y = 1 → residue (Ol l) (d.σ j (D.d v i y)) = 1 :=
    fun v i y hy => res_d hok hP.pc.dia d.gf.fam j v i hy
  let ψ : Fin 4 → Fv w → Ql l := fun i => onU (iwahoriCharacterGL4 D d.θ (d.σ j) w κ i)
  have htame : ∀ i, TameTaylorWilesSystems.IsTameChar w (ψ i) := fun i => isTameChar_onUnits (fourCharacters_tame hok d.adm.tame (d.σ j) w κ hκ i)
  have hA : ∀ (z : Fv w), Valued.v z = 1 → ∀ i : Fin 2, ∃ a : Ol l,
      residue (Ol l) a = rs E' (d.θ.loc w z : OE E') ∧ a = toIntegersAlgClosure (d.θ.loc w z : OE E') * d.σ j (D.d w i z) := fun z hz' i =>
    ⟨_, by rw [map_mul, hres w i z hz', mul_one, residue_inclusion_eq_residue], rfl⟩
  have hB : ∀ (z : Fv w), Valued.v z = 1 → ∀ i : Fin 2, ∃ b : Ol l, residue (Ol l) b = 1 ∧ (b : Ql l) =
      ((((d.θ.loc _ (κ z) : (OE E')ˣ) : OE E') : Ql l) * d.σ j (D.d _ i (κ z)))⁻¹ := fun z hz' i => by
    have hκz : Valued.v (κ z) = 1 := by rw [hκ, hz']
    obtain ⟨b, hb, hbe⟩ := inv_res (hres _ i _ hκz)
    refine ⟨b, hb, ?_⟩
    rw [hθc _ (v_ne' hκz), hbe]
    simp
  have hψ0 : ∀ z, Valued.v z = 1 → ψ 0 z = ((toIntegersAlgClosure (d.θ.loc w z : OE E') * d.σ j (D.d w 0 z) : Ol l) : Ql l) := fun z hz' =>
    onUnits_apply_of_valued_eq_one _ hz'
  have hψ1 : ∀ z, Valued.v z = 1 → ψ 1 z = ((toIntegersAlgClosure (d.θ.loc w z : OE E') * d.σ j (D.d w 1 z) : Ol l) : Ql l) := fun z hz' =>
    onUnits_apply_of_valued_eq_one _ hz'
  have hψ2 : ∀ z, Valued.v z = 1 → ψ 2 z = ((((d.θ.loc _ (κ z) : (OE E')ˣ) : OE E') : Ql l) * d.σ j (D.d _ 1 (κ z)))⁻¹ :=
    fun z hz' => onUnits_apply_of_valued_eq_one _ hz'
  have hψ3 : ∀ z, Valued.v z = 1 → ψ 3 z = ((((d.θ.loc _ (κ z) : (OE E')ˣ) : OE E') : Ql l) * d.σ j (D.d _ 0 (κ z)))⁻¹ :=
    fun z hz' => onUnits_apply_of_valued_eq_one _ hz'
  have hnorm : ∀ i z, ‖ψ i z‖ ≤ 1 := by
    intro i z
    by_cases hz' : Valued.v z = 1
    · fin_cases i
      · show ‖ψ 0 z‖ ≤ 1
        rw [hψ0 z hz']; exact norm_coe_integer_le_one₂ _
      · show ‖ψ 1 z‖ ≤ 1
        rw [hψ1 z hz']; exact norm_coe_integer_le_one₂ _
      · show ‖ψ 2 z‖ ≤ 1
        obtain ⟨b, -, hb⟩ := hB z hz' 1
        rw [hψ2 z hz', ← hb]; exact norm_coe_integer_le_one₂ _
      · show ‖ψ 3 z‖ ≤ 1
        obtain ⟨b, -, hb⟩ := hB z hz' 0
        rw [hψ3 z hz', ← hb]; exact norm_coe_integer_le_one₂ _
    · have : ψ i z = 1 := if_neg hz'
      rw [this, norm_one]
  have hsep : ∀ i j' : Fin 4, i.val < 2 → 2 ≤ j'.val → ∃ z, Valued.v z = 1 ∧ ‖ψ i z - ψ j' z‖ = 1 := by
    have hlo : ∀ i : Fin 4, i.val < 2 → ∃ a : Ol l, residue (Ol l) a = rs E' (d.θ.loc w y₀ : OE E') ∧ ψ i y₀ = a := by
      intro i hi
      fin_cases i
      · obtain ⟨a, ha, e⟩ := hA y₀ hy₀ 0
        exact ⟨a, ha, by rw [e]; exact hψ0 y₀ hy₀⟩
      · obtain ⟨a, ha, e⟩ := hA y₀ hy₀ 1
        exact ⟨a, ha, by rw [e]; exact hψ1 y₀ hy₀⟩
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
    have hhi : ∀ i : Fin 4, 2 ≤ i.val → ∃ b : Ol l, residue (Ol l) b = 1 ∧ ψ i y₀ = b := by
      intro i hi
      fin_cases i
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
      · obtain ⟨b, hb, e⟩ := hB y₀ hy₀ 1
        exact ⟨b, hb, by rw [e]; exact hψ2 y₀ hy₀⟩
      · obtain ⟨b, hb, e⟩ := hB y₀ hy₀ 0
        exact ⟨b, hb, by rw [e]; exact hψ3 y₀ hy₀⟩
    intro i j' hi hj'
    obtain ⟨a, ha, ea⟩ := hlo i hi
    obtain ⟨b, hb, eb⟩ := hhi j' hj'
    exact ⟨y₀, hy₀, by rw [ea, eb]; exact nrm_one (by rw [ha, hb]; exact hz)⟩
  have hmem : yv ∈ TameTaylorWilesSystems.Iso (Pi.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.chB w (fun i => i.val) fun i z => ι (ψ i z)) :=
    (TameTaylorWilesSystems.IwahoriCharacters.mem_Iso _).2 fun u hu => by
      rw [← borelCharacter_congr_on_iwahori (χ := fun i z => ι (iwahoriCharacterGL4 D d.θ (d.σ j) w κ i z)) (fun i y hy => by
        show _ = ι (onU _ y)
        rw [onUnits_apply_of_valued_eq_one _ hy]) hu]
      exact (TameTaylorWilesSystems.IwahoriCharacters.mem_Iso _).1 hyI u hu
  have hIso : TameTaylorWilesSystems.Iso (Pi.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.chB w (fun i => i.val) fun i z => ι (ψ i z)) ≠ ⊥ := fun hb => by
    rw [hb] at hmem; exact hy0 ((Submodule.mem_bot _).1 hmem)
  have hS : ∃ S : Finset (Pl F), ∀ v ∉ S, (Pi.loc v).Sph := ⟨D.Y ∪ X ∪ d.R ∪ {w₀, cP (E := F) w₀}, fun v hv => by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hv
    exact hsph v (by simp [h1, h2, h3]) h4 h5⟩
  have hC := hiw l ι F Pi (d.r j) w P ψ (by have := hP.big; omega) hP.res.bs.1 hP.res.bs.2.1
    hL hcoh hsi hS ⟨d.gf.fam.rep j, hss, hfr⟩ hO hlP hcw (hok.q w hwY) htame hnorm hsep hIso
  intro g hg
  have hv := (TameTaylorWilesSystems.T.rc F w P hO).1 g hg
  obtain ⟨b₂, hb₂, e₂⟩ := hB _ hv 1
  obtain ⟨b₃, hb₃, e₃⟩ := hB _ hv 0
  refine ⟨b₂, b₃, hb₂, hb₃, ?_⟩
  refine charpoly_eq_prod_four_of_gen (r := d.r j) (a := ![_, _, b₂, b₃]) ((hC g hg).trans (Finset.prod_congr rfl fun i _ => ?_))
  fin_cases i
  · show _ - C (ψ 0 _) = _
    rw [hψ0 _ hv]; rfl
  · show _ - C (ψ 1 _) = _
    rw [hψ1 _ hv]; rfl
  · show _ - C (ψ 2 _) = _
    rw [hψ2 _ hv, ← e₂]; rfl
  · show _ - C (ψ 3 _) = _
    rw [hψ3 _ hv, ← e₃]; rfl

end LocalGlobalTorsion.T.UnramifiedPiece
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedPiece
open LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem ih_step (hih2 : IhOf2) (hiw : GaloisInertiaSeparatedBlocks) (hL : ∀ v ∈ UnitaryTraceFormula.ovP F l, cP (E := F) v ≠ v)
    (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) {ρ : Rep 2 c.T.R} {Zc Z Av : Finset (Pl F)} {χ : ∀ w : Pl F, Fv w → (OE E')ˣ}
    (hco : CoreOut ι ρb c w₀ X ρ Zc) (d : GaloisFamilyData ι c w₀ X ρ Z Av χ) {w : Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P)
    (hlP : (l : Zb) ∉ P) (hwY : w ∈ D.Y) (hwX : w ∉ X) (hθc : ∀ y, y ≠ 0 → d.θ.loc (cP (E := F) w) y = 1)
    {y₀ : Fv w} (hy₀ : Valued.v y₀ = 1) (hz : rs E' (d.θ.loc w y₀ : OE E') ≠ 1)
    (hρ1 : ∀ g ∈ Ine P ⊓ Gal F, ρb g = 1) {g : G} (hg : g ∈ Ine P ⊓ Gal F)
    (hzg : rs E' (d.θ.loc w (TameTaylorWilesSystems.rc w P g) : OE E') ≠ 1) :
    (ρ g).val.charpoly = (Polynomial.X - C (c.ev (D.s (D.d w 0 (TameTaylorWilesSystems.rc w P g))))) *
      (Polynomial.X - C (c.ev (D.s (D.d w 1 (TameTaylorWilesSystems.rc w P g))))) := by
  have hok := hP.ok
  obtain ⟨-, -, hwl⟩ := hok.cj.2 w hwY
  have hv := (TameTaylorWilesSystems.T.rc F w P hO).1 g hg
  set c0 : (OE E')ˣ := d.θ.loc w (TameTaylorWilesSystems.rc w P g) with hc0
  have hl : g ∈ loc F P := ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
  have hΘ : ((d.Θ g : c.T.Rˣ) : c.T.R) = algebraMap _ _ (c0 : OE E') := by
    rw [d.gf.art.2.2 w P g hO hl (v_ne hv), Pc.eta, hP.pc.unr w hwX hwl _ hv, one_mul]; rfl
  have hF := fam_sub d.gf.fam (fun i : Fin 2 => D.d w i (TameTaylorWilesSystems.rc w P g)) (fun _ => (c0 : OE E'))
  have hC := hih2 l E' F c.T (Fin 2) d.J _ d.t d.r _ (twistAux₂ d.Θ ρ) (conjugateTwistBlock d.s d.Θ d.e ρ) g (fun i => i) 1 (std hP) hF
    d.blk hg.2 (fun j => by
      obtain ⟨b₂, b₃, h2, h3, e⟩ := roots_j hiw hL hP d hO hlP hwY hθc hy₀ hz j g hg
      exact ⟨b₂, b₃, h2, h3, e⟩)
    (fun i j => by
      rw [map_mul, residue_inclusion_eq_residue, res_d hok hP.pc.dia d.gf.fam j w i hv, mul_one]; exact hzg)
    (fun o ho => by
      refine isUnit_charpoly_eval_of_residue_eq_one (c := rs E' (c0 : OE E')) ?_ (by rw [LocalLiftingRing.A.residueMap_algebraMap₃, ho]) hzg
      rw [val_twist_eq_smul₂, matrixReduction_smul₂, matrixReduction_eq_of_isLift hco.lift hg.2, hρ1 g hg, hΘ, LocalLiftingRing.A.residueMap_algebraMap₃, Units.val_one])
  rw [val_twist_eq_smul₂, hΘ] at hC
  exact charpoly_eq_of_charpoly_smul_eq _ (c0.isUnit.map _) hC

end LocalGlobalTorsion.T.UnramifiedPiece
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedPiece
open LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem ih (hadm : AdmExU) (hgf : GaloisFamilyExistsUnramified) (hq : QuoOf) (hih2 : IhOf2) (hiw : GaloisInertiaSeparatedBlocks)
    (hL : ∀ v ∈ UnitaryTraceFormula.ovP F l, cP (E := F) v ≠ v) {ρ : Rep 2 c.T.R} {Zc : Finset (Pl F)}
    (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) (hY : PcY D E') (hco : CoreOut ι ρb c w₀ X ρ Zc) (hXB : Disjoint X D.B)
    (hZB : Disjoint Zc D.B) :
    ∀ w ∈ D.Y, (∀ P, TameTaylorWilesSystems.Ov w P ∨ TameTaylorWilesSystems.Ov (cP (E := F) w) P → ∀ g ∈ loc F P, ρb g = 1) →
      (∃ n : ℕ, n.Prime ∧ n ≠ l ∧ 2 < n ∧ qw w ≡ 1 [MOD n]) → ∀ P, TameTaylorWilesSystems.Ov w P →
      Ihc F P ρ (fun g => c.ev (D.s (D.d w 0 (TameTaylorWilesSystems.rc w P g)))) fun g => c.ev (D.s (D.d w 1 (TameTaylorWilesSystems.rc w P g))) := by
  intro w hwY hρb ⟨n, hnp, hnl, h2n, hqn⟩ P hO
  have hok := hP.ok
  obtain ⟨hwcY, hcw, hwl⟩ := hok.cj.2 w hwY
  obtain ⟨-, hcwc, hwcl⟩ := hok.cj.2 _ hwcY
  have hlP : (l : Zb) ∉ P := fun h => hwl (mem_placesOver_of_liesOver hO h)
  have hB : ∀ v ∈ ({w, cP (E := F) w} : Finset (Pl F)), v ∈ D.B := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hok.sub.2.1 hwY
    · exact hok.sub.2.1 hwcY
  have hwX : w ∉ X := fun h => Finset.disjoint_left.1 hXB h (hB w (by simp))
  obtain ⟨ζ, hζ⟩ := hY w hwY n hnp hnl h2n hqn
  have : NeZero n := ⟨hnp.ne_zero⟩
  have : Fact n.Prime := ⟨hnp⟩
  have : Fact (1 < n) := ⟨hnp.one_lt⟩
  have hq1 : 1 ≤ qw w := by
    rcases Nat.eq_zero_or_pos (qw w) with h | h
    · rw [h] at hqn
      have := (Nat.modEq_zero_iff_dvd.1 hqn.symm)
      exact absurd (Nat.dvd_one.1 this) hnp.one_lt.ne'
    · exact h
  have hdiv : n ∣ qw w - 1 := (Nat.modEq_iff_dvd' hq1).1 hqn.symm
  obtain ⟨lg, hadd, hone, hsurj⟩ := TameTaylorWilesSystems.TaylorWilesLevels.tameLog F w n hnp.pos hdiv
  let uz : (OE E')ˣ := (hζ.isUnit hnp.ne_zero).unit
  have huz : (uz : OE E') = ζ := (hζ.isUnit hnp.ne_zero).unit_spec
  have hun : uz ^ n = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, huz, hζ.pow_eq_one, Units.val_one])
  have hϖ := hok.unif w
  obtain ⟨d⟩ := run hadm hgf hq hP hco {w, cP (E := F) w} (Zc ∪ D.Y) (tameCharacterOfLogarithm w (D.ϖ w) n uz lg)
    (Finset.disjoint_left.2 fun v hv hvX => Finset.disjoint_left.1 hXB hvX (hB v hv))
    (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hwl
      · exact hwcl)
    (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hcw
      · exact hcwc)
    (fun v _ => ⟨n, hnp, by omega, hnl, chiR_mul_and_eq_one_near_one w hϖ n uz hun lg hadd hone v⟩)
    Finset.subset_union_left Finset.subset_union_right
    (fun v hv => ⟨fun h => Finset.disjoint_left.1 hZB hv (hB v h), fun h => Finset.disjoint_left.1 hZB hv (by
      have := hok.cj.1 _ (hB _ h)
      rwa [show cP (E := F) (cP (E := F) v) = v from AutomorphyLiftingStatement.cPl_cPl v] at this)⟩)
  have hθc : ∀ y, y ≠ 0 → d.θ.loc (cP (E := F) w) y = 1 := fun y hy =>
    (d.pres _ (by simp) y hy).trans (tameCharacterOfLogarithm_of_ne _ n uz lg hcw y)
  obtain ⟨y₀, hy₀, hly⟩ := hsurj 1
  have hθ0 : d.θ.loc w y₀ = uz := by
    rw [d.pres w (by simp) y₀ (v_ne' hy₀), tameCharacterOfLogarithm_self, sU_eq_self_of_valuation_eq_one _ hy₀, hly, ZMod.val_one, pow_one]
  have hzne : rs E' ζ ≠ 1 := residue_primitiveRoot_ne_one hnp hnl hζ
  have hz : rs E' (d.θ.loc w y₀ : OE E') ≠ 1 := by rw [hθ0, huz]; exact hzne
  have hrc := TameTaylorWilesSystems.T.rc F w P hO
  obtain ⟨h, hhl, hhr, hhI, -⟩ := hrc.2.1 (Units.mk0 y₀ (v_ne' hy₀))
  have hh : h ∈ Ine P ⊓ Gal F := ⟨hhI hy₀, hhl.2⟩
  have hρ1 : ∀ g ∈ Ine P ⊓ Gal F, ρb g = 1 := fun g hg =>
    hρb P (Or.inl hO) g ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
  have hfin := hP.pc.fin
  have hmr : mr c.T (ρ h).val = 1 := by rw [matrixReduction_eq_of_isLift hco.lift hh.2, hρ1 h hh, Units.val_one]
  have hd : ∀ (k : Fin 2), LocalLiftingRing.A.rr c.T (c.ev (D.s (D.d w k y₀))) = 1 := fun k => by
    rw [residueMap_eq_of_isResidue (hP.pc.dia _), hok.one w k y₀ hy₀]
  obtain ⟨b₁, e₁⟩ := pow_l2 c.T hfin hmr
  obtain ⟨b₂, e₂⟩ := pow_l1 c.T hfin (hd 0)
  obtain ⟨b₃, e₃⟩ := pow_l1 c.T hfin (hd 1)
  set N := l ^ (b₁ + b₂ + b₃) with hN
  have f₁ : (ρ h).val ^ N = 1 := by
    rw [hN, show b₁ + b₂ + b₃ = b₁ + (b₂ + b₃) by ring, pow_add, pow_mul, e₁, one_pow]
  have f₂ : c.ev (D.s (D.d w 0 y₀)) ^ N = 1 := by
    rw [hN, show b₁ + b₂ + b₃ = b₂ + (b₁ + b₃) by ring, pow_add, pow_mul, e₂, one_pow]
  have f₃ : c.ev (D.s (D.d w 1 y₀)) ^ N = 1 := by
    rw [hN, show b₁ + b₂ + b₃ = b₃ + (b₁ + b₂) by ring, pow_add, pow_mul, e₃, one_pow]
  have hρN : ρ (h ^ N) = 1 := by
    rw [hom_pow hco.lift.hom (hom_one' hco.lift.hom) hh.2 N]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, f₁, Units.val_one])
  have hW : h ∈ (TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt hO).W := TameTaylorWilesSystems.ParahoricReciprocityLemmas.mem_of_ne hO (by rw [hhr]; exact v_ne' hy₀)
  have hrcN : TameTaylorWilesSystems.rc w P (h ^ N) = y₀ ^ N := by rw [TameTaylorWilesSystems.TameInertiaGenerator.rc_pow hO hW N, hhr]; rfl
  have hhN : h ^ N ∈ Ine P ⊓ Gal F := pow_mem hh N
  have hvN := (tame_pow (hok.tame w 0) hy₀ N).1
  have hdN : ∀ k : Fin 2, c.ev (D.s (D.d w k (y₀ ^ N))) = 1 := fun k => by
    rw [(tame_pow (hok.tame w k) hy₀ N).2, map_pow, map_pow]
    fin_cases k
    · exact f₂
    · exact f₃
  have hzN : rs E' ζ ^ N ≠ 1 := fun e => by
    have ho : orderOf (rs E' ζ) = n := orderOf_eq_prime (by rw [← map_pow, hζ.pow_eq_one, map_one]) hzne
    have h1 : n ∣ l ^ (b₁ + b₂ + b₃) := ho ▸ orderOf_dvd_of_pow_eq_one e
    exact hnl ((Nat.prime_dvd_prime_iff_eq hnp Fact.out).1 (hnp.dvd_of_dvd_pow h1))
  intro g hg
  have hvg := hrc.1 g hg
  by_cases hg1 : rs E' (d.θ.loc w (TameTaylorWilesSystems.rc w P g) : OE E') = 1
  · have hgN : g * h ^ N ∈ Ine P ⊓ Gal F := mul_mem hg hhN
    have e1 : TameTaylorWilesSystems.rc w P (g * h ^ N) = TameTaylorWilesSystems.rc w P g * y₀ ^ N := by
      rw [(hrc.2.2.1 g _ (v_ne hvg) (by rw [hrcN]; exact v_ne hvN)).1, hrcN]
    have hz' : rs E' (d.θ.loc w (TameTaylorWilesSystems.rc w P (g * h ^ N)) : OE E') ≠ 1 := by
      rw [e1, loc_mul _ w (v_ne hvg) (v_ne hvN), loc_pow _ w (v_ne' hy₀), hθ0, Units.val_mul, map_mul, hg1, one_mul,
        Units.val_pow_eq_pow_val, map_pow, huz]
      exact hzN
    have hs := ih_step hih2 hiw hL hP hco d hO hlP hwY hwX hθc hy₀ hz hρ1 hgN hz'
    have e2 : (ρ (g * h ^ N)).val = (ρ g).val := by
      rw [hco.lift.hom g hg.2 _ hhN.2, hρN, mul_one]
    have e3 : ∀ k : Fin 2, c.ev (D.s (D.d w k (TameTaylorWilesSystems.rc w P (g * h ^ N)))) = c.ev (D.s (D.d w k (TameTaylorWilesSystems.rc w P g))) := fun k => by
      rw [e1, (hok.tame w k).2.1 _ _ hvg hvN, map_mul, map_mul, hdN k, mul_one]
    rw [e2, e3 0, e3 1] at hs
    exact hs
  · exact ih_step hih2 hiw hL hP hco d hO hlP hwY hwX hθc hy₀ hz hρ1 hg hg1

end LocalGlobalTorsion.T.UnramifiedPiece
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedPiece
open LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem wt_nu {P : Ideal Zb} {k : ℕ} (fd : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    {χ : G → (Ol l)ˣ} (hc : TensorProductLifting.IsCh (loc F P) χ)
    (hi : ∀ g ∈ Ine P ⊓ Gal F, χ g = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-(k : ℤ))) :
    PadicHodge.cris 1 l F P (WeilDeligneTheory.r1 χ) ∧ PadicHodge.deRhamWithHodgeTateWeights 1 l F P (WeilDeligneTheory.r1 χ) fun _ => {(k : ℤ)} := by
  obtain ⟨c, d⟩ := AutomorphicRepresentationsGL.LB.cyclotomicPowRep_crystalline_deRham PadicHodge.padicHodgeFacts_holds fd (-(k : ℤ)) hP hl
  have t : LocalLiftingRing.At l F P := ⟨fd, hP, hl⟩
  have := PadicHodge.laws'.ine 1 l F P (fun _ => χ) (fun _ g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-(k : ℤ))) t (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => hc)
    (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => WeilDeligneTheory.A.isWeilCharacter_zpow WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter _) (fun _ g hg => hi g hg) c
  have h2 := this.2 _ d
  simp only [neg_neg] at h2
  exact ⟨this.1, h2⟩

theorem crystallineLiftsWeightsIn_twist {k : Fld} {P : Ideal Zb} {c : ℕ} (hc : c ≤ 2) (hat : LocalLiftingRing.At l k P) {ν : G → (Ol l)ˣ}
    {s₀ s₁ : Rep 2 (Ol l)} (cν : PadicHodge.cris 1 l k P (WeilDeligneTheory.r1 ν)) (dν : PadicHodge.deRhamWithHodgeTateWeights 1 l k P (WeilDeligneTheory.r1 ν) fun _ => {(c : ℤ)})
    (c₀ : PadicHodge.cris 2 l k P s₀) (d₀ : PadicHodge.deRhamWithHodgeTateWeights 2 l k P s₀ fun _ => {0, 1})
    (e : ∀ g ∈ AutomorphyLiftingStatement.loc k P, (s₁ g).val = (ν g : Ol l) • (s₀ g).val) :
    CrystallineLiftsWeightsIn 2 3 k P {(c : ℤ), (c : ℤ) + 1} s₁ := by
  obtain ⟨c', d⟩ := CrystallineUntwisting.crystalline_deRham_twist hat cν c₀ e d₀ dν
  have hm : ∀ a, a ∈ (({0, 1} : Multiset ℤ).bind fun x => ({(c : ℤ)} : Multiset ℤ).map (x + ·)) →
      a = c ∨ a = c + 1 := by
    intro a ha
    simp [Multiset.insert_eq_cons] at ha
    omega
  refine ⟨⟨c', _, d, fun j _ a ha => ?_⟩, _, d, fun j _ a ha => ?_⟩
  · rcases hm a ha with rfl | rfl <;> constructor <;> omega
  · rcases hm a ha with rfl | rfl <;> simp

theorem deRham_twist_weights {k : Fld} {P : Ideal Zb} {c : ℕ} (hat : LocalLiftingRing.At l k P) {ν : G → (Ol l)ˣ}
    {s₀ s₁ : Rep 2 (Ol l)} (cν : PadicHodge.cris 1 l k P (WeilDeligneTheory.r1 ν)) (dν : PadicHodge.deRhamWithHodgeTateWeights 1 l k P (WeilDeligneTheory.r1 ν) fun _ => {(c : ℤ)})
    (c₀ : PadicHodge.cris 2 l k P s₀) (d₀ : PadicHodge.deRhamWithHodgeTateWeights 2 l k P s₀ fun _ => {0, 1})
    (e : ∀ g ∈ AutomorphyLiftingStatement.loc k P, (s₁ g).val = (ν g : Ol l) • (s₀ g).val) :
    PadicHodge.deRhamWithHodgeTateWeights 2 l k P s₁ fun _ => {(c : ℤ), (c : ℤ) + 1} := by
  obtain ⟨-, d⟩ := CrystallineUntwisting.crystalline_deRham_twist hat cν c₀ e d₀ dν
  have h : (({0, 1} : Multiset ℤ).bind fun x => ({(c : ℤ)} : Multiset ℤ).map (x + ·)) = {(c : ℤ), (c : ℤ) + 1} := by
    simp [Multiset.insert_eq_cons, add_comm]
  simp only [h] at d
  exact d

theorem eta_alg (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) (θ : RC F (OE E')) {w : Pl F} {y : Fv w} (hy : y ≠ 0) :
    ∃ o : OE E', ((c.eta θ w y : c.T.Rˣ) : c.T.R) = algebraMap _ _ o := by
  obtain ⟨o, -, h, -⟩ := psi_o hP hy
  exact ⟨o * θ.loc w y, by rw [Pc.eta, Units.val_mul, h, map_mul]; rfl⟩

theorem rc_frob {w : Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) {φ : G} (hφ : IsFrob F P φ) : TameTaylorWilesSystems.rc w P φ ≠ 0 := by
  have hW : φ ∈ (WeilDeligneTheory.Pt.mk F inferInstance w P hO.1 hO.2).W := WeilDeligneTheory.mem_weilGroup_of_isFrob hφ
  have e : TameTaylorWilesSystems.rc w P φ = ((WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.Pt.mk F inferInstance w P hO.1 hO.2) ⟨φ, hW⟩ : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) := by
    simp [TameTaylorWilesSystems.rc, hO, WeilDeligneTheory.subgroupExtendByZero₃, hW]
  rw [e]; exact Units.ne_zero _

theorem theta_val (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) {θ : RC F (OE E')} {Θ : G → c.T.Rˣ} (art : IsArtinGaloisCharacter F Θ (c.eta θ))
    {w : Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) :
    ∀ g ∈ loc F P, ∃ o : OE E', (Θ g : c.T.R) = algebraMap _ _ o := by
  have hF : FiniteDimensional ℚ F := inferInstance
  have := hO.1
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have hf := LocalLiftingRing.B.frob_loc hF hO.1 hφ
  have hΘ : IsHom (loc F P) Θ := fun a ha c hc => art.1 a ha.2 c hc.2
  have at_ne : ∀ g ∈ loc F P, TameTaylorWilesSystems.rc w P g ≠ 0 → ∃ o : OE E', (Θ g : c.T.R) = algebraMap _ _ o := fun g hg h0 => by
    rw [art.2.2 w P g hO hg h0]; exact eta_alg hP θ h0
  obtain ⟨oφ, hoφ⟩ := at_ne φ hf (rc_frob hO hφ)
  obtain ⟨N, fN, hN⟩ := art.2.1
  intro g hg
  obtain ⟨a, σ, v, s1, s2, s3, rfl⟩ := (LocalLiftingRing.unr F P φ hF hO.1 hφ).1 N fN g hg
  have Θv : Θ v = 1 := by
    have := hN 1 (one_mem _) v s2.2 s3
    rwa [one_mul, hΘ.one] at this
  have m1 := LocalLiftingRing.B.mem_loc_of_mem_inertia s1
  obtain ⟨oσ, hoσ⟩ := at_ne σ m1 (v_ne ((TameTaylorWilesSystems.T.rc F w P hO).1 σ s1))
  refine ⟨oσ * oφ ^ a, ?_⟩
  rw [hΘ _ (mul_mem m1 (pow_mem hf a)) _ s2, hΘ _ m1 _ (pow_mem hf a), hΘ.pow hf, Θv, mul_one, Units.val_mul,
    Units.val_pow_eq_pow_val, hoσ, hoφ, map_mul, map_pow]

theorem theta_mul_epsO_pow_eq_one_on_inertia {θ : RC F (OE E')} {Θ : G → c.T.Rˣ} (art : IsArtinGaloisCharacter F Θ (c.eta θ)) {w : Pl F} {P : Ideal Zb}
    (hO : TameTaylorWilesSystems.Ov w P) (hθ : θ.Unr w) {k : ℕ}
    (hk : ∀ P, TameTaylorWilesSystems.Ov w P → ∀ g ∈ Ine P ⊓ Gal F,
      (c.ψ.loc w (TameTaylorWilesSystems.rc w P g) : c.T.R) * algebraMap _ c.T.R (PolarisedDeformation.integralCyclotomicChar E' g) ^ k = 1) :
    ∀ g ∈ Ine P ⊓ Gal F, (Θ g : c.T.R) * algebraMap _ c.T.R (PolarisedDeformation.integralCyclotomicChar E' g) ^ k = 1 := by
  intro g hg
  have hv := (TameTaylorWilesSystems.T.rc F w P hO).1 g hg
  rw [art.2.2 w P g hO (LocalLiftingRing.B.mem_loc_of_mem_inertia hg) (v_ne hv), Pc.eta, hθ _ hv, map_one, mul_one]
  exact hk P hO g hg

theorem cov_exact {k : Fld} {P : Ideal Zb} {T : CompleteNoetherianLocalAlgebra E'} {ρb' : Rep 2 (kl l)} {ρ' : Rep 2 T.R} {S : Set ℤ}
    {s₁ : Rep 2 (Ol l)} {m : Multiset ℤ} (hl : 4 * 3 + 7 ≤ l) (hat : At l k P) (hI : Ine P ≤ Gal k)
    (fE : FiniteDimensional ℚ_[l] E') (ls : s₁ ∈ Lifts (loc k P) ρb') (b₁ : TameTaylorWilesSystems.Box 2 3 k P s₁)
    (d₁ : PadicHodge.D.dR 2 l k P s₁ fun _ => m) (hc : Cov (loc k P) ρb' (CrystallineLiftsWeightsIn 2 3 k P S) T ρ') :
    Cov (loc k P) ρb' (fun s => TameTaylorWilesSystems.Box 2 3 k P s ∧ PadicHodge.D.dR 2 l k P s fun _ => m) T ρ' := by
  obtain ⟨Cc, f, σ', sf, fin, L, pf, rd, pts⟩ := hc
  refine ⟨Cc, f, σ', sf, fin, L, pf, rd, fun y s hp => ?_⟩
  have b := (pts y s hp).1
  have lp := LocalLiftingRing.A.alg.pt_lift fE L hp
  obtain ⟨μ, e1, e2⟩ := UnramifiedUntwistWeights.same_wt TotallyRealModularity.FontaineLaffaille.fontaineLaffaille_irreducible_unramified hl hat hI fE (IsLift.over L) lp ls b b₁
  exact ⟨b, (PadicHodge.laws'.uniq 2 l k P s μ _ hat lp.1 e1).2 fun j hj =>
    (PadicHodge.laws'.uniq 2 l k P s₁ μ _ hat ls.1 e2).1 d₁ j hj⟩

theorem conjPlace_ne_of_largeUnramifiedSplitPrime {C : ℕ} (hL : ModularityOverCMFields.LargeUnramifiedSplitPrime C l F) {v : Pl F} (hv : v ∈ UnitaryTraceFormula.ovP F l) : cP (E := F) v ≠ v := by
  obtain ⟨P, o⟩ := QuaternionJacquetLanglands.UnitaryDatumLevels.exists_prime_over_place₃ v
  have hlP : (l : Zb) ∈ P := by
    have h : (l : 𝓞 F) ∈ v.asIdeal := hv
    rw [← o.2, Ideal.under_def, Ideal.mem_comap, map_natCast] at h
    exact h
  exact (QuaternionJacquetLanglands.UnitaryDatumLevels.spl_iff o).1 (hL.spl P o.1 hlP)

end LocalGlobalTorsion.T.UnramifiedPiece
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedPiece
open LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem fl (hadm : AdmExU) (hgf : GaloisFamilyExistsUnramified) (hq : QuoOf) (hflt : TorsionFontaineLaffailleUnramified) (hpsi : LocalTwistCharacterCrystalline) (hfltw : FontaineLaffailleUntwistCover) (hcrw : Crystallinity.CrW)
    (hcft : RayClassGaloisCharacters) {C : ℕ} {ρ : Rep 2 c.T.R} {Zc : Finset (Pl F)} (hL : ModularityOverCMFields.LargeUnramifiedSplitPrime C l F) (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X)
    (hco : CoreOut ι ρb c w₀ X ρ Zc) (hXB : Disjoint X D.B) :
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → (∀ w, TameTaylorWilesSystems.Ov w P → w ≠ w₀ ∧ w ≠ cP (E := F) w₀) →
      Cov (loc F P) ρb (fun s => TameTaylorWilesSystems.Box 2 1 F P s ∧ PadicHodge.D.dR 2 l F P s fun _ => {0, 1}) c.T ρ := by
  intro P hPm hlP hw
  obtain ⟨w, hO⟩ : ∃ w : Pl F, TameTaylorWilesSystems.Ov w P := ⟨_, TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hPm⟩
  have hwl := mem_placesOver_of_liesOver (l := l) hO hlP
  obtain ⟨hw0, hw0'⟩ := hw w hO
  obtain ⟨d⟩ := run hadm hgf hq hP hco ∅ (Zc ∪ D.Y) (fun _ _ => 1) (by simp) (by simp) (by simp) (by simp)
    Finset.subset_union_left Finset.subset_union_right (by simp)
  have hok := hP.ok
  have hwX : w ∉ X := fun h => Finset.disjoint_left.1 hXB h (hok.sub.2.2 hwl)
  have hwY : w ∉ D.Y := fun h => (hok.cj.2 w h).2.2 hwl
  have hwR : w ∉ d.R := fun h => (d.adm.cj w h).2.2.1 hwl
  have hwall : w ∉ D.Y ∪ X ∪ d.R := by simp [hwY, hwX, hwR]
  have hine : Ine P ≤ Gal F := hL.unr P hPm hlP
  have hat : At l F P := ⟨inferInstance, hPm, hlP⟩
  have hstd := std hP
  have hle : loc F P ≤ Gal F := inf_le_right
  have hbox : ∀ j, IsRep (loc F P) (d.r j) ∧ TameTaylorWilesSystems.Box 4 3 F P (d.r j) := fun j => by
    obtain ⟨Pi, hcoh, -, hsph, -, -, hss, -, hfr⟩ := d.gf.pi j
    refine ⟨isRep_mono hle (d.gf.fam.rep j), ?_⟩
    have hcof : ∀ᶠ v in Filter.cofinite, ∀ o : UnitarySimilitudeShimura.Over F v,
        UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F o.P (d.r j) (UnitaryTraceFormula.NormalizedHeckePolynomial (3 + 1) v (AutomorphicTensorProduct.sat (Pi.loc v))) := by
      rw [Filter.eventually_cofinite]
      refine Set.Finite.subset ((UnitaryTraceFormula.AttachedGaloisRepresentation.finite_placesOver₄ (k := F) (p := l)).union
        (Finset.finite_toSet (D.Y ∪ X ∪ d.R ∪ {w₀, cP (E := F) w₀}))) ?_
      intro v hv
      by_contra hcon
      apply hv
      intro o
      simp only [Set.mem_union, Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hcon
      obtain ⟨h1, ⟨⟨h2, h3⟩, h4⟩, h5, h6⟩ := hcon
      exact hfr v o h1 (hsph v (by simp [h2, h3, h4]) h5 h6)
    exact box_of_boxW (hcrw F l ι 3 Pi 0 (d.r j) (by norm_num) (racsdc_of hcoh) hcoh.2.2 (d.gf.fam.rep j) hss
      (residually_multiplicity_free_of_blocks hstd d.gf.fam d.blk j) hcof w ⟨P, hPm, hO.2.symm⟩ hwl (hsph w hwall hw0 hw0'))
  obtain ⟨k, hk2, hk⟩ := UnramifiedTwistGalois.ellU_galois hcft hP.ok hP.pc hP.fd w hwl hw0 hw0'
  obtain ⟨ψ, ψ₁, hψr, hψg, hψb, hΘ, hψi⟩ := hpsi l E' F c.T d.Θ P k hP.fd hP.pc.fin hPm hlP hine hk2 d.gf.art.1
    d.gf.art.2.1 (theta_val hP d.gf.art hO) (theta_mul_epsO_pow_eq_one_on_inertia d.gf.art hO (d.adm.unr w hwR) hk)
  let ν : G → (Ol l)ˣ := fun g => Units.map (coefficientRingInclusion₂ E').toMonoidHom (ψ g)
  have e1 : ψ₁ = WeilDeligneTheory.r1 ν := by
    funext g
    apply Units.ext
    ext i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    refine (hψg g).trans ?_
    simp only [TensorProductLifting.dg, Matrix.diagonal_apply_eq]
    rfl
  subst e1
  have ch := WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 hψr
  have hν : ∀ g ∈ Ine P ⊓ Gal F, ν g = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-(k : ℤ)) := fun g hg => by
    have h1 : ν g * WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ k = 1 := Units.ext (Subtype.ext (by
      have := hψi g hg
      rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter] at this
      simp [ν, coefficientRingInclusion₂]
      exact this))
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left h1
  obtain ⟨cν, dν⟩ := wt_nu inferInstance hPm hlP ch hν
  obtain ⟨s, hs, bs, ds⟩ := hP.res.fl P hPm hlP
  have hlift : IsLift E' (loc F P) ρb (maximalIdeal c.T.R) ρ := isLift_mono hle hco.lift
  have hlt := isLift_twist ψ hlift (fun a ha b hb => d.gf.art.1 a (hle ha) b (hle hb)) (lc_mono hle d.gf.art.2.1) hΘ
  have bS : CrystallineLiftsWeightsIn 2 3 F P {(k : ℤ), (k : ℤ) + 1} (twistAux₂ ν s) := crystallineLiftsWeightsIn_twist hk2 hat cν dν bs.1 ds fun g _ => rfl
  have ls : twistAux₂ ν s ∈ Lifts (loc F P) (twistAux₂ (fun g => Units.map (rs E').toMonoidHom (ψ g)) ρb) :=
    ⟨bS.1.1.1.2.2.2, fun g hg => by
      apply Units.ext
      ext i j
      have e : (twistAux₂ (fun g => Units.map (rs E').toMonoidHom (ψ g)) ρb g).val i j = rs E' (ψ g) * (ρb g).val i j := rfl
      rw [e, ← hs.2 g hg]
      exact map_mul (residue (Ol l)) (ν g : Ol l) ((s g).val i j)⟩
  have := d.gf.fam.fin
  have hcov := hflt l E' F c.T 4 2 3 d.J d.r P _ (twistAux₂ d.Θ ρ) (twistAux₂ ν s) {(k : ℤ), (k : ℤ) + 1} hstd
    (by have := hP.big; omega) hat hine hbox hlt (quo_empty hle d.quo) ls bS
  have hcov' := cov_exact (by have := hP.big; omega) hat hine hP.fd ls bS.1
    (deRham_twist_weights hat cν dν bs.1 ds fun g _ => rfl) hcov
  refine hfltw l E' F c.T P ρb _ ρ ψ (WeilDeligneTheory.r1 ν) k hstd hat hψr hψg hψb hψi hlift (fun g => rfl)
    (cov_congr (fun g hg => Units.ext ?_) hcov')
  rw [val_twist_eq_smul₂, val_twist_eq_smul₂, hΘ g hg]; rfl

end LocalGlobalTorsion.T.UnramifiedPiece
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical

noncomputable section
namespace LocalGlobalTorsion.T

theorem pieceU_of (hcore : RankTwoFactorUnramified) (hgf : GaloisFamilyExistsUnramified) (hadm : AdmExU) (hq : QuoOf) (htw : InertiaCharacterCoordinates) (hih2 : IhOf2) (hflt : TorsionFontaineLaffailleUnramified)
    (hfltw : FontaineLaffailleUntwistCover) (hpsi : LocalTwistCharacterCrystalline) (hgu : GaloisIwahoriEigenvectorWeilRep) (hiw : GaloisInertiaSeparatedBlocks) (hcrw : Crystallinity.CrW) (hcft : RayClassGaloisCharacters) : PieceU := by
  refine ⟨0, fun l _ ι E E' F _ _ D ρb ab c w₀ X hL hP hY hXB => ?_⟩
  obtain ⟨ρ, Zc, hco, hZ⟩ := hcore l ι E E' F D ρb ab c w₀ X D.B hP
  exact ⟨ρ, ⟨hco.lift, hco.det, UnramifiedPiece.unr hadm hgf hq hP hco, hco.tr,
    UnramifiedPiece.fl hadm hgf hq hflt hpsi hfltw hcrw hcft hL hP hco hXB, UnramifiedPiece.tw hadm hgf hq hgu htw hP hco hXB hZ,
    UnramifiedPiece.ih hadm hgf hq hih2 hiw (fun _ hv => UnramifiedPiece.conjPlace_ne_of_largeUnramifiedSplitPrime hL hv) hP hY hco hXB hZ⟩⟩

end LocalGlobalTorsion.T
end
end
