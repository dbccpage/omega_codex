import Gln.Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.IrreducibleOnLine
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Gln.Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.OrderOfVanishing
import Gln.Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.LocalData
import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.FromReference
import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.ReferenceTheorem
import Gln.Functoriality.SmallRank.Assembly.UnitaryGroups.ConvergenceNonvanishing
import Gln.Functoriality.SmallRank.LFunctions.NonVanishing.NonVanishingReduction
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
def HasIrreducibleWhittakerModels {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {b0 : ℝ} {S : Finset (AdelicSymplecticBasics.Pl E)} (ψ : UnitaryLift.UnramifiedTraceCharacter E)
    (φ : UnitaryLift.Datum S n b0) : Prop := ∀ w, ∀ Q ≤ φ.P ψ w, _root_.SymplecticTransfer.IsRightInvariantSpace Q → Q = ⊥ ∨ Q = φ.P ψ w
def LocalDataIrreducibleCase : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (κ b0 : ℝ) (ψ : UnitaryLift.UnramifiedTraceCharacter E)
  (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (σ0 : UnitaryLift.Sigma0 ψ n κ) (ℒ : UnitaryLift.LT E n) (φ : UnitaryLift.Datum σ0.S n b0), 1 ≤ n → 0 ≤ b0 → UnitaryLift.Unr E →
  UnitaryLift.Lift m σ0 ℒ → Lift2X m σ0 ℒ → FamilyMembersTempered m σ0 → UnitaryLift.GammaFactorProportionality m σ0 ℒ → ExponentsAboveNegHalf φ → HasIrreducibleWhittakerModels ψ φ → UnitaryLift.InfGood ψ φ →
  ∃ pk : UnitaryLift.LocalPack m σ0 φ, pk.LocalPropertiesAtZero ℒ
namespace WhittakerModelReference
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalCoefficientsStatement.LocalCoefficientFormulas UnitaryLift UnitaryLift.Pk UnitaryLift.HermitianLaurentSections UnitaryWhittaker.ShiftedLocalZetaOrder
section fam
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {𝔣 : Fam n v} {ψ : AddChar (Fv F v) Circle} {Λ : 𝔣.Lam}
theorem whittakerModel_rep_irreducible (hΛ : 𝔣.Jac ψ Λ) {z : 𝔣.Z} (hq : ∀ Q ≤ 𝔣.FamilyWhittakerModel ψ z, IsRightInvariantSpace Q → Q = ⊥ ∨ Q = 𝔣.FamilyWhittakerModel ψ z) : Irred (𝔣.rInv_whittakerModel (ψ := ψ) z).rep := by
  refine ⟨?_, fun W hW => ?_⟩
  · obtain ⟨ξ, hξ, h0⟩ := (hΛ.1 z).2.1
    refine ⟨⟨⟨ToWhittakerModel Λ z ⟨ξ, hξ⟩, toWhittakerModel_mem hΛ z _⟩, 0, fun e => h0 ?_⟩⟩
    have := congrFun (congrArg Subtype.val e) 1
    simpa [toWhittakerModel_apply, rightTranslate_one₃] using this
  · have hM : W.map (𝔣.FamilyWhittakerModel ψ z).subtype ≤ 𝔣.FamilyWhittakerModel ψ z := by rintro _ ⟨x, -, rfl⟩; exact x.2
    have hR : IsRightInvariantSpace (W.map (𝔣.FamilyWhittakerModel ψ z).subtype) := by
      rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, hW g x hx, rfl⟩
    rcases hq _ hM hR with e | e
    · exact .inl (eq_bot_iff.2 fun x hx => Subtype.ext (by
        have := e.le (⟨x, hx, rfl⟩ : x.1 ∈ W.map (𝔣.FamilyWhittakerModel ψ z).subtype)
        simpa using this))
    · refine .inr (eq_top_iff.2 fun x _ => ?_)
      obtain ⟨y, hy, e'⟩ := e.ge x.2
      rwa [show y = x from Subtype.ext e'] at hy
theorem whittakerModel_rep_admissible (hΛ : 𝔣.Jac ψ Λ) {z : 𝔣.Z} (hq : ∀ Q ≤ 𝔣.FamilyWhittakerModel ψ z, IsRightInvariantSpace Q → Q = ⊥ ∨ Q = 𝔣.FamilyWhittakerModel ψ z) : Admis (𝔣.rInv_whittakerModel (ψ := ψ) z).rep :=
  (LocalHarmonicAnalysis.Jac.glD v (Fin n)).irr_adm (LocalHarmonicAnalysis.Jac.rep_smooth _ fun f hf => by
    obtain ⟨ξ, rfl⟩ := exists_toWhittakerModel_eq hΛ z hf; exact smooth_toWhittakerModel z ξ) (whittakerModel_rep_irreducible hΛ hq)
end fam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem whittakerModelOverPlaces_irrX (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {z : ZZ 𝔉}
    (hz : ∀ w, ∀ Q ≤ (𝔉 w).FamilyWhittakerModel (ψ w) (zc z w), IsRightInvariantSpace Q → Q = ⊥ ∨ Q = (𝔉 w).FamilyWhittakerModel (ψ w) (zc z w)) (Q : Submodule ℂ (FnL n v))
    (hQ : Q ≤ WhittakerModelOverPlaces 𝔉 ψ false z) (hR : IsRightInvariantSpace Q) : Q = ⊥ ∨ Q = WhittakerModelOverPlaces 𝔉 ψ false z := by
  classical
  have e : WhittakerModelOverPlaces 𝔉 ψ false z = PlaceTensorSpan fun w => (𝔉 w).FamilyWhittakerModel (ψ w) (zc z w) := by simp [WhittakerModelOverPlaces]
  rw [e] at hQ ⊢
  by_cases h0 : Q = ⊥
  · exact .inl h0
  refine .inr (hQ.antisymm ?_)
  by_contra hn
  obtain ⟨W, hW, W0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨p, rfl⟩ := exists_tauL_eq_of_mem_PV (hQ hW)
  have hm : Q.mkQ ∘ₗ tensorToFunctions ψ 𝔉 z ≠ 0 := fun h => hn fun x hx => by
    obtain ⟨p, rfl⟩ := exists_tauL_eq_of_mem_PV hx
    exact (Submodule.Quotient.mk_eq_zero Q).1 (LinearMap.congr_fun h p)
  have := AutomorphicRepresentationsGL.Lc.tensor_eq_zero_of_forall_map_eq_zero (fun w => ((𝔉 w).rInv_whittakerModel (ψ := ψ w) (zc z w)).rep)
    (fun w => (whittakerModel_rep_irreducible (hJ w) (hz w)))
    (fun w T hT => LocalHarmonicAnalysis.schur_adm (whittakerModel_rep_admissible (hJ w) (hz w)) (whittakerModel_rep_irreducible (hJ w) (hz w)) T hT) _ hm (p := p) (fun l => by
      simp only [LinearMap.comp_apply, tensorToFunctions_map]
      exact (Submodule.Quotient.mk_eq_zero Q).2 (hR _ _ hW))
  exact W0 (by rw [this, map_zero])
theorem P0_eq_whittakerModelOverPlaces (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {y : ZZ 𝔉} {B : ℝ}
    (hB : ∀ j, |(y j).re| ≤ B)
    (hz : ∀ w, ∀ Q ≤ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w), IsRightInvariantSpace Q → Q = ⊥ ∨ Q = (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w)) :
    P0 Λ y = WhittakerModelOverPlaces 𝔉 ψ false y :=
  (whittakerModelOverPlaces_irrX hJ hz _ (P0_le hI (hA false).2) (rInv_P0 hI hA hRat hB)).resolve_left (P0_ne hI hJ hA hRat hB)
theorem nakayama_flat_section (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {y : ZZ 𝔉} {x : ℝ} (hB : ∀ j, |(y j).re| ≤ x) (hP0 : P0 Λ y = WhittakerModelOverPlaces 𝔉 ψ false y)
    {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) : ∃ b ∈ Sat Λ y, ∃ d : RR v, d.1 0 ≠ 0 ∧ ∀ s, b s 1 = d.1 s • F fun j => y j + s := by
  classical
  have hFa := (hA false).1
  let J : Subgroup (LocalSiegelLevi n v) := stZ F ⊓ SemilocalIntegralGL (Fin n) v
  have Jo : IsOpen (J : Set (LocalSiegelLevi n v)) := (isOpen_whittakerFamilyStabilizer hFa hF).inter isOpen_semilocalIntegralGL
  have Jc : IsCompact (J : Set (LocalSiegelLevi n v)) :=
    isCompact_semilocalIntegralGL.of_isClosed_subset (Subgroup.isClosed_of_isOpen J Jo) inf_le_right
  obtain ⟨X, X1, X2⟩ := hFa.adm J Jo
  have : FiniteDimensional ℂ (FixedFlatWhittaker 𝔉 Λ J) := Submodule.finiteDimensional_of_le (S₂ := X) fun f hf => X2 f hf.1 hf.2
  let ε : FixedFlatWhittaker 𝔉 Λ J →ₗ[ℂ] FnL n v := LinearMap.proj y ∘ₗ (FixedFlatWhittaker 𝔉 Λ J).subtype
  let bs := Module.finBasis ℂ (LinearMap.range ε)
  set d := Module.finrank ℂ (LinearMap.range ε)
  choose Ft hFt using fun t => (bs t).2
  have hFt' : ∀ t, (Ft t).1 y = (bs t).1 := hFt
  have hline : ∀ (F' : FixedFlatWhittaker 𝔉 Λ J) (a : Fin d → ℂ), F'.1 y = ∑ t, a t • (Ft t).1 y → ∀ s,
      F'.1 (fun j => y j + s) = ∑ t, a t • (Ft t).1 fun j => y j + s := fun F' a e s => by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hFa.line _ F'.2.1 y s g, e]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hFa.line _ (Ft t).2.1 y s g]; ring
  have hexp : ∀ F' : FixedFlatWhittaker 𝔉 Λ J, ∃ a : Fin d → ℂ, ∀ s,
      F'.1 (fun j => y j + s) = ∑ t, a t • (Ft t).1 fun j => y j + s := fun F' => by
    let e : LinearMap.range ε := ⟨ε F', F', rfl⟩
    refine ⟨bs.repr e, hline F' _ ?_⟩
    have := congrArg Subtype.val (bs.sum_repr e)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    simp only [hFt']
    exact this.symm
  have hP : ∀ t, (bs t).1 ∈ P0 Λ y := fun t => by
    rw [hP0, ← hFt']
    exact hFa.mem _ (Ft t).2.1 y
  choose b0 hb0 eb0 using hP
  have hav := fun t => avg_step hI hA hRat hB Jc inf_le_right (hb0 t) (fun j hj => by
    rw [eb0, ← hFt']; exact (Ft t).2.2 y j hj)
  choose b1 hb1 N N0 eN m c G hG eG using hav
  have hexp2 := fun t i => hexp ⟨G t i, hG t i⟩
  choose a ha using hexp2
  have ha' : ∀ t i s, G t i (fun j => y j + s) = ∑ u, a t i u • (Ft u).1 fun j => y j + s := ha
  let Mf : Fin d → Fin d → RR v := fun t u => ∑ i, c t i * cR (a t i u)
  have hM : ∀ t s, b1 t s 1 = ∑ u, (Mf t u).1 s • (Ft u).1 fun j => y j + s := fun t s => by
    rw [eG]
    simp only [ha', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_smul, laurent_sum_apply]
    rfl
  have M0 : ∀ t u, (Mf t u).1 0 = if t = u then (N t : ℂ) else 0 := fun t => by
    have e1 := hM t 0
    rw [eN, eb0, familyParameter_add_zero] at e1
    simp only [hFt'] at e1
    have key : ∑ u, ((Mf t u).1 0 - if t = u then (N t : ℂ) else 0) • (bs u).1 = 0 := by
      have e2 : ∑ u, (if t = u then (N t : ℂ) else 0) • (bs u).1 = (N t : ℂ) • (bs t).1 := by
        rw [Finset.sum_eq_single t (fun u _ hu => by rw [if_neg (Ne.symm hu), zero_smul]) (by simp), if_pos rfl]
      have e3 : ∑ u, ((Mf t u).1 0 - if t = u then (N t : ℂ) else 0) • (bs u).1 =
          ∑ u, (Mf t u).1 0 • (bs u).1 - ∑ u, (if t = u then (N t : ℂ) else 0) • (bs u).1 := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => sub_smul _ _ _
      rw [e3, ← e1, e2, sub_self]
    intro u
    have li : LinearIndependent ℂ fun t => (bs t).1 :=
      bs.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 li _ key u)
  let M : Matrix (Fin d) (Fin d) (RR v) := Matrix.of Mf
  let ev : RR v →+* ℂ := (Pi.evalRingHom (fun _ : ℂ => ℂ) 0).comp (RR v).subtype
  have d0 : (M.det).1 0 ≠ 0 := by
    have e : ev M.det = ∏ t, (N t : ℂ) := by
      rw [RingHom.map_det]
      have : ev.mapMatrix M = diagonal fun t => (N t : ℂ) := by
        ext t u
        show (Mf t u).1 0 = _
        rw [M0, diagonal_apply]
      rw [this, det_diagonal]
    have e' : (M.det).1 0 = ev M.det := rfl
    rw [e', e]
    exact Finset.prod_ne_zero_iff.2 fun t _ => Nat.cast_ne_zero.2 (N0 t)
  let b2 : Fin d → ℂ → EvenUnitarySectionSpace n v := fun u => ∑ t, M.adjugate u t • b1 t
  have hb2 : ∀ u, b2 u ∈ Sat Λ y := fun u => Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hb1 t)
  have v2 : ∀ u s, b2 u s 1 = (M.det).1 s • (Ft u).1 fun j => y j + s := fun u s => by
    simp only [b2, val_sum, hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have e : ∀ w, ∑ t, (M.adjugate u t).1 s * (Mf t w).1 s = ((M.adjugate * M) u w).1 s := fun w => by
      rw [Matrix.mul_apply, laurent_sum_apply]; rfl
    simp only [← Finset.sum_smul, e, adjugate_mul, Matrix.smul_apply, one_apply]
    rw [Finset.sum_eq_single u (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp
  obtain ⟨aF, haF⟩ := hexp ⟨F, hF, fun z j hj => mem_whittakerFamilyStabilizer_iff.1 hj.1 z⟩
  refine ⟨∑ u, cR (aF u) • b2 u, Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (hb2 u), M.det, d0, fun s => ?_⟩
  rw [val_sum]
  simp only [v2]
  show _ = (M.det).1 s • F fun j => y j + s
  rw [show F (fun j => y j + s) = _ from haF s, Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ => smul_comm _ _ _
theorem flat_section_divisibility (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {y : ZZ 𝔉} {x : ℝ} (hB : ∀ j, |(y j).re| ≤ x) (hP0 : P0 Λ y = WhittakerModelOverPlaces 𝔉 ψ false y)
    {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) :
    ∃ (D : ZZ 𝔉 → ℂ) (K : ℕ) (m : Fin K → ℕ) (f' : Fin K → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (ρ : ∀ k, Fin (m k) → ZZ 𝔉 → ℂ)
      (f : ∀ k, Fin (m k) → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (r : Fin K → ℂ → ℂ) (p e : ℂ → ℂ) (J : ℕ) (c : Fin J → ℂ → ℂ)
      (h : Fin J → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v),
      (∀ k, FlatSec 𝔉 Λ true (f' k) ∧ IsIntertwiningExpansion₂ 𝔉 Λ true (f' k) D (ρ k) (f k) ∧ LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v) (r k)) ∧
      LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧ LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v) e ∧ e 0 ≠ 0 ∧ (∀ j, LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v) (c j) ∧ FlatSec 𝔉 Λ false (h j)) ∧
      ∀ s, (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) • f k l (fun j => y j + s)) 1 = p s • F (fun j => y j + s) ∧
        e s • (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) • f k l (fun j => y j + s)) =
          p s • ∑ j, c j s • h j (fun j' => y j' + s) := by
  classical
  obtain ⟨b, hb, d, d0, hd⟩ := nakayama_flat_section hI hJ hA hRat hB hP0 hF
  obtain ⟨hbV, p1, p0, hp⟩ := hb
  obtain ⟨K, r, g, eg⟩ := Submodule.mem_span_set'.1 hp
  have hgen : ∀ k, IsGen Λ y (g k).1 := fun k => (g k).2
  choose f' Dk m ρ f hf' hM eA using hgen
  obtain ⟨J, c, h, hh, eb⟩ := exists_eq_sum_flatSec_of_mem_VV hbV hI (hA false).2
  have lD : ∀ k, LocalFactorsTheory.Laurent (residueCardAbove v) (Dk k) := fun k => (hM k).1
  have nD : ∀ k, NonzeroOnDiagonalLines (Dk k) := fun k => (hM k).2.1
  let eK : Fin K → ZZ 𝔉 → ℂ := fun k z => ∏ k' ∈ Finset.univ.erase k, Dk k' z
  let D : ZZ 𝔉 → ℂ := fun z => ∏ k, Dk k z
  have lE : ∀ k, LocalFactorsTheory.Laurent (residueCardAbove v) (eK k) := fun k => LC.laurent_finset_prod₂ _ fun i _ => lD i
  have lDD : LocalFactorsTheory.Laurent (residueCardAbove v) D := LC.laurent_finset_prod₂ _ fun i _ => lD i
  have nDD : NonzeroOnDiagonalLines D := nonzeroOnDiagonalLines_prod₂ _ lD nD
  have hM' : ∀ k, IsIntertwiningExpansion₂ 𝔉 Λ true (f' k) D (fun l z => eK k z * ρ k l z) (f k) := fun k => by
    have := isIntertwiningExpansion_laurent_mul (hM k) (lE k) (nonzeroOnDiagonalLines_prod₂ _ lD nD)
    have e : (fun z => eK k z * Dk k z) = D := funext fun z => Finset.prod_erase_mul _ _ (Finset.mem_univ k)
    rwa [e] at this
  let DL : RR v := laurentRestrictToLine y lDD
  let r' : Fin K → RR v := fun k => r k * laurentRestrictToLine y (lD k)
  have key : ∀ s, ∑ k, (r' k).1 s • ∑ l, (eK k (fun j => y j + s) * ρ k l (fun j => y j + s)) •
      f k l (fun j => y j + s) = (DL.1 s * p1.1 s) • b s := fun s => by
    have e1 := congrFun eg s
    simp only [Finset.sum_apply, smul_at] at e1
    rw [mul_smul, ← e1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eA k]
    simp only [aM, mul_smul, ← Finset.smul_sum]
    rw [smul_smul, smul_smul]
    congr 1
    show (r k).1 s * Dk k (fun j => y j + s) * eK k (fun j => y j + s) =
      D (fun j => y j + s) * (r k).1 s
    rw [show D (fun j => y j + s) = eK k (fun j => y j + s) * Dk k (fun j => y j + s) from
      (Finset.prod_erase_mul _ _ (Finset.mem_univ k)).symm]
    ring
  refine ⟨D, K, fun k => m k, f', fun k l z => eK k z * ρ k l z, f, fun k => (r' k).1, (DL * p1 * d).1, d.1, J,
    fun j => (c j).1, h, fun k => ⟨hf' k, hM' k, (r' k).2⟩, (DL * p1 * d).2, fun e => ?_, d.2, d0,
    fun j => ⟨(c j).2, hh j⟩, fun s => ⟨?_, ?_⟩⟩
  · have d1 : d ≠ 0 := fun z => d0 (by rw [z]; rfl)
    exact mul_ne_zero (mul_ne_zero (laurentRestrictToLine_ne_zero y lDD nDD) p0) d1 (Subtype.ext e)
  · rw [key s, Pi.smul_apply, hd s, smul_smul]
    rfl
  · rw [key s, smul_smul]
    conv_lhs => rw [eb]
    show _ = ((DL.1 s * p1.1 s) * d.1 s) • _
    rw [mul_comm (d.1 s)]
end WhittakerModelReference
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.WhittakerModelReference
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals SymplecticTransfer.SphericalLaurentFactors LocalFactorsTheory UnitaryLift UnitaryLift.Pk UnitaryWhittaker UnitaryWhittaker.ShiftedLocalZetaOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
section
variable {b0 : ℝ} {y : ZZ 𝔉} {KN KD : ZZ 𝔉 → ℂ} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {ℓ : LTv n v} {c : ℂ}
theorem div_rightX (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hy : ∀ j, |(y j).re| ≤ b0) (hyT : ∀ j, -1 / 2 < (y j).re)
    (hF : G0 ψ 𝔉 𝒲 ℓ) (hE : OddUnitaryExponentBound 𝒲 0) {W} (hW : W ∈ 𝒲) {κ : Type} [Fintype κ] [DecidableEq κ]
    {cj : κ → ℂ → ℂ} (hc : ∀ j, Differentiable ℂ (cj j)) {h : κ → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hh : ∀ j, FlatSec 𝔉 Λ false (h j)) {e P : ℂ → ℂ} (he : Differentiable ℂ e) (e0 : e 0 ≠ 0)
    (hP : Differentiable ℂ P) {fA fB : ℂ → LocalEvenUnitary n v → FnL n v}
    (hrel : ∀ s x, e s * fA s x 1 = P s * ∑ j, cj j s * h j (fun i => y i + s) x 1)
    {c' : ℂ} {R : ℂ → ℂ} (hR : Differentiable ℂ R) (hZ : ZId 𝔉 ℓ y b0 c' 1 1 fA fB W R) :
    analyticOrderAt P 0 ≤ analyticOrderAt R 0 := by
  have q := q1 v
  obtain ⟨hWM, -, h22, -⟩ := hF
  have hWs : FSmooth W := hWM.1.2.2.1 W hW
  have H := fun j => h22 0 le_rfl hWM hE Λ hJ hA false W hW (h j) (hh j)
  choose hn hcc Pj Qj lP lQ eq using H
  obtain ⟨A, dA, hAe⟩ := denom_sum (c := cj) (P := fun j s => Pj j fun i => y i + s)
    (Q := fun j s => Qj j fun i => y i + s) hc (fun j => (LF.line_ent q (lP j) y).1) fun j => (LF.line_ent q (lQ j) y).1
  have dL : Differentiable ℂ fun s : ℂ => iL 𝔉 ℓ fun j => (y j + s) + 1 / 2 := (LF.line_ent q (liL 𝔉 ℓ) y).1
  have dQ : Differentiable ℂ fun s => ∏ j, Qj j fun i => y i + s := fun s =>
    DifferentiableAt.fun_finsetProd fun j _ => (LF.line_ent q (lQ j) y).1 s
  refine analyticOrderAt_le_of_mul_eq_on_halfPlane (B := fun s => e s * ∏ j, Qj j fun i => y i + s) (A := fun s => A s * iL 𝔉 ℓ fun j => (y j + s) + 1 / 2)
    hP hR (dA.mul dL) (he.mul dQ) (mul_ne_zero e0 (Finset.prod_ne_zero_iff.2 fun j _ => (eq j _ fun i => ?_).1))
    1 (b0 + 1) one_ne_zero fun s hs => ?_
  · have := hyT i; simp only [add_zero]; linarith
  · rw [one_mul] at hs
    have hn' : ∀ j, zetaIntegrandNorm W (h j fun i => y i + s) < ⊤ := fun j => hn j _ fun i => (tube_of_pos (θ := 0) (by norm_num) hy hs i).2
    have z1 : EvenUnitaryZetaIntegral W (e s • fA s) = ∑ j, (P s * cj j s) * EvenUnitaryZetaIntegral W (h j fun i => y i + s) :=
      ZH_eq_sum_mul_ZH hWs _ _ _ (fun j => ((hh j).1 _).2.2) hn' fun x => by
        simp only [Pi.smul_apply, smul_eq_mul, hrel, Finset.mul_sum, mul_assoc]
    rw [evenUnitaryZetaIntegral_smul] at z1
    have z2 := hAe s (fun j => EvenUnitaryZetaIntegral W (h j fun i => y i + s)) fun j =>
      (eq j _ fun i => (tube_of_pos (θ := 0) (by norm_num) hy hs i).2).2
    have z3 := hZ.1 s hs
    simp only [Pi.one_apply, one_mul] at z3
    have ee : (fun j => s + 1 / 2 + y j) = fun j => (y j + s) + 1 / 2 := by funext j; ring
    rw [ee] at z3
    rw [← z3, ← z2]
    simp only [mul_assoc, ← Finset.mul_sum] at z1
    linear_combination (iL 𝔉 ℓ (fun j => (y j + s) + 1 / 2) * ∏ j, Qj j fun i => y i + s) * z1
end
theorem trans5G {Gp : Submodule ℂ (LocalOddUnitary n v → ℂ) → LTv n v → Prop} (hG0 : ∀ 𝒲 ℓ, Gp 𝒲 ℓ → G0 ψ 𝔉 𝒲 ℓ) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) {b0 : ℝ} {y : ZZ 𝔉} (hy : ∀ j, |(y j).re| ≤ b0)
    {ιA ιB : Type} [Fintype ιA] [Fintype ιB] {rA : ιA → ZZ 𝔉 → ℂ} {fl : ιA → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    {rB : ιB → ZZ 𝔉 → ℂ} {fr : ιB → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hA' : ∀ l, Laurent (residueCardAbove v) (rA l) ∧ FlatSec 𝔉 Λ false (fl l))
    (hB' : ∀ l, Laurent (residueCardAbove v) (rB l) ∧ FlatSec 𝔉 Λ true (fr l)) {KN KD : ZZ 𝔉 → ℂ} {ℓA ℓB : ℂ → ℂ}
    (hFE : ∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧
      ZId 𝔉 ℓ y b0 c⁻¹ ℓA ℓB (holomorphicSectionCombination 𝔉 false y rA fl) (holomorphicSectionCombination 𝔉 true y rB fr) W R)
    {p : ℂ → ℂ} (hDiv : ∀ 𝒲 ℓ, Gp 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R →
      ZId 𝔉 ℓ y b0 c ℓA ℓB (holomorphicSectionCombination 𝔉 false y rA fl) (holomorphicSectionCombination 𝔉 true y rB fr) W R →
      analyticOrderAt p 0 ≤ analyticOrderAt R 0)
    {P : ℂ → ℂ} {ξ : FnL n v} (hv : ∀ s : ℂ, b0 + 1 < s.re → holomorphicSectionCombination 𝔉 false y rA fl s 1 = P s • ξ) (a : LocalSiegelLevi n v) :
    ∃ fA fB : ℂ → LocalEvenUnitary n v → FnL n v, HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 fA ∧ HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) fB ∧
      (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = (P s * (abA a : ℂ) ^ s) • rt a ξ) ∧
      (∀ s x, fB s x ≠ 0 → holomorphicSectionCombination 𝔉 true y rB fr s (x * mH a) ≠ 0) ∧
      (∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c⁻¹ ℓA ℓB fA fB W R) ∧
      ∀ 𝒲 ℓ, Gp 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c ℓA ℓB fA fB W R →
        analyticOrderAt p 0 ≤ analyticOrderAt R 0 := by
  set κ : ℂ := (abA a : ℂ) ^ (-((n : ℂ) / 2))
  have hκ : κ ≠ 0 := by
    simp [κ, Complex.cpow_eq_zero_iff, (UnitaryLift.absDet_pos₃ a).ne']
  set x := mH a
  obtain ⟨mA, rA', fA', hA'', eA⟩ := exists_rt_cmb_eq_cmb hI (hA false).2 (fun l => (hA' l).1) (fun l => (hA' l).2) x
  obtain ⟨mB, rB', fB', hB'', eB⟩ := exists_rt_cmb_eq_cmb hI (hA true).2 (fun l => (hB' l).1) (fun l => (hB' l).2) x
  have hlA := holomorphicSectionCombination_isHolomorphic (r := fun l z => κ * rA' l z) hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA false).1 (hA false).2 hy
    (fun l => (Laurent.const κ).mul (hA'' l).1) fun l => (hA'' l).2
  have hlB := holomorphicSectionCombination_isHolomorphic (r := fun l z => κ * rB' l z) hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA true).1 (hA true).2 hy
    (fun l => (Laurent.const κ).mul (hB'' l).1) fun l => (hB'' l).2
  have fA_eq : ∀ s, holomorphicSectionCombination 𝔉 false y (fun l z => κ * rA' l z) fA' s = κ • rt x (holomorphicSectionCombination 𝔉 false y rA fl s) := fun s => by
    rw [eA, smul_cmb]
  have fB_eq : ∀ s, holomorphicSectionCombination 𝔉 true y (fun l z => κ * rB' l z) fB' s = κ • rt x (holomorphicSectionCombination 𝔉 true y rB fr s) := fun s => by
    rw [eB, smul_cmb]
  have key : ∀ 𝒲 ℓ, G0 ψ 𝔉 𝒲 ℓ → ∀ W ∈ 𝒲, ∃ W' ∈ 𝒲, ∀ (c : ℂ) (R : ℂ → ℂ),
      ZId 𝔉 ℓ y b0 c ℓA ℓB (holomorphicSectionCombination 𝔉 false y rA fl) (holomorphicSectionCombination 𝔉 true y rB fr) W' R ↔
      ZId 𝔉 ℓ y b0 c ℓA ℓB (holomorphicSectionCombination 𝔉 false y (fun l z => κ * rA' l z) fA') (holomorphicSectionCombination 𝔉 true y (fun l z => κ * rB' l z) fB')
        W fun s => κ * R s := by
    rintro 𝒲 ℓ ⟨hWM, ⟨θ, hθ0, hθ, hE⟩, h22, -⟩ W hW
    set W' := rt (emb x)⁻¹ W
    have hW' : W' ∈ 𝒲 := hWM.1.1 _ W hW
    have e' : rt (emb x) W' = W := by simp [W']
    have sm := hWM.1.2.2.1 W' hW'
    have wh := hWM.2.1 W' hW'
    have zA : ∀ s : ℂ, b0 + 1 < s.re → EvenUnitaryZetaIntegral W (holomorphicSectionCombination 𝔉 false y (fun l z => κ * rA' l z) fA' s) =
        κ * EvenUnitaryZetaIntegral W' (holomorphicSectionCombination 𝔉 false y rA fl s) := fun s hs => by
      have hn : ∀ l, zetaIntegrandNorm W' (fl l fun j => y j + s) < ⊤ := fun l =>
        (h22 θ hθ0 hWM hE Λ hJ hA false W' hW' (fl l) (hA' l).2).1 _ fun j => (tube_of_pos hθ hy hs j).2
      rw [fA_eq, evenUnitaryZetaIntegral_smul, ← e', ZH_rt_cmb_eq_ZH_cmb hI (hA false).1 (hA false).2 sm wh (fun l => (hA' l).2) s hn]
    have zB : ∀ s : ℂ, b0 + 1 < -s.re → EvenUnitaryZetaIntegral W (holomorphicSectionCombination 𝔉 true y (fun l z => κ * rB' l z) fB' s) =
        κ * EvenUnitaryZetaIntegral W' (holomorphicSectionCombination 𝔉 true y rB fr s) := fun s hs => by
      have hn : ∀ l, zetaIntegrandNorm W' (fr l fun j => y j + s) < ⊤ := fun l => by
        refine (h22 θ hθ0 hWM hE Λ hJ hA true W' hW' (fr l) (hB' l).2).1 (fun j => y j + s) fun j => ?_
        have := (tube_of_neg hθ hy hs j).2; simpa [UnitaryLift.sgn] using this
      rw [fB_eq, evenUnitaryZetaIntegral_smul, ← e', ZH_rt_cmb_eq_ZH_cmb hI (hA true).1 (hA true).2 sm wh (fun l => (hB' l).2) s hn]
    refine ⟨W', hW', fun c R => ⟨fun ⟨h1, h2⟩ => ⟨fun s hs => ?_, fun s hs => ?_⟩, fun ⟨h1, h2⟩ => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩⟩
    · rw [zA s hs]; have := h1 s hs; linear_combination κ * this
    · rw [zB s hs]; have := h2 s hs; linear_combination κ * this
    · have := h1 s hs; rw [zA s hs] at this; beta_reduce at this
      refine mul_left_cancel₀ hκ ?_
      linear_combination this
    · have := h2 s hs; rw [zB s hs] at this; beta_reduce at this
      refine mul_left_cancel₀ hκ ?_
      linear_combination this
  refine ⟨_, _, hlA, hlB, fun s hs => ?_, fun s x' hx => ?_, fun 𝒲 ℓ c hF W hW => ?_, fun 𝒲 ℓ hF W hW c hc R hR hZ => ?_⟩
  · have hsec := (holomorphicSectionCombination_isHolomorphic (r := rA) hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA false).1 (hA false).2 hy (fun l => (hA' l).1)
      fun l => (hA' l).2).1 s (by simpa [boolSignInt] using hs)
    have := hsec.2.1 a 0 1
    rw [UnitaryLift.siegelUnipotent_zero₄, mul_one, mul_one, hv s hs] at this
    rw [fA_eq, Pi.smul_apply, rightTranslate_apply₂, one_mul, this, smul_smul, rightTranslate_smul, smul_smul, intCast_boolSignInt]
    congr 1
    simp only [boolSignComplex, Bool.false_eq_true, if_false, one_mul]
    rw [show κ * (abA a : ℂ) ^ (s + (n : ℂ) / 2) * P s = P s * (κ * (abA a : ℂ) ^ (s + (n : ℂ) / 2)) by ring, ht_half]
  · rw [fB_eq] at hx
    intro h; apply hx; simp [rightTranslate_apply₂, h]
  · obtain ⟨W', hW', h⟩ := key 𝒲 ℓ hF.g0 W hW
    obtain ⟨R, lR, h0⟩ := hFE 𝒲 ℓ c hF W' hW'
    exact ⟨_, laurent1_const_mul κ lR, (h _ _).1 h0⟩
  · obtain ⟨W', hW', h⟩ := key 𝒲 ℓ (hG0 𝒲 ℓ hF) W hW
    have e1 : R = fun s => κ * (κ⁻¹ * R s) := funext fun s => by field_simp
    rw [e1] at hZ
    have d0 : Differentiable ℂ fun s => κ⁻¹ * R s := hR.const_mul _
    have e2 := hDiv 𝒲 ℓ hF W' hW' c hc _ d0 ((h _ _).2 hZ)
    refine e2.trans (analyticOrderAt_le_of_mul_eq_on_halfPlane (p := fun s => κ⁻¹ * R s) (R := fun s => κ * (κ⁻¹ * R s)) (A := fun _ => κ) (B := fun _ => 1)
      d0 (d0.const_mul _) (differentiable_const _) (differentiable_const _) one_ne_zero 1 0 one_ne_zero
      fun s _ => by ring) |>.trans_eq ?_
    rw [← e1]
end CyclicBaseChange.WhittakerModelReference
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.WhittakerModelReference
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory UnitaryLift UnitaryLift.Pk UnitaryWhittaker UnitaryWhittaker.ShiftedLocalZetaOrder UnitaryLift.HermitianLaurentSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
variable (ψ 𝔉) in
def TemperedWhittakerConditions (y : ZZ 𝔉) (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) (ℓ : LTv n v) : Prop :=
  G0 ψ 𝔉 𝒲 ℓ ∧ OddUnitaryExponentBound 𝒲 0 ∧ (Split v → IsUnramifiedFamily 𝔉 → IsEntireDualZetaQuotient ψ 𝔉 𝒲 ℓ y)
variable (ψ 𝔉) in
def DvX (y : ZZ 𝔉) (b0 : ℝ) (p : ℂ → ℂ) (fA fB : ℂ → LocalEvenUnitary n v → FnL n v) : Prop :=
  ∀ 𝒲 ℓ, TemperedWhittakerConditions ψ 𝔉 y 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c 1 1 fA fB W R →
    analyticOrderAt p 0 ≤ analyticOrderAt R 0
theorem one58X (n1 : 1 ≤ n) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) {b0 : ℝ} {y : ZZ 𝔉}
    (hy : ∀ j, |(y j).re| ≤ b0) (hyT : ∀ j, -1 / 2 < (y j).re) {KN KD : ZZ 𝔉 → ℂ} (lN : Laurent (residueCardAbove v) KN)
    (lK : Laurent (residueCardAbove v) KD) {F : ZZ 𝔉 → FnL n v} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) {D : ZZ 𝔉 → ℂ} {K : ℕ} {m : Fin K → ℕ}
    {f' : Fin K → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} {ρ : ∀ k, Fin (m k) → ZZ 𝔉 → ℂ}
    {f : ∀ k, Fin (m k) → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} {r : Fin K → ℂ → ℂ} {p e : ℂ → ℂ} {J : ℕ} {c : Fin J → ℂ → ℂ}
    {h : Fin J → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hk : ∀ k, FlatSec 𝔉 Λ true (f' k) ∧ IsIntertwiningExpansion₂ 𝔉 Λ true (f' k) D (ρ k) (f k) ∧ IsLaurentPolynomialInPower (residueCardAbove v) (r k))
    (le : IsLaurentPolynomialInPower (residueCardAbove v) e) (e0 : e 0 ≠ 0) (hch : ∀ j, IsLaurentPolynomialInPower (residueCardAbove v) (c j) ∧ FlatSec 𝔉 Λ false (h j))
    (H : ∀ s, (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) • f k l (fun j => y j + s)) 1 = p s • F (fun j => y j + s) ∧
      e s • (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) • f k l (fun j => y j + s)) =
        p s • ∑ j, c j s • h j (fun j' => y j' + s))
    {uR Pt : ℂ → ℂ} (lu' : IsLaurentPolynomialInPower (residueCardAbove v) uR) (lP : IsLaurentPolynomialInPower (residueCardAbove v) Pt)
    (ePt : ∀ s, Pt s = KD (fun j => y j + s) * (uR s * p s)) (a : LocalSiegelLevi n v) :
    ∃ fA fB : ℂ → LocalEvenUnitary n v → FnL n v, HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 fA ∧
      HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) fB ∧
      (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = (Pt s * (abA a : ℂ) ^ s) • rt a (F y)) ∧
      (∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c⁻¹ 1 1 fA fB W R) ∧
      ∀ 𝒲 ℓ, TemperedWhittakerConditions ψ 𝔉 y 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c 1 1 fA fB W R →
        analyticOrderAt Pt 0 ≤ analyticOrderAt R 0 := by
  classical
  have q := q1 v
  obtain ⟨u, lu, hu⟩ := l1lift (𝔉 := 𝔉) n1 y lu'
  choose t lt ht using fun k => l1lift (𝔉 := 𝔉) n1 y (hk k).2.2
  obtain ⟨D', lD, hM⟩ : ∃ D' : ZZ 𝔉 → ℂ, Laurent (residueCardAbove v) D' ∧ ∀ k, IsIntertwiningExpansion₂ 𝔉 Λ true (f' k) D' (ρ k) (f k) := by
    rcases isEmpty_or_nonempty (Fin K) with h0 | ⟨⟨k⟩⟩
    · exact ⟨1, Laurent.const 1, fun k => h0.elim k⟩
    · exact ⟨D, (hk k).2.1.1, fun k => (hk k).2.1⟩
  have hfl : ∀ i : (Σ k, Fin (m k)), Laurent (residueCardAbove v) (ρ i.1 i.2) ∧ FlatSec 𝔉 Λ false (f i.1 i.2) :=
    fun i => (hM i.1).2.2.1 i.2
  have key : ∀ (s : ℂ) x b, ∑ i : (Σ k, Fin (m k)), (fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z))
      (fun j => y j + s) * f i.1 i.2 (fun j => y j + s) x b =
      uR s * KD (fun j => y j + s) * (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) •
        f k l (fun j => y j + s)) x b := fun s x b => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sigma, Finset.mul_sum, ht, hu]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hv : ∀ s : ℂ, holomorphicSectionCombination 𝔉 false y (fun i : (Σ k, Fin (m k)) => fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z))
      (fun i => f i.1 i.2) s 1 = Pt s • F y := fun s => by
    funext b
    rw [cmb_apply_eq_cpow_mul_sum hI (hA false).2 (fun i => (hfl i).2), key]
    have v1 := congrFun (H s).1 b
    have v2 := (hA false).1.line F hF y s b
    simp only [Pi.smul_apply, smul_eq_mul] at v1 ⊢
    rw [v1, v2, ePt]
    simp only [boolSignComplex, Bool.false_eq_true, if_false, one_mul]
    have := cpow_cancel (UnitaryLift.absDet_pos₃ b) s
    linear_combination (uR s * KD (fun j => y j + s) * p s * F y b) * this
  have hrel : ∀ s x, e s * holomorphicSectionCombination 𝔉 false y (fun i : (Σ k, Fin (m k)) => fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z))
      (fun i => f i.1 i.2) s x 1 = Pt s * ∑ j, c j s * h j (fun i => y i + s) x 1 := fun s x => by
    have w1 := congrFun (congrFun (H s).2 x) 1
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at w1
    rw [cmb_apply_eq_cpow_mul_sum hI (hA false).2 (fun i => (hfl i).2), key, ePt]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, boolSignComplex, Bool.false_eq_true, if_false, one_mul]
    simp only [UnitaryLift.absDet_one₃, Complex.ofReal_one, Complex.one_cpow, one_mul]
    linear_combination (uR s * KD (fun j => y j + s)) * w1
  have hFE : ∀ 𝒲 ℓ c', FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c' → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c'⁻¹ 1 1
      (holomorphicSectionCombination 𝔉 false y (fun i : (Σ k, Fin (m k)) => fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z)) fun i => f i.1 i.2)
      (holomorphicSectionCombination 𝔉 true y (fun k z => u z * D' z * KN z * t k z) f') W R :=
    fun 𝒲 ℓ c' hF W hW => functionalEquation_intertwining_combination hI hJ hA hy (fun k => (hk k).1) hM lD lt lu lN lK hF hW
  have hDv : ∀ 𝒲 ℓ, TemperedWhittakerConditions ψ 𝔉 y 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c', c' ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c' 1 1
      (holomorphicSectionCombination 𝔉 false y (fun i : (Σ k, Fin (m k)) => fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z)) fun i => f i.1 i.2)
      (holomorphicSectionCombination 𝔉 true y (fun k z => u z * D' z * KN z * t k z) f') W R → analyticOrderAt Pt 0 ≤ analyticOrderAt R 0 :=
    fun 𝒲 ℓ hF W hW c' _ R hR hZ => div_rightX hJ hA hy hyT hF.1 hF.2.1 hW (cj := c)
      (fun j => (LF.l1_ent q (hch j).1).1) (h := h) (fun j => (hch j).2) (LF.l1_ent q le).1 e0
      (LF.l1_ent q lP).1 hrel hR hZ
  have hA1 : ∀ i : (Σ k, Fin (m k)), Laurent (residueCardAbove v) (fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z)) ∧
      FlatSec 𝔉 Λ false (f i.1 i.2) := fun i => ⟨(lu.mul lK).mul ((lt i.1).mul (hfl i).1), (hfl i).2⟩
  have hB1 : ∀ k, Laurent (residueCardAbove v) (fun z => u z * D' z * KN z * t k z) ∧ FlatSec 𝔉 Λ true (f' k) :=
    fun k => ⟨((lu.mul lD).mul lN).mul (lt k), (hk k).1⟩
  obtain ⟨fA, fB, h1, h2, h3, -, h5, h6⟩ := trans5G (fun _ _ h => h.1) hI hJ hA hy hA1 hB1 hFE hDv (fun s _ => hv s) a
  exact ⟨fA, fB, h1, h2, h3, h5, h6⟩
theorem loc58X (n1 : 1 ≤ n) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {b0 : ℝ} {y : ZZ 𝔉}
    (hy : ∀ j, |(y j).re| ≤ b0) (hyT : ∀ j, -1 / 2 < (y j).re) (hP0 : P0 Λ y = WhittakerModelOverPlaces 𝔉 ψ false y) {KN KD : ZZ 𝔉 → ℂ} (lN : Laurent (residueCardAbove v) KN)
    (lK : Laurent (residueCardAbove v) KD) (nK : NonzeroOnDiagonalLines KD) :
    ∃ p : ℂ → ℂ, IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧ ∃ G : Finset (∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ),
      (∀ g ∈ G, ∀ w, g w ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w)) ∧
      WhittakerModelOverPlaces 𝔉 ψ false y ≤ Submodule.span ℂ {W | ∃ g ∈ G, ∃ a : LocalSiegelLevi n v, W = rt a (tensorOverPlaces g)} ∧
      ∀ g ∈ G, ∀ a : LocalSiegelLevi n v, ∃ fA fB : ℂ → LocalEvenUnitary n v → FnL n v, HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 fA ∧
        HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) fB ∧
        (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = (p s * (abA a : ℂ) ^ s) • tensorOverPlaces fun w => rt (gw w a) (g w)) ∧
        (∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c⁻¹ 1 1 fA fB W R) ∧
        ∀ 𝒲 ℓ, TemperedWhittakerConditions ψ 𝔉 y 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c 1 1 fA fB W R →
          analyticOrderAt p 0 ≤ analyticOrderAt R 0 := by
  classical
  have q := q1 v
  have : Fact (1 < residueCardAbove v) := ⟨q⟩
  obtain ⟨G, hG, hsp⟩ := pure_gens hA y
  have hξ : ∀ g : G, ∃ F ∈ flatWhittakerFamilies 𝔉 Λ false, F y = tensorOverPlaces g.1 := fun g =>
    (hA false).1.surj y _ (Submodule.subset_span ⟨g.1, hG _ g.2, rfl⟩)
  choose F hF hFy using hξ
  have hb := fun g : G => flat_section_divisibility hI hJ hA hRat hy hP0 (hF g)
  choose D K m f' ρ f r pp e J c h hb using hb
  let pR : G → HermitianLaurentSections.RR v := fun g => ⟨pp g, (hb g).2.1⟩
  let Pt : HermitianLaurentSections.RR v := HermitianLaurentSections.laurentRestrictToLine y lK * ∏ g, pR g
  have Pt0 : Pt ≠ 0 := mul_ne_zero (HermitianLaurentSections.laurentRestrictToLine_ne_zero y lK nK) (Finset.prod_ne_zero_iff.2 fun g _ e =>
    (hb g).2.2.1 (congrArg Subtype.val e))
  refine ⟨Pt.1, Pt.2, fun e => Pt0 (Subtype.ext e), G, hG, hsp, fun g hg a => ?_⟩
  obtain ⟨hk, lp, p0, le, e0, hch, H⟩ := hb ⟨g, hg⟩
  let uR : HermitianLaurentSections.RR v := ∏ h ∈ Finset.univ.erase (⟨g, hg⟩ : G), pR h
  have ePt : ∀ s, Pt.1 s = KD (fun j => y j + s) * (uR.1 s * pp ⟨g, hg⟩ s) := fun s => by
    have : (∏ g, pR g) = uR * pR ⟨g, hg⟩ := (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm
    show KD _ * (∏ g, pR g).1 s = _
    rw [this]; rfl
  obtain ⟨fA, fB, h1, h2, h3, h5, h6⟩ := one58X n1 hI hJ hA hy hyT lN lK (hF ⟨g, hg⟩) hk le e0 hch H uR.2 Pt.2 ePt a
  refine ⟨fA, fB, h1, h2, fun s hs => ?_, h5, h6⟩
  rw [h3 s hs, hFy, rt_tensorOverPlaces₂]
theorem exists_laurent_localData_bad_place (n1 : 1 ≤ n) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉)
    {b0 : ℝ} {y : ZZ 𝔉} (hy : ∀ j, |(y j).re| ≤ b0) (hyT : ∀ j, -1 / 2 < (y j).re) (hP0 : P0 Λ y = WhittakerModelOverPlaces 𝔉 ψ false y)
    {KN KD : ZZ 𝔉 → ℂ} (lN : Laurent (residueCardAbove v) KN) (lK : Laurent (residueCardAbove v) KD) (nK : NonzeroOnDiagonalLines KD) :
    ∃ p gen, IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧ IsLocalZetaDatum ψ 𝔉 Λ y b0 KN KD False False 1 1 p gen (DvX ψ 𝔉 y b0 p) := by
  obtain ⟨p, lp, p0, G, hG, hsp, H⟩ := loc58X n1 hI hJ hA hRat hy hyT hP0 lN lK nK
  refine ⟨p, ↑G, lp, p0, hG, hsp, fun h => h.elim, fun g hg a => ?_⟩
  obtain ⟨fA, fB, h1, h2, h3, h5, h6⟩ := H g hg a
  exact ⟨fA, fB, h6, h1, h2, h3, fun h => h.elim, fun h => h.elim, fun 𝒲 ℓ c hF _ W hW => by
    obtain ⟨R, lR, hR⟩ := h5 𝒲 ℓ c hF W hW; exact ⟨R, lR, hR, fun h => h.elim⟩⟩
end CyclicBaseChange.WhittakerModelReference
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
namespace WhittakerModelReference
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory UnitaryLift UnitaryLift.Pk UnitaryWhittaker UnitaryWhittaker.ShiftedLocalZetaOrder UnitaryLift.HermitianLaurentSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
def LocalDivisibilityPredicate (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (φ : UnitaryLift.Datum σ0.S n b0) (v : RealSubfieldPlacesOutside σ0.S) (_ : FunctionalsOverPlaces (φ.F v))
    (_ _ : ZZ (φ.F v) → ℂ) (p : ℂ → ℂ) (fA fB : ℂ → LocalEvenUnitary n v.1 → FnL n v.1) : Prop :=
  (∃ σ 𝒲 z, InT m σ0 σ 𝒲 z) → DvX (ψ.at v.1) (φ.F v) (φ.Z v) b0 p fA fB
theorem divisibility_of_reference {φ : UnitaryLift.Datum σ0.S n b0} {Cand : Set (RealSubfieldPlacesOutside σ0.S)} (hL2 : Lift2X m σ0 ℒ) (hL3 : FamilyMembersTempered m σ0)
    (h : ExistsReferenceLocalPack (m := m) (ℒ := ℒ) φ Cand (LocalDivisibilityPredicate m σ0 φ)) : ∃ pk : UnitaryLift.LocalPack m σ0 φ, pk.LocalPropertiesAtZero ℒ := by
  obtain ⟨pk, -, hχ, hd⟩ := h
  refine ⟨pk, hχ, fun ξ hξ => ?_⟩
  obtain ⟨d, hd⟩ := hd ξ hξ
  refine ⟨d, fun σ 𝒲 z h v hv W hW R hR hZ => ?_⟩
  obtain ⟨e1, e2, Λ, KN, KD, c31, κ, hκ, fB, e3, hx, e4⟩ := hd v hv
  obtain ⟨ec, hf⟩ := e4 σ
  have feh := hf 𝒲 z h
  rw [e1, e2, e3, ec] at hZ
  exact hx ⟨σ, 𝒲, z, h⟩ _ _ ⟨feh.g0, hL3 σ 𝒲 z h v.1, fun hsp hu => hL2 σ 𝒲 z h v.1 hsp (φ.F v) hu (φ.Z v)⟩ W hW _
    (inv_ne_zero feh.2.2.2.1) R hR (zetaIdentity_of_smul hκ hZ)
end WhittakerModelReference
open WhittakerModelReference in
theorem localDataIrreducibleLift_of_hyps (H : UnitaryLift.Pk.Hyps) : LocalDataIrreducibleCase := by
  intro E _ _ _ n κ b0 ψ m σ0 ℒ φ n1 hb0 hU hL hL2 hL3 h31 hLow hIr hG
  let Cand : Set (UnitaryLift.RealSubfieldPlacesOutside σ0.S) := {v | UnitaryLift.Odd (ψ.at v.1) ∧ UnitaryLift.Split v.1 ∧ UnitaryLift.IsUnramifiedFamily (φ.F v) ∧ ∃ χ, UnitaryLift.IsSat (φ.F v) χ ∧
    ∀ w i j, UnitaryLift.yV (φ.F v) χ (φ.Z v) w i * UnitaryLift.yV (φ.F v) χ (φ.Z v) (UnitaryLift.cO w) j ≠ 1}
  have hc := (UnitaryLift.Pk.pkCof E σ0.S n b0 φ ψ UnitaryLift.Pk.S_closed).1
  have hCand : Cand.Infinite := by
    refine (hG.sdiff (eventually_cofinite.1 hc)).mono ?_
    rintro v ⟨⟨hs, hu, χ, h1, h2⟩, hb⟩
    exact ⟨(not_not.1 hb).1, hs, hu, χ, h1, h2⟩
  have hP : UnitaryLift.Pk.BadPlaceHypotheses (m := m) φ Cand (LocalDivisibilityPredicate m σ0 φ) := by
    refine ⟨fun v Λ hJ KN KD lN lK nK => ?_, fun v hv Λ hJ KN KD lN lK nK hrel => ?_⟩
    · have P := UnitaryLift.Pk.place H n1 hU ψ v.1 (φ.F v)
      have hB : ∀ j, |(φ.Z v j).re| ≤ b0 := fun j => φ.bd _ _
      have hA := P.2.2.2.1 Λ hJ
      have hP0 := P0_eq_whittakerModelOverPlaces P.2.1 hJ hA P.2.2.2.2.1 hB fun w => hIr (v.pf w)
      obtain ⟨p, gen, lp, p0, hL'⟩ := exists_laurent_localData_bad_place n1 P.2.1 hJ hA P.2.2.2.2.1 hB (fun j => hLow _ _) hP0 lN lK nK
      exact ⟨p, gen, lp, p0, hL'.mono fun _ _ h _ => h⟩
    · have P := UnitaryLift.Pk.place H n1 hU ψ v.1 (φ.F v)
      obtain ⟨ho, hs, hu, χ, h1, h2⟩ := hv
      obtain ⟨p, gen, lp, p0, hL'⟩ := UnitaryWhittaker.ShiftedLocalZetaOrder.lp_splitUnramifiedCandidates 0 P.2.1 hJ (P.2.2.2.1 Λ hJ) P.2.2.2.2.1 (fun j => φ.bd _ _) ho hu hs P.2.2.2.2.2.1
        (H.ms E n v.1 (ψ.at v.1) n1 P.1 (φ.F v) ⊥) h1 (by simp only [Complex.ofReal_zero, add_zero]; exact h2) lN lK nK hrel
      refine ⟨p, gen, lp, p0, hL'.mono fun fA fB h hQ 𝒲 ℓ hF W hW c hc R hR hZ => ?_⟩
      have := h hQ 𝒲 ℓ ⟨hF.1, hF.2.2⟩ W hW c hc R hR hZ
      simpa using this
  exact divisibility_of_reference hL2 hL3 (UnitaryLift.Pk.exists_referenceLocalPack H φ n1 hb0 hU hL h31 hCand hP)
theorem localDataIrreducibleLift_holds : LocalDataIrreducibleCase :=
  localDataIrreducibleLift_of_hyps ⟨UnitaryLift.tOK, UnitaryLift.iwasawaPropertiesAll_holds, UnitaryLift.tFlat, UnitaryLift.casselmanShalikaFamiliesAll_holds, UnitaryLift.sec, UnitaryLift.rat, UnitaryLift.spherical_intertwining_factor, UnitaryLift.local_zeta_integral_rational, UnitaryLift.local_zeta_integral_spherical_section, UnitaryLift.unramified_zeta_integral_formula, UnitaryLift.g24, UnitaryLift.unr',
    UnitaryConverseTheorem.tComp UnitaryWhittaker.endGlob_all, UnitaryWhittaker.tNV_all UnitaryLift.loc RankinSelbergTheory.Main.js, UnitaryLift.sphOne, UnitaryLift.tw⟩
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.RestrictedReferenceData
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory UnitaryLift UnitaryLift.Pk UnitaryWhittaker UnitaryWhittaker.ShiftedLocalZetaOrder UnitaryLift.HermitianLaurentSections WhittakerModelReference
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
def ProvisionAtPlaces (φ : Datum σ0.S n b0) (Cand D : Set (RealSubfieldPlacesOutside σ0.S))
    (X : ∀ v : RealSubfieldPlacesOutside σ0.S, FunctionalsOverPlaces (φ.F v) → (ZZ (φ.F v) → ℂ) → (ZZ (φ.F v) → ℂ) → (ℂ → ℂ) →
      (ℂ → LocalEvenUnitary n v.1 → FnL n v.1) → (ℂ → LocalEvenUnitary n v.1 → FnL n v.1) → Prop) : Prop :=
  (∀ v ∈ D, ∀ (Λ : FunctionalsOverPlaces (φ.F v)), IsJacquetFunctionalOverPlaces (φ.F v) (ψ.at v.1) Λ → ∀ KN KD, Laurent (residueCardAbove v.1) KN → Laurent (residueCardAbove v.1) KD → NonzeroOnDiagonalLines KD →
    ∃ p gen, IsLaurentPolynomialInPower (residueCardAbove v.1) p ∧ p ≠ 0 ∧ IsLocalZetaDatum (ψ.at v.1) (φ.F v) Λ (φ.Z v) b0 KN KD False False 1 1 p gen
      (X v Λ KN KD p)) ∧
  ∀ v ∈ Cand, ∀ (Λ : FunctionalsOverPlaces (φ.F v)), IsJacquetFunctionalOverPlaces (φ.F v) (ψ.at v.1) Λ → ∀ KN KD, Laurent (residueCardAbove v.1) KN →
    Laurent (residueCardAbove v.1) KD → NonzeroOnDiagonalLines KD → ((∃ σ 𝒲 z, InT m σ0 σ 𝒲 z) → ∀ χ, IsSat (φ.F v) χ → (∀ j, ‖χ j‖ = 1) →
      ∀ mn md, IntertwinerSphericalSectionFormula (ψ.at v.1) (φ.F v) χ true mn md →
        ∀ z, KN z * (md z * invAsaiLValueAtOne (yD (yV (φ.F v) χ z))) = mn z * invAsaiLValueAtOne (yV (φ.F v) χ z) * KD z) →
    ∃ p gen, IsLaurentPolynomialInPower (residueCardAbove v.1) p ∧ p ≠ 0 ∧ IsLocalZetaDatum (ψ.at v.1) (φ.F v) Λ (φ.Z v) b0 KN KD False True 1 1 p gen
      (X v Λ KN KD p)
theorem reference_of_provisionAtPlaces (H : Hyps) (φ : Datum σ0.S n b0) (n1 : 1 ≤ n) (hb0 : 0 ≤ b0) (hU : Unr E) (hL : Lift m σ0 ℒ)
    (h31 : GammaFactorProportionality m σ0 ℒ) {Cand D : Set (RealSubfieldPlacesOutside σ0.S)} (hCand : Cand.Infinite) {X} (hP : ProvisionAtPlaces (m := m) φ Cand D X)
    {σ' 𝒲' z'} (h' : InT m σ0 σ' 𝒲' z')
    (hD : ∀ v : RealSubfieldPlacesOutside σ0.S, ¬ (Odd (ψ.at v.1) ∧ IsUnramifiedFamily (φ.F v) ∧ IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v.1) → v ∈ D) :
    ExistsReferenceLocalPack (m := m) (ℒ := ℒ) φ Cand X := by
  classical
  have q := fun v : RealSubfieldPlacesOutside σ0.S => q1 v.1
  obtain ⟨Λ, χ, mn, md, hloc, hg⟩ := choices H φ n1 hU
  have hcof := pkCof E σ0.S n b0 φ ψ S_closed
  have hgd' : ∀ᶠ v : RealSubfieldPlacesOutside σ0.S in cofinite, IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v.1 := hcof.2.1 _ (hL.good σ' 𝒲' z' h')
  set Tb := (eventually_cofinite.1 (hcof.1.and hgd')).toFinset
  obtain ⟨v2, hv2C, hv2T⟩ := (hCand.sdiff Tb.finite_toSet).nonempty
  set T := insert v2 Tb
  have hTb : ∀ v ∉ Tb, (Odd (ψ.at v.1) ∧ IsUnramifiedFamily (φ.F v)) ∧ IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v.1 := fun v hv => by
    have : Odd (ψ.at v.1) ∧ IsUnramifiedFamily (φ.F v) ∧ IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v.1 := by simpa [Tb] using hv
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  have hTg : ∀ v ∉ T, (Odd (ψ.at v.1) ∧ IsUnramifiedFamily (φ.F v)) ∧ IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v.1 := fun v hv =>
    hTb v fun h => hv (Finset.mem_insert_of_mem h)
  have gam : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ v : RealSubfieldPlacesOutside σ0.S, ∃ θ, 0 ≤ θ ∧ θ < 1 / 2 ∧ OddUnitaryExponentBound (𝒲 v.1) θ ∧
      ∃ a b, IsGamma (φ.F v) (Λ v) (𝒲 v.1) a b := fun σ 𝒲 z h v => by
    obtain ⟨θ, hθ, hE⟩ := hL.exp σ 𝒲 z h v.1
    exact ⟨max θ 0, le_max_right _ _, max_lt hθ (by norm_num), exponentBound_mono_of_le hE (le_max_left _ _),
      H.g24 E n v.1 (ψ.at v.1) n1 (hloc v).1 (φ.F v) (𝒲 v.1) θ hθ (h.2.2.1.1 v.1) hE (Λ v) (hloc v).2.2.1⟩
  have gam' := gam σ' 𝒲' z' h'
  choose θ' hθ0' hθ' hE' a' b' hab' using gam'
  have unr' : ∀ v : RealSubfieldPlacesOutside σ0.S, Odd (ψ.at v.1) → IsUnramifiedFamily (φ.F v) → IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v.1 → ∀ χ', IsSat (φ.F v) χ' →
      ∀ mn' md', IntertwinerSphericalSectionFormula (ψ.at v.1) (φ.F v) χ' true mn' md' → ∀ z,
        a' v z * gN (φ.F v) (ℒ.at σ' v.1) z * (md' z * invAsaiLValueAtOne (yD (yV (φ.F v) χ' z))) =
          mn' z * invAsaiLValueAtOne (yV (φ.F v) χ' z) * (b' v z * gD (φ.F v) (ℒ.at σ' v.1) z) :=
    fun v ho hu hG χ' hχ' mn' md' hM => H.unr E n v.1 (ψ.at v.1) n1 (hloc v).1 (φ.F v) ⊥ ho hu χ' hχ' mn' md' hM
      (𝒲' v.1) (ℒ.at σ' v.1) (Λ v) (a' v) (b' v) (θ' v) (hθ' v) (h'.2.2.1.1 v.1) (hE' v) hG.2 (hloc v).2.2.1 (hab' v)
  set KN : ∀ v : RealSubfieldPlacesOutside σ0.S, ZZ (φ.F v) → ℂ := fun v => if v ∈ T then fun z => a' v z * gN (φ.F v) (ℒ.at σ' v.1) z
    else fun z => mn v z * invAsaiLValueAtOne (yV (φ.F v) (χ v) z)
  set KD : ∀ v : RealSubfieldPlacesOutside σ0.S, ZZ (φ.F v) → ℂ := fun v => if v ∈ T then fun z => b' v z * gD (φ.F v) (ℒ.at σ' v.1) z
    else fun z => md v z * invAsaiLValueAtOne (yD (yV (φ.F v) (χ v) z))
  have lX : ∀ v, Laurent (residueCardAbove v.1) fun z => a' v z * gN (φ.F v) (ℒ.at σ' v.1) z := fun v =>
    (hab' v).1.mul (laurent_gammaNumerator _ _)
  have lY : ∀ v, Laurent (residueCardAbove v.1) fun z => b' v z * gD (φ.F v) (ℒ.at σ' v.1) z := fun v =>
    (hab' v).2.1.mul (lgD _ _)
  have nY : ∀ v, NonzeroOnDiagonalLines fun z => b' v z * gD (φ.F v) (ℒ.at σ' v.1) z := fun v =>
    nonzeroOnDiagonalLines_mul (q v) (hab' v).2.1 (lgD _ _) (hab' v).2.2.1 (basicL hL h' v.1 (φ.F v)).2.2
  obtain ⟨k, hk⟩ := constantsFromUnramifiedTwist_of_TNV H.nv E n κ ψ m σ0 ℒ n1 hU hL H.ok H.fl H.g24 H.tw σ' 𝒲' z' h'
  set c31 : Rep E n → RealSubfieldPlacesOutside σ0.S → ℂ := fun σ v => gammaFactorProportionalityConstant h31 h' σ v.1
  have hFE : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ v, FunctionalEquationHypothesis (ψ.at v.1) (φ.F v) (Λ v) (KN v) (KD v) (𝒲 v.1) (ℒ.at σ v.1) (c31 σ v) ∧
      ZetaIntegralSphericalSection (ψ.at v.1) (φ.F v) (𝒲 v.1) := by
    intro σ 𝒲 z h v
    have sp := gammaFactorProportionalityConstant_spec H n1 hU h31 h' h
    obtain ⟨θ, hθ0, hθ, hE, a, b, hab⟩ := gam σ 𝒲 z h v
    have e31 := fun y => sp.2.2.2 v.1 (φ.F v) (Λ v) a b (a' v) (b' v) (hloc v).2.2.1 hab (hab' v) y
    refine ⟨⟨h.2.2.1.1 v.1, ⟨θ, hθ0, hθ, hE⟩, H.a22 E n v.1 (ψ.at v.1) n1 (hloc v).1 (φ.F v) (𝒲 v.1), sp.1 v.1,
      (basicL hL h v.1 (φ.F v)).1, a, b, hab, ?_⟩, H.c22 E n v.1 (ψ.at v.1) n1 (hloc v).1 (φ.F v) (𝒲 v.1)⟩
    by_cases hv : v ∈ T
    · intro y
      simp only [KN, KD, if_pos hv]
      linear_combination e31 y
    · obtain ⟨⟨ho, hu⟩, hG⟩ := hTg v hv
      obtain ⟨hχ, hn, hM⟩ := hg v ho hu
      simp only [KN, KD, if_neg hv]
      exact rel_good (a := a) (b := b) (gN := gN (φ.F v) (ℒ.at σ v.1)) (gD := gD (φ.F v) (ℒ.at σ v.1))
        (X := fun z => a' v z * gN (φ.F v) (ℒ.at σ' v.1) z) (Y := fun z => b' v z * gD (φ.F v) (ℒ.at σ' v.1) z)
        (K := fun z => md v z * invAsaiLValueAtOne (yD (yV (φ.F v) (χ v) z))) (N := fun z => mn v z * invAsaiLValueAtOne (yV (φ.F v) (χ v) z))
        (c := c31 σ v) hab.1 hab.2.1 (laurent_gammaNumerator _ _) (lgD _ _) (hM.2.1.mul (SphericalSections.laurent_iAs (SphericalSections.lyD (χ v) hn)))
        (hM.1.mul (SphericalSections.laurent_iAs (SphericalSections.lyV (χ v)))) (lY v) (ne_zero_of_nonzeroOnDiagonalLines (nY v)) (fun y => by linear_combination e31 y)
        fun y => by linear_combination unr' v ho hu hG (χ v) hχ (mn v) (md v) hM y
  refine finish (c31 := c31) (KN := KN) (KD := KD) (Λ := Λ) hv2C (T := T)
    (fun v hv => ⟨(hTg v hv).1.1, (hTg v hv).1.2, (hg v (hTg v hv).1.1 (hTg v hv).1.2).1,
      (hg v (hTg v hv).1.1 (hTg v hv).1.2).2.1⟩) (fun σ 𝒲 z h v => (hFE σ 𝒲 z h v).1) ?_
  refine core_gen φ n1 hb0 S_closed T v2 (Finset.mem_insert_self _ _) Λ KN KD χ mn md hloc
    (fun v p => X v (Λ v) (KN v) (KD v) p) (fun v hv => ?_) (fun v hv => ?_) c31 k (monomialTwistFactor σ0 k z') (monomialTwistFactor_ne_zero _ _ _)
    hFE (fun σ 𝒲 z h => ?_) fun σ 𝒲 z h => ?_
  · have e1 : KN v = fun z => a' v z * gN (φ.F v) (ℒ.at σ' v.1) z := if_pos hv
    have e2 : KD v = fun z => b' v z * gD (φ.F v) (ℒ.at σ' v.1) z := if_pos hv
    by_cases h2 : v = v2
    · subst h2
      rw [eq_true (rfl : v = v)]
      refine hP.2 v hv2C (Λ v) (hloc v).2.2.1 _ _ (e1 ▸ lX v) (e2 ▸ lY v) (e2 ▸ nY v) fun _ χ' hχ' _ mn' md' hM z => ?_
      obtain ⟨⟨ho, hu⟩, hG⟩ := hTb v hv2T
      rw [e1, e2]
      linear_combination unr' v ho hu hG χ' hχ' mn' md' hM z
    · rw [eq_false h2]
      have hb' := (Set.Finite.mem_toFinset _).1 (Finset.mem_of_mem_insert_of_ne hv h2)
      exact hP.1 v (hD v fun hg => hb' ⟨⟨hg.1, hg.2.1⟩, hg.2.2⟩) (Λ v) (hloc v).2.2.1 _ _ (e1 ▸ lX v) (e2 ▸ lY v) (e2 ▸ nY v)
  · obtain ⟨⟨ho, hu⟩, -⟩ := hTg v hv
    obtain ⟨h1, h2, h3⟩ := hg v ho hu
    exact ⟨ho, hu, h1, h2, h3, if_neg hv, if_neg hv⟩
  · filter_upwards [hcof.2.1 _ (hL.good σ 𝒲 z h), hgd', hcof.1] with v hgs hgs' ⟨ho, hu⟩
    obtain ⟨hχ, hn, -⟩ := hg v ho hu
    refine ⟨(gammaFactorProportionalityConstant_spec H n1 hU h31 h' h).2.1 v.1 hgs hgs', hgs, fun W hW W' hW' h1 h2 => ?_,
      fun t ht w i => satakeParameterTrivialBound_holds E n v.1 (φ.F v) (χ v) (ℒ.at σ v.1) t n1 hu hχ hn ht (rootsL hL h v.1 (φ.F v)) w i⟩
    have hWM := h.2.2.1.1 v.1
    exact (H.sph E n v.1 (ψ.at v.1) n1 (hloc v).1 ho).2 (𝒲 v.1) ⟨hWM.1, fun W hW u hu g => hWM.2.1 W hW u hu g⟩
      W hW W' hW' h1 h2
  · have sp := gammaFactorProportionalityConstant_spec H n1 hU h31 h' h
    have fin : (Function.mulSupport (gammaFactorProportionalityConstant h31 h' σ)).Finite := by
      refine (eventually_cofinite.1 ((hL.good σ 𝒲 z h).and (hL.good σ' 𝒲' z' h'))).subset fun v hv => ?_
      simp only [Function.mem_mulSupport] at hv
      exact fun e => hv (sp.2.1 v e.1 e.2)
    rw [pkFin E n κ ψ σ0 _ fin sp.2.2.1, hk σ 𝒲 z h _ ⟨sp.1, sp.2.2.2⟩, mul_assoc, inv_mul_cancel₀ (monomialTwistFactor_ne_zero _ _ _),
      mul_one]
def IrrW {S : Finset (Pl E)} (ψ : UnramifiedTraceCharacter E) (φ : Datum S n b0) (w : Pf E S) : Prop :=
  ∀ Q ≤ φ.P ψ w, IsRightInvariantSpace Q → Q = ⊥ ∨ Q = φ.P ψ w
def IrrOff {S : Finset (Pl E)} (ψ : UnramifiedTraceCharacter E) (φ : Datum S n b0) (B : Set (RealSubfieldPlacesOutside S)) : Prop :=
  ∀ v, (v ∈ B ∨ ¬ IsUnramifiedFamily (φ.F v)) → ∀ w, IrrW ψ φ (v.pf w)
def SplitUnramifiedCandidates (ψ : UnramifiedTraceCharacter E) {S : Finset (Pl E)} (φ : Datum S n b0) : Set (RealSubfieldPlacesOutside S) :=
  {v | Odd (ψ.at v.1) ∧ Split v.1 ∧ IsUnramifiedFamily (φ.F v) ∧ ∃ χ, IsSat (φ.F v) χ ∧
    ∀ w i j, yV (φ.F v) χ (φ.Z v) w i * yV (φ.F v) χ (φ.Z v) (cO w) j ≠ 1}
theorem splitUnramifiedCandidates_infinite {φ : Datum σ0.S n b0} (hG : InfGood ψ φ) : (SplitUnramifiedCandidates ψ φ).Infinite := by
  have hc := (pkCof E σ0.S n b0 φ ψ S_closed).1
  refine (hG.sdiff (eventually_cofinite.1 hc)).mono ?_
  rintro v ⟨⟨hs, hu, χ, h1, h2⟩, hb⟩
  exact ⟨(not_not.1 hb).1, hs, hu, χ, h1, h2⟩
theorem provisionAtPlaces_of_irreducible (H : Hyps) (φ : Datum σ0.S n b0) (n1 : 1 ≤ n) (hU : Unr E) (hLow : ExponentsAboveNegHalf φ) {D : Set (RealSubfieldPlacesOutside σ0.S)}
    (hIr : (∃ σ 𝒲 z, InT m σ0 σ 𝒲 z) → ∀ v ∈ D, ∀ w, IrrW ψ φ (v.pf w)) :
    ProvisionAtPlaces (m := m) φ (SplitUnramifiedCandidates ψ φ) D (LocalDivisibilityPredicate m σ0 φ) := by
  refine ⟨fun v hvD Λ hJ KN KD lN lK nK => ?_, fun v hv Λ hJ KN KD lN lK nK hrel => ?_⟩
  · have P := place H n1 hU ψ v.1 (φ.F v)
    have hB : ∀ j, |(φ.Z v j).re| ≤ b0 := fun j => φ.bd _ _
    have hA := P.2.2.2.1 Λ hJ
    by_cases h𝒯 : ∃ σ 𝒲 z, InT m σ0 σ 𝒲 z
    · have hP0 := P0_eq_whittakerModelOverPlaces P.2.1 hJ hA P.2.2.2.2.1 hB fun w => hIr h𝒯 v hvD w
      obtain ⟨p, gen, lp, p0, hL'⟩ := exists_laurent_localData_bad_place n1 P.2.1 hJ hA P.2.2.2.2.1 hB (fun j => hLow _ _) hP0 lN lK nK
      exact ⟨p, gen, lp, p0, hL'.mono fun _ _ h _ => h⟩
    · obtain ⟨p, lp, p0, gen, h⟩ := loc_bad P.2.1 hJ hA P.2.2.2.2.1 hB lN lK nK
      exact ⟨p, gen, lp, p0, (h _).mono fun _ _ _ h => (h𝒯 h).elim⟩
  · have P := place H n1 hU ψ v.1 (φ.F v)
    obtain ⟨ho, hs, hu, χ, h1, h2⟩ := hv
    obtain ⟨p, gen, lp, p0, hL'⟩ := lp_splitUnramifiedCandidates 0 P.2.1 hJ (P.2.2.2.1 Λ hJ) P.2.2.2.2.1 (fun j => φ.bd _ _) ho hu hs P.2.2.2.2.2.1
      (H.ms E n v.1 (ψ.at v.1) n1 P.1 (φ.F v) ⊥) h1 (by simp only [Complex.ofReal_zero, add_zero]; exact h2) lN lK nK hrel
    refine ⟨p, gen, lp, p0, hL'.mono fun fA fB h hQ 𝒲 ℓ hF W hW c hc R hR hZ => ?_⟩
    have := h hQ 𝒲 ℓ ⟨hF.1, hF.2.2⟩ W hW c hc R hR hZ
    simpa using this
theorem tPackY (H : Hyps) (n1 : 1 ≤ n) (hb0 : 0 ≤ b0) (hU : Unr E) (hL : Lift m σ0 ℒ) (hL2 : Lift2X m σ0 ℒ)
    (hL3 : FamilyMembersTempered m σ0) (h31 : GammaFactorProportionality m σ0 ℒ) : ∃ B : Set (RealSubfieldPlacesOutside σ0.S), B.Finite ∧ ∀ φ : Datum σ0.S n b0, ExponentsAboveNegHalf φ →
      IrrOff ψ φ B → InfGood ψ φ → ∃ pk : LocalPack m σ0 φ, pk.LocalPropertiesAtZero ℒ := by
  by_cases h𝒯 : ∃ σ 𝒲 z, InT m σ0 σ 𝒲 z
  · obtain ⟨σ', 𝒲', z', h'⟩ := h𝒯
    have hg : ∀ᶠ v : RealSubfieldPlacesOutside σ0.S in cofinite, IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v.1 :=
      Subtype.val_injective.tendsto_cofinite.eventually (hL.good σ' 𝒲' z' h')
    refine ⟨_, eventually_cofinite.1 hg, fun φ hLow hIr hG => ?_⟩
    refine divisibility_of_reference hL2 hL3 (reference_of_provisionAtPlaces H φ n1 hb0 hU hL h31 (splitUnramifiedCandidates_infinite hG)
      (provisionAtPlaces_of_irreducible H φ n1 hU hLow (D := {v | ¬ IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v.1 ∨ ¬ IsUnramifiedFamily (φ.F v)}) fun _ v hv => hIr v hv) h' fun v hv => ?_)
    by_cases h1 : IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v.1
    · exact Or.inr fun h2 => hv ⟨h1.1, h2, h1⟩
    · exact Or.inl h1
  · refine ⟨∅, Set.finite_empty, fun φ hLow hIr hG => ?_⟩
    have hP := provisionAtPlaces_of_irreducible (m := m) H φ n1 hU hLow (D := Set.univ) fun h => (h𝒯 h).elim
    exact divisibility_of_reference hL2 hL3 (exists_referenceLocalPack H φ n1 hb0 hU hL h31 (splitUnramifiedCandidates_infinite hG) ⟨fun v => hP.1 v trivial, hP.2⟩)
end CyclicBaseChange.RestrictedReferenceData
end
end
section
open NumberField IsDedekindDomain Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.RestrictedReferenceData
def TPackY : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (κ b0 : ℝ) (ψ : UnitaryLift.UnramifiedTraceCharacter E)
  (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (σ0 : UnitaryLift.Sigma0 ψ n κ) (ℒ : UnitaryLift.LT E n), 1 ≤ n → 0 ≤ b0 → UnitaryLift.Unr E →
  UnitaryLift.Lift m σ0 ℒ → Lift2X m σ0 ℒ → FamilyMembersTempered m σ0 → UnitaryLift.GammaFactorProportionality m σ0 ℒ → ∃ B : Set (UnitaryLift.RealSubfieldPlacesOutside σ0.S), B.Finite ∧
  ∀ φ : UnitaryLift.Datum σ0.S n b0, ExponentsAboveNegHalf φ → IrrOff ψ φ B → UnitaryLift.InfGood ψ φ → ∃ pk : UnitaryLift.LocalPack m σ0 φ, pk.LocalPropertiesAtZero ℒ
def UniformExceptionalNonvanishing : Prop := ∀ (n d n0 : ℕ) (b0 : ℝ), 1 ≤ n → 0 ≤ b0 → UnitaryLift.ForAllUnitaryLiftData n d n0 fun _ _ _ _ _ ψ m σ0 ℒ => Lift2X m σ0 ℒ → FamilyMembersTempered m σ0 →
  ∃ B : Set (UnitaryLift.RealSubfieldPlacesOutside σ0.S), B.Finite ∧ ∀ (φ : UnitaryLift.Datum σ0.S n b0) g k, UnitaryLift.IsNiceWithTwistFactor m σ0 ℒ φ g k → ExponentsAboveNegHalf φ → UnitaryLift.InfGood ψ φ → AsX φ →
    IrrOff ψ φ B → ∃ σ 𝒲 z L, UnitaryLift.InT m σ0 σ 𝒲 z ∧ UnitaryLift.EntireFunctionalEquation ℒ φ σ (fun s => g s * UnitaryLift.monomialTwistFactor σ0 k z) L ∧ L (1 / 2) ≠ 0
section l58
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ Split residueCardAbove invAsaiLValueAtOne yV zc Datum RealSubfieldPlacesOutside ZZ)
open UnitaryConverseTheorem UnitaryConverseTheorem.UnitaryConverseAssembly
theorem uniformExceptionalNonvanishing_of_averagingData (h31 : UnitaryZetaEquation) (hPa : TPackY) (h36 : UnitarySeriesHypotheses) (hPk : AveragingDataFromIdentity) (hNv : NonvanishingFromIdentity) : UniformExceptionalNonvanishing := by
  intro n d n0 b0 hn hb0
  have hb1 : (0 : ℝ) ≤ b0 + n ^ 2 := by positivity
  obtain ⟨ςN, hςN⟩ := hNv n d b0 (b0 + n ^ 2) hn hb0 hb1
  obtain ⟨ςS, hςS⟩ := h36 n d n0 b0 hn hb0
  obtain ⟨κN, hκN⟩ := hςN (max (max ςN ςS) (b0 + 2)) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨κS, hκS⟩ := hςS (max (max ςN ςS) (b0 + 2)) ((le_max_right _ _).trans (le_max_left _ _)) (max κN 0)
  obtain ⟨κE, hκE⟩ := h31 n d n0 hn
  refine ⟨max κS κE, fun κ hκ E _ _ _ hU hd ψ m σ0 ℒ hc hL hL2 hL3 => ?_⟩
  have e31 := hκE κ (le_of_max_le_right hκ) E hU hd ψ m σ0 ℒ hc hL
  obtain ⟨B, hB, hPa'⟩ := hPa E n κ b0 ψ m σ0 ℒ hn hb0 hU hL hL2 hL3 e31
  refine ⟨B, hB, fun φ g kk hNice hLow hIG hAs hIr => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨pk, hP⟩ := hPa' φ hLow hIr hIG
  have hAB := hκS κ (le_of_max_le_left hκ) E hU hd ψ m σ0 ℒ hc hL φ g kk hNice pk
  obtain ⟨⟨χ, hχ⟩, hP2⟩ := id hP
  have key : ∀ x : ℂ, ∏' v, pk.ℓA v x = ∏' v : {v // v ∉ pk.T},
      (invAsaiLValueAtOne (yV (φ.F v.1) (χ v.1) fun j => φ.Z v.1 j + x))⁻¹ := fun x => by
    rw [← tprod_subtype_eq_of_mulSupport_subset (s := {v | v ∉ pk.T}) (f := fun v => pk.ℓA v x)
      fun v hv h => hv (congrFun (pk.hA.1 v h) x)]
    exact tprod_congr fun v => by rw [(hχ v.1 v.2).2.2.2.2]
  obtain ⟨L1, L2, L3, L4⟩ := hAs pk.T χ (fun s => ∏' v, pk.ℓA v s)
    (fun v hv => ⟨(hχ v hv).2.1, (hχ v hv).2.2.1⟩) (funext key)
  refine ExactUnitaryLift.step hPk hU hn hb0 φ pk (le_max_right _ _) (le_max_right _ _) hAB L1 L2 L3 ?_ L4
    (fun 𝒢 => hκN (max κN 0) (le_max_left _ _) E σ0.S 𝒢 hd)
  intro k hk ξ hξ
  obtain ⟨dd, hdd⟩ := hP2 ξ hξ
  refine ⟨dd, fun σ 𝒲 z L hT hFE W R hWR => ?_⟩
  have hL0 : L (1 / 2) = 0 := hcon σ 𝒲 z L hT hFE
  have o1 : 1 ≤ analyticOrderAt L (1 / 2 + ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, add_zero, Order.one_le_iff_ne_zero]
    exact (hFE.1.analyticAt _).analyticOrderAt_ne_zero.2 hL0
  have o2 : ∀ v ∈ pk.T, (k v : ℕ∞) ≤ analyticOrderAt (R v) ((0 : ℝ) : ℂ) := fun v hv => by
    rw [hk v, Complex.ofReal_zero]
    exact hdd σ 𝒲 z hT v hv (W v) (hWR v).1 (R v) (hWR v).2.1 (hWR v).2.2
  push_cast
  rw [add_comm (analyticOrderAt L _)]
  exact add_le_add (Finset.sum_le_sum o2) o1
end l58
section nv
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer UnitaryLift UnitaryConverseTheorem.V UnitaryWhittaker.ShiftedNonvanishingConditional
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter k}
def IsIrreducibleAtBadPlaces {S : Finset (Pl k)} (ψ : UnramifiedTraceCharacter k) (B : Finset (Pl k)) (φ : Datum S n b0) : Prop :=
  ∀ w : Pf k S, (w.1 ∈ B ∨ ¬ (φ.fam w).Unr ∨ ∃ w' : Pf k S, w'.1 = cP w.1 ∧ ¬ (φ.fam w').Unr) → IrrW ψ φ w
open Classical in
def PlacesAbove₃ {S : Finset (Pl k)} {B : Set (RealSubfieldPlacesOutside S)} (hB : B.Finite) : Finset (Pl k) := hB.toFinset.biUnion fun v => v.1.1
theorem off_of {S : Finset (Pl k)} {B : Set (RealSubfieldPlacesOutside S)} (hB : B.Finite) {φ : Datum S n b0} (h : IsIrreducibleAtBadPlaces ψ (PlacesAbove₃ hB) φ) :
    IrrOff ψ φ B := by
  classical
  intro v hv w
  refine h _ ?_
  rcases hv with hv | hv
  · exact Or.inl (Finset.mem_biUnion.2 ⟨v, hB.mem_toFinset.2 hv, w.2⟩)
  · obtain ⟨u, hu⟩ := not_forall.1 hv
    rcases placeOver_eq_or_eq_conj w u with rfl | rfl
    · exact Or.inr (Or.inl hu)
    · exact Or.inr (Or.inr ⟨v.pf (cO w), rfl, hu⟩)
theorem exists_lift_data_with_local_character (hE : TEntX) (h3 : TLift3) (hUL : UnitaryBaseChange.ULiftK) (hDS : UnitaryWhittaker.ExistsGenericUnitaryRepLargeStepTwoConst) (hG : UnitaryWhittaker.EndGlob) (hP : StandardAdditiveCharacterExists) (hUE : UnramifiedCMComparison)
    (hF : UnitaryCuspFamilyBoundExists) (hLF : RankinSelbergLocalFactorProperties) (hLi : LocalFactorsLiftProperties) (hS : RankinSelbergTheory.Sha) (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ)
    (T : AutomorphicTensorProduct.Types k (2 * n + 1)) (κ : ℝ) (hU : AutomorphicTensorProduct.IsUnramifiedCMField k) (hn : 1 ≤ n) : ∃ κ0 : ℕ, ∀ l : AutomorphicTensorProduct.ArithProgressionWeights k, (∀ φ, κ0 ≤ l.st φ) →
    ∃ ψ : UnramifiedTraceCharacter k, (∀ w, ψ.loc w = AutomorphicTensorProduct.ψv w) ∧ ∃ (m : BorelRadicalQuotientMeasure k n) (σ0 : Sigma0 ψ n κ) (ℒ : LT k n), σ0.S = T.S ∧
      σ0.S1 = T.S1 ∧ UnitaryLift.Lift m σ0 ℒ ∧ Lift2X m σ0 ℒ ∧ FamilyMembersTempered m σ0 ∧ UnitaryConverseTheorem.V.LiftRetainedProperties T l m σ0 ℒ := by
  obtain ⟨hUnr, hcv⟩ := hUE k
  have u := hUnr hU
  obtain ⟨k0, hk0⟩ := hDS n κ
  obtain ⟨k1, hk1⟩ := hUL n hn
  refine ⟨max k0 k1 + 1, fun l hl => ?_⟩
  obtain ⟨ψ, hψ, hre⟩ := hP k
  obtain ⟨⟨m⟩, -⟩ := hG k n ψ u hn
  have b0 : ∀ φ, k0 ≤ l.st φ := fun φ => by have := hl φ; omega
  have b1 : ∀ φ, k1 ≤ l.st φ := fun φ => by have := hl φ; omega
  obtain ⟨σ0, hS1, hI, hc0⟩ := exSigma T hcv (hre n) k0 hk0 l b0
  obtain ⟨ℒ, hL, hL2, hL3, hτ⟩ := ExactUnitaryLift.exists_lift2X_lift3 hE h3 T l (fun φ => by have := hl φ; omega) hn u hψ m σ0 hS1 hc0
    (_root_.UnitaryConverseTheorem.tComp hG) hLF hF hLi hS (hk1 k u κ ψ m σ0 (UnitaryConverseTheorem.V.progressionBasePoint l n) (sW l) (fun w => b1 _) hI)
  exact ⟨ψ, hψ, m, σ0, ℒ, S_eq T hcv σ0 hS1, hS1, hL, hL2, hL3, hτ⟩

theorem central_value_ne_zero_of_irreducible {T : AutomorphicTensorProduct.Types k (2 * n + 1)} {l : AutomorphicTensorProduct.ArithProgressionWeights k} {m : BorelRadicalQuotientMeasure k n} {σ0 : Sigma0 ψ n κ} {ℒ : LT k n}
    {S : Finset (Pl k)} {B : Finset (Pl k)} (hS : σ0.S = S) (hS1 : σ0.S1 = T.S1) (hL : UnitaryLift.Lift m σ0 ℒ) (hτ : UnitaryConverseTheorem.V.LiftRetainedProperties T l m σ0 ℒ)
    (h : ∀ (φ' : UnitaryLift.Datum σ0.S n b0) g κ', IsNiceWithTwistFactor m σ0 ℒ φ' g κ' → ExponentsAboveNegHalf φ' → InfGood ψ φ' → AsX φ' → IsIrreducibleAtBadPlaces ψ B φ' →
      ∃ σ 𝒲 z L, InT m σ0 σ 𝒲 z ∧ UnitaryLift.EntireFunctionalEquation ℒ φ' σ (fun s => g s * monomialTwistFactor σ0 κ' z) L ∧ L (1 / 2) ≠ 0)
    (φ : AutomorphicTensorProduct.Datum S n b0) {g κ'} (hN : TwistsHaveFunctionalEquation T l φ g κ') (h1 : ExponentsAboveNegHalf (ofIsobaricDatum φ)) (h2 : InfGood ψ (ofIsobaricDatum φ))
    (h3 : AsX (ofIsobaricDatum φ)) (h4 : IsIrreducibleAtBadPlaces ψ B (ofIsobaricDatum φ)) :
    ∃ τ z, AutomorphicTensorProduct.TwZ T l τ z ∧ ∀ g L, φ.IsFunctionalEquationContinuation τ g L → L (1 / 2) ≠ 0 := by
  subst hS
  obtain ⟨σ, 𝒲, z, L, hT, hF, hne⟩ := h _ g κ' (nice_of hS1 hL hτ φ hN) h1 h2 h3 h4
  obtain ⟨τ, tw, hlf⟩ := hτ σ 𝒲 z hT
  refine ⟨τ, z, tw, fun g' L' hE => ?_⟩
  have a := functionalEquation_ofIsobaricDatum (S_stable σ0) φ ℒ σ hlf (hf_of (S_stable σ0) φ hL hT) hE
  have e : L' = L := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (a.1.differentiableOn.analyticOnNhd isOpen_univ)
      (hF.1.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := ((b0 + 3 : ℝ) : ℂ)) ?_
    have : {s : ℂ | b0 + 2 < s.re} ∈ 𝓝 (((b0 + 3 : ℝ) : ℂ)) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
    filter_upwards [this] with s hs
    have hs' : b0 + 2 ≤ s.re := le_of_lt hs
    exact ((a.2.2 s hs').1).trans ((hF.2.2 s hs').1).symm
  rw [e]; exact hne


theorem nonvanishingUnramifiedCMOrder_of_localFactors (h58 : UniformExceptionalNonvanishing) (hE : TEntX) (h3 : TLift3) (hUL : UnitaryBaseChange.ULiftK) (hDS : UnitaryWhittaker.ExistsGenericUnitaryRepLargeStepTwoConst) (hG : UnitaryWhittaker.EndGlob) (hP : StandardAdditiveCharacterExists)
    (hUE : UnramifiedCMComparison) (hF : UnitaryCuspFamilyBoundExists) (hLF : RankinSelbergLocalFactorProperties) (hLi : LocalFactorsLiftProperties) (hS : RankinSelbergTheory.Sha) : NonvanishingUnramifiedCMOrder := by
  intro k _ _ n T b0 hU hn hp hb
  obtain ⟨κ, hκ⟩ := h58 n (Module.finrank ℚ k) T.S1.card b0 hn hb
  obtain ⟨κ0, h⟩ := exists_lift_data_with_local_character hE h3 hUL hDS hG hP hUE hF hLF hLi hS k n T κ hU hn
  refine ⟨κ0, fun l hl => ?_⟩
  obtain ⟨ψ, hψ, m, σ0, ℒ, hSe, hS1, hL, hL2, hL3, hτ⟩ := h l hl
  obtain ⟨B, hB, hW⟩ := hκ κ le_rfl k ((hUE k).1 hU) rfl ψ m σ0 ℒ (by rw [hS1]) hL hL2 hL3
  refine ⟨PlacesAbove₃ hB, fun φ hN hLow hAs hI hIr => ?_⟩
  obtain ⟨g, κ', hN⟩ := hN
  refine central_value_ne_zero_of_irreducible hSe hS1 hL hτ (fun φ' g κ' hW' a b c d => hW φ' g κ' hW' a b c (off_of hB d)) φ hN hLow (hI ψ) hAs ?_
  intro w hw
  have e : (ofIsobaricDatum φ).P ψ w = φ.P w := by
    show (φ.fam w).FamilyWhittakerModel (ψ.loc w.1) (φ.z w) = (φ.fam w).FamilyWhittakerModel (AutomorphicTensorProduct.ψv w.1) (φ.z w)
    rw [hψ]
  have hA := hIr w (hw.imp_right (Or.imp_right fun ⟨w', h1, h2⟩ => ⟨w', h1.trans ((hUE k).2 w.1).symm, h2⟩))
  show ∀ Q ≤ (ofIsobaricDatum φ).P ψ w, _root_.SymplecticTransfer.IsRightInvariantSpace Q → Q = ⊥ ∨ Q = (ofIsobaricDatum φ).P ψ w
  rw [e]
  exact hA
end nv
end CyclicBaseChange.RestrictedReferenceData
end
end
section
namespace UnitaryConverseTheorem
theorem uliftK : UnitaryBaseChange.ULiftK := UnitaryBaseChange.uLift BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob RankinSelbergTheory.Main.ms RankinSelbergTheory.Main.h2
theorem conv_all : AutomorphicTensorProduct.Conv := convergence_of_unitaryLift uliftK
theorem nonVan_all (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) : AutomorphicTensorProduct.NonVan := nonVanU uliftK I F
end UnitaryConverseTheorem
end
section
namespace CyclicBaseChange
theorem exactLiftProperty_of_zetaEquation (h31 : UnitaryConverseTheorem.UnitaryZetaEquation) (hPa : TPackX) (h36 : UnitaryConverseTheorem.UnitarySeriesHypotheses) (hPk : UnitaryConverseTheorem.AveragingDataFromIdentity) (hNv : UnitaryConverseTheorem.NonvanishingFromIdentity) : ExactLiftProperty :=
  ExactUnitaryLift.exactLiftProperty_of_unitaryZetaEquation h31 hPa h36 hPk hNv
theorem nonvanishingUnramifiedCM_of_lift₂ (h58 : ExactLiftProperty) (hE : TEntX) (h3 : TLift3) (hUL : UnitaryBaseChange.ULiftK) (hDS : UnitaryWhittaker.ExistsGenericUnitaryRepLargeStepTwoConst) (hG : UnitaryWhittaker.EndGlob) (hP : UnitaryLift.StandardAdditiveCharacterExists)
    (hUE : UnitaryLift.UnramifiedCMComparison) (hF : UnitaryLift.UnitaryCuspFamilyBoundExists) (hLF : UnitaryLift.RankinSelbergLocalFactorProperties) (hLi : UnitaryLift.LocalFactorsLiftProperties) (hS : RankinSelbergTheory.Sha) : NonvanishingUnramifiedCM :=
  ExactUnitaryLift.nonvanishingUnramifiedCM_of_localFactors h58 hE h3 hUL hDS hG hP hUE hF hLF hLi hS
theorem nonvanishingUnramifiedCM_of_lift (hPa : TPackX) (hE : TEntX) (h3 : TLift3) : NonvanishingUnramifiedCM :=
  nonvanishingUnramifiedCM_of_lift₂ (exactLiftProperty_of_zetaEquation (UnitaryWhittaker.unitaryZetaEquation_holds UnitaryLift.loc RankinSelbergTheory.Main.js) hPa UnitaryConverseTheorem.st36_holds (UnitaryConverseTheorem.averagingDataFromIdentity_of_local_inputs UnitaryLift.iwasawaPropertiesAll_holds UnitaryLift.ext UnitaryLift.tOK) UnitaryConverseTheorem.nonvanishingFromIdentity_holds) hE h3 UnitaryConverseTheorem.uliftK
    UnitaryWhittaker.existsGenericUnitaryRepLargeStep' UnitaryWhittaker.endGlob_all UnitaryLift.tPsi UnitaryLift.tUnrE (UnitaryLift.tFam' RankinSelbergTheory.Main.sha) UnitaryLift.tLF
    (UnitaryLift.lift RankinSelbergTheory.Main.sha RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.h2) RankinSelbergTheory.Main.sha
end CyclicBaseChange
end
section
namespace CyclicBaseChange
namespace RestrictedReferenceData
theorem tPackY' : TPackY := fun _ _ _ _ _ _ _ _ _ _ _ n1 hb0 hU hL hL2 hL3 h31 =>
  tPackY ⟨UnitaryLift.tOK, UnitaryLift.iwasawaPropertiesAll_holds, UnitaryLift.tFlat, UnitaryLift.casselmanShalikaFamiliesAll_holds, UnitaryLift.sec, UnitaryLift.rat, UnitaryLift.spherical_intertwining_factor, UnitaryLift.local_zeta_integral_rational, UnitaryLift.local_zeta_integral_spherical_section, UnitaryLift.unramified_zeta_integral_formula, UnitaryLift.g24, UnitaryLift.unr',
    UnitaryConverseTheorem.tComp UnitaryWhittaker.endGlob_all, UnitaryWhittaker.tNV_all UnitaryLift.loc RankinSelbergTheory.Main.js, UnitaryLift.sphOne, UnitaryLift.tw⟩ n1 hb0 hU hL hL2 hL3 h31
end RestrictedReferenceData
theorem nonvanishingUnramifiedCMOrder_of_lift (hE : TEntX) (h3 : TLift3) : NonvanishingUnramifiedCMOrder :=
  RestrictedReferenceData.nonvanishingUnramifiedCMOrder_of_localFactors (RestrictedReferenceData.uniformExceptionalNonvanishing_of_averagingData (UnitaryWhittaker.unitaryZetaEquation_holds UnitaryLift.loc RankinSelbergTheory.Main.js) RestrictedReferenceData.tPackY' UnitaryConverseTheorem.st36_holds (UnitaryConverseTheorem.averagingDataFromIdentity_of_local_inputs UnitaryLift.iwasawaPropertiesAll_holds UnitaryLift.ext UnitaryLift.tOK) UnitaryConverseTheorem.nonvanishingFromIdentity_holds)
    hE h3 UnitaryConverseTheorem.uliftK UnitaryWhittaker.existsGenericUnitaryRepLargeStep' UnitaryWhittaker.endGlob_all UnitaryLift.tPsi UnitaryLift.tUnrE (UnitaryLift.tFam' RankinSelbergTheory.Main.sha) UnitaryLift.tLF
    (UnitaryLift.lift RankinSelbergTheory.Main.sha RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.h2) RankinSelbergTheory.Main.sha
end CyclicBaseChange
end
