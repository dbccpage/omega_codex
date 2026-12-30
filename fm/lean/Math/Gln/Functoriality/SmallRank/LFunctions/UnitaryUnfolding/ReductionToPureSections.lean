import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.UnipotentAutomorphism
import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.GoodPlaceRelation
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.MaximalCompactSubgroups
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.QuotientIntegrals
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingPlaceByPlace
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG jG_tG_eq_self tG_jG_eq_self)
open UnitaryWhittaker.UnramifiedFixedVectorUnique (SphOff)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {ψ : UnramifiedTraceCharacter E} {du : Bool}
theorem whittaker_add_smul {f g : AdelicUnitaryNN E n → ℂ} (hf : Continuous f) (hg : Continuous g) (c : ℂ) (x : AdelicUnitaryNN E n) :
    SectionWhittakerValue₂ ψ (f + c • g) x = SectionWhittakerValue₂ ψ f x + c * SectionWhittakerValue₂ ψ g x := by
  simp only [sectionWhittakerValue_eq_integral, ← integral_const_mul]
  rw [← integral_add (integrableOn_whittaker_integrand₃ hf x) ((integrableOn_whittaker_integrand₃ hg x).const_mul _)]
  congr 1; ext u
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
section red
variable {S : Finset (V E)} {fA : LocalSectionFamily₃ E n} {I : Type} [Fintype I] {g0 : I → AdelicUnitaryNN E n → ℂ} {FR0 : I → AdelicUnitaryNN E n → ℂ}
  {fv0 : I → LocalSectionFamily₃ E n} {T : Finset (V E)} (hG : StGSec ψ n)
  (hl : ∀ i, LocSec ψ π du (fv0 i)) (hp : ∀ i, IsPureTensorSection ψ (g0 i) (FR0 i) (fv0 i))
  (hT : ∀ v ∉ T, (∀ i, fv0 i v = fA v) ∧ v ∉ S) (hsph : SphOff ψ π du S fA)
include hG hl hp hT hsph
theorem W_gen (hs0 : ∀ i, Continuous (g0 i)) (c : I → ℂ) {y x : AdelicUnitaryNN E n} (hy : y ∈ ArchimedeanPartUnitaryNN E n) (hx : x ∈ FinitePartUnitaryNN E n) :
    open Classical in SectionWhittakerValue₂ ψ (∑ i, c i • g0 i) (y * x) = (∑ i, (c i * FR0 i y) * ∏ v ∈ T, fv0 i v (evenFinitePlaceProjection v x) 1) *
      ∏ᶠ v, if v ∈ T then 1 else fA v (evenFinitePlaceProjection v x) 1 := by
  classical
  rw [whittaker_sum_smul _ _ hs0, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ v, (if v ∈ T then (1 : ℂ) else fv0 i v (evenFinitePlaceProjection v x) 1) = if v ∈ T then 1 else fA v (evenFinitePlaceProjection v x) 1 := fun v => by
    split_ifs with h
    · rfl
    · rw [(hT v h).1 i]
  rw [pure_T hG (hp i) (hl i) T hy hx]
  simp only [e]
  ring
theorem W_T (hs0 : ∀ i, Continuous (g0 i)) (c : I → ℂ) {y x : AdelicUnitaryNN E n} (hy : y ∈ ArchimedeanPartUnitaryNN E n) (hx : x ∈ FinitePartUnitaryNN E n)
    (h1 : ∀ v ∉ T, evenFinitePlaceProjection v x = 1) :
    SectionWhittakerValue₂ ψ (∑ i, c i • g0 i) (y * x) = ∑ i, (c i * FR0 i y) * ∏ v ∈ T, fv0 i v (evenFinitePlaceProjection v x) 1 := by
  classical
  rw [whittaker_sum_smul _ _ hs0]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ v, (if v ∈ T then (1 : ℂ) else fv0 i v (evenFinitePlaceProjection v x) 1) = 1 := fun v => by
    split_ifs with h
    · rfl
    · rw [h1 v h, (hT v h).1 i]; exact (hsph v (hT v h).2).2.1.1
  rw [pure_T hG (hp i) (hl i) T hy hx]
  simp only [e, finprod_one, mul_one, mul_assoc]
theorem W_line (hI : ∀ v : V E, UnitaryLift.IwasawaProperties n v) (hs0 : ∀ i, Continuous (g0 i)) (c : I → ℂ)
    (hK : ∀ v ∉ S, ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, SymplecticTransfer.rt (jH v k) (∑ i, c i • g0 i) = ∑ i, c i • g0 i) {y : AdelicUnitaryNN E n}
    (hy : y ∈ ArchimedeanPartUnitaryNN E n) [DecidableEq (V E)] {v : V E} (hv : v ∈ T \ S) (x : ∀ v, LocalEvenUnitary n v) :
    ∑ i, (c i * FR0 i y) * ∏ v' ∈ T, fv0 i v' (x v') 1 =
      (∑ i, (c i * FR0 i y) * ∏ v' ∈ T, fv0 i v' (Function.update x v 1 v') 1) * fA v (x v) 1 := by
  obtain ⟨hvT, hvS⟩ := Finset.mem_sdiff.1 hv
  let gs : LocalEvenUnitary n v → FnL n v := ∑ i, ((c i * FR0 i y) * ∏ v' ∈ T.erase v, fv0 i v' (x v') 1) • fv0 i v
  have e : ∀ y', ∑ i, (c i * FR0 i y) * ∏ v' ∈ T, fv0 i v' (Function.update x v y' v') 1 = gs y' 1 := fun y' => by
    simp only [gs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase _ _ hvT, Function.update_self, Finset.prod_congr rfl fun v' hv' => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hv')]]
    ring
  have sg : IsSec (UV ψ π du v) 0 gs := UnitaryLift.Pk.sec_sum _ (fun i => (hl i).1 v) _
  have Kin : ∀ y', ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, gs (y' * k) = gs y' := fun y' k hk => right_inv hG sg (fun y' => by
    rw [← e, ← e]
    obtain ⟨G, g1, g2, g3⟩ := exists_T T (Function.update x v y')
    have hGk : G * jH v k ∈ FinitePartUnitaryNN E n := mul_mem g1 (jH_mem_Hfin v k)
    have off : ∀ v' ∉ T, evenFinitePlaceProjection v' (G * jH v k) = 1 := fun v' h => by
      rw [map_mul, g3 v' h, evenFinitePlaceProjection_jH_of_ne (fun e => h (by rw [e]; exact hvT)), one_mul]
    have A := W_T hG hl hp hT hsph hs0 c hy g1 g3
    have B := W_T hG hl hp hT hsph hs0 c hy hGk off
    have C : SectionWhittakerValue₂ ψ (∑ i, c i • g0 i) (y * (G * jH v k)) = SectionWhittakerValue₂ ψ (∑ i, c i • g0 i) (y * G) := by
      rw [← mul_assoc, ← sectionWhittakerValue_rightTranslate, hK v hvS k hk]
    rw [A, B] at C
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (C.trans (Finset.sum_congr rfl fun i _ => ?_))
    · refine congrArg _ (Finset.prod_congr rfl fun v' h' => ?_)
      by_cases q : v' = v
      · subst q; rw [map_mul, g2 _ h', Function.update_self, evenFinitePlaceProjection_jH, Function.update_self]
      · rw [map_mul, g2 _ h', Function.update_of_ne q, evenFinitePlaceProjection_jH_of_ne q, mul_one, Function.update_of_ne q]
    · exact congrArg _ (Finset.prod_congr rfl fun v' h' => by rw [g2 _ h'])) y'
  have u := (hsph v hvS).2.2.2 gs sg Kin
  have e1 := e (x v)
  rw [Function.update_eq_self] at e1
  rw [e1, e]
  exact congrFun (congrFun u (x v)) 1
end red
theorem reduce (hs : SiegelHeightProperties E n) (hG : StGSec ψ n) (hI : ∀ v : V E, UnitaryLift.IwasawaProperties n v)
    (h1 : ∀ FR fv, ArchimedeanSectionOccurs ψ π du FR → LocSec ψ π du fv → ∃ f, Sec π du f ∧ IsPureTensorSection ψ f FR fv)
    (h2 : ∀ f, Sec π du f → (SectionWhittakerValue₂ ψ f = 0 → f = 0) ∧ ∃ (k : ℕ) (g : Fin k → AdelicUnitaryNN E n → ℂ), f = ∑ j, g j ∧ ∀ j, Sec π du (g j) ∧
      ∃ FR fv, ArchimedeanSectionOccurs ψ π du FR ∧ LocSec ψ π du fv ∧ IsPureTensorSection ψ (g j) FR fv)
    {S : Finset (V E)} {fA : LocalSectionFamily₃ E n} (hsph : SphOff ψ π du S fA) {kk : ℕ} (μ : Fin kk → ℂ → ℂ) (f' : Fin kk → AdelicUnitaryNN E n → ℂ)
    (hμ : ∀ j, Differentiable ℂ (μ j)) (hf : ∀ j, Sec π du (f' j))
    (hK : ∀ (t : ℂ), ∀ v ∉ S, ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, SymplecticTransfer.rt (jH v k) (∑ j, μ j t • f' j) = ∑ j, μ j t • f' j) :
    ∃ (q : ℕ) (m : Fin q → ℂ → ℂ) (g FR : Fin q → AdelicUnitaryNN E n → ℂ) (fv : Fin q → LocalSectionFamily₃ E n),
      (∀ i, Differentiable ℂ (m i) ∧ Sec π du (g i) ∧ ArchimedeanSectionOccurs ψ π du (FR i) ∧ LocSec ψ π du (fv i) ∧ (∀ v ∉ S, fv i v = fA v) ∧
        IsPureTensorSection ψ (g i) (FR i) (fv i)) ∧ ∀ t, ∑ j, μ j t • f' j = ∑ i, m i t • g i := by
  classical
  choose kk' g0 hsum hg0 using fun j => (h2 (f' j) (hf j)).2
  let I := Σ j, Fin (kk' j)
  let g1 : I → AdelicUnitaryNN E n → ℂ := fun i => g0 i.1 i.2
  have hsec : ∀ i : I, Sec π du (g1 i) := fun i => (hg0 i.1 i.2).1
  choose FR0 fv0 ho hl hp using fun i : I => (hg0 i.1 i.2).2
  have hae : ∀ i, ∀ᶠ v : V E in cofinite, fv0 i v = fA v := fun i => by
    filter_upwards [(hl i).2, S.eventually_cofinite_notMem] with v a b
    have u := (hsph v b).2.2.2 (fv0 i v) ((hl i).1 v) fun x k hk => sec_maximalCompactInvariant (hI v) ((hl i).1 v) a.2 x hk
    rw [u, a.1.1, one_smul]
  have hT0 : ∀ᶠ v : V E in cofinite, (∀ i, fv0 i v = fA v) ∧ v ∉ S :=
    (eventually_all.2 hae).and S.eventually_cofinite_notMem
  set T := (eventually_cofinite.1 hT0).toFinset with hTd
  have hT : ∀ v ∉ T, (∀ i, fv0 i v = fA v) ∧ v ∉ S := fun v hv => by
    by_contra h'; exact hv ((Set.Finite.mem_toFinset _).2 h')
  have hST : S ⊆ T := fun v hv => by_contra fun h => (hT v h).2 hv
  let c : I → ℂ := fun i => ∏ v ∈ T \ S, fv0 i v 1 1
  let fv1 : I → LocalSectionFamily₃ E n := fun i v => if v ∈ S then fv0 i v else fA v
  have l1 : ∀ i, LocSec ψ π du (fv1 i) := fun i => by
    refine ⟨fun v => ?_, S.eventually_cofinite_notMem.mono fun v hv => ?_⟩
    · by_cases h : v ∈ S
      · simp only [fv1, if_pos h]; exact (hl i).1 v
      · simp only [fv1, if_neg h]; exact (hsph v h).1
    · simp only [fv1, if_neg hv]; exact ⟨(hsph v hv).2.1, (hsph v hv).2.2.1⟩
  choose g2 s2 p2 using fun i => h1 (FR0 i) (fv1 i) (ho i) (l1 i)
  have eG : ∀ t, ∑ j, μ j t • f' j = ∑ i : I, μ i.1 t • g1 i := fun t => by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [hsum j]
    rw [Finset.smul_sum]
  have key : ∀ t, ∑ j, μ j t • f' j = ∑ i : I, (μ i.1 t * c i) • g2 i := fun t => by
    have d := sec_add (sec_sum Finset.univ (fun j => μ j t) hf)
      (sec_smul (-1) (sec_sum Finset.univ (fun i => μ i.1 t * c i) s2))
    have z := (h2 _ d).1 (funext fun g => ?_)
    · have : ∑ j, μ j t • f' j = (∑ i : I, (μ i.1 t * c i) • g2 i) := by
        have := add_eq_zero_iff_eq_neg.1 z
        rw [this]; simp
      exact this
    · have c1 := (sec_sum Finset.univ (fun j => μ j t) hf (π := π) (du := du)).1
      have c2 := (sec_sum Finset.univ (fun i => μ i.1 t * c i) s2 (π := π) (du := du)).1
      rw [whittaker_add_smul c1 c2]
      obtain ⟨y, hy, x, hx, rfl⟩ : ∃ y ∈ ArchimedeanPartUnitaryNN E n, ∃ x ∈ FinitePartUnitaryNN E n, y * x = g := ⟨_, hI_mem g, _, hF_mem g, hI_hF g⟩
      have hT1 : ∀ v ∉ T, (∀ i, fv1 i v = fA v) ∧ v ∉ S := fun v hv => ⟨fun i => if_neg (hT v hv).2, (hT v hv).2⟩
      have A := W_gen hG hl hp hT hsph (fun i => (hsec i).1) (fun i => μ i.1 t) hy hx
      have B := W_gen hG l1 p2 hT1 hsph (fun i => (s2 i).1) (fun i => μ i.1 t * c i) hy hx
      have R := SymplecticTransfer.GlobalIntertwining.sph_red (X := fun v => LocalEvenUnitary n v) (fun i v z => fv0 i v z 1) (fun v z => fA v z 1) (fun _ => 1)
        (fun i => μ i.1 t * FR0 i y) hST (fun v hv x' => W_line hG hl hp hT hsph hI (fun i => (hsec i).1)
          (fun i => μ i.1 t) (fun v hv k hk => by rw [← eG]; exact hK t v hv k hk) hy hv x') fun v => evenFinitePlaceProjection v x
      rw [eG t, A, B, R]
      have e2 : ∑ i, (μ i.1 t * c i * FR0 i y) * ∏ v ∈ T, fv1 i v (evenFinitePlaceProjection v x) 1 =
          (∑ i, ((μ i.1 t * FR0 i y) * ∏ v ∈ T \ S, fv0 i v 1 1) * ∏ v ∈ S, fv0 i v (evenFinitePlaceProjection v x) 1) *
            ∏ v ∈ T \ S, fA v (evenFinitePlaceProjection v x) 1 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.prod_sdiff hST, Finset.prod_congr rfl (fun v hv => show fv1 i v (evenFinitePlaceProjection v x) 1 = fA v (evenFinitePlaceProjection v x) 1 by
            simp only [fv1, if_neg (Finset.mem_sdiff.1 hv).2]),
          Finset.prod_congr (s₁ := S) rfl (fun v hv => show fv1 i v (evenFinitePlaceProjection v x) 1 = fv0 i v (evenFinitePlaceProjection v x) 1 by
            simp only [fv1, if_pos hv])]
        simp only [c]; ring
      rw [e2]
      simp
  let e := (Fintype.equivFin I).symm
  refine ⟨_, fun i t => μ (e i).1 t * c (e i), fun i => g2 (e i), fun i => FR0 (e i), fun i => fv1 (e i),
    fun i => ⟨(hμ _).mul_const _, s2 _, ho _, l1 _, fun v hv => if_neg hv, p2 _⟩, fun t => ?_⟩
  rw [key t]
  exact (e.sum_comp fun i => (μ i.1 t * c i) • g2 i).symm
end UnitaryWhittaker.UnfoldingPlaceByPlace
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingPlaceByPlace
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG jG_tG_eq_self tG_jG_eq_self)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {ψ : UnramifiedTraceCharacter E} {du : Bool}
section loc
variable {v : V E} {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {ψv : Psi v}
theorem localZetaIntegral_congr (W : LocalOddUnitary n v → ℂ) {f g : LocalEvenUnitary n v → FnL n v} (h : ∀ x, f x 1 = g x 1) : EvenUnitaryZetaIntegral W f = EvenUnitaryZetaIntegral W g := by
  simp only [EvenUnitaryZetaIntegral, h]
theorem zetaIntegrandNorm_congr (W : LocalOddUnitary n v → ℂ) {f g : LocalEvenUnitary n v → FnL n v} (h : ∀ x, f x 1 = g x 1) : zetaIntegrandNorm W f = zetaIntegrandNorm W g := by
  simp only [zetaIntegrandNorm, h]
theorem sum_mul_ZH_eq_zero_of_relation {W : LocalOddUnitary n v → ℂ} (hW : FSmooth W) {ι : Type} [Fintype ι] (c : ι → ℂ) (f : ι → LocalEvenUnitary n v → FnL n v)
    (hf : ∀ l, FSmooth (f l)) (hn : ∀ l, zetaIntegrandNorm W (f l) < ⊤) (h0 : ∀ x, ∑ l, c l * f l x 1 = 0) :
    ∑ l, c l * EvenUnitaryZetaIntegral W (f l) = 0 := by
  let e := (Fintype.equivFin ι).symm
  have := UnitaryLift.Pk.ZH_eq_sum_mul_ZH hW (fun l => c (e l)) 0 (fun l => f (e l)) (fun l => hf _) (fun l => hn _) fun h => by
    show (0 : ℂ) = _
    rw [e.sum_comp fun l => c l * f l h 1, h0]
  rw [← e.sum_comp fun l => c l * EvenUnitaryZetaIntegral W (f l), ← this]
  simp [EvenUnitaryZetaIntegral, doubleCosetIntegral]
theorem flv_flatSection_eq_shift (hI : UnitaryLift.IwasawaProperties n v) (hS : FlatSectionProperties ψv 𝔉 Λ du) {f} (hf : FlatSec 𝔉 Λ du f) (z : ZZ 𝔉) (t : ℂ) (x : LocalEvenUnitary n v)
    {g : LocalSiegelLevi n v} (hg : abA g = 1) : localHeightTwist t (f z) x g = f (fun j => z j + boolSignComplex du * t) x g := by
  obtain ⟨a, b, k, hk, rfl⟩ := hI.2.1 x
  have e : boolSignComplex du * (boolSignComplex du * t) = t := by cases du <;> simp [boolSignComplex]
  rw [(hS.line f hf z _).2 a b k hk g, e, absDet_mul₂, hg, one_mul, localFlatSection_apply]
  congr 2
  exact congrArg _ (hI.2.2.2.1 a b k hk)
theorem differentiable_flv (hG : StGSec ψ n) (f : LocalEvenUnitary n v → FnL n v) (x a) : Differentiable ℂ fun s => localHeightTwist s f x a :=
  (differentiable_id.const_cpow (.inl (by exact_mod_cast (hv_pos hG x).ne'))).mul_const _
theorem fSmooth_flv (hG : StGSec ψ n) {f : LocalEvenUnitary n v → FnL n v} (hf : FSmooth f) (s : ℂ) : FSmooth (localHeightTwist s f) := by
  refine smooth_of_eventually_rightTranslate_eq ?_
  filter_upwards [(UnitaryLift.isOpen_evenIntegralSubgroup (n := n) (v := v)).mem_nhds (one_mem _), hf.mem_nhds (show (1 : LocalEvenUnitary n v) ∈ {h | SymplecticTransfer.rt h f = f} by
    funext x; simp [SymplecticTransfer.rt])] with k hk h2
  funext x
  have e : f (x * k) = f x := congrFun h2 x
  simp only [SymplecticTransfer.rt, localHeightTwist, e, ((hG.1 v 1 0 x).2.2 k hk).1]
theorem stU_one {A : Type} [CommRing A] [StarRing A] : stU (1 : GL (Fin n) A) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show star (((1 : GL (Fin n) A)⁻¹).val j.rev i.rev) = (1 : Matrix (Fin n) (Fin n) A) i j
  by_cases e : i = j <;> simp [one_apply, e, Fin.rev_inj, eq_comm]
def SectionCombinationOnLine (Z : ZZ 𝔉) {m : ℕ} (r : Fin m → ZZ 𝔉 → ℂ) (f : Fin m → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (s : ℂ) : LocalEvenUnitary n v → FnL n v :=
  ∑ l, r l (fun j => Z j + s) • f l fun j => Z j + s
theorem Gl_one (Z : ZZ 𝔉) {m : ℕ} (r : Fin m → ZZ 𝔉 → ℂ) (f : Fin m → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (s : ℂ) (x) :
    SectionCombinationOnLine Z r f s x 1 = ∑ l, r l (fun j => Z j + s) * f l (fun j => Z j + s) x 1 := by
  simp [SectionCombinationOnLine, Finset.sum_apply]
theorem Gl_diff (hS : FlatSectionProperties ψv 𝔉 Λ du) {m : ℕ} {r : Fin m → ZZ 𝔉 → ℂ} {f : Fin m → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hr : ∀ l, LocalFactorsTheory.Laurent (residueCardAbove v) (r l)) (hf : ∀ l, FlatSec 𝔉 Λ du (f l)) (Z : ZZ 𝔉) (x) :
    Differentiable ℂ fun s => SectionCombinationOnLine Z r f s x 1 := by
  simp only [Gl_one]
  exact .fun_sum fun l _ => (LocalZetaIntegrals.ldiff (UnitaryLift.one_lt_placeResidueCard v) (hr l) Z).mul
    (LocalZetaIntegrals.ldiff (UnitaryLift.one_lt_placeResidueCard v) (hS.lau _ (hf l) x 1) Z)
theorem Gl_M (hI : UnitaryLift.IwasawaProperties n v) (hS : FlatSectionProperties ψv 𝔉 Λ true) {f' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (hf : FlatSec 𝔉 Λ true f')
    {D : ZZ 𝔉 → ℂ} {m : ℕ} {r : Fin m → ZZ 𝔉 → ℂ} {f : Fin m → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (h : IsIntertwiningExpansion₂ 𝔉 Λ true f' D r f)
    (Z : ZZ 𝔉) : ∃ X : ℝ, ∀ t : ℂ, X < t.re → ∀ x, D (fun j => Z j + -t) * LocalIntertwiningIntegral t (f' Z) x = SectionCombinationOnLine Z r f (-t) x 1 := by
  obtain ⟨X, hX⟩ := h.2.2.2 (∑ j, |(Z j).re|)
  refine ⟨X, fun t ht x => ?_⟩
  have hb : ∀ j, |(Z j).re| ≤ ∑ j, |(Z j).re| := fun j =>
    Finset.single_le_sum (f := fun j => |(Z j).re|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have := (hX Z hb (-t) (by simpa [dualSignReal] using ht) x 1).2
  rw [Gl_one, ← this]
  congr 1
  simp only [LocalIntertwiningIntegral, SiegelIntertwiningIntegral, stU_one, mul_one]
  congr 1; ext b
  rw [flv_flatSection_eq_shift hI hS hf Z t _ (abA_dSign v)]
  congr 2
  funext j; simp [boolSignComplex]
end loc
theorem sum_archimedeanZetaIntegral_eq_zero {ι : Type} [Fintype ι] {WR : AdelicOddUnitary E n → ℂ} {s : ℂ} (FR : ι → AdelicUnitaryNN E n → ℂ)
    (h : ∀ i, Integrable (zI WR (FR i) s) (haarAny _)) (c : ι → ℂ) (e : ∀ y : ArchimedeanPartUnitaryNN E n, ∑ i, c i * FR i y.1 = 0) :
    ∑ i, c i * ArchimedeanZetaIntegral₂ WR (FR i) s = 0 := by
  simp only [ArchimedeanZetaIntegral₂, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (h i).const_mul _]
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  have := congrArg (fun t => ((βI E n y : ℝ) : ℂ) * WR (emb y.1) * (hH y.1 : ℂ) ^ s * t) (e y)
  simp only [Finset.mul_sum, mul_zero] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  simp only [zI]; ring
theorem apply_fun {ι ι' : Type} [Fintype ι] [Fintype ι'] {WR : AdelicOddUnitary E n → ℂ} {s : ℂ} {FR : ι → AdelicUnitaryNN E n → ℂ} {F0 : ι' → AdelicUnitaryNN E n → ℂ}
    (i1 : ∀ i, Integrable (zI WR (FR i) s) (haarAny _)) (i2 : ∀ i, Integrable (zI WR (F0 i) s) (haarAny _))
    {W : ∀ v : V E, LocalOddUnitary n v → ℂ} {T : Finset (V E)} (hW : ∀ v ∈ T, FSmooth (W v)) {a : ι → LocalSectionFamily₃ E n} {G : LocalSectionFamily₃ E n}
    (ha : ∀ i, ∀ v ∈ T, FSmooth (a i v) ∧ zetaIntegrandNorm (W v) (a i v) < ⊤) (hG : ∀ v ∈ T, FSmooth (G v) ∧ zetaIntegrandNorm (W v) (G v) < ⊤)
    {μ : ι → ℂ} {m0 : ι' → ℂ} {α β : ℂ} (e : ∀ (y : ArchimedeanPartUnitaryNN E n) (x : ∀ v, LocalEvenUnitary n v),
      α * ∑ j, (μ j * FR j y.1) * ∏ v ∈ T, a j v (x v) 1 = β * (∑ j, m0 j * F0 j y.1) * ∏ v ∈ T, G v (x v) 1) :
    α * ∑ j, (μ j * ArchimedeanZetaIntegral₂ WR (FR j) s) * ∏ v ∈ T, EvenUnitaryZetaIntegral (W v) (a j v) =
      β * (∑ j, m0 j * ArchimedeanZetaIntegral₂ WR (F0 j) s) * ∏ v ∈ T, EvenUnitaryZetaIntegral (W v) (G v) := by
  classical
  let A : Option ι → LocalSectionFamily₃ E n := fun i => i.elim G a
  have := SymplecticTransfer.GlobalIntertwining.tens (X := fun v => LocalEvenUnitary n v) (fun i v x => A i v x 1) (fun i v => EvenUnitaryZetaIntegral (W v) (A i v)) T
    (fun v hv c hc => sum_mul_ZH_eq_zero_of_relation (hW v hv) c (fun i => A i v)
      (fun i => by cases i; exacts [(hG v hv).1, (ha _ v hv).1])
      (fun i => by cases i; exacts [(hG v hv).2, (ha _ v hv).2]) hc)
    (fun i => i.elim (-(β * ∑ j, m0 j * ArchimedeanZetaIntegral₂ WR (F0 j) s)) fun j => α * (μ j * ArchimedeanZetaIntegral₂ WR (FR j) s))
    fun x => by
      have := sum_archimedeanZetaIntegral_eq_zero (Sum.elim FR F0) (fun i => by cases i; exacts [i1 _, i2 _])
        (Sum.elim (fun j => α * μ j * ∏ v ∈ T, a j v (x v) 1) fun j => -(β * m0 j * ∏ v ∈ T, G v (x v) 1))
        fun y => by
          have := e y x
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, Finset.sum_mul] at this ⊢
          rw [Finset.sum_congr rfl fun j _ => show _ = α * (μ j * FR j y.1 * ∏ v ∈ T, a j v (x v) 1) by ring, this,
            ← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun j _ => by ring
      rw [← this, Fintype.sum_option, Fintype.sum_sum_type, add_comm]
      simp only [A, Option.elim, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, Finset.sum_mul, neg_mul,
        Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  rw [Fintype.sum_option] at this
  simp only [A, Option.elim, mul_assoc, ← Finset.mul_sum] at this ⊢
  linear_combination this
end UnitaryWhittaker.UnfoldingPlaceByPlace
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingPlaceByPlace
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV jG tG jG_tG_eq_self tG_jG_eq_self AdelicMaximalCompact₂)
open UnitaryWhittaker.Pl (localMatrixEmbedding localMatrixEmbedding_map_complexEval ev_updateOver)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {ψ : UnramifiedTraceCharacter E} {du : Bool}
theorem sec_bd' (hs : SiegelHeightProperties E n) (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) (descentField1 : AutomorphicRepresentationsGL.Cen π.1 0) : SecBd π := fun du f hf =>
  haveI : FiniteDimensional ℂ (𝒯 f) := UnitaryWhittaker.CuspidalAdmissibility.T_fd hf.2.1
  UnitaryWhittaker.CuspidalAdmissibility.sec_bd hs hK descentField1 hf.1 inferInstance hf fun x =>
    Submodule.subset_span ⟨(x, 1), funext fun k => by simp [onK, SymplecticTransfer.rt]⟩
theorem jH_mem_adelicMaximalCompactH {v : V E} {k : LocalEvenUnitary n v} (hk : k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v) : jH v k ∈ AdelicMaximalCompactH E n := by
  classical
  have hk' := mem_KA'.1 (Subgroup.mem_subgroupOf.1 hk)
  have e1 : ∀ (g : LocalEvenUnitary n v) (w : AutomorphicRepresentationsGL.CP E), (UnitaryLift.mat (jH v g)).map (eC w) = 1 := fun g w => localMatrixEmbedding_map_complexEval v _ w
  have e2 : ∀ (g : LocalEvenUnitary n v) (u : AdelicSymplecticBasics.Pl E) i j, (∀ i j, ‖UnitaryLift.mat g i j‖ ≤ 1) → ‖eV u (UnitaryLift.mat (jH v g) i j)‖ ≤ 1 := fun g u i j h => by
    show ‖AutomorphicRepresentationsGL.ev u (UnitaryWhittaker.Pl.updateOver v _ (UnitaryLift.mat g i j))‖ ≤ 1
    rw [ev_updateOver]
    split_ifs with hu
    · exact (semilocalCompletion_norm_le_iff.1 (h i j)) ⟨u, hu⟩
    · by_cases e : i = j <;> simp [e, one_apply]
  refine UnitaryWhittaker.mem_unitaryAdelicMaximalCompact_iff.2 (UnitaryWhittaker.CuspidalAdmissibility.mem_KK_iff_unitary_and_integral.2 ⟨fun w => ?_, fun u => ⟨fun i j => e2 k u i j hk'.1, fun i j => ?_⟩⟩)
  · have := e1 k⁻¹ w
    have h2 := e1 k w
    rw [map_inv] at this
    refine this.trans ?_
    rw [show (jH v k).1.val.map (eC w) = 1 from h2]; simp
  · have := e2 k⁻¹ u i j hk'.2
    rwa [map_inv] at this
theorem fl_mul_of_mem_maximalCompact (hs : SiegelHeightProperties E n) {f : AdelicUnitaryNN E n → ℂ} {κ : AdelicUnitaryNN E n} (hκ : κ ∈ AdelicMaximalCompactH E n) (h : SymplecticTransfer.rt κ f = f) (s : ℂ) (x : AdelicUnitaryNN E n) :
    fl s f (x * κ) = fl s f x := by
  simp only [fl, hs.2.2.2.2.1 x κ hκ]
  rw [show f (x * κ) = f x from congrFun h x]
theorem Mop_K (hs : SiegelHeightProperties E n) {ν : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {f : AdelicUnitaryNN E n → ℂ} {κ : AdelicUnitaryNN E n} (hκ : κ ∈ AdelicMaximalCompactH E n) (h : SymplecticTransfer.rt κ f = f)
    (s : ℂ) (x : AdelicUnitaryNN E n) : Mop ν s f (x * κ) = Mop ν s f x := by
  simp only [Mop, ← mul_assoc, fl_mul_of_mem_maximalCompact hs hκ h]
theorem pure_K (hs : SiegelHeightProperties E n) (h2 : ∀ f, Sec π du f → (SectionWhittakerValue₂ ψ f = 0 → f = 0)) {v : V E} (hI : UnitaryLift.IwasawaProperties n v) {f FR : AdelicUnitaryNN E n → ℂ}
    {fv : LocalSectionFamily₃ E n} (hf : Sec π du f) (hp : IsPureTensorSection ψ f FR fv) (hl : LocSec ψ π du fv)
    (hk : ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, fv v k = fv v 1) {k} (hk' : k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v) : SymplecticTransfer.rt (jH v k) f = f := by
  have d := sec_add (sec_rightTranslate_of_mem_maximalCompact hf (jH_mem_adelicMaximalCompactH hk')) (sec_smul (-1) hf)
  have z := (h2 _ d) (funext fun g => ?_)
  · exact add_eq_zero_iff_eq_neg.1 z |>.trans (by simp)
  · rw [whittaker_add_smul (sec_rightTranslate_of_mem_maximalCompact hf (jH_mem_adelicMaximalCompactH hk')).1 hf.1, sectionWhittakerValue_rightTranslate]
    obtain ⟨y, hy, x, hx, rfl⟩ : ∃ y ∈ ArchimedeanPartUnitaryNN E n, ∃ x ∈ FinitePartUnitaryNN E n, y * x = g := ⟨_, hI_mem g, _, hF_mem g, hI_hF g⟩
    rw [mul_assoc, hp y hy _ (mul_mem hx (jH_mem_Hfin v k)), hp y hy x hx]
    have : ∏ᶠ v', fv v' (evenFinitePlaceProjection v' (x * jH v k)) 1 = ∏ᶠ v', fv v' (evenFinitePlaceProjection v' x) 1 := finprod_congr fun v' => by
      by_cases q : v' = v
      · subst q; rw [map_mul, evenFinitePlaceProjection_jH, sec_maximalCompactInvariant hI (hl.1 _) hk _ hk']
      · rw [map_mul, evenFinitePlaceProjection_jH_of_ne q, mul_one]
    rw [this]; simp
end UnitaryWhittaker.UnfoldingPlaceByPlace
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingPlaceByPlace
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV jG tG jG_tG_eq_self tG_jG_eq_self AdelicMaximalCompact₂)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {ψ : UnramifiedTraceCharacter E} {du : Bool}
def RR : Filter ℂ := comap Complex.re atTop
theorem eventually_of_forall_lt_re {P : ℂ → Prop} (h : ∃ X : ℝ, ∀ s : ℂ, X < s.re → P s) : ∀ᶠ s in RR, P s := by
  obtain ⟨X, h⟩ := h
  exact Filter.eventually_comap.2 ((eventually_gt_atTop X).mono fun b hb a e => h a (e ▸ hb))
theorem exists_forall_lt_re_of_eventually {P : ℂ → Prop} (h : ∀ᶠ s in RR, P s) : ∃ X : ℝ, ∀ s : ℂ, X < s.re → P s := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (Filter.eventually_comap.1 h)
  exact ⟨X, fun s hs => hX _ hs.le s rfl⟩
section loc
variable {v : V E} {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {ψv : Psi v} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)}
theorem api (hL : Loc) (hn : 1 ≤ n) (hok : IsUnramifiedAdditiveDatum ψv) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψv Λ) : FlatFamilyAndSectionProperties ψv 𝔉 Λ := by
  obtain ⟨-, -, -, -, hF, -, hS, -⟩ := hL
  have h1 := (hF E n v ψv hn hok 𝔉 ⊥).2 Λ hJ
  have h2 := hS E n v ψv hn hok 𝔉 ⊥ Λ h1
  exact fun du => ⟨h1 du, h2 du⟩
theorem expG_mono {θ θ' : ℝ} (h : θ ≤ θ') (hE : OddUnitaryExponentBound 𝒲 θ) : OddUnitaryExponentBound 𝒲 θ' := fun w i lam h1 h2 hj =>
  (hE w i lam h1 h2 hj).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ _).le
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg i)))
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (zpow_pos (residueCard_pos₃ _) _).le))
theorem re_far (z₀ : ZZ 𝔉) (j) : |(z₀ j).re| ≤ ∑ j, |(z₀ j).re| :=
  Finset.single_le_sum (f := fun j => |(z₀ j).re|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
theorem zetaIntegrandNorm_flatSection_lt_top {θ : ℝ} (h22 : LocalZetaRationality ψv 𝔉 𝒲) (hθ : 0 ≤ θ) (hW : IsUnitaryWhittakerModel ψv 𝒲) (hE : OddUnitaryExponentBound 𝒲 θ) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψv Λ)
    (hA : FlatFamilyAndSectionProperties ψv 𝔉 Λ) (du : Bool) {W} (hWm : W ∈ 𝒲) {f} (hf : FlatSec 𝔉 Λ du f) (z₀ : ZZ 𝔉) :
    ∃ X : ℝ, ∀ t : ℂ, X < t.re → zetaIntegrandNorm W (f fun j => z₀ j + boolSignComplex du * t) < ⊤ := by
  have h := (h22 θ hθ hW hE Λ hJ hA du W hWm f hf).1
  refine ⟨∑ j, |(z₀ j).re| + θ, fun t ht => h _ fun j => ?_⟩
  have := abs_le.1 (re_far z₀ j)
  cases du <;> simp [UnitaryLift.sgn, boolSignComplex] <;> linarith
theorem zetaIntegrandNorm_flv_lt_top {θ : ℝ} (h22 : LocalZetaRationality ψv 𝔉 𝒲) (hθ : 0 ≤ θ) (hW : IsUnitaryWhittakerModel ψv 𝒲) (hE : OddUnitaryExponentBound 𝒲 θ) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψv Λ)
    (hA : FlatFamilyAndSectionProperties ψv 𝔉 Λ) (hI : UnitaryLift.IwasawaProperties n v) (du : Bool) {W} (hWm : W ∈ 𝒲) {z₀ : ZZ 𝔉} {G} (hG : IsSec (WhittakerModelOverPlaces 𝔉 ψv du z₀) 0 G) :
    ∃ X : ℝ, ∀ t : ℂ, X < t.re → zetaIntegrandNorm W (localHeightTwist t G) < ⊤ := by
  obtain ⟨f, hf, rfl⟩ := (hA du).2.ext z₀ G hG
  obtain ⟨X, hX⟩ := zetaIntegrandNorm_flatSection_lt_top h22 hθ hW hE hJ hA du hWm hf z₀
  refine ⟨X, fun t ht => ?_⟩
  rw [zetaIntegrandNorm_congr W fun x => flv_flatSection_eq_shift hI (hA du).2 hf z₀ t x absDet_one₃]
  exact hX t ht
end loc
theorem UV_le_whittakerModelOverPlaces (p : UnitaryLift.CuspLocalWhittakerData ψ π) (du : Bool) (v : V E) : UV ψ π du v ≤ WhittakerModelOverPlaces (p.F v) (ψ.at v) du (p.Z v) := by
  have h : PlaceTensorSpan (fun w : Ov v => Submodule.span ℂ (AutomorphicRepresentationsGL.Wh (π.loc w.1) (ψ.loc w.1))) ≤
      PlaceTensorSpan fun w => (p.F v w).FamilyWhittakerModel (ψ.at v w) (zc (p.Z v) w) :=
    Submodule.span_mono (Set.image_mono fun W hW w => Submodule.span_le.2 (p.le w.1) (hW w))
  cases du
  · exact h
  · exact Submodule.map_mono h
theorem sec_mono {v : V E} {P Q : Submodule ℂ (FnL n v)} (h : P ≤ Q) {s : ℂ} {f} (hf : IsSec P s f) : IsSec Q s f :=
  ⟨fun x => h (hf.1 x), hf.2⟩
end UnitaryWhittaker.UnfoldingPlaceByPlace
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingPlaceByPlace
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV jG tG jG_tG_eq_self tG_jG_eq_self AdelicMaximalCompact₂)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {ψ : UnramifiedTraceCharacter E} {du : Bool}
  {ν : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))}
theorem W_rel (hs : SiegelHeightProperties E n) (hG : StGSec ψ n) {S : Finset (V E)} {Dt t : ℂ} {f0 : AdelicUnitaryNN E n → ℂ} {q : ℕ} {m : Fin q → ℂ}
    {g FR : Fin q → AdelicUnitaryNN E n → ℂ} {fv : Fin q → LocalSectionFamily₃ E n} (hp : ∀ i, IsPureTensorSection ψ (g i) (FR i) (fv i))
    (hl : ∀ i, LocSec ψ π du (fv i)) (hc : ∀ i, Continuous (g i)) (ho : ∀ i, ∀ v ∉ S, fv i v 1 1 = 1)
    (hM : ∀ z, Dt * Mop ν t f0 z = (hH z : ℂ) ^ (-t) * ∑ i, m i * g i z) {y x : AdelicUnitaryNN E n} (hy : y ∈ ArchimedeanPartUnitaryNN E n)
    (hx : x ∈ FinitePartUnitaryNN E n) (h1 : ∀ v ∉ S, evenFinitePlaceProjection v x = 1) :
    Dt * SectionWhittakerValue₂ ψ (Mop ν t f0) (y * x) = (hH y : ℂ) ^ (-t) * ∑ i, m i * (FR i y * ∏ v ∈ S, localHeightTwist (-t) (fv i v) (evenFinitePlaceProjection v x) 1) := by
  have e1 : Dt * SectionWhittakerValue₂ ψ (Mop ν t f0) (y * x) = SectionWhittakerValue₂ ψ (fl (-t) (∑ i, m i • g i)) (y * x) := by
    simp only [sectionWhittakerValue_eq_integral, ← integral_const_mul]
    congr 1; ext u
    rw [← mul_assoc, hM, fl]
    simp [Finset.sum_apply]
  rw [e1, sectionWhittakerValue_fl hs, whittaker_sum_smul _ _ hc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨-, k2⟩ := pure_split hs hG (hp i) (hl i) (-t) (y * x)
  have e2 : hI (y * x) = y := by rw [map_mul, hI_inf hy, hI_fin hx, mul_one]
  have e3 : ∀ v, evenFinitePlaceProjection v (y * x) = evenFinitePlaceProjection v x := fun v => by rw [map_mul, mem_archimedeanPartUnitaryNN₂.1 hy v, one_mul]
  rw [e2] at k2
  simp only [e3] at k2
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => by
    by_contra h
    exact hv (by show localHeightTwist (-t) (fv i v) (evenFinitePlaceProjection v x) 1 = 1; rw [h1 v h, localFlatSection_apply, hv_eq_one_of_mem_KH hG (one_mem _), ho i v h]; simp)] at k2
  linear_combination (m i) * k2
theorem eis_lin (hsum : ∀ du f, Sec π du f → ∀ s : ℂ, (n : ℝ) / 2 < s.re → ∀ x, Summable fun q : RationalSiegelCosets E n => fl s f (q.out.1 * x))
    {s : ℂ} (hs : (n : ℝ) / 2 < s.re) {k q : ℕ} {a : Fin k → ℂ} {f : Fin k → AdelicUnitaryNN E n → ℂ} (hf : ∀ j, Sec π du (f j))
    {b : Fin q → ℂ} {g : Fin q → AdelicUnitaryNN E n → ℂ} (hg : ∀ i, Sec π du (g i)) (e : ∑ j, a j • f j = ∑ i, b i • g i) (x : AdelicUnitaryNN E n) :
    ∑ j, a j * eis (fl s (f j)) x = ∑ i, b i * eis (fl s (g i)) x := by
  simp only [eis, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun j _ => (hsum du _ (hf j) s hs x).mul_left _,
    ← Summable.tsum_finsetSum fun j _ => (hsum du _ (hg j) s hs x).mul_left _]
  refine tsum_congr fun r => ?_
  have := congrFun e (r.out.1 * x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simp only [fl]
  have l : ∀ (κ : ℕ) (c : Fin κ → ℂ) (F : Fin κ → ℂ) (A : ℂ), ∑ j, c j * (A * F j) = A * ∑ j, c j * F j := fun κ c F A => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [l, l, this]
theorem pair_lin {μ : Measure (AdelicUnitaryNN E n)} {D : Set (AdelicUnitaryNN E n)} {φ : AdelicOddUnitary E n → ℂ} {q : ℕ} (b : Fin q → ℂ) (e : Fin q → AdelicUnitaryNN E n → ℂ)
    (h : ∀ i, IntegrableOn (fun x => φ (emb x) * e i x) D μ) :
    pairII μ D φ (fun x => ∑ i, b i * e i x) = ∑ i, b i * pairII μ D φ (e i) := by
  simp only [pairII, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (h i).const_mul _]
  congr 1; ext x
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
end UnitaryWhittaker.UnfoldingPlaceByPlace
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingPlaceByPlace
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV jG tG jG_tG_eq_self tG_jG_eq_self AdelicMaximalCompact₂)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem zetaIntegrandNorm_sectionCombinationOnLine_lt_top {v : V E} {𝔉 : FamilyOverPlaces n v} {W : LocalOddUnitary n v → ℂ} (hW : FSmooth W) {Z : ZZ 𝔉} {k : ℕ} {r : Fin k → ZZ 𝔉 → ℂ}
    {f : Fin k → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} {s : ℂ} (hs : ∀ l, FSmooth (f l fun j => Z j + s))
    (hn : ∀ l, zetaIntegrandNorm W (f l fun j => Z j + s) < ⊤) : zetaIntegrandNorm W (SectionCombinationOnLine Z r f s) < ⊤ := by
  have e : (fun h => W (emb h) * SectionCombinationOnLine Z r f s h 1) =
      fun h => ∑ l ∈ Finset.univ, r l (fun j => Z j + s) * (W (emb h) * f l (fun j => Z j + s) h 1) := by
    funext h; rw [Gl_one, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [zetaIntegrandNorm, e]
  refine quotientNorm_sum_lt_top _ (fun l _ => ((UnitaryLift.Pk.continuous_zetaIntegrand hW (hs l)).const_mul _ |>.measurable)) fun l _ => ?_
  rw [quotientNorm_const_mul]
  exact ENNReal.mul_lt_top enorm_lt_top (hn l)
theorem placeByPlace_of_pureSectionUnfoldingIdentity (hB : Base) (hL : Loc) (hU : Unr E) (hn : 1 ≤ n) (G : Glob ψ m) (Lf : Lift m σ0 ℒ)
    (hP : UnramifiedFixedVectorUnique.PureSectionUnfoldingIdentity m σ0 ℒ) : DualZetaIntegralTwoExpressions m σ0 ℒ := by
  classical
  intro π descentField1 p S WR FR hFR
  obtain ⟨placeExponent, gH, gEis, gSmV, gFl, gWhR, gGS, -, -, gEx, gConv, -, gEnt, gUnf⟩ := G
  by_cases hgood : ∀ v ∉ S, UnitaryLift.Odd (ψ.at v) ∧ IsUnramifiedFamily (p.F v) ∧ ∀ w : Ov v, (π.loc w.1).Sph
  swap
  · exact ⟨1, 1, ⟨0, fun _ _ => one_ne_zero⟩, fun σ 𝒲 z _ hu =>
      absurd (fun v hv => ⟨(hu v hv).1.1, (hu v hv).2⟩) hgood⟩
  have hIw : UnitaryWhittaker.HasIwasawaDecomposition₂ (unitaryDatumH E n) := hB.1 E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU
  have hM : StMeas (unitaryDatumH E n) := hB.2.2.2.1 E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU
  obtain ⟨⟨ν, F, hq⟩, -⟩ := hM.2.2.2.2 (SymplecticTransfer.maximalParabolicWeight n n)
    (by
      rintro (i | i) <;> have := i.2 <;> simp [unitaryDatumH, SymplecticTransfer.maximalParabolicWeight, this])
    (by
      rintro (i | i) (j | j) h <;> have := i.2 <;> have := j.2 <;>
        simp only [unitaryDatumH, SymplecticTransfer.wtB, Sum.elim_inl, Sum.elim_inr] at h <;> simp [SymplecticTransfer.maximalParabolicWeight, *] <;> omega)
  let μ : Measure (AdelicUnitaryNN E n) := Measure.haar
  obtain ⟨-, ⟨D, hD⟩, -⟩ := hM.2.2.2.1 μ inferInstance
  have hok : ∀ v, IsUnramifiedAdditiveDatum (ψ.at v) := placeExponent.2.2.2.2.2.2.1
  have hLI : ∀ v : V E, UnitaryLift.IwasawaProperties n v := fun v => hL.2.1 E n v (ψ.at v) hn (hok v)
  obtain ⟨fB, sphericalInverseParameterFactor, XB, sphB, hsyB, HB⟩ := hP π descentField1 p S true hgood μ D inferInstance hD
  obtain ⟨fA, syA, XA, sphA, hsyA, HA⟩ := hP π descentField1 p S false hgood μ D inferInstance hD
  have hb : SecBd π := sec_bd' gH hIw.1 descentField1
  obtain ⟨Bf, hBf⟩ := whittaker_intertwining_factorization₂ (du := true) (ψ := ψ) gH gGS hb hq S FR fB
  obtain ⟨XR, hcv⟩ := gConv
  obtain ⟨k0, m0, F0, E0, dE, Obj8, h0, href⟩ := SymplecticTransfer.GlobalIntertwining.exists_reference_sections (Y := ArchimedeanPartUnitaryNN E n)
    (fun t y => (hH y.1 : ℂ) ^ t * Bf t y.1) (fun F => ∃ FR', ArchimedeanSectionOccurs ψ π false FR' ∧ ∀ y : ArchimedeanPartUnitaryNN E n, F y = FR' y.1)
  choose F0' o0 e0 using fun j => (h0 j).2
  refine ⟨fun s => sphericalInverseParameterFactor (-s), fun s => (E0 (-s))⁻¹ * (∑ j, m0 j (-s) * ArchimedeanZetaIntegral₂ WR (F0' j) s) * syA s,
    ⟨XB, fun s hs => hsyB _ (by simp only [Complex.neg_re]; linarith)⟩, ?_⟩
  intro σ 𝒲 z hT hOff hOcc Λ W f' Dv k r f hS
  have GS := fun du => gGS.2.2 π descentField1 du
  have h1t := (GS true).2.2.1
  have h2t := (GS true).2.2.2
  have h1f := (GS false).2.2.1
  have h2f := (GS false).2.2.2
  have hW0 : ∀ v, ∃ W' ∈ 𝒲 v, (v ∈ S → W' = W v) ∧ (v ∉ S → IsNormalizedSphericalOddUnitary W') := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨W v, (hS v hv).2.1, fun _ => rfl, fun h => absurd hv h⟩
    · obtain ⟨-, W', a, t, b, -⟩ := (hOff v hv).1
      exact ⟨W', a, fun h => absurd h hv, fun _ => b⟩
  choose W0 w1 w2 w3 using hW0
  have cS := S.eventually_cofinite_notMem
  have hWp : IsPureTensorOddUnitary 𝒲 W0 := ⟨w1, cS.mono w3⟩
  obtain ⟨fv, f2, f3⟩ : ∃ fv : LocalSectionFamily₃ E n, (∀ v ∈ S, fv v = f' v (p.Z v)) ∧ ∀ v ∉ S, fv v = fB v :=
    ⟨fun v => if v ∈ S then f' v (p.Z v) else fB v, fun v h => if_pos h, fun v h => if_neg h⟩
  have hfv : LocSec ψ π true fv := by
    refine ⟨fun v => ?_, cS.mono fun v hv => ?_⟩
    · by_cases hv : v ∈ S
      · rw [f2 v hv]; exact ⟨(hS v hv).2.2.2.1, ((hS v hv).2.2.1.1 _).2⟩
      · rw [f3 v hv]; exact (sphB v hv).1
    · rw [f3 v hv]; exact ⟨(sphB v hv).2.1, (sphB v hv).2.2.1⟩
  obtain ⟨φ, hφ, hφW⟩ := ((gFl σ hT.1 hT.2.1).2 𝒲 hT.2.2.1).1 WR W0 hOcc hWp
  obtain ⟨f0, hf0, hp0⟩ := h1t FR fv hFR hfv
  obtain ⟨hsum, hEis⟩ := gEis π descentField1 ν F hq
  obtain ⟨Dd, Et, kk, μj, fj, X, dD, D0, hμf, hE, hAut, hbd, hR, hLf⟩ := hEis true f0 hf0
  have hsecf : ∀ j, Sec π false (fj j) := fun j => (hμf j).2
  have hμ := fun j => (hμf j).1
  have Kf0 : ∀ v ∉ S, ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, SymplecticTransfer.rt (jH v k) f0 = f0 := fun v hv k hk =>
    pure_K gH (fun f hf => (h2t f hf).1) (hLI v) hf0 hp0 hfv
      (fun k' hk' => by rw [f3 v hv]; exact (sphB v hv).2.2.1 k' hk') hk
  have hMop : ∀ t : ℂ, X < t.re → ∀ z, Dd t * Mop ν t f0 z = (hH z : ℂ) ^ (-t) * ∑ j, μj j t * fj j z := fun t ht z => by
    have := (hR t ht z).2.2
    rw [Mop, this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [fl]; ring
  have KG : ∀ (t : ℂ), ∀ v ∉ S, ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, SymplecticTransfer.rt (jH v k) (∑ j, μj j t • fj j) = ∑ j, μj j t • fj j :=
    fun t v hv k hk => funext fun x => by
      simp only [SymplecticTransfer.rt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine SymplecticTransfer.GlobalIntertwining.eqR (f := fun t => ∑ j, μj j t * fj j (x * jH v k)) (g := fun t => ∑ j, μj j t * fj j x)
        (.fun_sum fun j _ => (hμ j).mul_const _) (.fun_sum fun j _ => (hμ j).mul_const _) (X := X) (fun t ht => ?_) t
      have a := hMop t ht (x * jH v k)
      rw [Mop_K gH (jH_mem_adelicMaximalCompactH hk) (Kf0 v hv k hk), hMop t ht x, gH.2.2.2.2.1 x _ (jH_mem_adelicMaximalCompactH hk)] at a
      exact (mul_left_cancel₀ (by simp [Complex.cpow_eq_zero_iff, (gH.2.1 x).ne']) a).symm
  obtain ⟨q, mJ, gJ, FRJ, fvJ, hJ, hGJ⟩ := reduce gH gGS hLI h1f h2f sphA μj fj hμ hsecf KG
  have hAPI : ∀ v ∈ S, FlatFamilyAndSectionProperties (ψ.at v) (p.F v) (Λ v) := fun v hv => api hL hn (hok v) (hS v hv).1
  have hIM := fun v (hv : v ∈ S) => (hS v hv).2.2.2.2
  have hWM : ∀ v, IsUnitaryWhittakerModel (ψ.at v) (𝒲 v) := hT.2.2.1.1
  have hFS : ∀ v, ∀ Wx ∈ 𝒲 v, FSmooth Wx := fun v Wx h => (hWM v).1.2.2.1 Wx h
  have hExp : ∀ v, ∃ θ : ℝ, 0 ≤ θ ∧ OddUnitaryExponentBound (𝒲 v) θ := fun v => by
    obtain ⟨θ, -, h⟩ := Lf.exp σ 𝒲 z hT v
    exact ⟨max θ 0, le_max_right _ _, expG_mono (le_max_left _ _) h⟩
  choose θ hθ0 hθ using hExp
  have h22 : ∀ v, UnitaryLift.LocalZetaRationality (ψ.at v) (p.F v) (𝒲 v) := fun v =>
    hL.2.2.2.2.2.2.2.2.2.1 E n v (ψ.at v) hn (hok v) (p.F v) (𝒲 v)
  have nA : ∀ i, ∀ v ∈ S, ∀ᶠ s in RR, zetaIntegrandNorm (W0 v) (localHeightTwist s (fvJ i v)) < ⊤ := fun i v hv =>
    eventually_of_forall_lt_re (zetaIntegrandNorm_flv_lt_top (h22 v) (hθ0 v) (hWM v) (hθ v) (hS v hv).1 (hAPI v hv) (hLI v) false (w1 v)
      (sec_mono (UV_le_whittakerModelOverPlaces p false v) ((hJ i).2.2.2.1.1 v)))
  have nG : ∀ v ∈ S, ∀ l, ∀ᶠ s in RR, zetaIntegrandNorm (W0 v) (f v l fun j => p.Z v j + s) < ⊤ := fun v hv l => eventually_of_forall_lt_re (by
    obtain ⟨X', h⟩ := zetaIntegrandNorm_flatSection_lt_top (h22 v) (hθ0 v) (hWM v) (hθ v) (hS v hv).1 (hAPI v hv) false (w1 v)
      ((hIM v hv).2.2.1 l).2 (p.Z v)
    exact ⟨X', fun t ht => by simpa [boolSignComplex] using h t ht⟩)
  have sG : ∀ v ∈ S, ∀ l (s : ℂ), FSmooth (f v l fun j => p.Z v j + s) := fun v hv l s =>
    (((hIM v hv).2.2.1 l).2.1 _).2.2
  let DS : ℂ → ℂ := fun t => ∏ v ∈ S, Dv v fun j => p.Z v j + -t
  have dDS : Differentiable ℂ DS := .fun_finsetProd fun v hv =>
    (LocalZetaIntegrals.ldiff (UnitaryLift.one_lt_placeResidueCard v) (hIM v hv).1 (p.Z v)).comp differentiable_neg
  have dGl : ∀ v ∈ S, ∀ x, Differentiable ℂ fun t => SectionCombinationOnLine (p.Z v) (r v) (f v) (-t) x 1 := fun v hv x =>
    (Gl_diff (hAPI v hv false).2 (fun l => ((hIM v hv).2.2.1 l).1) (fun l => ((hIM v hv).2.2.1 l).2) (p.Z v) x).comp
      differentiable_neg
  have hMl : ∀ᶠ t in RR, ∀ v ∈ S, ∀ x, Dv v (fun j => p.Z v j + -t) * LocalIntertwiningIntegral t (fv v) x = SectionCombinationOnLine (p.Z v) (r v) (f v) (-t) x 1 :=
    (Filter.eventually_all_finset S).2 fun v hv => eventually_of_forall_lt_re (by
      rw [f2 v hv]; exact Gl_M (hLI v) (hAPI v hv true).2 (hS v hv).2.2.1 (hIM v hv) (p.Z v))
  have hFar : ∀ᶠ t in RR, X < t.re ∧ (n : ℝ) / 2 < t.re := eventually_of_forall_lt_re ⟨max X ((n : ℝ) / 2), fun t ht =>
    ⟨(le_max_left _ _).trans_lt ht, (le_max_right _ _).trans_lt ht⟩⟩
  have key : ∀ (x : ∀ v, LocalEvenUnitary n v) (t : ℂ) (y : ArchimedeanPartUnitaryNN E n),
      E0 t * ∑ i, (DS t * (mJ i t * ∏ v ∈ S, localHeightTwist (-t) (fvJ i v) (x v) 1)) * FRJ i y.1 =
        (Dd t * ∏ v ∈ S, SectionCombinationOnLine (p.Z v) (r v) (f v) (-t) (x v) 1) * ∑ j, m0 j t * F0 j y := fun x t y =>
    href q (fun i t => DS t * (mJ i t * ∏ v ∈ S, localHeightTwist (-t) (fvJ i v) (x v) 1)) (fun i y => FRJ i y.1)
      (fun t => Dd t * ∏ v ∈ S, SectionCombinationOnLine (p.Z v) (r v) (f v) (-t) (x v) 1)
      (fun i => ⟨dDS.mul ((hJ i).1.mul (.fun_finsetProd fun v _ => (differentiable_flv gGS _ _ _).comp differentiable_neg)),
        FRJ i, (hJ i).2.2.1, fun _ => rfl⟩)
      (dD.mul (.fun_finsetProd fun v hv => dGl v hv _)) (exists_forall_lt_re_of_eventually ((hMl.and hFar).mono fun t ht y => by
        obtain ⟨hm, hX, hn2⟩ := ht
        obtain ⟨Xh, g1, g2, g3⟩ := exists_T S x
        have a := hBf f0 fv hf0 hp0 hfv f3 t hn2 y.1 y.2 Xh g1 g3
        have hM' : ∀ z, Dd t * Mop ν t f0 z = (hH z : ℂ) ^ (-t) * ∑ i, mJ i t * gJ i z := fun z => by
          rw [hMop t hX z]
          congr 1
          have := congrFun (hGJ t) z
          simpa [Finset.sum_apply] using this
        have b := W_rel (Dt := Dd t) (m := fun i => mJ i t) gH gGS (fun i => (hJ i).2.2.2.2.2) (fun i => (hJ i).2.2.2.1)
          (fun i => (hJ i).2.1.1) (fun i v hv => by rw [(hJ i).2.2.2.2.1 v hv]; exact (sphA v hv).2.1.1) hM' y.2 g1 g3
        rw [a] at b
        have e5 : ∏ v ∈ S, SectionCombinationOnLine (p.Z v) (r v) (f v) (-t) (x v) 1 = DS t * ∏ v ∈ S, LocalIntertwiningIntegral t (fv v) (evenFinitePlaceProjection v Xh) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun v hv => by rw [g2 v hv]; exact (hm v hv _).symm
        have e6 : ∀ i, ∏ v ∈ S, localHeightTwist (-t) (fvJ i v) (evenFinitePlaceProjection v Xh) 1 = ∏ v ∈ S, localHeightTwist (-t) (fvJ i v) (x v) 1 := fun i =>
          Finset.prod_congr rfl fun v hv => by rw [g2 v hv]
        simp only [e6] at b
        have hAA : (hH y.1 : ℂ) ^ t * (hH y.1 : ℂ) ^ (-t) = 1 := by
          rw [← Complex.cpow_add _ _ (by exact_mod_cast (gH.2.1 y.1).ne')]; simp
        have l : ∑ i, (DS t * (mJ i t * ∏ v ∈ S, localHeightTwist (-t) (fvJ i v) (x v) 1)) * FRJ i y.1 =
            DS t * ∑ i, mJ i t * (FRJ i y.1 * ∏ v ∈ S, localHeightTwist (-t) (fvJ i v) (x v) 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        show ∑ i, (DS t * (mJ i t * ∏ v ∈ S, localHeightTwist (-t) (fvJ i v) (x v) 1)) * FRJ i y.1 =
          (Dd t * ∏ v ∈ S, SectionCombinationOnLine (p.Z v) (r v) (f v) (-t) (x v) 1) * ((hH y.1 : ℂ) ^ t * Bf t y.1)
        rw [l, e5]
        linear_combination (-(DS t * (hH y.1 : ℂ) ^ t)) * b -
          (DS t * ∑ i, mJ i t * (FRJ i y.1 * ∏ v ∈ S, localHeightTwist (-t) (fvJ i v) (x v) 1)) * hAA)) t y
  obtain ⟨DN, hDN⟩ := gEx.2.1 μ inferInstance
  obtain ⟨XU, hUf⟩ := gUnf μ D DN inferInstance hD hDN
  have hEnt := gEnt μ D inferInstance hD σ φ hT.1 hφ
  have hφW' := hφW
  have Left : ∀ᶠ t in RR, pairII μ D φ (Et t) = Dd t * ArchimedeanZetaIntegral₂ WR FR t * sphericalInverseParameterFactor t * LSd ℒ p σ S t *
      ∏ v ∈ S, EvenUnitaryZetaIntegral (W v) (f' v fun j => p.Z v j + -t) := by
    refine (eventually_of_forall_lt_re ⟨max X (max XU XB), fun t ht => ?_⟩ : ∀ᶠ t in RR, X < t.re ∧ XU < t.re ∧ XB < t.re).mono fun t ht => ?_
    · exact ⟨(le_max_left _ _).trans_lt ht, ((le_max_left _ _).trans (le_max_right _ _)).trans_lt ht,
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt ht⟩
    · obtain ⟨h1, h2, h3⟩ := ht
      have e1 : Et t = fun x => Dd t * eis (fl t f0) x := funext fun x => (hR t h1 x).1
      have e2 := HB σ 𝒲 z hT hOff WR W0 φ hOcc hφ w1 w3 hφW FR fv f0 hFR hfv f3 hf0 hp0 t h3
      have e3 : pairII μ D φ (Et t) = Dd t * pairII μ D φ (eis (fl t f0)) := by
        simp only [pairII, e1, ← integral_const_mul]
        congr 1; ext x; ring
      rw [e3, e2, if_pos rfl, Finset.prod_congr rfl fun v hv => ?_]
      · ring
      · rw [w2 v hv, f2 v hv, localZetaIntegral_congr _ fun x => flv_flatSection_eq_shift (hLI v) (hAPI v hv true).2 (hS v hv).2.2.1 (p.Z v) t x absDet_one₃]
        congr 2
        funext j; simp [boolSignComplex]
  have Right : ∀ᶠ s in RR, E0 (-s) ≠ 0 → pairII μ D φ (Et (-s)) * ∏ v ∈ S, Dv v (fun j => p.Z v j + s) =
      Dd (-s) * ((E0 (-s))⁻¹ * (∑ j, m0 j (-s) * ArchimedeanZetaIntegral₂ WR (F0' j) s) * syA s) * PartialLFunctionProduct ℒ p σ S s *
      ∏ v ∈ S, ∑ l, r v l (fun j => p.Z v j + s) * EvenUnitaryZetaIntegral (W v) (f v l fun j => p.Z v j + s) := by
    have c1 : ∀ᶠ s in RR, X < s.re ∧ (n : ℝ) / 2 < s.re ∧ XU < s.re ∧ XA < s.re ∧ XR < s.re :=
      eventually_of_forall_lt_re ⟨max X (max ((n : ℝ) / 2) (max XU (max XA XR))), fun s hs => by
        simp only [max_lt_iff] at hs; exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩⟩
    have c2 : ∀ᶠ s in RR, ∀ i, ∀ v ∈ S, zetaIntegrandNorm (W0 v) (localHeightTwist s (fvJ i v)) < ⊤ :=
      eventually_all.2 fun i => (Filter.eventually_all_finset S).2 (nA i)
    have c3 : ∀ᶠ s in RR, ∀ v ∈ S, ∀ l, zetaIntegrandNorm (W0 v) (f v l fun j => p.Z v j + s) < ⊤ :=
      (Filter.eventually_all_finset S).2 fun v hv => eventually_all.2 (nG v hv)
    filter_upwards [c1, c2, c3] with s a b c hE0
    obtain ⟨a1, a2, a3, a4, a5⟩ := a
    have ht : (-s).re < -X := by simp only [Complex.neg_re]; linarith
    have e1 : ∀ x, Et (-s) x = ∑ i, mJ i (-s) * eis (fl s (gJ i)) x := fun x => by
      rw [hLf _ ht x]
      simp only [neg_neg]
      exact eis_lin hsum a2 hsecf (fun i => (hJ i).2.1) (hGJ (-s)) x
    have hU' := fun i => hUf σ φ π false (gJ i) hT.1 hφ descentField1 (hJ i).2.1 s a3
    have hint : ∀ i, IntegrableOn (fun x => φ (emb x) * eis (fl s (gJ i)) x) D μ := fun i => by
      obtain ⟨⟨h1, B, r', h2⟩, -⟩ := hU' i
      exact hEnt.1 _ B r' h1 h2
    have e2 : pairII μ D φ (Et (-s)) = ∑ i, mJ i (-s) * pairII μ D φ (eis (fl s (gJ i))) := by
      rw [show Et (-s) = fun x => ∑ i, mJ i (-s) * eis (fl s (gJ i)) x from funext e1]
      exact pair_lin _ _ hint
    have e3 : ∀ i, pairII μ D φ (eis (fl s (gJ i))) =
        ArchimedeanZetaIntegral₂ WR (FRJ i) s * syA s * PartialLFunctionProduct ℒ p σ S s * ∏ v ∈ S, EvenUnitaryZetaIntegral (W0 v) (localHeightTwist s (fvJ i v)) := fun i => by
      have := HA σ 𝒲 z hT hOff WR W0 φ hOcc hφ w1 w3 hφW (FRJ i) (fvJ i) (gJ i) (hJ i).2.2.1 (hJ i).2.2.2.1
        (hJ i).2.2.2.2.1 (hJ i).2.1 (hJ i).2.2.2.2.2 s a4
      simpa using this
    have i1 : ∀ i, Integrable (zI WR (FRJ i) s) (haarAny _) := fun i =>
      (hcv σ π false WR (FRJ i) hT.1 descentField1 hOcc (hJ i).2.2.1).1 s a5
    have i2 : ∀ j, Integrable (zI WR (F0' j) s) (haarAny _) := fun j =>
      (hcv σ π false WR (F0' j) hT.1 descentField1 hOcc (o0 j)).1 s a5
    have af := apply_fun (T := S) (W := W0) (a := fun i v => localHeightTwist s (fvJ i v)) (G := fun v => SectionCombinationOnLine (p.Z v) (r v) (f v) s)
      (μ := fun i => mJ i (-s)) (m0 := fun j => m0 j (-s)) (α := E0 (-s) * DS (-s)) (β := Dd (-s)) i1 i2
      (fun v _ => hFS v _ (w1 v)) (fun i v hv => ⟨fSmooth_flv gGS ((hJ i).2.2.2.1.1 v).2.2 s, b i v hv⟩)
      (fun v hv => ⟨(UnitaryLift.Pk.sec_sum (P := ⊤) (s := 0) Finset.univ (f := fun l => f v l fun j => p.Z v j + s)
        (fun l => ((hIM v hv).2.2.1 l).2.1 _) _).2.2, zetaIntegrandNorm_sectionCombinationOnLine_lt_top (hFS v _ (w1 v)) (fun l => sG v hv l s) (c v hv)⟩)
      (fun y x => by
        have k1 := key x (-s) y
        simp only [neg_neg, e0] at k1
        have l : ∑ i, (DS (-s) * (mJ i (-s) * ∏ v ∈ S, localHeightTwist s (fvJ i v) (x v) 1)) * FRJ i y.1 =
            DS (-s) * ∑ i, (mJ i (-s) * FRJ i y.1) * ∏ v ∈ S, localHeightTwist s (fvJ i v) (x v) 1 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [l] at k1
        linear_combination k1)
    have hZ : ∀ v ∈ S, EvenUnitaryZetaIntegral (W0 v) (SectionCombinationOnLine (p.Z v) (r v) (f v) s) =
        ∑ l, r v l (fun j => p.Z v j + s) * EvenUnitaryZetaIntegral (W v) (f v l fun j => p.Z v j + s) := fun v hv => by
      have := UnitaryLift.Pk.ZH_eq_sum_mul_ZH (hFS v _ (w1 v)) (fun l => r v l fun j => p.Z v j + s) (SectionCombinationOnLine (p.Z v) (r v) (f v) s)
        (fun l => f v l fun j => p.Z v j + s) (fun l => sG v hv l s) (c v hv) fun h => Gl_one _ _ _ _ _
      rw [this, w2 v hv]
    have hDS : DS (-s) = ∏ v ∈ S, Dv v (fun j => p.Z v j + s) := by simp only [DS, neg_neg]
    have l2 : ∑ i, mJ i (-s) * (ArchimedeanZetaIntegral₂ WR (FRJ i) s * syA s * PartialLFunctionProduct ℒ p σ S s * ∏ v ∈ S, EvenUnitaryZetaIntegral (W0 v) (localHeightTwist s (fvJ i v))) =
        syA s * PartialLFunctionProduct ℒ p σ S s * ∑ i, (mJ i (-s) * ArchimedeanZetaIntegral₂ WR (FRJ i) s) * ∏ v ∈ S, EvenUnitaryZetaIntegral (W0 v) (localHeightTwist s (fvJ i v)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e2]
    simp only [e3]
    rw [l2, ← Finset.prod_congr rfl hZ, ← hDS]
    have hi := mul_inv_cancel₀ hE0
    refine mul_left_cancel₀ hE0 ?_
    linear_combination (syA s * PartialLFunctionProduct ℒ p σ S s) * af - (Dd (-s) * (∑ j, m0 j (-s) * ArchimedeanZetaIntegral₂ WR (F0' j) s) * syA s * PartialLFunctionProduct ℒ p σ S s *
      ∏ v ∈ S, EvenUnitaryZetaIntegral (W0 v) (SectionCombinationOnLine (p.Z v) (r v) (f v) s)) * hi
  obtain ⟨Xl, hXl⟩ := exists_forall_lt_re_of_eventually Left
  obtain ⟨Xr, hXr⟩ := exists_forall_lt_re_of_eventually Right
  refine ⟨fun s => Dd (-s), fun s => pairII μ D φ (Et (-s)), max Xl Xr, {s | E0 (-s) = 0}, dD.comp differentiable_neg, ?_,
    (hEnt.2 Et hE hAut hbd).comp differentiable_neg, ?_, fun s hs => ?_, fun s hs hb => ?_⟩
  · intro h
    apply D0
    funext x
    simpa using congrFun h (-x)
  · exact SymplecticTransfer.GlobalIntertwining.zeros_count (dE.comp differentiable_neg) fun h => Obj8 (funext fun x => by simpa using congrFun h (-x))
  · have := hXl (-s) (by simp only [Complex.neg_re]; linarith [le_max_left Xl Xr])
    simpa only [neg_neg] using this
  · exact hXr s ((le_max_right _ _).trans_lt hs) hb
end UnitaryWhittaker.UnfoldingPlaceByPlace
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
theorem placeByPlaceAll_of_pureSectionUnfoldingIdentityAll (h : UnramifiedFixedVectorUnique.PureSectionUnfoldingIdentityAll) : PlaceByPlaceStatementAll := fun hB hL hJ E _ _ _ n κ ψ m σ0 ℒ hU hn G Lf =>
  UnfoldingPlaceByPlace.placeByPlace_of_pureSectionUnfoldingIdentity hB hL hU hn G Lf (h hB hL hJ E n κ ψ m σ0 ℒ hU hn G Lf)
end UnitaryWhittaker
end
end
