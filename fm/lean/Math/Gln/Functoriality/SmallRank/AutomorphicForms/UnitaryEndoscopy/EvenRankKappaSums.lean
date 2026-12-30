import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AnisotropicGroup
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.UnitaryCentraliser
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalEulerProduct.InertAndSplitPlaces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryClasses.GramDeterminants
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.SpectralExpansions
import Gln.Functoriality.SmallRank.PadicGroups.Characters.LinearIndependence
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace EvenRankSpectralSide

theorem cS_top (N a : ℕ) : cS N a N = 1 := by
  unfold cS
  have : Finset.powersetCard N (Finset.univ : Finset (Fin N)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin N))
  rw [this]; simp

theorem cS_one (N a : ℕ) (h : a ≤ N) : (cS N a 1 : ℤ) = (-1) ^ a * ((N : ℤ) - 2 * a) := by
  unfold cS
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have e : ∀ s : Fin N, (Finset.univ.filter fun j : Fin N => (j : ℕ) < a ∧ j ∉ ({s} : Finset (Fin N))).card =
      if (s : ℕ) < a then a - 1 else a := by
    intro s
    have c : (Finset.univ.filter fun j : Fin N => (j : ℕ) < a).card = a := by
      rw [Fin.card_filter_val_lt]; omega
    split_ifs with hs
    · have : (Finset.univ.filter fun j : Fin N => (j : ℕ) < a ∧ j ∉ ({s} : Finset (Fin N))) =
          (Finset.univ.filter fun j : Fin N => (j : ℕ) < a).erase s := by
        ext j; simp; tauto
      rw [this, Finset.card_erase_of_mem (by simp [hs]), c]
    · have : (Finset.univ.filter fun j : Fin N => (j : ℕ) < a ∧ j ∉ ({s} : Finset (Fin N))) =
          (Finset.univ.filter fun j : Fin N => (j : ℕ) < a) := by
        ext j; simp
        intro hj e; exact hs (e ▸ hj)
      rw [this, c]
  simp only [e]
  rw [show (∑ s : Fin N, ((-1 : ℤ)) ^ (if (s : ℕ) < a then a - 1 else a)) =
      ∑ s : Fin N, (if (s : ℕ) < a then (-1 : ℤ) ^ (a - 1) else (-1) ^ a) from
    Finset.sum_congr rfl fun s _ => by split_ifs <;> rfl]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Fin.card_filter_val_lt]
  have c2 : (Finset.univ.filter fun j : Fin N => ¬ (j : ℕ) < a).card = N - a := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (fun j : Fin N => (j : ℕ) < a)
    rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [c2, min_eq_right h]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel, nsmul_eq_mul, pow_succ]
    push_cast [Nat.cast_sub h]
    ring

theorem A0_p {E : Type} [Field E] [NumberField E] [IsCMField E] (n : ℕ) (i : (A0 E n).I) : (A0 E n).p i = n + 1 := by
  simp [Arc.p, A0]

theorem gap {N a : ℕ} (s : Fin a ↪o Fin N) (k : ℕ) : ∀ i j : Fin a, i.val + k = j.val → (s i).val + k ≤ (s j).val := by
  induction k with
  | zero => intro i j h; have : i = j := Fin.ext (by omega); subst this; simp
  | succ k ih =>
    intro i j h
    have hj : j.val - 1 < a := by have := j.2; omega
    have h1 := ih i ⟨j.val - 1, hj⟩ (by simp; omega)
    have h2 : (⟨j.val - 1, hj⟩ : Fin a) < j := by
      rw [Fin.lt_def]; simp; omega
    have h3 := s.strictMono h2
    rw [Fin.lt_def] at h3
    omega

theorem sub_anti {N a : ℕ} (l : Fin N → ℤ) (hl : Antitone l) (S : Finset (Fin N)) (h : S.card = a) :
    Antitone (sub l S a) := by
  intro i j hij
  simp only [sub, dif_pos h]
  have h1 : l (S.orderEmbOfFin h j) ≤ l (S.orderEmbOfFin h i) := hl ((S.orderEmbOfFin h).monotone hij)
  have h2 := gap (S.orderEmbOfFin h) (j.val - i.val) i j (by have : i.val ≤ j.val := hij; omega)
  have h3 : i.val ≤ j.val := hij
  omega

section ok
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} {W : UnitaryTraceComparison.Half E} {R R' : Finset (Pl E)} {X : SpectralExpansionFamily E N}

theorem expansion_admissible_mono (h : X.Ok W R) (h' : R ⊆ R') : X.Ok W R' where
  lin := h.lin
  nsp := fun i w hw hR => h.nsp i w hw fun e => hR (h' e)
  sph := fun i w hw hR => h.sph i w hw fun e => hR (h' e)
  ae := h.ae
  fin := h.fin
end ok

section reg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : Arc (E := E) 𝔅 N} (q : HermitianMatrixFrame A)

theorem reg_of (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) (u : Pl E)
    (h : (cp u (q.e (x⁻¹ * rationalUnitaryInclusion b * x).1)).val.charpoly.Separable) : IsRegularSemisimpleUnit (E := E) N b.1 := by
  set P : E[X] := (UnitaryOrbitalIntegral.g0 q b.1).val.charpoly with hP
  have c1 : (q.e (rat b.1)).val.charpoly = P.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
    have e := UnitaryOrbitalIntegral.Fi_ratU_eq_gA q b
    rw [UnitaryOrbitalIntegral.conjugatedFrameEmbedding_apply, UnitaryOrbitalIntegral.val_rationalUnitary] at e
    rw [← UnitaryOrbitalIntegral.char_conj q.x₀ (q.e (rat b.1)), e]
    show ((UnitaryOrbitalIntegral.g0 q b.1).val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).charpoly = _
    rw [Matrix.charpoly_map]
  have c2 : (q.e (x⁻¹ * rationalUnitaryInclusion b * x).1).val.charpoly = P.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
    have e : (q.e (x⁻¹ * rationalUnitaryInclusion b * x).1) = (q.e x.1)⁻¹ * q.e (rat b.1) * q.e x.1 := by
      simp [map_mul, map_inv, UnitaryOrbitalIntegral.val_rationalUnitary]
    rw [e, UnitaryOrbitalIntegral.char_conj, c1]
  rw [TwistedConjugacyHermitianForms.charpoly_cp u _ c2] at h
  have sP : P.Separable := (Polynomial.separable_map _).1 h
  have mp : minpoly E b.1.val = P := by
    rw [← minpoly.algEquiv_eq q.α b.1.val]
    exact TwistedConjugacyHermitianForms.mp_eq _ sP
  refine ⟨mp ▸ sP, ?_⟩
  rw [mp, hP]
  show (q.α b.1.val).charpoly.natDegree = N
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem local_ne_zero_of_productTestFunction_ne_zero {W : UnitaryTraceComparison.Half E} {τ : ProductTestFunction₅ E N} (hS : SimpleTraceFormula.Soft E N) {g : SimpleTraceFormula.GF E N} {u : Pl E} (hu : u ∈ W.W) (h : fG W τ g ≠ 0) :
    τ.f u (cp u g) ≠ 0 := by
  intro e
  apply h
  unfold fG
  split_ifs with hI
  · rw [finprod_mem_def]
    refine finprod_eq_zero _ u (by rw [Set.mulIndicator_of_mem hu, e]) ?_
    refine Filter.eventually_cofinite.1 ?_
    filter_upwards [OrbitalEulerProduct.f_ae hS τ g] with w hw
    by_cases h' : w ∈ W.W
    · rw [Set.mulIndicator_of_mem h', hw]
    · exact Set.mulIndicator_of_notMem h' _
  · rfl
end reg

section val
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ} {W : UnitaryTraceComparison.Half E} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 N}

theorem val_gen (h0 : LocalInputs₃) (hC : UnitaryEllipticCount₂) (hU : UnitaryLift.Unr E) (hN : 0 < N) (hE : Emb A) (q : HermitianMatrixFrame A) (l : AlgebraicWeight₂ A) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅))
    (hM : TrU M l) {ι : Type} {c : ι → ℕ} {Y : ι → Submodule ℂ M.Y} {σ : ι → ∀ w : Pl E, Rp (GLv (Fin N) w)}
    (g : UnitaryTraceExpansion q M W ι c Y σ) (τ : ProductTestFunction₅ E N) (hτ : ∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) :
    (auxiliaryDatum ι (fun i => (c i : ℂ)) σ).val W τ = ∑ a ∈ Finset.range (N + 1), (∏ i, (cS N a (A.p i) : ℂ)) * EndoscopicKappaSum W a (wt l) τ := by
  have S : SoftAt A := h0.2.2.2.2.1 E 𝔅 N A hN
  have hS : SimpleTraceFormula.Soft E N := h0.2.2.2.1 E N
  have hLG : SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := S.2.2.2.1
  obtain ⟨u, huW, hur⟩ := hτ
  let μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨hr, hT⟩ := hM.2 μ hμ
  obtain ⟨hl, t1⟩ := g.tr μ hμ hr τ
  have t2 := hT (fun x => fG W τ (q.e x)) hl (fun b x h => by
    have h1 := local_ne_zero_of_productTestFunction_ne_zero hS huW h
    exact reg_of q b x u (hur _ h1))
  have t3 := hC E N 𝔅 A q hN hU hE l μ hμ hr W τ
  have hV : μ.real {g | q.e g.1 ∈ EverywhereIntegralSet E N} ≠ 0 := by
    have e : {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 | q.e g.1 ∈ EverywhereIntegralSet E N} = (UnitaryOrbitalIntegral.U1 q : Set _) :=
      Set.ext fun _ => (UnitaryOrbitalIntegral.mem_U1 q).symm
    rw [e]
    have o := UnitaryOrbitalIntegral.U1_open q S
    have k := UnitaryOrbitalIntegral.U1_cpt q S
    have p : 0 < μ (UnitaryOrbitalIntegral.U1 q : Set _) := o.measure_pos μ ⟨1, one_mem _⟩
    exact (ENNReal.toReal_pos p.ne' k.measure_lt_top.ne).ne'
  have e := t1.symm.trans (t2.trans t3)
  have hc : ((μ.real {g | q.e g.1 ∈ EverywhereIntegralSet E N} : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hV
  exact mul_left_cancel₀ hc e
end val

def PP (v : ℕ → ℂ) : Prop := ∃ (ι : Type) (s : Finset ι) (r : ι → ℝ) (Z : ι → Multiset ℂ), (∀ i ∈ s, 0 ≤ r i ∧ 0 ∉ Z i) ∧
  ∀ k, v k = ∑ i ∈ s, (r i : ℂ) * ((Z i).map (· ^ (k + 1))).sum
def PS (v : ℕ → ℂ) : Prop := ∃ (ι : Type) (s : Finset ι) (r : ι → ℝ) (Z : ι → Multiset ℂ), (∀ i ∈ s, 0 ≤ r i ∧ 0 ∉ Z i) ∧
  (∀ k, v k = ∑ i ∈ s, (r i : ℂ) * ((Z i).map (· ^ (k + 1))).sum) ∧ ∃ i ∈ s, r i ≠ 0 ∧ Z i ≠ 0

theorem PS.pp {v} (h : PS v) : PP v := by
  obtain ⟨ι, s, r, Z, a, b, -⟩ := h
  exact ⟨ι, s, r, Z, a, b⟩

theorem PP.zero : PP fun _ => 0 := ⟨Empty, ∅, fun _ => 0, fun _ => 0, by simp, by simp⟩

theorem PP.smul {v} (h : PP v) {c : ℝ} (hc : 0 ≤ c) : PP fun k => (c : ℂ) * v k := by
  obtain ⟨ι, s, r, Z, a, b⟩ := h
  refine ⟨ι, s, fun i => c * r i, Z, fun i hi => ⟨mul_nonneg hc (a i hi).1, (a i hi).2⟩, fun k => ?_⟩
  show (c : ℂ) * v k = _
  rw [b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem PS.smul {v} (h : PS v) {c : ℝ} (hc : 0 < c) : PS fun k => (c : ℂ) * v k := by
  obtain ⟨ι, s, r, Z, a, b, i, hi, r0, z0⟩ := h
  refine ⟨ι, s, fun i => c * r i, Z, fun i hi => ⟨mul_nonneg hc.le (a i hi).1, (a i hi).2⟩, fun k => ?_,
    i, hi, mul_ne_zero hc.ne' r0, z0⟩
  show (c : ℂ) * v k = _
  rw [b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem PS.add {v v'} (h : PS v) (h' : PP v') : PS fun k => v k + v' k := by
  obtain ⟨ι, s, r, Z, a, b, i, hi, r0, z0⟩ := h
  obtain ⟨ι', s', r', Z', a', b'⟩ := h'
  refine ⟨ι ⊕ ι', s.disjSum s', Sum.elim r r', Sum.elim Z Z', ?_, fun k => ?_, Sum.inl i, by simpa using hi, r0, z0⟩
  · rintro (x | x) hx
    · exact a x (by simpa using hx)
    · exact a' x (by simpa using hx)
  · show v k + v' k = _
    rw [Finset.sum_disjSum, b, b']
    rfl

theorem PP.add {v v'} (h : PP v) (h' : PP v') : PP fun k => v k + v' k := by
  obtain ⟨ι, s, r, Z, a, b⟩ := h
  obtain ⟨ι', s', r', Z', a', b'⟩ := h'
  refine ⟨ι ⊕ ι', s.disjSum s', Sum.elim r r', Sum.elim Z Z', ?_, fun k => ?_⟩
  · rintro (x | x) hx
    · exact a x (by simpa using hx)
    · exact a' x (by simpa using hx)
  · show v k + v' k = _
    rw [Finset.sum_disjSum, b, b']
    rfl

theorem PP.sum {J : Type} (s : Finset J) (v : J → ℕ → ℂ) (h : ∀ j ∈ s, PP (v j)) : PP fun k => ∑ j ∈ s, v j k := by
  induction s using Finset.induction_on with
  | empty => simpa using PP.zero
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert ha] using this

theorem PS.ne (hP : ∀ (ι : Type) (s : Finset ι) (r : ι → ℝ) (Z : ι → Multiset ℂ), (∀ i ∈ s, 0 ≤ r i ∧ 0 ∉ Z i) →
    (∀ k : ℕ, ∑ i ∈ s, (r i : ℂ) * ((Z i).map (· ^ (k + 1))).sum = 0) → ∀ i ∈ s, r i = 0 ∨ Z i = 0) {v} (h : PS v)
    (h0 : ∀ k, v k = 0) : False := by
  obtain ⟨ι, s, r, Z, a, b, i, hi, r0, z0⟩ := h
  rcases hP ι s r Z a (fun k => by rw [← b, h0]) i hi with e | e
  · exact r0 e
  · exact z0 e
end EvenRankSpectralSide
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace EvenRankSpectralSide

section loc
variable {E : Type} [Field E] [NumberField E] {N : ℕ} {w : Pl E}
def ind (w : Pl E) (N m : ℕ) : GLv (Fin N) w → ℂ := fun g => if g ∈ PrincipalCongruenceSubgroup₆ w N m then (1 : ℂ) else 0
theorem ind_eq (J : Subgroup (GLv (Fin N) w)) : (fun g => if g ∈ J then (1 : ℂ) else 0) = doubleCosetIndicator₄ J 1 := by
  funext g
  have : (∃ a ∈ J, ∃ b ∈ J, g = a * b) ↔ g ∈ J := by
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact J.mul_mem ha hb
    · intro h
      exact ⟨g, h, 1, J.one_mem, by simp⟩
  simp [doubleCosetIndicator₄, this]
theorem principalCongruenceSubgroup_basic_properties (hO : LocalOrbitalIntegralBasics) (N m : ℕ) : IsOpen (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) ∧ IsCompact (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) ∧
    ∀ k ∈ Kw w N, ∀ g ∈ PrincipalCongruenceSubgroup₆ w N m, k * g * k⁻¹ ∈ PrincipalCongruenceSubgroup₆ w N m := by
  obtain ⟨-, -, h3, -, -, h6, -⟩ := hO E w N
  obtain ⟨o, -, c, d⟩ := h6 m
  exact ⟨o, h3.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ o) (fun g hg => ((c g).1 hg).1), d⟩
theorem conjInvariant_congruenceIndicator (hO : LocalOrbitalIntegralBasics) (N m : ℕ) : IsCompactConjugationInvariant (ind w N m) := by
  obtain ⟨o, c, d⟩ := principalCongruenceSubgroup_basic_properties (w := w) hO N m
  refine ⟨?_, fun k hk x => ?_⟩
  · haveI : SimpleTraceFormula.LG (GLv (Fin N) w) := SimpleTraceFormula.gl_borel
    unfold ind; rw [ind_eq]; exact SimpleTraceFormula.SmoothConvolutionOperator.doubleCoset_locConstCompact o c
  · have : k * x * k⁻¹ ∈ PrincipalCongruenceSubgroup₆ w N m ↔ x ∈ PrincipalCongruenceSubgroup₆ w N m := ⟨fun h => by
      have := d _ (inv_mem hk) _ h
      simpa [mul_assoc] using this, fun h => d k hk x h⟩
    simp [ind, this]
theorem biInvariant_congruenceIndicator (N m : ℕ) : BiInv (PrincipalCongruenceSubgroup₆ w N m) (ind w N m) := fun k hk x => by
  simp [ind, Subgroup.mul_mem_cancel_left _ hk, Subgroup.mul_mem_cancel_right _ hk]
theorem one_bi (hO : LocalOrbitalIntegralBasics) (N : ℕ) : BiInv (PrincipalCongruenceSubgroup₆ w N 0) (UnitaryTraceFormula.one w N) := fun k hk x => by
  obtain ⟨-, -, -, -, h5, -⟩ := hO E w N
  rw [h5] at hk
  simp [UnitaryTraceFormula.one, Subgroup.mul_mem_cancel_left _ hk, Subgroup.mul_mem_cancel_right _ hk]
theorem conjInvariant_unitIndicator (hO : LocalOrbitalIntegralBasics) (N : ℕ) : IsCompactConjugationInvariant (UnitaryTraceFormula.one w N) := (hO E w N).2.2.2.1
end loc

section fam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
structure Fam (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (u : Pl E) (f : ℕ → GLv (Fin N) u → ℂ) (m : ℕ) (τs : ℕ → ProductTestFunction₅ E N) : Prop where
  fu : ∀ k, (τs k).f u = f k
  fs : ∀ k, ∀ w ∈ W.W, w ∈ S → w ≠ u → (τs k).f w = ind w N m
  fo : ∀ k, ∀ w ∈ W.W, w ∉ S → (τs k).f w = UnitaryTraceFormula.one w N

theorem ex_fam (hO : LocalOrbitalIntegralBasics) (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (u : Pl E) (hu : u ∈ S) (f : ℕ → GLv (Fin N) u → ℂ)
    (hf : ∀ k, IsCompactConjugationInvariant (f k)) (m : ℕ) : ∃ τs, Fam W S u f m τs := by
  let g : ∀ w : Pl E, GLv (Fin N) w → ℂ := fun w => if w ∈ S then ind w N m else UnitaryTraceFormula.one w N
  have hg : ∀ w, IsCompactConjugationInvariant (g w) := fun w => by
    by_cases h : w ∈ S
    · simp only [g, if_pos h]; exact conjInvariant_congruenceIndicator hO N m
    · simp only [g, if_neg h]; exact conjInvariant_unitIndicator hO N
  let G : ℕ → ∀ w : Pl E, GLv (Fin N) w → ℂ := fun k => Function.update g u (f k)
  refine ⟨fun k => ⟨G k, fun w => ?_, ?_⟩, ?_, ?_, ?_⟩
  · by_cases h : w = u
    · subst h; simp only [G, Function.update_self]; exact hf k
    · simp only [G]; rw [Function.update_of_ne h]; exact hg w
  · have : ∀ᶠ w in cofinite, w ∉ S := S.finite_toSet.compl_mem_cofinite
    filter_upwards [this] with w hw
    have : w ≠ u := fun e => hw (e ▸ hu)
    simp only [G]
    rw [Function.update_of_ne this]
    simp only [g, if_neg hw]
  · intro k; show G k u = f k; simp only [G, Function.update_self]
  · intro k w _ hw e
    show Function.update g u (f k) w = _
    rw [Function.update_of_ne e]; simp only [g, if_pos hw]
  · intro k w _ hw
    have : w ≠ u := fun e => hw (e ▸ hu)
    show Function.update g u (f k) w = _
    rw [Function.update_of_ne this]; simp only [g, if_neg hw]

variable {W : UnitaryTraceComparison.Half E} {S : Finset (Pl E)} {u : Pl E} {f : ℕ → GLv (Fin N) u → ℂ} {m : ℕ} {τs : ℕ → ProductTestFunction₅ E N} {R : Finset (Pl E)}

theorem expansionTerm_eq_prod_filter (X : SpectralExpansionFamily E N) (i : X.ι) (τ : ProductTestFunction₅ E N) (h : ∀ w ∈ W.W, w ∉ S → X.θ i w (τ.f w) = 1) :
    X.tm W i τ = ∏ w ∈ S.filter (· ∈ W.W), X.θ i w (τ.f w) := by
  unfold SpectralExpansionFamily.tm
  refine finprod_mem_eq_prod_of_inter_mulSupport_eq _ ?_
  ext w
  simp only [Set.mem_inter_iff, Function.mem_mulSupport, Finset.coe_filter, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨⟨by_contra fun c => b (h w a c), a⟩, b⟩
  · rintro ⟨⟨-, a⟩, b⟩
    exact ⟨a, b⟩

structure Loc (X : SpectralExpansionFamily E N) (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (u : Pl E) (f : ℕ → GLv (Fin N) u → ℂ) (m : ℕ) (i : X.ι)
    (c : ℝ) (r : Pl E → ℝ) (Z : Multiset ℂ) : Prop where
  c0 : 0 ≤ c
  ce : X.c i = c
  one : ∀ w ∈ W.W, w ∉ S → X.θ i w (UnitaryTraceFormula.one w N) = 1
  r0 : ∀ w ∈ W.W, w ∈ S → w ≠ u → 0 ≤ r w
  re : ∀ w ∈ W.W, w ∈ S → w ≠ u → X.θ i w (ind w N m) = r w
  z0 : 0 ∉ Z
  ze : ∀ k, X.θ i u (f k) = (Z.map (· ^ (k + 1))).sum

theorem term_eq {X : SpectralExpansionFamily E N} (Fm : Fam W S u f m τs) (hu : u ∈ S) (huW : u ∈ W.W) {i : X.ι} {c r Z} (L : Loc X W S u f m i c r Z)
    (k : ℕ) : X.c i * X.tm W i (τs k) =
      ((c * ∏ w ∈ (S.filter (· ∈ W.W)).erase u, r w : ℝ) : ℂ) * (Z.map (· ^ (k + 1))).sum := by
  rw [expansionTerm_eq_prod_filter (S := S) X i (τs k) fun w a b => by rw [Fm.fo k w a b]; exact L.one w a b,
    ← Finset.mul_prod_erase _ _ (Finset.mem_filter.2 ⟨hu, huW⟩), Fm.fu, L.ze, L.ce,
    Finset.prod_congr rfl (g := fun w => (r w : ℂ)) fun w hw => by
      obtain ⟨a, b⟩ := Finset.mem_erase.1 hw
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 b
      rw [Fm.fs k w b2 b1 a, L.re w b2 b1 a]]
  push_cast
  ring

theorem fin_sup (hO : LocalOrbitalIntegralBasics) {X : SpectralExpansionFamily E N} (hX : X.Ok W R) (Fm : Fam W S u f m τs) (hu : u ∈ S) (huW : u ∈ W.W)
    (hf : ∀ k, BiInv (PrincipalCongruenceSubgroup₆ u N 1) (f k)) (T : Set X.ι)
    (h1 : ∀ i ∈ T, ∀ w ∈ W.W, w ∉ S → X.θ i w (UnitaryTraceFormula.one w N) = 1) :
    ∃ s0 : Finset X.ι, (↑s0 ⊆ T) ∧ ∀ s : Finset X.ι, s0 ⊆ s → (↑s ⊆ T) → ∀ k,
      ∑ᶠ i ∈ T, X.c i * X.tm W i (τs k) = ∑ i ∈ s, X.c i * X.tm W i (τs k) := by
  let m' : Pl E → ℕ := fun w => if w = u then 1 else if w ∈ S then m else 0
  have hm : ∀ᶠ w in cofinite, m' w = 0 := by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with w hw
    have hw' : w ∉ S := hw
    have : w ≠ u := fun e => hw' (e ▸ hu)
    simp [m', this, hw']
  have hF := hX.fin m' hm
  have hB : ∀ k, ∀ w ∈ W.W, BiInv (PrincipalCongruenceSubgroup₆ w N (m' w)) ((τs k).f w) := fun k w hw => by
    by_cases e : w = u
    · subst e
      simp only [m', if_true]; rw [Fm.fu]; exact hf k
    · by_cases s : w ∈ S
      · simp only [m', if_neg e, if_pos s]; rw [Fm.fs k w hw s e]; exact biInvariant_congruenceIndicator N m
      · simp only [m', if_neg e, if_neg s]; rw [Fm.fo k w hw s]; exact one_bi hO N
  refine ⟨(hF.toFinset).filter (· ∈ T), fun i hi => (Finset.mem_filter.1 hi).2, fun s h0 hs k => ?_⟩
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext i
  simp only [Set.mem_inter_iff, Function.mem_support, Finset.mem_coe]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨h0 (Finset.mem_filter.2 ⟨hF.mem_toFinset.2 ?_, a⟩), b⟩
    have c0 := left_ne_zero_of_mul b
    have t0 := right_ne_zero_of_mul b
    rw [expansionTerm_eq_prod_filter (S := S) X i (τs k) (fun w a' b' => by rw [Fm.fo k w a' b']; exact h1 i a w a' b')] at t0
    refine ⟨c0, fun w hw => ⟨(τs k).f w, (τs k).cj w, hB k w hw, ?_⟩⟩
    by_cases s' : w ∈ S
    · exact (Finset.prod_ne_zero_iff.1 t0) w (Finset.mem_filter.2 ⟨s', hw⟩)
    · rw [Fm.fo k w hw s', h1 i a w hw s']; exact one_ne_zero
  · rintro ⟨a, b⟩; exact ⟨hs a, b⟩

theorem spectralSum_all (hO : LocalOrbitalIntegralBasics) {X : SpectralExpansionFamily E N} (hX : X.Ok W R) (Fm : Fam W S u f m τs) (hu : u ∈ S) (huW : u ∈ W.W)
    (hf : ∀ k, BiInv (PrincipalCongruenceSubgroup₆ u N 1) (f k)) (T : Set X.ι) (hL : ∀ i ∈ T, ∃ c r Z, Loc X W S u f m i c r Z) :
    PP fun k => ∑ᶠ i ∈ T, X.c i * X.tm W i (τs k) := by
  choose! cc rr ZZ hL using hL
  obtain ⟨s0, hs0, h⟩ := fin_sup hO hX Fm hu huW hf T fun i hi => (hL i hi).one
  refine ⟨X.ι, s0, fun i => cc i * ∏ w ∈ (S.filter (· ∈ W.W)).erase u, rr i w, ZZ, fun i hi =>
    ⟨mul_nonneg (hL i (hs0 hi)).c0 (Finset.prod_nonneg fun w hw => ?_), (hL i (hs0 hi)).z0⟩, fun k => ?_⟩
  · obtain ⟨a, b⟩ := Finset.mem_erase.1 hw
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 b
    exact (hL i (hs0 hi)).r0 w b2 b1 a
  · refine (h s0 subset_rfl hs0 k).trans ?_
    exact Finset.sum_congr rfl fun i hi => term_eq Fm hu huW (hL i (hs0 hi)) k

theorem ps_all (hO : LocalOrbitalIntegralBasics) {X : SpectralExpansionFamily E N} (hX : X.Ok W R) (Fm : Fam W S u f m τs) (hu : u ∈ S) (huW : u ∈ W.W)
    (hf : ∀ k, BiInv (PrincipalCongruenceSubgroup₆ u N 1) (f k)) (T : Set X.ι) (i₀ : X.ι) (h₀ : i₀ ∈ T)
    (hL : ∀ i ∈ T, ∃ c r Z, Loc X W S u f m i c r Z ∧ (i = i₀ → c ≠ 0 ∧ (∀ w ∈ W.W, w ∈ S → w ≠ u → r w ≠ 0) ∧ Z ≠ 0)) :
    PS fun k => ∑ᶠ i ∈ T, X.c i * X.tm W i (τs k) := by
  choose! cc rr ZZ hL hQ using hL
  obtain ⟨s0, hs0, h⟩ := fin_sup hO hX Fm hu huW hf T fun i hi => (hL i hi).one
  have hs : (↑(insert i₀ s0) : Set X.ι) ⊆ T := fun i hi => by
    rcases Finset.mem_insert.1 hi with rfl | e
    · exact h₀
    · exact hs0 e
  refine ⟨X.ι, insert i₀ s0, fun i => cc i * ∏ w ∈ (S.filter (· ∈ W.W)).erase u, rr i w, ZZ, fun i hi =>
    ⟨mul_nonneg (hL i (hs hi)).c0 (Finset.prod_nonneg fun w hw => ?_), (hL i (hs hi)).z0⟩, fun k => ?_,
    i₀, Finset.mem_insert_self _ _, ?_, (hQ i₀ h₀ rfl).2.2⟩
  · obtain ⟨a, b⟩ := Finset.mem_erase.1 hw
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 b
    exact (hL i (hs hi)).r0 w b2 b1 a
  · refine (h _ (Finset.subset_insert _ _) hs k).trans ?_
    exact Finset.sum_congr rfl fun i hi => term_eq Fm hu huW (hL i (hs hi)) k
  · refine mul_ne_zero (hQ i₀ h₀ rfl).1 (Finset.prod_ne_zero_iff.2 fun w hw => ?_)
    obtain ⟨a, b⟩ := Finset.mem_erase.1 hw
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 b
    exact (hQ i₀ h₀ rfl).2.1 w b2 b1 a
end fam
end EvenRankSpectralSide
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace EvenRankSpectralSide

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {W : UnitaryTraceComparison.Half E} {μ : AutomorphicRepresentationsGL.Hecke E} {R : Finset (Pl E)}

theorem a_eq {l l' : AlgebraicWeight₂ (A0 E n)} (h : wt l = wt l') : l.a = l'.a := by
  have hc : ∀ i : AutomorphicRepresentationsGL.CP E, l.a (AutomorphicRepresentationsGL.coE i) = l'.a (AutomorphicRepresentationsGL.coE i) := fun i => congrFun h i
  funext φ
  have hv : (InfinitePlace.mk φ).IsComplex := IsTotallyComplex.isComplex _
  let i : AutomorphicRepresentationsGL.CP E := ⟨InfinitePlace.mk φ, hv⟩
  have hi : AutomorphicRepresentationsGL.coE i = (InfinitePlace.mk φ).embedding := rfl
  rcases InfinitePlace.embedding_mk_eq φ with e | e
  · rw [← e, ← hi]; exact hc i
  · have e2 : φ = ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) := by
      rw [hi, e]; exact (star_star φ).symm
    funext j
    rw [e2, l.cj, l'.cj, hc i]

structure WeightExpansionData (W : UnitaryTraceComparison.Half E) (μ : AutomorphicRepresentationsGL.Hecke E) (R : Finset (Pl E)) (n : ℕ) where
  l : AlgebraicWeight₂ (A0 E n)
  D : DefiniteUnitaryForms₂ l
  ι : Type
  c : ι → ℕ
  Y : ι → Submodule ℂ D.M.Y
  σ : ι → ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w)
  g : UnitaryTraceExpansion D.q D.M W ι c Y σ
  X : SpectralExpansionFamily E (n + 1)
  ok : X.Ok W R
  rep : X.Rep W (St W (wt l))
  key : ∀ S u lam τ, R ⊆ S → u ∈ S → u ∈ W.W → IsRegularUnitOutside W S u τ → (X.part W S lam τ ≠ 0 → ∃ B, IsIsobaricOfWeightAndSatakeSystem W (wt l) lam B) ∧
    ((¬ IsNoncuspidalSystem W (wt l) lam ∨ ∃ w ∈ S, w ∈ W.W ∧ CuspLoc (τ.f w)) →
      (auxiliaryDatum ι (fun i => c i) σ).part W S lam τ = 2 * X.part W S lam τ)

theorem ex_df (h0 : LocalInputs₃) (hGD : DefiniteGroupStatement) (hF : StandardFrameExistence) (l : AlgebraicWeight₂ (A0 E n)) : Nonempty (DefiniteUnitaryForms₂ l) := by
  obtain ⟨-, q, e, -⟩ := hF.1 E n
  obtain ⟨M, i, a, t⟩ := hGD h0 E (n + 1) (StandardMatrixAlgebra E (n + 1)) (A0 E n) q (Nat.succ_pos n) (fun _ _ => rfl) l
  exact ⟨⟨q, e, M, i, a, t⟩⟩

theorem exists_weightExpansionData_weight_eq (h : SpectralInputs) (hK : Key) (hm : IsSplittingCharacter μ) (hR : UnrOff μ R) (hb : IsLargeCMField E (n + 1)) (w : Wt E (n + 1))
    (hw : ∀ i, Antitone (w i)) : ∃ p : WeightExpansionData W μ R n, wt p.l = w := by
  obtain ⟨h0, hl0, -, -, -, -, -, hL, -, -, hF, hG, hD, -⟩ := h
  obtain ⟨l, hl⟩ := hF.2 E (StandardMatrixAlgebra E (n + 1)) (n + 1) (A0 E n) (Nat.succ_pos n) w hw
  obtain ⟨D⟩ := ex_df h0 hD hF l
  obtain ⟨ι, c, Y, σ, g⟩ := hG h0 hl0 hL E (n + 1) (StandardMatrixAlgebra E (n + 1)) (A0 E n) D.q (Nat.succ_pos n) D.M D.tr.1 W
  obtain ⟨X, a, b, d⟩ := hK E W μ R hm hR n hb l D ι c Y σ g
  exact ⟨⟨l, D, ι, c, Y, σ, g, X, a, b, d⟩, hl⟩

def WeightExpansionData.H (p : WeightExpansionData W μ R n) : SpectralExpansionFamily E (n + 1) := auxiliaryDatum p.ι (fun i => (p.c i : ℂ) / 2) p.σ
def WeightExpansionData.G (p : WeightExpansionData W μ R n) : SpectralExpansionFamily E (n + 1) := auxiliaryDatum p.ι (fun i => (p.c i : ℂ)) p.σ

theorem WeightExpansionData.twistedExpansion_admissible (p : WeightExpansionData W μ R n) : p.H.Ok W R where
  lin := p.g.ok.lin
  nsp := fun i w hw hR => p.g.ok.nsp i w hw (by simp)
  sph := fun i w hw hR => p.g.ok.sph i w hw (by simp)
  ae := p.g.ok.ae
  fin := fun m hm => (p.g.ok.fin m hm).subset fun i hi => by
    refine ⟨fun e => hi.1 ?_, hi.2⟩
    show (p.c i : ℂ) / 2 = 0
    rw [show (auxiliaryDatum p.ι (fun i => (p.c i : ℂ)) p.σ).c i = (p.c i : ℂ) from rfl] at e
    rw [e, zero_div]

theorem WeightExpansionData.unitaryExpansion_admissible (p : WeightExpansionData W μ R n) : p.G.Ok W R := expansion_admissible_mono p.g.ok (Finset.empty_subset _)

theorem WeightExpansionData.H_part (p : WeightExpansionData W μ R n) (S lam τ) : p.H.part W S lam τ = (1 / 2) * p.G.part W S lam τ := by
  show ∑ᶠ i ∈ {i | p.H.In W S lam i}, ((p.c i : ℂ) / 2) * p.H.tm W i τ = _
  unfold WeightExpansionData.G SpectralExpansionFamily.part
  rw [mul_finsum_mem]
  refine finsum_congr fun i => finsum_congr fun _ => ?_
  show ((p.c i : ℂ) / 2) * p.H.tm W i τ = (1 / 2) * ((p.c i : ℂ) * p.H.tm W i τ)
  ring

theorem part_ne {N : ℕ} {X : SpectralExpansionFamily E N} {S : Finset (Pl E)} {lam} {τ : ProductTestFunction₅ E N} (h : X.part W S lam τ ≠ 0) : ∃ i, X.In W S lam i := by
  by_contra c
  apply h
  have : {i | X.In W S lam i} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun i hi => c ⟨i, hi⟩
  unfold SpectralExpansionFamily.part
  rw [this]
  simp

theorem spherical_and_satake_of_eq_some {N : ℕ} {ι : Type} {c : ι → ℂ} {σ : ι → ∀ w : Pl E, Rp (GLv (Fin N) w)} {i : ι} {w : Pl E} {α : Multiset ℂ}
    (h : (auxiliaryDatum ι c σ).s i w = some α) : (σ i w).Sph ∧ AutomorphicTensorProduct.sat (σ i w) = α := by
  simp only [auxiliaryDatum] at h
  split_ifs at h with e
  exact ⟨e, Option.some.inj h⟩

section iso
variable {N : ℕ} {l : Wt E N}
def IsUnitaryCongruentIsobaric (B : AutomorphicTensorProduct.Isob E) : Prop := ∀ π ∈ B, π.f.Unitary ∧ ∃ φ, CyclicBaseChange.Cong 1 (CyclicBaseChange.exI φ π)

theorem iso_eq (hS : StrongMultiplicityOneSplit) {lam B₀ B} (hg : IsUnitaryCongruentIsobaric B₀) (h₀ : IsIsobaricOfWeightAndSatakeSystem W l lam B₀) (h : IsIsobaricOfWeightAndSatakeSystem W l lam B) : B₀ = B := by
  refine hS E B₀ B hg ?_
  have inj : Function.Injective (cP : Pl E → Pl E) := Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆
  filter_upwards [h₀.2.2, h.2.2, inj.tendsto_cofinite.eventually h₀.2.2, inj.tendsto_cofinite.eventually h.2.2] with w a b a' b' hw
  rcases (W.spec w).1 hw with e | e
  · rw [(a e).1, (b e).1]
  · have := (a' e).2
    have t := (b' e).2
    rw [UnitaryLift.conjPlace_conjPlace₆] at this t
    rw [this, t]

theorem iso_congr {lam lam' B} (h : IsIsobaricOfWeightAndSatakeSystem W l lam B) (e : ∀ᶠ w in cofinite, w ∈ W.W → lam w = lam' w) : IsIsobaricOfWeightAndSatakeSystem W l lam' B := by
  refine ⟨h.1, h.2.1, ?_⟩
  filter_upwards [h.2.2, e] with w a b hw
  rw [← b hw]
  exact a hw

theorem not_isNoncuspidalSystem_of_cuspidal (hS : StrongMultiplicityOneSplit) {lam} {π : AutomorphicTensorProduct.CF E} (hg : IsUnitaryCongruentIsobaric {π}) (h : IsIsobaricOfWeightAndSatakeSystem W l lam {π}) : ¬ IsNoncuspidalSystem W l lam := by
  rintro ⟨B, c, hB⟩
  have := iso_eq hS hg h hB
  rw [← this] at c
  simp at c

theorem cuspForm_eq_of_isobaric_singleton_eq {m : ℕ} {P Q : Cusp E (Fin m)} {h : 0 < m} (e : ({AutomorphicTensorProduct.cf P h} : AutomorphicTensorProduct.Isob E) = {AutomorphicTensorProduct.cf Q h}) : P = Q := by
  have e1 := Multiset.singleton_inj.1 e
  have e2 := Subtype.ext_iff.1 e1
  exact eq_of_heq (Sigma.mk.inj_iff.1 e2).2
end iso

section cusp
variable {p : WeightExpansionData W μ R n} {P : Cusp E (Fin (n + 1))}

def LR (E : CharactersWithLocalConditions.Fld) [NumberField E] : Prop := ∀ (N : ℕ) (w : Pl E), 0 < N → ∀ ρ : Rp (GLv (Fin N) w), ρ.Good →
  ∀ ρ', AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' → (ρ'.Sph ↔ ρ.Sph) ∧ (ρ.Sph → AutomorphicTensorProduct.sat ρ' = AutomorphicTensorProduct.sat ρ)

theorem isUnitaryCongruentIsobaric_singleton (hT : CuspFormTwists₂) (hC : Coh p.l.a P) : IsUnitaryCongruentIsobaric {AutomorphicTensorProduct.cf P (Nat.succ_pos n)} := fun π hπ => by
  obtain rfl := Multiset.mem_singleton.1 hπ
  exact ⟨hC.1, ((hT E W).1 (n + 1) (Nat.succ_pos n) (wt p.l) p.l.a P (fun _ => rfl) p.l.cj hC).2.1⟩

theorem isIsobaricOfWeightAndSatakeSystem_singleton (hT : CuspFormTwists₂) (hC : Coh p.l.a P) : IsIsobaricOfWeightAndSatakeSystem W (wt p.l) (fun w => AutomorphicTensorProduct.sat (P.loc w)) {AutomorphicTensorProduct.cf P (Nat.succ_pos n)} :=
  ((hT E W).1 (n + 1) (Nat.succ_pos n) (wt p.l) p.l.a P (fun _ => rfl) p.l.cj hC).1

theorem ex_idx (hD : Down) (hb : IsLargeCMField E (n + 1)) (hC : Coh p.l.a P) (hS : SphIn P) :
    ∃ i, ∀ w ∈ W.W, AutomorphicRepresentationsGL.IsIsomorphicRep (p.σ i w) (P.loc w) := by
  obtain ⟨Y, hi, hs, hbc⟩ := hD E n hb p.l p.D P hC hS
  obtain ⟨i, hl⟩ := p.g.all Y hi hs
  refine ⟨i, fun w hw => ?_⟩
  have sp : cP w ≠ w := (W.spec w).2 (Or.inl hw)
  exact (p.g.uniq Y hi w sp).2 _ _ (hl w hw) (hbc.2.2 w sp)

theorem lam_eq (hLR : LR E) (hU : Up) (hT : CuspFormTwists₂) (hSm : StrongMultiplicityOneSplit) (hb : IsLargeCMField E (n + 1)) (hC : Coh p.l.a P) {S : Finset (Pl E)} {u lam' g}
    (hR : R ⊆ S) (hu : u ∈ S) (huW : u ∈ W.W) (hg : IsRegularUnitOutside W S u g) (hX : p.X.part W S lam' g ≠ 0)
    (hiso : IsIsobaricOfWeightAndSatakeSystem W (wt p.l) lam' {AutomorphicTensorProduct.cf P (Nat.succ_pos n)}) : ∀ w ∈ W.W, w ∉ S → lam' w = AutomorphicTensorProduct.sat (P.loc w) := by
  have hgd : IsUnitaryCongruentIsobaric {AutomorphicTensorProduct.cf P (Nat.succ_pos n)} := isUnitaryCongruentIsobaric_singleton hT hC
  have hnc := not_isNoncuspidalSystem_of_cuspidal hSm hgd hiso
  have e2 := (p.key S u lam' g hR hu huW hg).2 (Or.inl hnc)
  have hr : (auxiliaryDatum p.ι (fun i => (p.c i : ℂ)) p.σ).part W S lam' g ≠ 0 := by
    rw [e2]; exact mul_ne_zero two_ne_zero hX
  obtain ⟨i, hi⟩ := part_ne hr
  have loc : ∀ w ∈ W.W, w ∉ S → (p.σ i w).Sph ∧ AutomorphicTensorProduct.sat (p.σ i w) = lam' w := fun w hw hs => spherical_and_satake_of_eq_some (hi w hw hs)
  obtain ⟨h1, h2, h3⟩ := p.g.irr i
  have hcof : ∀ᶠ w in cofinite, w ∉ S := S.finite_toSet.compl_mem_cofinite
  have tr : ∀ w ∈ W.W, w ∉ S → ∀ ρ, IsSplitLocalComponent p.D.q p.D.M (p.Y i) w ρ → ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam' w := fun w hw hs ρ hρ => by
    have sp : cP w ≠ w := (W.spec w).2 (Or.inl hw)
    have r := (p.g.uniq _ h1 w sp).2 _ _ (h3 w hw).1 hρ
    obtain ⟨a, b⟩ := hLR _ w (Nat.succ_pos n) _ (h3 w hw).1.1 ρ r
    exact ⟨a.2 (loc w hw hs).1, (b (loc w hw hs).1).trans (loc w hw hs).2⟩
  rcases (hU E n hb p.l p.D (p.Y i) h1 h2).1 W with ⟨Pi, hB⟩ | ⟨lam2, hS2, B, hc, hB⟩
  · have e : ∀ w ∈ W.W, w ∉ S → lam' w = AutomorphicTensorProduct.sat (Pi.loc w) := fun w hw hs =>
      ((tr w hw hs _ (hB.2.2 w ((W.spec w).2 (Or.inl hw)))).2).symm
    have t : IsIsobaricOfWeightAndSatakeSystem W (wt p.l) (fun w => AutomorphicTensorProduct.sat (Pi.loc w)) {AutomorphicTensorProduct.cf Pi (Nat.succ_pos n)} := isIsobaricOfWeightAndSatakeSystem_singleton (p := p) hT hB.1
    have t' := iso_congr hiso (lam' := fun w => AutomorphicTensorProduct.sat (Pi.loc w)) (by
      filter_upwards [hcof] with w hw a
      exact e w a hw)
    have := cuspForm_eq_of_isobaric_singleton_eq (iso_eq hSm hgd t' t)
    subst this
    exact e
  · exact absurd ⟨B, hc, iso_congr hB (by
      filter_upwards [hS2, hcof] with w a hw b
      obtain ⟨ρ, r1, r2, r3⟩ := a b
      rw [← r3]
      exact (tr w b hw ρ r1).2)⟩ hnc
end cusp
end EvenRankSpectralSide
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace EvenRankSpectralSide

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {W : UnitaryTraceComparison.Half E} {μ : AutomorphicRepresentationsGL.Hecke E} {R : Finset (Pl E)}

theorem lr_of (h : SpectralInputs) : LR E := fun N w hN ρ hg ρ' e => by
  obtain ⟨h0, hl0, -, -, -, -, -, hL, -⟩ := h
  exact ((hL h0.2.2.1 hl0 E N w hN ρ hg).2.2.1 ρ' e).2

theorem fix_mono (hO : LocalOrbitalIntegralBasics) {w : Pl E} {N : ℕ} {ρ : Rp (GLv (Fin N) w)} {a b : ℕ} (h : a ≤ b) (hf : AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ w N a)) :
    AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ w N b) := by
  have : Antitone fun m => PrincipalCongruenceSubgroup₆ w N m := antitone_nat_of_succ_le fun m => ((hO E w N).2.2.2.2.2.1 m).2.1
  obtain ⟨y, y0, hy⟩ := hf
  exact ⟨y, y0, fun k hk => hy k (this h hk)⟩

theorem weightExpansionData_local_good {n : ℕ} (p : WeightExpansionData W μ R n) (i : p.ι) {w : Pl E} (hw : w ∈ W.W) : (p.σ i w).Good :=
  ((p.g.irr i).2.2 w hw).1.1

theorem weightExpansionData_spherical_and_satake_eq {n : ℕ} (h : SpectralInputs) {p : WeightExpansionData W μ R n} {P : Cusp E (Fin (n + 1))} {i}
    (hi : ∀ w ∈ W.W, AutomorphicRepresentationsGL.IsIsomorphicRep (p.σ i w) (P.loc w)) {w : Pl E} (hw : w ∈ W.W) (hs : (P.loc w).Sph) :
    (p.σ i w).Sph ∧ AutomorphicTensorProduct.sat (p.σ i w) = AutomorphicTensorProduct.sat (P.loc w) := by
  obtain ⟨a, b⟩ := lr_of h _ w (Nat.succ_pos n) _ (weightExpansionData_local_good p i hw) _ (hi w hw)
  exact ⟨a.1 hs, (b (a.1 hs)).symm⟩

theorem weightExpansionData_parameter_eq_some {n : ℕ} (p : WeightExpansionData W μ R n) {i w α} (h1 : (p.σ i w).Sph) (h2 : AutomorphicTensorProduct.sat (p.σ i w) = α) : p.H.s i w = some α := by
  simp only [WeightExpansionData.H, auxiliaryDatum, if_pos h1, h2]

theorem isobaricSum_ps (h : SpectralInputs) (hU : Up) (hD : Down) (hm : IsSplittingCharacter μ) (hR : UnrOff μ R) (hUn : UnitaryLift.Unr E) {m₁ m₂ : ℕ} (pa : WeightExpansionData W μ R m₁)
    (pb : WeightExpansionData W μ R m₂) (hba : IsLargeCMField E (m₁ + 1)) (hbb : IsLargeCMField E (m₂ + 1)) {Pa : Cusp E (Fin (m₁ + 1))} {Pb : Cusp E (Fin (m₂ + 1))}
    (Ca : Coh pa.l.a Pa) (Sa : SphIn Pa) (Cb : Coh pb.l.a Pb) (Sb : SphIn Pb) {S : Finset (Pl E)} {u : Pl E} {lam}
    (hRS : R ⊆ S) (hu : u ∈ S) (huW : u ∈ W.W) (sph : ∀ w ∈ W.W, w ∉ S → (Pa.loc w).Sph ∧ (Pb.loc w).Sph)
    (su : (Pa.loc u).Sph ∧ (Pb.loc u).Sph)
    (hl : ∀ w ∈ W.W, w ∉ S → lam w = twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (AutomorphicTensorProduct.sat (Pa.loc w)) (AutomorphicTensorProduct.sat (Pb.loc w)))
    (Hc : ∀ lA lB A B, IsIsobaricOfWeightAndSatakeSystem W (wt pa.l) lA A → IsIsobaricOfWeightAndSatakeSystem W (wt pb.l) lB B →
      (∀ᶠ w in cofinite, w ∈ W.W → lam w = twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (lA w) (lB w)) →
      A = {AutomorphicTensorProduct.cf Pa (Nat.succ_pos m₁)} ∧ B = {AutomorphicTensorProduct.cf Pb (Nat.succ_pos m₂)})
    {f : ℕ → GLv (Fin (m₁ + 1 + (m₂ + 1))) u → ℂ} (hf : ∀ k, SupportedOnRegularSemisimple (f k) ∧ BiInv (PrincipalCongruenceSubgroup₆ u _ 1) (f k))
    (hZ : ∀ (ρ : Rp (GLv (Fin (m₁ + 1)) u)) (ρ' : Rp (GLv (Fin (m₂ + 1)) u)), ρ.Good → ρ'.Good → ∃ Z : Multiset ℂ, 0 ∉ Z ∧
      (ρ.Sph → ρ'.Sph → Z ≠ 0) ∧ ∀ k, trK ρ (fun x => trK ρ' fun y => leviTransfer μ (f k) x y) = (Z.map (· ^ (k + 1))).sum) :
    ∃ m₀, ∀ m ≥ m₀, ∀ τs, Fam W S u f m τs → PS fun k => (SpectralExpansionFamily.box μ pa.X pb.X).part W S lam (τs k) := by
  have hLR : LR E := lr_of h
  have hI := h
  obtain ⟨h0, hl0, hTr, hSe, hBo, hHc, hEu, hL, hIn, hPo, -, -, -, -, -, -, -, -, hSm, hTw, -⟩ := h
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  have B1 := hBo h0 hl0 hHc hTr hSe hEu E hUn (m₁ + 1) (m₂ + 1) W R μ pa.X pb.X hR pa.ok pb.ok
  have B2 := hBo h0 hl0 hHc hTr hSe hEu E hUn (m₁ + 1) (m₂ + 1) W R μ pa.H pb.H hR pa.twistedExpansion_admissible pb.twistedExpansion_admissible
  have hcof : ∀ᶠ w in cofinite, w ∉ S := S.finite_toSet.compl_mem_cofinite
  have nA := not_isNoncuspidalSystem_of_cuspidal hSm (isUnitaryCongruentIsobaric_singleton (p := pa) hTw Ca) (isIsobaricOfWeightAndSatakeSystem_singleton (p := pa) (W := W) hTw Ca)
  have nB := not_isNoncuspidalSystem_of_cuspidal hSm (isUnitaryCongruentIsobaric_singleton (p := pb) hTw Cb) (isIsobaricOfWeightAndSatakeSystem_singleton (p := pb) (W := W) hTw Cb)
  have eA : ∀ g, IsRegularUnitOutside W S u g → pa.X.part W S (fun w => AutomorphicTensorProduct.sat (Pa.loc w)) g = pa.H.part W S (fun w => AutomorphicTensorProduct.sat (Pa.loc w)) g := fun g hg => by
    have := (pa.key S u _ g hRS hu huW hg).2 (Or.inl nA)
    rw [WeightExpansionData.H_part]; show _ = (1 / 2) * (auxiliaryDatum pa.ι (fun i => (pa.c i : ℂ)) pa.σ).part W S _ g
    rw [this]; ring
  have eB : ∀ g, IsRegularUnitOutside W S u g → pb.X.part W S (fun w => AutomorphicTensorProduct.sat (Pb.loc w)) g = pb.H.part W S (fun w => AutomorphicTensorProduct.sat (Pb.loc w)) g := fun g hg => by
    have := (pb.key S u _ g hRS hu huW hg).2 (Or.inl nB)
    rw [WeightExpansionData.H_part]; show _ = (1 / 2) * (auxiliaryDatum pb.ι (fun i => (pb.c i : ℂ)) pb.σ).part W S _ g
    rw [this]; ring
  have uq : ∀ lA' lB' g g', IsRegularUnitOutside W S u g → IsRegularUnitOutside W S u g' → pa.X.part W S lA' g ≠ 0 → pb.X.part W S lB' g' ≠ 0 →
      (∀ w ∈ W.W, w ∉ S → lam w = twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (lA' w) (lB' w)) →
      ∀ w ∈ W.W, w ∉ S → lA' w = AutomorphicTensorProduct.sat (Pa.loc w) ∧ lB' w = AutomorphicTensorProduct.sat (Pb.loc w) := fun lA' lB' g g' hg hg' x y e => by
    obtain ⟨A, hA⟩ := (pa.key S u lA' g hRS hu huW hg).1 x
    obtain ⟨B, hB⟩ := (pb.key S u lB' g' hRS hu huW hg').1 y
    obtain ⟨rfl, rfl⟩ := Hc lA' lB' A B hA hB (by
      filter_upwards [hcof] with w a b
      exact e w b a)
    intro w a b
    exact ⟨lam_eq hLR hU hTw hSm hba Ca hRS hu huW hg x hA w a b, lam_eq hLR hU hTw hSm hbb Cb hRS hu huW hg' y hB w a b⟩
  obtain ⟨ia, hia⟩ := ex_idx (W := W) (p := pa) hD hba Ca Sa
  obtain ⟨ib, hib⟩ := ex_idx (W := W) (p := pb) hD hbb Cb Sb
  choose m₀ hm₀ using fun w : Pl E => (hPo hO hTr hL).1 E w (m₁ + 1) (m₂ + 1) μ (Nat.succ_pos _) (Nat.succ_pos _)
  have fa : ∀ w, ∃ ℓ, w ∈ W.W → AutomorphicRepresentationsGL.Fixes (pa.σ ia w) (PrincipalCongruenceSubgroup₆ w _ ℓ) := fun w => by
    by_cases hw : w ∈ W.W
    · obtain ⟨ℓ, e⟩ := (hL hO hl0 E _ w (Nat.succ_pos m₁) _ (weightExpansionData_local_good pa ia hw)).2.2.2.2.2.1
      exact ⟨ℓ, fun _ => e⟩
    · exact ⟨0, fun e => absurd e hw⟩
  have fb : ∀ w, ∃ ℓ, w ∈ W.W → AutomorphicRepresentationsGL.Fixes (pb.σ ib w) (PrincipalCongruenceSubgroup₆ w _ ℓ) := fun w => by
    by_cases hw : w ∈ W.W
    · obtain ⟨ℓ, e⟩ := (hL hO hl0 E _ w (Nat.succ_pos m₂) _ (weightExpansionData_local_good pb ib hw)).2.2.2.2.2.1
      exact ⟨ℓ, fun _ => e⟩
    · exact ⟨0, fun e => absurd e hw⟩
  choose la hla using fa
  choose lb hlb using fb
  refine ⟨S.sup fun w => m₀ w ⊔ la w ⊔ lb w, fun m hm τs Fm => ?_⟩
  have hle : ∀ w ∈ S, m₀ w ≤ m ∧ la w ≤ m ∧ lb w ≤ m := fun w hw => by
    have := (Finset.le_sup (f := fun w => m₀ w ⊔ la w ⊔ lb w) hw).trans hm
    simp only [sup_le_iff] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hGt : ∀ k, IsRegularUnitOutside W S u (τs k) := fun k => ⟨by rw [Fm.fu]; exact (hf k).1, fun w a b => Fm.fo k w a b⟩
  have ev := fun k => (B1.2.2 S u lam (τs k) hRS hu (hGt k)).2 pa.H pb.H (fun w => AutomorphicTensorProduct.sat (Pa.loc w)) (fun w => AutomorphicTensorProduct.sat (Pb.loc w))
    pa.twistedExpansion_admissible pb.twistedExpansion_admissible hl uq eA eB
  have OK2 := B2.1
  have key := ps_all (τs := τs) hO OK2 Fm hu huW (fun k => (hf k).2)
    {p | pa.H.In W S (fun w => AutomorphicTensorProduct.sat (Pa.loc w)) p.1 ∧ pb.H.In W S (fun w => AutomorphicTensorProduct.sat (Pb.loc w)) p.2} (ia, ib)
    ⟨fun w a b => weightExpansionData_parameter_eq_some pa (weightExpansionData_spherical_and_satake_eq hI hia a (sph w a b).1).1 (weightExpansionData_spherical_and_satake_eq hI hia a (sph w a b).1).2,
      fun w a b => weightExpansionData_parameter_eq_some pb (weightExpansionData_spherical_and_satake_eq hI hib a (sph w a b).2).1 (weightExpansionData_spherical_and_satake_eq hI hib a (sph w a b).2).2⟩ ?_
  · have e : (fun k => (SpectralExpansionFamily.box μ pa.X pb.X).part W S lam (τs k)) = _ := funext ev
    rw [e]
    exact key
  rintro p ⟨hp1, hp2⟩
  obtain ⟨ZZ, z0, zs, ze⟩ := hZ (pa.σ p.1 u) (pb.σ p.2 u) (weightExpansionData_local_good pa _ huW) (weightExpansionData_local_good pb _ huW)
  have rr : ∀ w, ∃ r : ℝ, w ∈ W.W → w ∈ S → 0 ≤ r ∧ (SpectralExpansionFamily.box μ pa.H pb.H).θ p w (ind w _ m) = r ∧ (p = (ia, ib) → r ≠ 0) := fun w => by
    by_cases hw : w ∈ W.W ∧ w ∈ S
    · obtain ⟨r, r0, re, rp⟩ := hm₀ w m (hle w hw.2).1 _ _ (weightExpansionData_local_good pa p.1 hw.1) (weightExpansionData_local_good pb p.2 hw.1)
      refine ⟨r, fun _ _ => ⟨r0, re, fun e => ?_⟩⟩
      subst e
      exact (rp (fix_mono hO (hle w hw.2).2.1 (hla w hw.1)) (fix_mono hO (hle w hw.2).2.2 (hlb w hw.1))).ne'
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ hw⟩
  choose r hr using rr
  refine ⟨((pa.c p.1 : ℝ) / 2) * ((pb.c p.2 : ℝ) / 2), r, ZZ, ⟨by positivity, ?_, fun w a b => ?_, fun w a b _ => (hr w a b).1,
    fun w a b _ => (hr w a b).2.1, z0, ze⟩, fun e => ?_⟩
  · show ((pa.c p.1 : ℂ) / 2) * ((pb.c p.2 : ℂ) / 2) = _
    push_cast; rfl
  · refine (OK2.sph p w a (fun e => b (hRS e)) (twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (AutomorphicTensorProduct.sat (Pa.loc w)) (AutomorphicTensorProduct.sat (Pb.loc w))) ?_).2.2.1
    simp [SpectralExpansionFamily.box, hp1 w a b, hp2 w a b]
  · subst e
    refine ⟨?_, fun w a b _ => (hr w a b).2.2 rfl, zs (weightExpansionData_spherical_and_satake_eq hI hia huW su.1).1 (weightExpansionData_spherical_and_satake_eq hI hib huW su.2).1⟩
    have c1 := (pa.g.pos ia).ne'
    have c2 := (pb.g.pos ib).ne'
    positivity
end EvenRankSpectralSide
end UnitaryTraceFormula
end
end
