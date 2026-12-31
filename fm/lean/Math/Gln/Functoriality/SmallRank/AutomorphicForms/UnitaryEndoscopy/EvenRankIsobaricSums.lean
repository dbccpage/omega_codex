import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.EvenRankKappaSums
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ConverseTheoremConclusion
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.PrincipalSeriesQuadraticStep
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.FiniteSupportCount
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

theorem tw_inj (χ : AutomorphicRepresentationsGL.Hecke E) {A A' : AutomorphicTensorProduct.Isob E} (e : AutomorphicTensorProduct.twI χ A = AutomorphicTensorProduct.twI χ A') : A = A' := by
  have k : ∀ A : AutomorphicTensorProduct.Isob E, AutomorphicTensorProduct.twI (χ.pow (-1)) (AutomorphicTensorProduct.twI χ A) = A := fun A => by
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricTwist_isobaricTwist]
    exact (Multiset.map_congr rfl fun π _ => by
      rw [Cusp.tw_triv π.f (χ := χ.mul (χ.pow (-1))) fun x => by simp [AutomorphicRepresentationsGL.Hecke.mul, AutomorphicRepresentationsGL.Hecke.pow]]; rfl).trans (Multiset.map_id' A)
  rw [← k A, ← k A', e]

theorem split_B {a b' b : ℕ} {π π' : AutomorphicTensorProduct.CF E} (hr : π.rk = b) (hr' : π'.rk = 1) {A B : AutomorphicTensorProduct.Isob E} (hA : AutomorphicTensorProduct.rank A = a)
    (hB : AutomorphicTensorProduct.rank B = b') (ha : 0 < a) (hb : 0 < b') {χ χ' χ₀ χ₀' : AutomorphicRepresentationsGL.Hecke E}
    (hχ : ∀ x, χ.χ x = (μ.χ x ^ b')⁻¹ ∧ χ'.χ x = (μ.χ x ^ a)⁻¹) (hχ₀ : ∀ x, χ₀.χ x = (μ.χ x ^ 1)⁻¹ ∧ χ₀'.χ x = (μ.χ x ^ b)⁻¹)
    (e : AutomorphicTensorProduct.twI χ₀ {π} + AutomorphicTensorProduct.twI χ₀' {π'} = AutomorphicTensorProduct.twI χ A + AutomorphicTensorProduct.twI χ' B) :
    (a = b ∧ b' = 1 ∧ A = {π} ∧ B = {π'}) ∨ (a = 1 ∧ b' = b ∧ A = {π'} ∧ B = {π}) := by
  have c := congrArg Multiset.card e
  simp only [AutomorphicTensorProduct.twI, Multiset.card_add, Multiset.card_map, Multiset.card_singleton] at c
  have a0 : A ≠ 0 := fun h => by simp [h, AutomorphicTensorProduct.rank] at hA; omega
  have b0 : B ≠ 0 := fun h => by simp [h, AutomorphicTensorProduct.rank] at hB; omega
  have a1 := Multiset.card_pos.2 a0
  have b1 := Multiset.card_pos.2 b0
  obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 (show Multiset.card A = 1 by omega)
  obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 (show Multiset.card B = 1 by omega)
  have rx : x.rk = a := by simpa [AutomorphicTensorProduct.rank] using hA
  have ry : y.rk = b' := by simpa [AutomorphicTensorProduct.rank] using hB
  have t : ∀ (η : AutomorphicRepresentationsGL.Hecke E) (z : AutomorphicTensorProduct.CF E), AutomorphicTensorProduct.twI η {z} = {AutomorphicTensorProduct.cf (z.f.tw η) z.2} := fun _ _ => Multiset.map_singleton _ _
  have e' := e
  rw [t, t, t, t, Multiset.singleton_add, Multiset.singleton_add, Multiset.cons_eq_cons] at e'
  rcases e' with ⟨p, q⟩ | ⟨-, cs, p, q⟩
  · have q' := Multiset.singleton_inj.1 q
    have r1 := congrArg (fun z : AutomorphicTensorProduct.CF E => z.rk) p
    change π.rk = x.rk at r1
    have r2 := congrArg (fun z : AutomorphicTensorProduct.CF E => z.rk) q'
    change π'.rk = y.rk at r2
    have e1 : a = b := by omega
    have e2 : b' = 1 := by omega
    left
    refine ⟨e1, e2, ?_, ?_⟩
    · have : χ = χ₀ := AutomorphicRepresentationsGL.Hecke.ext' fun x => by rw [(hχ x).1, (hχ₀ x).1, e2]
      subst this
      exact tw_inj χ (by rw [t, t, p])
    · have : χ' = χ₀' := AutomorphicRepresentationsGL.Hecke.ext' fun x => by rw [(hχ x).2, (hχ₀ x).2, e1]
      subst this
      exact tw_inj χ' (by rw [t, t, q'])
  · have hc : cs = 0 := by
      have := congrArg Multiset.card p
      simp at this
      exact this
    subst hc
    have p' := Multiset.singleton_inj.1 (show ({_} : Multiset _) = {_} from p)
    have q' := Multiset.singleton_inj.1 (show ({_} : Multiset _) = {_} from q)
    have r1 := congrArg (fun z : AutomorphicTensorProduct.CF E => z.rk) p'
    change π'.rk = x.rk at r1
    have r2 := congrArg (fun z : AutomorphicTensorProduct.CF E => z.rk) q'
    change y.rk = π.rk at r2
    have e1 : a = 1 := by omega
    have e2 : b' = b := by omega
    right
    refine ⟨e1, e2, ?_, ?_⟩
    · have : χ = χ₀' := AutomorphicRepresentationsGL.Hecke.ext' fun x => by rw [(hχ x).1, (hχ₀ x).2, e2]
      subst this
      exact tw_inj χ (by rw [t, t, p'])
    · have : χ' = χ₀ := AutomorphicRepresentationsGL.Hecke.ext' fun x => by rw [(hχ x).2, (hχ₀ x).1, e1]
      subst this
      exact tw_inj χ' (by rw [t, t, q'])

theorem exists_twist_isobaric_sum₂ (hT : CuspFormTwists₂) (hm : IsSplittingCharacter μ) {N a b' : ℕ} (h : N = a + b') (L : Wt E N) (Sf : AutomorphicRepresentationsGL.CP E → Finset (Fin N)) {lA lB lam A B}
    (hc : ∀ i, (Sf i).card = a) (hA : IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (L i) (Sf i) a) lA A) (hB : IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (L i) (Sf i)ᶜ b') lB B)
    (hl : ∀ᶠ w in cofinite, w ∈ W.W → lam w = twistedParameterSum μ a b' w (lA w) (lB w)) :
    ∃ χ χ' : AutomorphicRepresentationsGL.Hecke E, (∀ x, χ.χ x = (μ.χ x ^ b')⁻¹ ∧ χ'.χ x = (μ.χ x ^ a)⁻¹) ∧ IsIsobaricOfWeightAndSatakeSystem W L lam (AutomorphicTensorProduct.twI χ A + AutomorphicTensorProduct.twI χ' B) := by
  subst h
  exact (hT E W).2 a b' μ L Sf lA lB lam A B hm hc hA hB hl

theorem map_subweight_add_rho_eq {M a b : ℕ} (hM : M = a + b) (l : Fin M → ℤ) (S : Finset (Fin M)) (hS : S.card = a) :
    (Finset.univ.val.map fun j : Fin a => (sub l S a j : ℂ) + AutomorphicRepresentationsGL.rhoB a j) =
      S.val.map fun j => (l j : ℂ) + AutomorphicRepresentationsGL.rhoB M j + (b : ℂ) / 2 := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S hS, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  have hMc : (M : ℂ) = a + b := by exact_mod_cast hM
  simp only [sub, dif_pos hS, Function.comp, AutomorphicRepresentationsGL.rhoB, RelEmbedding.coe_toEmbedding]
  push_cast
  rw [hMc]
  ring

theorem pos_S {M a b : ℕ} (hM : M = a + b) {l : Fin M → ℤ} (hl : Antitone l) {S T : Finset (Fin M)} (hS : S.card = a) (hT : T.card = a)
    (e : AutomorphicRepresentationsGL.ms (fun j : Fin a => (sub l S a j : ℂ) + AutomorphicRepresentationsGL.rhoB a j) = AutomorphicRepresentationsGL.ms fun j : Fin a => (sub l T a j : ℂ) + AutomorphicRepresentationsGL.rhoB a j) : S = T := by
  rw [AutomorphicRepresentationsGL.ms, AutomorphicRepresentationsGL.ms, map_subweight_add_rho_eq hM l S hS, map_subweight_add_rho_eq hM l T hT] at e
  have inj : Function.Injective fun j : Fin M => (l j : ℂ) + AutomorphicRepresentationsGL.rhoB M j + (b : ℂ) / 2 := by
    intro i j h
    have h1 : (((l i - i : ℤ)) : ℂ) = ((l j - j : ℤ) : ℂ) := by
      simp only [AutomorphicRepresentationsGL.rhoB] at h
      push_cast
      linear_combination h
    have h2 : l i - (i : ℕ) = l j - (j : ℕ) := Int.cast_injective h1
    rcases lt_trichotomy i j with c | c | c
    · have := hl c.le
      have : (i : ℕ) < j := c
      omega
    · exact c
    · have := hl c.le
      have : (j : ℕ) < i := c
      omega
  exact Finset.val_inj.1 (Multiset.map_injective inj e)

theorem cong_of {N : ℕ} {B : AutomorphicTensorProduct.Isob E} {l : Wt E N} (hB : HasInfinitesimalCharacterOfWeight B l) (i : AutomorphicRepresentationsGL.CP E) {π} (hπ : π ∈ B) :
    CyclicBaseChange.Cong 1 (CyclicBaseChange.exI (AutomorphicRepresentationsGL.coE i) π) := by
  have key : ∀ x ∈ CyclicBaseChange.exI (AutomorphicRepresentationsGL.coE i) π, ∃ m : ℤ, x = m - ((N : ℝ) - 1) / 2 := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    have : z ∈ B.bind fun π => π.f.inf (AutomorphicRepresentationsGL.coE i) := Multiset.mem_bind.2 ⟨π, hπ, hz⟩
    rw [(hB i).1] at this
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 this
    refine ⟨-l i j + (j : ℕ), ?_⟩
    simp [AutomorphicRepresentationsGL.rhoB]
    ring
  intro a ha b hb
  obtain ⟨m, rfl⟩ := key a ha
  obtain ⟨m', rfl⟩ := key b hb
  exact ⟨m - m', by push_cast; ring⟩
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

abbrev PositionSets (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (a N : ℕ) : Finset (AutomorphicRepresentationsGL.CP E → Finset (Fin N)) :=
  Fintype.piFinset fun _ : AutomorphicRepresentationsGL.CP E => Finset.powersetCard a Finset.univ

theorem card_positionSets {a N : ℕ} (j : PositionSets E a N) (i : AutomorphicRepresentationsGL.CP E) : (j.1 i).card = a :=
  (Finset.mem_powersetCard.1 (Fintype.mem_piFinset.1 j.2 i)).2

theorem compl_card {a b' N : ℕ} (e : N = a + b') {s : Finset (Fin N)} (h : s.card = a) : (sᶜ).card = b' := by
  rw [Finset.card_compl, Fintype.card_fin, h]; omega

theorem mkT (h : SpectralInputs) (hK : Key) (hm : IsSplittingCharacter μ) (hR : UnrOff μ R) (hUn : UnitaryLift.Unr E) {m₁ m₂ : ℕ} (hb1 : IsLargeCMField E (m₁ + 1)) (hb2 : IsLargeCMField E (m₂ + 1))
    (hBig : Big E (m₁ + 1 + (m₂ + 1))) {L : Wt E (m₁ + 1 + (m₂ + 1))} (hL : ∀ i, Antitone (L i)) :
    ∃ (pa : PositionSets E (m₁ + 1) (m₁ + 1 + (m₂ + 1)) → WeightExpansionData W μ R m₁) (pb : PositionSets E (m₁ + 1) (m₁ + 1 + (m₂ + 1)) → WeightExpansionData W μ R m₂) (T : SpectralExpansionFamily E (m₁ + 1 + (m₂ + 1))),
      (∀ j, wt (pa j).l = fun i => sub (L i) (j.1 i) (m₁ + 1)) ∧ (∀ j, wt (pb j).l = fun i => sub (L i) (j.1 i)ᶜ (m₂ + 1)) ∧
      T.Ok W R ∧ T.Rep W (EndoscopicKappaSum W (m₁ + 1) L) ∧ ∀ S lam τ, T.part W S lam τ =
        ∑ j : PositionSets E (m₁ + 1) (m₁ + 1 + (m₂ + 1)), (centralSignProduct W μ (m₁ + 1) (m₂ + 1) * ∏ i, (sgS (j.1 i) : ℂ)) *
          (SpectralExpansionFamily.box μ (pa j).X (pb j).X).part W S lam τ := by
  have ea : ∀ j : PositionSets E (m₁ + 1) (m₁ + 1 + (m₂ + 1)), ∃ p : WeightExpansionData W μ R m₁, wt p.l = fun i => sub (L i) (j.1 i) (m₁ + 1) := fun j =>
    exists_weightExpansionData_weight_eq h hK hm hR hb1 _ fun i => sub_anti _ (hL i) _ (card_positionSets j i)
  have eb : ∀ j : PositionSets E (m₁ + 1) (m₁ + 1 + (m₂ + 1)), ∃ p : WeightExpansionData W μ R m₂, wt p.l = fun i => sub (L i) (j.1 i)ᶜ (m₂ + 1) := fun j =>
    exists_weightExpansionData_weight_eq h hK hm hR hb2 _ fun i => sub_anti _ (hL i) _ (compl_card rfl (card_positionSets j i))
  choose pa ha using ea
  choose pb hb using eb
  obtain ⟨h0, hl0, hTr, hSe, hBo, hHc, hEu, -, -, -, -, -, -, -, -, hTn, -⟩ := h
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  have B := fun j => hBo h0 hl0 hHc hTr hSe hEu E hUn (m₁ + 1) (m₂ + 1) W R μ (pa j).X (pb j).X hR (pa j).ok (pb j).ok
  have Sm := (hSe hO hl0 E (m₁ + 1 + (m₂ + 1)) W R).2 (PositionSets E (m₁ + 1) (m₁ + 1 + (m₂ + 1)))
    (fun j => centralSignProduct W μ (m₁ + 1) (m₂ + 1) * ∏ i, (sgS (j.1 i) : ℂ)) (fun j => SpectralExpansionFamily.box μ (pa j).X (pb j).X) fun j => (B j).1
  refine ⟨pa, pb, _, ha, hb, Sm.1, fun τ hτ => ?_, fun S lam τ => ((Sm.2 τ).2 S lam)⟩
  rw [(hTn E W).2 (m₁ + 1) (m₂ + 1) μ hBig hm (Nat.succ_pos _) (Nat.succ_pos _) L τ hτ, (Sm.2 τ).1, Finset.mul_sum,
    ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun j _ => ?_
  have r := (B j).2.1 _ _ (pa j).rep (pb j).rep τ hτ
  rw [ha j, hb j] at r
  rw [r]
  ring

theorem exists_isobaric_twistedParameterSum (h : SpectralInputs) (hUn : UnitaryLift.Unr E) (hR : UnrOff μ R) {a' b'' : ℕ} {pa : WeightExpansionData W μ R a'} {pb : WeightExpansionData W μ R b''} {S u lam τ}
    (hRS : R ⊆ S) (hu : u ∈ S) (huW : u ∈ W.W) (hτ : IsRegularUnitOutside W S u τ) (hp : (SpectralExpansionFamily.box μ pa.X pb.X).part W S lam τ ≠ 0) :
    ∃ lA lB A B, IsIsobaricOfWeightAndSatakeSystem W (wt pa.l) lA A ∧ IsIsobaricOfWeightAndSatakeSystem W (wt pb.l) lB B ∧
      ∀ᶠ w in cofinite, w ∈ W.W → lam w = twistedParameterSum μ (a' + 1) (b'' + 1) w (lA w) (lB w) := by
  obtain ⟨h0, hl0, hTr, hSe, hBo, hHc, hEu, -⟩ := h
  have B := hBo h0 hl0 hHc hTr hSe hEu E hUn (a' + 1) (b'' + 1) W R μ pa.X pb.X hR pa.ok pb.ok
  obtain ⟨lA, lB, g, g', hg, hg', x, y, e⟩ := (B.2.2 S u lam τ hRS hu hτ).1 hp
  obtain ⟨A, hA⟩ := (pa.key S u lA g hRS hu huW hg).1 x
  obtain ⟨B', hB⟩ := (pb.key S u lB g' hRS hu huW hg').1 y
  refine ⟨lA, lB, A, B', hA, hB, ?_⟩
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with w a b
  exact e w b a

theorem T_zero (h : SpectralInputs) (hK : Key) (hm : IsSplittingCharacter μ) (hR : UnrOff μ R) (hUn : UnitaryLift.Unr E) {N m₁ m₂ : ℕ} (e : N = m₁ + 1 + (m₂ + 1))
    (hb1 : IsLargeCMField E (m₁ + 1)) (hb2 : IsLargeCMField E (m₂ + 1)) (hBig : Big E N) {L : Wt E N} (hL : ∀ i, Antitone (L i)) {S u lam}
    (hRS : R ⊆ S) (hu : u ∈ S) (huW : u ∈ W.W)
    (Hc : ∀ (Sf : AutomorphicRepresentationsGL.CP E → Finset (Fin N)) lA lB A B, (∀ i, (Sf i).card = m₁ + 1) →
      IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (L i) (Sf i) (m₁ + 1)) lA A → IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (L i) (Sf i)ᶜ (m₂ + 1)) lB B →
      (∀ᶠ w in cofinite, w ∈ W.W → lam w = twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (lA w) (lB w)) → False) :
    ∃ T : SpectralExpansionFamily E N, T.Ok W R ∧ T.Rep W (EndoscopicKappaSum W (m₁ + 1) L) ∧ ∀ τ, IsRegularUnitOutside W S u τ → T.part W S lam τ = 0 := by
  subst e
  obtain ⟨pa, pb, T, ha, hb, o, r, p⟩ := mkT (W := W) h hK hm hR hUn hb1 hb2 hBig hL
  refine ⟨T, o, r, fun τ hτ => ?_⟩
  rw [p]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_contra c
  obtain ⟨lA, lB, A, B, x, y, z⟩ := exists_isobaric_twistedParameterSum h hUn hR hRS hu huW hτ (right_ne_zero_of_mul c)
  rw [ha j] at x
  rw [hb j] at y
  exact Hc j.1 lA lB A B (card_positionSets j) x y z

theorem T_pos (h : SpectralInputs) (hK : Key) (hU : Up) (hD : Down) (hm : IsSplittingCharacter μ) (hR : UnrOff μ R) (hUn : UnitaryLift.Unr E) {N m₁ m₂ : ℕ}
    (e : N = m₁ + 1 + (m₂ + 1)) (hb1 : IsLargeCMField E (m₁ + 1)) (hb2 : IsLargeCMField E (m₂ + 1)) (hBig : Big E N) {L : Wt E N} (hL : ∀ i, Antitone (L i))
    {la : AlgebraicWeight₂ (A0 E m₁)} {lb : AlgebraicWeight₂ (A0 E m₂)} {Pa : Cusp E (Fin (m₁ + 1))} {Pb : Cusp E (Fin (m₂ + 1))}
    (Ca : Coh la.a Pa) (Sa : SphIn Pa) (Cb : Coh lb.a Pb) (Sb : SphIn Pb) {S : Finset (Pl E)} {u : Pl E} {lam}
    (hRS : R ⊆ S) (hu : u ∈ S) (huW : u ∈ W.W) (sph : ∀ w ∈ W.W, w ∉ S → (Pa.loc w).Sph ∧ (Pb.loc w).Sph)
    (su : (Pa.loc u).Sph ∧ (Pb.loc u).Sph)
    (hl : ∀ w ∈ W.W, w ∉ S → lam w = twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (AutomorphicTensorProduct.sat (Pa.loc w)) (AutomorphicTensorProduct.sat (Pb.loc w)))
    {S₀ : Finset (Fin N)} (c0 : S₀.card = m₁ + 1) (wa : ∀ i, sub (L i) S₀ (m₁ + 1) = wt la i) (wb : ∀ i, sub (L i) S₀ᶜ (m₂ + 1) = wt lb i)
    (hsg : sgS S₀ = 1) (heps : centralSignProduct W μ (m₁ + 1) (m₂ + 1) = 1)
    (Hc : ∀ (Sf : AutomorphicRepresentationsGL.CP E → Finset (Fin N)) lA lB A B, (∀ i, (Sf i).card = m₁ + 1) →
      IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (L i) (Sf i) (m₁ + 1)) lA A → IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (L i) (Sf i)ᶜ (m₂ + 1)) lB B →
      (∀ᶠ w in cofinite, w ∈ W.W → lam w = twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (lA w) (lB w)) →
      A = {AutomorphicTensorProduct.cf Pa (Nat.succ_pos m₁)} ∧ B = {AutomorphicTensorProduct.cf Pb (Nat.succ_pos m₂)} ∧ ∀ i, Sf i = S₀)
    {f : ℕ → GLv (Fin N) u → ℂ} (hf : ∀ k, SupportedOnRegularSemisimple (f k) ∧ BiInv (PrincipalCongruenceSubgroup₆ u N 1) (f k))
    (hZ : ∀ (ρ : Rp (GLv (Fin (m₁ + 1)) u)) (ρ' : Rp (GLv (Fin (m₂ + 1)) u)), ρ.Good → ρ'.Good → ∃ Z : Multiset ℂ, 0 ∉ Z ∧
      (ρ.Sph → ρ'.Sph → Z ≠ 0) ∧ ∀ k, trK ρ (fun x => trK ρ' fun y => leviTransfer μ (e ▸ f k) x y) = (Z.map (· ^ (k + 1))).sum) :
    ∃ T : SpectralExpansionFamily E N, T.Ok W R ∧ T.Rep W (EndoscopicKappaSum W (m₁ + 1) L) ∧ ∃ m₀, ∀ m ≥ m₀, ∀ τs, Fam W S u f m τs → PS fun k => T.part W S lam (τs k) := by
  subst e
  obtain ⟨pa, pb, T, ha, hb, o, r, p⟩ := mkT (W := W) h hK hm hR hUn hb1 hb2 hBig hL
  refine ⟨T, o, r, ?_⟩
  let j₀ : PositionSets E (m₁ + 1) (m₁ + 1 + (m₂ + 1)) := ⟨fun _ => S₀, Fintype.mem_piFinset.2 fun _ =>
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, c0⟩⟩
  have wA : wt (pa j₀).l = wt la := (ha j₀).trans (funext wa)
  have wB : wt (pb j₀).l = wt lb := (hb j₀).trans (funext wb)
  have Ca' : Coh (pa j₀).l.a Pa := by rw [a_eq wA]; exact Ca
  have Cb' : Coh (pb j₀).l.a Pb := by rw [a_eq wB]; exact Cb
  obtain ⟨m₀, hm₀⟩ := isobaricSum_ps h hU hD hm hR hUn (pa j₀) (pb j₀) hb1 hb2 Ca' Sa Cb' Sb hRS hu huW sph su hl
    (fun lA lB A B x y z => by
      rw [ha j₀] at x
      rw [hb j₀] at y
      obtain ⟨a1, a2, -⟩ := Hc j₀.1 lA lB A B (card_positionSets j₀) x y z
      exact ⟨a1, a2⟩) hf hZ
  refine ⟨m₀, fun m hm' τs Fm => ?_⟩
  have hGt : ∀ k, IsRegularUnitOutside W S u (τs k) := fun k => ⟨by rw [Fm.fu]; exact (hf k).1, fun w a b => Fm.fo k w a b⟩
  have ev : (fun k => T.part W S lam (τs k)) = fun k => (SpectralExpansionFamily.box μ (pa j₀).X (pb j₀).X).part W S lam (τs k) := funext fun k => by
    rw [p]
    rw [Finset.sum_eq_single j₀]
    · simp [j₀, hsg, heps]
    · intro j _ hj
      by_contra c
      obtain ⟨lA, lB, A, B, x, y, z⟩ := exists_isobaric_twistedParameterSum h hUn hR hRS hu huW (hGt k) (right_ne_zero_of_mul c)
      rw [ha j] at x
      rw [hb j] at y
      exact hj (Subtype.ext (funext (Hc j.1 lA lB A B (card_positionSets j) x y z).2.2))
    · simp
  rw [ev]
  exact hm₀ m hm' τs Fm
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

theorem sub_zero {n : ℕ} (x : Fin (n + 1 + 1) → ℤ) (j : Fin (0 + 1)) : sub x ({0} : Finset (Fin (n + 1 + 1))) (0 + 1) j = x 0 + (n + 1) := by
  have h : ({0} : Finset (Fin (n + 1 + 1))).card = 0 + 1 := by simp
  have e : ({0} : Finset (Fin (n + 1 + 1))).orderEmbOfFin h j = 0 := by
    have := (({0} : Finset (Fin (n + 1 + 1))).orderEmbOfFin h j).2
    have m := Finset.orderEmbOfFin_mem _ h j
    simpa using m
  simp only [sub, dif_pos h, e]
  push_cast
  simp

theorem compl0_card (n : ℕ) : (({0} : Finset (Fin (n + 1 + 1)))ᶜ).card = n + 1 := by
  rw [Finset.card_compl]; simp

theorem sub_succ {n : ℕ} (x : Fin (n + 1 + 1) → ℤ) (j : Fin (n + 1)) :
    sub x ({0} : Finset (Fin (n + 1 + 1)))ᶜ (n + 1) j = x j.succ := by
  have h := compl0_card n
  have e : (fun j : Fin (n + 1) => j.succ) = (({0} : Finset (Fin (n + 1 + 1)))ᶜ).orderEmbOfFin h :=
    Finset.orderEmbOfFin_unique h (fun j => by simp [Fin.succ_ne_zero]) (fun a b c => Fin.succ_lt_succ_iff.2 c)
  have e' : (({0} : Finset (Fin (n + 1 + 1)))ᶜ).orderEmbOfFin h j = j.succ := (congrFun e j).symm
  simp only [sub, dif_pos h, e']
  simp only [Fin.val_succ]
  push_cast
  ring

theorem subsetSign_singleton_zero {n : ℕ} : sgS ({0} : Finset (Fin (n + 1 + 1))) = 1 := by
  simp [sgS]

theorem subsetSign_compl_singleton_zero {n : ℕ} (hn : Even (n + 1)) : sgS (({0} : Finset (Fin (n + 1 + 1)))ᶜ) = 1 := by
  unfold sgS
  obtain ⟨c, hc⟩ := hn
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  obtain rfl : n = 2 * d + 1 := by omega
  have s1 : ∑ j ∈ ({0} : Finset (Fin (2 * d + 1 + 1 + 1)))ᶜ, (j : ℕ) = (2 * d + 3) * (d + 1) := by
    have t := Finset.sum_compl_add_sum ({0} : Finset (Fin (2 * d + 1 + 1 + 1))) (fun j => (j : ℕ))
    rw [Fin.sum_univ_eq_sum_range (fun i => i)] at t
    have := Finset.sum_range_id_mul_two (2 * d + 1 + 1 + 1)
    simp at t
    simp at this
    rw [← t] at this
    have e : (2 * d + 3) * (d + 1) * 2 = (2 * d + 3) * (2 * d + 2) := by ring
    have e2 : (2 * d + 1 + 1 + 1) * (2 * d + 1 + 1) = (2 * d + 3) * (2 * d + 2) := by ring
    omega
  have s2 : (2 * d + 2) * (2 * d + 2 - 1) / 2 = (d + 1) * (2 * d + 1) := by
    have : (2 * d + 2) * (2 * d + 2 - 1) = 2 * ((d + 1) * (2 * d + 1)) := by
      rw [show 2 * d + 2 - 1 = 2 * d + 1 by omega]; ring
    rw [this]; simp
  rw [s1, compl0_card, show 2 * d + 1 + 1 = 2 * d + 2 by ring, s2]
  exact Even.neg_one_pow ⟨(d + 1) * (2 * d + 2), by ring⟩

theorem eps_one {a b' : ℕ} (h : Even (a * b')) : centralSignProduct W μ a b' = 1 := by
  unfold centralSignProduct
  simp [Even.neg_one_pow h]

theorem isLargeCMField_of_le {N M : ℕ} (h : M ≤ N) (hB : IsLargeCMField E N) : IsLargeCMField E M := by
  refine ⟨⟨hB.1.1, fun w hw => le_trans ?_ (hB.1.2 w hw)⟩, le_trans ?_ hB.2.1, hB.2.2⟩
  · have : (M : ℝ) ≤ N := by exact_mod_cast h
    gcongr
  · have := Nat.div_le_div_right (c := 2) h
    omega

theorem hc_two (hT : CuspFormTwists₂) (hSm : StrongMultiplicityOneSplit) (hm : IsSplittingCharacter μ) {n : ℕ} {l : AlgebraicWeight₂ (A0 E n)} {l₁ : AlgebraicWeight₂ (A0 E 0)} {L : AlgebraicWeight₂ (A0 E (n + 1))}
    (w1 : ∀ i j, wt L i j.succ = wt l i j) (w2 : ∀ i, wt l₁ i 0 = wt L i 0 + (n + 1)) (i₀ : AutomorphicRepresentationsGL.CP E)
    {P : Cusp E (Fin (n + 1))} {P₁ : Cusp E (Fin (0 + 1))} (C : Coh l.a P) (C₁ : Coh l₁.a P₁) {lam : Pl E → Multiset ℂ}
    (hlam : ∀ w, lam w = twistedParameterSum μ (n + 1) (0 + 1) w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)))
    {a b' : ℕ} (e : n + 1 + 1 = a + b') (ha : 0 < a) (hb : 0 < b') (Sf : AutomorphicRepresentationsGL.CP E → Finset (Fin (n + 1 + 1))) {lA lB A B}
    (hc : ∀ i, (Sf i).card = a) (hA : IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (wt L i) (Sf i) a) lA A) (hB : IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (wt L i) (Sf i)ᶜ b') lB B)
    (hl : ∀ᶠ w in cofinite, w ∈ W.W → lam w = twistedParameterSum μ a b' w (lA w) (lB w)) :
    (a = n + 1 ∧ b' = 0 + 1 ∧ A = {AutomorphicTensorProduct.cf P (Nat.succ_pos n)} ∧ B = {AutomorphicTensorProduct.cf P₁ (Nat.succ_pos 0)} ∧ ∀ i, Sf i = {0}ᶜ) ∨
    (a = 0 + 1 ∧ b' = n + 1 ∧ A = {AutomorphicTensorProduct.cf P₁ (Nat.succ_pos 0)} ∧ B = {AutomorphicTensorProduct.cf P (Nat.succ_pos n)} ∧ ∀ i, Sf i = {0}) := by
  have iA := ((hT E W).1 (n + 1) (Nat.succ_pos n) (wt l) l.a P (fun _ => rfl) l.cj C).1
  have iB := ((hT E W).1 (0 + 1) (Nat.succ_pos 0) (wt l₁) l₁.a P₁ (fun _ => rfl) l₁.cj C₁).1
  have eA : (fun i => sub (wt L i) ({0}ᶜ : Finset (Fin (n + 1 + 1))) (n + 1)) = wt l := funext fun i => funext fun j => by
    rw [sub_succ, w1]
  have eB : (fun i => sub (wt L i) (({0}ᶜ : Finset (Fin (n + 1 + 1))))ᶜ (0 + 1)) = wt l₁ := funext fun i => funext fun j => by
    rw [compl_compl, sub_zero]
    have : j = 0 := Fin.ext (by have h2 := j.2; simp)
    rw [this, w2]
  have eB' : (fun i => sub (wt L i) ({0} : Finset (Fin (n + 1 + 1))) (0 + 1)) = wt l₁ := by
    have := eB
    simpa only [compl_compl] using this
  have eA' : (fun i => sub (wt L i) (({0} : Finset (Fin (n + 1 + 1))))ᶜ (n + 1)) = wt l := eA
  obtain ⟨χ₀, χ₀', hχ₀, hB0⟩ := (hT E W).2 (n + 1) (0 + 1) μ (wt L) (fun _ => {0}ᶜ) (fun w => AutomorphicTensorProduct.sat (P.loc w))
    (fun w => AutomorphicTensorProduct.sat (P₁.loc w)) lam _ _ hm (fun _ => compl0_card n) (by rw [eA]; exact iA) (by rw [eB]; exact iB)
    (Filter.Eventually.of_forall fun w _ => hlam w)
  have un : ∀ (χ : AutomorphicRepresentationsGL.Hecke E) (k : ℕ), (∀ x, χ.χ x = (μ.χ x ^ k)⁻¹) → BaseChangeAndInduction.UH χ := fun χ k h x => by
    rw [h x]
    simp [hm.unit x]
  have gd : IsUnitaryCongruentIsobaric (AutomorphicTensorProduct.twI χ₀ {AutomorphicTensorProduct.cf P (Nat.succ_pos n)} + AutomorphicTensorProduct.twI χ₀' {AutomorphicTensorProduct.cf P₁ (Nat.succ_pos 0)}) := fun π hπ => by
    refine ⟨?_, AutomorphicRepresentationsGL.coE i₀, cong_of hB0.2.1 i₀ hπ⟩
    rcases Multiset.mem_add.1 hπ with h | h
    · obtain ⟨ρ, m, rfl⟩ := Multiset.mem_map.1 h
      obtain rfl := Multiset.mem_singleton.1 m
      exact BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ₀ (un _ _ fun x => (hχ₀ x).1) C.1
    · obtain ⟨ρ, m, rfl⟩ := Multiset.mem_map.1 h
      obtain rfl := Multiset.mem_singleton.1 m
      exact BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ₀' (un _ _ fun x => (hχ₀ x).2) C₁.1
  obtain ⟨χ, χ', hχ, hB1⟩ := exists_twist_isobaric_sum₂ hT hm e (wt L) Sf hc hA hB hl
  have eq := iso_eq hSm gd hB0 hB1
  have anti : ∀ i, Antitone (wt L i) := fun i => L.anti _
  rcases split_B (π := AutomorphicTensorProduct.cf P (Nat.succ_pos n)) (π' := AutomorphicTensorProduct.cf P₁ (Nat.succ_pos 0)) (b := n + 1) rfl rfl hA.1 hB.1 ha hb hχ hχ₀ eq with
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · left
    subst h1 h2 h3 h4
    refine ⟨rfl, rfl, rfl, rfl, fun i => pos_S e (anti i) (hc i) (compl0_card n) ?_⟩
    have t : (fun i => sub (wt L i) ({0}ᶜ : Finset (Fin (n + 1 + 1))) (n + 1)) = wt l := eA
    have u := (hA.2.1 i).2
    have v := (iA.2.1 i).2
    rw [← t] at v
    exact u.symm.trans v
  · right
    subst h1 h2 h3 h4
    refine ⟨rfl, rfl, rfl, rfl, fun i => pos_S e (anti i) (hc i) (by simp) ?_⟩
    have u := (hA.2.1 i).2
    have v := (iB.2.1 i).2
    rw [← eB'] at v
    exact u.symm.trans v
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

theorem ex_T (h : SpectralInputs) (hK : Key) (hU : Up) (hD : Down) (hm : IsSplittingCharacter μ) (hR : UnrOff μ R) {n : ℕ} (hev : Even (n + 1))
    (hB : IsLargeCMField E (n + 1 + 1)) {l : AlgebraicWeight₂ (A0 E n)} {l₁ : AlgebraicWeight₂ (A0 E 0)} {L : AlgebraicWeight₂ (A0 E (n + 1))}
    (w1 : ∀ i j, wt L i j.succ = wt l i j) (w2 : ∀ i, wt l₁ i 0 = wt L i 0 + (n + 1)) (i₀ : AutomorphicRepresentationsGL.CP E)
    {P : Cusp E (Fin (n + 1))} {P₁ : Cusp E (Fin (0 + 1))} (C : Coh l.a P) (Sp : SphIn P) (C₁ : Coh l₁.a P₁) (Sp₁ : SphIn P₁)
    {S : Finset (Pl E)} {u : Pl E} {lam : Pl E → Multiset ℂ}
    (hlam : ∀ w, lam w = twistedParameterSum μ (n + 1) (0 + 1) w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)))
    (hRS : R ⊆ S) (hu : u ∈ S) (huW : u ∈ W.W) (sph : ∀ w ∈ W.W, w ∉ S → (P.loc w).Sph ∧ (P₁.loc w).Sph)
    (su : (P.loc u).Sph ∧ (P₁.loc u).Sph) {f : ℕ → GLv (Fin (n + 1 + 1)) u → ℂ} (hf : ∀ k, SupportedOnRegularSemisimple (f k) ∧ BiInv (PrincipalCongruenceSubgroup₆ u _ 1) (f k))
    (hZ : ∀ (a b : ℕ) (e : n + 1 + 1 = a + b), 0 < a → 0 < b → ∀ (ρ : Rp (GLv (Fin a) u)) (ρ' : Rp (GLv (Fin b) u)), ρ.Good → ρ'.Good →
      ∃ Z : Multiset ℂ, 0 ∉ Z ∧ (ρ.Sph → ρ'.Sph → Z ≠ 0) ∧
        ∀ k, trK ρ (fun x => trK ρ' fun y => leviTransfer μ (e ▸ f k) x y) = (Z.map (· ^ (k + 1))).sum) (i : ℕ) (hi : i ≤ n) :
    ∃ T : SpectralExpansionFamily E (n + 1 + 1), T.Ok W R ∧ T.Rep W (EndoscopicKappaSum W (i + 1) (wt L)) ∧ ∃ m₀, ∀ m ≥ m₀, ∀ τs, Fam W S u f m τs →
      ((i = 0 ∨ i = n) → PS fun k => T.part W S lam (τs k)) ∧ ((i ≠ 0 ∧ i ≠ n) → ∀ k, T.part W S lam (τs k) = 0) := by
  have hUn : UnitaryLift.Unr E := hB.1.1
  have hL : ∀ i, Antitone (wt L i) := fun i => L.anti _
  have n0 : n ≠ 0 := by
    rintro rfl
    simp at hev
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSm, hTw, -⟩ := id h
  have wZ : ∀ i, sub (wt L i) ({0} : Finset (Fin (n + 1 + 1))) (0 + 1) = wt l₁ i := fun i => funext fun j => by
    rw [sub_zero]
    have : j = 0 := Fin.ext (by have h2 := j.2; simp)
    rw [this, w2]
  have wC : ∀ i, sub (wt L i) ({0} : Finset (Fin (n + 1 + 1)))ᶜ (n + 1) = wt l i := fun i => funext fun j => by
    rw [sub_succ, w1]
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · have e : n + 1 + 1 = 0 + 1 + (n + 1) := by omega
    obtain ⟨T, o, r, m₀, q⟩ := T_pos (lam := lam) h hK hU hD hm hR hUn e (isLargeCMField_of_le (by omega) hB) (isLargeCMField_of_le (by omega) hB) hB.1 hL C₁ Sp₁ C Sp hRS hu huW
      (fun w a b => (sph w a b).symm) su.symm (fun w _ _ => by rw [hlam]; unfold twistedParameterSum; exact add_comm _ _) (S₀ := {0}) (by simp) wZ wC
      subsetSign_singleton_zero (eps_one (by simpa using hev))
      (fun Sf lA lB A B hc' x y z => by
        rcases hc_two hTw hSm hm w1 w2 i₀ C C₁ hlam e (by omega) (by omega) Sf hc' x y z with ⟨c, -⟩ | ⟨-, -, a1, a2, a3⟩
        · omega
        · exact ⟨a1, a2, a3⟩) hf (hZ _ _ e (by omega) (by omega))
    exact ⟨T, o, r, m₀, fun m hm' τs Fm => ⟨fun _ => q m hm' τs Fm, fun c => absurd rfl c.1⟩⟩
  · by_cases hn : i = n
    · subst hn
      have e : i + 1 + 1 = i + 1 + (0 + 1) := rfl
      obtain ⟨T, o, r, m₀, q⟩ := T_pos (lam := lam) h hK hU hD hm hR hUn e (isLargeCMField_of_le (by omega) hB) (isLargeCMField_of_le (by omega) hB) hB.1 hL C Sp C₁ Sp₁ hRS hu huW
        sph su (fun w _ _ => hlam w) (S₀ := {0}ᶜ) (compl0_card i) wC (fun i' => by rw [compl_compl]; exact wZ i')
        (subsetSign_compl_singleton_zero hev) (eps_one (by simpa using hev))
        (fun Sf lA lB A B hc' x y z => by
          rcases hc_two hTw hSm hm w1 w2 i₀ C C₁ hlam e (by omega) (by omega) Sf hc' x y z with ⟨-, -, a1, a2, a3⟩ | ⟨c, -⟩
          · exact ⟨a1, a2, a3⟩
          · omega) hf (hZ _ _ e (by omega) (by omega))
      exact ⟨T, o, r, m₀, fun m hm' τs Fm => ⟨fun _ => q m hm' τs Fm, fun c => absurd rfl c.2⟩⟩
    · have e : n + 1 + 1 = i + 1 + (n - i + 1) := by omega
      obtain ⟨T, o, r, q⟩ := T_zero (S := S) (u := u) (lam := lam) h hK hm hR hUn e (isLargeCMField_of_le (by omega) hB) (isLargeCMField_of_le (by omega) hB) hB.1 hL hRS hu huW
        (fun Sf lA lB A B hc' x y z => by
          rcases hc_two hTw hSm hm w1 w2 i₀ C C₁ hlam e (by omega) (by omega) Sf hc' x y z with ⟨c, -⟩ | ⟨c, -⟩ <;> omega)
      refine ⟨T, o, r, 0, fun m _ τs Fm => ⟨fun c => by omega, fun _ k => q _ ⟨by rw [Fm.fu]; exact (hf k).1, fun w a b => Fm.fo k w a b⟩⟩⟩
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

theorem sum_id (e c : ℕ → ℂ) (Nn : ℂ) (n : ℕ) (c0 : c 0 = Nn) (cN : c (n + 1 + 1) = Nn) :
    Nn * ∑ a ∈ Finset.range (n + 1 + 1 + 1), e a - ∑ a ∈ Finset.range (n + 1 + 1 + 1), c a * e a -
      ∑ i ∈ Finset.range (n + 1), (Nn - c (i + 1)) * e (i + 1) = 0 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ (fun a => c a * e a), Finset.sum_range_succ', Finset.sum_range_succ' (fun a => c a * e a), c0, cN]
  have : Nn * ∑ i ∈ Finset.range (n + 1), e (i + 1) - ∑ i ∈ Finset.range (n + 1), c (i + 1) * e (i + 1) =
      ∑ i ∈ Finset.range (n + 1), (Nn - c (i + 1)) * e (i + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linear_combination this

theorem cS_a (n : ℕ) : cS (n + 1 + 1) 0 1 = ((n + 1 + 1 : ℕ) : ℤ) := by
  rw [cS_one _ _ (by omega)]; simp

theorem cS_b (n : ℕ) (hev : Even (n + 1)) : cS (n + 1 + 1) (n + 1 + 1) 1 = ((n + 1 + 1 : ℕ) : ℤ) := by
  rw [cS_one _ _ le_rfl, Odd.neg_one_pow hev.add_one]
  push_cast; ring

theorem cS_c (n : ℕ) : cS (n + 1 + 1) (0 + 1) 1 = -(n : ℤ) := by
  rw [cS_one _ _ (by omega)]
  push_cast; ring

theorem cS_d (n : ℕ) (hev : Even (n + 1)) : cS (n + 1 + 1) (n + 1) 1 = -(n : ℤ) := by
  rw [cS_one _ _ (by omega), Even.neg_one_pow hev]
  push_cast; ring

theorem core (h : SpectralInputs) (hK : Key) (hU : Up) (hD : Down) (hFRM : AnisotropicFrameExistence) {k₀ n : ℕ} (hev : Even (n + 1))
    (hk : ForallCMAlgebraFrames fun E _ _ N 𝔅 _ _ _ _ _ A q => N = n + 1 + 1 → Emb A →
      (∃ i₀, A.p i₀ = 1 ∧ (∃ i, i ≠ i₀) ∧ ∀ i ≠ i₀, ∀ p, A.sg i p = 1) → ∀ l : AlgebraicWeight₂ A, IsArithmeticProgressionWeight k₀ (wt l) → ∃ M, TrU M l)
    (hB : IsLargeCMField E (n + 1 + 1)) {l : AlgebraicWeight₂ (A0 E n)} {l₁ : AlgebraicWeight₂ (A0 E 0)} {L : AlgebraicWeight₂ (A0 E (n + 1))} (D : DefiniteUnitaryForms₂ L) (hAP : IsArithmeticProgressionWeight k₀ (wt L))
    (w1 : ∀ i j, wt L i j.succ = wt l i j) (w2 : ∀ i, wt l₁ i 0 = wt L i 0 + (n + 1))
    {P : Cusp E (Fin (n + 1))} {P₁ : Cusp E (Fin (0 + 1))} (C : Coh l.a P) (Sp : SphIn P) (C₁ : Coh l₁.a P₁) (Sp₁ : SphIn P₁)
    (hm : IsSplittingCharacter μ) (hR : UnrOff μ R) {S : Finset (Pl E)} {u : Pl E} {lam : Pl E → Multiset ℂ}
    (hlam : ∀ w, lam w = twistedParameterSum μ (n + 1) (0 + 1) w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)))
    (hRS : R ⊆ S) (hu : u ∈ S) (huW : u ∈ W.W) (sph : ∀ w ∈ W.W, w ∉ S → (P.loc w).Sph ∧ (P₁.loc w).Sph)
    (su : (P.loc u).Sph ∧ (P₁.loc u).Sph) (huR : u ∉ R) :
    ∃ Y, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ ∀ w ∈ W.W, w ∉ S → ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam w := by
  have hUn : UnitaryLift.Unr E := hB.1.1
  have hcard := hB.2.2
  obtain ⟨h0, hl0, hTr, hSe, hBo, hHc, hEu, hLo, hIn, hPo, hF, hG, hGD, hMu, hCn, hTn, hHp, hSy, hSm, hTw, -⟩ := id h
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  obtain ⟨𝔅, _, _, _, _, _, A', q', hE', i₁, hp1, hne, hsg⟩ := hFRM h0 E hUn hcard (n + 1) hev (Nat.succ_pos n)
  obtain ⟨L', hL'⟩ := hF.2 E 𝔅 (n + 1 + 1) A' (Nat.succ_pos _) (wt L) (fun i => L.anti _)
  obtain ⟨M', hM'⟩ := hk E (n + 1 + 1) 𝔅 A' q' (Nat.succ_pos _) rfl hE' ⟨i₁, hp1, hne, hsg⟩ L' (by rw [hL']; exact hAP)
  obtain ⟨ι, c, Y, σ, g⟩ := hG h0 hl0 hLo E (n + 1 + 1) (StandardMatrixAlgebra E (n + 1 + 1)) (A0 E (n + 1)) D.q (Nat.succ_pos _) D.M D.tr.1 W
  obtain ⟨ι', c', Y', σ', g'⟩ := hG h0 hl0 hLo E (n + 1 + 1) 𝔅 A' q' (Nat.succ_pos _) M' hM'.1 W
  obtain ⟨i₀⟩ : Nonempty (AutomorphicRepresentationsGL.CP E) := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨f, f1, f2, f3⟩ := (hIn hO hLo E (n + 1 + 1) (Nat.succ_pos _)).2 u
  have hf : ∀ k, SupportedOnRegularSemisimple (f k) ∧ BiInv (PrincipalCongruenceSubgroup₆ u _ 1) (f k) := fun k => ⟨(f1 k).2.1, (f1 k).2.2⟩
  have TT : ∀ i : Fin (n + 1), _ := fun i => ex_T h hK hU hD hm hR hev hB w1 w2 i₀ C Sp C₁ Sp₁ hlam hRS hu huW sph su hf
    (fun a b e ha hb ρ ρ' x y => f3 a b e μ ha hb (hR u huR) ρ ρ' x y) i.1 (by have := i.2; omega)
  choose T To Tr m₀ Tm using TT
  obtain ⟨τs, Fm⟩ := ex_fam hO W S u hu f (fun k => (f1 k).1) (Finset.univ.sup m₀)
  have hTm := fun i => Tm i _ (Finset.le_sup (Finset.mem_univ i)) τs Fm
  obtain ⟨G, hGd⟩ : ∃ G, G = auxiliaryDatum ι (fun i => (c i : ℂ)) σ := ⟨_, rfl⟩
  obtain ⟨G', hG'd⟩ : ∃ G', G' = auxiliaryDatum ι' (fun i => (c' i : ℂ)) σ' := ⟨_, rfl⟩
  have Go : G.Ok W R := hGd ▸ expansion_admissible_mono g.ok (Finset.empty_subset _)
  have Go' : G'.Ok W R := hG'd ▸ expansion_admissible_mono g'.ok (Finset.empty_subset _)
  have hv : ∀ τ, (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → G.val W τ = ∑ a ∈ Finset.range (n + 1 + 1 + 1), EndoscopicKappaSum W a (wt L) τ := fun τ hτ => by
    rw [hGd, val_gen h0 hCn hUn (Nat.succ_pos _) (hF.1 E (n + 1)).1 D.q L D.M D.tr g τ hτ]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [A0_p, cS_top]
  have hpN : ∀ i, i ≠ i₁ → A'.p i = n + 1 + 1 := fun i hi => by simp [Arc.p, hsg i hi]
  have hv' : ∀ τ, (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → G'.val W τ =
      ∑ a ∈ Finset.range (n + 1 + 1 + 1), ((cS (n + 1 + 1) a 1 : ℤ) : ℂ) * EndoscopicKappaSum W a (wt L) τ := fun τ hτ => by
    rw [hG'd, val_gen h0 hCn hUn (Nat.succ_pos _) hE' q' L' M' hM' g' τ hτ, hL']
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.prod_eq_single i₁ (fun i hi => by rw [hpN i hi, cS_top]; simp), hp1]
  let z : Bool ⊕ Fin (n + 1) → ℂ := Sum.elim (fun b => cond b ((n + 1 + 1 : ℕ) : ℂ) (-1))
    (fun i => -(((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (i.1 + 1) 1 : ℤ) : ℂ)))
  let Yf : Bool ⊕ Fin (n + 1) → SpectralExpansionFamily E (n + 1 + 1) := Sum.elim (fun b => cond b G G') T
  have hYo : ∀ j, (Yf j).Ok W R := by
    rintro (b | i)
    · cases b
      · exact Go'
      · exact Go
    · exact To i
  obtain ⟨so, sv⟩ := (hSe hO hl0 E (n + 1 + 1) W R).2 _ z Yf hYo
  have ex : ∀ F : SpectralExpansionFamily E (n + 1 + 1) → ℂ, ∑ j, z j * F (Yf j) = ((n + 1 + 1 : ℕ) : ℂ) * F G - F G' -
      ∑ i : Fin (n + 1), (((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (i.1 + 1) 1 : ℤ) : ℂ)) * F (T i) := fun F => by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, z, Yf, cond_true, cond_false, neg_mul, Finset.sum_neg_distrib, one_mul]
    ring
  have hval : ∀ τ, (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → (SpectralExpansionFamily.sum z Yf).val W τ = 0 := fun τ hτ => by
    rw [(sv τ).1, ex (fun X => X.val W τ)]
    have e : ∀ i : Fin (n + 1), (T i).val W τ = EndoscopicKappaSum W (i.1 + 1) (wt L) τ := fun i => (Tr i τ hτ).symm
    simp only [e]
    rw [hv τ hτ, hv' τ hτ, Fin.sum_univ_eq_sum_range (fun i => (((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (i + 1) 1 : ℤ) : ℂ)) * EndoscopicKappaSum W (i + 1) (wt L) τ)]
    exact sum_id (fun a => EndoscopicKappaSum W a (wt L) τ) (fun a => ((cS (n + 1 + 1) a 1 : ℤ) : ℂ)) _ n (by simp only [cS_a]; simp)
      (by simp only [cS_b n hev]; simp)
  have hpart : ∀ k, (SpectralExpansionFamily.sum z Yf).part W S lam (τs k) = 0 := fun k =>
    ((hSe hO hl0 E (n + 1 + 1) W R).1 _ S (τs k) so hRS (fun w a b => Fm.fo k w a b)).2.2
      (fun τ' e1 e2 => hval τ' ⟨u, huW, by rw [e1 u hu, Fm.fu]; exact (f1 k).2.1⟩) lam
  have hp2 : ∀ k, ((n + 1 + 1 : ℕ) : ℂ) * G.part W S lam (τs k) - G'.part W S lam (τs k) -
      ∑ i : Fin (n + 1), (((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (i.1 + 1) 1 : ℤ) : ℂ)) * (T i).part W S lam (τs k) = 0 := fun k => by
    rw [← ex (fun X => X.part W S lam (τs k)), ← (sv (τs k)).2 S lam]
    exact hpart k
  have hco : ∀ i : Fin (n + 1), (i.1 = 0 ∨ i.1 = n) → ((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (i.1 + 1) 1 : ℤ) : ℂ) = ((2 * (n : ℝ) + 2 : ℝ) : ℂ) := by
    rintro i (e | e)
    · rw [e, cS_c]; push_cast; ring
    · rw [e, cS_d n hev]; push_cast; ring
  have hps : ∀ i : Fin (n + 1), (i.1 = 0 ∨ i.1 = n) → PS fun k => (((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (i.1 + 1) 1 : ℤ) : ℂ)) * (T i).part W S lam (τs k) := fun i hi => by
    rw [hco i hi]
    exact ((hTm i).1 hi).smul (by positivity)
  have pG' : PP fun k => G'.part W S lam (τs k) := by
    refine spectralSum_all hO Go' Fm hu huW (fun k => (hf k).2) {i | G'.In W S lam i} fun i hi => ?_
    subst hG'd
    obtain ⟨Z, z0, -, ze⟩ := f2 (σ' i u) ((g'.irr i).2.2 u huW).1.1
    have rr : ∀ w, ∃ r : ℝ, w ∈ W.W → 0 ≤ r ∧ trK (σ' i w) (ind w _ (Finset.univ.sup m₀)) = r := fun w => by
      by_cases hw : w ∈ W.W
      · obtain ⟨r, r0, re, -⟩ := (hLo hO hl0 E _ w (Nat.succ_pos _) _ ((g'.irr i).2.2 w hw).1.1).2.2.2.2.1 (Finset.univ.sup m₀)
        exact ⟨r, fun _ => ⟨r0, re⟩⟩
      · exact ⟨0, fun e => absurd e hw⟩
    choose r hr using rr
    exact ⟨c' i, r, Z, by positivity, by simp [auxiliaryDatum], fun w a b => (Go'.sph i w a (fun e => b (hRS e)) _ (hi w a b)).2.2.1,
      fun w a _ _ => (hr w a).1, fun w a _ _ => (hr w a).2, z0, ze⟩
  have n0 : n ≠ 0 := by
    rintro rfl
    simp at hev
  obtain ⟨i, hi⟩ : ∃ i, G.In W S lam i := by
    by_contra hno
    have G0 : ∀ k, G.part W S lam (τs k) = 0 := fun k => by
      by_contra c
      exact hno (part_ne c)
    have p0 := hps ⟨0, by omega⟩ (Or.inl rfl)
    have pr : PP fun k => ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (n + 1)),
        (((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (i.1 + 1) 1 : ℤ) : ℂ)) * (T i).part W S lam (τs k) := by
      refine PP.sum _ _ fun i _ => ?_
      by_cases hc : i.1 = 0 ∨ i.1 = n
      · exact (hps i hc).pp
      · have e : (fun k => (((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (i.1 + 1) 1 : ℤ) : ℂ)) * (T i).part W S lam (τs k)) = fun _ => 0 :=
          funext fun k => by rw [(hTm i).2 (not_or.1 hc) k, mul_zero]
        rw [e]
        exact PP.zero
    refine PS.ne (hPo hO hTr hLo).2 ((p0.add pr).add pG') fun k => ?_
    have := hp2 k
    rw [G0 k, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (n + 1)))] at this
    simp only at this ⊢
    linear_combination -this
  subst hGd
  exact ⟨Y i, (g.irr i).1, (g.irr i).2.1, fun w a b => ⟨σ i w, ((g.irr i).2.2 w a).1, (spherical_and_satake_of_eq_some (hi w a b)).1, (spherical_and_satake_of_eq_some (hi w a b)).2⟩⟩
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

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]

theorem ex_half : Nonempty (UnitaryTraceComparison.Half E) := by
  obtain ⟨lo, -⟩ := exists_wellOrder (Pl E)
  let r : Pl E → Pl E → Prop := fun a b => a < b
  have irr : ∀ w, ¬ r w w := fun w => lt_irrefl w
  refine ⟨⟨{w | r w (cP w)}, fun w => ⟨fun h => ?_, ?_⟩, fun w hw h => ?_⟩⟩
  · rcases lt_trichotomy w (cP w) with a | a | a
    · exact Or.inl a
    · exact absurd a.symm h
    · right
      show r (cP w) (cP (cP w))
      rw [UnitaryLift.conjPlace_conjPlace₆]; exact a
  · rintro (a | a) e
    · have a' : r w (cP w) := a
      rw [show cP w = w from e] at a'
      exact irr w a'
    · have a' : r (cP w) (cP (cP w)) := a
      rw [UnitaryLift.conjPlace_conjPlace₆, show cP w = w from e] at a'
      exact irr w a'
  · have a : r w (cP w) := hw
    have b : r (cP w) (cP (cP w)) := h
    rw [UnitaryLift.conjPlace_conjPlace₆] at b
    exact lt_asymm a b

theorem character_uniformiser_conjPlace_eq_inv {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : IsSplittingCharacter μ) {R : Finset (Pl E)} (hR : UnrOff μ R) {w : Pl E} (h : cP w ≠ w) (hc : cP w ∉ R) :
    (μ.loc (cP w) (SymplecticTransfer.unif (cP w)) : ℂ) = ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹ := by
  have h1 := hμ.spl w h (SymplecticTransfer.unif w)
  set y := Units.map (UnitaryLift.cL (rfl : cP w = cP w)).toMonoidHom (SymplecticTransfer.unif w) with hy
  have n1 : ‖(y : Fv E (cP w))‖ = ‖(SymplecticTransfer.unif w).val‖ := UnitaryLift.norm_cL rfl _
  have nm : ‖(SymplecticTransfer.unif (cP w) * y⁻¹).val‖ = 1 := by
    have q0 : (SymplecticTransfer.qv (cP w) : ℝ) ≠ 0 := (by have := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ (cP w); linarith)
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, n1, SymplecticTransfer.norm_unif, SymplecticTransfer.norm_unif, UnitaryLift.residueCard_conjPlace₅]
    rw [UnitaryLift.residueCard_conjPlace₅] at q0
    field_simp
  have e := hR _ hc _ nm
  rw [map_mul, map_inv, mul_inv_eq_one] at e
  rw [e, h1]
  simp

theorem map_inv_cmb_eq_cmb_map_inv {μ : AutomorphicRepresentationsGL.Hecke E} {n : ℕ} {v v' : Pl E} (α β : Multiset ℂ)
    (h : (μ.loc v' (SymplecticTransfer.unif v') : ℂ) = ((μ.loc v (SymplecticTransfer.unif v) : ℂ))⁻¹) :
    (twistedParameterSum μ (n + 1) (0 + 1) v α β).map (·⁻¹) = twistedParameterSum μ (n + 1) (0 + 1) v' (α.map (·⁻¹)) (β.map (·⁻¹)) := by
  simp only [twistedParameterSum, Multiset.map_add, Multiset.map_map, Function.comp, h, mul_inv, inv_pow, inv_inv]
end EvenRankSpectralSide

open EvenRankSpectralSide in
theorem eV2 (hLc : ConjugatePlaceComponent) : EvenRankOccurrenceOfInputs := by
  unfold ConjugatePlaceComponent ForallCMAlgebraFrames at hLc
  intro h hK hU hD hFRM hGp n hev
  obtain ⟨k₀, hk1, hk⟩ := hGp (n + 1) hev
  refine ⟨k₀, hk1, ?_⟩
  intro E _ _ hB l l₁ L D hAP w1 w2 P P₁ C Sp C₁ Sp₁ μ R hm hR u hcu hu1 hu2 su su₁
  obtain ⟨W⟩ := ex_half (E := E)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTw, -⟩ := id h
  have t1 : ∀ w, (P.loc w).Sph → (P.loc (cP w)).Sph ∧ AutomorphicTensorProduct.sat (P.loc (cP w)) = (AutomorphicTensorProduct.sat (P.loc w)).map (·⁻¹) :=
    ((hTw E W).1 (n + 1) (Nat.succ_pos n) (wt l) l.a P (fun _ => rfl) l.cj C).2.2
  have t2 : ∀ w, (P₁.loc w).Sph → (P₁.loc (cP w)).Sph ∧ AutomorphicTensorProduct.sat (P₁.loc (cP w)) = (AutomorphicTensorProduct.sat (P₁.loc w)).map (·⁻¹) :=
    ((hTw E W).1 (0 + 1) (Nat.succ_pos 0) (wt l₁) l₁.a P₁ (fun _ => rfl) l₁.cj C₁).2.2
  have hfin : {w | ¬ ((P.loc w).Sph ∧ (P₁.loc w).Sph)}.Finite :=
    Filter.eventually_cofinite.1 (((LocalHarmonicAnalysis.flathAll E _ P).unr.mono fun u h => h _ (LocalCoefficients.locF_holds E _ P u).1).and
      ((LocalHarmonicAnalysis.flathAll E _ P₁).unr.mono fun u h => h _ (LocalCoefficients.locF_holds E _ P₁ u).1))
  have main : ∀ u', u' ∈ W.W → u' ∉ R → (P.loc u').Sph → (P₁.loc u').Sph → (∀ w, w ≠ u → w ≠ cP u → w ≠ u' ∧ cP w ≠ u') →
      ∃ Y, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → (P.loc w).Sph → (P₁.loc w).Sph →
        ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)) := by
    intro u' huW huR s s₁ hne
    obtain ⟨Y, y1, y2, y3⟩ := core (W := W) (S := insert u' (R ∪ hfin.toFinset)) (u := u')
      (lam := fun w => twistedParameterSum μ (n + 1) (0 + 1) w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)))
      h hK hU hD hFRM hev hk hB D hAP w1 w2 C Sp C₁ Sp₁ hm hR (fun _ => rfl)
      (fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)) (Finset.mem_insert_self _ _) huW
      (fun w _ b => by
        by_contra c
        exact b (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hfin.mem_toFinset.2 c)))) ⟨s, s₁⟩ huR
    have notS : ∀ w, w ≠ u' → w ∉ R → (P.loc w).Sph → (P₁.loc w).Sph → w ∉ insert u' (R ∪ hfin.toFinset) := fun w a b c d e => by
      rcases Finset.mem_insert.1 e with e | e
      · exact a e
      · rcases Finset.mem_union.1 e with e | e
        · exact b e
        · exact (hfin.mem_toFinset.1 e) ⟨c, d⟩
    refine ⟨Y, y1, y2, fun w hw r1 r2 e1 e2 p1 p2 => ?_⟩
    obtain ⟨n1, n2⟩ := hne w e1 e2
    by_cases hW : w ∈ W.W
    · exact y3 w hW (notS w n1 r1 p1 p2)
    · have hcW : cP w ∈ W.W := ((W.spec w).1 hw).resolve_left hW
      obtain ⟨x, rfl⟩ : ∃ x, w = cP x := ⟨cP w, (UnitaryLift.conjPlace_conjPlace₆ w).symm⟩
      have ex : cP (cP x) = x := UnitaryLift.conjPlace_conjPlace₆ x
      rw [ex] at hcW r2 n2
      have hx : cP x ≠ x := fun e => hW (by rw [e]; exact hcW)
      have q1 := t1 (cP x) p1
      have q2 := t2 (cP x) p2
      rw [ex] at q1 q2
      obtain ⟨ρ, a1, a2, a3⟩ := y3 x hcW (notS x n2 r2 q1.1 q2.1)
      obtain ⟨ρ', b1, -, b3, b4, -⟩ := hLc E (n + 1 + 1) (StandardMatrixAlgebra E (n + 1 + 1)) (A0 E (n + 1)) D.q (Nat.succ_pos _) D.M Y x ρ hx a1
      refine ⟨ρ', b1, b3.2 a2, ?_⟩
      rw [b4 a2, a3, (t1 x q1.1).2, (t2 x q2.1).2]
      exact map_inv_cmb_eq_cmb_map_inv _ _ (character_uniformiser_conjPlace_eq_inv hm hR hx r1)
  rcases (W.spec u).1 hcu with a | a
  · exact main u a hu1 su su₁ fun w e1 e2 => ⟨e1, fun e => e2 (by rw [← e, UnitaryLift.conjPlace_conjPlace₆])⟩
  · exact main (cP u) a hu2 (t1 u su).1 (t2 u su₁).1 fun w e1 e2 =>
      ⟨e2, fun e => e1 ((Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆) e)⟩
end UnitaryTraceFormula
end
end
