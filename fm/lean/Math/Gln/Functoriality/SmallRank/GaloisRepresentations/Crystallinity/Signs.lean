import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.EvenRankIsobaricSums
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.SumInterchange
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.UnitaryGroupStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.HermitianForms
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZeroStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.TwistedDual
import Gln.Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.Ramanujan
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.TraceLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightCombinatorics
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ArbitraryWeightStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZero
import Gln.Functoriality.SmallRank.Assembly.UnitaryGroups.GaloisRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.PadicWeight
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.CrystallineLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ResidualFields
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
namespace Crystallinity.EvenRankSigns
open UnitaryTraceFormula UnitaryTraceFormula.EvenRankSpectralSide
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {W : UnitaryTraceComparison.Half E} {μ : AutomorphicRepresentationsGL.Hecke E} {R : Finset (Pl E)}
theorem cc {n : ℕ} (p : Fin (n + 1)) : (({p} : Finset (Fin (n + 1)))ᶜ).card = n := by
  rw [Finset.card_compl]; simp
theorem sign_compl_singleton {n : ℕ} (p : Fin (n + 1)) : sgS (({p} : Finset (Fin (n + 1)))ᶜ) = (-1) ^ n * (-1) ^ (p : ℕ) := by
  unfold sgS
  have t := Finset.sum_compl_add_sum ({p} : Finset (Fin (n + 1))) (fun j => (j : ℕ))
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_succ, Finset.sum_range_id, Finset.sum_singleton] at t
  rw [cc, ← pow_add]
  generalize ∑ j ∈ ({p} : Finset (Fin (n + 1)))ᶜ, (j : ℕ) = s at t ⊢
  generalize n * (n - 1) / 2 = c at t ⊢
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n + p)]
  congr 1
  omega
theorem cS_succ_eq_add_one_sub_two_mul (n a : ℕ) (h : a ≤ n + 1) : cS (n + 1) a n = ((n : ℤ) + 1) - 2 * a := by
  unfold cS
  have e : Finset.powersetCard n (Finset.univ : Finset (Fin (n + 1))) =
      Finset.univ.image fun p : Fin (n + 1) => ({p} : Finset (Fin (n + 1)))ᶜ := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image, Finset.mem_univ]
    constructor
    · intro hS
      obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (show Sᶜ.card = 1 by rw [Finset.card_compl, hS]; simp)
      exact ⟨p, by rw [← hp, compl_compl]⟩
    · rintro ⟨p, rfl⟩; exact cc p
  rw [e, Finset.sum_image fun x _ y _ h => Finset.singleton_injective (compl_injective h)]
  have f : ∀ s : Fin (n + 1), ((-1 : ℤ)) ^ (Finset.univ.filter fun j : Fin (n + 1) => (j : ℕ) < a ∧ j ∉ ({s} : Finset (Fin (n + 1)))ᶜ).card =
      1 - 2 * if (s : ℕ) < a then 1 else 0 := fun s => by
    split_ifs with hs
    · have : (Finset.univ.filter fun j : Fin (n + 1) => (j : ℕ) < a ∧ j ∉ ({s} : Finset (Fin (n + 1)))ᶜ) = {s} := by
        ext j; simp; rintro rfl; exact hs
      rw [this]; simp
    · have : (Finset.univ.filter fun j : Fin (n + 1) => (j : ℕ) < a ∧ j ∉ ({s} : Finset (Fin (n + 1)))ᶜ) = ∅ := by
        ext j; simp; rintro h rfl; exact hs h
      rw [this]; simp
  simp only [f]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right h]
  simp
open TransferEulerRelation in
theorem neg_d (W : UnitaryTraceComparison.Half E) (hm : IsSplittingCharacter μ) : (-1 : ℂ) ^ Fintype.card (AutomorphicRepresentationsGL.CP E) = 1 := by
  obtain ⟨fin, p⟩ := mu_prod hm (-1)
  rw [split W _ fin, finprod_mem_of_eqOn_one (fun w hw => ?_), finprod_mem_of_eqOn_one (fun w hw => ?_)] at p
  · simpa using p
  · have hne : cP w ≠ w := fun e => ((W.spec w).2 (Or.inl hw)) e
    have : sU (-1 : Eˣ) = -1 := Units.ext (by simp [sU])
    simp [loc_spl hm hne, this]
  · have := hm.inert w hw (uE w (-1)) 0 (by rw [nrm_s w (by simp)]; simp)
    simpa using this
theorem T_pos' (h : SpectralInputs) (hK : Key) (hU : Up) (hD : Down) (hm : IsSplittingCharacter μ) (hR : UnrOff μ R) (hUn : UnitaryLift.Unr E) {N m₁ m₂ : ℕ}
    (e : N = m₁ + 1 + (m₂ + 1)) (hb1 : IsLargeCMField E (m₁ + 1)) (hb2 : IsLargeCMField E (m₂ + 1)) (hBig : Big E N) {L : Wt E N} (hL : ∀ i, Antitone (L i))
    {la : AlgebraicWeight₂ (A0 E m₁)} {lb : AlgebraicWeight₂ (A0 E m₂)} {Pa : Cusp E (Fin (m₁ + 1))} {Pb : Cusp E (Fin (m₂ + 1))}
    (Ca : Coh la.a Pa) (Sa : SphIn Pa) (Cb : Coh lb.a Pb) (Sb : SphIn Pb) {S : Finset (Pl E)} {u : Pl E} {lam}
    (hRS : R ⊆ S) (hu : u ∈ S) (huW : u ∈ W.W) (sph : ∀ w ∈ W.W, w ∉ S → (Pa.loc w).Sph ∧ (Pb.loc w).Sph)
    (su : (Pa.loc u).Sph ∧ (Pb.loc u).Sph)
    (hl : ∀ w ∈ W.W, w ∉ S → lam w = twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (AutomorphicTensorProduct.sat (Pa.loc w)) (AutomorphicTensorProduct.sat (Pb.loc w)))
    {S₀ : AutomorphicRepresentationsGL.CP E → Finset (Fin N)} (c0 : ∀ i, (S₀ i).card = m₁ + 1) (wa : ∀ i, sub (L i) (S₀ i) (m₁ + 1) = wt la i)
    (wb : ∀ i, sub (L i) (S₀ i)ᶜ (m₂ + 1) = wt lb i)
    (hsg : centralSignProduct W μ (m₁ + 1) (m₂ + 1) * ∏ i, (sgS (S₀ i) : ℂ) = 1)
    (Hc : ∀ (Sf : AutomorphicRepresentationsGL.CP E → Finset (Fin N)) lA lB A B, (∀ i, (Sf i).card = m₁ + 1) →
      IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (L i) (Sf i) (m₁ + 1)) lA A → IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (L i) (Sf i)ᶜ (m₂ + 1)) lB B →
      (∀ᶠ w in cofinite, w ∈ W.W → lam w = twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (lA w) (lB w)) →
      A = {AutomorphicTensorProduct.cf Pa (Nat.succ_pos m₁)} ∧ B = {AutomorphicTensorProduct.cf Pb (Nat.succ_pos m₂)} ∧ ∀ i, Sf i = S₀ i)
    {f : ℕ → GLv (Fin N) u → ℂ} (hf : ∀ k, SupportedOnRegularSemisimple (f k) ∧ BiInv (PrincipalCongruenceSubgroup₆ u N 1) (f k))
    (hZ : ∀ (ρ : Rp (GLv (Fin (m₁ + 1)) u)) (ρ' : Rp (GLv (Fin (m₂ + 1)) u)), ρ.Good → ρ'.Good → ∃ Z : Multiset ℂ, 0 ∉ Z ∧
      (ρ.Sph → ρ'.Sph → Z ≠ 0) ∧ ∀ k, trK ρ (fun x => trK ρ' fun y => leviTransfer μ (e ▸ f k) x y) = (Z.map (· ^ (k + 1))).sum) :
    ∃ T : SpectralExpansionFamily E N, T.Ok W R ∧ T.Rep W (EndoscopicKappaSum W (m₁ + 1) L) ∧ ∃ m₀, ∀ m ≥ m₀, ∀ τs, Fam W S u f m τs → PS fun k => T.part W S lam (τs k) := by
  subst e
  obtain ⟨pa, pb, T, ha, hb, o, r, p⟩ := mkT (W := W) h hK hm hR hUn hb1 hb2 hBig hL
  refine ⟨T, o, r, ?_⟩
  let j₀ : PositionSets E (m₁ + 1) (m₁ + 1 + (m₂ + 1)) := ⟨S₀, Fintype.mem_piFinset.2 fun i =>
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, c0 i⟩⟩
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
    · rw [show centralSignProduct W μ (m₁ + 1) (m₂ + 1) * ∏ i, (sgS (j₀.1 i) : ℂ) = 1 from hsg, one_mul]
    · intro j _ hj
      by_contra c
      obtain ⟨lA, lB, A, B, x, y, z⟩ := exists_isobaric_twistedParameterSum h hUn hR hRS hu huW (hGt k) (right_ne_zero_of_mul c)
      rw [ha j] at x
      rw [hb j] at y
      exact hj (Subtype.ext (funext (Hc j.1 lA lB A B (card_positionSets j) x y z).2.2))
    · simp
  rw [ev]
  exact hm₀ m hm' τs Fm
theorem hc_two' (hT : CuspFormTwists₂) (hSm : StrongMultiplicityOneSplit) (hm : IsSplittingCharacter μ) {n : ℕ} {l : AlgebraicWeight₂ (A0 E n)} {l₁ : AlgebraicWeight₂ (A0 E 0)} {L : AlgebraicWeight₂ (A0 E (n + 1))}
    {pos : AutomorphicRepresentationsGL.CP E → Fin (n + 1 + 1)} (w1 : ∀ i, wt l i = sub (wt L i) {pos i}ᶜ (n + 1)) (w2 : ∀ i, wt l₁ i = sub (wt L i) {pos i} 1) (i₀ : AutomorphicRepresentationsGL.CP E)
    {P : Cusp E (Fin (n + 1))} {P₁ : Cusp E (Fin (0 + 1))} (C : Coh l.a P) (C₁ : Coh l₁.a P₁) {lam : Pl E → Multiset ℂ}
    (hlam : ∀ w, lam w = twistedParameterSum μ (n + 1) (0 + 1) w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)))
    {a b' : ℕ} (e : n + 1 + 1 = a + b') (ha : 0 < a) (hb : 0 < b') (Sf : AutomorphicRepresentationsGL.CP E → Finset (Fin (n + 1 + 1))) {lA lB A B}
    (hc : ∀ i, (Sf i).card = a) (hA : IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (wt L i) (Sf i) a) lA A) (hB : IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (wt L i) (Sf i)ᶜ b') lB B)
    (hl : ∀ᶠ w in cofinite, w ∈ W.W → lam w = twistedParameterSum μ a b' w (lA w) (lB w)) :
    (a = n + 1 ∧ b' = 0 + 1 ∧ A = {AutomorphicTensorProduct.cf P (Nat.succ_pos n)} ∧ B = {AutomorphicTensorProduct.cf P₁ (Nat.succ_pos 0)} ∧ ∀ i, Sf i = {pos i}ᶜ) ∨
    (a = 0 + 1 ∧ b' = n + 1 ∧ A = {AutomorphicTensorProduct.cf P₁ (Nat.succ_pos 0)} ∧ B = {AutomorphicTensorProduct.cf P (Nat.succ_pos n)} ∧ ∀ i, Sf i = {pos i}) := by
  have iA := ((hT E W).1 (n + 1) (Nat.succ_pos n) (wt l) l.a P (fun _ => rfl) l.cj C).1
  have iB := ((hT E W).1 (0 + 1) (Nat.succ_pos 0) (wt l₁) l₁.a P₁ (fun _ => rfl) l₁.cj C₁).1
  have eA : (fun i => sub (wt L i) ({pos i}ᶜ : Finset (Fin (n + 1 + 1))) (n + 1)) = wt l := funext fun i => (w1 i).symm
  have eB' : (fun i => sub (wt L i) ({pos i} : Finset (Fin (n + 1 + 1))) (0 + 1)) = wt l₁ := funext fun i => (w2 i).symm
  have eB : (fun i => sub (wt L i) (({pos i}ᶜ : Finset (Fin (n + 1 + 1))))ᶜ (0 + 1)) = wt l₁ := by
    simpa only [compl_compl] using eB'
  obtain ⟨χ₀, χ₀', hχ₀, hB0⟩ := (hT E W).2 (n + 1) (0 + 1) μ (wt L) (fun i => {pos i}ᶜ) (fun w => AutomorphicTensorProduct.sat (P.loc w))
    (fun w => AutomorphicTensorProduct.sat (P₁.loc w)) lam _ _ hm (fun i => cc (pos i)) (by rw [eA]; exact iA) (by rw [eB]; exact iB)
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
    refine ⟨rfl, rfl, rfl, rfl, fun i => pos_S e (anti i) (hc i) (cc (pos i)) ?_⟩
    have t : (fun i => sub (wt L i) ({pos i}ᶜ : Finset (Fin (n + 1 + 1))) (n + 1)) = wt l := eA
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
theorem ex_T' (h : SpectralInputs) (hK : Key) (hU : Up) (hD : Down) (hm : IsSplittingCharacter μ) (hR : UnrOff μ R) {n : ℕ} (n0 : n ≠ 0)
    (hB : IsLargeCMField E (n + 1 + 1)) {l : AlgebraicWeight₂ (A0 E n)} {l₁ : AlgebraicWeight₂ (A0 E 0)} {L : AlgebraicWeight₂ (A0 E (n + 1))}
    {pos : AutomorphicRepresentationsGL.CP E → Fin (n + 1 + 1)} (w1 : ∀ i, wt l i = sub (wt L i) {pos i}ᶜ (n + 1)) (w2 : ∀ i, wt l₁ i = sub (wt L i) {pos i} 1)
    (hs : centralSignProduct W μ (n + 1) 1 * ∏ i, (-1 : ℂ) ^ (pos i : ℕ) = 1) (i₀ : AutomorphicRepresentationsGL.CP E)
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
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSm, hTw, -⟩ := id h
  have wZ : ∀ i, sub (wt L i) ({pos i} : Finset (Fin (n + 1 + 1))) (0 + 1) = wt l₁ i := fun i => (w2 i).symm
  have wC : ∀ i, sub (wt L i) ({pos i} : Finset (Fin (n + 1 + 1)))ᶜ (n + 1) = wt l i := fun i => (w1 i).symm
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · have e : n + 1 + 1 = 0 + 1 + (n + 1) := by omega
    obtain ⟨T, o, r, m₀, q⟩ := T_pos' (lam := lam) h hK hU hD hm hR hUn e (isLargeCMField_of_le (by omega) hB) (isLargeCMField_of_le (by omega) hB) hB.1 hL C₁ Sp₁ C Sp hRS hu huW
      (fun w a b => (sph w a b).symm) su.symm (fun w _ _ => by rw [hlam]; unfold twistedParameterSum; exact add_comm _ _) (S₀ := fun i => {pos i}) (by simp) wZ wC
      (by
        have : centralSignProduct W μ (0 + 1) (n + 1) = centralSignProduct W μ (n + 1) 1 := by unfold centralSignProduct; simp
        rw [this, ← hs]; simp [sgS])
      (fun Sf lA lB A B hc' x y z => by
        rcases hc_two' hTw hSm hm w1 w2 i₀ C C₁ hlam e (by omega) (by omega) Sf hc' x y z with ⟨c, -⟩ | ⟨-, -, a1, a2, a3⟩
        · omega
        · exact ⟨a1, a2, a3⟩) hf (hZ _ _ e (by omega) (by omega))
    exact ⟨T, o, r, m₀, fun m hm' τs Fm => ⟨fun _ => q m hm' τs Fm, fun c => absurd rfl c.1⟩⟩
  · by_cases hn : i = n
    · subst hn
      have e : i + 1 + 1 = i + 1 + (0 + 1) := rfl
      obtain ⟨T, o, r, m₀, q⟩ := T_pos' (lam := lam) h hK hU hD hm hR hUn e (isLargeCMField_of_le (by omega) hB) (isLargeCMField_of_le (by omega) hB) hB.1 hL C Sp C₁ Sp₁ hRS hu huW
        sph su (fun w _ _ => hlam w) (S₀ := fun i => {pos i}ᶜ) (fun j => cc (pos j)) wC (fun i' => by rw [compl_compl]; exact wZ i')
        (by
          simp only [sign_compl_singleton]
          push_cast
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm (i + 1), pow_mul, neg_d W hm, one_pow, one_mul]
          exact hs)
        (fun Sf lA lB A B hc' x y z => by
          rcases hc_two' hTw hSm hm w1 w2 i₀ C C₁ hlam e (by omega) (by omega) Sf hc' x y z with ⟨-, -, a1, a2, a3⟩ | ⟨c, -⟩
          · exact ⟨a1, a2, a3⟩
          · omega) hf (hZ _ _ e (by omega) (by omega))
      exact ⟨T, o, r, m₀, fun m hm' τs Fm => ⟨fun _ => q m hm' τs Fm, fun c => absurd rfl c.2⟩⟩
    · have e : n + 1 + 1 = i + 1 + (n - i + 1) := by omega
      obtain ⟨T, o, r, q⟩ := T_zero (S := S) (u := u) (lam := lam) h hK hm hR hUn e (isLargeCMField_of_le (by omega) hB) (isLargeCMField_of_le (by omega) hB) hB.1 hL hRS hu huW
        (fun Sf lA lB A B hc' x y z => by
          rcases hc_two' hTw hSm hm w1 w2 i₀ C C₁ hlam e (by omega) (by omega) Sf hc' x y z with ⟨c, -⟩ | ⟨c, -⟩ <;> omega)
      refine ⟨T, o, r, 0, fun m _ τs Fm => ⟨fun c => by omega, fun _ k => q _ ⟨by rw [Fm.fu]; exact (hf k).1, fun w a b => Fm.fo k w a b⟩⟩⟩
end Crystallinity.EvenRankSigns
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
namespace Crystallinity.EvenRankSigns
open UnitaryTraceFormula UnitaryTraceFormula.EvenRankSpectralSide
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {W : UnitaryTraceComparison.Half E} {μ : AutomorphicRepresentationsGL.Hecke E} {R : Finset (Pl E)}
def cq (n a : ℕ) : ℂ := ((n : ℂ) + 2 - 2 * a) ^ 2
theorem core2 (h : SpectralInputs) (hK : Key) (hU : Up) (hD : Down) {n : ℕ} (n0 : n ≠ 0)
    (hB : IsLargeCMField E (n + 1 + 1)) {l : AlgebraicWeight₂ (A0 E n)} {l₁ : AlgebraicWeight₂ (A0 E 0)} {L : AlgebraicWeight₂ (A0 E (n + 1))} (D : DefiniteUnitaryForms₂ L)
    {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
    {A' : Arc (E := E) 𝔅 (n + 1 + 1)} (q' : HermitianMatrixFrame A') (hE' : Emb A') (L' : AlgebraicWeight₂ A') (hL' : wt L' = wt L) {M'} (hM' : TrU M' L')
    (hp : ∀ a ≤ n + 1 + 1, ∏ i, (cS (n + 1 + 1) a (A'.p i) : ℂ) = cq n a)
    {pos : AutomorphicRepresentationsGL.CP E → Fin (n + 1 + 1)} (w1 : ∀ i, wt l i = sub (wt L i) {pos i}ᶜ (n + 1)) (w2 : ∀ i, wt l₁ i = sub (wt L i) {pos i} 1)
    (hs : centralSignProduct W μ (n + 1) 1 * ∏ i, (-1 : ℂ) ^ (pos i : ℕ) = 1)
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
  obtain ⟨ι, c, Y, σ, g⟩ := hG h0 hl0 hLo E (n + 1 + 1) (StandardMatrixAlgebra E (n + 1 + 1)) (A0 E (n + 1)) D.q (Nat.succ_pos _) D.M D.tr.1 W
  obtain ⟨ι', c', Y', σ', g'⟩ := hG h0 hl0 hLo E (n + 1 + 1) 𝔅 A' q' (Nat.succ_pos _) M' hM'.1 W
  obtain ⟨i₀⟩ : Nonempty (AutomorphicRepresentationsGL.CP E) := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨f, f1, f2, f3⟩ := (hIn hO hLo E (n + 1 + 1) (Nat.succ_pos _)).2 u
  have hf : ∀ k, SupportedOnRegularSemisimple (f k) ∧ BiInv (PrincipalCongruenceSubgroup₆ u _ 1) (f k) := fun k => ⟨(f1 k).2.1, (f1 k).2.2⟩
  have TT : ∀ i : Fin (n + 1), _ := fun i => ex_T' h hK hU hD hm hR n0 hB w1 w2 hs i₀ C Sp C₁ Sp₁ hlam hRS hu huW sph su hf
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
  have hv' : ∀ τ, (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → G'.val W τ =
      ∑ a ∈ Finset.range (n + 1 + 1 + 1), cq n a * EndoscopicKappaSum W a (wt L) τ := fun τ hτ => by
    rw [hG'd, val_gen h0 hCn hUn (Nat.succ_pos _) hE' q' L' M' hM' g' τ hτ, hL']
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hp a (by have := Finset.mem_range.1 ha; omega)]
  let z : Bool ⊕ Fin (n + 1) → ℂ := Sum.elim (fun b => cond b (cq n 0) (-1))
    (fun i => -(cq n 0 - cq n (i.1 + 1)))
  let Yf : Bool ⊕ Fin (n + 1) → SpectralExpansionFamily E (n + 1 + 1) := Sum.elim (fun b => cond b G G') T
  have hYo : ∀ j, (Yf j).Ok W R := by
    rintro (b | i)
    · cases b
      · exact Go'
      · exact Go
    · exact To i
  obtain ⟨so, sv⟩ := (hSe hO hl0 E (n + 1 + 1) W R).2 _ z Yf hYo
  have ex : ∀ F : SpectralExpansionFamily E (n + 1 + 1) → ℂ, ∑ j, z j * F (Yf j) = cq n 0 * F G - F G' -
      ∑ i : Fin (n + 1), (cq n 0 - cq n (i.1 + 1)) * F (T i) := fun F => by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, z, Yf, cond_true, cond_false, neg_mul, Finset.sum_neg_distrib, one_mul]
    ring
  have hval : ∀ τ, (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → (SpectralExpansionFamily.sum z Yf).val W τ = 0 := fun τ hτ => by
    rw [(sv τ).1, ex (fun X => X.val W τ)]
    have e : ∀ i : Fin (n + 1), (T i).val W τ = EndoscopicKappaSum W (i.1 + 1) (wt L) τ := fun i => (Tr i τ hτ).symm
    simp only [e]
    rw [hv τ hτ, hv' τ hτ, Fin.sum_univ_eq_sum_range (fun i => (cq n 0 - cq n (i + 1)) * EndoscopicKappaSum W (i + 1) (wt L) τ)]
    exact sum_id (fun a => EndoscopicKappaSum W a (wt L) τ) (fun a => cq n a) _ n rfl (by unfold cq; push_cast; ring)
  have hpart : ∀ k, (SpectralExpansionFamily.sum z Yf).part W S lam (τs k) = 0 := fun k =>
    ((hSe hO hl0 E (n + 1 + 1) W R).1 _ S (τs k) so hRS (fun w a b => Fm.fo k w a b)).2.2
      (fun τ' e1 e2 => hval τ' ⟨u, huW, by rw [e1 u hu, Fm.fu]; exact (f1 k).2.1⟩) lam
  have hp2 : ∀ k, cq n 0 * G.part W S lam (τs k) - G'.part W S lam (τs k) -
      ∑ i : Fin (n + 1), (cq n 0 - cq n (i.1 + 1)) * (T i).part W S lam (τs k) = 0 := fun k => by
    rw [← ex (fun X => X.part W S lam (τs k)), ← (sv (τs k)).2 S lam]
    exact hpart k
  have hco : ∀ i : Fin (n + 1), (i.1 = 0 ∨ i.1 = n) → cq n 0 - cq n (i.1 + 1) = ((4 * (n : ℝ) + 4 : ℝ) : ℂ) := by
    rintro i (e | e)
    · rw [e]; unfold cq; push_cast; ring
    · rw [e]; unfold cq; push_cast; ring
  have hps : ∀ i : Fin (n + 1), (i.1 = 0 ∨ i.1 = n) → PS fun k => (cq n 0 - cq n (i.1 + 1)) * (T i).part W S lam (τs k) := fun i hi => by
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
  obtain ⟨i, hi⟩ : ∃ i, G.In W S lam i := by
    by_contra hno
    have G0 : ∀ k, G.part W S lam (τs k) = 0 := fun k => by
      by_contra c
      exact hno (part_ne c)
    have p0 := hps ⟨0, by omega⟩ (Or.inl rfl)
    have pr : PP fun k => ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (n + 1)),
        (cq n 0 - cq n (i.1 + 1)) * (T i).part W S lam (τs k) := by
      refine PP.sum _ _ fun i _ => ?_
      by_cases hc : i.1 = 0 ∨ i.1 = n
      · exact (hps i hc).pp
      · have e : (fun k => (cq n 0 - cq n (i.1 + 1)) * (T i).part W S lam (τs k)) = fun _ => 0 :=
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
end Crystallinity.EvenRankSigns
namespace Crystallinity
open UnitaryTraceFormula UnitaryTraceFormula.EvenRankSpectralSide Crystallinity.EvenRankSigns
theorem eVG : EvenRankReductionOfGroup := by
  intro hFr hGp h hK hU hD hLc n hn
  unfold ConjugatePlaceComponent ForallCMAlgebraFrames at hLc
  obtain ⟨k₀, hk1, hk⟩ := hGp (n + 1)
  refine ⟨k₀, hk1, ?_⟩
  intro E _ _ hB h3 l l₁ L D i₀ i₁ pos W hi01 ap0 ap1 w1 w2 P P₁ C Sp C₁ Sp₁ μ R hm hR hs u hcu hu1 hu2 su su₁
  obtain ⟨𝔅, _, _, _, _, _, A', q', hE', j₀, j₁, f0, f1, p0, p1, hsg⟩ := hFr E hB.1.1 (n + 1) i₀ i₁ hi01
  have hj : j₀ ≠ j₁ := by
    rintro rfl
    have e := congrArg InfinitePlace.mk (f0.symm.trans f1)
    simp only [AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding] at e
    exact hi01 (Subtype.ext e)
  have hj3 : ∃ j, j ≠ j₀ ∧ j ≠ j₁ := by
    have c1 : Fintype.card (AutomorphicRepresentationsGL.CP E) ≤ Fintype.card A'.I := by
      rw [Fintype.card_of_bijective A'.bij]
      exact Fintype.card_le_of_injective _ Subtype.val_injective
    by_contra c
    have : (Finset.univ : Finset A'.I) ⊆ {j₀, j₁} := fun j _ => by
      by_contra d
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at d
      exact c ⟨j, d⟩
    have := (Finset.card_le_card this).trans Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  obtain ⟨L', hL'⟩ := h.2.2.2.2.2.2.2.2.2.2.1.2 E 𝔅 (n + 1 + 1) A' (Nat.succ_pos _) (wt L) (fun i => L.anti _)
  obtain ⟨M', hM'⟩ := hk E (n + 1 + 1) 𝔅 A' q' (Nat.succ_pos _) rfl hE' i₀ i₁ j₀ j₁ hj f0 f1 p0 p1 hj3 hsg L'
    (by rw [hL']; exact ap0) (by rw [hL']; exact ap1)
  have hp : ∀ a ≤ n + 1 + 1, ∏ i, (cS (n + 1 + 1) a (A'.p i) : ℂ) = cq n a := fun a ha => by
    rw [Fintype.prod_eq_mul j₀ j₁ hj fun j c => by
      rw [show A'.p j = n + 1 + 1 by simp [Arc.p, hsg j c.1 c.2], cS_top]; simp]
    rw [p0, p1, cS_succ_eq_add_one_sub_two_mul _ _ ha]
    unfold cq; push_cast; ring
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
    obtain ⟨Y, y1, y2, y3⟩ := core2 (W := W) (S := insert u' (R ∪ hfin.toFinset)) (u := u')
      (lam := fun w => twistedParameterSum μ (n + 1) (0 + 1) w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)))
      h hK hU hD hn.ne' hB D q' hE' L' hL' hM' hp w1 w2 hs C Sp C₁ Sp₁ hm hR (fun _ => rfl)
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
end Crystallinity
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
namespace Crystallinity.EvenRankHermitianForm
open UnitaryTraceFormula UnitaryTraceFormula.EvenRankSpectralSide
open HermitianFormFrame in
theorem frm (E : Type) [Field E] [NumberField E] [IsCMField E] (hU : UnitaryLift.Unr E) (hcard : 2 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E))
    (b : ℕ) (hb : Even b) (i₀ : AutomorphicRepresentationsGL.CP E) :
    ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : Algebra E 𝔅) (_ : StarRing 𝔅) (_ : StarModule E 𝔅) (_ : FiniteDimensional E 𝔅)
    (A : Arc (E := E) 𝔅 (b + 1)) (q : HermitianMatrixFrame A), Emb A ∧ ∃ i, A.φ i = AutomorphicRepresentationsGL.coE i₀ ∧ A.p i = 1 ∧ (∃ j, j ≠ i) ∧
      ∀ j ≠ i, ∀ p, A.sg j p = 1 := by
  obtain ⟨i₁, h01⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card (AutomorphicRepresentationsGL.CP E) by omega) i₀
  obtain ⟨c, hc, c0, ρ, hρ, hn, hp⟩ := ex_c i₀
  obtain ⟨m, rfl⟩ := hb
  obtain ⟨e⟩ : Nonempty (Fin (m + m + 1) ≃ Unit ⊕ Fin 2 × Fin m) := ⟨Fintype.equivOfCardEq (by simp; omega)⟩
  let d : DiagonalHermitianEntries E (m + m) := ⟨fun j => Sum.elim (fun _ => 1) (fun _ => c) (e j), fun j => by
    beta_reduce; generalize e j = z; cases z <;> simp [hc], fun j => by
    beta_reduce; generalize e j = z; cases z <;> simp [c0]⟩
  have ρ0 : ∀ i, 0 < |ρ i| := fun i => abs_pos.2 (by
    by_cases h : i = i₀
    · rw [h]; exact hn.ne
    · exact (hp i h).ne')
  let r : AutomorphicRepresentationsGL.CP E → Fin (m + m + 1) → ℝ := fun i j => Sum.elim (fun _ => 1) (fun _ => √|ρ i|) (e j)
  have hr : ∀ i j, 0 < r i j := fun i j => by
    simp only [r]
    generalize e j = z; cases z
    · simp
    · simpa using ρ0 i
  let s : AutomorphicRepresentationsGL.CP E → Fin (m + m + 1) → ℤˣ := fun i j => if i = i₀ ∧ (e j).isRight then -1 else 1
  have hs : ∀ i j, AutomorphicRepresentationsGL.coE i (d.1 j) = ((s i j : ℤ) : ℂ) * (r i j : ℂ) ^ 2 := fun i j => by
    simp only [d, r, s]
    generalize e j = z
    cases z with
    | inl u => simp
    | inr u =>
      simp only [Sum.elim_inr, Sum.isRight_inr, and_true, hρ]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _)]
      by_cases h : i = i₀
      · subst h
        simp [abs_of_neg hn]
      · simp [h, abs_of_pos (hp i h)]
  obtain ⟨X, hX⟩ := ex_X hU e d c hc fun _ => rfl
  refine ⟨TwistedInvolutionMatrixAlgebra d, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, arc r hr s hs,
    mf r hr s hs X hX, fun i => (congrArg InfinitePlace.embedding (InfinitePlace.mk_embedding (Subtype.val (p := _) i))).symm,
    i₀, rfl, ?_, ⟨i₁, h01⟩, fun i hi p => ?_⟩
  · show (Finset.univ.filter fun a => s i₀ a = 1).card = 1
    rw [Finset.card_eq_one]
    refine ⟨e.symm (Sum.inl ()), Finset.ext fun a => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, s]
    rw [Equiv.eq_symm_apply]
    generalize e a = z
    cases z with
    | inl u => simp
    | inr u => simp [Units.ext_iff]
  · show s i p = 1
    simp only [s]
    rw [if_neg fun h => hi h.1]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {W : UnitaryTraceComparison.Half E} {μ : AutomorphicRepresentationsGL.Hecke E} {R : Finset (Pl E)}
theorem core1 (h : SpectralInputs) (hK : Key) (hU : Up) (hD : Down) {k₀ n : ℕ} (hev : Even (n + 1))
    (hk : OnePlaceSignatureProperty k₀ (n + 1))
    (hB : IsLargeCMField E (n + 1 + 1)) {l : AlgebraicWeight₂ (A0 E n)} {l₁ : AlgebraicWeight₂ (A0 E 0)} {L : AlgebraicWeight₂ (A0 E (n + 1))} (D : DefiniteUnitaryForms₂ L) (j₀ : AutomorphicRepresentationsGL.CP E)
    (hAP : ∃ (c : ℤ) (k : ℕ), k₀ ≤ k ∧ ∀ j : Fin (n + 1 + 1), wt L j₀ j = c - ((k : ℤ) - 1) * j)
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
  obtain ⟨𝔅, _, _, _, _, _, A', q', hE', i₁, hφ, hp1, hne, hsg⟩ := frm E hUn hcard (n + 1) hev j₀
  obtain ⟨L', hL'⟩ := hF.2 E 𝔅 (n + 1 + 1) A' (Nat.succ_pos _) (wt L) (fun i => L.anti _)
  obtain ⟨M', hM'⟩ := hk E (n + 1 + 1) 𝔅 A' q' (Nat.succ_pos _) rfl i₁ hp1 hne hsg L' (by rw [hφ]; rw [← hL'] at hAP; exact hAP)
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
end Crystallinity.EvenRankHermitianForm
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
namespace Crystallinity
open UnitaryTraceFormula UnitaryTraceFormula.EvenRankSpectralSide Crystallinity.EvenRankHermitianForm
theorem eV1 : EvenRankOnePlaceProgressionReduction := by
  intro h hK hU hD hLc n hev
  unfold ConjugatePlaceComponent ForallCMAlgebraFrames at hLc
  obtain ⟨k₀, hk1, hk⟩ := gP1 h.1 (n + 1) hev
  refine ⟨k₀, hk1, ?_⟩
  intro E _ _ hB l l₁ L D j₀ hAP w1 w2 P P₁ C Sp C₁ Sp₁ μ R hm hR u hcu hu1 hu2 su su₁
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
    obtain ⟨Y, y1, y2, y3⟩ := core1 (W := W) (S := insert u' (R ∪ hfin.toFinset)) (u := u')
      (lam := fun w => twistedParameterSum μ (n + 1) (0 + 1) w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)))
      h hK hU hD hev hk hB D j₀ hAP w1 w2 C Sp C₁ Sp₁ hm hR (fun _ => rfl)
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
end Crystallinity
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp coE CP Hecke chC rhoB)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.CrystallineWeightTwist
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem complexComponent_eq_of_weight {χ : Hecke k} {b : (k →+* ℂ) → Fin 1 → ℤ} (h : χ.cusp.Wt b) (i : CP k)
    (hb : b (ComplexEmbedding.conjugate (coE i)) 0 = -b (coE i) 0) (y : ℂˣ) :
    (χ.co i y : ℂ) = chC (-2 * b (coE i) 0) 0 y := by
  have e := LocalCoefficients.Gal.wt_co h i y
  have e' : (χ.co i y : ℂ) = (y : ℂ) ^ (-b (coE i) 0) * (starRingEnd ℂ) (y : ℂ) ^ (b (coE i) 0) := by
    rw [e]
    show _ * _ ^ (-b (ComplexEmbedding.conjugate (coE i)) 0) = _
    rw [hb, neg_neg]
    rfl
  have y0 : (y : ℂ) ≠ 0 := y.ne_zero
  have r0 : (‖(y : ℂ)‖ : ℂ) ≠ 0 := by simp [y0]
  have c : (starRingEnd ℂ) (y : ℂ) = (‖(y : ℂ)‖ : ℂ) ^ 2 / y := by
    rw [eq_div_iff y0, ← Complex.mul_conj' (y : ℂ), mul_comm]
  rw [e', c]
  simp only [chC, mul_zero, Complex.cpow_zero, mul_one]
  generalize b (coE i) 0 = t
  generalize (‖(y : ℂ)‖ : ℂ) = r at r0
  generalize (y : ℂ) = z at y0
  rw [show -2 * t = -t + -t by ring, zpow_add₀ (div_ne_zero y0 r0), div_zpow, div_zpow, ← zpow_natCast r 2, ← zpow_mul, zpow_neg, zpow_neg,
    show ((2 : ℕ) : ℤ) * t = t + t by push_cast; ring, zpow_add₀ r0]
  have := zpow_ne_zero t y0
  have := zpow_ne_zero t r0
  field_simp

theorem infinitesimalChar_twist (π : Cusp k (Fin N)) (χ : Hecke k) (c : ℤ) (i : CP k) (h : ∀ y : ℂˣ, (χ.co i y : ℂ) = chC c 0 y) :
    (π.tw χ).inf (coE i) = (π.inf (coE i)).map (· + (c : ℂ) / 2) ∧
    (π.tw χ).inf (ComplexEmbedding.conjugate (coE i)) = (π.inf (ComplexEmbedding.conjugate (coE i))).map (· - (c : ℂ) / 2) := by
  show (π.tw χ).inf i.1.embedding = (π.inf i.1.embedding).map _ ∧
    (π.tw χ).inf (ComplexEmbedding.conjugate i.1.embedding) = (π.inf (ComplexEmbedding.conjugate i.1.embedding)).map _
  rw [RankinSelbergTheory.UnitaryExponents.inf_emb, RankinSelbergTheory.UnitaryExponents.inf_emb, RankinSelbergTheory.UnitaryExponents.inf_conj, RankinSelbergTheory.UnitaryExponents.inf_conj, ArchimedeanWhittakerTheory.TemperednessPoleOrders.complexParameter_twist π χ i c 0 h]
  simp only [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.antiholomorphicExponents, Multiset.map_map, Function.comp]
  constructor <;> refine Multiset.map_congr rfl fun a _ => ?_ <;> push_cast <;> ring

theorem wt_tw {π : Cusp k (Fin N)} {χ : Hecke k} {a : (k →+* ℂ) → Fin N → ℤ} {b : (k →+* ℂ) → Fin 1 → ℤ}
    (ha : π.Wt a) (hb : χ.cusp.Wt b) (cj : ∀ τ, b (ComplexEmbedding.conjugate τ) 0 = -b τ 0) :
    (π.tw χ).Wt fun τ j => a τ j + b τ 0 := fun τ => by
  refine ⟨fun x y h => by have := (ha τ).1 h; simp only; omega, ?_⟩
  obtain ⟨i, rfl | rfl⟩ := TwistInfinitesimalCharacter.emb_cases' τ
  · rw [(infinitesimalChar_twist π χ _ i (complexComponent_eq_of_weight hb i (cj _))).1, (ha _).2, Multiset.map_map]
    refine Multiset.map_congr rfl fun j _ => ?_
    simp only [Function.comp]
    push_cast; ring
  · rw [(infinitesimalChar_twist π χ _ i (complexComponent_eq_of_weight hb i (cj _))).2, (ha _).2, Multiset.map_map]
    refine Multiset.map_congr rfl fun j _ => ?_
    simp only [Function.comp, cj]
    push_cast; ring

def ch (P₁ : Cusp k (Fin 1)) : Hecke k := CMBaseChange.om (AutomorphicTensorProduct.cf P₁ Nat.one_pos)
theorem eq_cusp_char (P₁ : Cusp k (Fin 1)) : P₁ = (ch P₁).cusp :=
  Subtype.ext (AutomorphicTensorProduct.cf P₁ Nat.one_pos).f.exists_cc.choose_spec.isChar

theorem tw_sph {P : Cusp k (Fin N)} (hN : 0 < N) (uP : P.Unitary) (P₁ : Cusp k (Fin 1)) {v : Pl k} (sP : (P.loc v).Sph)
    (s1 : (P₁.loc v).Sph) : ((P.tw (ch P₁)).loc v).Sph ∧
      AutomorphicTensorProduct.sat ((P.tw (ch P₁)).loc v) = (AutomorphicTensorProduct.sat (P.loc v)).map (· * ((ch P₁).loc v (SymplecticTransfer.unif v) : ℂ)) := by
  have hb : AutomorphicTensorProduct.sat (P₁.loc v) = {(((ch P₁).loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)} := by
    have e := eq_cusp_char P₁
    have := AttachedGaloisRepresentation.satake_character_eq_singleton (χ := ch P₁) (v := v) (e ▸ s1)
    rwa [← e] at this
  exact TotallyRealFunctoriality.SymmetricPowerRankTwo.tw_sat CyclicBaseChange.Top.inn (P := AutomorphicTensorProduct.cf P hN) (Q := AutomorphicTensorProduct.cf P₁ Nat.one_pos) uP sP s1 hb

theorem coh_tw (smos : StrongMultiplicityOneSplit) {P : Cusp k (Fin N)} (hN : 0 < N) {P₁ : Cusp k (Fin 1)} {a : (k →+* ℂ) → Fin N → ℤ}
    {b : (k →+* ℂ) → Fin 1 → ℤ} (ca : Coh a P) (cb : Coh b P₁) :
    Coh (fun τ j => a τ j + b τ 0) (P.tw (ch P₁)) := by
  have I := CyclicBaseChange.Top.inn
  have e1 := eq_cusp_char P₁
  have cjb : ∀ τ, b (ComplexEmbedding.conjugate τ) 0 = -b τ 0 := fun τ => by
    simpa using UnitarySimilitudeShimura.HeckePolynomialTransfer.weight_conjugate_eq_neg_rev cb.2.1 cb.2.2 τ 0
  have wb : (ch P₁).cusp.Wt b := e1 ▸ cb.2.2
  have W := wt_tw ca.2.2 wb cjb
  obtain ⟨v⟩ : Nonempty (Pl k) := inferInstance
  have uh : BaseChangeAndInduction.UH (ch P₁) := (Hecke.unitary_iff (ch P₁)).1 (e1 ▸ cb.1)
  have hPu : (P.tw (ch P₁)).Unitary := ((I.glob k N P v hN).2.2.2.2.2.2.2.1 (ch P₁)).2 uh ca.1
  refine ⟨hPu, ?_, W⟩
  have e := smos k {AutomorphicTensorProduct.cf ((P.tw (ch P₁)).cj (IsCMField.complexConj k).toRingEquiv) hN} {AutomorphicTensorProduct.cf (P.tw (ch P₁)).dual hN} ?_ ?_
  · exact TwistInfinitesimalCharacter.cuspidal_eq_of_cf_eq (Multiset.singleton_inj.1 e)
  · intro π mπ
    rw [Multiset.mem_singleton.1 mπ]
    obtain ⟨φ⟩ : Nonempty (k →+* ℂ) := inferInstance
    refine ⟨AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary hPu _, φ, fun x hx y hy => ?_⟩
    have e : CyclicBaseChange.exI φ (AutomorphicTensorProduct.cf ((P.tw (ch P₁)).cj (IsCMField.complexConj k).toRingEquiv) hN) =
        ((P.tw (ch P₁)).inf (ComplexEmbedding.conjugate φ)).map (·.re) := congrArg _ (TwistInfinitesimalCharacter.infinitesimalCharacter_complexConj _ φ)
    rw [e, (W _).2] at hx hy
    obtain ⟨x', mx, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨y', my, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 mx
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 my
    refine ⟨-(a (ComplexEmbedding.conjugate φ) i + b (ComplexEmbedding.conjugate φ) 0) +
      (a (ComplexEmbedding.conjugate φ) j + b (ComplexEmbedding.conjugate φ) 0) + (i : ℤ) - j, ?_⟩
    simp [AutomorphicRepresentationsGL.rhoB]
    ring
  · have inj : Function.Injective (cP : Pl k → Pl k) := Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆
    have gs := BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf P hN)
    have g1 := BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf P₁ Nat.one_pos)
    have gP := BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf (P.tw (ch P₁)) hN)
    have sP := TwistInfinitesimalCharacter.sat_Pi I hN P (ch P₁)
    filter_upwards [gs, g1, gP, inj.tendsto_cofinite.eventually gP, sP, inj.tendsto_cofinite.eventually sP] with w s1 t1 s2 s3 a1 a2 ne
    obtain ⟨-, b'⟩ := BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below I.glob I.exp (P.tw (ch P₁)) hN hPu (IsCMField.complexConj k).toRingEquiv (cP w) s3
    have eb : AutomorphicTensorProduct.below (IsCMField.complexConj k).toRingEquiv.toRingHom (cP w) = w :=
      (UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply (cP w)).trans (UnitaryLift.conjPlace_conjPlace₆ w)
    rw [eb] at b'
    have d := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp (P.tw (ch P₁)) hN hPu w s2).2
    have mc : (((ch P₁).loc (cP w) (SymplecticTransfer.unif (cP w)) : ℂˣ) : ℂ) = (((ch P₁).loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ)⁻¹ := by
      have t1' : ((ch P₁).cusp.loc w).Sph := e1 ▸ t1
      obtain ⟨c1, c2⟩ := TwistInfinitesimalCharacter.conj_sat I Nat.one_pos (e1 ▸ cb.1) (e1 ▸ cb.2.1) w t1'
      rw [AttachedGaloisRepresentation.satake_character_eq_singleton c1, AttachedGaloisRepresentation.satake_character_eq_singleton t1', Multiset.map_singleton] at c2
      exact Multiset.singleton_inj.1 c2
    show (Multiset.bind _ _) = (Multiset.bind _ _)
    rw [Multiset.singleton_bind, Multiset.singleton_bind]
    show AutomorphicTensorProduct.sat (((P.tw (ch P₁)).cj (IsCMField.complexConj k).toRingEquiv).loc w) = AutomorphicTensorProduct.sat ((P.tw (ch P₁)).dual.loc w)
    rw [b', d, a1, a2, (TwistInfinitesimalCharacter.conj_sat I hN ca.1 ca.2.1 w s1).2, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun t _ => ?_
    simp only [Function.comp, mc, mul_inv, inv_inv]
end Crystallinity.CrystallineWeightTwist
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp coE CP Hecke chC rhoB)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.CrystallineWeightTwist
open Crystallinity.WeightCharacterTwist
open PadicHodge (localPullbackRep)
variable {k : Fld} [NumberField k] [IsCMField k] {N p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ}

theorem gen_tw (r : Rep N (Ol p)) (c : G → (Ol p)ˣ) (g : G) :
    (AutomorphyLiftingStatement.gen (TensorProductLifting.tw r c) g).val = ((c g : Ol p) : Ql p) • (AutomorphyLiftingStatement.gen r g).val := by
  ext x y
  simp [AutomorphyLiftingStatement.gen, TwistedDualForm.tw_val]

theorem hp_pol (w : Pl k) (s : Multiset ℂ) :
    NormalizedHeckePolynomial N w s = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (s.map ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * ·)) := by
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map]
  rfl

theorem frob_tw {r : Rep N (Ol p)} {c : G → (Ol p)ˣ} {P : Ideal Zb} {w : Pl k} {s : Multiset ℂ} {z : ℂ}
    (F : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P r (NormalizedHeckePolynomial N w s)) (Fc : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P (r1 c) (X - C z)) :
    UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P (TensorProductLifting.tw r c) (NormalizedHeckePolynomial N w (s.map (· * z))) := by
  refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
  · have b := congrArg (fun X => X.val 0 0) (Fc.1 g hg)
    have b0 : (c g : Ol p) = 1 := by simpa [WeilDeligneTheory.r1, TensorProductLifting.diagonalCharacters_val₂] using b
    refine Units.ext ?_
    rw [TwistedDualForm.tw_val, F.1 g hg, b0, one_smul]
  · have e := F.2 φ hφ
    have t : ι ((c φ⁻¹ : Ol p) : Ql p) = z := by
      have := AttachedGaloisRepresentation.tr1 Fc hφ
      rwa [Matrix.trace_fin_one, LocalCoefficients.Gal.gen_r1] at this
    obtain ⟨M, hM⟩ : ∃ M, (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M := ⟨(AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly.roots, by
      have := (IsAlgClosed.splits (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly).eq_prod_roots
      rwa [(Matrix.charpoly_monic _).leadingCoeff, map_one, one_mul] at this⟩
    rw [gen_tw, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_smul₂ hM, UnitarySimilitudeShimura.SemisimpleMatrixFamilies.pol_map, hp_pol]
    rw [hM, UnitarySimilitudeShimura.SemisimpleMatrixFamilies.pol_map, hp_pol] at e
    have e2 : M.map ι.toRingHom = s.map ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * ·) := by
      have := congrArg Polynomial.roots e
      rwa [show (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (M.map ι.toRingHom)).roots = M.map ι.toRingHom from Polynomial.roots_multiset_prod_X_sub_C _,
        show (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (s.map ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * ·))).roots = _ from Polynomial.roots_multiset_prod_X_sub_C _] at this
    congr 1
    have e3 : (M.map (· * ((c φ⁻¹ : Ol p) : Ql p))).map ι.toRingHom = (M.map ι.toRingHom).map (· * z) := by
      simp only [Multiset.map_map, Function.comp]
      refine Multiset.map_congr rfl fun x _ => ?_
      rw [map_mul]
      congr 1
    rw [e3, e2, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp]
    ring

theorem cris_r1_of_isRChar_of_Ur {η : Hecke k} {ν a} (hν : LocalCoefficients.IsRChar ι η a ν) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w)
    (hp : (p : Zb) ∈ v.P) (hu : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (η.loc w)) : PadicHodge.cris 1 p k v.P (r1 ν) := by
  have e : w = (AutomorphicRepresentationsGL.ptk k v.P v.max).v := IsDedekindDomain.HeightOneSpectrum.ext (v.ov.trans (AutomorphicRepresentationsGL.ptk k v.P v.max).ov.symm)
  have hu' : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (η.loc (AutomorphicRepresentationsGL.ptk k v.P v.max).v) := e ▸ hu
  refine ((LocalCoefficients.rChar_at_l hν v.P v.max hp).2.2 fun u hu2 => hu' u ?_).2
  have n1 := SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.E.F.valued_eq_exp_neg_ord₂ u)
  have z := WeilDeligneTheory.E.F.mem_localUnits_iff_ord.1 hu2
  exact n1.trans (by rw [z]; simp)

theorem ex_nu' (ι : Ql p ≃+* ℂ) {μ : Hecke k} (hμ : IsSplittingCharacter μ) : ∃ ν, ∃ a : (k →+* ℂ) → ℤ, LocalCoefficients.IsRChar ι (AttachedGaloisRepresentation.kap μ) a ν ∧ LocalCoefficients.Alg (AttachedGaloisRepresentation.kap μ) a ∧
    (∀ i, a (coE i) = 0) ∧ ∀ i, a (ComplexEmbedding.conjugate (coE i)) = 1 := by
  have h := AttachedGaloisRepresentation.hasInfinityType_kappa hμ
  let a : (k →+* ℂ) → ℤ := AutomorphicRepresentationsGL.embeddingCases (fun _ => 0) (fun i => -(0 : CP k → ℤ) i) (fun i => -(-1 : CP k → ℤ) i)
  have e1 : ∀ w : CP k, a w.1.embedding = -(0 : CP k → ℤ) w := fun w => AutomorphicRepresentationsGL.embeddingCases_complex _ _ _ w
  have e2 : ∀ w : CP k, a (ComplexEmbedding.conjugate w.1.embedding) = -(-1 : CP k → ℤ) w := fun w => AutomorphicRepresentationsGL.embeddingCases_conj _ _ _ w
  have al : LocalCoefficients.Alg (AttachedGaloisRepresentation.kap μ) a := LocalCoefficients.Gal.alg_of_loc (fun w => isEmptyElim w) fun w z => by
    rw [e1, e2, neg_neg, neg_neg]
    exact (h w z)
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar _ a al ι
  exact ⟨ν, a, hν, al, fun i => (e1 i).trans (by simp), fun i => (e2 i).trans (by simp)⟩

theorem alg_pow {χ : Hecke k} {a : (k →+* ℂ) → ℤ} (h : LocalCoefficients.Alg χ a) (m : ℤ) : LocalCoefficients.Alg (χ.pow m) fun τ => m * a τ :=
  fun x x2 hx => by
    show χ.χ x ^ m = _
    rw [h x x2 hx, ← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [← zpow_mul]
    congr 1
    ring

theorem rc_pow {χ : Hecke k} {ν : G → Ql p} (h : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι χ ν) (m : ℕ) : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι (χ.pow (m : ℤ)) fun g => ν g ^ m :=
  ⟨⟨fun x hx y hy => by simp only [h.1.1 x hx y hy, mul_pow], by simp [h.1.2.1], h.1.2.2.pow m⟩,
    fun P hP hl w => by
      rw [map_pow, h.2 P hP hl]
      refine Eq.trans ?_ (congrArg Units.val (LocalCoefficients.Lift.pow_loc χ (m : ℤ) _ _)).symm
      simp⟩

theorem crystalline_of_twist {M : ℕ} {P : Ideal Zb} {r r' : Rep N (Ol p)} {κ : G → (Ol p)ˣ} {c : (Qb →+* Ql p) → ℤ} (hr : IsRep (Gal k) r)
    (cκ : PadicHodge.cris 1 p k P (r1 κ)) (dκ : PadicHodge.deRhamWithHodgeTateWeights 1 p k P (r1 κ) fun j => {c j}) (tw : IsTw (Gal k) κ r r')
    (b : TameTaylorWilesSystems.Box N M k P r') : PadicHodge.cris N p k P r ∧ ∀ M', PadicHodge.deRhamWithHodgeTateWeights N p k P r M' → ∀ j, PadicHodge.Ind j P → ∀ h ∈ M' j,
      0 ≤ h + c j ∧ h + c j ≤ M := by
  have hL := PadicHodge.local_admissibility_laws p
  have hX := PadicHodge.trans p
  have locr : PadicHodge.Loc p k P r := UnitarySimilitudeShimura.Cr.loc_of b.1.1 hr
  have cνi := WeilDeligneTheory.A.cris_inv hX hL cκ
  refine ⟨⟨locr, fun j hj => tw_crys hL (ρ := localPullbackRep j r') (q := localPullbackRep j (WeilDeligneTheory.r1 fun g => (κ g)⁻¹))
      (fun g hg => pull_tw (by
        rw [tw _ (UnitarySimilitudeShimura.Cr.gal_of hg), smul_smul, Units.inv_mul, one_smul])) (cwB b hj).1 (cνi.2 j hj)⟩, fun M' hM j hj h hh => ?_⟩
  have Hρ := hL.hodgeTateOfDeRham _ _ _ (hM.2 j hj).1
  have Hq := hL.hodgeTateOfDeRham _ _ _ (dκ.2 j hj).1
  have A := tw_wt hL (fun g hg => pull_tw (tw _ (UnitarySimilitudeShimura.Cr.gal_of hg))) Hρ Hq (cwB b hj) 1 (M' j) (c j) (hM.2 j hj).2 (dκ.2 j hj).2 h hh
  exact A
end Crystallinity.CrystallineWeightTwist
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp coE CP Hecke chC rhoB)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.CrystallineWeightTwist
open PadicHodge (localPullbackRep)
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ}

def bt (t : CP k → ℤ) : (k →+* ℂ) → Fin 1 → ℤ := fun τ _ => AutomorphicRepresentationsGL.embeddingCases (fun _ => 0) t (fun i => -t i) τ
theorem bt_coE_zero (t : CP k → ℤ) (i : CP k) : bt t (coE i) 0 = t i := AutomorphicRepresentationsGL.embeddingCases_complex _ _ _ i
theorem bt_conjugate_coE_zero_eq_neg (t : CP k → ℤ) (i : CP k) : bt t (ComplexEmbedding.conjugate (coE i)) 0 = -t i := AutomorphicRepresentationsGL.embeddingCases_conj _ _ _ i
theorem bt_conjugate_eq_neg (t : CP k → ℤ) (τ : k →+* ℂ) (i : Fin 1) : bt t (ComplexEmbedding.conjugate τ) i = -bt t τ i := by
  show bt t _ 0 = -bt t _ 0
  obtain ⟨j, rfl | rfl⟩ := TwistInfinitesimalCharacter.emb_cases' τ
  · rw [bt_conjugate_coE_zero_eq_neg, bt_coE_zero]
  · rw [show ComplexEmbedding.conjugate (ComplexEmbedding.conjugate (coE j)) = coE j from star_star _, bt_conjugate_coE_zero_eq_neg, bt_coE_zero, neg_neg]

theorem side (I : SpectralInputs) (hMU : CharactersUnramifiedAtPlaces) (hEX : ExistsHeckeCharacter) (hRm : Rmf) (hCI : CrI) {E₀ : Fld} {M n : ℕ} {P : Cusp k (Fin (n + 1))}
    {a : (k →+* ℂ) → Fin (n + 1) → ℤ} {S : Set (Pl k)} {r : Rep (n + 1) (Ol p)} (ev : Even M) (n0 : 0 < n) (nM : n ≤ M)
    (bl : IsLargeBaseField k E₀ (M + 1) p) (coh : Coh a P) (sph : SphIn P) (fS : S.Finite)
    (at' : AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r) (rmf : IsResiduallyMultiplicityFree (Gal k) r) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p)
    (hsph : (P.loc w).Sph) (hsp : UnitarySimilitudeShimura.SplitE E₀ w) (hfree : Free ι w) (t : CP k → ℤ)
    (ht : ∀ i, 0 ≤ a (coE i) (Fin.last n) + t i ∧ a (coE i) 0 + t i + n ≤ M) :
    PadicHodge.cris (n + 1) p k v.P r ∧ ∀ M', PadicHodge.deRhamWithHodgeTateWeights (n + 1) p k v.P r M' → ∀ j, PadicHodge.Ind j v.P → ∀ h ∈ M' j, ∀ i,
      (ι.toRingHom.comp (j.comp (algebraMap k Qb)) = coE i → 0 ≤ h + t i ∧ h + t i ≤ M) ∧
      (ι.toRingHom.comp (j.comp (algebraMap k Qb)) = ComplexEmbedding.conjugate (coE i) →
        0 ≤ h - t i + ((M : ℤ) - n) ∧ h - t i + ((M : ℤ) - n) ≤ M) := by
  have hN : 0 < n + 1 := Nat.succ_pos n
  have gl : BaseChangeAndInduction.Glob := AttachedGaloisRepresentation.i_gl I
  have unr : UnitaryLift.Unr k := bl.2.1.1.1
  obtain ⟨μ, R, hμ, hR, dj⟩ := hMU k unr {w, cP w}
  have wR : w ∉ R := fun h => Finset.disjoint_left.1 dj h (by simp)
  have cR : cP w ∉ R := fun h => Finset.disjoint_left.1 dj h (by simp)
  obtain ⟨ν, aν, hν, alν, a0, a1⟩ := ex_nu' ι hμ
  obtain ⟨P₁, P₂, -, cP₁, -, s1, -, sT⟩ := hEX k unr {w, cP w} (bt t) (bt_conjugate_eq_neg t)
  have e1 := eq_cusp_char P₁
  have wχ : (ch P₁).cusp.Wt (bt t) := e1 ▸ cP₁.2.2
  obtain ⟨θ, hθ⟩ := LocalCoefficients.rChar (ch P₁) _ (LocalCoefficients.alg_of_wt wχ) ι
  have hpv : (p : Zb) ∈ v.P := by
    have : (p : 𝓞 k) ∈ w.asIdeal := hw
    rw [v.ov, Ideal.mem_comap] at this
    simpa using this
  have coh' := coh_tw (AttachedGaloisRepresentation.strongMultiplicityOneSplit_holds I) hN coh cP₁
  have ac := UnitarySimilitudeShimura.HeckePolynomialTransfer.weight_conjugate_eq_neg_rev coh'.2.1 coh'.2.2
  obtain ⟨l, hl⟩ := AttachedGaloisRepresentation.exists_algebraicWeight_of_antitone I (k := k) (n := n) (fun i j => a (coE i) j + bt t (coE i) 0) (fun i => (coh'.2.2 _).1)
  have la : l.a = fun τ j => a τ j + bt t τ 0 := AttachedGaloisRepresentation.a_eq l.cj ac fun i => congrFun hl i
  have coh2 : Coh l.a (P.tw (ch P₁)) := by rw [la]; exact coh'
  have uP := coh.1
  have sph' : SphIn (P.tw (ch P₁)) := fun u hu => (tw_sph hN uP P₁ (sph u hu) (s1 u hu)).1
  let S₁ : Set (Pl k) := S ∪ R ∪ ovP k p ∪ {u | ¬ (P.loc u).Sph} ∪ {u | ¬ (P₁.loc u).Sph}
  have fS₁ : S₁.Finite := (((fS.union R.finite_toSet).union AttachedGaloisRepresentation.finite_placesOver₄).union (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl P hN)).union
    (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl P₁ Nat.one_pos)
  have rθ := CrystallineTwistLimits.rep_tw at'.1 (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => hθ.ch)
  have at₂ : AtS ι E₀ S₁ (fun u => AutomorphicTensorProduct.sat ((P.tw (ch P₁)).loc u)) (TensorProductLifting.tw r θ) := by
    refine ⟨rθ, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.semisimple_of_scalar_multiple (fun g _ => ⟨((θ g : Ol p) : Ql p), fun h => (θ g).ne_zero (Subtype.ext h), gen_tw r θ g⟩) at'.2.1,
      fun u v' hu hs => ?_⟩
    have h1 : (P.loc u).Sph := not_not.1 fun h => hu (.inl (.inr h))
    have h2 : (P₁.loc u).Sph := not_not.1 fun h => hu (.inr h)
    have h3 : (p : Zb) ∉ v'.P := fun c => hu (.inl (.inl (.inr (by
      show (p : 𝓞 k) ∈ u.asIdeal
      rw [v'.ov, Ideal.mem_comap]
      simpa using c))))
    have h4 : u ∉ S := fun h => hu (.inl (.inl (.inl (.inl h))))
    have ur : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((ch P₁).loc u) := (AttachedGaloisRepresentation.sph_iff _ u).1 (e1 ▸ h2)
    show UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P (TensorProductLifting.tw r θ) (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) u (AutomorphicTensorProduct.sat ((P.tw (ch P₁)).loc u)))
    rw [(tw_sph hN uP P₁ h1 h2).2]
    exact frob_tw (at'.2.2 u v' h4 hs) (CMHeckeCharacter.frob_w ι θ hθ.rc v'.max h3 v'.ov ur)
  have rmf' : IsResiduallyMultiplicityFree (Gal k) (TensorProductLifting.tw r θ) :=
    ((hRm p (n + 1) (Gal k) r at'.1.1).2.1 θ (TensorProductLifting.tw r θ) (fun g _ => TwistedDualForm.tw_val _ _ _)).1 rmf
  have atν := TwistedDualForm.attached_char_inv_mul_norm_half (E₀ := E₀) hν (S := S₁) (fun x hx => .inl (.inl (.inr hx))) (fun x hx => .inl (.inl (.inl (.inr hx)))) hR
  have wl : ∀ i j, wt l i j = a (coE i) j + t i := fun i j => by
    have := congrFun (congrFun hl i) j
    rwa [bt_coE_zero] at this
  have s1w : (P₁.loc w).Sph := (sT w (by simp)).1
  have box := hCI k p ι E₀ M n (P.tw (ch P₁)) l S₁ (TensorProductLifting.tw r θ) (TensorProductLifting.tw (TensorProductLifting.tw r θ) (ν ^ (M - n))) μ R ν ev n0 nM bl coh2 sph' fS₁
    at₂ rmf' hμ hR atν (fun g _ => TwistedDualForm.tw_val _ _ _) w v hw wR cR (tw_sph hN uP P₁ hsph s1w).1 hsp hfree (fun i _ => by
      have := ht i
      rw [wl, wl]
      omega)
  have alη := LocalCoefficients.Det.alg_mul (LocalCoefficients.alg_of_wt wχ) (alg_pow alν ((M - n : ℕ) : ℤ))
  obtain ⟨κ, hκ⟩ := LocalCoefficients.rChar _ _ alη ι
  have eκ := LocalCoefficients.Gal.rc_uniq hκ.rc (LocalCoefficients.Lift.rc_mul hθ.rc (rc_pow hν.rc (M - n)))
  have tw : IsTw (Gal k) κ r (TensorProductLifting.tw (TensorProductLifting.tw r θ) (ν ^ (M - n))) := fun g hg => by
    rw [TwistedDualForm.tw_val, TwistedDualForm.tw_val, smul_smul]
    congr 1
    refine Subtype.ext ?_
    simpa [mul_comm] using (eκ g hg).symm
  have urw : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((ch P₁).loc w) := (AttachedGaloisRepresentation.sph_iff _ w).1 (e1 ▸ s1w)
  have urη : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (((ch P₁).mul ((AttachedGaloisRepresentation.kap μ).pow ((M - n : ℕ) : ℤ))).loc w) := fun x hx => by
    rw [LocalCoefficients.Lift.mul_loc, LocalCoefficients.Lift.pow_loc, urw x hx, AttachedGaloisRepresentation.kap_unr (hR w wR) x hx, one_zpow, one_mul]
  have U := crystalline_of_twist (c := fun j => bt t (ι.toRingHom.comp (j.comp (algebraMap k Qb))) 0 +
    ((M - n : ℕ) : ℤ) * aν (ι.toRingHom.comp (j.comp (algebraMap k Qb)))) at'.1 (cris_r1_of_isRChar_of_Ur hκ v hpv urη)
    (LocalCoefficients.rChar_at_l hκ v.P v.max hpv).1 tw box
  refine ⟨U.1, fun M' hM j hj h hh i => ⟨fun e => ?_, fun e => ?_⟩⟩
  · have := U.2 M' hM j hj h hh
    simp only [e, bt_coE_zero, a0, mul_zero, add_zero] at this
    exact this
  · have := U.2 M' hM j hj h hh
    simp only [e, bt_conjugate_coE_zero_eq_neg, a1, mul_one] at this
    rw [Nat.cast_sub nM] at this
    constructor <;> [have := this.1; have := this.2] <;> omega
end Crystallinity.CrystallineWeightTwist
namespace Crystallinity
open CrystallineWeightTwist
open PadicHodge (localPullbackRep)
theorem crystallineOverBaseFieldOf₂ : CrystallineOverBaseFieldOf := by
  intro I hMU hEX hRm hCI k _ _ p _ ι E₀ M n P a S r ev n0 bl coh hb sph fS at' rmf w v hw hsph hsp hfree
  have cj := UnitarySimilitudeShimura.HeckePolynomialTransfer.weight_conjugate_eq_neg_rev coh.2.1 coh.2.2
  have nM : n ≤ M := by
    obtain ⟨τ⟩ : Nonempty (k →+* ℂ) := inferInstance
    have h1 := hb τ
    have h2 := (coh.2.2 τ).1 (Fin.zero_le (Fin.last n))
    omega
  have s1 := side I hMU hEX hRm hCI ev n0 nM bl coh sph fS at' rmf v hw hsph hsp hfree (fun i => -a (coE i) (Fin.last n))
    (fun i => by
      have := hb (coE i)
      constructor <;> omega)
  have s2 := side I hMU hEX hRm hCI ev n0 nM bl coh sph fS at' rmf v hw hsph hsp hfree (fun i => (M : ℤ) - n - a (coE i) 0)
    (fun i => by
      have := hb (coE i)
      constructor <;> omega)
  have hL := PadicHodge.local_admissibility_laws p
  have ex : ∀ j, ∃ Q, PadicHodge.Ind j v.P → PadicHodge.HasHT (PadicHodge.localGaloisComap j k v.P) (localPullbackRep j r) 1 Q := fun j => by
    by_cases hj : PadicHodge.Ind j v.P
    · obtain ⟨Q, -, hQ⟩ := (hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ (s1.1.2 j hj))).2 1
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose Q hQ using ex
  have dR : PadicHodge.deRhamWithHodgeTateWeights (n + 1) p k v.P r Q := ⟨s1.1.1, fun j hj => ⟨hL.cris_dR _ _ _ (s1.1.2 j hj), hQ j hj⟩⟩
  refine ⟨s1.1, Q, dR, fun j hj h hh => ?_⟩
  obtain ⟨i, e | e⟩ := TwistInfinitesimalCharacter.emb_cases' (ι.toRingHom.comp (j.comp (algebraMap k Qb)))
  · have A := (s1.2 Q dR j hj h hh i).1 e
    have B := (s2.2 Q dR j hj h hh i).1 e
    rw [e]
    constructor <;> omega
  · have A := (s1.2 Q dR j hj h hh i).2 e
    have B := (s2.2 Q dR j hj h hh i).2 e
    rw [e, cj (coE i) (Fin.last n), cj (coE i) 0, Fin.rev_last, Fin.rev_zero]
    constructor <;> omega
end Crystallinity
end
end
section
namespace Crystallinity
open UnitaryTraceFormula
theorem fsK : FsK := fSK localInputs hL0 localTraceProperties_holds gPK cAR
namespace CrystallinityAssembly
variable (s : TwistedSpectralExpansion)
include s
theorem crD : CrD := crD_of (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s)
theorem crC : CrC := crC_of (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s)
theorem cr0 : AutomorphyLifting.CrystallineWeightZeroOddRank := cr0_of' (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s)
theorem ev1 : EvenRankOnePlaceProgression := eV1 (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) (UnitaryTraceFormula.SpectralExpansionConsequences.key s) (UnitaryTraceFormula.SpectralExpansionConsequences.up s) (UnitaryTraceFormula.SpectralExpansionConsequences.down s) locc'
theorem crT : CrT := cRT (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) (UnitaryTraceFormula.SpectralExpansionConsequences.up s) (UnitaryTraceFormula.SpectralExpansionConsequences.down s) locc' (UnitaryTraceFormula.SpectralExpansionConsequences.galC s) galoisAlgebraicCharacter_holds eXC (ev1 s) fsK placeOfEmbeddingExists_holds crystalline_of_supercuspidal_place
  crystallineLimitIrreducible_holds crystallineLimitWithCharacter_holds
theorem crB : CrB := cRB (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) mU2 twBox (crT s)
theorem crystallineEvenRankCM_holds : CrystallineEvenRankCM := tOW qF pLC conjugateSelfDualPolarisation_holds₃ (crB s)
end CrystallinityAssembly
end Crystallinity
end
section
namespace Crystallinity
open UnitaryTraceFormula
theorem fsE : FsE := fSE localInputs hL0 localTraceProperties_holds gPK cAR
namespace CrystallinityAssembly
variable (s : TwistedSpectralExpansion)
include s
theorem evG : EvG := eVG frameTwoNegativePlaces₂ (gP2 localInputs) (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) (UnitaryTraceFormula.SpectralExpansionConsequences.key s) (UnitaryTraceFormula.SpectralExpansionConsequences.up s) (UnitaryTraceFormula.SpectralExpansionConsequences.down s) locc'
theorem crI : CrI := cRI (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) (UnitaryTraceFormula.SpectralExpansionConsequences.up s) (UnitaryTraceFormula.SpectralExpansionConsequences.down s) locc' (UnitaryTraceFormula.SpectralExpansionConsequences.galC s) galoisAlgebraicCharacter_holds existsCharactersOfWeight_holds (evG s) fsK fsE crystalline_of_supercuspidal_place
  residually_multiplicity_free_statement crLimG
theorem crystallineOverBaseField₂ : CrystallineOverBaseField := crystallineOverBaseFieldOf₂ (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) mU2 eXC residually_multiplicity_free_statement (crI s)
theorem crW : CrW := crystallinityFromBaseField qF pLC conjugateSelfDualPolarisation_holds₃ placeOfEmbeddingExists_holds residually_multiplicity_free_statement (crystallineOverBaseField₂ s)
theorem crystalline_twist_in_weight_range : CrystallineTwistInWeightRange := crystallineTwistInWeightRange' residually_multiplicity_free_statement (crW s)
end CrystallinityAssembly
end Crystallinity
end
