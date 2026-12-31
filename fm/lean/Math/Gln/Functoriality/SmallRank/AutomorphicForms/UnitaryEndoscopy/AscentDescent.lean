import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.CharacterIndependence
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.HalvesOfSplitPlaces
section
open NumberField Matrix Polynomial Topology MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.CharacterIndependence
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem cc (w : Pl E) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
theorem half_swap (W : UnitaryTraceComparison.Half E) (x : Pl E) (hx : cP x ≠ x) : ∃ W' : UnitaryTraceComparison.Half E, x ∈ W'.W ∧ ∀ w ∈ W'.W, w ≠ x → w ∈ W.W := by
  by_cases h : x ∈ W.W
  · exact ⟨W, h, fun w hw _ => hw⟩
  have hc : cP x ∈ W.W := ((W.spec x).1 hx).resolve_left h
  have sp : ∀ w, cP w ≠ w ↔ w ∈ W.W ∨ cP w ∈ W.W := W.spec
  have dj : ∀ w ∈ W.W, cP w ∉ W.W := W.disj
  refine ⟨⟨{w | w = x ∨ (w ∈ W.W ∧ w ≠ cP x)}, fun w => ?_, fun w hw h' => ?_⟩, .inl rfl, fun w hw e => ?_⟩
  · show cP w ≠ w ↔ (w = x ∨ (w ∈ W.W ∧ w ≠ cP x)) ∨ (cP w = x ∨ (cP w ∈ W.W ∧ cP w ≠ cP x))
    constructor
    · intro hs
      rcases (sp w).1 hs with a | a
      · by_cases e : w = cP x
        · exact .inr (.inl (by rw [e, cc]))
        · exact .inl (.inr ⟨a, e⟩)
      · by_cases e : cP w = cP x
        · exact .inl (.inl (by rw [← cc w, e, cc]))
        · exact .inr (.inr ⟨a, e⟩)
    · rintro ((rfl | ⟨a, -⟩) | (e | ⟨a, -⟩))
      · exact hx
      · exact (sp w).2 (.inl a)
      · intro q; rw [q] at e; subst e; rw [q] at hx; exact hx rfl
      · exact (sp w).2 (.inr a)
  · have hw' : w = x ∨ (w ∈ W.W ∧ w ≠ cP x) := hw
    have h2 : cP w = x ∨ (cP w ∈ W.W ∧ cP w ≠ cP x) := h'
    rcases hw' with rfl | ⟨a, b⟩
    · rcases h2 with e | ⟨-, e⟩
      · exact hx e
      · exact e rfl
    · rcases h2 with e | ⟨e, -⟩
      · exact b (by rw [← e, cc])
      · exact dj w a e
  · exact ((show w = x ∨ (w ∈ W.W ∧ w ≠ cP x) from hw).resolve_left e).1
theorem iso_congr {N : ℕ} {W : UnitaryTraceComparison.Half E} {l : Wt E N} {lam lam' : Pl E → Multiset ℂ} {B : AutomorphicTensorProduct.Isob E} (h : IsIsobaricOfWeightAndSatakeSystem W l lam B)
    (e : ∀ᶠ w in cofinite, w ∈ W.W → lam w = lam' w) : IsIsobaricOfWeightAndSatakeSystem W l lam' B :=
  ⟨h.1, h.2.1, by filter_upwards [h.2.2, e] with w a b hw; rw [← b hw]; exact a hw⟩
theorem tendsto_cP_cofinite : Tendsto (cP : Pl E → Pl E) cofinite cofinite :=
  Function.Injective.tendsto_cofinite fun a b e => by rw [← cc a, e, cc]
section sm
variable {l : AlgebraicWeight₂ (A0 E n)} {W : UnitaryTraceComparison.Half E} {lam : Pl E → Multiset ℂ}
theorem eqB (sm : StrongMultiplicityOneSplit) (tw : CuspFormTwists₂) {Pi : Cusp E (Fin (n + 1))} (hc : Coh l.a Pi) {B : AutomorphicTensorProduct.Isob E} (hB : IsIsobaricOfWeightAndSatakeSystem W (wt l) lam B)
    (ha : ∀ᶠ w in cofinite, w ∈ W.W → (Pi.loc w).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc w) = lam w) : {AutomorphicTensorProduct.cf Pi (Nat.succ_pos n)} = B := by
  obtain ⟨t1, t2, t3⟩ := (tw E W).1 (n + 1) (Nat.succ_pos n) (wt l) l.a Pi (fun i => rfl) l.cj hc
  refine sm E _ _ (fun π hπ => ?_) ?_
  · rw [Multiset.mem_singleton] at hπ; subst hπ; exact ⟨hc.1, t2⟩
  have h1 := ha.and hB.2.2
  have h2 := (tendsto_cP_cofinite (E := E)).eventually h1
  filter_upwards [h1, h2] with w a b hs
  have s1 : ∀ v, AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf Pi (Nat.succ_pos n)} v = AutomorphicTensorProduct.sat (Pi.loc v) := fun v => by simp [AutomorphicTensorProduct.satI]
  rw [s1]
  rcases (W.spec w).1 hs with hw | hw
  · rw [(a.1 hw).2, ((a.2 hw).1)]
  · have b1 := b.1 hw
    have b2 := (b.2 hw).2
    have t := (t3 _ b1.1).2
    rw [cc] at t b2
    rw [t, b1.2, b2]
theorem eqPi (sm : StrongMultiplicityOneSplit) (tw : CuspFormTwists₂) {Pi Pi' : Cusp E (Fin (n + 1))} (hc : Coh l.a Pi) (hc' : Coh l.a Pi')
    (ha : ∀ᶠ w in cofinite, w ∈ W.W → (Pi.loc w).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc w) = lam w)
    (ha' : ∀ᶠ w in cofinite, w ∈ W.W → (Pi'.loc w).Sph ∧ AutomorphicTensorProduct.sat (Pi'.loc w) = lam w) : Pi = Pi' := by
  have t := ((tw E W).1 (n + 1) (Nat.succ_pos n) (wt l) l.a Pi' (fun i => rfl) l.cj hc').1
  have hB : IsIsobaricOfWeightAndSatakeSystem W (wt l) lam {AutomorphicTensorProduct.cf Pi' (Nat.succ_pos n)} := iso_congr t (by
    filter_upwards [ha'] with w a hw using (a hw).2)
  have := Multiset.singleton_inj.1 (eqB sm tw hc hB ha)
  have e := congrArg Subtype.val this
  simpa using e
theorem not_isNoncuspidalSystem_of_cohomological (sm : StrongMultiplicityOneSplit) (tw : CuspFormTwists₂) {Pi : Cusp E (Fin (n + 1))} (hc : Coh l.a Pi)
    (ha : ∀ᶠ w in cofinite, w ∈ W.W → (Pi.loc w).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc w) = lam w) : ¬ IsNoncuspidalSystem W (wt l) lam := by
  rintro ⟨B, c2, hB⟩
  rw [← eqB sm tw hc hB ha] at c2
  simp at c2
end sm
section loc
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
  {A : Arc (E := E) 𝔅 N} {q : HermitianMatrixFrame A} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} {Y : Submodule ℂ M.Y} {w : Pl E}
theorem locW_of_iso {ρ ρ' : Rp (GLv (Fin N) w)} (h : IsSplitLocalComponent q M Y w ρ) (g : ρ'.Good) (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : IsSplitLocalComponent q M Y w ρ' := by
  obtain ⟨g0, j, j0, jy, jp⟩ := h
  obtain ⟨e, he⟩ := e
  refine ⟨g, j.comp e.symm.toLinearMap, fun z => j0 (LinearMap.ext fun y => ?_), fun y => jy _, fun x hx y => ?_⟩
  · simpa using LinearMap.congr_fun z (e y)
  · have : e.symm (ρ'.π (cp w (q.e x.1)) y) = ρ.π (cp w (q.e x.1)) (e.symm y) := e.injective (by simp [he])
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    exact jp x hx _
end loc
theorem iso_symm {H : Type} [Group H] {ρ ρ' : Rp H} : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ := fun ⟨e, h⟩ => ⟨e.symm, fun g y => e.injective (by simp [h])⟩
structure HalfExpansionPair {l : AlgebraicWeight₂ (A0 E n)} (D : DefiniteUnitaryForms₂ l) (W : UnitaryTraceComparison.Half E) : Type 1 where
  ι : Type
  c : ι → ℕ
  Y : ι → Submodule ℂ D.M.Y
  σ : ι → ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w)
  gx : UnitaryTraceExpansion D.q D.M W ι c Y σ
  R : Finset (Pl E)
  μ : Measure (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))
  M : Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))
  I : Module.End ℂ M.Y
  ch : Cusp E (Fin (n + 1)) → ℂ
  hx : TwistedSidePackage l μ M I W ch
  id : ∀ S u lam (τ : ProductTestFunction₅ E (n + 1)), R ⊆ S → u ∈ S → u ∈ W.W → IsRegularUnitOutside W S u τ →
    (¬ IsNoncuspidalSystem W (wt l) lam ∨ ∃ w ∈ S, w ∈ W.W ∧ CuspLoc (τ.f w)) →
    2 ^ ((n + 1) * Fintype.card (AutomorphicRepresentationsGL.CP E)) * (auxiliaryDatum ι (fun i => (c i : ℂ)) σ).part W S lam τ = (hex ch).part W S lam τ
theorem setup (h : SpectralInputs) (k : Key) (hB : IsLargeCMField E (n + 1)) {l : AlgebraicWeight₂ (A0 E n)} (D : DefiniteUnitaryForms₂ l) (W : UnitaryTraceComparison.Half E) : Nonempty (HalfExpansionPair D W) := by
  obtain ⟨h0, hH, hT, hS, hBo, hC, hEu, lo, hIn, hPo, hFr, gpk, gd, mu, cu, tr, hp, sys, sm, tw, gl, sco⟩ := h
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  obtain ⟨ι, c, Y, σ, gx⟩ := gpk h0 hH lo E (n + 1) _ _ D.q (Nat.succ_pos n) D.M D.tr.1 W
  obtain ⟨μ', hμ⟩ := mu E hB.1.1
  obtain ⟨w₀, -⟩ := (UnitaryBaseChange.LocT.W_inf W).nonempty
  have cof := (hT hO E w₀ 1 1 μ').2.2.2.2.2
  let R : Finset (Pl E) := (Filter.eventually_cofinite.1 cof).toFinset
  have un : UnrOff μ' R := fun w hw x hx => by
    by_contra q
    exact hw ((Set.Finite.mem_toFinset _).2 fun z => q (z x hx))
  obtain ⟨μH, MH, I, sp, hw⟩ := hp E n hB l
  obtain ⟨ch, hx⟩ := hw W
  obtain ⟨X, xo, xr, xk⟩ := k E W μ' R hμ un n hB l D ι c Y σ gx
  refine ⟨⟨ι, c, Y, σ, gx, R, μH, MH, I, ch, hx, fun S u lam τ hR hu huW gt cond => ?_⟩⟩
  have a := (xk S u lam τ hR hu huW gt).2 cond
  have b := sys E n hB l μH MH I W ch sp hx X R xo xr S u lam τ hR hu huW gt
  have b' : 2 ^ ((n + 1) * Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * X.part W S lam τ = (hex ch).part W S lam τ := by
    rcases cond with c1 | c1
    · exact b.1 c1
    · exact b.2 c1
  rw [← b', a, pow_succ]; ring
end UnitaryTraceFormula.CharacterIndependence
end
end
section
open NumberField Matrix Polynomial Topology MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.CharacterIndependence
section tc
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} {f : GLv (Fin N) w → ℂ}
theorem int_N (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (c : Fin N) [MeasurableSpace (SimpleTraceFormula.MaximalUnipotentRadical w c)] [BorelSpace (SimpleTraceFormula.MaximalUnipotentRadical w c)]
    (ν : Measure (SimpleTraceFormula.MaximalUnipotentRadical w c)) [ν.IsHaarMeasure] (x y : GLv (Fin N) w) :
    Integrable (fun u : SimpleTraceFormula.MaximalUnipotentRadical w c => f (x * u.1 * y)) ν := by
  have hcl : IsClosed (SimpleTraceFormula.MaximalUnipotentRadical w c : Set (GLv (Fin N) w)) := SymplecticTransfer.isClosed_unipotentRadicalGL _
  have e : Topology.IsClosedEmbedding (fun u : SimpleTraceFormula.MaximalUnipotentRadical w c => x * u.1 * y) :=
    ((Homeomorph.mulLeft x).trans (Homeomorph.mulRight y)).isClosedEmbedding.comp hcl.isClosedEmbedding_subtypeVal
  exact (hf.1.continuous.comp e.continuous).integrable_of_hasCompactSupport (hf.2.comp_isClosedEmbedding e)
theorem tcQ (avg : ∀ f : GLv (Fin N) w → ℂ, IsLocallyConstantCompactSupport₂ f → ∃ f', IsCompactConjugationInvariant f' ∧ (CuspLoc f → CuspLoc f') ∧
      ∀ ρ' : Rp (GLv (Fin N) w), SymplecticTransfer.Admis ρ'.π → trK ρ' f' = trK ρ' f) (q : Prop) :
    IsStableTestFunctionClass (fun f : GLv (Fin N) w → ℂ => q → CuspLoc f) where
  zero := fun _ c hc _ _ ν hν x y => by simp
  left f g h e := fun c hc _ _ ν hν x y => by
    have := h e c hc ν hν (g⁻¹ * x) y
    simpa only [mul_assoc] using this
  lin f f' c l l' h h' e := fun b hb _ _ ν hν x y => by
    have a := h e b hb ν hν x y
    have a' := h' e b hb ν hν x y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add ((int_N l b ν x y).const_mul c) (int_N l' b ν x y), integral_const_mul, a, a']
    simp
  avg f l p := by
    obtain ⟨f', c, d, e⟩ := avg f l
    exact ⟨f', c, fun z => d (p z), e⟩
end tc
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {l : AlgebraicWeight₂ (A0 E n)} {D : DefiniteUnitaryForms₂ l} {W : UnitaryTraceComparison.Half E}
theorem ae_sph {N : ℕ} {ι : Type} {c : ι → ℂ} {σ : ι → ∀ w : Pl E, Rp (GLv (Fin N) w)} (ok : (auxiliaryDatum ι c σ).Ok W ∅) (i : ι) :
    ∀ᶠ w in cofinite, w ∈ W.W → (σ i w).Sph := by
  filter_upwards [ok.ae i] with w a hw
  by_contra q
  have e : (auxiliaryDatum ι c σ).s i w = none := if_neg q
  have := a hw
  rw [e] at this
  simp at this
theorem ae_off {α : Type} {p : α → Prop} (S : Finset α) (h : ∀ w, w ∉ S → p w) : ∀ᶠ w in cofinite, p w :=
  Filter.eventually_cofinite.2 (S.finite_toSet.subset fun w hw => by by_contra q; exact hw (h w q))
theorem ex_u {p : Pl E → Prop} (h : ∀ᶠ w in cofinite, w ∈ W.W → p w) (F : Finset (Pl E)) : ∃ u ∈ W.W, u ∉ F ∧ p u := by
  obtain ⟨u, hu, hn⟩ := ((UnitaryBaseChange.LocT.W_inf W).sdiff ((Filter.eventually_cofinite.1 h).union F.finite_toSet)).nonempty
  refine ⟨u, hu, fun q => hn (.inr q), ?_⟩
  by_contra q
  exact hn (.inl fun z => q (z hu))
theorem app (h : SpectralInputs) (s : HalfExpansionPair D W) {lam : Pl E → Multiset ℂ} {i₀ : s.ι} {S T : Finset (Pl E)} {u : Pl E}
    (hT' : ∀ w, w ∈ T ↔ w ∈ S ∧ w ∈ W.W) (hu : u ∈ T) (hR : s.R ⊆ S)
    (hin : (auxiliaryDatum s.ι (fun i => (s.c i : ℂ)) s.σ).In W S lam i₀) (sph : (s.σ i₀ u).Sph) (Q : Pl E → Prop)
    (cond : ∀ τ : ProductTestFunction₅ E (n + 1), (∀ w ∈ T.erase u, Q w → CuspLoc (τ.f w)) →
      (¬ IsNoncuspidalSystem W (wt l) lam ∨ ∃ w ∈ S, w ∈ W.W ∧ CuspLoc (τ.f w)))
    (m : Pl E → ℕ) (f₀ : ∀ w : Pl E, GLv (Fin (n + 1)) w → ℂ) (l₀ : ∀ w ∈ T.erase u, IsLocallyConstantCompactSupport₂ (f₀ w))
    (b₀ : ∀ w ∈ T.erase u, BiInv (PrincipalCongruenceSubgroup₆ w (n + 1) (m w)) (f₀ w)) (p₀ : ∀ w ∈ T.erase u, Q w → CuspLoc (f₀ w))
    (t₀ : ∀ w ∈ T.erase u, trK (s.σ i₀ w) (f₀ w) ≠ 0) :
    ∃ j, s.ch j ≠ 0 ∧ (hex s.ch).In W S lam j ∧ ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (j.loc w) (s.σ i₀ w) := by
  obtain ⟨h0, hH, hT, hS, hBo, hC, hEu, lo, hIn, hPo, hFr, gpk, gd, mu, cu, tr, hp, sys, sm, tw, gl, sco⟩ := h
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  have pos := Nat.succ_pos n
  have ga : ∀ i, ∀ w ∈ W.W, (s.σ i w).Good := fun i w hw => ((s.gx.irr i).2.2 w hw).1.1
  obtain ⟨fk, hk, hZ, -⟩ := (hIn hO lo E (n + 1) pos).2 u
  have uS := ((hT' u).1 hu).1
  have uW := ((hT' u).1 hu).2
  exact core pos hO hH lo (hPo hO hT lo).2 s.c s.ch (fun Pi w => Pi.loc w) s.gx.ok s.hx.ok s.gx.pos ga
    (fun j w _ => (gl E (n + 1) j w pos).1) (Dc := 2 ^ ((n + 1) * Fintype.card (AutomorphicRepresentationsGL.CP E))) (by simp) hT' hu
    (fun w f => Q w → CuspLoc f) (fun w hw => tcQ (fun f hf => by
      obtain ⟨-, -, -, -, -, -, h7, -⟩ := lo hO hH E (n + 1) w pos (s.σ i₀ w) (ga _ _ ((hT' w).1 (Finset.mem_of_mem_erase hw)).2)
      obtain ⟨f', c, -, d, -, e⟩ := h7 f hf
      exact ⟨f', c, d, e⟩) _)
    (fun τ gt pq => s.id S u lam τ hR uS uW gt (cond τ pq)) hin sph m f₀ l₀ b₀ p₀ t₀ fk hk hZ
theorem ex_m (h : SpectralInputs) (s : HalfExpansionPair D W) (i₀ : s.ι) : ∃ m : Pl E → ℕ, ∀ w ∈ W.W,
    trK (s.σ i₀ w) (congruenceSubgroupIndicator w (n + 1) (m w)) ≠ 0 := by
  obtain ⟨h0, hH, hT, hS, hBo, hC, hEu, lo, hIn, hPo, hFr, gpk, gd, mu, cu, tr, hp, sys, sm, tw, gl, sco⟩ := h
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  have : ∀ w, ∃ m, w ∈ W.W → trK (s.σ i₀ w) (congruenceSubgroupIndicator w (n + 1) m) ≠ 0 := fun w => by
    by_cases hw : w ∈ W.W
    · obtain ⟨-, -, -, -, h5, h6, -⟩ := lo hO hH E (n + 1) w (Nat.succ_pos n) (s.σ i₀ w) ((s.gx.irr i₀).2.2 w hw).1.1
      obtain ⟨m, hm⟩ := h6
      obtain ⟨r, -, e, p⟩ := h5 m
      refine ⟨m, fun _ => ?_⟩
      have e' : trK (s.σ i₀ w) (congruenceSubgroupIndicator w (n + 1) m) = r := e
      rw [e']; exact_mod_cast (p hm).ne'
    · exact ⟨0, fun q => (hw q).elim⟩
  choose m hm using this
  exact ⟨m, hm⟩
theorem exists_cohomological_of_not_noncuspidal (h : SpectralInputs) (s : HalfExpansionPair D W) {Y : Submodule ℂ D.M.Y} (irr : IsIrreducibleSubrepresentation D.M Y) (i₀ : s.ι)
    (hl : ∀ w ∈ W.W, IsSplitLocalComponent D.q D.M Y w (s.σ i₀ w)) (nc : ¬ IsNoncuspidalSystem W (wt l) fun w => AutomorphicTensorProduct.sat (s.σ i₀ w)) :
    ∃ Pi, Coh l.a Pi ∧ SphIn Pi ∧ s.ch Pi ≠ 0 ∧ ∀ w ∈ W.W, IsSplitLocalComponent D.q D.M Y w (Pi.loc w) := by
  have h' := h
  obtain ⟨h0, hH, hT, hS, hBo, hC, hEu, lo, hIn, hPo, hFr, gpk, gd, mu, cu, tr, hp, sys, sm, tw, gl, sco⟩ := h
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  have pos := Nat.succ_pos n
  have ae := ae_sph s.gx.ok i₀
  obtain ⟨u, uW, -, su⟩ := ex_u ae ∅
  obtain ⟨v, vW, vu, sv⟩ := ex_u ae {u}
  let BF : Finset (Pl E) := (Filter.eventually_cofinite.1 ae).toFinset
  have hBF : ∀ w ∈ W.W, w ∉ BF → (s.σ i₀ w).Sph := fun w hw hb => by
    by_contra q
    exact hb ((Set.Finite.mem_toFinset _).2 fun z => q (z hw))
  let S : Finset (Pl E) := s.R ∪ BF ∪ {u, v}
  let T : Finset (Pl E) := S.filter (· ∈ W.W)
  have hT' : ∀ w, w ∈ T ↔ w ∈ S ∧ w ∈ W.W := fun w => Finset.mem_filter
  have hR : s.R ⊆ S := fun w hw => by simp [S, hw]
  have hin : (auxiliaryDatum s.ι (fun i => (s.c i : ℂ)) s.σ).In W S (fun w => AutomorphicTensorProduct.sat (s.σ i₀ w)) i₀ :=
    in_iff.2 fun w hw hs => ⟨hBF w hw fun q => hs (by simp [S, q]), rfl⟩
  obtain ⟨m, hm⟩ := ex_m h' s i₀
  have mk : ∀ x ∈ T, (s.σ i₀ x).Sph → ∃ j, s.ch j ≠ 0 ∧ (hex s.ch).In W S (fun w => AutomorphicTensorProduct.sat (s.σ i₀ w)) j ∧
      ∀ w ∈ T.erase x, AutomorphicRepresentationsGL.IsIsomorphicRep (j.loc w) (s.σ i₀ w) := fun x hx sx =>
    app h' s hT' hx hR hin sx (fun _ => False) (fun _ _ => .inl nc) m (fun w => congruenceSubgroupIndicator w (n + 1) (m w))
      (fun _ _ => congruenceSubgroupIndicator_locallyConstant hO _ _) (fun _ _ => ind_bi _ _) (fun _ _ q => q.elim)
      fun w hw => hm w ((hT' w).1 (Finset.mem_of_mem_erase hw)).2
  have uT : u ∈ T := (hT' u).2 ⟨by simp [S], uW⟩
  have vT : v ∈ T := (hT' v).2 ⟨by simp [S], vW⟩
  obtain ⟨P1, c1, n1, r1⟩ := mk u uT su
  obtain ⟨P2, c2, n2, r2⟩ := mk v vT sv
  have hc1 := s.hx.coh P1 c1
  have hc2 := s.hx.coh P2 c2
  have a1 := ae_off S fun w hs (hw : w ∈ W.W) => in_iff.1 n1 w hw hs
  have a2 := ae_off S fun w hs (hw : w ∈ W.W) => in_iff.1 n2 w hw hs
  obtain rfl := eqPi sm tw hc1.1 hc2.1 a1 a2
  refine ⟨P1, hc1.1, hc1.2, c1, fun w hw => ?_⟩
  have gP := (gl E (n + 1) P1 w pos).1
  have key : AutomorphicRepresentationsGL.IsIsomorphicRep (P1.loc w) (s.σ i₀ w) := by
    by_cases wT : w ∈ T
    · by_cases e : w = u
      · exact r2 w (Finset.mem_erase.2 ⟨fun q => vu (by simp [← q, e]), wT⟩)
      · exact r1 w (Finset.mem_erase.2 ⟨e, wT⟩)
    · have hs : w ∉ S := fun q => wT ((hT' w).2 ⟨q, hw⟩)
      obtain ⟨p1, p2⟩ := in_iff.1 n1 w hw hs
      have sσ : (s.σ i₀ w).Sph := hBF w hw fun q => hs (by simp [S, q])
      obtain ⟨-, -, -, -, -, -, -, h8⟩ := lo hO hH E (n + 1) w pos (s.σ i₀ w) ((s.gx.irr i₀).2.2 w hw).1.1
      exact iso_symm ((h8 sσ).2.2.2.2.2 _ gP p1 p2)
  exact locW_of_iso (hl w hw) gP (iso_symm key)
end UnitaryTraceFormula.CharacterIndependence
end
end
section
open NumberField Matrix Polynomial Topology MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.CharacterIndependence
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {l : AlgebraicWeight₂ (A0 E n)} {D : DefiniteUnitaryForms₂ l} {W : UnitaryTraceComparison.Half E}
theorem exists_cohomological_of_supercuspidal (h : SpectralInputs) (s : HalfExpansionPair D W) {Y : Submodule ℂ D.M.Y} (irr : IsIrreducibleSubrepresentation D.M Y) (i₀ : s.ι)
    (hl : ∀ w ∈ W.W, IsSplitLocalComponent D.q D.M Y w (s.σ i₀ w)) {w₁ : Pl E} (w₁W : w₁ ∈ W.W) {ρ : Rp (GLv (Fin (n + 1)) w₁)}
    (hρ : IsSplitLocalComponent D.q D.M Y w₁ ρ) (sc : AutomorphicRepresentationsGL.SC ρ) :
    ∃ Pi, Coh l.a Pi ∧ s.ch Pi ≠ 0 ∧ ∀ᶠ w in cofinite, w ∈ W.W → (Pi.loc w).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc w) = AutomorphicTensorProduct.sat (s.σ i₀ w) := by
  have h' := h
  obtain ⟨h0, hH, hT, hS, hBo, hC, hEu, lo, hIn, hPo, hFr, gpk, gd, mu, cu, tr, hp, sys, sm, tw, gl, sco⟩ := h
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  have pos := Nat.succ_pos n
  have ae := ae_sph s.gx.ok i₀
  obtain ⟨u, uW, uw, su⟩ := ex_u ae {w₁}
  have hne : w₁ ≠ u := fun q => uw (by simp [q])
  let BF : Finset (Pl E) := (Filter.eventually_cofinite.1 ae).toFinset
  have hBF : ∀ w ∈ W.W, w ∉ BF → (s.σ i₀ w).Sph := fun w hw hb => by
    by_contra q
    exact hb ((Set.Finite.mem_toFinset _).2 fun z => q (z hw))
  let S : Finset (Pl E) := s.R ∪ BF ∪ {u, w₁}
  let T : Finset (Pl E) := S.filter (· ∈ W.W)
  have hT' : ∀ w, w ∈ T ↔ w ∈ S ∧ w ∈ W.W := fun w => Finset.mem_filter
  have hR : s.R ⊆ S := fun w hw => by simp [S, hw]
  have hin : (auxiliaryDatum s.ι (fun i => (s.c i : ℂ)) s.σ).In W S (fun w => AutomorphicTensorProduct.sat (s.σ i₀ w)) i₀ :=
    in_iff.2 fun w hw hs => ⟨hBF w hw fun q => hs (by simp [S, q]), rfl⟩
  obtain ⟨m₀, hm⟩ := ex_m h' s i₀
  have spl : cP w₁ ≠ w₁ := (W.spec w₁).2 (.inl w₁W)
  have iso : AutomorphicRepresentationsGL.IsIsomorphicRep ρ (s.σ i₀ w₁) := (s.gx.uniq Y irr w₁ spl).2 _ _ hρ (hl w₁ w₁W)
  obtain ⟨-, ⟨l', y, hl', ly⟩, -, -, e, e0, he⟩ := (sco E w₁ (n + 1) (SymplecticTransfer.normalizedHaar _ (Kw w₁ (n + 1) : Set (GLv (Fin (n + 1)) w₁))) pos).2 ρ sc
  obtain ⟨L, Cu, -, tr1, -⟩ := he l' y hl'
  obtain ⟨m₁, b₁⟩ := (hO E w₁ (n + 1)).2.2.2.2.2.2.1 _ L
  have t₁ : trK (s.σ i₀ w₁) (fW ρ l' y) ≠ 0 := by
    have : trK ρ (fW ρ l' y) = trK (s.σ i₀ w₁) (fW ρ l' y) := SimpleTraceFormula.SmoothConvolutionOperator.tr_iso sc.2.1.1 iso L
    rw [← this]
    show SimpleTraceFormula.trR _ ρ (fW ρ l' y) ≠ 0
    rw [tr1, ly]; simpa using e0
  let m : Pl E → ℕ := Function.update m₀ w₁ m₁
  let f₀ : ∀ w : Pl E, GLv (Fin (n + 1)) w → ℂ := Function.update (fun w => congruenceSubgroupIndicator w (n + 1) (m₀ w)) w₁ (fW ρ l' y)
  have mw : m w₁ = m₁ := Function.update_self ..
  have fw : f₀ w₁ = fW ρ l' y := Function.update_self ..
  have mo : ∀ w, w ≠ w₁ → m w = m₀ w := fun w e => Function.update_of_ne e ..
  have fo : ∀ w, w ≠ w₁ → f₀ w = congruenceSubgroupIndicator w (n + 1) (m₀ w) := fun w e => Function.update_of_ne e ..
  have w₁T : w₁ ∈ T.erase u := Finset.mem_erase.2 ⟨hne, (hT' w₁).2 ⟨by simp [S], w₁W⟩⟩
  obtain ⟨Pi, c1, n1, -⟩ := app h' s hT' ((hT' u).2 ⟨by simp [S], uW⟩) hR hin su (fun w => w = w₁)
    (fun τ p => .inr ⟨w₁, by simp [S], w₁W, p w₁ w₁T rfl⟩) m f₀
    (fun w hw => by
      by_cases e : w = w₁
      · subst e; rw [fw]; exact L
      · rw [fo w e]; exact congruenceSubgroupIndicator_locallyConstant hO _ _)
    (fun w hw => by
      by_cases e : w = w₁
      · subst e; rw [fw, mw]; exact b₁
      · rw [fo w e, mo w e]; exact ind_bi _ _)
    (fun w hw e => by subst e; rw [fw]; exact Cu)
    (fun w hw => by
      by_cases e : w = w₁
      · subst e; rw [fw]; exact t₁
      · rw [fo w e]; exact hm w ((hT' w).1 (Finset.mem_of_mem_erase hw)).2)
  exact ⟨Pi, (s.hx.coh Pi c1).1, c1, ae_off S fun w hs (hw : w ∈ W.W) => in_iff.1 n1 w hw hs⟩
theorem agree (h : SpectralInputs) (s : HalfExpansionPair D W) {Y : Submodule ℂ D.M.Y} (irr : IsIrreducibleSubrepresentation D.M Y) {Pi : Cusp E (Fin (n + 1))}
    (hl : ∀ᶠ w in cofinite, w ∈ W.W → IsSplitLocalComponent D.q D.M Y w (Pi.loc w)) {lam : Pl E → Multiset ℂ} (st : D.Sat W Y lam) :
    ∀ᶠ w in cofinite, w ∈ W.W → (Pi.loc w).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc w) = lam w := by
  obtain ⟨h0, hH, hT, hS, hBo, hC, hEu, lo, hIn, hPo, hFr, gpk, gd, mu, cu, tr, hp, sys, sm, tw, gl, sco⟩ := h
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  filter_upwards [hl, st] with w a b hw
  obtain ⟨ρ, r1, r2, r3⟩ := b hw
  have iso := (s.gx.uniq Y irr w ((W.spec w).2 (.inl hw))).2 _ _ r1 (a hw)
  obtain ⟨-, -, h3, -⟩ := lo hO hH E (n + 1) w (Nat.succ_pos n) ρ r1.1
  obtain ⟨-, p, q⟩ := h3 _ iso
  exact ⟨p.2 r2, by rw [q r2, r3]⟩
theorem sat_i0 (s : HalfExpansionPair D W) {Y : Submodule ℂ D.M.Y} (i₀ : s.ι) (hl : ∀ w ∈ W.W, IsSplitLocalComponent D.q D.M Y w (s.σ i₀ w)) :
    D.Sat W Y fun w => AutomorphicTensorProduct.sat (s.σ i₀ w) := by
  filter_upwards [ae_sph s.gx.ok i₀] with w a hw using ⟨_, hl w hw, a hw, rfl⟩
theorem baseChange_of_local_matching (h : SpectralInputs) (k : Key) (hB : IsLargeCMField E (n + 1)) (D : DefiniteUnitaryForms₂ l) {Y : Submodule ℂ D.M.Y} (irr : IsIrreducibleSubrepresentation D.M Y) (sph : IsSphericalAtInertPlaces D.q D.M Y)
    {Pi : Cusp E (Fin (n + 1))} (hc : Coh l.a Pi) (hs : SphIn Pi) (hl : ∀ w ∈ W.W, IsSplitLocalComponent D.q D.M Y w (Pi.loc w)) : D.IsUnitaryBaseChange₃ Y Pi := by
  refine ⟨hc, hs, fun x hx => ?_⟩
  obtain ⟨W', xW, sub⟩ := half_swap W x hx
  obtain ⟨s'⟩ := setup h k hB D W'
  obtain ⟨i₀, hi⟩ := s'.gx.all Y irr sph
  have st := sat_i0 s' i₀ hi
  have hl' : ∀ᶠ w in cofinite, w ∈ W'.W → IsSplitLocalComponent D.q D.M Y w (Pi.loc w) :=
    ae_off {x} fun w hw hw' => hl w (sub w hw' (by simpa using hw))
  have a := agree h s' irr hl' st
  have nc := not_isNoncuspidalSystem_of_cohomological h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc a
  obtain ⟨P', c', -, -, l'⟩ := exists_cohomological_of_not_noncuspidal h s' irr i₀ hi nc
  have a' := agree h s' irr (Eventually.of_forall l') st
  obtain rfl := eqPi h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc c' a a'
  exact l' x xW
theorem half_at {w : Pl E} (hw : cP w ≠ w) : ∃ W : UnitaryTraceComparison.Half E, w ∈ W.W := by
  obtain ⟨W, hW⟩ := UnitaryBaseChange.LocT.half_sup {w} (fun x hx => by
    have : x = w := by simpa using hx
    subst this
    exact ⟨hw, by simpa using hw⟩)
  exact ⟨W, hW (by simp)⟩
end UnitaryTraceFormula.CharacterIndependence
end
end
section
open NumberField Matrix Polynomial Topology MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.CharacterIndependence
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {l : AlgebraicWeight₂ (A0 E n)} {D : DefiniteUnitaryForms₂ l} {W : UnitaryTraceComparison.Half E}
theorem ex_tau {N : ℕ} (hO : LocalOrbitalIntegralBasics) (T : Finset (Pl E)) {u : Pl E} (hu : u ∈ T) (f : ∀ w : Pl E, GLv (Fin N) w → ℂ)
    (cf : ∀ w ∈ T.erase u, IsCompactConjugationInvariant (f w)) {g : GLv (Fin N) u → ℂ} (cg : IsCompactConjugationInvariant g) :
    ∃ τ : ProductTestFunction₅ E N, τ.f u = g ∧ (∀ w ∈ T.erase u, τ.f w = f w) ∧ ∀ w, w ∉ T → τ.f w = one w N := by
  let F : ∀ w : Pl E, GLv (Fin N) w → ℂ := Function.update (fun w => if w ∈ T.erase u then f w else one w N) u g
  have Fu : F u = g := Function.update_self ..
  have FT : ∀ w ∈ T.erase u, F w = f w := fun w hw => by
    rw [show F w = _ from Function.update_of_ne (Finset.ne_of_mem_erase hw) ..]; exact if_pos hw
  have Fo : ∀ w, w ∉ T → F w = one w N := fun w hw => by
    have e : w ≠ u := fun q => hw (q ▸ hu)
    rw [show F w = _ from Function.update_of_ne e ..]; exact if_neg fun q => hw (Finset.mem_of_mem_erase q)
  have cF : ∀ w, IsCompactConjugationInvariant (F w) := fun w => by
    by_cases e : w = u
    · subst e; rw [Fu]; exact cg
    by_cases h : w ∈ T.erase u
    · rw [FT w h]; exact cf w h
    · have : w ∉ T := fun q => h (Finset.mem_erase.2 ⟨e, q⟩)
      rw [Fo w this]; exact (hO E w N).2.2.2.1
  exact ⟨⟨F, cF, ae_off T fun w hw => Fo w hw⟩, Fu, FT, Fo⟩
theorem sat_eq (h : SpectralInputs) (s : HalfExpansionPair D W) {Y : Submodule ℂ D.M.Y} (irr : IsIrreducibleSubrepresentation D.M Y) {lam lam' : Pl E → Multiset ℂ}
    (a : D.Sat W Y lam) (b : D.Sat W Y lam') : ∀ᶠ w in cofinite, w ∈ W.W → lam w = lam' w := by
  obtain ⟨h0, hH, hT, hS, hBo, hC, hEu, lo, hIn, hPo, hFr, gpk, gd, mu, cu, tr, hp, sys, sm, tw, gl, sco⟩ := h
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  filter_upwards [a, b] with w x y hw
  obtain ⟨ρ, r1, r2, r3⟩ := x hw
  obtain ⟨ρ', q1, q2, q3⟩ := y hw
  have iso := (s.gx.uniq Y irr w ((W.spec w).2 (.inl hw))).2 _ _ r1 q1
  obtain ⟨-, -, h3, -⟩ := lo hO hH E (n + 1) w (Nat.succ_pos n) ρ r1.1
  rw [← r3, ← q3, (h3 _ iso).2.2 r2]
theorem ex_mP (h : SpectralInputs) (Pi : Cusp E (Fin (n + 1))) : ∃ m : Pl E → ℕ, ∀ w, trK (Pi.loc w) (congruenceSubgroupIndicator w (n + 1) (m w)) ≠ 0 := by
  obtain ⟨h0, hH, hT, hS, hBo, hC, hEu, lo, hIn, hPo, hFr, gpk, gd, mu, cu, tr, hp, sys, sm, tw, gl, sco⟩ := h
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  have : ∀ w, ∃ m, trK (Pi.loc w) (congruenceSubgroupIndicator w (n + 1) m) ≠ 0 := fun w => by
    obtain ⟨-, -, -, -, h5, h6, -⟩ := lo hO hH E (n + 1) w (Nat.succ_pos n) (Pi.loc w) (gl E (n + 1) Pi w (Nat.succ_pos n)).1
    obtain ⟨m, hm⟩ := h6
    obtain ⟨r, -, e, p⟩ := h5 m
    refine ⟨m, ?_⟩
    have e' : trK (Pi.loc w) (congruenceSubgroupIndicator w (n + 1) m) = r := e
    rw [e']; exact_mod_cast (p hm).ne'
  choose m hm using this
  exact ⟨m, hm⟩
end UnitaryTraceFormula.CharacterIndependence
namespace UnitaryTraceFormula
open CharacterIndependence
theorem uP : AscentOfInputs := fun h k E _ _ n hB l D Y irr sph => by
  have sm := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have tw := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun W => ?_, fun ⟨w, ρ, hw, hl, sc⟩ => ?_⟩
  · obtain ⟨s⟩ := setup h k hB D W
    obtain ⟨i₀, hi⟩ := s.gx.all Y irr sph
    by_cases nc : IsNoncuspidalSystem W (wt l) fun w => AutomorphicTensorProduct.sat (s.σ i₀ w)
    · exact .inr ⟨_, sat_i0 s i₀ hi, nc⟩
    · obtain ⟨Pi, c, s2, -, l'⟩ := exists_cohomological_of_not_noncuspidal h s irr i₀ hi nc
      exact .inl ⟨Pi, baseChange_of_local_matching h k hB D irr sph c s2 l'⟩
  · obtain ⟨W, hW⟩ := half_at hw
    obtain ⟨s⟩ := setup h k hB D W
    obtain ⟨i₀, hi⟩ := s.gx.all Y irr sph
    obtain ⟨P₀, c₀, -, a₀⟩ := exists_cohomological_of_supercuspidal h s irr i₀ hi hW hl sc
    obtain ⟨Pi, c, s2, -, l'⟩ := exists_cohomological_of_not_noncuspidal h s irr i₀ hi (not_isNoncuspidalSystem_of_cohomological sm tw c₀ a₀)
    exact ⟨Pi, baseChange_of_local_matching h k hB D irr sph c s2 l'⟩

theorem descentOfInputs_holds : DescentOfInputs₂ := fun h k up seed E _ _ n hB l D Pi hc hs => by
  have h' := h
  obtain ⟨h0, hH, hT, hS, hBo, hC, hEu, lo, hIn, hPo, hFr, gpk, gd, mu, cu, tr, hp, sys, sm, tw, gl, sco⟩ := h
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  have pos := Nat.succ_pos n
  obtain ⟨W, -⟩ := UnitaryBaseChange.LocT.half_sup (∅ : Finset (Pl E)) (by simp)
  obtain ⟨w₀, hw₀⟩ := (UnitaryBaseChange.LocT.W_inf W).nonempty
  obtain ⟨Y₀, ρ, irr₀, sph₀, lw, sc⟩ := seed E n hB l D w₀ ((W.spec w₀).2 (.inl hw₀))
  obtain ⟨s⟩ := setup h' k hB D W
  obtain ⟨i₀, hi⟩ := s.gx.all Y₀ irr₀ sph₀
  obtain ⟨P₀, -, c₀, -⟩ := exists_cohomological_of_supercuspidal h' s irr₀ i₀ hi hw₀ lw sc
  have cP' : s.ch Pi ≠ 0 := s.hx.all Pi P₀ c₀ hc hs
  have aeP : ∀ᶠ w in cofinite, w ∈ W.W → (Pi.loc w).Sph :=
    ae_sph (c := s.ch) (σ := fun (Pi : Cusp E (Fin (n + 1))) w => Pi.loc w) s.hx.ok Pi
  let lam : Pl E → Multiset ℂ := fun w => AutomorphicTensorProduct.sat (Pi.loc w)
  have hae : ∀ᶠ w in cofinite, w ∈ W.W → (Pi.loc w).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc w) = lam w := by
    filter_upwards [aeP] with w a hw using ⟨a hw, rfl⟩
  have nc := not_isNoncuspidalSystem_of_cohomological sm tw hc hae
  obtain ⟨u, uW, -, su⟩ := ex_u aeP ∅
  let BF : Finset (Pl E) := (Filter.eventually_cofinite.1 aeP).toFinset
  have hBF : ∀ w ∈ W.W, w ∉ BF → (Pi.loc w).Sph := fun w hw hb => by
    by_contra q
    exact hb ((Set.Finite.mem_toFinset _).2 fun z => q (z hw))
  let S : Finset (Pl E) := s.R ∪ BF ∪ {u}
  let T : Finset (Pl E) := S.filter (· ∈ W.W)
  have hT' : ∀ w, w ∈ T ↔ w ∈ S ∧ w ∈ W.W := fun w => Finset.mem_filter
  have hR : s.R ⊆ S := fun w hw => by simp [S, hw]
  have uS : u ∈ S := by simp [S]
  have uT : u ∈ T := (hT' u).2 ⟨uS, uW⟩
  have hinP : (auxiliaryDatum _ s.ch fun (Pi : Cusp E (Fin (n + 1))) w => Pi.loc w).In W S lam Pi :=
    in_iff.2 fun w hw hs => ⟨hBF w hw fun q => hs (by simp [S, q]), rfl⟩
  obtain ⟨m, hm⟩ := ex_mP h' Pi
  obtain ⟨fk, hk, hZ, -⟩ := (hIn hO lo E (n + 1) pos).2 u
  obtain ⟨Z, z0, zs, ze⟩ := hZ (Pi.loc u) (gl E (n + 1) Pi u pos).1
  obtain ⟨k₀, hk₀⟩ : ∃ k, trK (Pi.loc u) (fk k) ≠ 0 := by
    by_contra hno
    have hz : ∀ k, trK (Pi.loc u) (fk k) = 0 := fun k => by_contra fun q => hno ⟨k, q⟩
    have := (hPo hO hT lo).2 Unit {()} (fun _ => 1) (fun _ => Z) (fun _ _ => ⟨zero_le_one, z0⟩)
      (fun k => by simp [← ze k, hz k]) () (Finset.mem_singleton_self _)
    rcases this with e | e
    · exact one_ne_zero e
    · exact zs su e
  obtain ⟨τ, τu, τT, τo⟩ := ex_tau hO T uT (fun w => congruenceSubgroupIndicator w (n + 1) (m w)) (fun _ _ => congruenceSubgroupIndicator_conj_invariant hO _ _) (hk k₀).1
  have gt : IsRegularUnitOutside W S u τ := ⟨by rw [τu]; exact (hk k₀).2.1, fun w hw hs => τo w fun q => hs ((hT' w).1 q).1⟩
  have pB := part_eq (c := s.ch) (σ := fun (Pi : Cusp E (Fin (n + 1))) w => Pi.loc w) s.hx.ok hT' gt.2 {Pi}
    (fun i hi => by rw [Finset.mem_singleton.1 hi]; exact hinP) (fun i hi hc' _ => by
      have := eqPi sm tw hc (s.hx.coh i hc').1 hae (ae_off S fun w hs (hw : w ∈ W.W) => in_iff.1 hi w hw hs)
      exact Finset.mem_singleton.2 this.symm)
  have Hne : (hex s.ch).part W S lam τ ≠ 0 := by
    refine fun z => ?_
    have z' : (auxiliaryDatum _ s.ch fun (Pi : Cusp E (Fin (n + 1))) w => Pi.loc w).part W S lam τ = 0 := z
    rw [pB, Finset.sum_singleton] at z'
    rcases mul_eq_zero.1 z' with e | e
    · exact cP' e
    · obtain ⟨w, hw, e'⟩ := Finset.prod_eq_zero_iff.1 e
      by_cases q : w = u
      · subst q; rw [τu] at e'; exact hk₀ e'
      · rw [τT w (Finset.mem_erase.2 ⟨q, hw⟩)] at e'; exact hm w e'
  have Gne : (auxiliaryDatum s.ι (fun i => (s.c i : ℂ)) s.σ).part W S lam τ ≠ 0 := fun z => Hne (by
    rw [← s.id S u lam τ hR uS uW gt (.inl nc), z, mul_zero])
  obtain ⟨i, hin⟩ : ∃ i, (auxiliaryDatum s.ι (fun i => (s.c i : ℂ)) s.σ).In W S lam i := by
    by_contra hno
    have e : {i : (auxiliaryDatum s.ι (fun i => (s.c i : ℂ)) s.σ).ι | (auxiliaryDatum s.ι (fun i => (s.c i : ℂ)) s.σ).In W S lam i} = ∅ :=
      Set.eq_empty_of_forall_notMem fun i hi => hno ⟨i, hi⟩
    exact Gne (by rw [SpectralExpansionFamily.part, e]; exact finsum_mem_empty)
  obtain ⟨ir, sp, lw'⟩ := s.gx.irr i
  have st : D.Sat W (s.Y i) lam := ae_off S fun w hs (hw : w ∈ W.W) =>
    ⟨s.σ i w, (lw' w hw).1, (in_iff.1 hin w hw hs).1, (in_iff.1 hin w hw hs).2⟩
  rcases (up E n hB l D (s.Y i) ir sp).1 W with ⟨P', bc⟩ | ⟨lam', st', ncc⟩
  · have a' := agree h' s ir (Eventually.of_forall fun w hw => bc.2.2 w ((W.spec w).2 (.inl hw))) st
    obtain rfl := eqPi sm tw hc bc.1 hae a'
    exact ⟨_, ir, sp, bc⟩
  · refine (not_isNoncuspidalSystem_of_cohomological sm tw hc ?_ ncc).elim
    filter_upwards [hae, sat_eq h' s ir st st'] with w a b hw
    exact ⟨(a hw).1, by rw [(a hw).2, b hw]⟩
end UnitaryTraceFormula
end
end
