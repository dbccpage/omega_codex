import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.ConjugateClass
import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement
import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.CommonVector

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_max
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC

variable {k : Type} [Field k] [NumberField k]

open scoped Matrix.Norms.Operator ContDiff in
theorem smoothAt_infinite_place_of_smooth [AdeleTopologyProperties k] (b : ConverseTheoremPreliminaries.St_base) {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {P : AdelicFactorPlace k 𝕜} (A : PoincareParseval.PlaceFactorProperties P n) (hP : P.Inf) {v : AdelicBoundedContinuous k n} (hv : IsSmoothVector₃ v) : SmoothAt P.j v := by
  let F : (Fin n → Fin n → 𝕜) →+ Matrix (Fin n) (Fin n) (EE k) :=
    ⟨⟨fun x => of fun a c => pinf (P.s (x a c)), by ext1 a c; simp⟩, fun x y => by ext1 a c; simp⟩
  have cF : Continuous F := continuous_pi fun a => continuous_pi fun c => (b.bas k).cont.1.comp (P.cs.comp ((continuous_apply c).comp (continuous_apply a)))
  let Q : (Fin n → Fin n → 𝕜) → Matrix (Fin n) (Fin n) (EE k) := fun x => F.toRealLinearMap cF x + (1 - F (1 : Matrix (Fin n) (Fin n) 𝕜))
  have cd : ContDiff ℝ ∞ Q := (F.toRealLinearMap cF).contDiff.add contDiff_const
  have e : ∀ h : GL (Fin n) 𝕜, Q h.val = (glInfiniteComponent (P.j h)).val := fun h => by
    ext1 a c
    show pinf (P.s (h.val a c)) + ((1 : Matrix _ _ _) a c - pinf (P.s ((1 : Matrix _ _ _) a c))) = pinf ((1 : Matrix _ _ _) a c + P.s (h.val a c - (1 : Matrix _ _ _) a c))
    rw [map_add, map_sub, map_sub, one_apply, one_apply (α := Ad k)]
    split_ifs <;> simp <;> ring
  intro g
  refine ⟨fun x => RankinSelbergDefinitions.orb v (Q x) g, ?_, fun h => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun x => RankinSelbergDefinitions.orb v (Q x)) {x | (Matrix.of x).det ≠ 0} :=
      ContDiffOn.comp hv cd.contDiffOn fun x hx => by
        have := e (GeneralLinearGroup.mkOfDetNeZero (of x) hx)
        exact (show Q x = _ from this) ▸ Units.isUnit _
    exact ((BoundedContinuousFunction.evalCLM ℂ g).restrictScalars ℝ).contDiff.comp_contDiffOn h1
  · beta_reduce
    rw [e, RankinSelbergDefinitions.orb, dif_pos (Units.isUnit _), IsUnit.unit_of_val_units, (A.inf hP.fin).1]
    rfl

theorem tr (v : Pl k) (m n : ℕ) (h : m = n) (ψ : G k m → ℂ) (a) (hK : Sat v ψ a) : Sat v (fun x : G k n => ψ (h ▸ x)) a := by
  subst h
  exact hK

theorem ex [AdeleTopologyProperties k] (localComponentClass : SphericalVectors.ClassHasFormOfLevel) (cst : SphericalVectors.St_cst) {f g : Form k} (h : Same f g) {v a} (ha : Sat v g.φ a) : ∃ p, InCuspidalClass f p ∧ Sat v p a := by
  obtain ⟨ψ, hψ, hK⟩ := localComponentClass k v g (h.mono fun u ⟨r, _, hr⟩ => ⟨r, hr⟩) (Or.inl ⟨a, ha⟩)
  obtain ⟨e, hc⟩ := cst k f g h
  exact ⟨_, hc ψ hψ, tr v _ _ e _ _ (hK.1 a ha)⟩

theorem strans (sU : LocalZetaFunction.SatakeParametersUnique) {f g h : Form k} (h1 : Same f g) (h2 : Same g h) : Same f h := by
  filter_upwards [h1, h2] with v ⟨a, a1, a2⟩ ⟨c, c1, c2⟩ using ⟨a, a1, sU k v _ _ _ _ g.cusp.ne c1 a2 ▸ c2⟩

theorem par {f : Form k} (hE : Eigen f) : ∃ S a, Par f S a := by
  have h1 : {v | ¬ ∃ a, Sat v f.φ a}.Finite := hE
  have h2 : ∀ v, ∃ a, (∃ a, Sat v f.φ a) → Sat v f.φ a := fun v => by
    by_cases e : ∃ a, Sat v f.φ a
    · exact e.imp fun _ h _ => h
    · exact ⟨0, fun h => absurd h e⟩
  choose a ha using h2
  exact ⟨h1.toFinset, a, fun v hv => ha v (by simpa using hv)⟩

theorem main : ConverseTheoremPreliminaries.St_base → LocalZetaFunction.SatakeParametersUnique → LocalZetaFunction.ClassNonemptyWithParameters → SphericalVectors.ClassHasFormOfLevel → SphericalVectors.St_cst → SphericalVectors.St_all → ArchimedeanConverse.SphericalSatakeParametersAgree → SmoothVectors₃.St_smooth → MirabolicExpansion.CoefficientFourierRelation → CayleyRelation.CompletionRealOrComplex → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.InfinitePlaceFactorExists → ArchimedeanBounds.HaarMeasureAndTestFunctionsExist → GlobalArchimedeanVectors.WeakInfinitesimalCharacterTransfer → GlobalArchimedeanVectors.St_vec → ExactTransfers.WeakInfinitesimalCharacterOfSmooth → ExactTransfers.ClassInfinitesimalCharacterUnique₂ → ExactTransfers.St_max := by
  intro b sU clne localComponentClass cst all sp smo co4 exE pc pcI hm kil vec wk2 inU k _ _ f hE
  have := b.adl k
  obtain ⟨S, β, hP⟩ := par hE
  obtain ⟨φ, -, hφ, -, -, -, hsat⟩ := clne k f S β hP
  have hp : ∀ v, ∃ p, InCuspidalClass f p ∧ ((∃ (g : Form k) (a : _), Same f g ∧ Sat v g.φ a) → ∃ a, Sat v p a) := fun v => by
    by_cases e : ∃ (g : Form k) (a : _), Same f g ∧ Sat v g.φ a
    · obtain ⟨g, a, h1, h2⟩ := e
      obtain ⟨p, p1, p2⟩ := ex localComponentClass cst h1 h2
      exact ⟨p, p1, fun _ => ⟨a, p2⟩⟩
    · exact ⟨φ, hφ, fun h => absurd h e⟩
  choose p p1 p2 using hp
  obtain ⟨φ', -, hc, hin, hout⟩ := all k f S p φ hφ fun v _ => p1 v
  have h1 : ∀ v, (∃ (g : Form k) (a : _), Same f g ∧ Sat v g.φ a) → ∃ a, Sat v φ' a := fun v h => by
    by_cases hv : v ∈ S
    · exact (p2 v h).imp (hin v hv).1
    · exact ⟨_, (hout v hv).1 _ (hsat v hv)⟩
  obtain ⟨w, rfl⟩ := exists_boundedContinuous_of_cuspForm hc.1
  have fin : {v | ¬ ∃ a, Sat v w a}.Finite := hc.2.1.mono fun v ⟨a, _, h⟩ => ⟨a, h⟩
  have h2 : ∀ v, ∃ a, (∃ a, Sat v w a) → Sat v w a := fun v => by
    by_cases e : ∃ a, Sat v w a
    · exact e.imp fun _ h _ => h
    · exact ⟨0, fun h => absurd h e⟩
  choose a ha using h2
  obtain ⟨η, -, η1, -⟩ := (b.chr k).1 ⟨f.n, f.pos, w, hc.1⟩
  have cu := (b.cusp k f.n w).1 hc.1
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 ((co4 k f.n 1 w one_ne_zero cu).2 fun e => hc.1.ne (by rw [e]; rfl))
  obtain ⟨M, w', hM, hI, hL, hS, h0⟩ := smo k f.n 1 η fin.toFinset a w g₀ ⟨cu, η1, fun v hv => ha v (by simpa using hv)⟩ hg
  have ne : ⇑w' ≠ 0 := fun e => h0 (by
    obtain ⟨T, -, hT⟩ := (b.co1 k f.n 1).clm 0
    rw [← hT, show w' = 0 from DFunLike.coe_injective e, map_zero]; rfl)
  have c' : IsCuspForm (⇑w') := (b.cusp k f.n w').2 w'.continuous hI.1 (fun z => ⟨_, hI.2.1 z⟩) ⟨_, w'.norm_coe_le_norm⟩ ne
  have k1 : ∀ v, (∃ a, Sat v w a) → Sat v w' (a v) := fun v h => hI.2.2 v (by simpa using h)
  have hs : Same f ⟨f.n, f.pos, w', c'⟩ := hc.2.1.mono fun v ⟨r, r1, r2⟩ => ⟨r, r1, sU k v _ _ _ _ hc.1.ne (ha v ⟨r, r2⟩) r2 ▸ k1 v ⟨r, r2⟩⟩
  have hM' : IsModulus₂ Set.univ M := ⟨hM.1, hM.2.1, fun _ e => (e trivial).elim⟩
  have hC : InCuspidalClass f w' := ⟨c', hs, M, hM', hL⟩
  have ss : Same ⟨f.n, f.pos, w', c'⟩ ⟨f.n, f.pos, w', c'⟩ := hs.mono fun v ⟨r, _, r2⟩ => ⟨r, r2, r2⟩
  have hinf : ∀ τ, ∃ l, HasInfinitesimalCharacter τ w' l := fun τ => by
    have key : ∀ (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜), P.Inf → P.InfinitesimalCharacterCompatible τ → ∃ l, HasInfinitesimalCharacter τ w' l := by
      intro 𝕜 _ P q1 q2
      obtain ⟨ν, hν⟩ := (hm 𝕜 f.n).1
      obtain ⟨v, l, v1, v2⟩ := vec k 𝕜 P f q1 hE
      exact ⟨l, (q2 _ _ _).2 (wk2 𝕜 _ ν _ _ _ l hν (smoothAt_infinite_place_of_smooth b (pc k 𝕜 P _) q1 hS) ((kil k 𝕜 P f ν l q1 hν).2.1 ⟨f.n, f.pos, v, v1.1⟩ _ v1.2.1 v2 hC))⟩
    rcases (exE k τ).2.2 with ⟨⟨e⟩⟩ | ⟨e, e1, e2⟩
    · obtain ⟨P, q1, q2, -⟩ := (pcI k _ τ rfl).1 e
      exact key ℝ P q1 q2
    · obtain ⟨P, q1, q2, -⟩ := (pcI k _ τ rfl).2 e e1 e2
      exact key ℂ P q1 q2
  refine ⟨⟨f.n, f.pos, w', c'⟩, rfl, hs, ⟨c', ss, M, hM', hL⟩, hinf, fun g' hg' => ⟨fun v r hr => ?_, fun τ l hl => ?_⟩⟩
  · have h3 := strans sU hs hg'
    have h4 := k1 v (h1 v ⟨g', r, h3, hr⟩)
    obtain ⟨x, x1, x2⟩ := ex localComponentClass cst h3 hr
    obtain ⟨γ, -, hγ⟩ := sp k v f
    rw [sU k v _ _ _ _ x1.1.ne x2 (hγ x x1 x2.2.1)]
    exact hγ _ hC h4.2.1
  · obtain ⟨l', hl'⟩ := hinf τ
    exact inU k _ g' τ _ _ hg' hl' hl ▸ hl'

end GeneralLinearForms.Proofs₂.ExactTransfers_max
