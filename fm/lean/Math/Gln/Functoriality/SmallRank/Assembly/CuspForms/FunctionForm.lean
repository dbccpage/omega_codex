import Gln.Functoriality.SmallRank.Statements.CuspForms.Converses
import Gln.Functoriality.SmallRank.Assembly.CuspForms.VectorForm
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
open NumberField IsDedekindDomain Filter Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
namespace CuspFormClausesFromReps
open CuspFormVectorClauses
structure H : Prop where
  b1 : FunctionFormSatakeComparison
  b2 : LocalSLCoefficientComparison
  sm : StrongMultiplicityOneSatake
  cl : CasselmanCriterionConverse
  cg : FormCoefficientToAllCoefficients
  jc : JacquetTemperedOfCasselmanBound
  dn : DnF
  up : Up
  us : IsobaricSumRealization
  rl : RkL
  rk : Rks
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def uc (π : Cusp K (Fin n)) (h : 0 < n ∧ π.Unitary) : UC K := ⟨⟨n, π⟩, h⟩
def SatakeParametersAgree (φ : G K n → ℂ) (π : Cusp K (Fin n)) : Prop := ∀ v a, Sat v φ a → (π.loc v).Sph ∧ satR π v = a

theorem exists_almostSquareIntegrable_of_isTemperedAtPlace (h : H) {φ : G K n → ℂ} (c : CuspidalFunctoriality.IsCuspForm φ) {k : Type} [Field k] [TopologicalSpace k]
    {j : GL (Fin n) k →* G K n} (t : IsTemperedAtPlace j φ) : ∃ ψ, CuspidalFunctoriality.SameRep φ ψ ∧ IsCuspForm ψ ∧ HasAlmostSquareIntegrableCoefficient j ψ := by
  obtain ⟨ψ, c', e, l⟩ := t
  have := (((h.b1 K n φ).2.1 c).2.2.and e).mono fun v ⟨⟨a, ha⟩, hv⟩ => (⟨a, ha, hv a ha⟩ : ∃ a, Sat v φ a ∧ Sat v ψ a)
  exact ⟨ψ, ⟨(h.b1 K n ψ).2.2 ⟨c.pos, c', this.mono fun v ⟨a, _, ha⟩ => ⟨a, ha⟩⟩,
    this.mono fun v ⟨a, h1, h2⟩ => ⟨a, ((h.b1 K n φ).1 v a).2 h1, ((h.b1 K n ψ).1 v a).2 h2⟩⟩, c', l⟩

theorem down0 (h : H) {φ : G K n → ℂ} (c : CuspidalFunctoriality.IsCuspForm φ) : ∃ (π : Cusp K (Fin n)) (u : 0 < n ∧ π.Unitary),
    SatakeParametersAgree φ π ∧ (TpR (uc π u) → ∀ v, CuspidalFunctoriality.TemperedAt φ v) := by
  obtain ⟨⟨⟨m, π⟩, u⟩, e, s, -, -, t⟩ := h.dn K ⟨n, c.pos, φ, ((h.b1 K n φ).2.1 c).2.1⟩
  change m = n at e
  subst e
  refine ⟨π, u, s, fun T v => ?_⟩
  obtain ⟨t1, t2, t3, -⟩ := t T
  rcases v with w | v
  · rcases w.isReal_or_isComplex with hw | hw
    · obtain ⟨ψ, s, c', l⟩ := exists_almostSquareIntegrable_of_isTemperedAtPlace h c (t2 w hw)
      obtain ⟨x, hx, y⟩ := ((h.b2 K m ψ c').2.1 w hw).1 l
      exact ⟨ψ, x, s, hx, y⟩
    · obtain ⟨ψ, s, c', l⟩ := exists_almostSquareIntegrable_of_isTemperedAtPlace h c (t3 w hw)
      obtain ⟨x, hx, y⟩ := ((h.b2 K m ψ c').2.2.1 w hw).1 l
      exact ⟨ψ, x, s, hx, y⟩
  · obtain ⟨ψ, s, c', l⟩ := exists_almostSquareIntegrable_of_isTemperedAtPlace h c (t1 v)
    obtain ⟨x, hx, y⟩ := ((h.b2 K m ψ c').1 v).1 l
    exact ⟨ψ, x, s, hx, y⟩

theorem same (h : H) {φ ψ : G K n → ℂ} {π : Cusp K (Fin n)} (l : SatakeParametersAgree φ π) (s : CuspidalFunctoriality.SameRep φ ψ) :
    ∀ᶠ u in cofinite, Sat u ψ (satR π u) := s.2.mono fun u ⟨a, h1, h2⟩ => by
  rw [(l u a (((h.b1 K n φ).1 u a).1 h1)).2]; exact ((h.b1 K n ψ).1 u a).1 h2

theorem key (h : H) {φ : G K n → ℂ} {π : Cusp K (Fin n)} (l : SatakeParametersAgree φ π) {v a} (s : CuspidalFunctoriality.Satake φ v a) :
    (π.loc v).Sph ∧ satR π v = a := by
  obtain ⟨ψ, s, t⟩ := s
  obtain ⟨π', -, l', -⟩ := down0 h s.1
  obtain ⟨-, e1, e2⟩ := h.sm K n π π' s.1.pos ((same h l s).mono fun u hu => (l' u _ hu).2.symm) v
  obtain ⟨p, e⟩ := l' v a (((h.b1 K n ψ).1 v a).1 t)
  exact ⟨e1.2 p, e2.trans e⟩

theorem down (h : H) {φ : G K n → ℂ} (c : CuspidalFunctoriality.IsCuspForm φ) : ∃ (π : UC K), π.1.1 = n ∧
    (∀ v a, CuspidalFunctoriality.Satake φ v a → sph π v ∧ sat π v = a) ∧ (TpR π → CuspidalFunctoriality.Tempered φ) ∧
    (∀ v, CuspidalFunctoriality.TemperedAt φ (.inr v) → CasselmanExponentBound₂ (π.1.2.loc v)) ∧ ∀ v, CuspidalFunctoriality.SupercuspidalAt φ v → AutomorphicRepresentationsGL.SCusp (π.1.2.loc v) := by
  obtain ⟨π, u, l, t⟩ := down0 h c
  refine ⟨uc π u, rfl, fun v a => key h l, fun T => ⟨t T, fun v a s => ?_⟩, ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := key h l s
    exact (T.1 v p).2
  · rintro v ⟨ψ, x, s, hx, y⟩
    have c' := ((h.b1 K n ψ).2.1 s.1).2.1
    obtain ⟨μ, m1, m2, m3⟩ := ((h.b2 K n ψ c').1 v).2 ⟨x, hx, y⟩
    obtain ⟨a, B, b, b1, -⟩ := h.cg h.sm K n ψ π v μ u.1 c' (same h l s) m1 m2
    exact (h.cl K n v _ B (satakeLocalComponentProperties_holds K n π v).1 a b).1 (b1 m3)
  · rintro v ⟨ψ, x, s, hx, y⟩
    have c' := ((h.b1 K n ψ).2.1 s.1).2.1
    obtain ⟨μ, m1, m2, m3⟩ := (h.b2 K n ψ c').2.2.2 v x hx y
    obtain ⟨a, B, b, -, b1⟩ := h.cg h.sm K n ψ π v μ u.1 c' (same h l s) m1 m2
    exact (h.cl K n v _ B (satakeLocalComponentProperties_holds K n π v).1 a b).2 (b1 m3)

theorem self (h : H) {φ : G K n → ℂ} (c : CuspidalFunctoriality.IsCuspForm φ) {v a} (s : Sat v φ a) : CuspidalFunctoriality.Satake φ v a :=
  ⟨φ, ⟨c, c.eigen.mono fun _ ⟨a, ha⟩ => ⟨a, ha, ha⟩⟩, ((h.b1 K n φ).1 v a).2 s⟩

theorem conv (h : H) (S : IsobaricMultiset K) (N : ℕ) (e : rkS S = N) :
    ∃ T : CuspidalFunctoriality.Isobaric K N, (IsUnitaryIsobaric S → T.Unitary) ∧ ∀ v a, HasIsobaricSatake S v a → T.Sat v a := by
  obtain ⟨S', r, u, s, -⟩ := h.us h.up K S
  have ae : ∀ᶠ v in cofinite, ∀ p ∈ S, sph p.1 v :=
    (eventually_all_finite S.finite_toSet).2 fun p _ => ((h.rl h.up K).1 p.1).2.2
  have c : ∀ i, CuspidalFunctoriality.IsCuspForm (S'.f i).φ := fun i => (h.b1 K _ _).2.2 ⟨(S'.f i).pos, (S'.f i).cusp,
    ae.mono fun v hv => have ⟨b, hb, _⟩ := s v _ ⟨hv, rfl⟩; ⟨b i, hb i⟩⟩
  exact ⟨⟨S'.r, fun i => (S'.f i).n, fun i => (S'.f i).φ, S'.x, r.trans e, c⟩, u,
    fun v a ha => have ⟨b, hb, e⟩ := s v a ha; ⟨b, fun i => self h (c i) (hb i), e⟩⟩

theorem uniq (h : H) {N : ℕ} (T : CuspidalFunctoriality.Isobaric K N) {v a b} (ha : T.Sat v a) (hb : T.Sat v b) : a = b := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨π, -, l, -⟩ := down0 h (T.cusp i)
  rw [← (key h l (hx i)).2, (key h l (hy i)).2]

open Polynomial in
theorem eul (f : ℕ) (hf : 0 < f) (a : ℂ) : ((nthRoots f a).map fun b => 1 - C b * X ^ 1).prod = 1 - C a * X ^ f := by
  refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun x hx => ?_)
  have hx : x ≠ 0 := hx
  have e := congrArg (eval x⁻¹) (prod_nth f hf a)
  simp only [eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C, eval_pow,
    Set.mem_ofPred_eq, eval_one, eval_mul, pow_one] at e ⊢
  have : ((nthRoots f a).map fun b => 1 - b * x) = (nthRoots f a).map fun b => x * (x⁻¹ - b) :=
    Multiset.map_congr rfl fun b _ => by field_simp
  rw [this, Multiset.prod_map_mul, e, Multiset.map_const', Multiset.prod_replicate, card_nth, mul_sub, ← mul_pow,
    mul_inv_cancel₀ hx, one_pow, mul_comm]

variable {F : Type} [Field F] [NumberField F]
theorem lo [Algebra F K] {v : Pl F} {w : Pl K} : w.under (𝓞 F) = v ↔ w.asIdeal.LiesOver v.asIdeal :=
  ⟨fun e => ⟨(congrArg (·.asIdeal) e).symm⟩, fun e => HeightOneSpectrum.ext e.over.symm⟩

theorem p1 (h : H) (R : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], IsTotallyReal K ∨ IsCMField K → R1 F K) :
    CuspidalFunctoriality.FunctionFormAutomorphicInduction F := by
  intro K _ _ _ hK N φ c
  obtain ⟨π, rfl, s, -⟩ := down h c
  obtain ⟨S, u, h1, h2⟩ := R K hK π
  obtain ⟨P, u', t⟩ := conv h S _ (((h.rk h.up h.rl F).2.2 K).1 π S h2)
  refine ⟨P, u' u, fun v hv T hT α hα => ⟨_, t v _ (h1 v fun w hw => ⟨?_, (s w _ (hα w ((hT w).2 (lo.1 hw)))).1⟩), ?_⟩⟩
  · exact Ideal.ramificationIdx_eq_one_iff.2 (hv _ w.isPrime (lo.1 hw))
  have : {w : Pl K | w.under (𝓞 F) = v} = ↑T := Set.ext fun w => lo.trans (hT w).symm
  rw [this, finsum_mem_coe_finset, CuspidalFunctoriality.euler, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_bind, Multiset.prod_bind, (s w _ (hα w hw)).2]
  exact congrArg _ (Multiset.map_congr rfl fun a _ => eul _ (Ideal.inertiaDeg_pos _ _) a)

theorem p6 (h : H) (R : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], IsTotallyReal K ∨ IsCMField K → R6 F K) :
    CuspidalFunctoriality.FunctionFormBaseChange F := by
  intro K _ _ _ hK N φ c
  obtain ⟨π, rfl, s, -⟩ := down h c
  obtain ⟨S, u, h1, h2⟩ := R K hK π
  obtain ⟨P, u', t⟩ := conv h S _ (((h.rk h.up h.rl F).2.2 K).2 π S h2)
  refine ⟨P, u' u, fun v w hw a ha => ?_⟩
  obtain rfl := lo.2 hw
  obtain ⟨p, rfl⟩ := s _ a ha
  exact t w _ (h1 w p)

theorem p2 (h : H) (R : R2 F) : CuspidalFunctoriality.FunctionFormTensorProductLift F := by
  intro a b φ φ' c c'
  obtain ⟨π, rfl, s, -, j, -⟩ := down h c
  obtain ⟨π', rfl, s', -, j', -⟩ := down h c'
  obtain ⟨S, h1, h2⟩ := R π π'
  obtain ⟨P, u', t⟩ := conv h S _ ((h.rk h.up h.rl F).1 π π' S h1)
  have k : ∀ v α β, CuspidalFunctoriality.Satake φ v α → CuspidalFunctoriality.Satake φ' v β → P.Sat v (CuspidalFunctoriality.tensor α β) := fun v α β ha hb => by
    obtain ⟨p, rfl⟩ := s _ _ ha
    obtain ⟨p', rfl⟩ := s' _ _ hb
    exact t v _ (h1 v p p')
  refine ⟨P, fun v α β γ ha hb hc => uniq h P hc (k v α β ha hb), fun ht => ⟨u' (h2 (ht.imp ?_ ?_)).1, k⟩⟩
  · exact fun e => (e.and ((h.rl h.up F).1 π).2.2).mono fun v hv => h.jc.2 F π v (j v hv.1) hv.2
  · exact fun e => (e.and ((h.rl h.up F).1 π').2.2).mono fun v hv => h.jc.2 F π' v (j' v hv.1) hv.2

theorem p4 (h : H) (R : R4 F) : CuspidalFunctoriality.FunctionFormSymmetricPowerLift F := by
  intro φ c k
  obtain ⟨π, e, s, -⟩ := down h c
  obtain ⟨S, u, h1, h2⟩ := R π e k
  obtain ⟨P, u', t⟩ := conv h S _ ((h.rk h.up h.rl F).2.1 π k S e h2)
  refine ⟨P, u' u, fun v x y ha => ?_⟩
  obtain ⟨p, e⟩ := s _ _ ha
  have := t v _ (h1 v y x p (e.trans (Multiset.pair_comm _ _)))
  simpa only [CuspidalFunctoriality.symmetricPowerMultiset, mul_comm] using this

theorem p3 (h : H) (R : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] (L : Type) [Field L] [NumberField L]
    [Algebra F L] [Algebra K L] [IsScalarTower F K L] [IsGalois F L], Group.IsSolvable (L ≃ₐ[F] L) → R3 K)
    (R' : R3' F) : CuspidalFunctoriality.FunctionFormTemperedness F := by
  refine ⟨fun a ha φ c => ?_, fun K _ _ _ hS a ha φ c => ?_, fun a _ φ c ⟨v, hv⟩ => ?_⟩
  · obtain ⟨π, rfl, -, t, -⟩ := down h c
    exact t (R F F inferInstance π ha)
  · have : Algebra.IsAlgebraic F (AlgebraicClosure K) := Algebra.IsAlgebraic.trans F K _
    have : IsAlgClosure F (AlgebraicClosure K) := ⟨inferInstance, inferInstance⟩
    have : NumberField (IntermediateField.normalClosure F K (AlgebraicClosure K)) := NumberField.of_module_finite F _
    have : IsGalois F (IntermediateField.normalClosure F K (AlgebraicClosure K)) := ⟨⟩
    obtain ⟨π, rfl, -, t, -⟩ := down h c
    exact t (R K _ hS π ha)
  · obtain ⟨π, -, s, t, -, j⟩ := down h c
    refine t (R' π ?_)
    rcases hv with hv | ⟨α, ha, hz⟩
    · exact .inr (.inl ⟨v, j v hv⟩)
    · obtain ⟨p, rfl⟩ := s _ _ ha
      exact .inl ⟨v, p, hz⟩

theorem p5 (h : H) (R : R5 F) : CuspidalFunctoriality.FunctionFormArtinAutomorphy F := by
  intro N ρ hc hN hI hS
  let ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ := ρ
  have hc' : Continuous ρ' := hc
  obtain ⟨π, e, hs, -⟩ := R N ρ' hc' hN hI fun c ι hh => by
    obtain ⟨u, hu⟩ := hS c ⟨ι, hh⟩
    refine ⟨u, ?_⟩
    have : ρ' c = _ := hu
    rw [this]
    change Matrix.scalar (Fin N) (u : ℂ) = _
    rw [scalar_apply, smul_one_eq_diagonal]
  obtain ⟨⟨m, hm, φ, hφ⟩, e', fs, -⟩ := h.up F π
  obtain rfl : m = N := e'.trans e
  have c : CuspidalFunctoriality.IsCuspForm φ := (h.b1 F _ _).2.2 ⟨hm, hφ, ((h.rl h.up F).1 π).2.2.mono fun v hv => ⟨_, fs v hv⟩⟩
  refine ⟨φ, c, fun v Q hQ hv hi σ hσ => self h c ?_⟩
  obtain ⟨p, e⟩ := hs v Q σ hQ hv.over.symm (fun s hs => hi s hs) fun x => by
    rw [hv.over, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact hσ x
  exact e ▸ fs v p
end CuspFormClausesFromReps
open CuspFormClausesFromReps in
theorem bB3 : FunctionFormOfClauses := fun b1 b2 sm cl cg jc dn up us rl rk R F _ _ _ =>
  have h : H := ⟨b1, b2, sm, cl, cg, jc, dn, up, us, rl, rk⟩
  have ⟨c2, c3, c4, c5, r⟩ := R F
  ⟨p1 h fun K _ _ _ hK => ((r K).2 hK).1, p2 h c2, p3 h (fun K _ _ _ => (r K).1) c3, p4 h c4, p5 h c5,
    p6 h fun K _ _ _ hK => ((r K).2 hK).2⟩
end RamanujanSelberg
