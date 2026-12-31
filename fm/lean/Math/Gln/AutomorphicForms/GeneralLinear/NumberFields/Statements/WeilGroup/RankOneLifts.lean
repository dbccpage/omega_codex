import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Main

open NumberField Filter RamanujanSelberg Matrix Topology
open GaussianFoundations.Motives (Qbar)
open Automorphic.Curve (extend)
open QuaternionForms (WeilGroup)
open SemidirectProduct (inl inr)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GoodFieldModel.WeilGroup₄
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N]

section
open GeneralLinearForms.Local.Well hiding isChar
open GeneralLinearForms.GoodFieldModel.Well
theorem sph {M : Model} (h : GoodFieldModelHypotheses M) {γ : Sys K} (wa : IsWeaklyAutomorphic γ) (o : IsGoodFieldOrRankOne γ) : ∃ Y, Has Y γ ∧ ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v, PlaceOf t v → ∀ a, Y.HasIsobaricSatakeParameters v a ↔ Unr t v (M.fam t γ) a := by
  obtain ⟨A, -, T, L⟩ := h.rules K
  obtain ⟨Y, hY, full⟩ := A.full γ wa
  obtain ⟨φ, hφ⟩ := (M.aut K γ).1 ⟨wa, o⟩
  refine ⟨Y, hY, fun p t v hv a => ⟨h.good K Y γ hY o p t v a hv, fun k => ?_⟩⟩
  obtain ⟨dg, s⟩ := ((h.named K).2 p t).2 v hv
  simp only [h.well K φ γ hφ] at k
  obtain ⟨rfl, c, n⟩ := UnramifiedCriterion.roots ((L p).1.isOpen t).1 dg (isChar (L p).1 t (T.dim φ γ Y hφ hY).1) (s φ γ hφ) k
  exact (full v).2 c n
end

section
open GeneralLinearForms.GoodFieldModel.LLifts
open GeneralLinearForms.Twisted.Par (right_pow trace_conj)
structure Global (M : Model) (D : Datum K N) where
  P : M.H K →* D.L
  y₀ : M.Z
  y : ∀ i, D.X i → M.Z
  ψ : ∀ i, C(M.H (D.E i), ℂ)
  hy₀ : ∀ a, M.gal y₀ (M.ε K a) = M.ε N (algebraMap K N a)
  hy : ∀ i x a, M.gal (y i x) (M.ε _ a) = M.ε N (D.em i x a)
  tr : ∀ i, M.Tr (ψ i) (D.δ i)
  right : ∀ u a, M.ε N ((P u).right a) = M.gal (y₀ * u * y₀⁻¹) (M.ε N a)
  left : ∀ u i x, (P u).right • x = x → ((P u).left i x).val.trace = extend (ψ i) ((y i x)⁻¹ * (y₀ * u * y₀⁻¹) * y i x)
  cont : Continuous fun u => (P u).left
  sys : ∀ m (r : D.L →* UnitaryMatrixGroup₂ m), IsContinuousOnDual r → GoodField K ∨ m = 1 → ∃ φ γ, M.Tr φ γ ∧ ∀ u, φ u = (r (P u)).val.trace

theorem exists_global [IsGalois K N] (M : Model) (R : M.Rules) (D : Datum K N) (ok : ∀ i, IsGoodFieldOrRankOne (D.δ i)) : Nonempty (Global M D) := by
  obtain ⟨s, hs⟩ := Par.exists_gal (K := K) (N := N) M
  set y₀ := y M ((M.ε N).comp (algebraMap K N))
  choose ψ tψ using fun i => (M.aut (D.E i) _).1 ⟨((R (D.E i)).1.sat _ _ (D.has i)).1, ok i⟩
  choose ρ cρ eρ using fun i => Automorphic.isChar_iff.1 ((R (D.E i)).2.2.1.dim _ _ _ (tψ i) (D.has i)).1
  let Y : ∀ i, D.X i → M.Z := fun i x => y M ((M.ε N).comp (D.em i x))
  let k : ∀ i, D.X i → M.H K → M.H (D.E i) := fun i x u => ⟨(Y i x)⁻¹ * (y₀ * u * y₀⁻¹) * Y i ((s u)⁻¹ • x), (mem M ..).2 fun a => by
    rw [RingHom.comp_apply, ← hs, ← D.embeddingEquivariant, smul_inv_smul]; rfl⟩
  have k_mul : ∀ i x u v, k i x (u * v) = k i x u * k i ((s u)⁻¹ • x) v := fun i x u v => Subtype.ext <| by
    simp only [k, map_mul, Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, _root_.mul_inv_rev, mul_smul]
  let P : M.H K →* D.L := .mk' (fun u => ⟨fun i x => ρ i (k i x u), s u⟩) fun u v =>
    SemidirectProduct.ext (funext₂ fun i x => (congrArg (ρ i) (k_mul i x u v)).trans (map_mul ..)) (map_mul ..)
  have lc : IsLocallyConstant s := IsLocallyConstant.iff_isOpen_fiber.2 fun τ => by
    convert (isOpen M ((M.ε N).comp (τ : N →+* N)) (M.ε N)).preimage (f := fun u : M.H K => y₀ * u * y₀⁻¹) (by fun_prop) using 1
    exact Set.ext fun u => AlgEquiv.ext_iff.trans (forall_congr' fun a => by rw [← hs]; exact (M.ε N).injective.eq_iff.symm)
  have cl' : Continuous fun u => (P u).left := continuous_pi fun i => continuous_pi fun x => (cρ i).comp <|
    Continuous.subtype_mk (Continuous.mul (by fun_prop) (lc.comp fun τ => Y i (τ⁻¹ • x)).continuous) _
  refine ⟨P, y₀, Y, ψ, gal_y M _, fun i x => gal_y M _, tψ, hs, fun u i x h => ?_, cl', fun m r cr gK => ?_⟩
  · have e : (k i x u).1 = (Y i x)⁻¹ * (y₀ * u * y₀⁻¹) * Y i x := by
      simp only [k]; rw [inv_smul_eq_iff.2 (show x = s u • x from h.symm)]
    rw [← e]
    exact (eρ ..).trans (by simp only [extend, (k i x u).2, dite_true])
  · have cP : Continuous (r.comp P) := by
      convert (cr.comp cl').mul (lc.comp fun τ => r (.inr τ)).continuous using 1
      exact funext fun u => (congrArg r (SemidirectProduct.inl_left_mul_inr_right (P u)).symm).trans (map_mul ..)
    let φ : C(M.H K, ℂ) := ⟨fun u => (r (P u)).val.trace, (continuous_subtype_val.comp cP).matrix_trace⟩
    obtain ⟨γ, tφ⟩ := M.sys K φ m (Automorphic.isChar_iff.2 ⟨r.comp P, cP, fun _ => rfl⟩) gK
    exact ⟨φ, γ, tφ, fun _ => rfl⟩

variable {M : Model} {D : Datum K N} (G : Global M D)

theorem Global.cy (z g : M.Z) (h : (z * G.y₀)⁻¹ * g * (z * G.y₀) ∈ M.H K) (i) (x : D.X i) (k : ℕ) (hx : (G.P ⟨_, h⟩).right ^ k • x = x) :
    Twisted.cycleEntryTrace (G.P ⟨_, h⟩) i x k = extend (G.ψ i) ((z * G.y i x)⁻¹ * g ^ k * (z * G.y i x)) := by
  rw [← right_pow, ← map_pow] at hx
  rw [Twisted.cycleEntryTrace, ← map_pow, G.left _ i x hx, SubgroupClass.coe_pow, show ((z * G.y₀)⁻¹ * g * (z * G.y₀)) ^ k = (z * G.y₀)⁻¹ * g ^ k * (z * G.y₀) by simpa only [inv_inv] using conj_pow (a := (z * G.y₀)⁻¹)]
  congr 1; simp [mul_assoc]

theorem Global.gal (z g : M.Z) (h : (z * G.y₀)⁻¹ * g * (z * G.y₀) ∈ M.H K) (a : N) :
    M.gal z (M.ε N ((G.P ⟨_, h⟩).right a)) = M.gal (g * z) (M.ε N a) := by
  rw [G.right, ← AlgEquiv.mul_apply, ← map_mul]
  congr 2; simp [mul_assoc]

theorem Global.exact (wr : WreathRulesAndCycleRepresentatives) (w : M.Well) {m} (r : D.L →* UnitaryMatrixGroup₂ m) {φ γ} (tφ : M.Tr φ γ) (eφ : ∀ u, φ u = (r (G.P u)).val.trace) : D.Exact M.fam r γ := fun p t => by
  obtain ⟨z, hz⟩ := Rules.ex M N p t
  have a₀ : M.GivesPadicEmbedding (z * G.y₀) (t.comp (algebraMap K N)) := fun a => by rw [map_mul, AlgEquiv.mul_apply, G.hy₀, hz]; rfl
  have a : ∀ i x, M.GivesPadicEmbedding (z * G.y i x) (t.comp (D.em i x)) := fun i x a => by rw [map_mul, AlgEquiv.mul_apply, G.hy, hz]; rfl
  let J : CompletionLanglandsSubgroup (t.comp (algebraMap K N)) →* M.H K := .mk' (fun g => ⟨_, (Rules.mem a₀ g).2 g.2⟩) fun g h => Subtype.ext (by simp [mul_assoc])
  have v : ∀ g : CompletionLanglandsSubgroup (t.comp (algebraMap K N)), D.Value M.fam t g.1 (G.P (J g)) := fun g => ⟨fun b => by
      rw [← hz, ← hz, ← M.usual, ← AlgEquiv.mul_apply, ← map_mul]; exact congrArg _ (G.gal z _ _ b),
    fun i x k h => by
      beta_reduce
      rw [w _ _ _ (G.tr i), Rules.eq (a i x) (G.tr i).1.choose_spec.map_conj, map_pow]; exact G.cy z _ _ i x k h⟩
  refine ⟨⟨G.P.comp J, v⟩, fun g A hA => ?_⟩
  have hg : g ∈ CompletionLanglandsSubgroup (t.comp (algebraMap K N)) := Subgroup.mem_iInf.2 fun b => (hA.1 _).symm.trans (congrArg t (A.right.commutes b))
  have e : (G.P (J ⟨g, hg⟩)).right = A.right := AlgEquiv.ext fun b => t.injective (((v ⟨g, hg⟩).1 b).trans (hA.1 b).symm)
  beta_reduce
  rw [← trace_conj r ((wr.1 ..).conj _ _ e fun i x k h => ((v ⟨g, hg⟩).2 i x k h).trans (hA.2 i x k (e ▸ h)).symm), ← eφ, w _ _ _ tφ,
    Rules.eq a₀ tφ.1.choose_spec.map_conj]
  exact dite_eq_left (J ⟨g, hg⟩).2
end

def Always (P : ∀ {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N], Datum K N → Prop) : Prop :=
  ∀ (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N), (∀ i, IsGoodFieldOrRankOne (D.δ i)) → P D
def Bridge (R : Family) : Prop := Always fun {K N} _ _ _ _ _ D => ∀ (p : Nat.Primes) (t : N →+* PadicAlgCl p) Q a (j : ℕ) (g : LG p) (G : D.L), PlaceOf t Q → D.Good Q a →
  WeilGroup.deg g.1 = primeDegreeK (Q.under (𝓞 K)) * j → ActsAs₂ t g G.right → (D.Value R t g G ↔ D.Cls Q a j G)

theorem par {M : Model} (h : GoodFieldModelHypotheses M) : Always fun {K N} _ _ _ _ _ D => ∀ (m : ℕ) (r : D.L →* UnitaryMatrixGroup₂ m), IsContinuousOnDual r → GoodField K ∨ m = 1 → ∃ γ, IsWeaklyAutomorphic γ ∧ IsGoodFieldOrRankOne γ ∧ D.Exact M.fam r γ :=
  fun K N _ _ _ _ _ _ D ok m r cr gK => by
  obtain ⟨G⟩ := exists_global M h.rules D ok
  obtain ⟨φ, γ, tφ, eφ⟩ := G.sys m r cr gK
  exact ⟨γ, ((M.aut K γ).2 ⟨φ, tφ⟩).1, tφ.2.2, G.exact wreathRulesAndCycleRepresentatives_holds h.well r tφ eφ⟩

section
open GeneralLinearForms.Twisted.Cls (lies_pow mem_embeddingStabilizer_comp fr_iff)
theorem bridge {M : Model} (h : GoodFieldModelHypotheses M) : Bridge M.fam := by
  have dec := Twisted.s_dec
  intro K N _ _ _ _ _ _ D ok p t Q a j g G hQ good dg lies
  have key : ∀ i (x : D.X i) (k : ℕ), G.right ^ k • x = x → ∃ e₀ : ℕ, (∀ e, placeAbsNorm₂ (Q.under (𝓞 K)) ^ (j * k) = placeAbsNorm₂ (below (D.em i x) Q) ^ e ↔ e = e₀) ∧
      M.fam (t.comp (D.em i x)) (D.δ i) (g ^ k) = FunctorialLifts₂.ps e₀ (a i x) := fun i x k hx => by
    have m : g ^ k ∈ CompletionLanglandsSubgroup (t.comp (D.em i x)) := mem_embeddingStabilizer_comp (lies_pow lies k) fun y => by rw [← D.embeddingEquivariant, hx]
    let := (D.em i x).toAlgebra
    obtain ⟨pl, nw⟩ : PlaceOf (t.comp (D.em i x)) (below (D.em i x) Q) ∧ placeAbsNorm₂ (below (D.em i x) Q) = (p : ℕ) ^ primeDegreeK (below (D.em i x) Q) :=
      ⟨(dec (D.E i) N p t Q hQ).1, (dec (D.E i) N p t Q hQ).2.1⟩
    have dk : WeilGroup.deg (g ^ k).1 = (primeDegreeK (Q.under (𝓞 K)) * (j * k) : ℕ) := by
      rw [Prod.pow_fst, QuaternionForms.Local.Fields.deg_pow, dg]; push_cast; ring
    have dv := (((h.named (D.E i)).2 p _).2 _ pl).1.1 _ m
    rw [dk, Int.natCast_dvd_natCast] at dv
    obtain ⟨e₀, he⟩ := dv
    refine ⟨e₀, fun e => ?_, h.good _ _ _ (D.has i) (ok i) p _ _ _ pl (good i x) _ m e₀ (by rw [dk, he, Nat.cast_mul])⟩
    rw [nw, (dec K N p t Q hQ).2.1, ← pow_mul, ← pow_mul, he, Nat.pow_right_inj p.2.one_lt, Nat.mul_right_inj (Well.deg_pos _).ne', eq_comm]
  constructor
  · refine fun v => ⟨(fr_iff dec hQ j).2 ⟨g, dg, lies⟩, fun i x k e hx he => ?_⟩
    obtain ⟨e₀, u, f⟩ := key i x k hx
    exact (v.2 i x k hx).trans ((u e).1 he ▸ f)
  · refine fun c => ⟨lies, fun i x k hx => ?_⟩
    obtain ⟨e₀, u, f⟩ := key i x k hx
    exact (c.2 i x k e₀ hx ((u _).2 rfl)).trans f.symm

theorem cls {M : Model} (h : GoodFieldModelHypotheses M) : Always fun D => D.Classes := by
  have wr := wreathRulesAndCycleRepresentatives_holds
  have dec := Twisted.s_dec
  have gl := par h
  have br := bridge h
  refine fun K N _ _ _ _ _ _ D ok => ⟨fun Q a j σ good fr => ?_, fun Q a j G G' good c c' e => ?_, fun Q a j G k c => ?_, ?_⟩
  · obtain ⟨p, t, hQ⟩ := (h.named N).1 Q
    obtain ⟨g, dg, lies⟩ := (fr_iff dec hQ j).1 fr
    obtain ⟨γ, -, -, ex⟩ := gl K N D ok 1 1 continuous_const (.inr rfl)
    obtain ⟨l, hl⟩ := (ex p t).1
    have v := hl ⟨g, mem_embeddingStabilizer_comp lies σ.commutes⟩
    exact ⟨_, (br K N D ok p t Q a j g _ hQ good dg v.1).1 v, AlgEquiv.ext fun y => t.injective ((v.1 y).trans (lies y).symm)⟩
  · obtain ⟨p, t, hQ⟩ := (h.named N).1 Q
    obtain ⟨g, dg, lies⟩ := (fr_iff dec hQ j).1 c.1
    have v := (br K N D ok p t Q a j g G hQ good dg lies).2 c
    have v' := (br K N D ok p t Q a j g G' hQ good dg (e ▸ lies)).2 c'
    exact (wr.1 _ _ _ _).conj G G' e fun i x k hx => (v.2 i x k hx).trans (v'.2 i x k (e ▸ hx)).symm
  · have r : (G ^ k).right = G.right ^ k := map_pow SemidirectProduct.rightHom G k
    refine ⟨?_, fun i x k' e hx he => ?_⟩
    · rw [r, pow_mul]
      exact (s_fr K N).pow Q _ _ k (pow_pos (Nat.pos_of_ne_zero fun z => (Q.under (𝓞 K)).ne_bot (Ideal.absNorm_eq_zero_iff.1 z)) j) c.1
    · rw [r, ← pow_mul] at hx
      rw [cycleEntryTrace, ← pow_mul]
      exact c.2 i x (k * k') e hx (by rw [← he, mul_assoc])
  · have ev : ∀ᶠ Q : Pl N in cofinite, D.Good Q fun i x => D.δ i (below (D.em i x) Q) := eventually_all.2 fun i => eventually_all.2 fun x => by
      let := (D.em i x).toAlgebra
      obtain ⟨T, hT⟩ := (numberFieldPlaces_aux_holds (D.E i) N).1 (eventually_cofinite.1 (D.has i).2).toFinset
      filter_upwards [T.eventually_cofinite_notMem] with Q hQ
      rw [hT, Set.Finite.mem_toFinset, Set.mem_ofPred, not_not] at hQ
      exact hQ
    filter_upwards [((eventually_cofinite.1 ev).image fun Q => Q.under (𝓞 K)).eventually_cofinite_notMem, (s_fr K N).unr] with v hv un Q hQ
    exact ⟨not_not.1 fun n => hv ⟨Q, n, hQ⟩, un Q hQ⟩
end

open GeneralLinearForms.Twisted.AsaiFrobeniusLemmas in
theorem sat {M : Model} (liftingCondition : GoodFieldModelHypotheses M) : Always fun D => ∀ (m : ℕ) (r : D.L →* UnitaryMatrixGroup₂ m) γ, IsWeaklyAutomorphic γ → IsGoodFieldOrRankOne γ → D.Exact M.fam r γ → ∃ Y, Has Y γ ∧ D.SatLift r Y := by
  have dec := Twisted.s_dec
  have br := bridge liftingCondition
  intro K N _ _ _ _ _ _ D ok m r γ wa o ex
  obtain ⟨Y, hY, sph⟩ := sph liftingCondition wa o
  refine ⟨Y, hY, fun Q a G good cls => ?_⟩
  obtain ⟨p, t, ht⟩ := (liftingCondition.named N).1 Q
  obtain ⟨⟨l, hl⟩, ex⟩ := ex p t
  replace sph := sph p _ _ (dec K N p t Q ht).1
  beta_reduce at ex
  have zero : ∀ (g : LG p) τ, WeilGroup.deg g.1 = 0 → ActsAs₂ t g τ → M.fam (t.comp (algebraMap K N)) γ g = (r (inr τ)).val.trace := fun g τ d h => by
    refine ex g _ ((br K N D ok p t Q a 0 g (inr τ) ht good (by simpa using d) h).2 ⟨(fr_iff dec ht τ 0).2 ⟨g, by simpa using d, h⟩, fun i x k e _ he => ?_⟩)
    obtain rfl : e = 0 := by simpa [(one_lt _).ne'] using he.symm
    rw [cycleEntryTrace, ← map_pow, SemidirectProduct.left_inr]
    simp [FunctorialLifts₂.ps, card (good i x)]
  have back : (∀ τ : Gal(N/K), IsFr Q 1 τ → r (inr τ) = 1) → Y.HasIsobaricSatakeParameters (Q.under (𝓞 K)) (r G).val.charpoly.roots := fun k => (sph _).2 fun g hg j d => by
    obtain ⟨g₁, d₁, h₁⟩ := (fr_iff dec ht _ 1).1 cls.1
    have v := value_pow ((br K N D ok p t Q a 1 g₁ G ht good d₁ h₁).2 cls) j
    lift g to CompletionLanglandsSubgroup (t.comp (algebraMap K N)) using hg
    lift g₁ to CompletionLanglandsSubgroup (t.comp (algebraMap K N)) using lies_mem h₁
    have d₀ : WeilGroup.deg ((g₁ ^ j)⁻¹ * g).1.1 = 0 := by
      have e : WeilGroup.deg (g₁ ^ j).1.1 + WeilGroup.deg ((g₁ ^ j)⁻¹ * g).1.1 = WeilGroup.deg (g₁ ^ j * ((g₁ ^ j)⁻¹ * g)).1.1 := rfl
      rw [mul_inv_cancel_left, d, Good.deg_pow (by simpa using d₁)] at e
      simpa using e
    have o : r (l ((g₁ ^ j)⁻¹ * g)) = 1 := ArtinRepresentations₂.eq_one_of_trace _ (by
      rw [← ex _ _ (hl _), zero _ _ d₀ (hl _).1, k _ (by simpa using (fr_iff dec ht _ 0).2 ⟨_, d₀.trans (by simp), (hl _).1⟩)]
      simp)
    rw [ex _ _ (hl g), ← mul_inv_cancel_left (g₁ ^ j) g, map_mul, map_mul, o, mul_one, ← ex _ _ (hl _), Subgroup.coe_pow, ex _ _ v, map_pow, ← uni_pow]
    rfl
  refine fun b => ⟨fun h => ?_, fun ⟨e, k⟩ => e ▸ back k⟩
  have k : ∀ τ : Gal(N/K), IsFr Q 1 τ → r (inr τ) = 1 := fun τ hτ => by
    obtain ⟨g, d, hg⟩ := (fr_iff dec ht τ 0).1 (by simpa using hτ)
    refine ArtinRepresentations₂.eq_one_of_trace _ ?_
    rw [← zero g τ (by simpa using d) hg, (sph b).1 h g (lies_mem hg) 0 d, ← (sph b).1 h 1 (Subgroup.one_mem _) 0 (by simp),
      zero 1 1 (by simp) fun y => by simp]
    simp
  have A := ((liftingCondition.rules K).1.sat Y γ hY).2
  exact ⟨(A _ _ h).symm.trans (A _ _ (back k)), k⟩

end GeneralLinearForms.GoodFieldModel.WeilGroup₄
