import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AnalyticProperties.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Composition

open NumberField Filter Complex RamanujanSelberg Matrix
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic)
open GeneralLinearForms.Local (Has lr LocalRootRules)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Analytic
variable {K : Type} [Field K] [NumberField K]

theorem hasPoles {a : Sys K} {T} (h : LFunctionPoles₂.Partial a T) : HasPoles a T :=
  ⟨h.primes, h.bounded, fun S b => have ⟨L, F, o⟩ := h.order S b
    ⟨L, fun s hs => by simpa only [LFunctionPoles₂.CompleteLFunctionPoles.factor_eq] using F.1 s hs, fun s hs => ⟨F.2 s hs, F.3 s hs, F.4 s hs⟩, o⟩⟩

theorem count_one {a b : Sys K} {T} (o : LFunctionPoles₂.OnePole a b T) (u : ℝ) : T.count u = if DualTwist a b u then 1 else 0 := by
  split_ifs with h
  · exact le_antisymm ((Multiset.count_le_card u T).trans o.1) (Multiset.one_le_count_iff_mem.2 ((o.2 u).2 h))
  · exact Multiset.count_eq_zero.2 fun m => h ((o.2 u).1 m)

theorem law_iff {s : ℕ} {n : Fin s → ℕ} {a : Fin s → Sys K} {t} {Γ : Subgroup (∀ i, ComplexUnitaryGroup₂ (n i))} : HasLaw a t Γ ↔ ST.LawIn n (fun i => ST.tw (a i) (t i)) Γ :=
  and_congr_right' (exists_congr fun _ => and_congr (by simp only [← Sato.exp_neg_log_absNorm_eq_wave]; rfl) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩)

theorem orders {A C P} (ru : LFunctionPoles₂.Rules (K := K) A C P) {s m : ℕ} {n : Fin s → ℕ} {a : Fin s → Sys K} {t} {Γ : Subgroup (∀ i, ComplexUnitaryGroup₂ (n i))} (h : ∀ i, A (a i)) (l : HasLaw a t Γ)
    (r : UnitaryRep (∀ i, ComplexUnitaryGroup₂ (n i)) m) (U : Pl K → ∀ i, ComplexUnitaryGroup₂ (n i)) (hU : ∀ᶠ v in cofinite, ∀ i, unitaryMatrixEigenvalues (U v i) = a i v) : ∃ T, P (fun v => unitaryMatrixEigenvalues (r (U v))) T ∧ Orders t Γ r (T.count ·) := by
  obtain ⟨z, hz, po⟩ := ru.lifts _ n a t Γ h (law_iff.1 l)
  obtain ⟨T, c, ct, x⟩ := po m r U hU
  refine ⟨T, c, fun u => (ct u).trans ?_, fun h => (x h).imp fun u₀ y => ⟨y.1, fun u => ?_⟩⟩
  · refine congrArg (Set.finrank ℂ) (Set.ext fun y => and_congr_right fun _ => forall_congr' fun b => ⟨fun k z' h' => ?_, fun k => k _ (hz b)⟩)
    rwa [show z' = z b from funext fun i => Subtype.ext ((h' i).trans (hz b i).symm)]
  · rw [y.2]
    exact (Multiset.count_replicate ..).trans (if_congr eq_comm rfl rfl)

variable (k : GoodField₂.GoodFieldProperties K) (api : LocalRootRules K) (ru : LFunctionPoles₂.Rules (K := K) IsWeaklyAutomorphic (fun a => ∃ (f : Form K) (S : Finset (Pl K)), Par f S a) LFunctionPoles₂.Complete)

include ru in
theorem pairPole : PairPole K := fun f g S a b hf hg => by
  obtain ⟨T, ⟨P, -⟩, o⟩ := ru.pairs a b ⟨f, S, hf⟩ ⟨g, S, hg⟩
  obtain ⟨F, h, m, ord⟩ := (hasPoles P).order S fun v hv z hz => by
    simp only [ten, Multiset.mem_bind, Multiset.mem_map] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    rw [norm_mul, (GeneralLinearForms.main.1.2 K).1 f v _ (hf v hv) x hx, (GeneralLinearForms.main.1.2 K).1 g v _ (hg v hv) y hy, mul_one]
  refine ⟨F, fun s hs => (m s hs).1, h, ?_⟩
  have ord := ord 0
  simp only [ofReal_zero, zero_mul, add_zero, count_one o, DualTwist, expImaginaryMul₂, Complex.exp_zero, mul_one] at ord
  rw [ord]
  split_ifs <;> rfl

include k
theorem par (π : CuspidalRep K) : ∃ (f : Form K) (S : Finset (Pl K)), Par f S π.roots :=
  ⟨π.form, (eventually_cofinite.1 ((Sum.of_form k.level π _).2 .rfl)).toFinset, fun v h => by simpa using h⟩

theorem pole_eq {P : Isobaric K} {γ T} (c : LFunctionPoles₂.Complete γ T) (e : P.roots =ᶠ[cofinite] γ) (u) : T.count u = P.isobaricPoleOrder u :=
  have ⟨_, _, _, _, w⟩ := c
  k.sum.pole P _ _ _ e w u

theorem sat (π : CuspidalRep K) : ∀ᶠ v in cofinite, Satake {π} v (π.roots v) ∧ (π.roots v).card = π.n ∧ ∀ z ∈ π.roots v, ‖z‖ = 1 :=
  (Sato.good k.level π).mono fun v h => ⟨h.2, h.1.1, (GeneralLinearForms.main.1.2 K).1 π.form v _ h.1⟩

include ru
include api in
theorem incomplete (P : Isobaric K) (T : Multiset ℝ) (h : ∀ u, T.count u = P.isobaricPoleOrder u) (a) (e : P.roots =ᶠ[cofinite] a) : HasPoles a T := by
  obtain ⟨T', c, -⟩ := ru.ex a (api.sat _ _ (Sum.has k.level k.shift P e)).1
  obtain rfl : T = T' := Multiset.ext.2 fun u => (h u).trans (pole_eq k c e u).symm
  exact hasPoles c.1

theorem pairs (π π' : CuspidalRep K) (u u' : ℝ) (h : DualTwist π.roots π'.roots u) (h' : DualTwist π.roots π'.roots u') : u = u' := by
  obtain ⟨T, -, c, o⟩ := ru.pairs _ _ (par k π) (par k π')
  have m := (o u).2 h
  obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 (le_antisymm c (Multiset.card_pos_iff_exists_mem.2 ⟨u, m⟩))
  exact (Multiset.mem_singleton.1 m).trans (Multiset.mem_singleton.1 ((o u').2 h')).symm

include api in
theorem squares (π η : CuspidalRep K) (u : ℝ) (n : η.n = 1) :
    (tensor (symPow 2 π) {η}).isobaricPoleOrder u + (tensor (altPow 2 π) {η}).isobaricPoleOrder u = if DualTwist π.roots (tensor {π} {η}).roots u then 1 else 0 := by
  have e : ∀ᶠ v in cofinite, Satake {η} v {(η.roots v).prod} := (sat k η).mono fun v h => by
    obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 (h.2.1.trans n)
    simpa only [hz, Multiset.prod_singleton] using h.1
  have t {P : Isobaric K} {a : Sys K} (h : ∀ᶠ v in cofinite, Satake P v (a v)) : (tensor P {η}).roots =ᶠ[cofinite] SatakeSystemBackground.tw a fun v => (η.roots v).prod :=
    (h.and e).mono fun v x => (k.lifts.of_tensor _ _ v _ _ x.1 x.2).2.trans (by simp [ten, SatakeSystemBackground.tw, Multiset.bind_singleton])
  obtain ⟨T, T', c, c', o⟩ := ru.squares π.roots (fun v => (η.roots v).prod) (par k π) (api.sat _ _ (Sum.has k.level k.shift {η} (e.mono fun v h => h.2))).1
  rw [← pole_eq k c (t ((sat k π).mono fun v h => (k.lifts.of_powers π 2 v _ h.1).1)), ← pole_eq k c' (t ((sat k π).mono fun v h => (k.lifts.of_powers π 2 v _ h.1).2)),
    ← Multiset.count_add, count_one o]
  exact if_congr (eventually_congr ((t ((sat k π).mono fun v h => h.1)).mono fun v h => by rw [h])) rfl rfl

theorem adjoint (π : CuspidalRep K) : ∃ P : Isobaric K, tensorDual₂ π = one K + P ∧ ∀ u, P.isobaricPoleOrder u = 0 := by
  have c := ru.adjoint _ (par k π)
  have e := k.sum.ex _ c.2.1
  refine ⟨_, k.sum.foundations.unique _ _ ?_, fun u => (pole_eq k c e u).symm⟩
  filter_upwards [e, sat k π] with v e h
  rw [Sum.roots_add, Pi.add_apply, e, (k.lifts.of_one v).2, tensorDual₂, (k.lifts.of_tensor _ _ v _ _ h.1 (k.lifts.of_dual _ v _ h.1)).2, Multiset.singleton_add]
  refine (Multiset.cons_erase ?_).symm
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (h.2.1 ▸ π.pos)
  exact Multiset.mem_bind.2 ⟨z, hz, Multiset.mem_map.2 ⟨conj z, Multiset.mem_map_of_mem _ hz, by rw [mul_conj', h.2.2 z hz]; simp⟩⟩

theorem lifts (s : ℕ) (P : Fin s → Isobaric K) (n : Fin s → ℕ) (t : Fin s → ℝ) (Γ : Subgroup (∀ i, ComplexUnitaryGroup₂ (n i))) (l : HasLaw (fun i => (P i).roots) t Γ)
    (m : ℕ) (r : UnitaryRep (∀ i, ComplexUnitaryGroup₂ (n i)) m) (U : Pl K → ∀ i, ComplexUnitaryGroup₂ (n i)) (hU : ∀ᶠ v in cofinite, ∀ i, unitaryMatrixEigenvalues (U v i) = (P i).roots v) :
      ∃ Q : Isobaric K, (∀ᶠ v in cofinite, Q.roots v = unitaryMatrixEigenvalues (r (U v))) ∧ Orders t Γ r Q.isobaricPoleOrder := by
  obtain ⟨T, c, o⟩ := orders ru (fun i => (k.sum.has _).2.1) l r U hU
  have e := k.sum.ex _ c.2.1
  exact ⟨_, e, funext (pole_eq k c e) ▸ o⟩

omit ru in
theorem artin (r : Artin K) (P) (h : r.Gives P) (s : Simple fun σ => (r.ρ σ).val) (n : r.ρ ≠ 1) : ∃ μ Λ, IsCompletion P μ 0 Λ := by
  obtain ⟨μ, T, Λ, c, -⟩ := k.completed P
  let V : Submodule ℂ (Fin r.d → ℂ) := ⨅ σ, LinearMap.eqLocus (r.ρ σ).val.mulVecLin LinearMap.id
  have m (x) : x ∈ V ↔ ∀ σ, (r.ρ σ).val *ᵥ x = x := by simp [V]
  have b : V = ⊥ := (s.2 V fun σ x hx => ((m x).1 hx σ).symm ▸ hx).resolve_right fun t => n <| MonoidHom.ext fun σ => Subtype.ext <|
    toLin'.injective (LinearMap.ext fun x => by simpa using (m x).1 (t ▸ Submodule.mem_top) σ)
  obtain rfl : T = 0 := Multiset.ext.2 fun u => by
    rw [c.poles, h.poles, fixedDim, show {x | ∀ σ, (r.ρ σ).val *ᵥ x = x} = (V : Set _) from Set.ext fun x => (m x).symm, Set.finrank, Submodule.span_eq, b]
    simp
  exact ⟨μ, Λ, c⟩

end GeneralLinearForms.MainStatements₂.Analytic
