import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part03
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Statement
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part05


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.M
open Matrix Module AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas.D Multiplicative
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology

section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {W : GermWeightData p G} (X : FdAtEveryPrime p W)
variable [IsTopologicalGroup G]

theorem order_le_four_and_order_eq_atEveryPrime (ch : ZeroLocusAndDegreeAtOneAtEveryPrime) (ni : X.LayerChainCondition) {δ} {f q : padicIntMvPowerSeries p X.h} (f0 : f ≠ 0) (q0 : q ≠ 0) (pv : K.IsPrimitiveVector₂ δ) (sl : K.IsSlotTensor X.ρ X.d ![true, false, true, false] δ)
    (h : ∀ e, (X.u e ^ 2 * X.σ e f * q) • K.ac ![true, false, true, false] (X.J e) *ᵥ (X.σ e ∘ δ) = (1 ^ 2 * f * X.σ e q) • δ) : K.od X.φ δ ≤ 4 ∧ (X.φ f).order = (X.φ q).order := by
  have A : ∀ e, (X.σ e f * q) • X.A ![true, false, true, false] e *ᵥ (X.σ e ∘ δ) = (f * X.σ e q) • δ := fun e => by
    have := h e
    rw [one_pow, one_mul] at this
    rw [← this, FdAtEveryPrime.A, show (Finset.univ.filter fun x : Fin 4 => ![true, false, true, false] x = false).card = 2 by decide, smul_mulVec, smul_smul, mul_comm, mul_assoc]
  obtain ⟨od, c, ml, -, -, z⟩ := ch p G W X 4 _ δ ni sl pv fun e => ⟨_, mul_ne_zero ((map_ne_zero_iff _ (X.σ e).injective).2 f0) q0, _, A e⟩
  refine ⟨od.le, ?_⟩
  have := z f f0 q q0 fun e => by
    have a := A e
    rw [(ml.2 e).1, smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at a
    refine a.elim (fun a => by linear_combination a) fun a => (not_isUnit_zero (pv 0 fun s => by simp [a])).elim
  have fi : ∀ f ≠ 0, (X.φ f).order ≠ ⊤ := fun f h => by
    rw [Ne, MvPowerSeries.order_eq_top_iff]
    exact fun e => h (MvPowerSeries.ext fun d => injective_padicInt_to_padicComplex₂ (by simpa using congrArg (MvPowerSeries.coeff d) e))
  rw [show wt ![true, false, true, false] = 0 by decide, zero_add, Nat.cast_inj] at this
  rw [← ENat.coe_toNat (fi f f0), this, ENat.coe_toNat (fi q q0)]

theorem mem_span_en_or_forall_en_proportional_atEveryPrime (fk : ConeFrameCocyclesAtEveryPrime) (ch : ZeroLocusAndDegreeAtOneAtEveryPrime) (s1 : K.S1) (ni : X.LayerChainCondition) {N : Subgroup G} (nn : N.Normal) (hN : N ≤ X.g.ker) (hb : (2 * X.U.g - 2) ^ 2 < 2 * (X.h - 2) ^ 2) (nm : HasNoStableSaturatedModuleAtEveryPrime X) (M) (hM : M = (fun e => (X.J e).1) '' N) :
    (∀ b u u', K.PreservesLinesSemilinearly X.ρ X.d id b u u' → ∃ f : padicIntMvPowerSeries p X.h, f ≠ 0 ∧ f • K.en X.ρ X.d b ∈ Submodule.span (padicIntMvPowerSeries p X.h) (K.en X.ρ X.d '' M)) ∨ ∀ b ∈ M, ∃ f c : padicIntMvPowerSeries p X.h, f ≠ 0 ∧ f • K.en X.ρ X.d b = c • K.en X.ρ X.d 1 := by
  subst hM
  obtain ⟨f1, -, -, -, f5⟩ := fk p G W X
  have o9 := X.ok.2.2.2.2.2.2.2.2.1
  have s : ∀ e ∈ N, X.σ e = 1 := fun e m => ringAction_eq_one_of_mem_ker_atEveryPrime X (hN m)
  have cj := subquotientEnd_conj_atEveryPrime X fk nn hN
  have key := f1 _ s1 ni
  beta_reduce at key
  refine key (Set.range fun e => (X.σ e, X.J e, 1, X.u e)) _ (by simpa [two_mul] using hb) ?_ ?_ ?_ (fun F a b => nm F a fun e => by have := b (X.σ e, X.J e, 1, X.u e) ⟨e, rfl⟩; dsimp only at this; exact this) ?_ <;> clear key
  · exact ⟨_, ⟨1, one_mem N, rfl⟩, subquotientEnd_congr fun w h => by rw [(f5 1 1 w h).1, one_mulVec]⟩
  · rintro _ ⟨e, m, rfl⟩
    refine ⟨⟨1, X.u e, by have := (o9 e).1; rwa [s e m] at this⟩, ?_⟩
    rintro _ ⟨e', m', rfl⟩
    refine ⟨_, ⟨e * e', mul_mem m m', rfl⟩, subquotientEnd_congr fun w h => ?_⟩
    have := (f5 e e' w h).2
    rw [s _ (mul_mem m m'), s e m, s e' m'] at this
    rw [← mulVec_mulVec]; exact this
  · rintro _ ⟨g, rfl⟩
    refine ⟨(o9 g).1, Set.Subset.antisymm ?_ ?_⟩
    · exact fun _ ⟨_, ⟨e, m, a⟩, b⟩ => ⟨_, ⟨_, nn.conj_mem e m g, rfl⟩, (cj g e m).symm.trans (by subst a; exact b)⟩
    · exact fun _ ⟨_, ⟨e, m, a⟩, b⟩ => ⟨_, ⟨_, nn.conj_mem' e m g, rfl⟩, (cj g _ (nn.conj_mem' e m g)).trans (by subst a; rw [show g * (g⁻¹ * e * g) * g⁻¹ = e by group]; exact b)⟩
  intro _ δ f q y f0 q0 pv sl h
  subst y
  exact order_le_four_and_order_eq_atEveryPrime X ch ni f0 q0 pv sl fun e => by have := h (X.σ e, X.J e, 1, X.u e) ⟨e, rfl⟩; dsimp only at this; exact this

end

theorem normalSubgroupSimpleOrScalar_of_lemmas_atEveryPrime (fk : ConeFrameCocyclesAtEveryPrime) (ch : ZeroLocusAndDegreeAtOneAtEveryPrime) (s1 : K.S1) : NormalSubgroupSimpleOrScalarAtEveryPrime := by
  intro p _ G _ _ _ W X N nn hN hb nm
  have g2 := X.U.sf.1
  have ni := ni_of_genus_lt_atEveryPrime X fk (by have := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (hb.trans_le (show 2 * (X.h - 2) ^ 2 ≤ (2 * (X.h - 2)) ^ 2 by nlinarith)); omega)
  have su := X.ok.2.2.1
  have pt := exists_point_cocycle_action_atEveryPrime X fk
  have bc := mem_bc_of_comp_mem_span_singleton_atEveryPrime X
  have key := mem_span_en_or_forall_en_proportional_atEveryPrime X fk ch s1 ni nn hN hb nm _ rfl
  refine key.imp (fun H => ?_) fun H ψ c k h1 e m => ?_
  · obtain ⟨f, f0, hf⟩ := stable_subspace_dichotomy (k := ℂ_[p]) H
    obtain ⟨o, l, ho⟩ := exists_trivial_point (p := p) X.h
    obtain ⟨⟨D, hD⟩, jt⟩ := jet_statement_holds p X.h
    have fb : ∀ ev, Tq ev → IsTorsionPointOnFlat o ⊥ ev := fun ev t => ⟨t, by rintro _ rfl; simp [groupElement_zero]⟩
    have j0 : ∀ ev, CharacterVariety.jt ev D [] (.single f 1) = ev f := fun ev => by simp [CharacterVariety.jt]
    obtain ⟨S, S0, hS⟩ := ((jt D ⊥ o hD (fun a h => by simpa [(Fact.out : p.Prime).ne_zero] using h) ⟨0, l⟩).2 (.single f 1)).2 (by
      by_contra! c
      exact f0 ((iwasawaAlgebraBasics_holds p X.h).2.2.1 f fun ev t => j0 ev ▸ c ev (fb ev t)))
    choose y hy using su
    classical
    refine ⟨(insert 1 S).image fun a => y (ofAdd a), fun z m => ?_, fun ψ c k h F b1 b2 st => ?_⟩
    · obtain ⟨a, n, rfl⟩ := Finset.mem_image.1 m
      rw [SetLike.mem_coe, MonoidHom.mem_ker, hy, ofAdd_eq_one]
      rcases Finset.mem_insert.1 n with rfl | n
      · exact fun e => one_ne_zero (congrFun e ⟨0, by have := ni.1; omega⟩)
      · exact S0 a n
    obtain ⟨ev, t, e1, r, d, z, u, e2, ac⟩ := pt ψ c k (by rintro rfl; exact h _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)) rfl)
    refine (hf ev (j0 ev ▸ hS ev (fb ev t) fun a m => by simpa [e1, hy] using h _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem m))) r d (F.map (LinearMap.funLeft _ _ X.x)) ⟨_, b1 (Submodule.mem_span_singleton_self _), e2⟩ ?_).imp
      (fun a => le_antisymm (fun v m => bc ψ _ c u e2 v (b2 m) (a ⟨v, m, rfl⟩)) b1) fun a => le_antisymm b2 fun v m => ?_
    · rintro _ ⟨v, m, rfl⟩
      refine ⟨(z _).2 ⟨v, b2 m, rfl⟩, ?_⟩
      rintro _ ⟨e, n, rfl⟩
      exact ⟨_, st _ (inv_mem n) (ac _ (hN (inv_mem n))).1 v m, (ac e (hN n)).2 v (b2 m)⟩
    obtain ⟨v', m', e⟩ := a _ ((z _).2 ⟨v, m, rfl⟩)
    exact sub_eq_zero.1 (u _ (sub_mem (b2 m') m) (sub_eq_zero.2 e)) ▸ m'
  obtain ⟨ev, t, e1, r, d, z, u, e2, ac⟩ := pt ψ c k h1
  obtain ⟨f, a, f0, hf⟩ := H _ ⟨_, inv_mem m, rfl⟩
  have mv : ∀ v ∈ ContinuousTwistedCocycles ψ, v ∘ X.α e ∈ ContinuousTwistedCocycles ψ := fun v n => IR.mem_Zc_iff_continuous_cocycle.2 ⟨(IR.mem_Zc_iff_continuous_cocycle.1 n).1.comp (X.ok.1.comp (Continuous.prodMk_right e)), fun a b => by
    simp only [Function.comp, map_mul, (IR.mem_Zc_iff_continuous_cocycle.1 n).2, show ψ (X.α e a) = ψ a from congrFun (ac e (hN m)).1 a]⟩
  have ac := (ac _ (hN (inv_mem m))).2
  rw [inv_inv] at ac
  obtain ⟨a, ha⟩ := exists_scalar_on_subquotient f0 hf ev r d fun w h => by
    obtain ⟨v, n, rfl⟩ := (z w).1 h
    exact (z _).2 ⟨_, mv v n, ac v n⟩
  refine ⟨a, fun v n => bc ψ _ c u e2 _ (sub_mem (mv v n) (Submodule.smul_mem _ _ n)) ?_⟩
  have := ha _ ((z _).2 ⟨v, n, rfl⟩)
  rwa [← ac v n] at this

end ProPGrothendieck.MonodromyTensorLemmas.M
