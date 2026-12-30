import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.TangentFormSimilitude
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.Part01

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix Module AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.D ProPGrothendieck.MonodromyTensorLemmas.M Multiplicative
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries)
open ProPGrothendieck.MonodromyTensorLemmas.K (SelectionMatrix₃ WedgeMatrix₂ cj)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology
theorem conjugationLieAlgebra_range_eq_of_smul {K m I : Type} [Field K] [Fintype m] [DecidableEq m] {a b : I → Matrix m m K} {c : K} (o : c ≠ 0) (h : ∀ n, c • a n = b n) : conjugationLieAlgebra (Set.range a) = conjugationLieAlgebra (Set.range b) :=
  have t {a b : I → Matrix m m K} {c : K} (h : ∀ n, c • a n = b n) : conjugationLieAlgebra (Set.range b) ≤ conjugationLieAlgebra (Set.range a) := Submodule.comap_mono (Submodule.span_le.2 (by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    simp only [← h, adjugate_smul, transpose_smul, smul_kronecker, kronecker_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨n, rfl⟩, rfl⟩))))
  (t fun n => by rw [← h, inv_smul_smul₀ o]).antisymm (t h)
theorem exists_isComplementIndexing {n : Type} [Fintype n] {i j : n} (o : i ≠ j) : ∃ c : Fin (Fintype.card n - 2) → n, IsComplementIndexing c i j := by
  classical
  let e : {r // ¬ (r = i ∨ r = j)} ≃ _ := Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq_or_eq_of_ne o])
  exact ⟨(↑) ∘ e.symm, o, Subtype.val_injective.comp e.symm.injective, fun r => by rw [e.symm.surjective.range_comp, Subtype.range_coe_subtype, Set.mem_setOf, not_not]⟩
theorem exists_stable_submonoid_conjugationLieAlgebra_eq {R K n m G : Type} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Group G] {ρ d : n → R} {c : m → n} {i j} (ci : IsComplementIndexing c i j) (z : d ⬝ᵥ ρ = 0) (κ0 : ρ i * d j ≠ 0) {σ : G → RingAut R} {J : G → GL n R} {u : G → R}
    (ke : ∀ g, MonodromyTensorLemmas.K.PreservesLinesSemilinearly ρ d (σ g) (J g).1 1 (u g)) (lw : ∀ e e' w, d ⬝ᵥ w = 0 → (J (e * e')).1 *ᵥ (σ (e * e') ∘ w) = (J e).1 *ᵥ (σ e ∘ ((J e').1 *ᵥ (σ e' ∘ w)))) {N : Subgroup G} (nn : N.Normal) (s1 : ∀ e ∈ N, σ e = 1) {γ : G → RingAut K × GL m K}
    (hγ : ∀ g, (∀ x, (γ g).1 (algebraMap R K x) = algebraMap R K (σ g x)) ∧ ∀ w, d ⬝ᵥ w = 0 → ∀ q, q = (fun w => (algebraMap R K (ρ i * d j))⁻¹ • algebraMap R K ∘ ((SelectionMatrix₃ R c i * WedgeMatrix₂ ρ) *ᵥ w)) → q ((J g).1 *ᵥ (σ g ∘ w)) = (γ g).2.1 *ᵥ ((γ g).1 ∘ q w)) :
    ∃ M : Submonoid (Matrix m m K), (∀ g a, cj (γ g) a ∈ M ↔ a ∈ M) ∧ conjugationLieAlgebra (M : Set (Matrix m m K)) = conjugationLieAlgebra (Set.range fun e : N => (subquotientMatrix ρ d c i j (J e).1).map (algebraMap _ K)) := by
  have k0 := (map_ne_zero_iff _ (IsFractionRing.injective _ K)).2 κ0
  obtain ⟨q, hq⟩ : ∃ q, q = fun w => (algebraMap _ K (ρ i * d j))⁻¹ • algebraMap _ K ∘ ((SelectionMatrix₃ _ c i * WedgeMatrix₂ ρ) *ᵥ w) := ⟨_, rfl⟩
  have g2 := fun g w o => (hγ g).2 w o q hq
  obtain ⟨v, hv⟩ : ∃ v, v = (SelectionMatrix₃ R c j * WedgeMatrix₂ d :) := ⟨_, rfl⟩
  have v0 l : d ⬝ᵥ v l = 0 := (dotProduct_comm ..).trans (congrFun (show v *ᵥ d = 0 by rw [hv, ← mulVec_mulVec, MonodromyTensorLemmas.K.wm_mulVec_self, mulVec_zero]) l)
  have v1 (b) (l s) : q (b *ᵥ v l) s = (algebraMap _ K (ρ i * d j))⁻¹ * algebraMap _ K (subquotientMatrix ρ d c i j b s l) := by rw [hq, subquotientMatrix, ← hv]; simp only [mulVec_mulVec]; rfl
  have a1 := (MonodromyTensorLemmas.K.transpose_mul_eq_smul_one_sub_vecMulVec ci.1 ci.2.1 ci.2.2 z).1
  have v2 (g l) : (γ g).1 ∘ q (v l) = Pi.single l 1 := funext fun s => by
    rw [Function.comp, ← one_mulVec (v l), v1, subquotientMatrix, Matrix.mul_one, a1, Matrix.smul_apply, smul_eq_mul, map_mul _ (_ * _), inv_mul_cancel_left₀ k0]; simp [one_apply, Pi.single_apply, apply_ite]
  have v3 g l : q ((J g).1 *ᵥ (σ g ∘ v l)) = (γ g).2.1.col l := by rw [g2 g _ (v0 l), v2, mulVec_single_one]
  have mu g g' : (γ (g * g')).2.1 = (γ g).2.1 * (γ g').2.1.map (γ g).1 := Matrix.ext fun s l => congrFun (show (γ (g * g')).2.1.col l = (γ g).2.1 *ᵥ ((γ g).1 ∘ (γ g').2.1.col l) by rw [← v3, lw g g' _ (v0 l), ← v3]; exact g2 g _ (dotProduct_mulVec_eq_zero_of_ke (σ := (σ g' : R →+* R)) (ke g') (v0 l))) s
  have n1 (e) (o : e ∈ N) (b : Matrix m m K) : b.map (γ e).1 = b := Matrix.ext fun s l => by
    obtain ⟨x, y, -, t⟩ := IsFractionRing.div_surjective (A := R) (b s l)
    rw [map_apply, ← t, map_div₀, (hγ e).1, (hγ e).1, s1 _ o]; rfl
  let φ : N →* GL m K := .mk' (fun e => (γ e).2) fun e _ => Units.ext ((mu ..).trans (congrArg _ (n1 _ e.2 _)))
  have cn g e (o : e ∈ N) : cj (γ g) (γ e).2.1 = (γ (g * e * g⁻¹)).2.1 := by
    rw [MonodromyTensorLemmas.K.semilinearConj_apply, ← mu, Units.mul_inv_eq_iff_eq_mul, ← n1 _ (nn.conj_mem e o g) (γ g).2.1, ← mu, inv_mul_cancel_right]
  refine ⟨MonoidHom.mrange ((Units.coeHom _).comp φ), fun g b => ⟨fun ⟨e, u⟩ => ⟨⟨_, nn.conj_mem' _ e.2 g⟩, (cj (γ g)).injective ((cn g _ (nn.conj_mem' _ e.2 g)).trans (.trans (by rw [show g * (g⁻¹ * e * g) * g⁻¹ = e by group]; rfl) u))⟩,
    fun ⟨e, u⟩ => ⟨⟨_, nn.conj_mem _ e.2 g⟩, u ▸ (cn g _ e.2).symm⟩⟩, conjugationLieAlgebra_range_eq_of_smul (a := (Units.coeHom _).comp φ) k0 fun e => Matrix.ext fun s l => ?_⟩
  have := (congrFun (v3 e l) s).symm
  rw [s1 _ e.2] at this
  exact (congrArg (_ * ·) (this.trans (v1 ..))).trans (mul_inv_cancel_left₀ k0 _)
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] {W : GermWeightData p G} (X : Fd p W)
theorem general_character_eval_ne_zero (ni : X.LayerChainCondition) {f} (f0 : f ≠ 0) : VirtuallySolubleAction.HoldsOffFinitelyManyWalls X.τ.ker 1 fun ψ => ∃ ev : Pt p X.h, Tq ev ∧ ψ = ev.toMonoidHom.comp X.χ ∧ ev f ≠ 0 := by
  have su := X.ok.2.2.1
  have pt := exists_point_cocycle_action X coneFrameCocycles_holds
  obtain ⟨o, l, ho⟩ := exists_trivial_point (p := p) X.h
  obtain ⟨⟨D, hD⟩, jt⟩ := jet_statement_holds p X.h
  have fb : ∀ ev, Tq ev → IsTorsionPointOnFlat o ⊥ ev := fun ev t => ⟨t, by rintro _ rfl; simp [groupElement_zero]⟩
  have j0 : ∀ ev, CharacterVariety.jt ev D [] (.single f 1) = ev f := fun ev => by simp [CharacterVariety.jt]
  obtain ⟨S, S0, hS⟩ := ((jt D ⊥ o hD (fun a h => by simpa [(Fact.out : p.Prime).ne_zero] using h) ⟨0, l⟩).2 (.single f 1)).2 (by
    by_contra! c
    exact f0 ((iwasawaAlgebraBasics_holds p X.h).2.2.1 f fun ev t => j0 ev ▸ c ev (fb ev t)))
  choose y hy using su
  classical
  refine ⟨(insert 1 S).image fun a => y (ofAdd a), fun z m => ?_, fun ψ c k h => ?_⟩
  · obtain ⟨a, n, rfl⟩ := Finset.mem_image.1 m
    rw [SetLike.mem_coe, MonoidHom.mem_ker, hy, ofAdd_eq_one]
    rcases Finset.mem_insert.1 n with rfl | n
    · exact fun e => one_ne_zero (congrFun e ⟨0, by have := ni.1; omega⟩)
    · exact S0 a n
  obtain ⟨ev, t, e1, -⟩ := pt ψ c k (by rintro rfl; exact h _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)) rfl)
  exact ⟨ev, t, MonoidHom.ext fun y => (e1 y).trans (congrArg ev (X.k y).symm), j0 ev ▸ hS ev (fb ev t) fun a m => by simpa [e1, hy] using h _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem m))⟩
theorem conjugationLieAlgebra_eq_scalars_or_top (iv : FrameOverFractionField) (gn : NormalMonoidLieAlgebraTrichotomy) (nf : NoStableForm) (g7 : 7 ≤ X.U.g) (h2 : X.h = 2 * X.U.g) {a y ξ} (d1 : X.α a ^ p = MulAut.conj y) (d2 : ∀ v, ξ ⬝ᵥ X.g a v = ξ ⬝ᵥ v) (d3 : ¬ (p : ℤ_[p]) ∣ ξ ⬝ᵥ (X.τ y).toAdd) {r} (r3 : 3 ≤ r) {c : Fin r → _} {i j} (ci : IsComplementIndexing c i j)
    (K : Type) [Field K] [CharZero K] [Algebra (padicIntMvPowerSeries p X.h) K] [IsFractionRing (padicIntMvPowerSeries p X.h) K] {L} (hL : L = conjugationLieAlgebra (Set.range fun n : X.g.ker => (subquotientMatrix X.ρ X.d c i j (X.J n).1).map (algebraMap _ K))) : X.ρ i * X.d j ≠ 0 ∧ (L = K ∙ 1 ∨ L = ⊤) := by
  have ni := ni_of_genus_lt X coneFrameCocycles_holds (by omega)
  have key := X.ak iv ni
  beta_reduce at key
  obtain ⟨κ0, γ, hγ, ir, rd, fo⟩ := key K _ G c i j (X.σ ·) X.J X.u (by simp [h2, two_mul]) ci X.ke
  clear key
  obtain ⟨M, m1, m2⟩ := exists_stable_submonoid_conjugationLieAlgebra_eq ci ((X.z _).2 ⟨_, character_sub_one_mem_cocycles X.c, X.hr.symm⟩) κ0 X.ke (fun e e' w o => (X.l e e' o).2) X.g.normal_ker (fun _ => ringAction_eq_one_of_mem_ker X) hγ
  rw [hL, ← m2]
  refine ⟨κ0, (gn K _ (by simpa) _ M (rd fun _ δ f q y f0 q0 pv sl h => by subst y; exact order_le_four_and_order_eq X monodromy_lemma_holds ni f0 q0 pv sl h) (ir (S.w6_of coneFrameCocycles_holds cl_holds S.decomposableVectorStatement_holds p G W X (by omega))) (Set.forall_mem_range.2 m1)).imp_right (·.resolve_right fun o => ?_)⟩
  obtain ⟨δ, pv, sl, h⟩ := fo o
  exact d3 (nf p G W X a y ξ δ ni d1 d2 pv sl h)
theorem not_simple_of_eventually_scalar {ψ : X.U.Q →* ℂ_[p]} (cψ : Continuous ψ) {r} {ρ : X.g.ker →* Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ_[p]} (lk : IsTwistedCohomologyAction X.α ψ ρ) (h : ∀ᶠ n in nhds 1, ∃ c : ℂ_[p], ρ n = c • 1) : ¬ ∀ O : OpenSubgroup G, IsSimpleUnder X.α ↑(X.g.ker ⊓ O.toSubgroup) ψ := fun s => by
  obtain ⟨θ, t1, t2⟩ := lk
  obtain ⟨V, v1, v2⟩ := (mem_nhds_subtype ..).1 h
  obtain ⟨O, o⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 v1)
  have bz : TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ := (Submodule.span_singleton_le_iff_mem ..).2 (character_sub_one_mem_cocycles cψ)
  refine (s O.toOpenSubgroup (ContinuousTwistedCocycles ψ ⊓ (LinearMap.proj 0 ∘ₗ θ).ker) (fun c m => ⟨bz m, congrFun ((t2 c (bz m)).1.2 m) 0⟩) inf_le_left fun e m f c n => ⟨cocycle_comp_mulAut₃ n.1 (X.ca e) (congrFun f), ?_⟩).elim (fun e => ?_) fun e => ?_
  · obtain ⟨x, u⟩ := v2 (a := ⟨e⁻¹, inv_mem m.1⟩) (interior_subset (s := V) (o (inv_mem m.2)))
    have := congrFun ((t2 c n.1).2 ⟨e⁻¹, inv_mem m.1⟩) 0
    rw [u] at this
    simpa [smul_mulVec, show θ c 0 = 0 from n.2] using this
  · obtain ⟨c, m, u⟩ := t1.ge (Submodule.mem_top (x := Pi.single 1 1))
    simpa [u] using (t2 c m).1.2 (e.le ⟨m, by simp [u]⟩)
  obtain ⟨c, m, u⟩ := t1.ge (Submodule.mem_top (x := Pi.single 0 1))
  simpa [u] using (e.ge m).2
theorem general_character_hasBigAdjointSpan (iv : FrameOverFractionField) (gn : NormalMonoidLieAlgebraTrichotomy) (ab : FullLieAlgebraImpliesBigAdjointSpan) (sc : ScalarOrFullLieAlgebraSpecializes) (lg : ScalarNearOneByLogarithms) (mp : MatricesAtTorsionPoint) (nf : NoStableForm) (ln : SimpleUnderOpenSubgroups) (kw : Kw p X.α) (g7 : 7 ≤ X.U.g) (h2 : X.h = 2 * X.U.g) {a y ξ} (d1 : X.α a ^ p = MulAut.conj y) (d2 : ∀ v, ξ ⬝ᵥ X.g a v = ξ ⬝ᵥ v) (d3 : ¬ (p : ℤ_[p]) ∣ ξ ⬝ᵥ (X.τ y).toAdd) :
    VirtuallySolubleAction.HoldsOffFinitelyManyWalls X.τ.ker 1 fun ψ => ∀ r (ρ : X.g.ker →* Matrix (Fin r) (Fin r) ℂ_[p]), IsTwistedCohomologyAction X.α ψ ρ → HasBigAdjointSpan (Set.range ρ) := by
  classical
  obtain ⟨r, r1, c, i, j, ci⟩ : ∃ r, 1 ≤ r ∧ ∃ (c : Fin (r + 2) → Fin X.U.g ⊕ Fin X.U.g) (i j : _), IsComplementIndexing c i j := ⟨X.U.g + X.U.g - 4, by omega, by
    rw [show X.U.g + X.U.g - 4 + 2 = Fintype.card (Fin X.U.g ⊕ Fin X.U.g) - 2 by simp; omega]
    exact (exists_isComplementIndexing (i := .inl ⟨0, by omega⟩) (j := .inr ⟨0, by omega⟩) (by simp)).imp fun _ o => ⟨_, _, o⟩⟩
  have := (MvPowerSeries.constantCoeff.comp X.φ).charZero
  let K := FractionRing (padicIntMvPowerSeries p X.h)
  have := charZero_of_injective_algebraMap (IsFractionRing.injective (padicIntMvPowerSeries p X.h) K)
  have r3 : 3 ≤ Fintype.card (Fin (r + 2)) := by simpa
  obtain ⟨κ0, o⟩ := conjugationLieAlgebra_eq_scalars_or_top X iv gn nf g7 h2 d1 d2 d3 (by omega) ci K rfl
  obtain ⟨f, f0, hf⟩ := sc K _ r3 _ (Set.range fun n : X.g.ker => subquotientMatrix X.ρ X.d c i j (X.J n).1)
  obtain ⟨S, s1, s2⟩ := general_character_eval_ne_zero X (ni_of_genus_lt X coneFrameCocycles_holds (by omega)) (mul_ne_zero f0 κ0)
  obtain ⟨T, t1, t2⟩ := ln p G W X kw g7 h2
  refine ⟨S ∪ T, Finset.forall_mem_union.2 ⟨s1, t1⟩, fun ψ lc k n r' ρ' l' => ?_⟩
  replace n := Finset.forall_mem_union.1 n
  obtain ⟨ev, t, rfl, e⟩ := s2 ψ lc k n.1
  rw [map_mul, mul_ne_zero_iff] at e
  obtain ⟨ρ, cρ, lk, u, w⟩ := mp p G W X _ _ c i j ev le_rfl ci t e.2
  replace hf := hf _ ev e.1
  rw [← Set.range_comp', ← Set.range_comp', ← conjugationLieAlgebra_range_eq_of_smul e.2 u] at hf
  exact o.elim (fun o => (not_simple_of_eventually_scalar X lc.continuous lk (lg p _ _ ρ cρ (hf.1 o)) (t2 _ lc k n.2)).elim) fun o => (w r' ρ' l').1 (ab _ _ r3 (MonoidHom.mrange ρ) (hf.2 o))
theorem bigImageOnProperLayers_of_premises (iv : FrameOverFractionField) (gn : NormalMonoidLieAlgebraTrichotomy) (ab : FullLieAlgebraImpliesBigAdjointSpan) (sc : ScalarOrFullLieAlgebraSpecializes) (lg : ScalarNearOneByLogarithms) (fw : ExistsFrameOfWholeDisc) (mp : MatricesAtTorsionPoint) (nf : NoStableForm) (ln : SimpleUnderOpenSubgroups) : BigImageOnProperLayers := by
  intro p _ Y G _ _ _ α cα kw g7 ⟨a, y, l, cl, d1, d2, d3⟩ N tf mx
  obtain ⟨W, τ, χ, g, σ, x, ρ, d, J, u, ok, _, rfl, k1, k2, k3, k4⟩ := fw p Y G α cα kw g7
  obtain rfl : N = g.ker := ((k3 _).1 tf).antisymm (mx _ ((k3 _).2 le_rfl))
  obtain ⟨ξ, hξ⟩ := k4 l cl
  obtain ⟨S, s1, s2⟩ := general_character_hasBigAdjointSpan ⟨Y, _, α, τ, χ, g, σ, x, ρ, d, J, u, ok⟩ iv gn ab sc lg mp nf ln kw g7 rfl d1 (ξ := ξ) (fun v => by
    obtain ⟨z, e⟩ := ok.2.2.1 (ofAdd v)
    simpa [hξ, (ok.2.2.2.1 z).2, e] using congrArg toAdd (d2 z)) (hξ y ▸ d3)
  exact ⟨S, k1 ▸ s1, fun ψ lc => s2 ψ lc (k2 ψ lc)⟩
end ProPGrothendieck.BigImage₂
