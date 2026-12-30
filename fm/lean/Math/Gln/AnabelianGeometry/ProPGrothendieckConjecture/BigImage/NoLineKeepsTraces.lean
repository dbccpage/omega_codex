import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part05

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix Multiplicative AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.D Module
open ProPGrothendieck.MonodromyTensorLemmas.K (PreservesLinesSemilinearly en SelectionMatrix₃ WedgeMatrix₂ transpose_mul_eq_smul_one_sub_vecMulVec entry_eq_wedgeMatrix_mul)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {R n m : Type} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m] {ρ d : n → R} {c : m → n} {i j : n} {b b' : Matrix n n R}
theorem trace_subquotientMatrix {u u' : R} (o : IsComplementIndexing c i j) (z : d ⬝ᵥ ρ = 0) (k : PreservesLinesSemilinearly ρ d id b u u') : (subquotientMatrix ρ d c i j b).trace = ρ i * d j * (b.trace - u - u') := by
  have a : b *ᵥ ρ = u • ρ := k.1
  have a' : d ᵥ* b = u' • d := k.2
  rw [subquotientMatrix, trace_mul_comm, ← Matrix.mul_assoc, (transpose_mul_eq_smul_one_sub_vecMulVec o.1 o.2.1 o.2.2 z).2, Matrix.sub_mul, Matrix.sub_mul, trace_sub, trace_sub, trace_mul_comm (vecMulVec ρ _), vecMulVec_mul, mul_vecMulVec, a, a', trace_vecMulVec, trace_vecMulVec]
  simp; ring
omit [Fintype m] in
theorem subquotientMatrix_congr (e : en ρ d b = en ρ d b') : subquotientMatrix ρ d c i j b = subquotientMatrix ρ d c i j b' := by
  have : WedgeMatrix₂ ρ * (b * (WedgeMatrix₂ d)ᵀ) = WedgeMatrix₂ ρ * (b' * (WedgeMatrix₂ d)ᵀ) := Matrix.ext fun s s' => (entry_eq_wedgeMatrix_mul b (s, s')).symm.trans ((congrFun e _).trans (entry_eq_wedgeMatrix_mul b' (s, s')))
  have q b : subquotientMatrix ρ d c i j b = SelectionMatrix₃ R c i * (WedgeMatrix₂ ρ * (b * (WedgeMatrix₂ d)ᵀ)) * (SelectionMatrix₃ R c j)ᵀ := by simp only [subquotientMatrix, transpose_mul, Matrix.mul_assoc]
  rw [q, q, this]
theorem keeps_line_and_hyperplane_conj {σ : R →+* R} {J : GL n R} {u v : R} (k : PreservesLinesSemilinearly ρ d σ J.1 1 u) (k' : PreservesLinesSemilinearly ρ d id b 1 v) : PreservesLinesSemilinearly ρ d id (J.1 * b.map σ * J⁻¹.1) 1 (σ v) := by
  have a : J⁻¹.1 *ᵥ ρ = σ ∘ ρ := by rw [← one_smul R ρ, ← k.1, mulVec_mulVec, Units.inv_mul, one_mulVec, k.1, one_smul]
  have a1 : b.map σ *ᵥ (σ ∘ ρ) = σ ∘ ρ := funext fun l => (σ.map_mulVec ..).symm.trans (congrArg σ ((congrFun k'.1 l).trans (one_mul _)))
  have a2 : (σ ∘ d) ᵥ* b.map σ = σ v • σ ∘ d := funext fun l => (σ.map_vecMul ..).symm.trans ((congrArg σ (congrFun k'.2 l)).trans (map_mul ..))
  refine ⟨show _ *ᵥ ρ = _ by rw [← mulVec_mulVec, ← mulVec_mulVec, a, a1, k.1], show _ = σ v • d from ?_⟩
  rw [← vecMul_vecMul, ← vecMul_vecMul, k.2, smul_vecMul, a2, smul_comm, ← k.2, smul_vecMul, vecMul_vecMul, Units.mul_inv, vecMul_one]
theorem exists_isComplementIndexing_of_ne (o : i ≠ j) : ∃ c : Fin (Fintype.card n - 2) → n, IsComplementIndexing c i j :=
  let e := Fintype.equivFinOfCardEq (α := {r // ¬ (r = i ∨ r = j)}) (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq_or_eq_of_ne o])
  ⟨fun l => e.symm l, o, Subtype.val_injective.comp e.symm.injective, fun r => ⟨fun q => by_contra fun z => q ⟨e ⟨r, z⟩, by simp⟩, fun q ⟨l, z⟩ => (e.symm l).2 (by subst z; exact q)⟩⟩
end
section
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {D : CharacterVariety.DerivationFamily p h} {f : padicIntMvPowerSeries p h}
theorem mem_saturated_dual_of_annihilator (V : Submodule ℤ_[p] (Dual ℤ_[p] (Fin h → ℤ_[p]))) (s : ∀ x, (p : ℤ_[p]) • x ∈ V → x ∈ V) (x : Dual ℤ_[p] (Fin h → ℤ_[p])) (o : ∀ a, (∀ y ∈ V, y a = 0) → x a = 0) : x ∈ V := by
  obtain ⟨m, π, -, kb, -⟩ := exists_split_quotient_of_saturated (B := V.comap (dotProductEquiv ℤ_[p] (Fin h)).toLinearMap) fun a q => s _ (by rwa [Submodule.mem_comap, map_smul] at q)
  have su := (dotProductEquiv ℤ_[p] (Fin h)).surjective
  obtain ⟨ξ, rfl⟩ := su x
  refine (kb ξ).2 (funext fun j => ?_)
  obtain ⟨a, e⟩ := su (.proj j ∘ₗ π)
  have q v : π v j = dotProductEquiv ℤ_[p] (Fin h) v a := (DFunLike.congr_fun e v).symm.trans (dotProduct_comm a v)
  exact (q ξ).trans (o a (su.forall.2 fun v m => (q v).symm.trans (congrFun ((kb v).1 m) j)))
theorem jet_single_sub_single (ev ev' : Pt p h) (l) : CharacterVariety.jt ev' D l (.single f 1 - .single 1 (ev f)) = ev' (l.foldr (D ·) f) - ev f * ev' (l.foldr (D ·) 1) := by
  rw [CharacterVariety.jt, Finsupp.sum_sub_index (fun _ _ _ => sub_mul ..), Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _), one_mul]
theorem eval_eq_on_flat_of_derivation_eq_zero (d : CharacterVariety.IsInvariantDerivation D) {B} (s : IsPSaturated B) (o : ∀ x, B ≤ LinearMap.ker x → D x f = 0) {ev ev' : Pt p h} (t : Tq ev) (b : IsTorsionPointOnFlat ev B ev') : ev' f = ev f := by
  have := (((jet_statement_holds p h).2 D B ev d s t).2 (.single f 1 - .single 1 (ev f))).1.1 (fun l q => by
    rw [jet_single_sub_single]
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l x => simp [o x (q x (by simp)), foldr_derivation_zero]) ev' b
  rw [jet_single_sub_single] at this
  simpa [sub_eq_zero] using this
theorem derivation_eq_zero_of_eval_eq_on_flats (d : CharacterVariety.IsInvariantDerivation D) (h2 : 2 ≤ h) (x : Dual ℤ_[p] (Fin h → ℤ_[p])) (o : ∀ ev ev' : Pt p h, Tq ev → IsTorsionPointOnFlat ev (LinearMap.ker x) ev' → ¬ IsPointOfLevel ev 0 → ¬ IsPointOfLevel ev' 0 → ev' f = ev f) : D x f = 0 := by
  obtain ⟨a, m, a0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker x) fun e => by
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 e)
    simp at this; omega
  refine (mul_eq_zero.1 ((iwasawaAlgebraBasics_holds p h).2.2.1 ((th p a - 1) * D x f) fun ev t => ?_)).resolve_left fun e => a0 (funext fun i => ?_)
  · rw [map_mul, map_sub, map_one]
    refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => ?_)
    have z (e : Pt p h) (q : e (th p a) = ev (th p a)) (l : IsPointOfLevel e 0) := n (sub_eq_zero.2 (q.symm.trans (by simpa using l.2 a)))
    have := (((jet_statement_holds p h).2 D (LinearMap.ker x) ev d (fun a q => by simpa [hp.out.ne_zero] using q) t).2 (.single f 1 - .single 1 (ev f))).1.2 (fun ev' b => by
      rw [jet_single_sub_single]; simp [o ev ev' t b (z _ rfl) (z _ (b.2 a m))]) [x] (by simp)
    rw [jet_single_sub_single] at this
    simpa using this
  rw [← (constantCoeff_linearCoeff_groupLike a).2 i, sub_eq_zero.1 e]
  simp [MvPowerSeries.coeff_one]
variable {G : Type} [Group G] [TopologicalSpace G] {W : GermWeightData p G} (X : Fd p W)
def cohomologyTraceSeries (n : G) : padicIntMvPowerSeries p X.h := (X.J n).1.trace - 1 - X.u n
theorem frame_covector_dotProduct_vector_eq_zero : X.d ⬝ᵥ X.ρ = 0 := by simp [X.hd, vecMul_J_dotProduct_eq_neg_mu, SurfaceGroupOuterActions.mu, mul_comm]
theorem keeps_line_and_hyperplane_of_mem_ker {n} (m : n ∈ X.g.ker) : PreservesLinesSemilinearly X.ρ X.d id (X.J n).1 1 (X.u n) := by
  have := (X.ok.2.2.2.2.2.2.2.2.1 n).1
  rwa [M.ringAction_eq_one_of_mem_ker X m] at this
variable {X} {ev : Pt p X.h}
theorem exists_complement_indices_eval_ne_zero (t : Tq ev) (o : ¬ IsPointOfLevel ev 0) : ∃ i j, ∃ c : Fin (Fintype.card (Fin X.U.g ⊕ Fin X.U.g) - 2) → _, IsComplementIndexing c i j ∧ ev (X.ρ i * X.d j) ≠ 0 := by
  obtain ⟨i, q⟩ := Function.ne_iff.1 fun e => o ((Fd.l0 t).2 e)
  obtain ⟨c, k⟩ := exists_isComplementIndexing_of_ne (i := i) (j := i.swap) (by cases i <;> simp)
  refine ⟨i, _, c, k, ?_⟩
  rcases i with l | l <;> simpa [X.hd, Matrix.J, vecMul_fromBlocks, vecMul_neg] using q
theorem isLocallyConstant_character_of_torsion_point (t : Tq ev) : IsLocallyConstant (ev.toMonoidHom.comp X.χ) := fun s => by
  obtain ⟨n, l⟩ := t
  have := (((Polynomial.nthRoots (p ^ n) (1 : ℂ_[p])).finite_toSet.inter_of_left sᶜ).isClosed.preimage (l.1.comp X.c)).isOpen_compl
  convert this using 1
  ext y
  simp [Polynomial.mem_nthRoots (pow_pos hp.out.pos n), X.k, l.2]
theorem character_ne_one_of_not_level_zero (o : ¬ IsPointOfLevel ev 0) (t : Tq ev) : ev.toMonoidHom.comp X.χ ≠ 1 := fun e => o ((Fd.l0 t).2 (funext fun i => by simpa [X.hr, sub_eq_zero] using DFunLike.congr_fun e (X.x i)))
variable [IsTopologicalGroup G] {N : Subgroup G}
theorem cohomologyTraceSeries_conj (t : Tq ev) (o : ¬ IsPointOfLevel ev 0) (nn : N.Normal) (hN : N ≤ X.g.ker) (e) {n} (m : n ∈ N) : X.σ e (cohomologyTraceSeries X n) = cohomologyTraceSeries X (e * n * e⁻¹) := by
  obtain ⟨i, j, c, k, z⟩ := exists_complement_indices_eval_ne_zero t o
  have := congrArg trace (subquotientMatrix_congr (c := c) (i := i) (j := j) (M.subquotientEnd_conj X coneFrameCocycles_holds nn hN e n m))
  rw [trace_subquotientMatrix k (frame_covector_dotProduct_vector_eq_zero X) (keeps_line_and_hyperplane_of_mem_ker X (hN (nn.conj_mem n m e)))] at this
  erw [trace_subquotientMatrix k (frame_covector_dotProduct_vector_eq_zero X) (keeps_line_and_hyperplane_conj (σ := (X.σ e : padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p X.h)) (X.ok.2.2.2.2.2.2.2.2.1 e).1 (keeps_line_and_hyperplane_of_mem_ker X (hN m)))] at this
  refine .trans ?_ (mul_left_cancel₀ (fun q => z (by rw [q, map_zero])) this)
  rw [trace_units_conj, cohomologyTraceSeries, map_sub, map_sub, map_one, AddMonoidHom.map_trace]; rfl
theorem eval_cohomologyTraceSeries_eq_on_line (mp : MatricesAtTorsionPoint) (hN : N ≤ X.g.ker) {ξ} {l : X.U.Q →* Multiplicative ℤ_[p]} (hl : ∀ y, (l y).toAdd = ξ ⬝ᵥ (X.τ y).toAdd)
    (H : ∀ η ψ : X.U.Q →* ℂ_[p], IsLocallyConstant η → IsLocallyConstant ψ → l.ker ≤ η.ker → ψ ≠ 1 → η * ψ ≠ 1 → ∀ r (ρ ρ' : N →* Matrix (Fin r) (Fin r) ℂ_[p]), IsTwistedCohomologyAction X.α ψ ρ → IsTwistedCohomologyAction X.α (η * ψ) ρ' → ∀ n, (ρ n).trace = (ρ' n).trace)
    {ev' : Pt p X.h} (t : Tq ev) (t' : Tq ev') (o : ¬ IsPointOfLevel ev 0) (o' : ¬ IsPointOfLevel ev' 0) (b : ∀ a, ξ ⬝ᵥ a = 0 → ev' (th p a) = ev (th p a)) {n} (m : n ∈ N) : ev' (cohomologyTraceSeries X n) = ev (cohomologyTraceSeries X n) := by
  have q {e : Pt p X.h} (t : Tq e) (o : ¬ IsPointOfLevel e 0) : ∃ ρ : N →* Matrix (Fin (Fintype.card (Fin X.U.g ⊕ Fin X.U.g) - 2)) _ ℂ_[p], IsTwistedCohomologyAction X.α (e.toMonoidHom.comp X.χ) ρ ∧ (ρ ⟨n, m⟩).trace = e (cohomologyTraceSeries X n) := by
    obtain ⟨i, j, c, k, z⟩ := exists_complement_indices_eval_ne_zero t o
    obtain ⟨ρ, -, a, a', -⟩ := mp p G W X N _ c i j e hN k t z
    refine ⟨ρ, a, mul_left_cancel₀ z ?_⟩
    rw [← smul_eq_mul, ← trace_smul, a', ← AddMonoidHom.map_trace, trace_subquotientMatrix k (frame_covector_dotProduct_vector_eq_zero X) (keeps_line_and_hyperplane_of_mem_ker X (hN m)), map_mul, cohomologyTraceSeries]
  obtain ⟨ρ, a, e⟩ := q t o
  obtain ⟨ρ', a', e'⟩ := q t' o'
  obtain ⟨η, u, v⟩ := exists_torsion_point_mul t' t .id (-.id)
  have w (a) : η (th p a) * ev (th p a) = ev' (th p a) := by rw [v, mul_assoc, ← map_mul, ← groupElement_add]; simp [groupElement_zero]
  have s : η.toMonoidHom.comp X.χ * ev.toMonoidHom.comp X.χ = ev'.toMonoidHom.comp X.χ := MonoidHom.ext fun y => by simpa [X.k] using w _
  rw [← e, ← e']
  refine (H _ _ (isLocallyConstant_character_of_torsion_point u) (isLocallyConstant_character_of_torsion_point t) (fun y z => show η (X.χ y) = 1 from ?_) (character_ne_one_of_not_level_zero o t) (s ▸ character_ne_one_of_not_level_zero o' t') _ ρ ρ' a (s ▸ a') _).symm
  rw [X.k, v, LinearMap.id_apply, b _ (by rw [← hl, show l y = 1 from z, toAdd_one]), ← map_mul, ← groupElement_add]; simp [groupElement_zero]
omit [IsTopologicalGroup G] in
theorem torsion_level_comp_automorphism_iff (e) (n) : IsPointOfLevel (ev.comp (X.σ e : padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p X.h)) n ↔ IsPointOfLevel ev n := by
  have q (ev : Pt p X.h) (e) (l : IsPointOfLevel ev n) : IsPointOfLevel (ev.comp (X.σ e : padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p X.h)) n := ⟨l.1.comp ((X.ad 0).2.2 e).1, fun a => (congrArg (ev · ^ _) ((X.ad a).2.2 e).2).trans (l.2 _)⟩
  refine ⟨fun l => ?_, q ev e⟩
  convert q _ e⁻¹ l using 1
  exact RingHom.ext fun f => by simp
theorem cohomologyTraceSeries_const_on_orbit_flats (h2 : 2 ≤ X.h) (t₀ : Tq ev) (o₀ : ¬ IsPointOfLevel ev 0) (nn : N.Normal) (hN : N ≤ X.g.ker) {ξ} (H : ∀ ev ev' : Pt p X.h, Tq ev → Tq ev' → ¬ IsPointOfLevel ev 0 → ¬ IsPointOfLevel ev' 0 → (∀ a, ξ ⬝ᵥ a = 0 → ev' (th p a) = ev (th p a)) → ∀ n ∈ N, ev' (cohomologyTraceSeries X n) = ev (cohomologyTraceSeries X n))
    {B : Submodule ℤ_[p] _} (s : IsPSaturated B) (hB : ∀ a, (∀ e, ξ ⬝ᵥ X.g e a = 0) → a ∈ B) {e e' : Pt p X.h} (t : Tq e) (b : IsTorsionPointOnFlat e B e') {n} (m : n ∈ N) : e' (cohomologyTraceSeries X n) = e (cohomologyTraceSeries X n) := by
  obtain ⟨D, d⟩ := (jet_statement_holds p X.h).1
  refine eval_eq_on_flat_of_derivation_eq_zero d s (fun x k => mem_saturated_dual_of_annihilator ⟨⟨⟨{x | D x (cohomologyTraceSeries X n) = 0}, fun a b => by simp_all⟩, by simp⟩, fun c x a => by simp_all⟩ (fun x a => ?_) x fun a u => k (hB a fun g => u (dotProductEquiv ℤ_[p] _ ξ ∘ₗ (X.g g).toLinearMap) ?_)) t b
  · replace a : D ((p : ℤ_[p]) • x) (cohomologyTraceSeries X n) = 0 := a
    rw [map_smul] at a
    exact MvPowerSeries.ext fun c => by simpa [hp.out.ne_zero] using congrArg (MvPowerSeries.coeff c) a
  refine derivation_eq_zero_of_eval_eq_on_flats d h2 _ fun v v' ⟨_, t⟩ ⟨⟨_, t'⟩, b⟩ o o' => ?_
  rw [show n = g⁻¹ * (g * n * g⁻¹) * g⁻¹⁻¹ by group, ← cohomologyTraceSeries_conj t₀ o₀ nn hN _ (nn.conj_mem n m g)]
  refine H _ _ ⟨_, (torsion_level_comp_automorphism_iff g⁻¹ _).2 t⟩ ⟨_, (torsion_level_comp_automorphism_iff g⁻¹ _).2 t'⟩ ((torsion_level_comp_automorphism_iff ..).not.2 o) ((torsion_level_comp_automorphism_iff ..).not.2 o') (fun a z => ?_) _ (nn.conj_mem n m g)
  have := ((X.ad a).2.2 g⁻¹).2
  refine (congrArg v' this).trans ((b _ (show ξ ⬝ᵥ (X.g g * X.g g⁻¹) a = 0 from ?_)).trans (congrArg v this).symm)
  rwa [← map_mul, mul_inv_cancel, map_one]
theorem form_eq_zero_of_traces_const_on_lines (mp : MatricesAtTorsionPoint) (c2 : CountForAnyExpectedOrders) (pd : ExistsSecondDiscWithSplitMaps) (be : ExistsIntertwinerTensor) (lw : WeightsAndOrdersOfMixedSlots) (hh : X.h = 2 * X.U.g) (nn : N.Normal) (hN : N ≤ X.g.ker) {ξ} (t₀ : Tq ev) (o₀ : ¬ IsPointOfLevel ev 0) {r} {ρ : N →* Matrix (Fin r) (Fin r) ℂ_[p]} (lk : IsTwistedCohomologyAction X.α (ev.toMonoidHom.comp X.χ) ρ)
    (sp : Submodule.span ℂ_[p] (Set.range ρ) = ⊤) (H : ∀ ev ev' : Pt p X.h, Tq ev → Tq ev' → ¬ IsPointOfLevel ev 0 → ¬ IsPointOfLevel ev' 0 → (∀ a, ξ ⬝ᵥ a = 0 → ev' (th p a) = ev (th p a)) → ∀ n ∈ N, ev' (cohomologyTraceSeries X n) = ev (cohomologyTraceSeries X n)) : ξ = 0 := by
  by_contra x0
  obtain ⟨B, hB⟩ : ∃ B : Submodule ℤ_[p] _, ∀ a, a ∈ B ↔ ∀ e, ξ ⬝ᵥ X.g e a = 0 := ⟨⨅ e, LinearMap.ker (dotProductEquiv ℤ_[p] _ ξ ∘ₗ (X.g e).toLinearMap), fun a => Submodule.mem_iInf _⟩
  have s : IsPSaturated B := fun a q => (hB a).2 fun e => by simpa [hp.out.ne_zero] using (hB _).1 q e
  obtain ⟨k, g, σ, π, P, ag, e₀, t, l0, l1⟩ := pd p G W X B (fun q => x0 (dotProduct_eq_zero_iff.1 fun a => by simpa using (hB a).1 (q.ge trivial) 1)) s fun e b m => (hB _).2 fun e' => by simpa using (hB b).1 m (e' * e)
  have tq {e : Pt p k} (t : Tq e) (b) : Tq (e.comp (π b)) := t.imp fun n l => ⟨l.1.comp (P.2 b).1, fun a => let ⟨_, _, _, q⟩ := (P.2 b).2.2.2; (congrArg (e · ^ _) (q a)).trans (l.2 _)⟩
  obtain ⟨i, j, c, ci, z⟩ := exists_complement_indices_eval_ne_zero t₀ o₀
  obtain ⟨ρ', -, -, a, a'⟩ := mp p G W X N _ c i j ev hN ci t₀ z
  obtain ⟨δ, e, pv, ml, sl⟩ := be p G W X k g σ π hh P N _ c i j _ nn hN ci rfl ⟨ev, eq_top_iff.2 (((a' _ ρ lk).2 sp).ge.trans (Submodule.span_le.2 (Set.forall_mem_range.2 fun n =>
    (Submodule.smul_mem_iff _ z).1 (Submodule.subset_span ⟨n, n.2, (a n).symm⟩))))⟩ fun n m => by
      have : π true (cohomologyTraceSeries X n) = π false (cohomologyTraceSeries X n) := sub_eq_zero.1 ((iwasawaAlgebraBasics_holds p k).2.2.1 _ fun v u => (map_sub ..).trans (sub_eq_zero.2
        (cohomologyTraceSeries_const_on_orbit_flats (by have := X.U.sf.1; omega) t₀ o₀ nn hN H s (fun a => (hB a).2) (tq u false) ⟨tq u true, fun b q => congrArg v (ag b q)⟩ m)))
      rw [trace_subquotientMatrix ci (frame_covector_dotProduct_vector_eq_zero X) (keeps_line_and_hyperplane_of_mem_ker X (hN m)), map_mul _ (_ * _), map_mul _ (_ * _), ← cohomologyTraceSeries, this]; ring
  obtain ⟨D, d⟩ := (jet_statement_holds p k).1
  have w := fun v u => lw p G W X k g σ π hh P δ D v d sl u
  refine c2 p k G W g σ D P.1 d _ _ δ e 0 _ ml pv (fun v u => ⟨(w v u).1, fun l y q o => (w v u).2 (by_contra fun n => by simp [not_exists.1 n] at o) l y q (o.trans_le ?_)⟩) e₀ t (by rw [Fintype.sum_bool, if_neg l1, if_pos l0]; exact (w e₀ t).2 ⟨_, l0⟩)
  rw [Fintype.sum_bool]; split_ifs <;> simp
end
theorem noLineKeepsTracesUnderWeights_of_premises (fw : ExistsFrameOfWholeDisc) (mp : MatricesAtTorsionPoint) (c2 : CountForAnyExpectedOrders) (pd : ExistsSecondDiscWithSplitMaps) (be : ExistsIntertwinerTensor) (lw : WeightsAndOrdersOfMixedSlots) : NoLineKeepsTracesUnderWeights := by
  intro p _ Y G _ _ _ α ca kw g7 N l nn tf cl ⟨ψ, lc, n1, r, ρ, lk, sp⟩ H
  obtain ⟨W, τ, χ, g, σ, x, ρ', d, J, u, ok, X, rfl, -, f1, f2, f3⟩ := fw p Y G α ca kw g7
  obtain ⟨ξ, hl⟩ := f3 l cl
  let X : Fd p W := ⟨Y, 2 * Y.g, α, τ, χ, g, σ, x, ρ', d, J, u, ok⟩
  obtain ⟨ev, t, e, o, -⟩ := M.exists_point_cocycle_action X coneFrameCocycles_holds ψ lc (f1 ψ lc) n1
  obtain rfl : ψ = ev.toMonoidHom.comp X.χ := MonoidHom.ext fun y => (e y).trans (congrArg ev (X.k y).symm)
  have hN := (f2 N).1 tf
  obtain rfl := form_eq_zero_of_traces_const_on_lines (X := X) mp c2 pd be lw rfl nn hN t (fun q => o ((Fd.l0 t).1 q)) lk sp fun _ _ t t' o o' b _ m => eval_cohomologyTraceSeries_eq_on_line (X := X) mp hN hl H t t' o o' b m
  exact MonoidHom.ext fun y => toAdd.injective ((hl y).trans (zero_dotProduct _))
end ProPGrothendieck.BigImage₂
