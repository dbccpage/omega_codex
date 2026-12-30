import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {X : Mx (cy p K Ω) g n P E} {ι : Ω →+* Qb p} {O : Subgroup P} {ψ : O →* ℂ_[p]} {e e' : E} {A : Set P}
omit [Pf P] [Pf E] in
theorem conj_relation_iff_eq_action_apply {x y} : ActionSendsTo X e x y ↔ y = KernelConj X e x := by rw [ActionSendsTo, ← j_kernelConj, X.inj.eq_iff]
omit [Pf P] [Pf E] in
theorem nm_iff_forall_mem_iff : ActionSetCondition X e A ↔ ∀ x, x ∈ A ↔ KernelConj X e x ∈ A := by simp [ActionSetCondition, conj_relation_iff_eq_action_apply]
omit [Pf P] [Pf E] in
theorem nm_pow₂ (a : ActionSetCondition X e A) (m : ℕ) : ActionSetCondition X (e ^ m) A := nm_iff_forall_mem_iff.2 (m.rec (by simp) fun m q x => by rw [pow_succ, map_mul, MulAut.mul_apply, ← q, ← nm_iff_forall_mem_iff.1 a])
omit [Pf P] in
theorem crossedHom_inv_conj_of_mem_ker {f} (m : f ∈ ContinuousTwistedCocycles ψ) (q : O) {x} (o : ψ x = 1) : ψ (q⁻¹ * x * q) = 1 ∧ f (q⁻¹ * x * q) = ψ q⁻¹ * f x := ⟨by rw [map_mul, map_mul, o, mul_one, ← map_mul, inv_mul_cancel, map_one], by
  rw [(continuous_and_cocycle_of_mem_Zc₂ m).2, (continuous_and_cocycle_of_mem_Zc₂ m).2, twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ m).2, map_mul, o]; ring⟩
theorem action_mem_sUnion_cuspGroups (e : E) : ∀ x ∈ ⋃₀ CuspGroups₄ X.S, KernelConj X e x ∈ ⋃₀ CuspGroups₄ X.S := fun x m => W.le_J.2 ((W.le_J.1 m).imp (by simp [·]) fun ⟨i, q, t, a⟩ => by
  obtain ⟨j, c⟩ := (X.mark e _ (j_kernelConj X e)).1 i
  obtain ⟨r, c⟩ := isConj_iff.1 c
  exact ⟨j, KernelConj X e q * r, ofAdd (cy p K Ω (X.π e) * t.toAdd), by rw [← a, map_mul (KernelConj X e), map_mul (KernelConj X e), map_inv, show KernelConj X e (X.S.c i t) = _ from MeasureValuedCocycles.map_apply_ofAdd_eq_conj_of_one _ _ (KernelConj X e).toMonoidHom (continuous_kernelConj_apply X continuous_const continuous_id) _ r c.symm t.toAdd]; group⟩)
variable (X ψ) in
def Bd (e : E) (A : Set P) (f : O → ℂ_[p]) (v : ℂ_[p]) : Prop := ∀ x y : O, x.1 ∈ A → ψ x = 1 → y = KernelConj X e x → ψ y = 1 ∧ f y = v * f x
omit [Pf P] [Pf E] in
theorem Bd.pw {f v} (b : Bd X ψ e A f v) (a : ActionSetCondition X e A) (l : A ⊆ O) (m : ℕ) : Bd X ψ (e ^ m) A f (v ^ m) := m.rec (fun x y _ o q => by simp [show y = x from Subtype.ext (by simpa using q), o]) fun m q x y u o w => by
  have c := (nm_iff_forall_mem_iff.1 a _).1 u
  have d := b x ⟨_, l c⟩ u o rfl
  have := q ⟨_, l c⟩ y c d.1 (by rw [w, pow_succ, map_mul]; rfl)
  exact ⟨this.1, by rw [this.2, d.2, pow_succ, mul_assoc]⟩
theorem exists_crossedHom_of_not_lineGermUnique (Y : LocalTripod X ι) (oO : IsOpen (O : Set P)) (lc : IsLocallyConstant ψ) {i : Y.D →* O} (hi : ∀ d, i d = Y.i d) {R : Fin 2 → Subgroup P} (l : ∀ k, R k ≤ O) {z : E × padicAbsGaloisGroup p} (mz : z ∈ PairsOverPlace X.π.toMonoidHom ι) {d} (j : IsConj (Y.c 1) d)
    (z0 : ActionSendsTo X z.1 (Y.i (Y.c 0)) (Y.i (Y.c 0))) (z1 : ActionSendsTo X z.1 (Y.i (Y.c 1)) (Y.i d)) {e : Fin 2 → E} (he : ∀ k, (e k, z.2) ∈ PairsOverPlace X.π.toMonoidHom ι ∧ ActionSetCondition X (e k) O ∧ ActionSetCondition X (e k) (Set.range Y.i) ∧ ActionSetCondition X (e k) (R k))
    (sp : VanishingCrossedHoms X ψ (Set.range Y.i ∪ ⋃ k, R k) ⊆ VanishingCrossedHoms X ψ O) (n0 : ψ (i (Y.c 0)) ≠ 1) {v} (ph : IsCrossedMapValue Y.T d (ψ.comp i) v) (n : ¬ LineGermUnique X ι ψ (⋃ k, R k)) :
    ∃ k, ∃ m ≠ 0, ∃ f ∈ ContinuousTwistedCocycles ψ, (∃ y : O, y.1 ∈ R k ∧ ψ y = 1 ∧ f y ≠ 0) ∧ Bd X ψ (e k ^ m) (R k) f (v ^ m) := by
  have kc' : ∀ e, Continuous (KernelConj X e) := fun e => continuous_kernelConj_apply X continuous_const continuous_id
  have em := Y.i.continuous.isClosedEmbedding Y.inj
  have ci : Continuous i := continuous_induced_rng.2 (Y.i.continuous.congr fun d => (hi d).symm)
  choose s hs using mem_closed_subgroup_of_tripod_marks_mem Y.T (Y.i.toMonoidHom.range.comap ((KernelConj X z.1).toMonoidHom.comp Y.i.toMonoidHom)) (em.isClosed_range.preimage ((kc' _).comp Y.i.continuous)) (Fin.forall_fin_two.2 ⟨⟨_, conj_relation_iff_eq_action_apply.1 z0⟩, _, conj_relation_iff_eq_action_apply.1 z1⟩)
  replace hs : ∀ x, Y.i (s x) = KernelConj X z.1 (Y.i x) := hs
  let σ : Y.D →* Y.D := .mk' s fun a b => Y.inj (by simp only [hs, map_mul])
  have cσ : Continuous σ := em.isInducing.continuous_iff.2 (((kc' _).comp Y.i.continuous).congr fun x => (hs x).symm)
  have σ0 : σ (kc Y.T 0) = kc Y.T 0 := Y.inj ((hs _).trans (conj_relation_iff_eq_action_apply.1 z0).symm)
  have σ1 : σ (kc Y.T 1) = d := Y.inj ((hs _).trans (conj_relation_iff_eq_action_apply.1 z1).symm)
  have cψ : Continuous (ψ.comp i) := lc.continuous.comp ci
  have ψσ := DFunLike.congr_fun (continuous_hom_ext_kc Y.T (s := (ψ.comp i).comp σ) (cψ.comp cσ) cψ (Fin.forall_fin_two.2 ⟨congrArg (ψ.comp i) σ0, (congrArg (ψ.comp i) σ1).trans (isConj_iff_eq.1 ((ψ.comp i).map_isConj j)).symm⟩))
  obtain ⟨F, mF, F0, F1, rfl⟩ := ph
  have Fσ := congrFun (crossedHom_ext_kc Y.T (f := F ∘ σ) (Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ mF).1.comp cσ, fun a b => by rw [comp, map_mul, (continuous_and_cocycle_of_mem_Zc₂ mF).2, ← ψσ a]; rfl⟩) (Submodule.smul_mem _ (F d) mF) (Fin.forall_fin_two.2 ⟨by simp [σ0, F0], by simp [σ1, F1]⟩))
  have it : ∀ m x, ∃ y, Y.i y = KernelConj X (z.1 ^ m) (Y.i x) ∧ F y = F d ^ m * F x := fun m x => m.rec ⟨x, by simp, by simp⟩ fun m ⟨y, a, b⟩ => ⟨σ y, by rw [pow_succ', map_mul, MulAut.mul_apply, ← a]; exact hs y, (Fσ y).trans (by rw [Pi.smul_apply, b, pow_succ', mul_assoc]; rfl)⟩
  have ze : ∀ k m, ∃ q, z.1 ^ m = e k ^ m * X.j (Y.i q) := fun k m => by
    have nv : ∀ x, ∃ y, Y.i y = KernelConj X (e k)⁻¹ (Y.i x) := fun x => (nm_iff_forall_mem_iff.1 (he k).2.2.1 _).2 ⟨x, by simp⟩
    obtain ⟨q, hq⟩ := (X.ex ((e k)⁻¹ * z.1)).1 (by rw [map_mul, map_inv, inv_mul_eq_one]; exact AlgEquiv.ext fun y => ι.injective (((he k).1 y).trans (mz y).symm))
    obtain ⟨q, rfl⟩ := Y.nm q fun x => (nv (s x)).imp fun y o => by rw [o, hs, ← MulAut.mul_apply, ← map_mul, ← hq, kernelConj_j_eq_conj]; rfl
    exact m.rec ⟨1, by simp⟩ fun m ⟨r, a⟩ => (nv r).elim fun y o => ⟨y * q, by rw [pow_succ, a, map_mul, map_mul, o, j_kernelConj, hq, pow_succ]; simp [mul_assoc]⟩
  simp only [LineGermUnique, not_forall] at n
  obtain ⟨f, ⟨⟨mf, f0⟩, -⟩, f', ⟨mf', f1⟩, ev, nf⟩ := n
  have nr : ∀ᶠ w : E × padicAbsGaloisGroup p in 𝓝 1, ∀ x ∈ Set.univ, KernelConj X w.1 x * x⁻¹ ∈ ψ.ker.map O.subtype := isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
    ((continuous_kernelConj_apply X continuous_fst.fst continuous_snd).mul continuous_snd.inv).continuousAt.eventually_mem ((oO.isOpenMap_subtype_val _ (lc.isOpen_fiber 1)).mem_nhds ⟨1, map_one ψ, by simp⟩)
  obtain ⟨m, ⟨ev, nr⟩, m0⟩ := (((mapClusterPt_one_atTop_pow z).frequently (ev.and nr)).and_eventually (eventually_ne_atTop 0)).exists
  let τ : O →* O := ((KernelConj X (z.1 ^ m)).toMonoidHom.comp O.subtype).codRestrict _ fun x => (mul_mem_cancel_right (inv_mem x.2)).1 (Subgroup.map_subtype_le _ (nr x trivial))
  have ψτ : ∀ x, ψ (τ x) = ψ x := fun x => (nr x trivial).elim fun y o => by rw [show τ x = y * x from Subtype.ext (eq_mul_of_mul_inv_eq o.2.symm), map_mul, show ψ y = 1 from o.1, one_mul]
  have mτ : f ∘ τ ∈ ContinuousTwistedCocycles ψ := Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ mf).1.comp (((kc' _).comp continuous_subtype_val).subtype_mk _), fun a b => by simp only [comp, map_mul, (continuous_and_cocycle_of_mem_Zc₂ mf).2, ψτ]⟩
  choose q hq using fun k => ze k m
  have te : ∀ k (x : O), (τ ((i (q k))⁻¹ * x * i (q k))).1 = KernelConj X (e k ^ m) x := fun k x => show KernelConj X (z.1 ^ m) _ = _ by rw [hq k, map_mul (KernelConj X), kernelConj_j_eq_conj, MulAut.mul_apply]; simp [hi, mul_assoc]
  have fi := congrFun (crossedHom_ext_kc Y.T (f := f ∘ i) (f' := (f (i (Y.c 1)) - f (i (Y.c 0)) / (ψ (i (Y.c 0)) - 1) * (ψ (i (Y.c 1)) - 1)) • F + fun x => f (i (Y.c 0)) / (ψ (i (Y.c 0)) - 1) * (ψ (i x) - 1))
    (Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ mf).1.comp ci, fun a b => by simp [(continuous_and_cocycle_of_mem_Zc₂ mf).2]⟩) (add_mem (Submodule.smul_mem _ _ mF) (Submodule.subset_span ⟨continuous_const.mul (cψ.sub continuous_const), fun a b => by simp; ring⟩))
    (Fin.forall_fin_two.2 ⟨by simp only [Pi.add_apply, Pi.smul_apply, F0, smul_zero, zero_add]; exact (div_mul_cancel₀ _ (sub_ne_zero.2 n0)).symm, by simp only [Pi.add_apply, Pi.smul_apply, F1, smul_eq_mul, mul_one]; exact (sub_add_cancel _ _).symm⟩))
  have ei := (sp (a := f ∘ τ - F d ^ m • f) ⟨sub_mem mτ (Submodule.smul_mem _ _ mf), by
    rintro y ((⟨x, a⟩ | a) | a) o <;> refine sub_eq_zero.2 ?_
    · obtain rfl : y = i x := Subtype.ext (a.symm.trans (hi x).symm)
      obtain ⟨w, b, c⟩ := it m x
      have u : τ (i x) = i w := Subtype.ext ((congrArg (KernelConj X (z.1 ^ m)) (hi x)).trans (b.symm.trans (hi w).symm))
      rw [comp, u, Pi.smul_apply, show f (i w) = _ from fi w, show f (i x) = _ from fi x]
      simp only [Pi.add_apply, Pi.smul_apply, ← u, ψτ, o, c, smul_eq_mul]; ring
    · obtain ⟨k, b⟩ := Set.mem_iUnion.1 a
      have c := crossedHom_inv_conj_of_mem_ker mτ (i (q k)) o
      rw [Pi.smul_apply, f0 y (.inl a) o, smul_zero]
      exact (mul_eq_zero.1 (c.2.symm.trans (f0 _ (.inl (Set.mem_iUnion.2 ⟨k, te k y ▸ (nm_iff_forall_mem_iff.1 (nm_pow₂ (he k).2.2.2 m) _).1 b⟩)) ((ψτ _).trans c.1)))).resolve_left ((Group.isUnit _).map ψ).ne_zero
    · rw [Pi.smul_apply, f0 y (.inr a) o, smul_zero]; exact f0 _ (.inr (action_mem_sUnion_cuspGroups _ _ a)) ((ψτ _).trans o)⟩).2
  replace ev := ev (m.rec (fun y => by simp) fun m o y => by simpa [pow_succ] using (o _).trans (congrArg _ (mz y))) (F d ^ m) fun x y a o => by
    rw [show y = τ x from Subtype.ext (conj_relation_iff_eq_action_apply.1 a)]; exact sub_eq_zero.1 (ei x (.inl x.2) o)
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen oO).isCompact
  obtain ⟨M, M0, hM⟩ := exists_pow_eq_one_of_isLocallyConstant lc
  obtain ⟨k, y, a⟩ : ∃ k, ∃ y : O, y.1 ∈ R k ∧ ψ y = 1 ∧ f' y ≠ 0 := by
    by_contra! u
    exact nf ⟨mf', fun y a o => a.elim (fun a => (Set.mem_iUnion.1 a).elim fun k b => u k y b o) fun a => f1 y (.inr a) o⟩
  have := Bd.pw (f := f') (v := F d ^ m * ψ (i (q k))⁻¹) (fun x y _ o w => by
    have c := crossedHom_inv_conj_of_mem_ker mf' (i (q k)) o
    rw [show y = τ _ from Subtype.ext (w.trans (te k x).symm), ψτ, ev _ (τ _) (conj_relation_iff_eq_action_apply.2 rfl) c.1, c.2]
    exact ⟨c.1, (mul_assoc ..).symm⟩) (nm_pow₂ (he k).2.2.2 m) (l k) M
  rw [mul_pow, hM, mul_one, ← pow_mul, ← pow_mul] at this
  exact ⟨k, _, mul_ne_zero m0 M0, f', mf', ⟨y, a⟩, this⟩
omit [Pf E] in
theorem card_eigenvalues_le_card {R : Subgroup P} (l : R ≤ O) (c : IsClosed (O : Set P)) {S : Finset P} (hS : (R : Set P) = closure (Subgroup.closure (S : Set P))) (a : ActionSetCondition X e R) {I : Type} [Fintype I] (ψ : I → O →* ℂ_[p]) (f : I → O → ℂ_[p]) (v : I → ℂ_[p]) (iv : Injective v)
    (s : ∀ i j (y : O), y.1 ∈ R → ψ i y = ψ j y) (h : ∀ i, f i ∈ ContinuousTwistedCocycles (ψ i) ∧ (∃ y : O, y.1 ∈ R ∧ ψ i y = 1 ∧ f i y ≠ 0) ∧ Bd X (ψ i) e R (f i) (v i)) : Fintype.card I ≤ S.card := by
  let B := {y : O // y.1 ∈ R ∧ ∀ i, ψ i y = 1}
  let t : B → B := fun y => ⟨⟨_, l ((nm_iff_forall_mem_iff.1 a _).1 y.2.1)⟩, (nm_iff_forall_mem_iff.1 a _).1 y.2.1, fun i => ((h i).2.2 y _ y.2.1 (y.2.2 i) rfl).1⟩
  have li := End.eigenvectors_linearIndependent' (LinearMap.funLeft ℂ_[p] ℂ_[p] t) v iv (fun i (y : B) => f i y) fun i => ⟨End.mem_eigenspace_iff.2 (funext fun y => ((h i).2.2 y _ y.2.1 (y.2.2 i) rfl).2),
    fun o => (h i).2.1.elim fun y u => u.2.2 (congrFun o ⟨y, u.1, fun j => (s j i y u.1).trans u.2.1⟩)⟩
  have sR : ∀ x ∈ S, x ∈ R := fun x m => hS.ge (subset_closure (Subgroup.subset_closure m))
  rcases isEmpty_or_nonempty I with _ | ⟨⟨i₀⟩⟩
  · simp
  simpa using (Fintype.linearIndependent_iff.2 fun w o => Fintype.linearIndependent_iff.1 li w (funext fun y => by
    let D : Subgroup O := ⟨⟨⟨{x | x.1 ∈ R ∧ ∑ i, w i * f i x = 0}, fun {x x'} u u' => ⟨mul_mem u.1 u'.1, by
      simp only [(continuous_and_cocycle_of_mem_Zc₂ (h _).1).2, mul_add, Finset.sum_add_distrib, fun i => s i i₀ x u.1, mul_left_comm (w _), ← Finset.mul_sum]; rw [u.2, u'.2, mul_zero, add_zero]⟩⟩, one_mem R, by simp [twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ (h _).1).2]⟩, fun {x} u => ⟨inv_mem u.1, by
      simp only [twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ (h _).1).2, mul_neg, Finset.sum_neg_distrib, fun i => s i i₀ x⁻¹ (inv_mem u.1), mul_left_comm (w _), ← Finset.mul_sum]; rw [u.2, mul_zero, neg_zero]⟩⟩
    have := (Subgroup.mem_map_iff_mem O.subtype_injective).1 (closure_minimal ((Subgroup.closure_le (D.map O.subtype)).2 fun x m => ⟨⟨x, l (sR x m)⟩, ⟨sR x m, by simpa using congrFun o ⟨x, m⟩⟩, rfl⟩)
      (c.isClosedEmbedding_subtypeVal.isClosedMap _ (((hS ▸ isClosed_closure : IsClosed (R : Set P)).preimage continuous_subtype_val).inter (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_and_cocycle_of_mem_Zc₂ (h i).1).1) continuous_const))) (hS.le y.2.1))
    simpa using this.2) : LinearIndependent ℂ_[p] fun i (x : S) => f i ⟨x, l (sR x x.2)⟩).fintype_card_le_finrank
end ProPGrothendieck.MotivicMarkedExtensions.G
