import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition map_apply_ofAdd_eq_conj_of_one continuous_hom_ext_of_topological_generators)
variable {p : ℕ} [Fact p.Prime] {g k g' k' : ℕ} {F G : Type} [Group F] [TopologicalSpace F] [Pf F] [Group G] [TopologicalSpace G]
theorem isConj_ofAdd_mul_map_of_isConj (c : Multiplicative ℤ_[p] →ₜ* G) (c' : Multiplicative ℤ_[p] →ₜ* F) (α : G →ₜ* F) (u : ℤ_[p])
    (h : IsConj (c' (ofAdd u)) (α (c (ofAdd 1)))) (t : ℤ_[p]) : IsConj (c' (ofAdd (u * t))) (α (c (ofAdd t))) := by
  obtain ⟨q, hq⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨q, (map_apply_ofAdd_eq_conj_of_one c c' α.toMonoidHom α.continuous u q hq.symm t).symm⟩
theorem isCuspPowerQuotient_id_zero (S : ProPSurfaceGroup p g k F) : IsCuspPowerQuotient S (.id F) 0 := by
  refine ⟨Function.surjective_id, ?_⟩
  have : Subgroup.normalClosure (Set.range fun i => S.c i (ofAdd ((0 : Fin k → ℤ_[p]) i))) = ⊥ :=
    le_bot_iff.1 (Subgroup.normalClosure_le_normal (by rintro _ ⟨i, rfl⟩; simp))
  rw [this, Subgroup.coe_bot, closure_singleton]
  rfl
theorem cusp_ne_one_and_eq_of_isConj (hT : OrbifoldQuotientLemma2) (hN : NotVirtuallyCommutative F) (S : ProPSurfaceGroup p g k F) (i : Fin k) : S.c i (ofAdd 1) ≠ 1 ∧
    ∀ i' t, IsConj (S.c i' (ofAdd t)) (S.c i (ofAdd 1)) → i' = i ∧ t = 1 := by
  obtain ⟨-, -, h3, h4, -⟩ := hT p g k F F S _ _ (isCuspPowerQuotient_id_zero S) hN i.pos
  have n1 : S.c i (ofAdd 1) ≠ 1 := fun h => one_ne_zero (α := ℤ_[p]) (h3 i _ rfl h)
  refine ⟨n1, fun i' t h => ?_⟩
  obtain ⟨q, hq⟩ := isConj_iff.1 h
  obtain ⟨rfl, r, hr⟩ := h4 i' i q _ _ hq n1
  obtain rfl : q = S.c i' r := hr
  rw [← map_inv, ← map_mul, ← map_mul, mul_inv_cancel_comm, ← mul_inv_eq_one, ← map_inv, ← map_mul] at hq
  exact ⟨rfl, ofAdd.injective (mul_inv_eq_one.1 (h3 i' _ rfl hq))⟩
theorem two_lt_two_mul_genus_add_of_Nv (hT : OrbifoldQuotientLemma2) (hN : NotVirtuallyCommutative F) (S : ProPSurfaceGroup p g k F) : 2 < 2 * g + k := by
  rcases k with _ | k
  swap; · exact (hT p g _ F F S _ _ (isCuspPowerQuotient_id_zero S) hN k.succ_pos).1
  by_contra hg
  obtain ⟨x, -, y, -, h⟩ := hN ⊤
  have c (a : F) (ha : ∀ b ∈ Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (ofAdd 1), Commute a b) (b : F) : Commute a b :=
    mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun (continuous_hom_ext_of_topological_generators S.dense (MulAut.conj a).toMonoidHom (.id F) (by
      change Continuous fun b => a * b * a⁻¹; fun_prop) continuous_id fun b hb => mul_inv_eq_iff_eq_mul.2 (ha b hb)) b)
  refine h (c x (fun a ha => (c a (fun b hb => ?_) x).symm) y)
  have o := S.one
  obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
  · rcases ha with (⟨i, -⟩ | ⟨i, -⟩) | ⟨i, -⟩ <;> exact i.elim0
  have o : Commute (S.a 0) (S.b 0) := by
    simp only [rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at o
    exact commutatorElement_eq_one_iff_commute.1 o
  simp only [Set.range_unique, Set.range_eq_empty, Set.union_empty, Set.mem_union, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [.refl _, o, o.symm, .refl _]
theorem genus_eq_and_exists_cusp_equiv (hT : OrbifoldQuotientLemma2) (hF : OrbifoldQuotientLemma1) (hE : SurfaceMarkingGenusComparison) (hN : NotVirtuallyCommutative F) (S : ProPSurfaceGroup p g k F) (T : ProPSurfaceGroup p g' k' F)
    (h1 : ∀ i, ∃ i' r, IsConj (T.c i' (ofAdd r)) (S.c i (ofAdd 1))) (h2 : ∀ i, ∃ i' r, IsConj (S.c i' (ofAdd r)) (T.c i (ofAdd 1))) :
    g = g' ∧ ∃ (τ : Fin k ≃ Fin k') (u : ℤ_[p]ˣ), ∀ i, IsConj (S.c i (ofAdd (u : ℤ_[p]))) (T.c (τ i) (ofAdd 1)) := by
  choose τ r h1 using h1
  choose σ s h2 using h2
  have a (i) := (cusp_ne_one_and_eq_of_isConj hT hN S i).2 _ _ ((isConj_ofAdd_mul_map_of_isConj _ _ (.id F) _ (h2 (τ i)) (r i)).trans (h1 i))
  have b (i) := (cusp_ne_one_and_eq_of_isConj hT hN T i).2 _ _ ((isConj_ofAdd_mul_map_of_isConj _ _ (.id F) _ (h1 (σ i)) (s i)).trans (h2 i))
  let e : Fin k ≃ Fin k' := ⟨τ, σ, fun i => (a i).1, fun i => (b i).1⟩
  obtain ⟨T', -, -, h⟩ := hF p g' k' F F T _ _ k e.toEmbedding (isCuspPowerQuotient_id_zero T) (fun _ => rfl) fun i hi => (hi (e.surjective i)).elim
  have c (i) : IsConj (S.c i (ofAdd (s (τ i)))) (T.c (τ i) (ofAdd 1)) := by have := h2 (τ i); rwa [(a i).1] at this
  obtain ⟨e1, e2⟩ := hE p g' g k F T' S
  refine ⟨e1.symm, e, ?_⟩
  rcases k with _ | k
  · exact ⟨1, fun i => i.elim0⟩
  exact ⟨Units.mkOfMulEqOne _ _ (a 0).2, fun i => by
    rw [Units.val_mkOfMulEqOne, e2 (fun i => s (τ i)) (fun i => (c i).trans (h i).symm) 0 i]; exact c i⟩
theorem cuspExponent_of_bijective_of_isConj (hT : OrbifoldQuotientLemma2) (hN : NotVirtuallyCommutative F) (S : ProPSurfaceGroup p g k F) (hk : 0 < k) (σ : F →ₜ* F) (hσ : Function.Bijective σ) (v : ℤ_[p])
    (h : ∀ i, ∃ i', IsConj (S.c i' (ofAdd v)) (σ (S.c i (ofAdd 1)))) : S.HasCuspExponent σ v := by
  refine ⟨h, ?_⟩
  rcases g with _ | g
  · exact fun l m _ _ => by simp [ProPSurfaceGroup.om]
  choose s hs using h
  have si : Function.Injective s := fun i i' e => by
    obtain ⟨q, hq⟩ := isConj_iff.1 ((hs i).symm.trans (e ▸ hs i'))
    obtain ⟨q, rfl⟩ := hσ.2 q
    rw [← map_inv, ← map_mul, ← map_mul] at hq
    exact ((cusp_ne_one_and_eq_of_isConj hT hN S i').2 _ _ (isConj_iff.2 ⟨q, hσ.1 hq⟩)).1
  let e := Equiv.ofBijective s (Finite.injective_iff_bijective.1 si)
  obtain ⟨u, hu⟩ := surfaceGroups_EO_holds p _ k k F F S S σ
  obtain ⟨h1, -, h3⟩ := hu fun i => by
    obtain ⟨q, hq⟩ := isConj_iff.1 (hs i)
    rw [← hq, ← Subgroup.topologicalClosure_coe]
    refine (Subgroup.is_normal_topologicalClosure _).conj_mem _ ?_ q
    refine PadicInt.denseRange_natCast.induction_on v ((Subgroup.isClosed_topologicalClosure _).preimage (f := fun v => S.c (s i) (ofAdd v)) (by fun_prop)) fun m => ?_
    rw [← nsmul_one, ofAdd_nsmul, map_pow]
    exact pow_mem (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_range_self (s i)))) _
  rw [← h3 v e.symm.toEmbedding hk g.succ_pos (fun i => by
    have := hs (e.symm i); rwa [show s (e.symm i) = i from e.apply_symm_apply i] at this) fun i hi => (hi (e.symm.surjective i)).elim]
  exact h1
theorem exists_continuous_exponent_character (S : ProPSurfaceGroup p g 0 F) (hg : 0 < g) [IsTopologicalGroup G] (σ : G → F →ₜ* F) (h1 : ∀ q, σ 1 q = q) (h2 : ∀ a b q, σ (a * b) q = σ a (σ b q))
    (h3 : ∀ q, Continuous fun a => σ a q) : ∃ u : G →* ℤ_[p]ˣ, Continuous u ∧ (∀ a, S.HasCuspExponent (σ a) (u a)) ∧
      ∀ a (T : ProPSurfaceGroup p g 0 F) (v : ℤ_[p]ˣ), T.HasCuspExponent (σ a) v → u a = v := by
  classical
  obtain ⟨g, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  obtain ⟨l0, a1, a2, -⟩ := exists_padic_character_trivial_on_cusps S (Pi.single 0 1) 0
  obtain ⟨m0, b1, b2, -⟩ := exists_padic_character_trivial_on_cusps S 0 1
  have h0 : S.om l0 m0 = 1 := by simp [ProPSurfaceGroup.om, a1, a2, b1, b2]
  let u (a : G) := S.om (l0 ∘ σ a) (m0 ∘ σ a)
  have hu (a) (l m : F →ₜ* Multiplicative ℤ_[p]) : S.om (l ∘ σ a) (m ∘ σ a) = u a * S.om l m := by
    obtain ⟨v, hv⟩ := surfaceGroups_EO_holds p _ 0 0 F F S S (σ a)
    have k (l m) := (hv fun i => i.elim0).1 l m (fun i => i.elim0) fun i => i.elim0
    rw [k, show u a = _ from k l0 m0, h0, mul_one]
  let u' : G →* ℤ_[p] := ⟨⟨u, by rw [← h0]; simp only [u, ProPSurfaceGroup.om, Function.comp, h1]⟩, fun a b => by
    have := hu b (l0.comp (σ a)) (m0.comp (σ a))
    change u (a * b) = u a * u b
    rw [mul_comm (u a)]
    refine Eq.trans ?_ this
    simp only [u, ProPSurfaceGroup.om, Function.comp, h2]; rfl⟩
  have uc : Continuous u := by
    simp only [u, ProPSurfaceGroup.om, Function.comp]; fun_prop
  refine ⟨u'.toHomUnits, Units.continuous_iff.2 ⟨uc, uc.comp continuous_inv⟩, fun a => ⟨fun i => i.elim0, fun l m _ _ => hu a l m⟩, fun a T v h => ?_⟩
  obtain ⟨w, hw⟩ := surfaceGroups_EO_holds p _ 0 0 F F T S (.id F)
  obtain ⟨w1, w2, -⟩ := hw fun i => i.elim0
  have w3 (l m : F →ₜ* Multiplicative ℤ_[p]) : T.om l m = w * S.om l m := w1 l m (fun i => i.elim0) fun i => i.elim0
  have := h.2 l0 m0 (fun i => i.elim0) fun i => i.elim0
  rw [w3, h0, mul_one, mul_comm] at this
  exact Units.ext ((w2 Function.surjective_id hg).mul_left_cancel ((w3 (l0.comp (σ a)) (m0.comp (σ a))).symm.trans this))
end ProPGrothendieck.OrbifoldSurfaceGroup
