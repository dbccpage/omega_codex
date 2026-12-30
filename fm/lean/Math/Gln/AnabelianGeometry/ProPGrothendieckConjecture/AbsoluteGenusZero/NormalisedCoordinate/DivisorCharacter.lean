import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open scoped Classical
section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
theorem exists_finite_constants_fixing_mem_adjoin {W z : F} (h : z ∈ k⟮W⟯) : ∃ S : Set k, S.Finite ∧ ∀ γ : F →+* F, (∀ c ∈ S, γ (algebraMap k F c) = algebraMap k F c) → γ W = W → γ z = z := by
  induction h using adjoin_induction with
  | mem x hx => exact ⟨∅, Set.finite_empty, fun γ _ e => by rw [Set.mem_singleton_iff.1 hx, e]⟩
  | algebraMap c => exact ⟨{c}, Set.finite_singleton c, fun γ e _ => e c rfl⟩
  | add x y _ _ a b =>
    obtain ⟨S, s, a⟩ := a
    obtain ⟨T, t, b⟩ := b
    exact ⟨S ∪ T, s.union t, fun γ e f => by rw [map_add, a γ (fun c m => e c (.inl m)) f, b γ (fun c m => e c (.inr m)) f]⟩
  | inv x _ a =>
    obtain ⟨S, s, a⟩ := a
    exact ⟨S, s, fun γ e f => by rw [map_inv₀, a γ e f]⟩
  | mul x y _ _ a b =>
    obtain ⟨S, s, a⟩ := a
    obtain ⟨T, t, b⟩ := b
    exact ⟨S ∪ T, s.union t, fun γ e f => by rw [map_mul, a γ (fun c m => e c (.inl m)) f, b γ (fun c m => e c (.inr m)) f]⟩
theorem transcendental_of_trdeg_one_le_adjoin {M : IntermediateField k F} {x : F} (t : Algebra.trdeg k M = 1) (l : M ≤ k⟮x⟯) : Transcendental k x := fun a => by
  have := isAlgebraic_adjoin_simple a.isIntegral
  have : Algebra.IsAlgebraic k M := Algebra.IsAlgebraic.of_injective (inclusion l) (inclusion_injective l)
  rw [trdeg_eq_zero] at t
  exact zero_ne_one t
theorem adjoin_crossRatio_eq_adjoin {a b c : k} {w : F} (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) (t : Transcendental k w) :
    k⟮xr (algebraMap k F a) (algebraMap k F b) (algebraMap k F c) w⟯ = k⟮w⟯ := by
  have n := fun {x y : k} (h : x ≠ y) => sub_ne_zero.2 ((algebraMap k F).injective.ne h)
  have wb : w - algebraMap k F b ≠ 0 := sub_ne_zero.2 fun e => t (e ▸ isAlgebraic_algebraMap b)
  have q := fun (K : IntermediateField k F) x => K.algebraMap_mem x
  refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
  · have := mem_adjoin_simple_self k w
    exact div_mem (mul_mem (sub_mem this (q _ _)) (sub_mem (q _ _) (q _ _))) (mul_mem (sub_mem this (q _ _)) (sub_mem (q _ _) (q _ _)))
  · generalize e : xr (algebraMap k F a) (algebraMap k F b) (algebraMap k F c) w = W
    have m := mem_adjoin_simple_self k W
    have d : W * (algebraMap k F c - algebraMap k F a) - (algebraMap k F c - algebraMap k F b) =
        (algebraMap k F c - algebraMap k F b) * (algebraMap k F b - algebraMap k F a) / (w - algebraMap k F b) := by
      rw [← e, xr]; field_simp [n ca]; ring
    have : w = algebraMap k F b + (algebraMap k F c - algebraMap k F b) * (algebraMap k F b - algebraMap k F a) /
        (W * (algebraMap k F c - algebraMap k F a) - (algebraMap k F c - algebraMap k F b)) := by
      rw [d]; field_simp [n cb, n ab.symm]; ring
    rw [this]
    exact add_mem (q _ _) (div_mem (mul_mem (sub_mem (q _ _) (q _ _)) (sub_mem (q _ _) (q _ _))) (sub_mem (mul_mem m (sub_mem (q _ _) (q _ _))) (sub_mem (q _ _) (q _ _))))
theorem crossRatio_injective_last {a b c x y : k} (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) (xb : x ≠ b) (yb : y ≠ b) (h : xr a b c x = xr a b c y) : x = y := by
  have n := fun {x y : k} (h : x ≠ y) => sub_ne_zero.2 h
  rw [xr, xr, div_eq_div_iff (mul_ne_zero (n xb) (n ca)) (mul_ne_zero (n yb) (n ca))] at h
  exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (n ab) (n ca)) (n cb)) (by linear_combination h)
end
theorem cyclotomicCharacter_eq_of_ringHom_comm (p : ℕ) [Fact p.Prime] {Ω k : Type} [Field Ω] [Field k] [CharZero Ω] [CharZero k] [IsAlgClosed Ω] [IsAlgClosed k] (ι : Ω →+* k) (s : RingAut Ω) (g : RingAut k)
    (h : ∀ y, ι (s y) = g (ι y)) : cyclotomicCharacter k p g = cyclotomicCharacter Ω p s := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  obtain ⟨μ, m⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ n)
  have m' := m.map_of_injective ι.injective
  have := h μ
  rw [cyclotomicCharacter.spec p s μ m.pow_eq_one, cyclotomicCharacter.spec p g _ m'.pow_eq_one, map_pow] at this
  exact ZMod.val_injective _ (m'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) this.symm)
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} {a b c d : Cusp₂ S} {κ α : CuspidalAut S}
  {k : Type} [Field k] {u : Subgroup P → Cusp₂ S → k} {ζ : ℕ → k}
theorem mp_inv_mul_eq_self (h : CuspidalAut.mp α O = O) (i : CuspidalAut.mp κ O = O) : CuspidalAut.mp (α⁻¹ * κ) O = O := by
  have : CuspidalAut.mp (α⁻¹ * α) O = O := by rw [inv_mul_cancel]; exact Subgroup.map_id O
  rw [CuspidalAut.mp_mul, h] at this
  rw [CuspidalAut.mp_mul, i, this]
theorem kp_inv_mul (H : AllLayersGenusZero S) (l : IsLayer₂ S O) (h : CuspidalAut.PreservesLayerAndCuspClasses α O) (i : CuspidalAut.PreservesLayerAndCuspClasses κ O) : CuspidalAut.PreservesLayerAndCuspClasses (α⁻¹ * κ) O := ⟨mp_inv_mul_eq_self h.1 i.1, fun a => by
  rw [← (((H O l).2.2.2 α).2 _ _).1, h.1, show α.1.2.2 ((α⁻¹ * κ).1.2.2 a) = κ.1.2.2 a by simp]
  exact (i.2 a).trans (h.2 a).symm⟩
theorem crossRatio_self_eq_one (A : At u ζ) (l : IsLayer₂ S O) (s : ThreeDistinctCuspClasses O a b c) : cr u O a b c c = 1 :=
  (div_eq_one_iff_eq (mul_ne_zero (sub_ne_zero.2 (mt (A.sep _ _ _ l).1 s.2.2)) (sub_ne_zero.2 (mt (A.sep _ _ _ l).1 s.2.1)))).2 (mul_comm _ _)
theorem exists_crossRatio_covering_eq_root (H : AllLayersGenusZero S) (l : IsLayer₂ S O) (A : At u ζ) (s : ThreeDistinctCuspClasses O a b c) (t : ThreeDistinctCuspClasses O a b d) (n : ℕ) {v : k} (e : v ^ p ^ n = cr u O a b c d) :
    ∃ x, ¬ SameCuspClass (sb O a b n) x b ∧ cr u (sb O a b n) a b c x = v := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have z := (H.mv l A (κ := 1) ⟨Subgroup.map_id O, fun _ => .rfl⟩ s t O.one_mem O.one_mem (one_smul _ _).symm (one_smul _ _).symm n).1
  obtain ⟨j, o, f⟩ := (A.prim n).eq_pow_of_pow_eq_one (ξ := v / cr u (sb O a b n) a b c d) (by rw [div_pow, e, ← A.root O a b c d n l s t, div_self (pow_ne_zero _ z)])
  have K := (H O l).2.1
  obtain ⟨i, -, m, w⟩ := K.cusp a
  have y := (m _).2 (dvd_mul_right _ (j : ℤ_[p]))
  refine ⟨_, mt (.mono (coveringSubgroup_le n)) (t.cl ⟨_, y, rfl⟩).2.2, ?_⟩
  have : (j : ℤ_[p]).appr n = j := by
    have := congrArg ZMod.val (PadicInt.zmod_congr_of_sub_mem_span n (j : ℤ_[p]) _ j (PadicInt.appr_spec n _) (by simp))
    rwa [ZMod.val_cast_of_lt (PadicInt.appr_lt _ _), ZMod.val_cast_of_lt o] at this
  rw [A.deck O a b c d n l s t _ y, w _ _ _ (K.ps a b), show dv O a b a = 1 by simp [dv, SameCuspClass.rfl, s.1], mul_one, this, f, div_mul_cancel₀ _ z]
theorem exists_character_with_divisor (H : AllLayersGenusZero S) (l : IsLayer₂ S O) (A : At u ζ) (s : ThreeDistinctCuspClasses O a b c) (D : Finset k) (e : k → ℤ_[p]) (h : ∀ v ∈ D, ∃ d, ¬ SameCuspClass O d b ∧ cr u O a b c d = v) :
    ∃ ψ, IsCuspCharacter O (fun d => if SameCuspClass O d b then -∑ v ∈ D, e v else if cr u O a b c d ∈ D then e (cr u O a b c d) else 0) ψ := by
  obtain ⟨T, -, t, -⟩ := (H O l).1.2
  have q := fun x y => A.sep O x y l
  have cc := fun {x y} (h : SameCuspClass O x y) => show cr u O a b c x = cr u O a b c y by rw [cr, (q _ _).2 h, cr]
  refine (H O l).2.1.ex T _ t (fun x y h => by simp only [cc h, show SameCuspClass O x b ↔ SameCuspClass O y b from ⟨h.symm.trans, h.trans⟩]) ?_
  obtain ⟨b', ⟨m, i⟩, j⟩ := t b
  rw [Finset.sum_ite, show T.filter (SameCuspClass O · b) = {b'} from Finset.ext fun x => by
    simpa using ⟨fun h => j x ⟨h.1, h.2.symm⟩, fun h => h ▸ ⟨m, i.symm⟩⟩, Finset.sum_singleton, ← Finset.sum_filter, neg_add_eq_zero]
  refine (Finset.sum_bij (fun x _ => cr u O a b c x) (fun x h => (Finset.mem_filter.1 h).2) (fun x h y h' f => ?_) (fun v m => ?_) fun _ _ => rfl).symm
  · simp only [Finset.mem_filter] at h h'
    exact (t x).unique ⟨h.1.1, .rfl⟩ ⟨h'.1.1, (q _ _).1 (crossRatio_injective_last (mt (q _ _).1 s.1) (mt (q _ _).1 s.2.1) (mt (q _ _).1 s.2.2) (mt (q _ _).1 h.1.2) (mt (q _ _).1 h'.1.2) f)⟩
  · obtain ⟨x, n, rfl⟩ := h v m
    obtain ⟨y, ⟨o, f⟩, -⟩ := t x
    exact ⟨y, by simp only [Finset.mem_filter]; exact ⟨⟨o, mt f.trans n⟩, cc f ▸ m⟩, (cc f).symm⟩
end
end ProPGrothendieck.AbsoluteGenusZero
