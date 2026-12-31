import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Splittings
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.StableFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Topology
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {V W : Type} [Group V] [Group W] (j : W →* V) [Fintype (V ⧸ j.range)] (ψ χ : V →* ℂ_[p])
theorem sa_inv (φ : V → ℂ_[p]) (h : ∀ g o, φ (g * j o) = φ g) (e : V → V) (he : ∀ a b, (e a)⁻¹ * e b ∈ j.range → a⁻¹ * b ∈ j.range) :
    ∑ q : V ⧸ j.range, φ (e q.out) = ∑ q : V ⧸ j.range, φ q.out := by
  refine Fintype.sum_bijective (fun q => (e q.out : V ⧸ j.range)) (Finite.injective_iff_bijective.1 fun a b m => ?_) _ _ fun q => ?_
  · rw [← a.out_eq', ← b.out_eq']
    exact QuotientGroup.eq.2 (he _ _ (QuotientGroup.eq.1 m))
  · obtain ⟨⟨_, o, rfl⟩, t⟩ := QuotientGroup.mk_out_eq_mul j.range (e q.out)
    rw [t, h]
def saT (β v c : V → ℂ_[p]) (x : V) : ℂ_[p] := (Fintype.card (V ⧸ j.range) : ℂ_[p])⁻¹ * ∑ q : V ⧸ j.range, (β (x * q.out) - ψ x * χ x * β q.out - v x * χ x * c q.out)
def isCosetExtension (b : W → ℂ_[p]) (β v c : V → ℂ_[p]) : Prop := ∀ g o, β (g * j o) = β g + ψ g * χ g * b o + v g * χ g * c (j o)
theorem sa_n (a : ℂ_[p]) : (Fintype.card (V ⧸ j.range) : ℂ_[p])⁻¹ * ∑ _ : V ⧸ j.range, a = a := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
variable {j ψ χ} {b b' : W → ℂ_[p]} {β β' v c : V → ℂ_[p]}
theorem sa_sub : saT j ψ χ β v c - saT j ψ χ β' v c = saT j ψ χ (β - β') 0 0 := funext fun x => by
  simp only [saT, Pi.sub_apply, Pi.zero_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun q _ => by ring)
theorem sa_self (h : ∀ x y, β (x * y) = β x + ψ x * χ x * β y + v x * χ x * c y) : saT j ψ χ β v c = β := funext fun x => by
  rw [saT, ← sa_n j (β x)]
  congr 1
  exact Finset.sum_congr rfl fun q _ => by rw [h]; ring
omit [Fintype (V ⧸ j.range)] in
theorem isCosetExtension_sub (h : isCosetExtension j ψ χ b β v c) (h' : isCosetExtension j ψ χ b' β' v c) : isCosetExtension j ψ χ (b - b') (β - β') 0 0 := fun g o => by
  simp only [Pi.sub_apply, Pi.zero_apply, h g o, h' g o]; ring
theorem cosetAverage_mem_coboundaries (h : isCosetExtension j ψ χ b β 0 0) (m : b ∈ TwistedCoboundaries (ψ.comp j * χ.comp j)) : saT j ψ χ β 0 0 ∈ TwistedCoboundaries (ψ * χ) := by
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 m
  refine Submodule.mem_span_singleton.2 ⟨-((Fintype.card (V ⧸ j.range) : ℂ_[p])⁻¹ * ∑ q : V ⧸ j.range, (β q.out - t * (ψ q.out * χ q.out))), funext fun x => ?_⟩
  have := sa_inv j (fun g => β g - t * (ψ g * χ g)) (fun g o => by simp only [h g o, map_mul]; simp; ring) (x * ·) fun a b m => by simpa [mul_assoc] using m
  have e : ∑ q : V ⧸ j.range, (β (x * q.out) - ψ x * χ x * β q.out - 0 * χ x * 0) = ∑ q : V ⧸ j.range, (β (x * q.out) - t * (ψ (x * q.out) * χ (x * q.out))) -
      ψ x * χ x * ∑ q : V ⧸ j.range, (β q.out - t * (ψ q.out * χ q.out)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by simp only [map_mul]; ring
  simp only [saT, Pi.zero_apply, e, this, Pi.smul_apply, smul_eq_mul, MonoidHom.mul_apply]
  ring
theorem sa_D (n : j.range.Normal) (h : isCosetExtension j ψ χ b β 0 0) {D : Submodule ℂ_[p] (W → ℂ_[p])} (m : TwistedCoboundaries ((ψ * χ).comp j) ≤ D)
    (s : ∀ (g : V) (f : W → W), (∀ o, j (f o) = g⁻¹ * j o * g) → b ∘ f ∈ D) : saT j ψ χ β 0 0 ∘ j ∈ D := by
  choose f hf using fun (g : V) (o : W) => n.conj_mem' _ ⟨o, rfl⟩ g
  have : saT j ψ χ β 0 0 ∘ j = (Fintype.card (V ⧸ j.range) : ℂ_[p])⁻¹ • ∑ q : V ⧸ j.range, ((ψ q.out * χ q.out) • (b ∘ f q.out) - β q.out • fun u => (ψ * χ).comp j u - 1) := funext fun o => by
    simp only [saT, Function.comp, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul, MonoidHom.comp_apply, MonoidHom.mul_apply, Pi.zero_apply]
    refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
    rw [show j o * q.out = q.out * j (f q.out o) by rw [hf]; group, h]
    simp only [Pi.zero_apply]; ring
  rw [this]
  exact D.smul_mem _ (sum_mem fun q _ => sub_mem (D.smul_mem _ (s _ _ (hf _))) (D.smul_mem _ (m (Submodule.subset_span rfl))))
theorem sa_ex (i : Function.Injective j) (S : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) →ₗ[ℂ_[p]] W → ℂ_[p]) : ∃ (β : (V → ℂ_[p]) → (V → ℂ_[p]) → V → ℂ_[p]) (T : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p]),
    (∀ v c, T v c = saT j ψ χ (β v c) v c) ∧ ∀ v c, (∀ x y, v (x * y) = v x + ψ x * v y) → (∀ x y, c (x * y) = c x + χ x * c y) →
      (∀ x y, S v c (x * y) = S v c x + ψ (j x) * χ (j x) * S v c y + v (j x) * χ (j x) * c (j y)) → isCosetExtension j ψ χ (S v c) (β v c) v c := by
  obtain ⟨t, r, e1, e2, e3⟩ : ∃ (t : V → V) (r : V → W), (∀ g o, t (g * j o) = t g) ∧ (∀ g o, r (g * j o) = r g * o) ∧ ∀ g, t g * j (r g) = g := by
    choose r hr using fun g : V => QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : V ⧸ j.range))
    have e1 : ∀ g o, ((g * j o : V) : V ⧸ j.range) = g := fun g o => QuotientGroup.mk_mul_of_mem g ⟨o, rfl⟩
    exact ⟨fun g => (g : V ⧸ j.range).out, r, fun g o => congrArg Quotient.out (e1 g o), fun g o => i (by rw [map_mul, hr, hr, e1, mul_assoc]), fun g => by rw [hr, mul_inv_cancel_left]⟩
  obtain ⟨β, hβ⟩ : ∃ β : (V → ℂ_[p]) → (V → ℂ_[p]) → V → ℂ_[p], ∀ v c g, β v c g = ψ (t g) * χ (t g) * S v c (r g) + v (t g) * χ (t g) * c (j (r g)) := ⟨_, fun _ _ _ => rfl⟩
  refine ⟨β, LinearMap.mk₂ ℂ_[p] (fun v c => saT j ψ χ (β v c) v c) ?_ ?_ ?_ ?_, fun v c => LinearMap.mk₂_apply .., fun v c hv hc h g o => ?_⟩
  iterate 4
    intros
    funext x
    simp only [saT, hβ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have := e3 g
  rw [hβ, hβ, e1, e2, h]
  generalize t g = s at this
  generalize r g = u at this
  subst this
  simp only [map_mul, hv, hc]
  ring
variable (h : isCosetExtension j ψ χ b β v c) (hv : ∀ x y, v (x * y) = v x + ψ x * v y) (hc : ∀ x y, c (x * y) = c x + χ x * c y)
include h hv hc
theorem sa_mv (x : V) (e : V → V) (he : ∀ a b, (e a)⁻¹ * e b ∈ j.range → a⁻¹ * b ∈ j.range) : saT j ψ χ β v c x =
    (Fintype.card (V ⧸ j.range) : ℂ_[p])⁻¹ * ∑ q : V ⧸ j.range, (β (x * e q.out) - ψ x * χ x * β (e q.out) - v x * χ x * c (e q.out)) := by
  have := sa_inv j (fun g => β (x * g) - ψ x * χ x * β g - v x * χ x * c g) (fun g o => by
    simp only [← mul_assoc x, h g o, h (x * g) o, hv, hc, map_mul]; ring) e he
  rw [saT, this]
theorem cosetAverage_mul (x y : V) : saT j ψ χ β v c (x * y) = saT j ψ χ β v c x + ψ x * χ x * saT j ψ χ β v c y + v x * χ x * c y := by
  rw [sa_mv h hv hc x (y * ·) fun a b m => by simpa [mul_assoc] using m, ← sa_n j (v x * χ x * c y), saT, saT, mul_left_comm (ψ x * χ x), ← mul_add, ← mul_add, Finset.mul_sum,
    Finset.mul_sum _ _ (ψ x * χ x), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by simp only [mul_assoc x y, hv, hc, map_mul]; ring
end
section
variable {p : ℕ} [Fact p.Prime] {V W : Type} [Group V] [Group W] [TopologicalSpace V] [TopologicalSpace W] [IsTopologicalGroup V]
omit [IsTopologicalGroup V] in
theorem sa_fix {ψ : Pt p V} {N A} (s : IsStableCocycleSubmodule N ψ A) (n : ψ ≠ 1) (e : V ≃* V) (m : ⇑e ∈ N) (x : V) : ψ (e x) = ψ x := by
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 n
  obtain ⟨y, rfl⟩ := e.surjective y
  have := (mem_Zc_iff_continuous_cocycle.1 (s.2.1 (s.2.2 _ m _ (s.1 (Submodule.subset_span rfl))))).2 x y
  simp only [Function.comp, map_mul] at this
  exact mul_right_cancel₀ (sub_ne_zero.2 (show ψ (e y) ≠ 1 from hy)) (by linear_combination this)
theorem continuous_cosetAverage {j : W →* V} (o : IsOpenEmbedding j) [Fintype (V ⧸ j.range)] {ψ χ : V →* ℂ_[p]} {b : W → ℂ_[p]} {β v c : V → ℂ_[p]} (h : isCosetExtension j ψ χ b β v c) (c1 : Continuous ψ) (c2 : Continuous χ)
    (cb : Continuous b) (cv : Continuous v) (cc : Continuous c) : Continuous (saT j ψ χ β v c) := by
  have cβ : Continuous β := continuous_iff_continuousAt.2 fun g => by
    have e : β ∘ (Homeomorph.mulLeft g ∘ j) = fun o => β g + ψ g * χ g * b o + v g * χ g * c (j o) := funext (h g)
    have := (((Homeomorph.mulLeft g).isOpenEmbedding.comp o).continuousAt_iff (g := β) (x := 1)).1 (Continuous.continuousAt (by
      rw [e]
      exact (continuous_const.add (continuous_const.mul cb)).add (continuous_const.mul (cc.comp o.continuous))))
    simpa using this
  unfold saT
  fun_prop
theorem sa_core (j : W →* V) (o : IsOpenEmbedding j) (n : j.range.Normal) [Finite (V ⧸ j.range)] (N : Set (V → V)) (N₀ : Set (W → W))
    (hN : ∀ k ∈ N, ∃ e : V ≃* V, ⇑e = k ∧ Continuous e ∧ (∀ y, e y ∈ j.range → y ∈ j.range) ∧ ∃ k₀ ∈ N₀, ∀ o, j (k₀ o) = e (j o)) (ψ χ : Pt p V) (A C) (D : Submodule ℂ_[p] (W → ℂ_[p]))
    (c1 : Continuous ψ) (c2 : Continuous χ) (n1 : ψ.comp j ≠ 1) (n2 : χ.comp j ≠ 1) (sA : IsStableCocycleSubmodule N ψ A) (sC : IsStableCocycleSubmodule N χ C) (m : TwistedCoboundaries ((ψ * χ).comp j) ≤ D)
    (s : ∀ b ∈ D, ∀ (g : V) (f : W → W), (∀ o, j (f o) = g⁻¹ * j o * g) → b ∘ f ∈ D)
    (H : HasInvariantPrimitives N₀ (ψ.comp j) (χ.comp j) (A.map (LinearMap.funLeft _ _ j)) (TwistedCoboundaries (χ.comp j)) (C.map (LinearMap.funLeft _ _ j)) D) :
    HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) C (ContinuousTwistedCocycles (ψ * χ) ⊓ D.comap (LinearMap.funLeft _ _ j)) := by
  have := Fintype.ofFinite (V ⧸ j.range)
  obtain ⟨S, H⟩ := H
  replace H := fun v a c b => H (v ∘ j) ⟨v, a, rfl⟩ (c ∘ j) ⟨c, b, rfl⟩
  obtain ⟨β, T, hT, hβ⟩ := sa_ex (ψ := ψ) (χ := χ) o.injective (S.compl₁₂ (LinearMap.funLeft _ _ j) (LinearMap.funLeft _ _ j))
  replace hβ : ∀ v ∈ A, ∀ c ∈ C, isCosetExtension j ψ χ (S (v ∘ j) (c ∘ j)) (β v c) v c := fun v a c b => hβ v c (mem_Zc_iff_continuous_cocycle.1 (sA.2.1 a)).2 (mem_Zc_iff_continuous_cocycle.1 (sC.2.1 b)).2 (H v a c b).1.2
  have hP : ∀ v ∈ A, ∀ c ∈ C, IsCupProductPrimitive₂ ψ χ v c (saT j ψ χ (β v c) v c) := fun v a c b => by
    have cv := mem_Zc_iff_continuous_cocycle.1 (sA.2.1 a)
    have cc := mem_Zc_iff_continuous_cocycle.1 (sC.2.1 b)
    refine ⟨?_, cosetAverage_mul (hβ v a c b) cv.2 cc.2⟩
    exact continuous_cosetAverage o (hβ v a c b) c1 c2 (H v a c b).1.1 cv.1 cc.1
  have hE : ∀ v ∈ A, ∀ c ∈ C, ∀ b' : V → ℂ_[p], (∀ x y, b' (x * y) = b' x + ψ x * χ x * b' y + v x * χ x * c y) → S (v ∘ j) (c ∘ j) - b' ∘ j ∈ TwistedCoboundaries (ψ.comp j * χ.comp j) →
      saT j ψ χ (β v c) v c - b' ∈ TwistedCoboundaries (ψ * χ) := fun v a c b b' h h' => by
    have := cosetAverage_mem_coboundaries (isCosetExtension_sub (hβ v a c b) (b' := b' ∘ j) (β' := b') fun g o => h g (j o)) h'
    rwa [← sa_sub (v := v) (c := c), sa_self h] at this
  refine ⟨T, fun v a c b => ?_⟩
  simp only [hT]
  refine ⟨hP v a c b, fun e _ => ?_, fun e => ?_, fun k hk => ?_⟩
  · rw [← sub_neg_eq_add]
    refine hE v a c b (-c) (fun x y => ?_) ?_
    · simp only [e, Pi.neg_apply, Pi.sub_apply, Pi.one_apply, (mem_Zc_iff_continuous_cocycle.1 (sC.2.1 b)).2]; ring
    · have := (H v a c b).2.1 (by rw [e]; rfl) n1
      rwa [← sub_neg_eq_add] at this
  · refine hE v a c b (v * χ) (fun x y => ?_) ((H v a c b).2.2.1 (by rw [e]; rfl))
    simp only [e, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, (mem_Zc_iff_continuous_cocycle.1 (sA.2.1 a)).2, map_mul]; ring
  obtain ⟨e, rfl, ce, he, k₀, m₀, h₀⟩ := hN k hk
  have f1 := sa_fix sA (by rintro rfl; exact n1 rfl) e hk
  have f2 := sa_fix sC (by rintro rfl; exact n2 rfl) e hk
  have a' := sA.2.2 _ hk v a
  have b' := sC.2.2 _ hk c b
  have e1 : saT j ψ χ (β v c) v c ∘ e = saT j ψ χ (β v c ∘ e) (v ∘ e) (c ∘ e) := funext fun x => by
    rw [Function.comp, sa_mv (hβ v a c b) (mem_Zc_iff_continuous_cocycle.1 (sA.2.1 a)).2 (mem_Zc_iff_continuous_cocycle.1 (sC.2.1 b)).2 (e x) e fun s t m => he _ (by rwa [map_mul, map_inv])]
    simp only [saT, Function.comp, map_mul, f1, f2]
  have e2 := isCosetExtension_sub (hβ _ a' _ b') (b' := S (v ∘ j) (c ∘ j) ∘ k₀) (β' := β v c ∘ e) fun g o => by
    simp only [Function.comp_apply, map_mul, ← h₀, hβ v a c b (e g) (k₀ o), f1, f2]
  have e3 := (H v a c b).2.2.2 k₀ m₀
  rw [show (v ∘ j) ∘ k₀ = (v ∘ e) ∘ j from funext fun o => congrArg v (h₀ o), show (c ∘ j) ∘ k₀ = (c ∘ e) ∘ j from funext fun o => congrArg c (h₀ o)] at e3
  refine ⟨⟨mem_Zc_iff_continuous_cocycle.2 ⟨(hP _ a' _ b').1.sub ((hP v a c b).1.comp ce), fun x y => ?_⟩, ?_⟩, ?_⟩
  · simp only [Pi.sub_apply, Function.comp_apply, map_mul, (hP _ a' _ b').2 x y, (hP v a c b).2 (e x) (e y), f1, f2, MonoidHom.mul_apply]; ring
  · rw [e1, sa_sub]
    exact sa_D n e2 m (s _ e3.1)
  · split_ifs with t
    · rw [e1, sa_sub]
      refine cosetAverage_mem_coboundaries e2 ?_
      have := e3.2
      rwa [if_pos] at this
      obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 t
      exact Submodule.mem_span_singleton.2 ⟨u, rfl⟩
    · trivial
end
theorem sa_holds : SplittingFromCoveringToBlocks := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 _ U₀ _ _ U _ oU O h j K hK ψ χ A C D ej c1 c2 n1 n2 _ sA sC sD H
  have cG : ∀ k ∈ κ.range, Continuous k := by rintro _ ⟨e, rfl⟩; exact h6.comp (.prodMk_right e)
  have jv : ∀ o, (j o : Q) = o := by subst ej; exact fun _ => rfl
  have jr : ∀ y : U, y ∈ j.range ↔ y.1 ∈ O := fun y => ⟨by rintro ⟨o, rfl⟩; rw [jv]; exact o.2, fun m => ⟨⟨y, m⟩, Subtype.ext (jv _)⟩⟩
  have o : IsOpenEmbedding j := by subst ej; exact IsOpenEmbedding.inclusion h.2.1 (h.1.preimage continuous_subtype_val)
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen oU).isCompact
  have := j.range.quotient_finite_of_isOpen o.isOpen_range
  refine sa_core j o ⟨fun y m g => (jr _).2 ?_⟩ _ _ ?_ ψ χ A C D c1 c2 n1 n2 sA sC sD.1 (fun d m g f e => sD.2.2 f (.inr ⟨_, ⟨g⁻¹, inv_mem g.2, rfl⟩, fun y => ?_⟩) d m) H
  · have := mul_mem (h.2.2 (Subgroup.commutator_mem_commutator g.2 y.2)) ((jr y).1 m)
    simpa [commutatorElement_def] using this
  · rintro f ⟨k, m, e⟩
    have s := mem_nn_iff.1 (hK m).2
    have s' := mem_nn_iff.1 (hK m).1
    exact ⟨⟨k.toEquiv.subtypeEquiv fun y => (s.2.1 y).symm, fun y z => Subtype.ext (map_mul k _ _)⟩, funext fun y => Subtype.ext (e y).symm, ((cG _ s.1).comp continuous_subtype_val).subtype_mk _,
      fun y t => (jr y).2 ((s'.2.1 y).1 ((jr _).1 t)), fun y => ⟨k y, (s'.2.1 y).2 y.2⟩, ⟨k, m, fun _ => rfl⟩, fun y => Subtype.ext ((jv _).trans (congrArg k (jv y).symm))⟩
  · have := congrArg Subtype.val (e y)
    simpa [jv] using this
theorem sa_of (_ : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion) : SplittingFromCoveringToBlocks := sa_holds
end ProPGrothendieck.VirtuallySolubleAction
