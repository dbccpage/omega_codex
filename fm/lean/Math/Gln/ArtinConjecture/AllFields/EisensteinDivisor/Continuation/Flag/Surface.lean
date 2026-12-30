import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Frames
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity
namespace ArtinAllFields.EisensteinContinuation₃
open Matrix IsLocalRing Box
namespace Surf
variable {R B X A U ι κ : Type} [CommRing R] [CommRing B] [CommRing X] [CommRing A] [Fintype ι] [Fintype κ]

theorem isCoord_of_height [IsNoetherianRing R] [IsLocalRing R] {τ : ι → R} (eq : ideal τ = maximalIdeal R)
    (ht : Fintype.card ι ≤ (maximalIdeal R).height) : IsCoord τ := by
  classical
  have rk (V : Finset ι) : (Ideal.span (τ '' V)).spanFinrank ≤ V.card :=
    (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans
      ((Set.ncard_image_le (Set.toFinite _)).trans (by simp))
  refine ⟨.of_spanFinrank_maximalIdeal_le _ ?_, ideal_le.1 eq.le, fun c m i u => ?_⟩
  · have : (maximalIdeal R).spanFinrank ≤ Fintype.card ι := by simpa [← eq] using rk .univ
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_le_coe.2 ((Nat.cast_le.2 this).trans ht)
  have e : maximalIdeal R = Ideal.span (τ '' (Finset.univ.erase i)) := by
    refine le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (maximalIdeal_le_jacobson _) (eq.ge.trans (ideal_le.2 fun j => ?_)))
      ((Ideal.span_mono (Set.image_subset_range _ _)).trans eq.le)
    obtain rfl | ne := eq_or_ne j i
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sq] at m
      exact (Ideal.unit_mul_mem_iff_mem _ u).1 ((Ideal.add_mem_iff_left _ (Ideal.mem_sup_left
        (Ideal.sum_mem _ fun k hk => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_image_of_mem τ hk))))).1
        (Ideal.mem_sup_right m))
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, by simpa, rfl⟩)
  have := Nat.cast_le.1 (ht.trans (Ideal.height_le_spanFinrank _ (maximalIdeal.isMaximal R).ne_top))
  rw [e] at this
  exact (this.trans (rk _)).not_gt (Finset.card_erase_lt_of_mem (Finset.mem_univ i))

omit [Fintype ι] in
theorem memAt_iff (𝔮 : Ideal R) [𝔮.IsPrime] (τ : ι → R) (x : R) :
    algebraMap R (Localization.AtPrime 𝔮) x ∈ ideal (algebraMap R (Localization.AtPrime 𝔮) ∘ τ) ↔
      MemAt 𝔮 (ideal τ) x := by
  rw [← map_ideal]; exact IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔮.primeCompl _ _ _

theorem memAt_mono {𝔭 𝔮 I : Ideal R} {x : R} (h : MemAt 𝔭 I x) (le : 𝔮 ≤ 𝔭) : MemAt 𝔮 I x :=
  let ⟨s, hs, k⟩ := h; ⟨s, fun e => hs (le e), k⟩

theorem mem_of_memAt {𝔭 𝔮 I : Ideal R} [pr : 𝔮.IsPrime] {x : R} (h : MemAt 𝔭 I x) (le : 𝔮 ≤ 𝔭) (hI : I ≤ 𝔮) : x ∈ 𝔮 :=
  let ⟨_, hs, k⟩ := h; (pr.mem_or_mem (hI k)).resolve_left fun e => hs (le e)

theorem coordAt_of_height [IsNoetherianRing R] {𝔮 : Ideal R} [𝔮.IsPrime] {τ : ι → R} (le : ideal τ ≤ 𝔮)
    (gen : ∀ x ∈ 𝔮, MemAt 𝔮 (ideal τ) x) (ht : Fintype.card ι ≤ 𝔮.height) : CoordAt 𝔮 τ := by
  refine ⟨‹_›, isCoord_of_height ?_ (ht.trans (WithBot.coe_le_coe.1 ?_))⟩
  · rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact le_antisymm (ideal_le.2 fun i => Ideal.mem_map_of_mem _ (ideal_le.1 le i))
      (Ideal.map_le_iff_le_comap.2 fun x hx => (memAt_iff 𝔮 τ x).2 (gen x hx))
  · rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, IsLocalization.AtPrime.ringKrullDim_eq_height 𝔮]

theorem frame_of_coordAt {𝔮 𝔭 : Ideal R} [𝔭.IsPrime] {τ : ι → R} (h : CoordAt 𝔮 τ) (le : 𝔮 ≤ 𝔭)
    (gen : ∀ x ∈ 𝔮, MemAt 𝔭 (ideal τ) x) : IsFrame (algebraMap R (Localization.AtPrime 𝔭) ∘ τ) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨f, hf⟩ : ∃ f : Localization.AtPrime 𝔭 →+* Localization.AtPrime 𝔮,
      ∀ x, f (algebraMap R _ x) = algebraMap R _ x :=
    ⟨IsLocalization.lift (M := 𝔭.primeCompl) (g := algebraMap R _) fun s =>
      IsLocalization.map_units (M := 𝔮.primeCompl) _ ⟨s, fun k => s.2 (le k)⟩, IsLocalization.lift_eq _⟩
  simp only [← hf] at h
  set σ := algebraMap R (Localization.AtPrime 𝔭) ∘ τ
  have fr : IsFrame (f ∘ σ) := h.isFrame
  obtain ⟨_, m, -⟩ := h
  have eq : (ideal (f ∘ σ)).comap f = ideal σ := by
    refine le_antisymm (fun x hx => ?_) fun _ => Box.map_mem f
    obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj 𝔭.primeCompl x
    rw [← Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units _ s), e] at hx ⊢
    rw [Ideal.mem_comap, hf] at hx
    exact (memAt_iff 𝔭 τ a).2 (gen a
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔮) 𝔮 a).1 (ideal_le.2 m hx)))
  refine isFrame_of (eq ▸ fr.prime.comap f) fun d x hx => eq.le (mem_of_mul_mon fr (d := d) ?_)
  rw [← map_mon, ← map_mul, ← map_box]; exact Ideal.mem_map_of_mem f hx

theorem exists_prime {𝔮 : Ideal R} [𝔮.IsPrime] [IsNoetherianRing (Localization.AtPrime 𝔮)] {τ : ι → R}
    (fr : IsFrame (algebraMap R (Localization.AtPrime 𝔮) ∘ τ)) {f : κ → ι} (inj : Function.Injective f) :
    ∃ 𝔓 ≤ 𝔮, 𝔓.IsPrime ∧ (∀ i, τ i ∈ 𝔓 ↔ i ∈ Set.range f) ∧ (∀ x ∈ 𝔓, MemAt 𝔮 (ideal (τ ∘ f)) x) ∧
      ∀ {B : Type} [CommRing B] (g : B →+* R) (y : κ → B), τ ∘ f = g ∘ y →
        (RingHom.ker g).height + Fintype.card κ ≤ (𝔓.comap g).height := by
  let l := algebraMap R (Localization.AtPrime 𝔮)
  have := frame_prime_comp fr f
  refine ⟨(ideal ((l ∘ τ) ∘ f)).comap l, fun x hx => ?_, inferInstance, fun i => ⟨fun k => ?_, ?_⟩,
    fun x => (memAt_iff 𝔮 (τ ∘ f) x).1, fun g y e => ?_⟩
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔮) 𝔮 x).1
      (le_maximalIdeal this.ne_top hx)
  · rw [ideal, Set.range_comp] at k; exact by_contra fun n => frame_notMem fr n k
  · rintro ⟨j, rfl⟩; exact mem_ideal ((l ∘ τ) ∘ f) j
  · have e' : (l ∘ τ) ∘ f = l.comp g ∘ y := congrArg (l ∘ ·) e
    rw [e']
    exact (add_le_add_left (Ideal.height_mono fun x (hx : g x = 0) => by simp [hx]) _).trans
      (frame_height fr inj (l.comp g) y e')

theorem clear_ideal (g : B →+* R) {t : B} (bir : ∀ x, ∃ (m : ℕ) (b : B), g t ^ m * x = g b) {I : Ideal B} {x : R}
    (hx : x ∈ I.map g) : ∃ m : ℕ, ∃ b ∈ I, g t ^ m * x = g b := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨b, h, rfl⟩ := h; exact ⟨0, b, h, by simp⟩
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | add x z _ _ h k =>
    obtain ⟨m, b, hb, e⟩ := h
    obtain ⟨n, c, hc, e'⟩ := k
    exact ⟨m + n, t ^ n * b + t ^ m * c, add_mem (I.mul_mem_left _ hb) (I.mul_mem_left _ hc), by
      simp only [map_add, map_mul, map_pow, ← e, ← e']; ring⟩
  | smul z x _ h =>
    obtain ⟨m, b, hb, e⟩ := h
    obtain ⟨n, c, e'⟩ := bir z
    exact ⟨m + n, c * b, I.mul_mem_left _ hb, by simp only [smul_eq_mul, map_mul, ← e, ← e']; ring⟩

theorem clear_poly (t : B) (u : U → B) (P : MvPolynomial U B) : ∃ (m : ℕ) (b : B),
    ∀ {A : Type} [CommRing A] (f : B →+* A) (x : U → A), (∀ a, f (u a) = f t * x a) →
      f t ^ m * P.eval₂ f x = f b := by
  induction P using MvPolynomial.induction_on with
  | C b => exact ⟨0, b, by simp⟩
  | add P Q h k =>
    obtain ⟨m, b, e⟩ := h
    obtain ⟨n, c, e'⟩ := k
    exact ⟨m + n, t ^ n * b + t ^ m * c, fun f x h => by
      simp only [map_add, map_mul, map_pow, ← e f x h, ← e' f x h, MvPolynomial.eval₂_add]; ring⟩
  | mul_X P a h =>
    obtain ⟨m, b, e⟩ := h
    exact ⟨m + 1, b * u a, fun f x h => by
      simp only [map_mul, ← e f x h, h, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; ring⟩

section chart
variable [Algebra B X] {t : B} {u : U → B} {γ : U → X} (h : ∀ a, algebraMap B X (u a) = algebraMap B X t * γ a)
include h

theorem birational (x : Algebra.adjoin B (Set.range γ)) :
    ∃ (m : ℕ) (b : B), algebraMap B _ t ^ m * x = algebraMap B _ b := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval B γ).le hx
  obtain ⟨m, b, e⟩ := clear_poly t u P
  exact ⟨m, b, Subtype.ext (e _ γ h)⟩

theorem exists_lift (f : B →+* A) (ker : RingHom.ker (algebraMap B X) ≤ RingHom.ker f)
    (reg : f t ∈ nonZeroDivisors A) (dvd : ∀ a, f t ∣ f (u a)) :
    ∃ F : Algebra.adjoin B (Set.range γ) →+* A, ∀ b, F (algebraMap B _ b) = f b := by
  choose x hx using dvd
  rw [Algebra.adjoin_range_eq_range_aeval]
  let e := (MvPolynomial.aeval (R := B) γ).rangeRestrict
  refine ⟨e.toRingHom.liftOfSurjective (AlgHom.rangeRestrict_surjective _)
    ⟨MvPolynomial.eval₂Hom f x, fun P hP => ?_⟩, fun b => ?_⟩
  · obtain ⟨m, b, k⟩ := clear_poly t u P
    have z : P.eval₂ (algebraMap B X) γ = 0 := congrArg Subtype.val hP
    exact (pow_mem reg m).1 _ ((k f x hx).trans (ker (by rw [RingHom.mem_ker, ← k _ γ h, z, mul_zero])))
  · rw [← e.commutes]
    exact (RingHom.liftOfRightInverse_comp_apply _ _ _ _ _).trans (by simp)

end chart

theorem linear [IsNoetherianRing B] [IsLocalRing B] (s : B →+* B) (invol : ∀ b, s (s b) = b)
    (two : IsUnit (2 : B)) {I K : Ideal B} {T : B} (hT : T ∈ maximalIdeal B)
    (coll : ∀ b, s b - b ∈ Ideal.span ((fun b => s b - b) '' I))
    (gen : I ≤ Ideal.span {T} ⊔ (Ideal.span {b ∈ maximalIdeal B | s b = b} ⊔ K)) (b : B) :
    ∃ a c, s a = a ∧ s c = c ∧ b - (a + c * T) ∈ K := by
  set 𝔞 := Ideal.span ((fun b => s b - b) '' I)
  have small (x) (hx : x ∈ Ideal.span {b ∈ maximalIdeal B | s b = b}) : s x - x ∈ maximalIdeal B * 𝔞 := by
    obtain ⟨n, c, z, rfl⟩ := Submodule.mem_span_set'.1 hx
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun i _ => ?_
    convert Ideal.mul_mem_mul (z i).2.1 (coll (c i)) using 1
    rw [smul_eq_mul, map_mul, (z i).2.2]; ring
  have le : 𝔞 ≤ Ideal.span {s T - T} ⊔ Ideal.span ((fun b => s b - b) '' K) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (maximalIdeal_le_jacobson _) (Ideal.span_le.2 ?_)
    rintro _ ⟨x, hI, rfl⟩
    obtain ⟨c, z, hz, rfl⟩ := Ideal.mem_span_singleton_sup.1 (gen hI)
    obtain ⟨x, hx, k, hk, rfl⟩ := Submodule.mem_sup.1 hz
    refine Submodule.mem_sup.2 ⟨s c * (s T - T) + (s k - k),
      Ideal.mem_span_singleton_sup.2 ⟨_, _, Ideal.subset_span ⟨k, hk, rfl⟩, rfl⟩, _,
      add_mem (small x hx) (Ideal.mul_mem_mul hT (coll c)), ?_⟩
    simp only [map_add, map_mul]; ring
  obtain ⟨v, hv⟩ := two.exists_right_inv
  have sv : s v = v := two.mul_left_cancel (by simpa [map_ofNat] using (congrArg s hv).trans (s.map_one.trans hv.symm))
  obtain ⟨c, x, hx, e⟩ := Ideal.mem_span_singleton_sup.1 (le (coll b))
  obtain ⟨k, hk, ek⟩ : ∃ k ∈ K, s k - k = x - s x := by
    obtain ⟨n, c, z, rfl⟩ := Submodule.mem_span_set'.1 hx
    choose k hk ek using fun i => (z i).2
    refine ⟨∑ i, (c i + s (c i)) * k i, K.sum_mem fun i _ => K.mul_mem_left _ (hk i), ?_⟩
    simp only [map_sum, ← Finset.sum_sub_distrib, ← ek, smul_eq_mul, map_mul, map_add, map_sub, invol]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e' := congrArg s e
  refine ⟨b - v * (c + s c) * T - v * k, v * (c + s c), ?_, by simp [sv, invol, add_comm], ?_⟩
  · simp only [map_mul, map_add, map_sub, invol, sv] at e' ⊢
    linear_combination v * e' - v * e - v * ek - (s b - b) * hv
  · convert K.mul_mem_left v hk using 1; ring

end Surf

namespace Eis.Germ
variable {Λ D U B X Y : Type} [CommRing Λ] [CommRing D] [CommRing B] [CommRing X] [CommRing Y] {r h : ℕ}
  {S : Eis Λ U} {𝔶 : Ideal Λ} {ψ : Λ →+* D} {φ : B →+* X} (G : S.Germ r 𝔶 ψ φ)

theorem exists_surface [IsNoetherianRing B] [IsNoetherianRing X] [IsLocalRing X] {y : Fin h → B} {a₁ : U}
    (cw : (ideal (φ ∘ G.w)).comap φ = ideal G.w ⊔ RingHom.ker φ) (g : B →+* Y)
    (ker : ∀ b, g b = 0 ↔ φ b ∈ ideal (φ ∘ G.w)) (bir : ∀ x, ∃ (m : ℕ) (b : B), g (G.u a₁) ^ m * x = g b)
    {𝔳 : Ideal Y} (char : g S.p ∉ 𝔳) (co : CoordAt 𝔳 (g ∘ vecCons (G.u a₁) y))
    (good : ∃ 𝔤, S.Good 𝔤 ∧ ∀ b, MemAt 𝔳 (ideal (g ∘ y)) (g b) → G.π b ∈ 𝔤)
    (𝔳₁ : Ideal Y) [pr : 𝔳₁.IsPrime] (le : 𝔳₁ ≤ 𝔳) (hy : ∀ i, g (y i) ∈ 𝔳₁) (tc : g (G.u a₁) ∉ 𝔳₁) :
    ∃ 𝔓 ≤ 𝔳₁.comap g, G.IsSurface y a₁ 𝔓 ∧ ∀ b ∈ 𝔓, MemAt (𝔳₁.comap g) (RingHom.ker φ ⊔ ideal y) b := by
  obtain ⟨_, co⟩ := co
  have := co.1
  obtain ⟨𝔠, -, _, mem, gen, ht⟩ := Surf.exists_prime (τ := g ∘ vecCons (G.u a₁) y) co.isFrame (Fin.succ_injective h)
  have le₁ : 𝔠 ≤ 𝔳₁ := fun x hx =>
    let ⟨_, hs, k⟩ := gen x hx; (pr.mem_or_mem (ideal_le.2 hy k)).resolve_left fun k => hs (le k)
  have tm (m : ℕ) : g (G.u a₁) ^ m ∉ 𝔳₁ := fun k => tc (pr.mem_of_pow_mem m k)
  let q := Ideal.Quotient.mk (RingHom.ker φ)
  have onto : Function.Surjective q := Ideal.Quotient.mk_surjective
  let g' := Ideal.Quotient.lift (RingHom.ker φ) g fun b (hb : φ b = 0) => (ker b).2 (by simp [hb])
  have gen₁ : ∀ x ∈ 𝔠.comap g', MemAt (𝔳₁.comap g') (ideal (q ∘ Sum.elim y G.w)) x :=
    onto.forall.2 fun b hb => by
      obtain ⟨z, hz, k⟩ := gen (g b) hb
      obtain ⟨m, c, e⟩ := bir z
      obtain ⟨n, d, hd, e'⟩ := Surf.clear_ideal g bir ((map_ideal g y).ge k)
      refine ⟨q (G.u a₁ ^ n * c), ?_, ?_⟩
      · change g _ ∉ 𝔳₁
        rw [map_mul, map_pow, ← e]
        exact pr.mul_notMem (tm n) (pr.mul_notMem (tm m) fun k => hz (le k))
      have k : G.u a₁ ^ n * c * b - G.u a₁ ^ m * d ∈ ideal G.w ⊔ RingHom.ker φ :=
        cw.le ((ker _).1 (by simp only [map_sub, map_mul, map_pow, ← e, ← e']; ring))
      have l : ideal G.w ⊔ RingHom.ker φ ⊔ ideal y ≤ (ideal (q ∘ Sum.elim y G.w)).comap q :=
        sup_le (sup_le (ideal_le.2 fun j => mem_ideal (q ∘ Sum.elim y G.w) (.inr j))
          (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap q))) (ideal_le.2 fun j => mem_ideal (q ∘ Sum.elim y G.w) (.inl j))
      have := l (Submodule.add_mem_sup k (Ideal.mul_mem_left _ (G.u a₁ ^ m) hd))
      rwa [sub_add_cancel] at this
  have co' : CoordAt (𝔠.comap g') (q ∘ Sum.elim y G.w) := by
    refine Surf.coordAt_of_height (ideal_le.2 ?_) (fun x hx => Surf.memAt_mono (gen₁ x hx) (Ideal.comap_mono le₁)) ?_
    · rintro (i | j)
      · exact (mem i.succ).2 ⟨i, rfl⟩
      · change g (G.w j) ∈ 𝔠
        rw [(ker _).2 (mem_ideal (φ ∘ G.w) j)]; exact zero_mem _
    · rw [Fintype.card_sum, Nat.cast_add, add_comm]
      refine (add_le_add_left ?_ _).trans (ht g' (q ∘ y) rfl)
      exact (le_add_self.trans (frame_height G.frame ((Fin.succ_injective _).comp (Fin.succ_injective r))
        φ.kerLift (q ∘ G.w) rfl)).trans (Ideal.height_mono (onto.forall.2 fun b hb => (ker b).2 hb))
  obtain ⟨𝔓, le', pr', mem', gen', ht'⟩ := 
    Surf.exists_prime (Surf.frame_of_coordAt co' (Ideal.comap_mono le₁) gen₁) Sum.inl_injective
  have hy (i) : q (y i) ∈ 𝔓 := (mem' (.inl i)).2 ⟨i, rfl⟩
  have le₂ : 𝔓 ≤ 𝔠.comap g' := fun x hx =>
    Surf.mem_of_memAt (gen' x hx) (Ideal.comap_mono le₁) (ideal_le.2 fun i => (mem i.succ).2 ⟨i, rfl⟩)
  have gen₂ (b) (hb : q b ∈ 𝔓) : MemAt (𝔳₁.comap g) (RingHom.ker φ ⊔ ideal y) b := by
    obtain ⟨s, hs, k : _ ∈ ideal (q ∘ y)⟩ := gen' _ hb
    obtain ⟨s, rfl⟩ := onto s
    rw [← map_mul, ← map_ideal, Ideal.mem_quotient_iff_mem_sup, sup_comm] at k
    exact ⟨s, hs, k⟩
  obtain ⟨𝔤, good, h𝔤⟩ := good
  refine ⟨𝔓.comap q, fun _ k => le' k, ⟨inferInstance,
    sup_le (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap q)) (ideal_le.2 hy),
    ⟨𝔤, good, fun b hb => h𝔤 b (gen _ (le₂ hb))⟩, fun k => char (le (le' k)), fun k => tc (le' k),
    fun j k => by simpa using (mem' (.inr j)).1 k, ?_, fun b hb => Surf.memAt_mono (gen₂ b hb) fun _ k => le' k⟩, gen₂⟩
  rw [Ideal.map_comap_of_surjective q onto]
  exact Surf.coordAt_of_height (ideal_le.2 hy) (fun x hx => Surf.memAt_mono (gen' x hx) le')
    (le_add_self.trans (ht' (RingHom.id _) (q ∘ y) rfl))

def modW : S.Germ 0 𝔶 ψ ((Ideal.Quotient.mk (ideal (φ ∘ G.w))).comp φ) where
  π := G.π
  ρ := Ideal.Quotient.lift _ G.ρ fun _ h => (G.ker.trans (ideal_cons _ _)).ge (Ideal.mem_sup_right h)
  t := Ideal.Quotient.mk _ G.t
  w := ![]
  u := G.u
  γ a := Ideal.Quotient.mk _ (G.γ a)
  site := G.site
  π_onto := G.π_onto
  ρ_onto d := let ⟨x, h⟩ := G.ρ_onto d; ⟨Ideal.Quotient.mk _ x, h⟩
  comm := G.comm
  ker := by
    rw [Ideal.ker_quotient_lift, G.ker, ideal_cons, ideal_cons, Ideal.map_sup, Ideal.map_quotient_self]
    simp [Ideal.map_span, ideal]
  frame := by
    convert frame_quot G.frame (f := ![0, 1]) (by simp [Function.Injective, Fin.forall_fin_two])
      (Ideal.Quotient.mk (ideal (φ ∘ G.w))) Ideal.Quotient.mk_surjective ?_ using 1
    · ext i; fin_cases i <;> rfl
    rw [Ideal.mk_ker]
    refine congrArg Ideal.span (Set.ext fun x => ?_)
    simp [Fin.exists_fin_succ, Fin.succ_succ_ne_one]
  lead a := by
    rw [RingHom.comp_apply, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem.2 (G.lead a)]
    exact zero_mem _
  modp := G.modp
  smooth 𝔤 le good a ha b hb n := by
    obtain ⟨s, hs, c, hc, e⟩ := G.smooth 𝔤 le good a ha b hb n
    rw [ideal_cons, ideal_cons, ← sup_assoc] at hc
    obtain ⟨c, hc', d, hd, rfl⟩ := Submodule.mem_sup.1 hc
    refine ⟨s, hs, c, by rw [ideal_cons, ideal_cons, ← sup_assoc]; exact Ideal.mem_sup_left hc', ?_⟩
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (ideal (φ ∘ G.w))) e
    simp only [map_sub, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Box.map_mem φ hd), add_zero,
      Ideal.map_pow] at this
    refine Ideal.pow_right_mono ?_ n this
    simp only [ideal_cons, Ideal.map_sup, Ideal.map_quotient_self]
    exact sup_le_sup (by simp [Ideal.map_span]) (sup_le_sup (by simp [Ideal.map_span]) bot_le)

variable {G} in
theorem Wild.modW [IsLocalRing B] [IsLocalRing Λ] {s : B →+* B} {y : Fin h → B} {I : Ideal B}
    {C C' : Matrix (Fin 2) (Fin 2) B} {a₁ : U} (W : G.Wild s y I C C' a₁) : G.modW.Wild s y I C C' a₁ := by
  have e (v : Fin 0 → X ⧸ ideal (φ ∘ G.w)) :
      (ideal v).comap ((Ideal.Quotient.mk (ideal (φ ∘ G.w))).comp φ) = (ideal (φ ∘ G.w)).comap φ := by
    rw [le_bot_iff.1 (ideal_le.2 finZeroElim : ideal v ≤ ⊥)]
    ext; exact Ideal.Quotient.eq_zero_iff_mem
  exact ⟨W.closed, W.pos, W.invol, W.sub_mem, W.coll, W.u_mem, W.I_le, finZeroElim,
    congrArg (Ideal.Quotient.mk _) W.t_eq, W.t_inv, W.col, W.unit, W.coord, by rw [e]; exact W.gen,
    by rw [e]; exact W.curve⟩

end Eis.Germ
end ArtinAllFields.EisensteinContinuation₃
