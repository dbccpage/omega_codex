import Gln.AnabelianGeometry.CoveringTowers.Crowell.Basic
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Density
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Heights
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Logarithm

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

open Iwasawa

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {T T₀ C : Type} [CommGroup T] [TopologicalSpace T]
  [CommGroup T₀] [TopologicalSpace T₀] [Group C] {D : Data p r T T₀ C}
  {M : Type} [AddCommGroup M] [Module (Iwasawa p T) M]

namespace Persistence

theorem hasFiniteFrobenius [IsFree p T] : HasFiniteFrobenius (Iwasawa p T) p p := by
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  refine ⟨(frobeniusLift (p := p) (T := T)).toRingHom, finite_map _ ?_, dvd_pow_sub_frobeniusLift⟩
  obtain ⟨d, -, e, -⟩ := IsFree.exists_basis (p := p) (T := T)
  refine (IsFree.powerMap (p : ℤ_[p]) : T →ₜ* T).toMonoidHom.range.isOpen_of_mem_nhds (g := 1) ?_
  have h (i : Fin d) : ∀ᶠ t in nhds (1 : T), ‖(e t).toAdd i‖ < 1 :=
    (isOpen_lt ((continuous_apply i).comp (continuous_toAdd.comp (map_continuous e))).norm
      continuous_const).mem_nhds (by simp)
  filter_upwards [Filter.eventually_all.2 h] with t ht
  choose x hx using fun i => (PadicInt.norm_lt_one_iff_dvd _).1 (ht i)
  refine ⟨e.symm (.ofAdd x), (IsFree.powerMap_natCast p _).trans (e.injective ?_)⟩
  exact Multiplicative.toAdd.injective (funext fun i => by simpa using (hx i).symm)

variable (R : Reduction D M) (j : ℕ)

def generators : Submonoid (Module.End (Iwasawa p T) M) where
  carrier := {z | (∃ (a : Iwasawa p T) (n : C), z = a ^ p ^ j • R.rep n) ∨
    ∃ F : Module.End (Iwasawa p T) M, z = (p : Iwasawa p T) • F}
  one_mem' := .inl ⟨1, 1, by simp⟩
  mul_mem' := by
    rintro z z' (⟨a, n, rfl⟩ | ⟨F, rfl⟩) h
    · obtain ⟨a', n', rfl⟩ | ⟨F, rfl⟩ := h
      · exact .inl ⟨a * a', n * n', by rw [smul_mul_smul_comm, mul_pow, map_mul]⟩
      · exact .inr ⟨_, mul_smul_comm _ _ _⟩
    · exact .inr ⟨_, smul_mul_assoc _ _ _⟩

def powerSpan : Subring (Module.End (Iwasawa p T) M) := .closure (generators R j)

theorem smul_mem_powerSpan (a : Iwasawa p T) (z) (hz : z ∈ powerSpan R j) :
    a ^ p ^ j • z ∈ powerSpan R j := by
  simpa using (powerSpan R j).mul_mem (Subring.subset_closure (.inl ⟨a, 1, rfl⟩)) hz

def invariantSpan : Subring (Module.End (Iwasawa p T) M) where
  carrier := {z | z ∈ powerSpan R j ∧ ∀ m, R.deck (z m) = z (R.deck m)}
  zero_mem' := ⟨zero_mem _, by simp⟩
  one_mem' := ⟨one_mem _, by simp⟩
  neg_mem' h := ⟨neg_mem h.1, by simp [h.2]⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, by simp [h.2, h'.2]⟩
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, by simp [h.2, h'.2]⟩

theorem smul_mem_invariantSpan {b : Iwasawa p T} (hb : map p D.σ b = b) {z}
    (hz : z ∈ invariantSpan R j) : b ^ p ^ j • z ∈ invariantSpan R j :=
  ⟨smul_mem_powerSpan R j b z hz.1, fun m => by simp [R.deck_smul, hb, hz.2]⟩

variable (D) in
theorem exists_invariant (a : Iwasawa p T₀) :
    ∃ b, map p D.σ b = b ∧ ∃ c, a ^ p ^ (2 + j) = p * c + map p D.j b ^ p ^ j := by
  obtain ⟨b, hb, h⟩ := D.cover.exists_invariant_dvd_pow_sub a
  obtain ⟨c, hc⟩ := h.trans (sub_dvd_pow_sub_pow _ _ (p ^ j))
  exact ⟨b, hb, c, by rw [← hc, sub_add_cancel, pow_add, pow_mul]⟩

theorem exists_lift {y : Module.End (Iwasawa p T₀) D.base.module}
    (hy : y ∈ AddSubgroup.closure
      {x | ∃ a : Iwasawa p T₀, ∃ y ∈ Set.range D.rep, x = a ^ p ^ (2 + j) • y}) :
    ∃ z ∈ invariantSpan R j, ∃ x : M → D.base.module,
      ∀ m, R.hom (z m) = y (R.hom m) + (p : Iwasawa p T₀) • x m := by
  induction hy using AddSubgroup.closure_induction with
  | mem y h =>
    obtain ⟨a, _, ⟨n, rfl⟩, rfl⟩ := h
    obtain ⟨b, hb, c, hc⟩ := exists_invariant D j a
    refine ⟨_, smul_mem_invariantSpan R j hb (z := R.rep n)
      ⟨Subring.subset_closure (.inl ⟨1, n, by simp⟩), R.deck_rep n⟩,
      fun m => -c • D.rep n (R.hom m), fun m => ?_⟩
    simp only [LinearMap.smul_apply, R.hom_smul, R.hom_rep, hc, map_pow]
    module
  | zero => exact ⟨0, zero_mem _, 0, by simp⟩
  | add y y' _ _ h h' =>
    obtain ⟨z, hz, x, h⟩ := h
    obtain ⟨z', hz', x', h'⟩ := h'
    exact ⟨z + z', add_mem hz hz', x + x', fun m => by simp [h, h', add_add_add_comm]⟩
  | neg y _ h =>
    obtain ⟨z, hz, x, h⟩ := h
    exact ⟨-z, neg_mem hz, -x, fun m => by simp [h, add_comm]⟩

variable (q₀ : Ideal (Iwasawa p T₀)) [hq : q₀.IsPrime]

variable (D) in
def denominators : Submonoid (Iwasawa p T) where
  carrier := {s | ∃ b, map p D.j b ∉ q₀ ∧ map p D.σ b = b ∧ s = b ^ p ^ j}
  one_mem' := ⟨1, by rw [map_one]; exact q₀.primeCompl.one_mem, map_one _, (one_pow _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, ha', rfl⟩ ⟨b, hb, hb', rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact q₀.primeCompl.mul_mem ha hb, by rw [map_mul, ha', hb'],
      (mul_pow _ _ _).symm⟩

variable {q₀} (hp : (p : Iwasawa p T₀) ∈ q₀) (hh : q₀.height ≤ 4)
include hp hh

theorem exists_smul_mem_filtration : ∃ s ∈ denominators D j q₀, ∀ m (x : D.base.module),
    R.hom m = (p : Iwasawa p T₀) • x → s • m ∈ filtration p (map p D.σ).toRingHom M 1 := by
  obtain ⟨s, hs, h₁, h₂⟩ := R.hom_local _ ⟨q₀, hq, hp, hh, rfl⟩
  obtain ⟨b, hb, hd, hj⟩ := D.cover.exists_norm (s * s)
  obtain ⟨c, hc⟩ := dvd_pow hd (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
  refine ⟨_, ⟨b, ?_, hb, rfl⟩, fun m x h => ?_⟩
  · rw [hj, map_mul]
    exact q₀.primeCompl.pow_mem (q₀.primeCompl.mul_mem hs hs) p
  obtain ⟨v, hv⟩ := h₁ x
  have hJ : RingHom.ker (map p D.j) ≤ weightIdeal p (map p D.σ).toRingHom 1 := by
    rw [← D.cover.span_deck_sub, Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    exact (HasWeight.base a).sub
  have h : s • (s • m - (p : Iwasawa p T) • v) ∈ filtration p (map p D.σ).toRingHom M 1 :=
    Submodule.smul_mono_left hJ (h₂ _ (by
      rw [map_sub, R.hom_smul, R.hom_smul, h, hv, map_natCast, smul_comm, sub_self]))
  convert Submodule.smul_mem _ c (add_mem h ((HasWeight.dvd 1 s).smul_mem v)) using 1
  rw [hc]
  module

theorem exists_approximation (F : Module.End (Iwasawa p T₀) D.base.module) {t : Iwasawa p T₀}
    (ht : t ∉ q₀) : ∃ z ∈ invariantSpan R j, ∃ s ∈ denominators D j q₀, ∀ m m',
      F (R.hom m) = t • R.hom m' → z m - s • m' ∈ filtration p (map p D.σ).toRingHom M 1 := by
  have h0 (n : ℕ) := pow_pos (Fact.out : p.Prime).pos n
  obtain ⟨s, hs, F', hF⟩ := D.good q₀ hq hp hh (2 + j) (t ^ (p ^ (2 + j) - 1) • F)
  obtain ⟨z, hz, x, hx⟩ := exists_lift R j hF
  obtain ⟨b, hb, c, hc⟩ := exists_invariant D j (s * t)
  have hb' : map p D.j b ∉ q₀ := fun h =>
    q₀.primeCompl.pow_mem (q₀.primeCompl.mul_mem hs ht) (p ^ (2 + j))
      (hc ▸ add_mem (q₀.mul_mem_right c hp) (q₀.pow_mem_of_mem h _ (h0 j)))
  obtain ⟨u, hu, h⟩ := exists_smul_mem_filtration R j hp hh
  refine ⟨u • z, ?_, u * b ^ p ^ j, mul_mem hu ⟨b, hb', hb, rfl⟩, fun m m' hm => ?_⟩
  · obtain ⟨u, -, hu, rfl⟩ := hu
    exact smul_mem_invariantSpan R j hu hz
  rw [LinearMap.smul_apply, mul_smul, ← smul_sub]
  refine h _ (x m + F' (R.hom m) + c • R.hom m') ?_
  simp only [map_sub, hx, R.hom_smul, LinearMap.add_apply, LinearMap.smul_apply, hm, map_pow]
  rw [smul_smul _ t, pow_sub_one_mul (h0 _).ne', smul_smul, ← mul_pow, hc]
  module

theorem approximates :
    Approximates p (map p D.σ).toRingHom R.deck (invariantSpan R j) (denominators D j q₀) := by
  obtain ⟨w, hw, hφ⟩ := R.hom_deck
  refine ⟨R.deck_smul, fun _ h => h.2, ?_, ?_, fun a => ?_, ?_, ?_⟩
  · rintro _ ⟨b, -, hb, rfl⟩
    simp [hb]
  · rintro _ ⟨b, -, hb, rfl⟩ z
    exact smul_mem_invariantSpan R j hb
  · obtain ⟨z, hz, s, hs, h⟩ := exists_approximation R j hp hh (map p D.j a • 1) q₀.primeCompl.one_mem
    exact ⟨z, hz, s, hs, fun m => h _ _ (by simp [R.hom_smul])⟩
  · obtain ⟨z, hz, s, hs, h⟩ := exists_approximation R j hp hh (w • 1) q₀.primeCompl.one_mem
    exact ⟨z, hz, s, hs, fun m => h _ _ (by simp [hφ])⟩
  · obtain ⟨z, hz, s, hs, h⟩ := exists_approximation R j hp hh 1 (t := w)
      fun c => hq.ne_top (q₀.eq_top_of_isUnit_mem c hw)
    exact ⟨z, hz, s, hs, fun m => h _ _ (hφ m)⟩

theorem exists_vectors : ∃ v : Fin (D.base.rank - 2) → M, ∀ n : Fin (D.base.rank - 2) → M,
    ∃ z ∈ invariantSpan R j, ∃ s ∈ denominators D j q₀,
      ∀ l, z (v l) - s • n l ∈ filtration p (map p D.σ).toRingHom M 1 := by
  have hg : IsGoodPrime D.j (q₀.comap (map p D.j)) := ⟨q₀, hq, hp, hh, rfl⟩
  obtain ⟨t, ht, ⟨f⟩⟩ := D.base.exists_frame q₀ fun h =>
    D.cover.not_augmentationIdeal_le D.two_le hg fun a ha => h (by
      simpa [augmentationIdeal, RingHom.mem_ker] using ha)
  obtain ⟨u, hu, h, -⟩ := R.hom_local _ hg
  choose v hv using fun l => h (f.ofFree (Pi.single l 1))
  refine ⟨v, fun n => ?_⟩
  obtain ⟨z, hz, s, hs, h⟩ := exists_approximation R j hp hh
    (Fintype.linearCombination _ (fun l => R.hom (n l)) ∘ₗ f.toFree) (t := map p D.j u * t)
    (q₀.primeCompl.mul_mem hu ht)
  exact ⟨z, hz, s, hs, fun l => h _ _ (by simp [hv, f.toFree_ofFree, mul_smul])⟩

end Persistence

open Persistence in
theorem Reduction.isGood (R : Reduction D M) : R.IsGood := by
  intro K e P _ hp hh j F
  have := D.cover.isFree_up
  have := R.finite
  obtain ⟨_, ⟨q₀, _, hp₀, hh₀, rfl⟩, hPQ⟩ := D.cover.exists_isGoodPrime_ge hp hh
  have hJ := D.cover.not_ker_le D.seven_le D.two_le hh
  obtain ⟨t, ht, ⟨f⟩⟩ := K.exists_frame P fun h => hJ (D.cover.ker_le_augmentationIdeal.trans h)
  rw [← D.cover.span_deck_sub, Ideal.span_le, Set.range_subset_iff, not_forall] at hJ
  obtain ⟨v, hv⟩ := exists_vectors R j hp₀ hh₀
  have h := (approximates R j hp₀ hh₀).transitive (B := powerSpan R j)
    (fun a => by simpa using DFunLike.congr_fun D.cover.map_deck_pow a) hasFiniteFrobenius
    (fun _ h => h.1) (smul_mem_powerSpan R j) hPQ hp hJ (fun a => by simp [D.cover.map_map_deck])
    (fun _ ⟨b, hb, _, h⟩ => ⟨b, hb, h⟩) hv
  obtain ⟨b⟩ : Nonempty ((Fin (K.rank - 2) → Iwasawa p T) ≃ₗ[Iwasawa p T]
      Fin p × Fin (D.base.rank - 2) → Iwasawa p T) :=
    ⟨.funCongrLeft _ _ (Fintype.equivOfCardEq (by
      simp [K.rank_eq_card D.cover.isBasis_up, D.base.rank_eq_card D.cover.isBasis_down, mul_comm]))⟩
  obtain ⟨s, hs, h⟩ := exists_pow_smul_mem_of_transitive (pow_pos (Fact.out : p.Prime).pos j)
    (smul_mem_powerSpan R j) (fun z => Subring.subset_closure (.inr ⟨z, rfl⟩)) hp ht
    (b.toLinearMap ∘ₗ f.toFree ∘ₗ e.toLinearMap) (e.symm.toLinearMap ∘ₗ f.ofFree ∘ₗ b.symm.toLinearMap)
    (by simp [f.toFree_ofFree]) (by simp [f.ofFree_toFree]) _ h (e.conj.symm F)
  refine ⟨s, hs, ?_⟩
  rw [powerSpan, Subring.mem_closure_iff, Submonoid.closure_eq] at h
  rw [← e.conj.apply_symm_apply F, ← map_smul]
  generalize s ^ p ^ j • e.conj.symm F = z at h
  induction h using AddSubgroup.closure_induction with
  | mem z h =>
    obtain ⟨a, n, rfl⟩ | ⟨z, rfl⟩ := h
    · exact ⟨0, AddSubgroup.subset_closure ⟨a, _, ⟨n, rfl⟩, by rw [nsmul_zero, add_zero, map_smul]⟩⟩
    · exact ⟨-e.conj z, by
        rw [map_smul, Nat.cast_smul_eq_nsmul, neg_nsmul, add_neg_cancel]; exact zero_mem _⟩
  | zero => exact ⟨0, by rw [map_zero, nsmul_zero, add_zero]; exact zero_mem _⟩
  | add _ _ _ _ h h' =>
    obtain ⟨x, h⟩ := h
    obtain ⟨x', h'⟩ := h'
    exact ⟨x + x', by rw [map_add, nsmul_add, add_add_add_comm]; exact add_mem h h'⟩
  | neg _ _ h =>
    obtain ⟨x, h⟩ := h
    exact ⟨-x, by rw [map_neg, neg_nsmul, ← neg_add]; exact neg_mem h⟩

end MainClauses.AnabelianReciprocity.Tower.Cyclic
