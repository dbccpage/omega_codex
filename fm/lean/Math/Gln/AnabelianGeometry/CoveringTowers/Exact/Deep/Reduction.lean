import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Cotangent
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Regular

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Deep

open IsLocalRing IsFree Matrix

variable (p : ℕ) [hp : Fact p.Prime] (T : Type) [CommGroup T] [TopologicalSpace T]

def Reduction : Type := Iwasawa p T ⧸ Ideal.span {(p : Iwasawa p T)}

namespace Reduction

instance instCommRing : CommRing (Reduction p T) := inferInstanceAs (CommRing (_ ⧸ Ideal.span {(p : Iwasawa p T)}))

variable {T}

def mk : Iwasawa p T →+* Reduction p T := Ideal.Quotient.mk _

theorem mk_surjective : Function.Surjective (mk p (T := T)) := Ideal.Quotient.mk_surjective

def of : T →* Reduction p T := (mk p).toMonoidHom.comp (Iwasawa.of p)

@[simp]
theorem mk_of (x : T) : mk p (Iwasawa.of p x) = of p x := rfl

def map (f : T →ₜ* T) : Reduction p T →+* Reduction p T :=
  Ideal.quotientMap _ (Iwasawa.map p f).toRingHom (by simp)

@[simp]
theorem map_mk (f : T →ₜ* T) (a : Iwasawa p T) : map p f (mk p a) = mk p (Iwasawa.map p f a) := rfl

variable [IsFree p T]

instance instIsLocalRing : IsLocalRing (Reduction p T) := (Iwasawa.isRegularLocalRing_quotient p T).toIsLocalRing

instance instIsNoetherianRing : IsNoetherianRing (Reduction p T) := isNoetherianRing_of_surjective _ _ _ (mk_surjective p)

instance instCharP : CharP (Reduction p T) p := Iwasawa.charP_quotient p T

instance instAlgebraZMod : Algebra (ZMod p) (Reduction p T) := ZMod.algebra _ p

theorem map_maximalIdeal : (maximalIdeal (Iwasawa p T)).map (mk p) = maximalIdeal (Reduction p T) :=
  map_maximalIdeal_of_surjective _ (mk_surjective p)

instance instFiniteQuotientIdealMaximalIdeal : Finite (Reduction p T ⧸ maximalIdeal (Reduction p T)) :=
  .of_surjective _ <| Ideal.quotientMap_surjective (J := maximalIdeal (Iwasawa p T) ^ 1)
    (H := by rw [pow_one, ← Ideal.map_le_iff_le_comap, map_maximalIdeal]) (mk_surjective p)

variable {p}

theorem span_eq {ι : Type} [Finite ι] [DecidableEq ι] {x : ι → T} (hx : IsBasis p x) :
    Ideal.span (Set.range fun i => of p (x i) - 1) = maximalIdeal (Reduction p T) := by
  obtain ⟨_, _, _⟩ := profinite p T
  rw [← map_maximalIdeal, Iwasawa.maximalIdeal_eq_span_sup,
    Iwasawa.augmentationIdeal_eq_span hx.topologicallyGenerates]
  simp [Ideal.map_sup, Ideal.map_span, ← Set.range_comp, Function.comp_def]

theorem of_sub_one_mem (x : T) : of p x - 1 ∈ maximalIdeal (Reduction p T) := by
  rw [← map_maximalIdeal, ← mk_of, ← (mk p).map_one, ← map_sub]
  exact Ideal.mem_map_of_mem _ (Iwasawa.mem_maximalIdeal_iff_dvd.2 (by simp))

theorem of_sub_one_pow (x : T) (j : ℕ) : (of p x - 1) ^ p ^ j = of p (x ^ p ^ j) - 1 := by
  rw [sub_pow_char_pow, one_pow, map_pow]

theorem exists_pow_eq_div {x y : T} (h : of p x - of p y ∈ maximalIdeal (Reduction p T) ^ 2) :
    ∃ z, z ^ p = x / y := by
  let K := (powMonoidHom p : T →* T).range
  have hK {a} (ha : a ∈ maximalIdeal (Iwasawa p T)) (t) : powerMap (Iwasawa.augmentation p T a) t ∈ K := by
    obtain ⟨c, hc⟩ := Iwasawa.mem_maximalIdeal_iff_dvd.1 ha
    rw [hc, powerMap_mul, powerMap_natCast]
    exact ⟨_, rfl⟩
  rw [← map_maximalIdeal, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ (mk_surjective p), sq] at h
  obtain ⟨a, ha, h⟩ := h
  rw [← mk_of, ← mk_of, ← map_sub] at h
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h.symm)
  change x / y ∈ K
  rw [← Iwasawa.barycentre_of (p := p) x, ← Iwasawa.barycentre_of (p := p) y, ← Iwasawa.barycentre_sub,
    sub_eq_iff_eq_add.1 hb, Iwasawa.barycentre_add, ← nsmul_eq_mul]
  refine mul_mem ⟨Iwasawa.barycentre b, (map_nsmul (Iwasawa.cotangent p T) p b).symm⟩ ?_
  refine Submodule.mul_induction_on ha (fun a ha b hb => ?_) fun a b ha hb => ?_
  · rw [Iwasawa.barycentre_mul]
    exact mul_mem (hK hb _) (hK ha _)
  · rw [Iwasawa.barycentre_add]
    exact mul_mem ha hb

theorem maximalIdeal_le {P : Ideal (Reduction p T)} (hP : P.IsPrime) {c : ℤ_[p]} (hc : c ≠ 0)
    (h : ∀ x, of p (powerMap c x) - 1 ∈ P) : maximalIdeal (Reduction p T) ≤ P := by
  rw [← span_eq (isBasis p T), Ideal.span_le, Set.range_subset_iff]
  refine fun i => hP.mem_of_pow_mem (p ^ c.valuation) ?_
  obtain ⟨u, hu⟩ : c ∣ (p : ℤ_[p]) ^ c.valuation :=
    (PadicInt.unitCoeff_spec hc).dvd.trans (Units.mul_left_dvd.2 dvd_rfl)
  rw [of_sub_one_pow, ← powerMap_natCast (p := p), Nat.cast_pow, hu, powerMap_mul]
  exact h _

theorem exists_forall_notMem {P : Ideal (Reduction p T)} (hP : P.IsPrime)
    (hm : ¬ maximalIdeal (Reduction p T) ≤ P) {ι : Type} [Fintype ι] (f : ι → T →* T)
    (hf : ∀ i, ∃ c : ℤ_[p], c ≠ 0 ∧ ∀ x, ∃ y, f i y = powerMap c x) : ∃ x, ∀ i, of p (f i x) - 1 ∉ P := by
  contrapose! hm
  let K (i) := (((Ideal.Quotient.mk P).toMonoidHom.comp (of p)).comp (f i)).ker
  have hK (i x) : x ∈ K i ↔ of p (f i x) - 1 ∈ P := Ideal.Quotient.eq
  obtain ⟨i, -, hi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (H := K) (g := 1) (s := .univ)
    (Set.eq_univ_of_forall fun x => by simpa [hK] using hm x)
  obtain ⟨c, hc, h⟩ := hf i
  refine maximalIdeal_le hP (mul_ne_zero (Nat.cast_ne_zero.2 hi.index_ne_zero) hc) fun x => ?_
  obtain ⟨y, hy⟩ := h x
  rw [powerMap_mul, powerMap_natCast, ← hy, ← map_pow (f i), ← hK]
  exact (K i).pow_index_mem y

end Reduction

variable [IsFree p T]

theorem index_range_pow (j : ℕ) : (powMonoidHom (p ^ j) : T →* T).range.index = (p ^ j) ^ rank p T := by
  let b := (isBasis p T).equiv
  let f : T →* Multiplicative (Fin (rank p T) → ZMod (p ^ j)) :=
    ((PadicInt.toZModPow j).toAddMonoidHom.compLeft _).toMultiplicative.comp b.toMonoidHom
  have hf : Function.Surjective f :=
    (ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) j)).comp_left.comp b.surjective
  have : (powMonoidHom (p ^ j) : T →* T).range = f.ker := by
    ext x
    have : x ∈ f.ker ↔ ∀ i, (b x).toAdd i ∈ RingHom.ker (PadicInt.toZModPow j) := funext_iff
    simp only [this, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    refine ⟨by rintro ⟨y, rfl⟩; simp, fun h => ?_⟩
    choose v hv using h
    exact ⟨b.symm (.ofAdd v), b.injective (Multiplicative.toAdd.injective (funext fun i => by simp [hv]))⟩
  rw [this, Subgroup.index_ker, MonoidHom.range_eq_top.2 hf]
  simp

theorem isOpen_range_pow (j : ℕ) : IsOpen ((powMonoidHom (p ^ j) : T →* T).range : Set T) := by
  obtain ⟨_, _, _⟩ := profinite p T
  have := t2Space p T
  have : (powMonoidHom (p ^ j) : T →* T).range.FiniteIndex := ⟨by simp [index_range_pow, hp.1.ne_zero]⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (isCompact_range (continuous_pow _)).isClosed

end MainClauses.AnabelianReciprocity.Tower.Exact.Deep
