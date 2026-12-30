import Gln.ForMathlib.AsymptoticSpectrum.Tensor.Classes
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Uncrossing.Grid
later_mathlib

open Finset Classical Tensor Classes
open Fintype (card)

namespace PlaneNet

open Circuit (propIndicator)

variable {K V V' D E X X' S : Type} [CommRing K] {w : ℕ} {m m' : Multiset (Sym2 V)}

abbrev mapEnds (f : V → V') : Multiset (Sym2 V) →+ Multiset (Sym2 V') :=
  Multiset.mapAddMonoidHom (.map f)

variable [DecidableEq V] {ends : E → Sym2 V}

def endsOf (m : Multiset (Sym2 V)) (e : m) : Sym2 V := e

@[simp] theorem sum_endsOf (m : Multiset (Sym2 V)) : ∑ e, {endsOf m e} = m :=
  (congrArg Multiset.sum (m.map_univ ({·}))).trans m.sum_map_singleton

def degree (v : V) : Multiset (Sym2 V) →+ ℕ := Multiset.countPAddMonoidHom (v ∈ ·)

@[simp] theorem degree_singleton (v : V) (e) : degree v {e} = if v ∈ e then 1 else 0 := by
  simp [degree, ← Multiset.cons_zero, Multiset.countP_cons]

def bitsAt (ends : E → Sym2 V) (v : V) (z : E → Bool) (e : E) : Bool := v ∈ ends e && z e

theorem exists_code_bitsAt [Fintype S] (hS : 2 ^ w ≤ card S) (few : ∀ v, degree v m ≤ w) :
    ∃ (code : V → (m → Bool) → S) (decode : V → S → m → Bool),
      ∀ v z, decode v (code v (bitsAt (endsOf m) v z)) = bitsAt (endsOf m) v z := by
  obtain ⟨f⟩ : Nonempty (∀ v, ({e // v ∈ endsOf m e} → Bool) ↪ S) :=
    Classical.nonempty_pi.2 fun v => Function.Embedding.nonempty_of_card_le <| by
      grw [← hS, ← few v, ← congrArg (degree v) (sum_endsOf m)]
      simp [Fintype.card_subtype, -sum_endsOf]
  refine ⟨fun v z => f v (z ·), fun v a e => ∃ h, Function.invFun (f v) a ⟨e, h⟩, fun v z => ?_⟩
  simp +contextual [Function.leftInverse_invFun (f v).injective _, funext_iff, bitsAt]

variable [Fintype E] {T : (V → X) → ℤ}

noncomputable def acceptedCount (ends : E → Sym2 V) (test : V → X → (E → Bool) → Prop)
    (x : V → X) : ℤ :=
  ∑ z, propIndicator (∀ v, test v (x v) (bitsAt ends v z))

variable (m T) in
def IsNetwork : Prop := ∃ test, acceptedCount (endsOf m) test = T

theorem IsNetwork.abs_le (h : IsNetwork m T) (x) : |T x| ≤ 2 ^ m.card := by
  obtain ⟨test, rfl⟩ := h
  have count : #{z | ∀ v, test v (x v) (bitsAt (endsOf m) v z)} ≤ 2 ^ m.card :=
    (card_le_univ _).trans_eq (by simp)
  simpa [acceptedCount, Circuit.propIndicator_eq_ite] using mod_cast count

theorem IsNetwork.comp (h : IsNetwork m T) (f : V → X' → X) :
    IsNetwork m fun x => T fun v => f v (x v) := by
  obtain ⟨test, rfl⟩ := h
  exact ⟨fun v a => test v (f v a), rfl⟩

theorem isNetwork_single [DecidableEq (V → X)] (a : V → X) : IsNetwork 0 (Pi.single a 1) :=
  ⟨fun v y _ => y = a v, funext fun x => by
    by_cases x = a <;> simp [acceptedCount, ← funext_iff, *]⟩

variable [Fintype V]

abbrev knowing (view : V → S → X) : Partitions V S := fun v => .ker (view v)

variable (K) in
noncomputable def edgeIdentityTensorWire : Multiset (Sym2 V) →+ Classes K V :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun e =>
    classOf (knowing fun v b => v ∈ e && b) 1)

@[simp] theorem edgeIdentityTensorWire_singleton (u v : V) : edgeIdentityTensorWire K {s(u, v)} = boolEdgeWire K u v := by
  simp only [edgeIdentityTensorWire, edge, ghz_eq_classOf, push_classOf_eq]
  refine (Multiset.sum_singleton _).trans (classOf_congr (.refl _) (by simp) ?_)
  simp [Setoid.ker_def]
  grind

theorem edgeIdentityTensorWire_sum_singleton [DecidableEq E] (ends : E → Sym2 V) :
    edgeIdentityTensorWire K (∑ e, {ends e}) = classOf (knowing (bitsAt ends)) 1 := by
  let bit (e) := knowing fun v b => v ∈ ends e && b
  have all : knowing (bitsAt ends) = .pi bit :=
    Partitions.ext (by simp [bit, Setoid.ker_def, funext_iff, bitsAt])
  simpa [edgeIdentityTensorWire, all] using! (classOf_pi bit fun _ _ => (1 : K)).symm

theorem mem_images_edgeIdentityTensorWire (hm : ∑ e, {ends e} = m) {R : (V → X) → K} :
    R ∈ (edgeIdentityTensorWire K m).images id (knowing Function.eval) ↔
      ∃ test, (↑) ∘ acceptedCount ends test = R := by
  have boxes (B) : ((knowing Function.eval).prod (knowing (bitsAt ends))).IsBox B ↔
      ∃ test : V → X → _ → Prop, {p | ∀ v, test v (p.1 v) (bitsAt ends v p.2)} = B := by
    constructor
    · exact fun box => ⟨fun v a bits => ∃ p ∈ B, a = p.1 v ∧ bits = bitsAt ends v p.2,
        Set.Subset.antisymm box fun p mem _ => ⟨p, mem, rfl, rfl⟩⟩
    · rintro ⟨test, rfl⟩ p near v
      obtain ⟨p', accepted, input, bits⟩ := near v
      convert! accepted v using 1 <;> first | exact input | exact bits
  have count (test : V → X → _ → Prop) :
      fibreSum {p : (V → X) × _ | ∀ v, test v (p.1 v) (bitsAt ends v p.2)} 1 =
        ((↑) : ℤ → K) ∘ acceptedCount ends test := by
    simp [funext_iff, acceptedCount, Circuit.propIndicator_eq_ite]
  rw [← hm, edgeIdentityTensorWire_sum_singleton]
  simp [images_classOf, Tensor.images, boxes, count]

theorem isNetwork_iff (hm : ∑ e, {ends e} = m) :
    IsNetwork m T ↔ ∃ test, acceptedCount ends test = T := by
  simpa [IsNetwork, funext_iff] using
    (mem_images_edgeIdentityTensorWire (R := T) (sum_endsOf m)).symm.trans (mem_images_edgeIdentityTensorWire hm)

theorem isNetwork_add_iff : IsNetwork (m + m') T ↔
    ∃ U, IsNetwork m U ∧ (fun x => ∑ z, U fun v => (x v, bitsAt (endsOf m') v z)) = T := by
  let ends := Sum.elim (endsOf m) (endsOf m')
  have fubini (test : V → X × _ → _ → Prop) :
      acceptedCount ends (fun v a y => test v (a, y ∘ .inr) (y ∘ .inl)) = fun x =>
        ∑ z, acceptedCount (endsOf m) test fun v => (x v, bitsAt (endsOf m') v z) := by
    ext x
    simp only [acceptedCount, ← Fintype.sum_prod_type_right']
    exact sum_equiv (Equiv.sumArrowEquivProdArrow ..) (by simp) fun _ _ => rfl
  rw [isNetwork_iff (ends := ends) (by simp [ends])]
  constructor
  · rintro ⟨test, rfl⟩
    exact ⟨_, ⟨fun v p y => test v p.1 (Sum.elim y p.2), rfl⟩, by simp [← fubini]⟩
  · rintro ⟨_, ⟨test, rfl⟩, rfl⟩
    exact ⟨_, fubini test⟩

variable [DecidableEq V'] {c : V' → V} {m₀ : Multiset (Sym2 V')}

theorem isNetwork_mapEnds_iff (hc : c.Injective) : IsNetwork (mapEnds c m₀) T ↔
    ∃ (outer : V → X → Prop) (U : _), IsNetwork m₀ U ∧
      (fun x => propIndicator (∀ v ∉ Set.range c, outer v (x v)) * U (x ∘ c)) = T := by
  let ends (e) := (endsOf m₀ e).map c
  have inside (i z) : bitsAt ends (c i) z = bitsAt (endsOf m₀) i z := by
    simp [funext_iff, bitsAt, ends, hc.eq_iff]
  have outside (v) (hv : v ∉ Set.range c) (z) : bitsAt ends v z = ⊥ := by
    simp_all [funext_iff, bitsAt, ends]
  have factor (test : V → X → _ → Prop) : acceptedCount ends test = fun x =>
      propIndicator (∀ v ∉ Set.range c, test v (x v) ⊥) *
        acceptedCount (endsOf m₀) (test ∘ c) (x ∘ c) := by
    ext x
    simp only [acceptedCount, mul_sum, ← Circuit.propIndicator_and]
    congr! 2
    grind
  rw [isNetwork_iff (ends := ends) (by
    simpa [-sum_endsOf] using congrArg (mapEnds c) (sum_endsOf m₀))]
  constructor
  · rintro ⟨test, rfl⟩
    exact ⟨(test · · ⊥), _, ⟨_, rfl⟩, (factor test).symm⟩
  · rintro ⟨outer, _, ⟨inner, rfl⟩, rfl⟩
    refine ⟨Function.extend c inner fun v a _ => outer v a, ?_⟩
    simp +contextual [factor, Function.extend_comp hc, Function.extend_apply']

namespace IsNetwork

variable [Fintype S] (hS : 2 ^ w ≤ card S) (few : ∀ v, degree v m ≤ w)
include hS few

theorem exists_plug (hc : c.Injective) (h : IsNetwork (mapEnds c m₀ + m) T) :
    ∃ (Φ : ((V' → X × S) → ℤ) →+ (V → X) → ℤ) (U : _), IsNetwork m₀ U ∧ T = Φ U ∧
      ∀ m₁ Y, IsNetwork m₁ Y → IsNetwork (mapEnds c m₁ + m) (Φ Y) := by
  obtain ⟨_, placed, rfl⟩ := isNetwork_add_iff.1 h
  obtain ⟨outer, U, network, rfl⟩ := (isNetwork_mapEnds_iff hc).1 placed
  obtain ⟨code, decode, inverse⟩ := exists_code_bitsAt hS few
  let Φ (Y : (V' → X × S) → ℤ) (x : V → X) := ∑ z,
    propIndicator (∀ v ∉ Set.range c, outer v (x v, bitsAt (endsOf m) v z)) *
      Y fun i => (x (c i), code (c i) (bitsAt (endsOf m) (c i) z))
  have additive (Y Y') : Φ (Y + Y') = Φ Y + Φ Y' := by
    simp [Φ, funext_iff, mul_add, sum_add_distrib]
  refine ⟨.mk' Φ additive, _, network.comp fun i => Prod.map id (decode (c i)),
    by simp [Φ, inverse, Function.comp_def], fun m₁ Y other => ?_⟩
  have coded := other.comp fun i => Prod.map id (code (c i))
  exact isNetwork_add_iff.2 ⟨_, (isNetwork_mapEnds_iff hc).2 ⟨outer, _, coded, rfl⟩, rfl⟩

theorem exists_sum_indicator_pair_relations (h : IsNetwork m T) :
    ∃ (test : V → X → S → Prop) (r : V → V → S → S → Prop), ∀ x, T x = ∑ s : V → S, propIndicator
      ((∀ v, test v (x v) (s v)) ∧ ∀ u v, s(u, v) ∈ m → r u v (s u) (s v)) := by
  obtain ⟨test, rfl⟩ := h
  obtain ⟨code, decode, inverse⟩ := exists_code_bitsAt hS few
  let state (z v) := code v (bitsAt (endsOf m) v z)
  let Agree (u v a b) := ∀ e, endsOf m e = s(u, v) → decode u a e = decode v b e
  have read (z) {v e} (mem : v ∈ endsOf m e) : decode v (state z v) e = z e := by
    simp [state, inverse, bitsAt, mem]
  have agree (z u v) : Agree u v (state z u) (state z v) := by grind
  let first (e) := (endsOf m e).out.1
  let bits (s : V → S) (e) := decode (first e) (s (first e)) e
  have left : bits.LeftInverse state := fun z => funext fun e => read z (Sym2.out_fst_mem _)
  have right {s} (own : ∀ v, ∃ z, state z v = s v)
      (pairs : ∀ u v, s(u, v) ∈ m → Agree u v (s u) (s v)) : state (bits s) = s := by
    ext v
    obtain ⟨z, hz⟩ := own v
    have same (e) (mem : v ∈ endsOf m e) : bits s e = z e := by
      obtain ⟨u, eq⟩ := Sym2.mem_iff_exists.1 (endsOf m e).out_fst_mem
      have ends : bits s e = decode u (s u) e := pairs _ u (eq ▸ Multiset.coe_mem) e eq
      grind
    exact hz ▸ congrArg (code v) (by grind [bitsAt])
  refine ⟨fun v a s => (∃ z, state z v = s) ∧ test v a (decode v s), Agree, fun x => ?_⟩
  rw [acceptedCount]
  refine Fintype.sum_of_injective state left.injective _ _ (fun s other => ?_) fun z => ?_
  · exact Circuit.propIndicator_of_neg fun h => other ⟨_, right (fun v => (h.1 v).1) h.2⟩
  · have decoded (v) : decode v (state z v) = bitsAt (endsOf m) v z := inverse v z
    simp [agree, decoded]

end IsNetwork

abbrev legInputs (P : ℕ) (x : List D) (v : Fin P) : Option D := x[v.1]?

def IsSmallNetwork (B n q : ℕ) (F : List D → ℤ) : Prop :=
  ∃ P ∈ Set.Icc q B, ∃ m, (∀ v, degree v m ≤ n / 2) ∧ ∃ T, IsNetwork m T ∧ F = T ∘ legInputs P

theorem IsSmallNetwork.isPlanarCount [Fintype D] [Inhabited D] {B n q : ℕ} {F : List D → ℤ}
    (h : IsSmallNetwork B n q F) (hD : 2 ^ n ≤ card D) (hq : 0 < q) :
    IsPlanarCount ((2 * B + 1) ^ 2) q F := by
  obtain ⟨P, ⟨q_le, hP⟩, m, few, T, network, rfl⟩ := h
  obtain ⟨test, r, eq⟩ := network.exists_sum_indicator_pair_relations hD (by grind)
  let r' : Fin q ⊕ Fin P → Fin q ⊕ Fin P → D → D → Prop
    | .inl i, .inr v, a, b => i.1 = v → test v (some a) b
    | .inr u, .inr v, a, b => (q ≤ v → test v none b) ∧ (s(u, v) ∈ m → r u v a b)
    | _, .inl _, _, _ => True
  obtain ⟨G, grid, count : ∀ x, G (.ofFn x) = Circuit.solutionCount r' x⟩ :=
    exists_isPlanarCount_solutionCount hq (.refl _) r'
  refine (grid.mono (by grw [Fintype.card_fin, q_le, hP, two_mul])).congr ?_
  rintro y rfl
  have solves (s : Fin P → D) : (∀ u v, r' u v (u.elim y.get s) (v.elim y.get s)) ↔
      (∀ v, test v y[v.1]? (s v)) ∧ ∀ u v, s(u, v) ∈ m → r u v (s u) (s v) := by
    refine ⟨fun h => ⟨fun v => ?_, fun u v => (h (.inr u) (.inr v)).2⟩, ?_⟩
    · by_cases leg : v < y.length
      · simpa [leg] using h (.inl ⟨v, leg⟩) (.inr v) rfl
      · simpa [leg] using (h (.inr v) (.inr v)).1 (by omega)
    · rintro ⟨own, pairs⟩ (i | u) (j | v) <;> grind
  calc T (legInputs P y) = Circuit.solutionCount r' y.get := by
        simp only [eq, Circuit.solutionCount, solves]
    _ = G y := by rw [← count, List.ofFn_get]

end PlaneNet
