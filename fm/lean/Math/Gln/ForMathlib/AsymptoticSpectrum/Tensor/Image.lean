import Gln.ForMathlib.Combinatorics.Setoid

open Finset

namespace Tensor

abbrev Partitions (V Ω : Type) : Type := V → Setoid Ω

namespace Partitions

variable {V W Ω Θ ι : Type} {Ξ : ι → Type} (κ : Partitions V Ω) (κ' : Partitions V Θ)

@[instance_reducible]
def push (g : V → W) : Partitions W Ω := fun w => ⨅ (v) (_ : g v = w), κ v

@[instance_reducible]
def prod : Partitions V (Ω × Θ) := fun v => (κ v).prod (κ' v)

@[instance_reducible]
def pi (κ : ∀ i, Partitions V (Ξ i)) : Partitions V (∀ i, Ξ i) := fun v => @piSetoid _ _ (κ · v)

abbrev single (Ω : Type) (v : V) : Partitions V Ω := push ⊥ fun _ : Unit => v

abbrev restrict (Q : Finset V) : Partitions V Ω := push (fun v : Q => κ v) (↑)

def IsBox (E : Set Ω) : Prop := ∀ s, (∀ v, ∃ t ∈ E, κ v s t) → s ∈ E

class HasFiniteSupport : Prop where
  eventually_rel : ∀ᶠ v in .cofinite, ∀ s t, κ v s t

variable {κ κ'}

@[simp] theorem push_apply {g : V → W} {w s t} : κ.push g w s t ↔ ∀ v, g v = w → κ v s t :=
  Setoid.iInf_iff.trans (forall_congr' fun _ => Setoid.iInf_iff)

@[simp high] theorem restrict_apply {Q : Finset V} {v s t} :
    κ.restrict Q v s t ↔ (v ∈ Q → κ v s t) :=
  push_apply.trans ⟨fun known mem => known ⟨v, mem⟩ rfl, fun | known, ⟨_, mem⟩, rfl => known mem⟩

@[simp] theorem prod_apply {v s t} : κ.prod κ' v s t ↔ κ v s.1 t.1 ∧ κ' v s.2 t.2 := .rfl

@[simp] theorem pi_apply {κ : ∀ i, Partitions V (Ξ i)} {v s t} :
    pi κ v s t ↔ ∀ i, κ i v (s i) (t i) := .rfl

@[ext] theorem ext {κ' : Partitions V Ω} (h : ∀ v s t, κ v s t ↔ κ' v s t) : κ = κ' :=
  funext fun v => Setoid.ext (h v)

@[simp] theorem push_id : κ.push id = κ := ext (by simp)

@[simp] theorem push_push {W' : Type} (f : V → W) (g : W → W') :
    (κ.push f).push g = κ.push (g ∘ f) :=
  ext fun _ _ _ => by simpa using ⟨fun known v eq => known _ eq v rfl, fun known _ eq v eq' => known v (eq' ▸ eq)⟩

theorem IsBox.preimage {E} (hE : κ.IsBox E) {κ' : Partitions W Θ} (g : V → W) (e : Θ → Ω)
    (known : ∀ v s t, κ' (g v) s t → κ v (e s) (e t)) : κ'.IsBox (e ⁻¹' E) :=
  fun _ near => hE _ fun v => (near (g v)).elim fun t ht => ⟨e t, ht.1, known _ _ _ ht.2⟩

variable (κ) in
theorem isBox_hull (D : Set Ω) : κ.IsBox {s | ∀ v, ∃ t ∈ D, κ v s t} := fun s near v => by
  obtain ⟨t, near', rel⟩ := near v
  exact (near' v).imp fun _ => .imp_right ((κ v).trans' rel)

theorem IsBox.fibre {v E} (hE : (κ.prod (single Θ v)).IsBox E) {p : Set Θ → Prop}
    (nonempty : ∀ F, p F → F.Nonempty) : κ.IsBox {s | p {t | (s, t) ∈ E}} := by
  intro s near
  choose s' holds rel using near
  choose t' mem using fun u => nonempty _ (holds u)
  have replace {s₁ s₂ t} (rel : κ v s₂ s₁) (near : ∀ u, ∃ z ∈ E, κ u s₂ z.1)
      (h : (s₁, t) ∈ E) : (s₂, t) ∈ E := by
    refine hE _ fun u => ?_
    obtain rfl | ne := eq_or_ne v u
    · exact ⟨_, h, rel, Setoid.refl' ..⟩
    · exact (near u).imp fun _ => .imp_right (⟨·, by simp [ne]⟩)
  have same (t) : (s, t) ∈ E ↔ (s' v, t) ∈ E :=
    ⟨replace ((κ v).symm' (rel v)) fun _ => ⟨_, mem v, Setoid.refl' ..⟩,
      replace (rel v) fun u => ⟨_, mem u, rel u⟩⟩
  simpa [same] using holds v

variable (κ) in
theorem exists_restrict_eq [h : κ.HasFiniteSupport] : ∃ Q, κ.restrict Q = κ := by
  obtain ⟨Q, hQ⟩ := (Filter.eventually_cofinite.1 h.1).exists_finset
  refine ⟨Q, ext fun v s t => ?_⟩
  have outside (hv : v ∉ Q) : κ v s t := not_not.1 ((hQ v).not.1 hv) s t
  rw [restrict_apply]
  tauto

instance [Finite V] : κ.HasFiniteSupport := ⟨Set.toFinite _⟩

instance [Subsingleton Ω] : κ.HasFiniteSupport :=
  ⟨.of_forall fun v s t => Subsingleton.elim s t ▸ (κ v).refl' s⟩

instance [κ.HasFiniteSupport] (g : V → W) : (κ.push g).HasFiniteSupport := by
  classical
  obtain ⟨Q, eq⟩ := κ.exists_restrict_eq
  refine ⟨(Q.image g).eventually_cofinite_notMem.mono fun w outside s t => ?_⟩
  rw [← eq]
  exact push_apply.2 fun v sent => restrict_apply.2 fun mem => (outside (by grind)).elim

instance [h : κ.HasFiniteSupport] [h' : κ'.HasFiniteSupport] : (κ.prod κ').HasFiniteSupport :=
  ⟨(h.1.and h'.1).mono fun _ h _ _ => ⟨h.1 .., h.2 ..⟩⟩

instance [Finite ι] {κ : ∀ i, Partitions V (Ξ i)} [h : ∀ i, (κ i).HasFiniteSupport] :
    (pi κ).HasFiniteSupport :=
  ⟨(Filter.eventually_all.2 (h · |>.1)).mono fun _ h _ _ _ => h ..⟩

end Partitions

open Partitions

variable {K : Type} [CommRing K] {V W W' A Ω Θ Ξ : Type} [Fintype Ω] [Fintype Θ] [Fintype Ξ]
  {κ : Partitions V Ω} {κ' : Partitions V Θ} {τ : Partitions W A} {μ : Ω → K}
  {ν : Θ → K} {g : V → W}

@[simp] def kron (μ : Ω → K) (ν : Θ → K) (s : Ω × Θ) : K := μ s.1 * ν s.2

@[inherit_doc] scoped infixl:70 " ⊠ " => Tensor.kron

open Classical in
@[simps] noncomputable def fibreSum (E : Set (A × Ω)) : (Ω → K) →ₗ[K] A → K where
  toFun μ a := ∑ s with (a, s) ∈ E, μ s
  map_add' := by simp [funext_iff, sum_add_distrib]
  map_smul' := by simp [funext_iff, mul_sum]

noncomputable def images (κ : Partitions V Ω) (μ : Ω → K) (g : V → W) (τ : Partitions W A) :
    Set (A → K) :=
  (fibreSum · μ) '' {E | (τ.prod (κ.push g)).IsBox E}

theorem images_push (h : W → W') (τ : Partitions W' A) :
    images (κ.push g) μ h τ = images κ μ (h ∘ g) τ := by rw [images, push_push, images]

theorem images_prod : images (κ'.prod κ) (ν ⊠ μ) g τ =
    (fun R a => ∑ u, ν u * R (a, u)) '' images κ μ g (τ.prod (κ'.push g)) := by
  let e := Equiv.prodAssoc A Θ Ω
  have boxes (E) : (τ.prod ((κ'.prod κ).push g)).IsBox E ↔
      ((τ.prod (κ'.push g)).prod (κ.push g)).IsBox (e ⁻¹' E) :=
    ⟨(·.preimage id e (by simp +contextual [e])),
      fun box => by simpa using box.preimage id e.symm (by simp +contextual [e])⟩
  have sums (E) : fibreSum E (ν ⊠ μ) = fun a => ∑ u, ν u * fibreSum (e ⁻¹' E) μ (a, u) := by
    simp only [funext_iff, fibreSum_apply, sum_filter, Fintype.sum_prod_type, mul_sum,
      mul_ite, mul_zero]
    exact fun _ => rfl
  ext R
  rw [images, images, Set.image_image, Set.mem_image, Set.mem_image,
    e.injective.preimage_surjective.exists]
  simp [boxes, sums]

def IsSimulatedBy (κ : Partitions V Ω) (μ : Ω → K) (κ' : Partitions V Θ) (ν : Θ → K) : Prop :=
  ∀ ⦃W A⦄ (g : V → W) (τ : Partitions W A), images κ μ g τ ⊆ images κ' ν g τ

namespace IsSimulatedBy

theorem of_sum_fiber [DecidableEq Ω] [DecidableEq Θ] (ξ : Ξ → K) (f : Ξ → Ω) (h : Ξ → Θ)
    (hμ : ∀ s, μ s = ∑ x with f x = s, ξ x)
    (hν : ∀ t, (∀ v, ∃ x ∈ ξ.support, κ' v t (h x)) → ν t = ∑ x with h x = t, ξ x)
    (known : ∀ v, ∀ x ∈ ξ.support, ∀ x' ∈ ξ.support, κ' v (h x) (h x') → κ v (f x) (f x')) :
    IsSimulatedBy κ μ κ' ν := by
  classical
  rintro W A g τ _ ⟨E, box, rfl⟩
  let D := Prod.map id h '' {z : A × Ξ | z.2 ∈ ξ.support ∧ (z.1, f z.2) ∈ E}
  let E' := {z | ∀ w, ∃ z' ∈ D, τ.prod (κ'.push g) w z z'}
  have witness {a t} (mem : (a, t) ∈ E') (w) : ∃ a', ∃ x ∈ ξ.support,
      (a', f x) ∈ E ∧ τ w a a' ∧ ∀ v, g v = w → κ' v t (h x) := by
    obtain ⟨_, ⟨⟨a', x⟩, ⟨hx, inside⟩, rfl⟩, same_row, same_part⟩ := mem w
    exact ⟨a', x, hx, inside, same_row, push_apply.1 same_part⟩
  have near {a t} (mem : (a, t) ∈ E') (v) : ∃ x ∈ ξ.support, κ' v t (h x) := by
    obtain ⟨-, x, hx, -, -, same_part⟩ := witness mem (g v)
    exact ⟨x, hx, same_part v rfl⟩
  have mem_iff (a x) (hx : x ∈ ξ.support) : (a, h x) ∈ E' ↔ (a, f x) ∈ E := by
    constructor
    ·
      refine fun mem => box _ fun w => ?_
      obtain ⟨a', x', hx', inside, same_row, same_part⟩ := witness mem w
      have same : κ.push g w (f x) (f x') :=
        push_apply.2 fun v eq => known v x hx x' hx' (same_part v eq)
      exact ⟨(a', f x'), inside, same_row, same⟩
    · intro mem w
      have generator : (a, h x) ∈ D := ⟨(a, x), ⟨hx, mem⟩, rfl⟩
      exact ⟨(a, h x), generator, Setoid.refl' ..⟩
  refine ⟨E', isBox_hull _ D, funext fun a => ?_⟩
  calc ∑ t with (a, t) ∈ E', ν t = ∑ t with (a, t) ∈ E', ∑ x with h x = t, ξ x :=
        sum_congr rfl fun t ht => hν t (near (mem_filter.1 ht).2)
    _ = ∑ x with (a, h x) ∈ E', ξ x := by simp [sum_fiberwise_eq_sum_filter]
    _ = ∑ x with (a, f x) ∈ E, ξ x := by
        rw [← sum_filter_ne_zero, ← sum_filter_ne_zero {x | (a, f x) ∈ E}]
        exact sum_congr (Finset.ext fun x => by simpa using mem_iff a x) fun _ _ => rfl
    _ = ∑ s with (a, s) ∈ E, μ s := by simp [hμ, sum_fiberwise_eq_sum_filter]

theorem of_injective {h : Ω → Θ} (injective : h.Injective) (eq : ∀ s, μ s = ν (h s))
    (onto : ∀ t ∈ ν.support, (∀ v, ∃ s ∈ μ.support, κ' v t (h s)) → t ∈ Set.range h)
    (known : ∀ v, ∀ s ∈ μ.support, ∀ s' ∈ μ.support, κ' v (h s) (h s') → κ v s s') :
    IsSimulatedBy κ μ κ' ν := by
  classical
  refine of_sum_fiber μ id h (by simp [sum_filter]) (fun t near => ?_) known
  obtain ⟨s, rfl⟩ | outside := em (t ∈ Set.range h)
  · simp [injective.eq_iff, sum_filter, eq]
  · rw [Function.notMem_support.1 (outside <| onto t · near), sum_eq_zero (by grind)]

theorem of_eq {κ' : Partitions V Ω} {ν : Ω → K}
    (eq : ∀ t, (∀ v, ∃ s ∈ μ.support, κ' v t s) → ν t = μ t)
    (known : ∀ v, ∀ s ∈ μ.support, ∀ s' ∈ μ.support,
      κ' v s s' → κ v s s') : IsSimulatedBy κ μ κ' ν := by
  classical
  exact of_sum_fiber μ id id (by simp [sum_filter]) (by simpa [sum_filter]) known

protected theorem ite {E : Ω → Prop} [DecidablePred E] {v : V} (knows : κ v ≤ .ker E) :
    IsSimulatedBy κ (fun s => if E s then μ s else 0) κ μ := by
  refine of_eq (fun t near => ?_) fun _ _ _ _ _ => id
  obtain ⟨s, support, same⟩ := near v
  have kept : E t := (knows same).mpr (ite_ne_right_iff.1 support).1
  simp [kept]

theorem graph {κ₀ : Partitions V Ω} {ξ : Ω × Θ → K} (c : Ω → Θ) (v : V) (knows : κ₀ v ≤ .ker c)
    (knows' : ∀ a b, κ' v a b → a = b) (eq : ∀ s, μ s = ξ (s, c s))
    (known : ∀ w s t, κ₀ w s t → κ' w (c s) (c t) → κ w s t) :
    IsSimulatedBy κ μ (κ₀.prod κ') ξ := by
  refine of_injective (h := fun s => (s, c s)) (fun _ _ => congrArg Prod.fst) eq
    (fun (t, a) _ near => ?_) fun w s _ t _ same => known w s t same.1 same.2
  obtain ⟨s, -, same, same'⟩ := near v
  have checked : c t = a := (knows same).trans (knows' _ _ same').symm
  exact ⟨t, Prod.ext rfl checked⟩

theorem single [DecidableEq Ω] (s : Ω) (γ : K) :
    IsSimulatedBy κ (Pi.single s γ) ⊤ fun _ : Unit => γ :=
  of_sum_fiber (fun _ => γ) (fun _ : Unit => s) id
    (by simp +contextual [Pi.single_apply, filter_const, apply_ite, eq_comm]) (by simp) (by simp)

theorem of_equiv (e : Ω ≃ Θ) (eq : ∀ s, μ s = ν (e s))
    (known : ∀ v s s', κ' v (e s) (e s') → κ v s s') : IsSimulatedBy κ μ κ' ν :=
  of_injective e.injective eq (by simp) fun v s _ s' _ => known v s s'

variable (h : IsSimulatedBy κ μ κ' ν)
include h

protected theorem push (f : V → W) : IsSimulatedBy (κ.push f) μ (κ'.push f) ν :=
  fun _ _ g τ => by simpa only [images_push] using h (g ∘ f) τ

theorem prod_left (κ'' : Partitions V Ξ) (ξ : Ξ → K) :
    IsSimulatedBy (κ''.prod κ) (ξ ⊠ μ) (κ''.prod κ') (ξ ⊠ ν) :=
  fun _ _ _ _ => by grw [images_prod, images_prod, h _ _]

end IsSimulatedBy

end Tensor
