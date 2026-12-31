import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open Filter

variable {Ω K I : Type*} [Field K]

def Invariant (r : Setoid Ω) (φ : Ω → K) : Prop := ∀ ⦃z z'⦄, r z z' → φ z = φ z'

theorem Invariant.mul {r : Setoid Ω} {φ ψ : Ω → K} (hφ : Invariant r φ) (hψ : Invariant r ψ) :
    Invariant r (φ * ψ) := fun _ _ h => by simp [hφ h, hψ h]

omit [Field K] in
theorem Invariant.mono {r r' : Setoid Ω} {φ : Ω → K} (hφ : Invariant r φ) (h : r' ≤ r) :
    Invariant r' φ := fun _ _ hz => hφ (h hz)

open scoped Classical in
def classIndicator (r : Setoid Ω) (z : Ω) : Ω → K := fun z' => if r z z' then 1 else 0

theorem classIndicator_of_rel {r : Setoid Ω} {z z' : Ω} (h : r z z') :
    classIndicator (K := K) r z z' = 1 := ite_eq_left h

theorem classIndicator_of_not_rel {r : Setoid Ω} {z z' : Ω} (h : ¬ r z z') :
    classIndicator (K := K) r z z' = 0 := ite_eq_right h

theorem invariant_classIndicator (r : Setoid Ω) (z : Ω) : Invariant r (classIndicator (K := K) r z) := by
  intro a b h
  by_cases ha : r z a
  · rw [classIndicator_of_rel ha, classIndicator_of_rel (r.trans ha h)]
  · rw [classIndicator_of_not_rel ha, classIndicator_of_not_rel fun hb => ha (r.trans hb (r.symm h))]

variable (L : (Ω → K) →ₗ[K] K)

def mass (r : Setoid Ω) (z : Ω) : K := L (classIndicator r z)

theorem mass_congr {r : Setoid Ω} {z z' : Ω} (h : r z z') : mass L r z = mass L r z' := by
  classical
  refine congrArg L (funext fun a => if_congr ⟨r.trans (r.symm h), r.trans h⟩ rfl rfl)

def IsAtomic (r : Setoid Ω) : Prop :=
  ∃ S : Finset Ω, ∀ φ, Invariant r φ → (∀ z ∈ S, φ z = 0) → L φ = 0

structure AreAtoms (r : Setoid Ω) (S : Finset Ω) : Prop where
  eq_of_rel : ∀ z ∈ S, ∀ z' ∈ S, r z z' → z = z'
  mass_ne : ∀ z ∈ S, mass L r z ≠ 0

structure IsSupport (r : Setoid Ω) (S : Finset Ω) : Prop extends AreAtoms L r S where
  eq_sum : ∀ φ, Invariant r φ → L φ = ∑ z ∈ S, mass L r z * φ z

variable {L}

theorem IsAtomic.exists_support {r : Setoid Ω} (h : IsAtomic L r) : ∃ S, IsSupport L r S := by
  classical
  obtain ⟨S₀, hS₀⟩ := h
  set S := S₀.image fun z => (Quotient.mk r z).out with hS
  have hsep : ∀ z ∈ S, ∀ z' ∈ S, r z z' → z = z' := by
    simp only [hS, Finset.forall_mem_image]
    intro a _ b _ hab
    rw [Quotient.out_equiv_out.1 hab]
  refine ⟨S.filter (mass L r · ≠ 0), ⟨fun z hz z' hz' => hsep z (Finset.mem_filter.1 hz).1 z'
    (Finset.mem_filter.1 hz').1, fun z hz => (Finset.mem_filter.1 hz).2⟩, fun φ hφ => ?_⟩
  rw [Finset.sum_filter_of_ne fun z _ => left_ne_zero_of_mul]
  have := hS₀ (φ - ∑ z ∈ S, φ z • classIndicator r z)
    (fun a b hab => by simp [hφ hab, invariant_classIndicator r _ hab]) fun a ha => by
      have hm : (Quotient.mk r a).out ∈ S := Finset.mem_image_of_mem _ ha
      have hr : r (Quotient.mk r a).out a := Quotient.mk_out a
      rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem _ hm]
      · simp [classIndicator_of_rel hr, hφ hr]
      · intro b hb hne
        simp [classIndicator_of_not_rel fun h => hne (hsep _ hb _ hm (r.trans h (r.symm hr)))]
  simpa [sub_eq_zero, mass, mul_comm] using this

namespace IsSupport
variable {r r' : Setoid Ω} {S : Finset Ω} (h : IsSupport L r S)
include h

theorem exists_rel (hr : r ≤ r') {z : Ω} (hz : mass L r' z ≠ 0) : ∃ z' ∈ S, r' z z' := by
  contrapose! hz
  rw [mass, h.eq_sum _ ((invariant_classIndicator r' z).mono hr)]
  exact Finset.sum_eq_zero fun a ha => by rw [classIndicator_of_not_rel (hz a ha), mul_zero]

theorem congr {φ ψ : Ω → K} (hφ : Invariant r φ) (hψ : Invariant r ψ) (he : ∀ z ∈ S, φ z = ψ z) :
    L φ = L ψ := by
  rw [h.eq_sum φ hφ, h.eq_sum ψ hψ]
  exact Finset.sum_congr rfl fun z hz => by rw [he z hz]

theorem eq_mass {φ : Ω → K} (hφ : Invariant r φ) {z : Ω} (h1 : φ z = 1)
    (h0 : ∀ z' ∈ S, ¬ r z z' → φ z' = 0) : L φ = mass L r z := by
  refine h.congr hφ (invariant_classIndicator r z) fun a ha => ?_
  by_cases hr : r z a
  · rw [classIndicator_of_rel hr, ← hφ hr, h1]
  · rw [classIndicator_of_not_rel hr, h0 a ha hr]

end IsSupport

variable (L) in
def withDensity (ψ : Ω → K) : (Ω → K) →ₗ[K] K := L ∘ₗ LinearMap.mulLeft K ψ

@[simp] theorem withDensity_apply (ψ φ : Ω → K) : withDensity L ψ φ = L (ψ * φ) := rfl

theorem IsAtomic.withDensity {r : Setoid Ω} (h : IsAtomic L r) {ψ : Ω → K} (hψ : Invariant r ψ) :
    IsAtomic (withDensity L ψ) r :=
  h.imp fun _ hS _ hφ h0 => hS _ (hψ.mul hφ) fun z hz => by simp [h0 z hz]

theorem mass_withDensity {r : Setoid Ω} {ψ : Ω → K} (hψ : Invariant r ψ) (z : Ω) :
    mass (withDensity L ψ) r z = ψ z * mass L r z := by
  rw [mass, mass, withDensity_apply, ← smul_eq_mul (ψ z), ← map_smul]
  refine congrArg L (funext fun a => ?_)
  by_cases hr : r z a
  · simp [hψ hr]
  · simp [classIndicator_of_not_rel hr]

variable [SemilatticeSup I]

structure IsCompleteTower (r : I → Setoid Ω) : Prop where
  antitone : Antitone r
  complete : ∀ z : I → Ω, (∀ i j, i ≤ j → r i (z i) (z j)) → ∃ a, ∀ i, r i (z i) a

theorem IsCompleteTower.exists_support [Nonempty I] {r : I → Setoid Ω} (hr : IsCompleteTower r)
    (hL : ∀ i, IsAtomic L (r i)) (hN : ∃ N, ∀ i S, AreAtoms L (r i) S → S.card ≤ N) :
    ∃ S, ∀ᶠ i in atTop, IsSupport L (r i) S := by
  classical
  choose S hS using fun i => (hL i).exists_support
  obtain ⟨N, hN⟩ := hN
  have hb : BddAbove (Set.range fun i => (S i).card) := ⟨N, by
    rintro _ ⟨i, rfl⟩; exact hN i _ (hS i).toAreAtoms⟩
  obtain ⟨i, hi⟩ := Nat.sSup_mem (Set.range_nonempty _) hb
  have hmax (j) : (S j).card ≤ (S i).card := (le_csSup hb ⟨j, rfl⟩).trans hi.ge
  choose! up hup hrel using fun j z (hz : z ∈ S i) =>
    (hS (i ⊔ j)).exists_rel (hr.antitone le_sup_left) ((hS i).mass_ne z hz)
  have hinj (j) {a b} (ha : a ∈ S i) (hb : b ∈ S i) (h : r i (up j a) b) : a = b :=
    (hS i).eq_of_rel a ha b hb ((r i).trans (hrel j a ha) h)
  have hinjOn (j) : Set.InjOn (up j) (S i) := fun a ha b hb h =>
    hinj j ha hb (h ▸ (r i).symm (hrel j b hb))
  have himage (j) : (S i).image (up j) = S (i ⊔ j) :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (hup j))
      ((hmax _).trans (Finset.card_image_of_injOn (hinjOn j)).ge)
  choose! lim hlim using fun z (hz : z ∈ S i) => hr.complete (up · z) fun j k hjk => by
    obtain ⟨a, ha, h⟩ := (hS (i ⊔ k)).exists_rel (hr.antitone (sup_le_sup_left hjk i))
      ((hS (i ⊔ j)).mass_ne _ (hup j z hz))
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (himage k ▸ ha)
    obtain rfl := hinj j hz hb ((r i).trans (hr.antitone le_sup_left h) ((r i).symm (hrel k b hb)))
    exact hr.antitone le_sup_right h
  have hsep {a b} (ha : a ∈ S i) (hb : b ∈ S i) (h : r i (lim a) (lim b)) : a = b :=
    hinj i ha hb ((r i).trans (hlim a ha i) ((r i).trans h
      ((r i).symm ((r i).trans (hrel i b hb) (hlim b hb i)))))
  refine ⟨(S i).image lim, (eventually_ge_atTop i).mono fun j hj => ?_⟩
  have hSj : IsSupport L (r j) ((S i).image (up j)) := by
    rw [himage, sup_of_le_right hj]; exact hS j
  refine ⟨⟨?_, ?_⟩, fun φ hφ => ?_⟩
  · simp only [Finset.forall_mem_image]
    exact fun a ha b hb h => by rw [hsep ha hb (hr.antitone hj h)]
  · simp only [Finset.forall_mem_image]
    exact fun a ha => mass_congr L (hlim a ha j) ▸ hSj.mass_ne _ (Finset.mem_image_of_mem _ ha)
  · rw [hSj.eq_sum φ hφ, Finset.sum_image (hinjOn j),
      Finset.sum_image (g := lim) fun a ha b hb h => hsep ha hb (h ▸ (r i).refl _)]
    exact Finset.sum_congr rfl fun a ha => by rw [mass_congr L (hlim a ha j), hφ (hlim a ha j)]

theorem exists_linearMap_eventually_eq [Nonempty I] (μ : I → (Ω → K) →ₗ[K] K) :
    ∃ L : (Ω → K) →ₗ[K] K, ∀ φ c, (∀ᶠ i in atTop, μ i φ = c) → L φ = c := by
  obtain ⟨ρ, hρ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := Germ (atTop : Filter I) K))
  let γ : (Ω → K) →ₗ[K] Germ (atTop : Filter I) K :=
    { toFun := fun φ => ((fun i => μ i φ : I → K) : Germ _ K)
      map_add' := fun φ ψ => by simp only [map_add]; rfl
      map_smul' := fun c φ => by simp only [map_smul]; rfl }
  refine ⟨ρ ∘ₗ γ, fun φ c h => ?_⟩
  have : γ φ = c • 1 := Germ.coe_eq.2 (h.mono fun i hi => by simpa using hi)
  simp [this, hρ]

omit [SemilatticeSup I] in
theorem exists_eq_sum_of_ker {V : Type*} [AddCommGroup V] [Module K V] {e : I → V →ₗ[K] K} {Λ : V →ₗ[K] K}
    {S : Finset I} (h : ∀ f, (∀ i ∈ S, e i f = 0) → Λ f = 0) : ∃ c : S → K, ∑ i, c i • e i = Λ :=
  (Submodule.mem_span_range_iff_exists_fun K).1 <|
    mem_span_of_iInf_ker_le_ker (L := fun i : S => e i) fun f hf => h f (by simpa using hf)

theorem exists_distribution [Nonempty I] {V : Type*} [AddCommGroup V] [Module K V] {r : I → Setoid Ω}
    {M : I → Submodule K V} (hM : Monotone M) (hall : ∀ f, ∃ i, f ∈ M i) (e : V →ₗ[K] Ω → K)
    (hinv : ∀ i, ∀ f ∈ M i, Invariant (r i) (e f))
    (hsep : ∀ i z (S : Finset Ω), (∀ z' ∈ S, ¬ r i z z') → ∃ f ∈ M i, e f z = 1 ∧ ∀ z' ∈ S, e f z' = 0)
    (Λ : V →ₗ[K] K) (hΛ : ∀ i, ∃ S : Finset Ω, ∀ f ∈ M i, (∀ z ∈ S, e f z = 0) → Λ f = 0) :
    ∃ L : (Ω → K) →ₗ[K] K, (∀ f, L (e f) = Λ f) ∧ ∀ i, IsAtomic L (r i) := by
  classical
  have hint (i φ) (hφ : Invariant (r i) φ) (S : Finset Ω) : ∃ f ∈ M i, ∀ z ∈ S, e f z = φ z := by
    induction S using Finset.induction with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | insert a S _ ih =>
      obtain ⟨f, hf, h⟩ := ih
      simp only [Finset.forall_mem_insert]
      by_cases! ha : ∃ z ∈ S, r i a z
      · obtain ⟨z, hz, hr⟩ := ha
        exact ⟨f, hf, by rw [hinv i f hf hr, hφ hr, h z hz], h⟩
      obtain ⟨g, hg, h1, h0⟩ := hsep i a S ha
      exact ⟨f + (φ a - e f a) • g, add_mem hf (Submodule.smul_mem _ _ hg), by simp [h1],
        fun z hz => by simp [h z hz, h0 z hz]⟩
  choose S hS using hΛ
  choose c hc using fun i => exists_eq_sum_of_ker (S := S i) (Λ := Λ ∘ₗ (M i).subtype)
    (e := fun z => LinearMap.proj z ∘ₗ e ∘ₗ (M i).subtype) fun f => hS i f f.2
  have hc' (i f) (hf : f ∈ M i) : ∑ z, c i z * e f z = Λ f := by
    simpa using LinearMap.congr_fun (hc i) ⟨f, hf⟩
  obtain ⟨L, hL⟩ := exists_linearMap_eventually_eq (K := K) fun i => ∑ z, c i z • LinearMap.proj z.1
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at hL
  refine ⟨L, fun f => ?_, fun i => ⟨S i, fun φ hφ h0 => hL _ _ ?_⟩⟩
  · obtain ⟨i, hi⟩ := hall f
    exact hL _ _ ((eventually_ge_atTop i).mono fun j hj => hc' j f (hM hj hi))
  filter_upwards [eventually_ge_atTop i] with j hj
  obtain ⟨f, hf, h⟩ := hint i φ hφ (S i ∪ S j)
  rw [← hS i f hf fun z hz => (h z (Finset.mem_union_left _ hz)).trans (h0 z hz), ← hc' j f (hM hj hf)]
  exact Finset.sum_congr rfl fun z _ => by rw [h z (Finset.mem_union_right _ z.2)]

end MainClauses.AnabelianReciprocity.Forms.Transfer
