import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.FamilyDivisibility
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.SharpSubsequence
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra Topology
variable {p : ℕ} [Fact p.Prime] {G H A A₁ I : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁]
  {E : Edge p G} {E' : Edge p H} {φ : G →ₜ* H} {x : A →+* Ultra ℂ_[p]} {z : Roots p ℂ_[p]} {δ : Bool → ℕ → Chars G ℂ_[p]}
  {P Q : Bool → E.𝔸 A} {V V' : Bool → ℕ → Chars G ℂ_[p] → Ultra ℂ_[p] → Prop}

theorem Sharp.mono (h : Sharp E x z δ P V) (k : ∀ t j i η v, IsOfFinOrder η → V t j (δ t i * η) v → V' t j (δ t i * η) v) :
    Sharp E x z δ P V' := by
  obtain ⟨c, u, h1, h2, h3⟩ := h.val
  refine ⟨h.1, c, u, h1, h2, fun η f => (h3 η f).mono fun j h => ⟨fun t i => ?_, h.2⟩⟩
  have := fun v => k t j i _ v ((E.isOfFinOrder_θ z j.factorial).mul f)
  rw [mul_left_comm] at this
  exact this _ (h.1 t i)

theorem FamilyDivisibility.far {δ₀ : Chars G ℂ_[p]} (hδ : ∀ t g, Tendsto (fun i => (δ t i g : ℂ_[p])) atTop (𝓝 (δ₀ g))) (z : Roots p ℂ_[p]) (η : Chars G ℂ_[p])
    {P : Bool → Chars G ℂ_[p] → Prop} (h : ∀ t, ∀ᶠ χ in E.near ℂ_[p], P t χ) :
    ∀ᶠ j : ℕ in atTop, ∀ t i, P t (E.θ z j.factorial * (δ t i * η)) := eventually_all.2 fun t => by
  obtain ⟨r, h1, -, h2⟩ := FamilyDivisibility.eventually_ball p (hδ t)
  obtain ⟨n, hn⟩ := eventually_atTop.1 h2
  refine factorial_tendsto_atTop.eventually (p := fun j => ∀ i, P t (E.θ z j * (δ t i * η))) ?_
  filter_upwards [(E.tendsto_θ_mul z η).eventually (E.eventually_mul_ball (h t) h1),
    (Set.finite_Iic n).eventually_all.2 fun i _ => (E.tendsto_θ_mul z (δ t i * η)).eventually (h t)] with j k l i
  exact (le_total i n).elim (l i) fun e => by rw [mul_comm _ η, ← mul_assoc]; exact k _ fun g _ => hn i e g trivial

theorem Sharp.prod [Fintype I] [Nonempty I] {P : I → Bool → E.𝔸 A} {V : I → Bool → ℕ → Chars G ℂ_[p] → Ultra ℂ_[p] → Prop}
    (h : ∀ i, Sharp E x z δ (P i) (V i))
    {δ₀ : Chars G ℂ_[p]} (hδ : ∀ t g, Tendsto (fun i => (δ t i g : ℂ_[p])) atTop (𝓝 (δ₀ g)) := by assumption) :
    Sharp E x z δ (fun t => ∏ i, P i t) fun t j χ v => ∃ w : I → Ultra ℂ_[p], (∀ i, V i t j χ (w i)) ∧ v = ∏ i, w i := by
  have key t : OverAt E x (∏ i, P i t) ∧ ∀ᶠ χ in E.near ℂ_[p], valAt E x (∏ i, P i t) χ = ∏ i, valAt E x (P i t) χ := by
    have ne := Finset.univ_nonempty (α := I)
    generalize (Finset.univ : Finset I) = s at ne
    induction ne using Finset.Nonempty.cons_induction with
    | singleton i => simpa using (h i).1 t
    | cons i s _ _ ih =>
      simp only [Finset.prod_cons]
      exact ⟨((h i).1 t).mul ih.1, (ih.2.and (((h i).1 t).valAt_mul ih.1)).mono fun _ e => by rw [e.2, e.1]⟩
  choose c u h1 h2 h3 using fun i => (h i).val
  refine ⟨fun t => (key t).1, fun t j χ => ∏ i, c i t j χ, ∏ i, u i, by simp [h1],
    fun t j χ ν e => Finset.prod_congr rfl fun i _ => h2 i t j χ ν e, fun η f => ?_⟩
  filter_upwards [eventually_all.2 (h3 · η f), FamilyDivisibility.far hδ z η fun t => (key t).2] with j k e
  simp only [e, ← Finset.prod_mul_distrib]
  exact ⟨fun t i => ⟨_, fun a => (k a).1 t i, rfl⟩, tendsto_finset_prod _ fun a _ => (k a).2⟩

theorem Sharp.map (y : Pt p A) (j : A₁ →+* A) [IsLocalHom j] (k : E.IsHom E' φ) (hℓ : ∀ g, E'.ℓ (φ g) = E.ℓ g)
    {δ : Bool → ℕ → Chars H ℂ_[p]} {P : Bool → E.𝔸 A₁} (h : Sharp E (y.x.comp j) z (fun t i => (δ t i).comp φ) P V)
    {δ₀ : Chars H ℂ_[p]} (hδ : ∀ t g, Tendsto (fun i => (δ t i g : ℂ_[p])) atTop (𝓝 (δ₀ g)) := by assumption) :
    Sharp E' y.x z δ (fun t => Edge.map k j (P t)) fun t j χ => V t j (χ.comp φ) := by
  obtain ⟨c, u, h1, h2, h3⟩ := h.val
  have m : ∀ a b : Chars H ℂ_[p], (a * b).comp φ = a.comp φ * b.comp φ := fun _ _ => rfl
  refine ⟨fun t => y.overAt_map j k (h.1 t), fun t j χ => c t j (χ.comp φ), u, h1,
    fun t j χ ν e => h2 t j (χ.comp φ) (ν.comp φ) fun d h => e _ (k.mem d h), fun η f => ?_⟩
  filter_upwards [h3 (η.comp φ) ((MonoidHom.mk' (fun a : Chars H ℂ_[p] => a.comp φ) m).isOfFinOrder f),
    FamilyDivisibility.far hδ z η fun t => y.valAt_map j k (h.1 t)] with j k e
  simpa only [e, m, Edge.θ_comp hℓ] using k

theorem Sharp.sim (y : Pt p A) {δ₀ : Chars G ℂ_[p]} (hδ : ∀ t g, Tendsto (fun i => (δ t i g : ℂ_[p])) atTop (𝓝 (δ₀ g)))
    (hP : ∀ t, (P t).Primitive) (h : Sharp E y.x z δ P V) (k : Sharp E y.x z δ Q V')
    (e : ∀ t j i η v v', IsOfFinOrder η → V t j (δ t i * η) v → V' t j (δ t i * η) v' → v = v') :
    Sim E (fun t => E.spec y.f (P t)) fun t => E.spec y.f (Q t) := by
  obtain ⟨c, u, h1, h2, h3⟩ := h.val
  obtain ⟨d, v, k1, k2, k3⟩ := k.val
  obtain ⟨b, a, ha : a.1 = _, hb⟩ := FamilyDivisibility.lemma4 y.C.isPoint_ultralimitRing Subtype.val_injective z (fun t => y.overAt_iff.1 (h.1 t))
    (fun t => y.overAt_iff.1 (k.1 t)) (fun t => (E.primitive_spec y.f).2 (hP t)) hδ factorial_tendsto_atTop h2 k2 u
    (norm_ne_zero_iff.1 (k1.trans_ne one_ne_zero)) fun η f => by
      filter_upwards [h3 η f, k3 η f, FamilyDivisibility.far hδ z η fun t => y.valAt_eq (h.1 t), FamilyDivisibility.far hδ z η fun t => y.valAt_eq (k.1 t)] with j a b e1 e2
      refine ⟨fun t => .of_forall fun i => ?_, a.2, b.2⟩
      have := fun v v' => e t j i _ v v' ((E.isOfFinOrder_θ z j.factorial).mul f)
      rw [mul_left_comm] at this
      simpa only [e1, e2] using this _ _ (a.1 t i) (b.1 t i)
  obtain ⟨a, rfl⟩ : IsUnit a := isUnit_of_dvd_one (y.C.ultralimitRing_dvd_iff.2 (by simp [ha, h1, k1]))
  exact ⟨b, a, hb⟩

variable [IsAdicComplete (maximalIdeal A) A]

theorem Sharp.twist (η : G →* Aˣ) (hη : ∀ g, (η g : A) - 1 ∈ maximalIdeal A) (χ₀ : Chars G ℂ_[p])
    (e : ∀ g, x (η g) = algebraMap ℂ_[p] _ (χ₀ g)) (h : Sharp E x z (fun t i => χ₀ * δ t i) P V)
    {δ₀ : Chars G ℂ_[p]} (hδ : ∀ t g, Tendsto (fun i => (δ t i g : ℂ_[p])) atTop (𝓝 (δ₀ g)) := by assumption) :
    Sharp E x z δ (fun t => E.twist η hη (P t)) fun t j χ => V t j (χ₀ * χ) := by
  obtain ⟨c, u, h1, h2, h3⟩ := h.val
  refine ⟨fun t => (h.1 t).twist η hη, fun t j χ => c t j (χ₀ * χ), u, h1, fun t j χ ν e => by simp only [← mul_assoc, h2 t j _ ν e], fun ξ f => ?_⟩
  filter_upwards [h3 ξ f, FamilyDivisibility.far hδ z ξ fun t => (h.1 t).valAt_twist η hη χ₀ e] with j k e
  simpa only [e, mul_assoc, mul_left_comm χ₀] using k

theorem lemma4 {δ₀ : Chars G ℂ_[p]} (hδ : ∀ t g, Tendsto (fun i => (δ t i g : ℂ_[p])) atTop (𝓝 (δ₀ g))) (hP : ∀ t, (P t).Primitive)
    (h : Dense fun x => ∃ V V', Sharp E x z δ P V ∧ Sharp E x z δ Q V' ∧
      ∀ t j i η v v', IsOfFinOrder η → V t j (δ t i * η) v → V' t j (δ t i * η) v' → v = v') : Sim E P Q :=
  .of_dense hP <| h.mono fun x ⟨V, V', a, b, e⟩ => by
    obtain ⟨y, rfl, -⟩ := a.overAt true
    exact ⟨y, rfl, a.sim y hδ hP b e⟩

end ArtinSoluble.L.Fam
