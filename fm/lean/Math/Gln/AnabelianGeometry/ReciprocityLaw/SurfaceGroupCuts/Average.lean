import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.Action
import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.Generic
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Existence

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Average
open Matrix Module GoodPlaces Layers.Classes

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {Y Y₁ : X.Level} {ℓ : ℕ}
  [Fact ℓ.Prime] {V : Y.Layer ℓ} {ρ : X.E →ₜ* GL (Fin V.N) ℚ_[ℓ]} (hX : X.IsHyperbolic)
  (hρ : V.ExtendsTo ρ) {Q : Type} [Group Q] {π : X.E →* Q} (hπ : ∀ x, π x = 1 ↔ x ∈ Y.R)
  (hY : Y.R ≤ Y₁.R) {A : Subgroup Q} [Fintype A] (hA : ∀ x ∈ Y₁.geom, π x ∈ A) {s : A → X.E}
  (hs : ∀ a, s a ∈ Y₁.geom ∧ π (s a) = a)
include hX hρ hπ hY hA hs

theorem exists_transfer (V₁ : Y₁.Layer ℓ) :
    ∃ g : (Fin V₁.N → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Fin V.N → ℚ_[ℓ],
      ∀ x ∈ Y.geom, g (V₁.cls x) = (∑ a, (ρ (s a)).val) *ᵥ V.cls x := by
  obtain ⟨r, hr⟩ : ∃ r : Y₁.geom →* A, ∀ x, (r x : Q) = π x :=
    ⟨(π.comp Y₁.geom.subtype).codRestrict A fun x => hA x x.2, fun _ => rfl⟩
  have mem (a : A) (x : Y₁.geom) : s a * x * (s (a * r x))⁻¹ ∈ Y.geom :=
    ⟨(hπ _).1 (by simp [hs, hr]), (mul_mem (mul_mem (hs _).1 x.2) (inv_mem (hs _).1)).2⟩
  obtain ⟨T, hT⟩ : ∃ T : Y₁.geom →* Multiplicative (Fin V.N → ℚ_[ℓ]),
      ∀ x : Y₁.geom, x.1 ∈ Y.geom → (T x).toAdd = (∑ a, (ρ (s a)).val) *ᵥ V.cls x := by
    refine ⟨.mk' (fun x => .ofAdd (∑ a, V.cls (s a * x * (s (a * r x))⁻¹))) fun x y => ?_,
      fun x hx => ?_⟩
    · rw [← ofAdd_add, ← Equiv.sum_comp (Equiv.mulRight (r x))
        fun a => V.cls (s a * y * (s (a * r y))⁻¹), ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
      rw [← V.cls_mul (mem a x) (mem _ y)]
      simp [mul_assoc]
    · have : r x = 1 := Subtype.ext ((hr x).trans ((hπ _).2 hx.1))
      simp [this, hρ _ _ hx, sum_mulVec]
  obtain ⟨n, h₀, hn⟩ : ∃ n ≠ 0, ∀ x ∈ Y₁.geom, x ^ n ∈ Y.geom :=
    ⟨Fintype.card A, Fintype.card_ne_zero, fun x hx => ⟨(hπ _).1 (by
      rw [map_pow, ← hr ⟨x, hx⟩, ← A.coe_pow, pow_card_eq_one, A.coe_one]), (pow_mem hx _).2⟩⟩
  generalize ∑ a, (ρ (s a)).val = M at hT ⊢
  have hf (x) (hx : x ∈ Y₁.geom) : (n : ℚ_[ℓ])⁻¹ • M *ᵥ V.cls (x ^ n) = (T ⟨x, hx⟩).toAdd := by
    have := hT (⟨x, hx⟩ ^ n) (hn x hx)
    rw [map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], Subgroup.coe_pow] at this
    exact (inv_smul_eq_iff₀ (by simpa)).2 this.symm
  have hM : Continuous fun v => (n : ℚ_[ℓ])⁻¹ • M *ᵥ v := by fun_prop
  have hc := hM.comp_continuousOn' (V.continuousOn_cls.comp' (continuousOn_pow n) hn)
  obtain ⟨g, hg⟩ := V₁.exists_linearMap hX _ hc
    (fun x hx y hy => by rw [hf x hx, hf y hy, hf _ (mul_mem hx hy), ← toAdd_mul, ← map_mul]; rfl)
    fun x _ ⟨I, hI, hx⟩ => by simp [V.cls_of_cuspidal ⟨I, hI, pow_mem hx n⟩]
  refine ⟨g, fun x hx => ?_⟩
  have hx₁ : x ∈ Y₁.geom := ⟨hY hx.1, hx.2⟩
  rw [← hg x hx₁, hf x hx₁, hT _ hx]

theorem sum_rootTrace {V₁ : Y₁.Layer ℓ} {ρ₁ : X.E →ₜ* GL (Fin V₁.N) ℚ_[ℓ]} (hρ₁ : V₁.ExtendsTo ρ₁)
    (e : X.E) : ∑ a, rootTrace (ρ e).val (ρ (s a)).val =
      Fintype.card A * finrank ℚ_[ℓ] (rootPart (ρ₁ e).val) := by
  obtain ⟨g, hg⟩ := exists_transfer hX hρ hπ hY hA hs V₁
  obtain ⟨q, hq, -, hcls, -⟩ := V₁.exists_surjection V hY
  have hgq (v) : g (q v) = (∑ a, (ρ (s a)).val) *ᵥ v := LinearMap.congr_fun
    (linearMap_ext_cls V (f := g ∘ₗ q) (g := mulVecLin (∑ a, (ρ (s a)).val))
      fun x hx => by rw [LinearMap.comp_apply, hcls x hx, hg x hx]; rfl) v
  have hqρ (e v) : q ((ρ e).val *ᵥ v) = (ρ₁ e).val *ᵥ q v := LinearMap.congr_fun
    (linearMap_ext_cls V (f := q ∘ₗ mulVecLin (ρ e).val) (g := mulVecLin (ρ₁ e).val ∘ₗ q)
      fun x hx => by
        have : e * x * e⁻¹ ∈ Y.geom :=
          ⟨(hπ _).1 (by simp [(hπ x).2 hx.1]), X.proj.normal_ker.conj_mem _ hx.2 _⟩
        simp only [LinearMap.comp_apply, mulVecLin_apply]
        rw [← hρ e x hx, hcls _ this, hcls x hx, hρ₁ e x ⟨hY hx.1, hx.2⟩]) v
  have hq' : ∀ v ∈ rootPart (ρ e).val, q v ∈ rootPart (ρ₁ e).val :=
    fun v => map_mem_rootPart q (hqρ e)
  have hg' : ∀ v ∈ rootPart (ρ₁ e).val, g v ∈ rootPart (ρ e).val := by
    obtain ⟨n, hn, h⟩ := exists_commute_pow hρ.eventually_eq_one
    rw [← rootPart_map_pow ρ e hn, ← rootPart_map_pow ρ₁ e hn]
    refine fun v => map_mem_rootPart g (hq.forall.2 fun w => ?_)
    rw [← hqρ, hgq, hgq, mulVec_mulVec, mulVec_mulVec, map_pow, Units.val_pow_eq_pow_val,
      (Commute.sum_right _ _ _ fun a _ => h e (s a) (hs a).1.2).eq]
  have stable (a) : ∀ v ∈ rootPart (ρ e).val, toLin' (ρ (s a)).val v ∈ rootPart (ρ e).val :=
    mulVec_mem_rootPart_of_mem hρ.eventually_eq_one (hs a).1.2
  have h₁ : ∑ a, (toLin' (ρ (s a)).val).restrict (stable a) = g.restrict hg' ∘ₗ q.restrict hq' := by
    ext v : 2
    simp [hgq, sum_mulVec]
  have h₂ : q.restrict hq' ∘ₗ g.restrict hg' = (Fintype.card A : ℚ_[ℓ]) • LinearMap.id := by
    ext ⟨v, hv⟩ : 2
    obtain ⟨w, rfl⟩ := hq v
    simp [hgq, sum_mulVec, hqρ, hρ₁.eq_one (hs _).1, Nat.cast_smul_eq_nsmul]
  rw [Finset.sum_congr rfl fun a _ => rootTrace_eq (stable a), ← map_sum, h₁,
    LinearMap.trace_comp_comm', h₂, map_smul, LinearMap.trace_id, smul_eq_mul]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Average
