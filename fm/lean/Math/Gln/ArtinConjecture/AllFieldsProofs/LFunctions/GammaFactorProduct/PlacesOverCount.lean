import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.RestrictionCountStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.SmoothPartNorm
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.Main
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.RayClassCompactness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology ArtinAllFieldsProofs.Z
open scoped Classical
namespace ArtinAllFieldsLemmas.PlacesOverCount₂
open ArtinAllFieldsLemmas.KatzArtinCriticality (glue glue_apply ext mul_apply one_apply continuous_cls)

variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])

theorem inv_apply (x : ℂ) : inv ι (ι x) = x :=
  ι.injective (Classical.epsilon_spec (p := fun z : ℂ => ι z = ι x) ⟨x, rfl⟩)

theorem root_mem {n : ℕ} [NeZero n] {z : ℂ_[p]} (h : z ^ n = 1) : ∃ x : ℂ, ι x = z := by
  have hζ := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).map_of_injective ι.injective
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h
  exact ⟨_, (map_pow ι _ i).trans hi⟩

theorem ι_inv_char {G : Type} [Group G] [Finite G] (a : G →* ℂ_[p]ˣ) (g : G) :
    ι (inv ι (a g : ℂ_[p])) = a g := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨x, hx⟩ := root_mem ι (n := Nat.card G) (z := (a g : ℂ_[p]))
    (by rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one])
  rw [← hx, inv_apply]

section emb
variable {K : Type} [Field K] [NumberField K] (w : FinitePlaceType K)

def emb : (w.adicCompletion K)ˣ →* (FiniteAdeles₆ K)ˣ where
  toFun u := glue {w} (Pi.mulSingle w u)
  map_one' := ext fun v => by rw [glue_apply, one_apply, Pi.mulSingle_one]; split_ifs <;> rfl
  map_mul' u u' := ext fun v => by
    rw [mul_apply, glue_apply, glue_apply, glue_apply, Pi.mulSingle_mul]
    split_ifs <;> simp

theorem emb_self (u : (w.adicCompletion K)ˣ) : (emb w u).val w = u := by
  show (glue {w} (Pi.mulSingle w u)).val w = _
  simp [glue_apply]

theorem emb_ne (u : (w.adicCompletion K)ˣ) {v : FinitePlaceType K} (h : v ≠ w) : (emb w u).val v = 1 := by
  show (glue {w} (Pi.mulSingle w u)).val v = _
  simp [glue_apply, h]

def atW (S : Set (FinitePlaceType K)) : (w.adicCompletion K)ˣ →* Gal K S := (QuotientGroup.mk' (clKer K S)).comp (emb w)

theorem localClassMap_apply (S : Set (FinitePlaceType K)) (u : (w.adicCompletion K)ˣ) : atW w S u = cls K S (emb w u) := rfl

theorem smoothPartAt_weight_zero (S : Set (FinitePlaceType K)) (α : Gal K S →* ℂ_[p]ˣ) (u : (w.adicCompletion K)ˣ) :
    smoothCharacterAt ι S α (fun _ => 0) w (u : w.adicCompletion K) = inv ι (α (atW w S u) : ℂ_[p]) := by
  rw [ArtinAllFieldsLemmas.SmoothPartLocalNorm.smoothPartAt_eq_inv ι S α _ (emb_self w u) fun v hv => emb_ne w u hv, localClassMap_apply]
  simp [sm]

theorem eventually_localClassMap_mem (S : Set (FinitePlaceType K)) {H : Subgroup (Gal K S)} (hH : IsOpen (H : Set (Gal K S))) :
    ∀ᶠ x in 𝓝 (1 : w.adicCompletion K), ∀ u : (w.adicCompletion K)ˣ, (u : w.adicCompletion K) = x → atW w S u ∈ H := by
  let c : w.adicCompletion K → (w.adicCompletion K)ˣ := fun x => if h : x = 0 then 1 else Units.mk0 x h
  have t : Tendsto (fun x => emb w (c x)) (𝓝 1) (𝓝 (emb w 1)) := by
    refine ArtinAllFieldsLemmas.SmoothPartLocalNorm.tendsto_glue {w} (fun x => Pi.mulSingle w (c x)) (Pi.mulSingle w 1) fun v => ?_
    by_cases e : v = w
    · subst e
      simp only [Pi.mulSingle_eq_same, Units.val_one]
      refine tendsto_id.congr' ((eventually_ne_nhds one_ne_zero).mono fun x hx => ?_)
      simp [c, dif_neg hx]
    · simp only [Pi.mulSingle_eq_of_ne e, Units.val_one]
      exact tendsto_const_nhds
  have h1 : cls K S (emb w 1) ∈ H := by
    rw [map_one]
    exact H.one_mem
  filter_upwards [(((continuous_cls S).tendsto _).comp t).eventually (hH.mem_nhds h1),
    eventually_ne_nhds one_ne_zero] with x hx hx0 u hu
  have e : c x = u := Units.ext (by simp [c, dif_neg hx0, hu])
  rw [← e]
  exact hx

end emb

theorem card_ext {G : Type} [CommGroup G] [Finite G] (p : ℕ) [Fact p.Prime] (D : Subgroup G) (χ : D →* ℂ_[p]ˣ) :
    Nat.card {a : G →* ℂ_[p]ˣ // a.comp D.subtype = χ} = D.index := by
  have : NeZero ((Monoid.exponent G : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨a₀, h₀⟩ := MonoidHom.domRestrict_surjective ℂ_[p] D χ
  rw [MonoidHom.domRestrictHom_apply] at h₀
  rw [Subgroup.index, ← CommGroup.card_domRestrictHom_ker ℂ_[p] D]
  refine Nat.card_congr ((Equiv.mulLeft a₀⁻¹).subtypeEquiv fun a => ?_)
  rw [MonoidHom.mem_ker, Equiv.coe_mulLeft, map_mul, map_inv, inv_mul_eq_one, MonoidHom.domRestrictHom_apply,
    MonoidHom.domRestrictHom_apply, h₀, eq_comm]
  rfl

section places
variable {K : Type} [Field K] [NumberField K] {K₁ : Type} [Field K₁] [NumberField K₁] [Algebra K K₁]

theorem card_over_mul [IsGalois K K₁] {Q : FinitePlaceType K₁} {w : FinitePlaceType K} (h : Over K K₁ Q w) :
    Nat.card {Q' : FinitePlaceType K₁ // Over K K₁ Q' w} *
      (Q.asIdeal.ramificationIdx (𝓞 K) * Q.asIdeal.inertiaDeg (𝓞 K)) = Nat.card (K₁ ≃ₐ[K] K₁) := by
  have : Q.asIdeal.LiesOver w.asIdeal := ⟨h.symm⟩
  have := Q.isPrime
  have := w.isPrime
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx w.asIdeal Q.asIdeal (K₁ ≃ₐ[K] K₁),
    ← Ideal.inertiaDegIn_eq_inertiaDeg w.asIdeal Q.asIdeal (K₁ ≃ₐ[K] K₁),
    ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn w.asIdeal (𝓞 K₁) (K₁ ≃ₐ[K] K₁)]
  congr 1
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr ⟨fun Q' => ⟨Q'.1.asIdeal, Q'.1.isPrime, ⟨Q'.2.symm⟩⟩,
    fun P => ⟨⟨P.1, P.2.1, Ideal.ne_bot_of_mem_primesOver w.ne_bot P.2⟩, P.2.2.over.symm⟩,
    fun _ => rfl, fun _ => rfl⟩

end places

end ArtinAllFieldsLemmas.PlacesOverCount₂
