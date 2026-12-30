import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RetractionZeroLocus.DenseH
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.MC Filter Topology IsLocalRing
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {X S T : F.Lev}

section tame
variable {M M' : Type} {Y Q : Set (Place p)} {L : F.Lev}

theorem tame_mul [MulOneClass M] {γ δ : L.LevelClassGroup → M} (a : Tame Y Q γ) (b : Tame Y Q δ) : Tame Y Q (fun c => γ c * δ c) :=
  ⟨fun w hw g hg => by simp [a.triv w hw g hg, b.triv w hw g hg], fun w hw g hg => by simp [a.unr w hw g hg, b.unr w hw g hg]⟩

theorem tame_div [Group M] {γ δ : L.LevelClassGroup → M} (a : Tame Y Q γ) (b : Tame Y Q δ) : Tame Y Q (fun c => γ c / δ c) :=
  ⟨fun w hw g hg => by simp [a.triv w hw g hg, b.triv w hw g hg], fun w hw g hg => by simp [a.unr w hw g hg, b.unr w hw g hg]⟩

theorem tame_comp [One M] [One M'] {γ : L.LevelClassGroup → M} (a : Tame Y Q γ) (f : M → M') (hf : f 1 = 1) : Tame Y Q (fun c => f (γ c)) :=
  ⟨fun w hw g hg => by simp [a.triv w hw g hg, hf], fun w hw g hg => by simp [a.unr w hw g hg, hf]⟩

end tame

variable (𝒯 X S) in
structure IsDiff (τ : T.LevelClassGroup →ₜ* 𝒯.G) : Prop where
  here : ∀ g, τ (T.toCl (B.loc F.K u.emb g)) = 1
  away : Tame (X.set \ (B.place u.emb).prime F.G) ∅ τ
  tame : Tame ∅ (tames S) τ
  d : ∀ c, 𝒯.d (τ c) = 1

def mulDiff (r : TameUnramifiedRetraction 𝒯 X S T) (τ : T.LevelClassGroup →ₜ* 𝒯.G) (h : IsDiff 𝒯 X S τ) : TameUnramifiedRetraction 𝒯 X S T :=
  ⟨{ φ := r.1.φ * τ
     here := fun g => by rw [ContinuousMonoidHom.mul_apply, r.1.here g, h.here g, mul_one]
     away := by
       have := tame_mul r.1.away h.away
       simpa only [← ContinuousMonoidHom.mul_apply] using this },
   by
     refine ⟨?_, fun g => ?_⟩
     · have := tame_mul r.2.1 h.tame
       simpa only [← ContinuousMonoidHom.mul_apply] using this
     · rw [ContinuousMonoidHom.mul_apply, map_mul, r.2.2 g, h.d, mul_one]⟩

theorem mulDiff_φ (r : TameUnramifiedRetraction 𝒯 X S T) (τ : T.LevelClassGroup →ₜ* 𝒯.G) (h : IsDiff 𝒯 X S τ) : (mulDiff r τ h).1.φ = r.1.φ * τ := rfl

theorem div_apply' (φ ψ : T.LevelClassGroup →ₜ* 𝒯.G) (c : T.LevelClassGroup) : (φ / ψ) c = φ c / ψ c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ContinuousMonoidHom.mul_apply]; rfl

theorem isDiff_div (r r' : TameUnramifiedRetraction 𝒯 X S T) : IsDiff 𝒯 X S (r'.1.φ / r.1.φ) where
  here g := by rw [div_apply', r.1.here g, r'.1.here g, div_self']
  away := by
    have := tame_div r'.1.away r.1.away
    simpa only [← div_apply'] using this
  tame := by
    have := tame_div r'.2.1 r.2.1
    simpa only [← div_apply'] using this
  d c := by
    obtain ⟨c, rfl⟩ : ∃ g, T.toCl g = c := Quotient.exists_rep c
    rw [div_apply', map_div, r.2.2 c, r'.2.2 c, div_self']

theorem mulDiff_div (r r' : TameUnramifiedRetraction 𝒯 X S T) : mulDiff r _ (isDiff_div r r') = r' :=
  Subtype.ext (Retr.ext (by rw [mulDiff_φ, mul_div_cancel]))

theorem d_eq_one (e : Multiplicative ℤ_[p] →ₜ* 𝒯.G) (he : 𝒯.d (e (.ofAdd 1)) = 1) (a : Multiplicative ℤ_[p]) : 𝒯.d (e a) = 1 := by
  have nat (k : ℕ) : 𝒯.d (e (.ofAdd (k : ℤ_[p]))) = 1 := by
    rw [show (Multiplicative.ofAdd (k : ℤ_[p])) = Multiplicative.ofAdd 1 ^ k by rw [← ofAdd_nsmul, nsmul_one], map_pow, map_pow, he, one_pow]
  have mem (n : ℕ) : Multiplicative.toAdd (𝒯.d (e a)) ∈ maximalIdeal ℤ_[p] ^ n := by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec n (Multiplicative.toAdd a))
    have : a = Multiplicative.ofAdd ((Multiplicative.toAdd a).appr n : ℤ_[p]) * (Multiplicative.ofAdd b) ^ (p ^ n) := by
      rw [← ofAdd_nsmul, ← ofAdd_add, nsmul_eq_mul, Nat.cast_pow, mul_comm _ b, hb]; simp
    rw [this, map_mul, map_mul, nat, one_mul, map_pow, map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (by simp [PadicInt.maximalIdeal_eq_span_p]) n)
  have z : Multiplicative.toAdd (𝒯.d (e a)) = 0 := by
    have := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal ℤ_[p]) (maximalIdeal.isMaximal _).ne_top
    rw [← Ideal.mem_bot, ← this]
    exact Ideal.mem_iInf.2 mem
  simpa using congrArg Multiplicative.ofAdd z

def tw (e : Multiplicative ℤ_[p] →ₜ* 𝒯.G) (N : ℕ) (ψ : 𝒯.G →ₜ* Multiplicative ℤ_[p]) (σ : T.LevelClassGroup →ₜ* 𝒯.G) : T.LevelClassGroup →ₜ* 𝒯.G :=
  (e.comp (ψ.comp σ)) ^ (p ^ N)

theorem tw_apply (e : Multiplicative ℤ_[p] →ₜ* 𝒯.G) (N : ℕ) (ψ : 𝒯.G →ₜ* Multiplicative ℤ_[p]) (σ : T.LevelClassGroup →ₜ* 𝒯.G) (c : T.LevelClassGroup) :
    tw e N ψ σ c = e (ψ (σ c)) ^ (p ^ N) := by
  rw [tw, ContinuousMonoidHom.pow_apply]; rfl

theorem isDiff_tw {e : Multiplicative ℤ_[p] →ₜ* 𝒯.G} (he : 𝒯.d (e (.ofAdd 1)) = 1) (N : ℕ) (ψ : 𝒯.G →ₜ* Multiplicative ℤ_[p])
    {σ : T.LevelClassGroup →ₜ* 𝒯.G} (hσ : IsDiff 𝒯 X S σ) : IsDiff 𝒯 X S (tw e N ψ σ) where
  here g := by rw [tw_apply, hσ.here g, map_one, map_one, one_pow]
  away := by
    have := tame_comp hσ.away (fun y => e (ψ y) ^ (p ^ N)) (by simp)
    simpa only [← tw_apply] using this
  tame := by
    have := tame_comp hσ.tame (fun y => e (ψ y) ^ (p ^ N)) (by simp)
    simpa only [← tw_apply] using this
  d c := by rw [tw_apply, map_pow, d_eq_one e he, one_pow]

theorem exists_small (e : Multiplicative ℤ_[p] →ₜ* 𝒯.G) {V : Set 𝒯.G} (hV : V ∈ 𝓝 (1 : 𝒯.G)) :
    ∃ N : ℕ, ∀ a : Multiplicative ℤ_[p], e a ^ (p ^ N) ∈ V := by
  have c : Continuous fun a : ℤ_[p] => e (Multiplicative.ofAdd a) := e.continuous.comp continuous_ofAdd
  have : {a : ℤ_[p] | e (.ofAdd a) ∈ V} ∈ 𝓝 (0 : ℤ_[p]) := c.continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 this
  have lt : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one ε0 lt
  refine ⟨N, fun a => ?_⟩
  rw [← map_pow]
  have mem : (p : ℤ_[p]) ^ N * Multiplicative.toAdd a ∈ Metric.ball (0 : ℤ_[p]) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)) hN
  have := hε mem
  simp only [Set.mem_ofPred_eq] at this
  convert this using 2
  rw [← ofAdd_toAdd (a ^ p ^ N), toAdd_pow, nsmul_eq_mul, Nat.cast_pow]

theorem isInducing_val : IsInducing fun r : TameUnramifiedRetraction 𝒯 X S T => (⇑r.1.φ : T.LevelClassGroup → 𝒯.G) :=
  (IsInducing.induced (fun r : Retr 𝒯 X T => (⇑r.φ : T.LevelClassGroup → 𝒯.G))).comp IsInducing.subtypeVal

theorem ball {U : Set (TameUnramifiedRetraction 𝒯 X S T)} (hU : IsOpen U) {r₁ : TameUnramifiedRetraction 𝒯 X S T} (h₁ : r₁ ∈ U) (r₀ : TameUnramifiedRetraction 𝒯 X S T)
    {e : Multiplicative ℤ_[p] →ₜ* 𝒯.G} (he : 𝒯.d (e (.ofAdd 1)) = 1) :
    ∃ N : ℕ, ∀ ψ : 𝒯.G →ₜ* Multiplicative ℤ_[p], mulDiff r₁ _ (isDiff_tw he N ψ (isDiff_div r₀ r₁)) ∈ U := by
  obtain ⟨W, hW, rfl⟩ := isInducing_val.isOpen_iff.1 hU
  have m : Continuous fun f : T.LevelClassGroup → 𝒯.G => (⇑r₁.1.φ) * f := continuous_const.mul continuous_id
  have : (fun f : T.LevelClassGroup → 𝒯.G => (⇑r₁.1.φ) * f) ⁻¹' W ∈ 𝓝 (1 : T.LevelClassGroup → 𝒯.G) :=
    m.continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds h₁)
  rw [nhds_pi, Filter.mem_pi] at this
  obtain ⟨I, hI, t, ht, sub⟩ := this
  have hV : (⋂ i ∈ I, t i) ∈ 𝓝 (1 : 𝒯.G) := (Filter.biInter_mem hI).2 fun i _ => ht i
  obtain ⟨N, hN⟩ := exists_small e hV
  refine ⟨N, fun ψ => ?_⟩
  show (⇑(mulDiff r₁ _ _).1.φ) ∈ W
  rw [mulDiff_φ]
  have : (⇑(tw e N ψ (r₁.1.φ / r₀.1.φ)) : T.LevelClassGroup → 𝒯.G) ∈ (fun f : T.LevelClassGroup → 𝒯.G => (⇑r₁.1.φ) * f) ⁻¹' W :=
    sub fun i hi => by
      rw [tw_apply]
      exact Set.mem_iInter₂.1 (hN _) i hi
  have co : (⇑(r₁.1.φ * tw e N ψ (r₁.1.φ / r₀.1.φ)) : T.LevelClassGroup → 𝒯.G) = ⇑r₁.1.φ * ⇑(tw e N ψ (r₁.1.φ / r₀.1.φ)) :=
    funext (ContinuousMonoidHom.mul_apply _ _)
  rw [co]; exact this

end ArtinAllFieldsProofs.RetractionZeroLocus.DenseH
