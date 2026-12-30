import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.WildGerm
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.BlowUpChart
namespace ArtinAllFields.EisensteinContinuation₃.FlagBlowupChart
open Matrix IsLocalRing Eis
variable {Λ D U B X : Type} [CommRing Λ] [CommRing D] [CommRing B] [CommRing X] {h : ℕ} {S : Eis Λ U} {𝔶 : Ideal Λ} {ψ : Λ →+* D}
  {s : B →+* B} {y : Fin h → B} {I : Ideal B} {C C' : Matrix (Fin 2) (Fin 2) B} {a₁ : U} [Algebra B X] {G : S.Germ 0 𝔶 ψ (algebraMap B X)}
  [IsNoetherianRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] [IsLocalRing Λ] [IsNoetherianRing X] [IsLocalRing X]
  (W : G.Wild s y I C C' a₁)
local notation "𝔅" => Algebra.adjoin B (Set.range (Germ.γ G))

theorem memAt_iff {R ι : Type} [CommRing R] (𝔳 : Ideal R) [𝔳.IsPrime] (τ : ι → R) (x : R) :
    MemAt 𝔳 (ideal τ) x ↔ algebraMap R (Localization.AtPrime 𝔳) x ∈ ideal (algebraMap R _ ∘ τ) := by
  rw [← map_ideal, IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔳.primeCompl]; rfl

theorem Chart.ratio_at {R : Type} [CommRing R] [Algebra B R] (𝔳 : Ideal R) [𝔳.IsPrime] [IsNoetherianRing (Localization.AtPrime 𝔳)]
    {π : B →+* Λ} {N : Ideal B} {p t b : B} {n : Form π N y p} (c : Chart n ((algebraMap R (Localization.AtPrime 𝔳)).comp (algebraMap B R)) t)
    {x : R} (hx : algebraMap B R b = algebraMap B R t * x) (hb : b ∈ n.𝔢) :
    ∃ l ∉ 𝔳.under B, ∃ m, MemAt 𝔳 (ideal (algebraMap B R ∘ vecCons t y)) (l • x - algebraMap B R m) := by
  obtain ⟨l, m, u, e⟩ := c.ratio (x := algebraMap R _ x) (by simp [hx]) hb
  refine ⟨l, (IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔳 _).1 u, m, ?_⟩
  rwa [memAt_iff, Algebra.smul_def, map_sub, map_mul]

variable (G) in
theorem t_regular : IsLeftRegular G.t := isLeftRegular_of_non_zero_divisor _ fun _ e => frame_cancel G.frame 1 e

variable (G) in
theorem blowup_noeth : IsNoetherianRing 𝔅 := by
  have : (Submodule.span B (Set.range G.γ)).map (LinearMap.mulLeft B G.t) = Submodule.map (Algebra.linearMap B X) (ideal G.u) := by
    simp only [ideal, Ideal.span, Submodule.map_span, ← Set.range_comp]
    congr 2; ext a; exact (lead G a).symm
  obtain ⟨F, hF⟩ := Submodule.fg_of_fg_map_injective (LinearMap.mulLeft B G.t) (t_regular G)
    (this ▸ (IsNoetherian.noetherian (ideal G.u)).map (Algebra.linearMap B X))
  exact isNoetherianRing_of_fg ⟨F, by rw [← Algebra.adjoin_span, hF, Algebra.adjoin_span]⟩

include W

theorem u_eq (a : U) : algebraMap B 𝔅 (G.u a) = algebraMap B 𝔅 (G.u a₁) * ⟨G.γ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ :=
  Subtype.ext ((lead G a).trans congr($(W.t_eq) * _))

theorem pow_dvd {m : ℕ} {b : B} (hb : G.t ^ m ∣ algebraMap B X b) : algebraMap B 𝔅 (G.u a₁) ^ m ∣ algebraMap B 𝔅 b := by
  have := Ideal.mem_map_of_mem (algebraMap B 𝔅) (order W hb)
  rw [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker (I := RingHom.ker (algebraMap B X)) (algebraMap B 𝔅)).2 fun _ h => Subtype.ext h, bot_sup_eq, Ideal.map_pow, map_ideal] at this
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  exact Ideal.pow_right_mono (ideal_le.2 fun a => Ideal.mem_span_singleton.2 ⟨_, u_eq W a⟩) m this

theorem blowup_dvd (x : 𝔅) : algebraMap B 𝔅 (G.u a₁) ∣ x ↔ G.ρ x = 0 := by
  rw [rho_eq_zero]
  refine ⟨fun ⟨z, e⟩ => ⟨z, by rw [e, W.t_eq]; rfl⟩, fun dvd => ?_⟩
  have ex (x) (hx : x ∈ 𝔅) : ∃ (m : ℕ) (b : B), algebraMap B X b = G.t ^ m * x := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact ⟨1, G.u a, by simp [lead]⟩
    | algebraMap b => exact ⟨0, b, by simp⟩
    | add _ _ _ _ h h' =>
      obtain ⟨m, b, e⟩ := h; obtain ⟨m', b', e'⟩ := h'
      exact ⟨m + m', G.u a₁ ^ m' * b + G.u a₁ ^ m * b', by simp [← W.t_eq, e, e']; ring⟩
    | mul _ _ _ _ h h' =>
      obtain ⟨m, b, e⟩ := h; obtain ⟨m', b', e'⟩ := h'
      exact ⟨m + m', b * b', by simp [e, e']; ring⟩
  obtain ⟨m, b, e⟩ := ex x x.2
  obtain ⟨z, hz⟩ := pow_dvd W (m := m + 1) (b := b) (by rw [e, pow_succ]; exact mul_dvd_mul_left _ dvd)
  exact ⟨z, Subtype.ext ((t_regular G).pow m (by simpa [e, ← W.t_eq, pow_succ, mul_assoc] using congrArg Subtype.val hz))⟩

theorem exists_chart (𝔳 : Ideal 𝔅) [𝔳.IsPrime] (mem : ideal (vecCons (G.u a₁) y) ≤ 𝔳.under B) (char : (S.p : B) ∉ 𝔳.under B)
    (A : Type) [CommRing A] [Algebra 𝔅 A] [IsLocalization.AtPrime A 𝔳] [IsLocalRing A] :
    IsNoetherianRing A ∧ ∃ n : Form G.π (RingHom.ker (algebraMap B X)) y S.p, Chart n ((algebraMap 𝔅 A).comp (algebraMap B 𝔅)) (G.u a₁) ∧
    (∀ b ∈ I, s b = b → b ∈ n.𝔢) ∧ ∀ 𝔤 : Ideal B, 𝔤.IsPrime → n.ev ≤ 𝔤 → (S.p : B) ∈ 𝔤 → n.r₁ ∉ 𝔤 → S.Good (𝔤.map G.π) := by
  obtain ⟨n, hU, inv, good⟩ := exists_form W
  have := G.site.dom
  refine ⟨IsLocalization.isNoetherianRing 𝔳.primeCompl A (blowup_noeth G), n, ⟨fun b hb => ?_, ?_, fun b => ?_, inv _ (W.u_mem _) W.t_inv,
    ideal_le.2 fun i => (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔳 _).2 (mem (mem_ideal _ i)),
    (IsLocalization.AtPrime.isUnit_to_map_iff A 𝔳 _).2 char, fun R full hR x => ?_⟩, inv, good⟩
  · rw [RingHom.mem_ker, RingHom.comp_apply, show algebraMap B 𝔅 b = 0 from Subtype.ext hb, map_zero]
  · refine mem_nonZeroDivisors_iff_left.1 (IsLocalization.nonZeroDivisors_le_comap 𝔳.primeCompl A (mem_nonZeroDivisors_iff_left.2 fun x e => ?_))
    exact Subtype.ext (t_regular G (by simpa [W.t_eq] using congrArg Subtype.val e))
  · rw [hU, ← dvd_iff W, ← rho_eq_zero]
    refine ⟨fun h => ?_, fun h => map_dvd (algebraMap 𝔅 A) ((blowup_dvd W _).2 h)⟩
    obtain ⟨σ, hσ, e⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔳.primeCompl A (Ideal.span {algebraMap B 𝔅 (G.u a₁)})
      (algebraMap B 𝔅 b)).1 (by rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton])
    rw [Ideal.mem_span_singleton, blowup_dvd W, Subalgebra.coe_mul, map_mul] at e
    exact (mul_eq_zero.1 e).resolve_left fun h => hσ (𝔳.mem_of_dvd ((blowup_dvd W σ).2 h) (mem (mem_ideal _ 0)))
  · have all (x : 𝔅) : x ∈ R.comap (algebraMap 𝔅 A) := by
      obtain ⟨x, hx⟩ := x
      induction hx using Algebra.adjoin_induction with
      | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hR (G.u a) _ ((congrArg (algebraMap 𝔅 A) (u_eq W a)).trans (map_mul _ _ _))
      | algebraMap b => exact hR (G.u a₁ * b) _ (map_mul _ _ _)
      | add _ _ _ _ h h' => exact (R.comap _).add_mem h h'
      | mul _ _ _ _ h h' => exact (R.comap _).mul_mem h h'
    obtain ⟨a, σ, rfl⟩ := IsLocalization.exists_mk'_eq 𝔳.primeCompl x
    exact full _ _ (IsLocalization.map_units A σ) (all σ) (by rw [IsLocalization.mk'_spec']; exact all a)
end ArtinAllFields.EisensteinContinuation₃.FlagBlowupChart
