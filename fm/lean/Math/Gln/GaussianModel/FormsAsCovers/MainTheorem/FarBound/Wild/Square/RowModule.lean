import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RelativeFreeness

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open QuaternionForms hiding ulim
open Robustness.Bridge (ulim ultralimit_mono ultralimit_add₂ ultralimit_const_mul ultralimit_sum HasRoom spreadOff placed)
open GaussianFoundations.TestsBoundedBy (even spare)
open MulOpposite (op)
open Submodule (span subset_span span_le)
open scoped ENNReal

variable {P P' I β : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Model P d} {X' : Model P' d'}

local notation "𝚽" => UltraPower X'.F tripleUltrafilter
local notation "𝕂" => UltraPower X'.k tripleUltrafilter

namespace Loom

variable {R N A : Type} [Ring R] [AddCommGroup N] [Module R N] [AddCommGroup A] [Module R A] (S : Loom X') (mul : S.U →+ N →ₗ[R] A)

def off (T : Set Site) (U : Submodule R N) (D : P' → ℝ) : Submodule R A :=
  span R {v | ∃ s ∈ X'.self.secs D, Lies Tᶜ s ∧ ∃ u ∈ S.gens, ∃ ξ ∈ U, mul (S.x s • u) ξ = v}

variable {S mul} [Module (UltraPower X'.F tripleUltrafilter) N] [SMulCommClass (UltraPower X'.F tripleUltrafilter) R N]

theorem HasBases.off_le (G : Gauge R) {𝒞 D ε c T} (b : S.HasBases 𝒞 D ε c) (room : HasRoom T) (smul : ∀ (φ : 𝚽) u ξ, mul (op φ • u) ξ = mul u (φ • ξ)) (E : β → 𝒞)
    {U : β → Submodule R N} {Y : Submodule R N} (full : ∀ c : 𝕂, Lies (even.trans even '' T)ᶜ c → ∀ ξ ∈ Y, emb 𝕂 𝚽 c • ξ ∈ Y)
    (le : ∀ a, ∀ φ ∈ within X' S.base (c + E a), Lies (even.trans even '' T)ᶜ φ → ∀ ξ ∈ U a, φ • ξ ∈ Y) :
    G (⨆ a, S.off mul T (U a) (D + E a)) ⊥ ≤ (S.rank 𝒞 D + .ofReal ε) * G Y ⊥ := by
  refine (G.mono_left (iSup_le fun a => span_le.2 ?_)).trans (gauge_biSup_le G (X := fun p : β × S.U => (U p.1).map (mul p.2))
    (L := {p | p.2 ∈ S.pairing.part {s ∈ X'.self.secs (D + E p.1) | Lies Tᶜ s} S.gens}) fun L sub f => ?_)
  · rintro _ ⟨s, m, l, u, i, ξ, j, rfl⟩
    exact Submodule.mem_iSup_of_mem (a, _) (Submodule.mem_iSup_of_mem ⟨s, ⟨m, l⟩, u, i, rfl⟩ ⟨ξ, j, rfl⟩)
  have := f.to_subtype
  have lat (p : L) : p.1.2 ∈ S.lat (D + E p.1.1) := image2_subset_right (fun _ => And.left) (sub p.2)
  obtain ⟨n, u, e, size, basis⟩ := b (E := fun p : L => E p.1.1) (S.lat_subset _ <| lat ·)
  choose x wide eq using basis
  obtain ⟨γ, lies, turn⟩ := S.isPlain.exists_turn_off (L := Prod.snd '' L) (A := {s | Lies Tᶜ s}) room (fun _ => id)
    (forall_mem_image.2 fun _ m => image2_subset_right (fun _ => And.right) (sub m)) (f.image Prod.snd) (Sum.elim (emb 𝕂 𝚽 <| e ·) x.uncurry)
  obtain ⟨τ, right, fix⟩ := turn γ (by simp)
  generalize spare (spare γ) = g at *
  refine (G.mono_left (X' := ⨆ j, (Y.map (Module.toModuleEnd R N (emb 𝕂 𝚽 (g • e j)))).map (mul (τ (u j)))) (iSup₂_le fun v m => ?_)).trans ((G.iSup_le_sum ..).trans
    ((Finset.sum_le_sum fun j _ => le_trans (by simpa only [Submodule.map_bot] using G.map_le (mul (τ (u j))) _ ⊥)
      (((room.image _).corner G (Module.toModuleEnd R N) full).1 (g • e j) ((emb 𝕂 𝚽).lies_iff.1 (by simpa using lies (.inl j))))).trans ?_))
  · rintro _ ⟨ξ, i, rfl⟩
    rw [← fix _ ⟨v, m, rfl⟩, show v.2 = _ from eq ⟨v, m⟩, map_sum, map_sum, LinearMap.sum_apply]
    exact Submodule.sum_mem_iSup fun j => ⟨_, ⟨_, le _ _ (S.copy g (wide ⟨v, m⟩ j)) (lies (.inr (⟨v, m⟩, j))) ξ i, rfl⟩, by rw [right, smul]; simp [mul_smul]⟩
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (by simp)]
  exact mul_le_mul_left (le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun j _ => show ‖g • e j‖ = ‖e j‖ by simp)) (size.trans (add_le_add (Rk.mono_left (Submodule.span_mono
    (range_subset_iff.2 fun p => mem_iUnion_of_mem (E p.1.1) (lat p)))) le_rfl))) _

end Loom

variable {π : (P → ℝ) →ₗ[ℝ] P' → ℝ} {h : Half X X' π} {S : I → Loom X'} {R N A : I × ℕ → Type} [∀ q, Ring (R q)] [∀ q, AddCommGroup (N q)] [∀ q, Module (R q) (N q)]
  [∀ q, Module (UltraPower X'.F tripleUltrafilter) (N q)] [∀ q, SMulCommClass (UltraPower X'.F tripleUltrafilter) (R q) (N q)] [∀ q, AddCommGroup (A q)] [∀ q, Module (R q) (A q)]

theorem Half.IsFreeOverOtherHalf.le_rank_mul_ultralimit [Fintype β] {i : I} (w : h.IsFreeOverOtherHalf (S i)) (T : Robustness.Bridge.Limit R) {mul : ∀ n, (S i).U →+ N (i, n) →ₗ[R (i, n)] A (i, n)}
    (smul : ∀ n (φ : 𝚽) u ξ, mul n (op φ • u) ξ = mul n u (φ • ξ)) {D V} (cv : IsConvex D) (E : ℕ → β → h.cone) {U : β → ∀ n, Submodule (R (i, n)) (N (i, n))}
    {Y : ∀ n, Submodule (R (i, n)) (N (i, n))} (fin : ulim late (fun n => T.ℓ (i, n) (Y n) ⊥) ≠ ∞)
    (near : ∀ a, ∀ b ≥ (0 : ℝ), ulim late (fun n => T.ℓ (i, n) (spreadOff (S · |>.pairing) (placed V) (b • π h.B.Z + E n a) (i, n) (U a n)) (Y n)) = 0) :
    ulim late (fun n => T.ℓ (i, n) (⨆ a, (S i).off (mul n) (even '' (even '' (even '' V))) (U a n) (π D + E n a)) ⊥) ≤
      (S i).rank h.cone (π D) * ulim late fun n => T.ℓ (i, n) (Y n) ⊥ := by
  refine ge_of_tendsto (f := fun ε => ((S i).rank h.cone (π D) + ENNReal.ofReal ε) * _) (x := 𝓝[>] 0) (ENNReal.Tendsto.mul_const (tendsto_nhdsWithin_of_tendsto_nhds
    ((continuous_const.add ENNReal.continuous_ofReal).tendsto' 0 _ (by simp))) (.inr fin)) (eventually_nhdsWithin_of_forall fun ε p => ?_)
  obtain ⟨b, z, bases⟩ := w.bases cv p
  let W (n) := ⨆ a, spreadOff (S · |>.pairing) (placed V) (b • π h.B.Z + E n a) (i, n) (U a n)
  have le : ulim late (fun n => T.ℓ (i, n) (W n) ⊥) ≤ ulim late fun n => T.ℓ (i, n) (Y n) ⊥ :=
    (ultralimit_mono (.of_forall fun n => (Gauge.triangle _ _ (Y n) _).trans (add_le_add (Gauge.iSup_le_sum ..) le_rfl))).trans (by simp only [ultralimit_add₂, ultralimit_sum, near _ b z]; simp)
  grw [← le, ← ultralimit_const_mul (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (w.finite cv) (Rk.mono_left (Submodule.span_mono (iUnion_mono fun _ => Loom.lat_subset ..))),
    ENNReal.ofReal_ne_top⟩ : (S i).rank h.cone (π D) + .ofReal ε ≠ ∞)]
  refine ultralimit_mono (.of_forall fun n => Loom.HasBases.off_le _ bases (Robustness.Bridge.hasRoom_even _) (smul n) _ (fun c off => ?_)
    fun a φ m off ξ j => Submodule.mem_iSup_of_mem a (subset_span ⟨φ, m, off, ξ, j, rfl⟩))
  refine iSup_le (a := (W n).comap (DistribSMul.toLinearMap _ _ (emb 𝕂 𝚽 c))) fun a => span_le.2 ?_
  rintro _ ⟨φ, m, l, ξ, j, rfl⟩
  exact Submodule.mem_iSup_of_mem a (subset_span ⟨_, (S i).isPlain.wide c m, (lying 𝚽 _).mul_mem ((OpHom.lies_iff _).2 off) l, ξ, j, mul_smul ..⟩)

end FormsAsCovers.Summit.Far.Halves
