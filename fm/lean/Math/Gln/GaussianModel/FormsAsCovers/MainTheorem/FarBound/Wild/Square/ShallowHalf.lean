import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RelativeRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RowModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Defs

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open QuaternionForms hiding ulim
open Robustness.Bridge (ulim ultralimit_mono ultralimit_add₂ ultralimit_sum Widths LevelIndexing HasSlopes Lifted fractions placed)
open FormsAsCovers.Blur.True (Polarised)
open Submodule (span subset_span span_le)
open scoped ENNReal

variable {P P' K I β : Type} [Divisors P] [Divisors P'] [OpField K] {d d' e : ℕ} {X : Model P d} {X' : Model P' d'} {π : (P → ℝ) →ₗ[ℝ] P' → ℝ} (h : Half X X' π)
  {Y : Polarised K Unit e} {Q : ℕ → P → ℝ} {𝓔 : Set (P' → ℝ)} {far : Bool}

local notation "𝚽" => UltraPower X'.F tripleUltrafilter
local notation "𝕂" => UltraPower X'.k tripleUltrafilter

def Bounds {k : Type} [OpField k] [Consts K X'.self.Fn] {S : I → Pairing X'} [∀ i, Consts k (S i).Φ] (F : ∀ i, Lifted K k (S i)) (𝒰 : Ultrafilter (I × ℕ))
    (𝒯 : β → ∀ q : I × ℕ, Set (S q.1).Φ) (deg : β → I × ℕ → P' → ℝ) (r : ℝ) : Prop :=
  ∀ ⦃R N A : I × ℕ → Type⦄ [∀ q, Ring (R q)] [∀ q, AddCommGroup (N q)] [∀ q, Module (R q) (N q)] [∀ q, Module (S q.1).Φ (N q)] [∀ q, SMulCommClass (S q.1).Φ (R q) (N q)]
    [∀ q, AddCommGroup (A q)] [∀ q, Module (R q) (A q)] (T : Robustness.Bridge.Limit R) (τ : ∀ q, Robustness.Bridge.Times (F q.1).whole (R q) (N q) (A q)), T.𝒰 = 𝒰 →
    (∀ q (φ : (S q.1).Φ) ξ, (τ q).y φ ξ = φ • ξ) → ∀ ⦃V⦄ ⦃U : β → ∀ q, Submodule (R q) (N q)⦄ ⦃W : ∀ q, Submodule (R q) (N q)⦄,
    (∀ a, ulim T.𝒰 (fun q => T.ℓ q (span _ {v | ∃ φ ∈ 𝒯 a q, Lies (placed V)ᶜ φ ∧ ∃ ξ ∈ U a q, φ • ξ = v}) (W q)) = 0) → T.len W (fun _ => ⊥) ≠ ∞ →
      T.len (fun q => ⨆ a, Robustness.Bridge.lattice (S := (F · |>.whole)) (F · |>.gens) τ V (U a) (deg a q) q) (fun _ => ⊥) ≤ .ofReal r * T.len W fun _ => ⊥

open GaussianFoundations.Galois in
theorem hasRows {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n} {k : Type} [OpField k]
    [Consts (Robustness.Middle.Legs 𝔠) X'.self.Fn] {S : I → Pairing X'} [∀ i, Consts k (S i).Φ] {F : ∀ i, Lifted (Robustness.Middle.Legs 𝔠) k (S i)} {𝒰} {𝒯 : β → β → ∀ q : I × ℕ, Set (S q.1).Φ}
    {deg : ℚ → β → β → I × ℕ → P' → ℝ} (h : ∀ (t : ℚ) b, Bounds F 𝒰 (𝒯 · b) (deg t · b) (max (t : ℝ) 0 ^ e)) : Robustness.Middle.HasRows (c := 𝔠) e F 𝒰 𝒯 deg :=
  fun _ _ _ _ _ _ _ _ _ _ T τ eq y _ _ k t b fin => (h t b T τ eq y (k · b) fin).trans_eq (by rw [ENNReal.ofReal_one, one_mul, mul_comm (T.len _ _)])

namespace Half

def HasNoSecondFactorDegree (_ : Half X X' π) (A : Set X'.self.Fn) : Prop := ∃ D, IsConvex D ∧ A ⊆ secs X' (π D)

variable {h}

theorem hasSlopes_pairing_of_isFree {S : I → Loom X'} (w : ∀ i, h.IsFreeOverOtherHalf (S i)) (mem : ∀ b ≥ (0 : ℝ), b • π h.B.Z ∈ 𝓔) : HasSlopes 𝕂 (S · |>.pairing) 𝓔 fun _ => h.HasNoSecondFactorDegree :=
  ⟨(hasSlopes w).copy, (hasSlopes w).finite, fun i _ _ _ ⟨D, c, sub⟩ p => let ⟨b, z, k⟩ := (w i).hasBases c p
    ⟨_, (add_zero (b • π h.B.Z)).symm ▸ mem b z, fun L l => k 0 h.cone.zero_mem (π D) (add_zero _).ge L (l.trans (image2_subset_right sub))⟩⟩

namespace AveragingModelData

section
variable [NeZero e] (B : h.AveragingModelData Y Q far)

abbrev owned (k : ℕ) : letI := B.consts; Lifted K 𝕂 (B.nearlyExactPairing k).pairing := letI := B.consts; { B.lifted (B.weaves k) with reach := h.HasNoSecondFactorDegree }

theorem isFree_owned {c : LevelIndexing I} {𝒰 : Ultrafilter I} {k : I → ℕ} (top : Tendsto k 𝒰 atTop) (runs : c.Runs 𝒰) (has : ∀ D, IsPolytope D → 0 ≤ D → h.polytope D ∈ 𝓔)
    (own : ∀ j, ∃ D, IsConvex D ∧ B.Z.W j = π D) : letI := B.consts
    B.Z.IsFree (S := fun i => (B.owned (k i)).whole) (π ∘ Q) B.fn c 𝒰 (fun i => (B.nearlyExactPairing (k i)).gens) (fractions (fun i => (B.nearlyExactPairing (k i)).pairing) 𝓔) 1 :=
  letI := B.consts
  have free := B.isFree top runs has
  ⟨free.1, ⟨free.2.1, fun _ j _ _ a b => let ⟨_, c, e⟩ := own j
    ⟨_, Divisors.add_mem (Divisors.smul_mem a (B.convex j)) (Divisors.smul_mem b c), by simp [e]⟩⟩, free.3, free.4, free.5, free.6⟩

set_option maxHeartbeats 800000 in
theorem bounds [Fintype β] {𝒰 : Ultrafilter (I × ℕ)} {k : I → ℕ} (top : Tendsto k (𝒰.map Prod.fst) atTop) {𝒯 : β → I × ℕ → Set 𝚽} {deg : β → I × ℕ → P' → ℝ} {t : ℝ} (z : 0 ≤ t)
    {D : I → P → ℝ} (cv : ∀ i, IsConvex (D i)) (below : ∀ s > t, ∀ᶠ i in 𝒰.map Prod.fst, ∃ m, h.Below (π (D i)) (s • π (Q m)))
    (split : ∀ (c : I → ℝ) (a), ∀ᶠ q in 𝒰, X'.self.secs (deg a q) ≠ ⊥ →
      ∃ E : h.cone, deg a q ≤ π (D q.1) + E ∧ within X' (B.nearlyExactPairing (k q.1)).base (c q.1 • π h.B.Z + E) ⊆ 𝒯 a q) :
    letI := B.consts; Bounds (B.owned <| k ·) 𝒰 𝒯 deg (t ^ e) := by
  let _ := B.consts
  rintro R N A _ _ _ _ _ _ _ T τ rfl same V U U₀ reached fin
  refine ge_of_tendsto (f := fun ε => (ENNReal.ofReal (t ^ e) + .ofReal ε) * _) (x := 𝓝[>] 0) (ENNReal.Tendsto.mul_const
    (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.add ENNReal.continuous_ofReal).tendsto' 0 _ (by simp))) (.inr fin))
    (eventually_nhdsWithin_of_forall fun ε (p : 0 < ε) => ?_)
  choose c _ bases using fun i => (B.weaves (k i)).bases (cv i) p
  let W (q) := ⨆ a, span (R q) {v | ∃ φ : (B.nearlyExactPairing (k q.1)).pairing.Φ, φ ∈ 𝒯 a q ∧ Lies (placed V)ᶜ φ ∧ ∃ ξ ∈ U a q, φ • ξ = v}
  have len : ulim T.𝒰 (fun q => T.ℓ q (W q) ⊥) ≤ T.len U₀ fun _ => ⊥ :=
    (ultralimit_mono (.of_forall fun q => (Gauge.triangle _ _ (U₀ q) _).trans (add_le_add (Gauge.iSup_le_sum ..) le_rfl))).trans
      (by rw [ultralimit_add₂, ultralimit_sum, Finset.sum_eq_zero fun a _ => reached a, zero_add])
  have rank := add_le_add (B.rank_le top z below) (le_refl (ENNReal.ofReal ε))
  refine (le_of_tendsto_of_tendsto (Robustness.Bridge.tendsto_ultralimit₂ ..) (ENNReal.Tendsto.mul (((Robustness.Bridge.tendsto_ultralimit₂ (T.𝒰.map Prod.fst) _).comp tendsto_map).add_const _)
    (.inr (ne_top_of_le_ne_top fin len)) (Robustness.Bridge.tendsto_ultralimit₂ ..) (.inr (ne_top_of_le_ne_top (by finiteness) rank)))
    ((eventually_all.2 (split c)).mono fun q split => ?_)).trans (mul_le_mul' rank len)
  choose E le sub using fun a : {a // X'.self.secs (deg a q) ≠ ⊥} => split a a.2
  let Y := ⨆ a, Robustness.Bridge.spreadOff (fun i => (B.nearlyExactPairing (k i)).pairing) (placed V) (c q.1 • π h.B.Z + E a) q (U a q)
  refine (Gauge.mono_left _ (iSup_le fun a => span_le.2 ?_)).trans ((Loom.HasBases.off_le (mul := (τ q).mul) (U := fun a : Subtype _ => U a q) (Y := Y) (T.ℓ q) (bases q.1)
    (Robustness.Bridge.hasRoom_even _) (fun φ u ξ => same q φ ξ ▸ (τ q).mul_y φ u ξ) E (fun c off => ?_)
    fun a φ m off ξ j => Submodule.mem_iSup_of_mem a (subset_span ⟨φ, m, off, ξ, j, rfl⟩)).trans (mul_le_mul_right (Gauge.mono_left _
      (show Y ≤ W q from iSup_le fun a => le_iSup_of_le a.1 (Submodule.span_mono fun _ ⟨φ, m, e⟩ => ⟨φ, sub a m, e⟩))) _))
  · rintro _ ⟨s, m, off, u, i, ξ, j, rfl⟩
    by_cases z : X'.self.secs (deg a q) = ⊥
    · simp [show s = 0 from z.le m]
    exact Submodule.mem_iSup_of_mem ⟨a, z⟩ (subset_span ⟨s, Over.IsCleared.sections_le_of_le (le ⟨a, z⟩) m, off, u, i, ξ, j, rfl⟩)
  refine iSup_le (a := Y.comap (DistribSMul.toLinearMap _ _ (emb 𝕂 (B.nearlyExactPairing (k q.1)).pairing.Φ c))) fun a => span_le.2 ?_
  rintro _ ⟨φ, m, l, ξ, j, rfl⟩
  exact Submodule.mem_iSup_of_mem a (subset_span ⟨_, (B.nearlyExactPairing _).isPlain.wide c m, (lying 𝚽 _).mul_mem ((OpHom.lies_iff _).2 off) l, ξ, j, mul_smul ..⟩)

end

end AveragingModelData

end FormsAsCovers.Summit.Far.Halves.Half
