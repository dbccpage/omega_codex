import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.MeanPiece

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Tiles
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

attribute [local irreducible] length

variable {K F G N : Type} [OpField K] [OpField F] [Consts K F] {Λ : Degrees K F} {A 𝔠 : Subring F} {x : G → F} {W : Word G} {H : Lat Λ} {η e : ℝ}

theorem IsTightWithSymbols.length_le (h : IsTightWithSymbols A H η x) {Y Z} (y : H.Between Y) (z : H.Between Z) : length H.V Y Z ≤ length H.V (H.span A Y) (H.span A Z) + 2 * .ofReal η := by
  grw [(length H.V).triangle Y (Y ⊓ (Z ⊔ H.span A H.lo)) Z, Gauge.self_inf, (length H.V).triangle Y (H.span A Z), h.coker z, two_mul, ← add_assoc]
  refine add_le_add (add_le_add (Gauge.mono_left _ le_word) le_rfl) (((length H.V).mono_left (inf_le_inf_right _ y.hi)).trans ?_)
  rw [inf_comm, sup_inf_assoc_of_le _ z.hi, sup_comm, Gauge.sup_self, inf_comm]; exact (Gauge.anti_right _ z.lo).trans h.ker

theorem length_word_le (h : H.Tight A η) {Y Z} (y : H.Between Y) (z : H.Between Z) : length H.V (H.span A Y) (H.span A Z) ≤ .ofReal η + length H.V Y Z :=
  (Gauge.triangle ..).trans (add_le_add (h.coker y) ((gauge_sup_le (span_mono z.lo)).trans (Gauge.anti_right _ le_word)))

theorem length_le_sup {Y Z} (y : H.Between Y) (z : H.Between Z) (L) : length H.V Y Z ≤ length H.V Y (Z ⊔ L) + length H.V (H.hi ⊓ L) H.lo := by
  grw [(length H.V).triangle Y (Y ⊓ (Z ⊔ L)) Z, Gauge.self_inf, (length H.V).mono_left (inf_le_inf_right (Z ⊔ L) y.hi), inf_comm, sup_inf_assoc_of_le _ z.hi,
    sup_comm Z (L ⊓ _), Gauge.sup_self, inf_comm L, (length H.V).anti_right z.lo]

variable [AddCommGroup N] [Module H.V.R N] {ψ : F →+* Module.End H.V.R N} (P : LatOn Λ ψ) (θ : H.N →ₗ[H.V.R] N) {Y Z : Submodule H.V.R N}

variable (A η) in
structure Embeds : Prop where
  comm (a v) : θ (H.φ a v) = ψ a (θ v)
  inj : Disjoint (times H.φ A H.hi) θ.ker
  hi : length H.V P.lat.hi (H.hi.map θ) = 0
  lo : length H.V (P.lat.hi ⊓ H.lo.map θ) P.lo ≤ .ofReal η

def back (Z : Submodule H.V.R N) : Submodule H.V.R H.N := H.hi ⊓ ((length H.V).closure Z).comap θ

variable {P θ}

theorem back_mono (l : Z ≤ Y) : back θ Z ≤ back θ Y := inf_le_inf_left _ (Submodule.comap_mono (Gauge.closure_mono _ l))

namespace Embeds

variable (h : Embeds A η P θ) (y : P.lat.Between Y) (z : P.lat.Between Z)
include h z

theorem stable {c a} (m : a ∈ Λ.sec c) : a ∈ subspaceStabilizer₂ H.φ (back θ Z) := fun v k =>
  ⟨H.between_hi.stable m v k.1, (congrArg (· ∈ (length H.V).closure Z) (h.comm a v)).mpr (closure_le_comap (Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 (z.stable m))) k.2)⟩

theorem between : H.Between (back θ Z ⊔ H.lo) := ⟨le_sup_right, sup_le inf_le_left H.le, fun m _ k => by
  obtain ⟨_, p, _, q, rfl⟩ := Submodule.mem_sup.1 k; rw [map_add]; exact Submodule.add_mem_sup (h.stable z m _ p) (H.stable m _ q)⟩

omit h z in
theorem mono (_ : Embeds A η P θ) (l : Z ≤ Y) : back θ Z ⊔ H.lo ≤ back θ Y ⊔ H.lo := sup_le_sup_right (back_mono l) _

theorem null : length H.V ((length H.V).closure Z) ((back θ Z).map θ) = 0 := by
  rw [back, ← Submodule.map_inf_eq_map_inf_comap, inf_comm, Gauge.self_inf, Gauge.closure_left]; exact bot_unique ((Gauge.mono_left _ z.hi).trans h.hi.le)

theorem word_eq : word (length H.V) ψ A ((back θ Z).map θ) = P.lat.span A Z :=
  (P.lat.span_eq_of_null (Submodule.map_le_iff_le_comap.2 inf_le_right) (h.null z) A).symm.trans (P.lat.span_eq_of_null (Gauge.le_closure ..) (by simp) A)

include y

theorem sub_mem (snug : IsTightWithSymbols A H η x) (tight : P.lat.Tight A η) (letters : AreLetters A 𝔠 x) (ring : ∀ a ∈ 𝔠, ∃ c, a ∈ Λ.sec c) (fits : W.Fits x) (le : Z ≤ Y) :
    W.piece A P.lat x Y Z - W.piece A H x (back θ Y ⊔ H.lo) (back θ Z ⊔ H.lo) ∈ Set.Icc 0 (W.cost * (4 * η)) := by
  have keeps {Z} (z : P.lat.Between Z) : 𝔠 ≤ subspaceStabilizer₂ H.φ (back θ Z) := fun a m => (ring a m).elim fun _ => h.stable z
  have keeps' {Z} (z : P.lat.Between Z) : 𝔠 ≤ subspaceStabilizer₂ ψ ((back θ Z).map θ) := by rintro a m _ ⟨v, k, rfl⟩; exact ⟨_, keeps z m v k, h.comm ..⟩
  have kept {Z} (z : P.lat.Between Z) := letters.kept_word (times_le.2 fun _ m => keeps z m)
  have map (Z) : times ψ A (Submodule.map θ Z) = (times H.φ A Z).map θ := by
    simp only [times, Submodule.map_iSup, ← Submodule.map_comp, show ∀ a, θ ∘ₗ H.φ a = ψ a ∘ₗ θ from fun a => LinearMap.ext (h.comm a)]
  have sub (Z) : times H.φ A (back θ Z) ≤ times H.φ A H.hi := times_le.2 fun _ m _ k => mem_times m k.1
  have inj : times H.φ A (back θ Y) ⊓ (times ψ A ((back θ Z).map θ)).comap θ ≤ times H.φ A (back θ Z) := by
    rw [map]; rintro v ⟨m, u, k, e⟩; rwa [← LinearMap.injOn_of_disjoint_ker subset_rfl h.inj (sub _ k) (sub _ m) e]
  have fin : length H.V (P.lat.span A Y) (P.lat.span A Z) ≠ ∞ := ne_top_of_le_ne_top (pair_ne (P.lat.pair snug.tame)) (Gauge.mono _ (span_mono y.hi) (span_mono z.lo))
  have len : length H.V (H.span A (back θ Y)) (H.span A (back θ Z)) ≤ length H.V (P.lat.span A Y) (P.lat.span A Z) := by
    rw [← h.word_eq y, ← h.word_eq z]; simp only [Lat.span, word, Gauge.closure_left, Gauge.closure_right]
    rw [map (back θ Y), Gauge.map_left]; exact ((length H.V).anti_right inj).trans_eq (Gauge.self_inf ..)
  have eq := letters.eq_of_onto fits θ h.comm (le_inf (keeps y) (keeps z)) (le_inf (keeps' y) (keeps' z)) (Submodule.le_comap_map ..) (Submodule.le_comap_map ..)
    (Submodule.map_mono (back_mono le)) le_sup_left (by rwa [h.word_eq y, h.word_eq z]) inj
  rw [h.word_eq y, h.word_eq z] at eq; rw [show W.piece A P.lat x Y Z = _ from eq.symm]
  have a := h.between y; have b := h.between z; replace fin := ne_top_of_le_ne_top fin len
  have onto : length H.V (H.span A (back θ Y ⊔ H.lo)) (H.span A (back θ Y) ⊔ H.span A (back θ Z ⊔ H.lo)) = 0 := (Gauge.closure_left ..).trans
    (Gauge.eq_zero _ (times_sup.trans_le (sup_le_sup (Gauge.le_closure ..) ((Gauge.le_closure (length H.V) _).trans (span_mono le_sup_right)))))
  have low := (fits.map H.φ).le_of_le (kept y) (kept z) fin (snug.kept a) (snug.kept b) (span_mono le_sup_left) (span_mono le_sup_left) (span_mono (sup_le_sup_right (back_mono le) _))
  refine ⟨sub_nonneg.2 (low.trans_eq (add_eq_left.2 (mul_eq_zero_of_right _ (congrArg ENNReal.toReal onto)))), sub_le_iff_le_add'.2 (((fits.map H.φ).le_of_onto (kept y) (kept z) fin
    (snug.kept a) (snug.kept b) (span_mono le_sup_left) (span_mono le_sup_left) onto).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 ?_) W.cost_gauge_bound_nonneg)))⟩
  have plain : length H.V Y (Z ⊔ H.lo.map θ) ≤ length H.V (back θ Y ⊔ H.lo) (back θ Z ⊔ H.lo) := by
    rw [← Gauge.closure_left, ← Gauge.closure_right]
    exact (le_of_null (h.null y)).trans (le_trans ((length H.V).mono (Submodule.map_mono le_sup_left) ((Submodule.map_sup ..).trans_le (sup_le
      ((Submodule.map_le_iff_le_comap.2 inf_le_right).trans (Gauge.closure_mono _ le_sup_left)) (le_sup_right.trans (Gauge.le_closure ..))))) ((length H.V).map_le θ ..))
  refine (ENNReal.toReal_le_add (c := 4 * .ofReal η) (len.trans ?_) (snug.fin' a b) (by finiteness)).trans_eq (by simp [snug.nonneg, Gauge.real])
  refine (length_word_le tight y z).trans ((add_le_add le_rfl ((length_le_sup y z (H.lo.map θ)).trans (add_le_add (plain.trans (snug.length_le a b)) h.lo))).trans_eq (by ring))

end Embeds

end FormsAsCovers.Summit.Far.Cone
