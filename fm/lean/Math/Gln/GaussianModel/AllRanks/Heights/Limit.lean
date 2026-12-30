import Gln.GaussianModel.AllRanks.Heights.SupportFunction
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.Foundations.Limit.Main

noncomputable section

namespace GaussianFoundations.ModelUltralimit
open Galois Lin.Sub Maass Grand Filter Topology

variable {𝒰 : Ultrafilter ℕ} {L : ℕ → Lin} [∀ k, World (L k)] {c : ℕ → ℝ} {M : Lin} [World M] (Λ : ModelUltralimit 𝒰 L c M)
  {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {X : ∀ k, (L k).Sub ι} {Y : M.Sub ι} {s δ t : ℝ}

theorem exists_toUProd : ∃ j : SitedFieldEmbedding M (FieldUltraproduct 𝒰 L), ∀ {ι : Type} [Finite ι] {X} {Y : M.Sub ι}, Λ.To X Y ↔ j Y = ulim 𝒰 X := by
  choose Y y using fun {ι : Type} [Finite ι] (X : M.Sub ι) => Λ.exists_to X
  have e {ι : Type} [Finite ι] {Z} {X : M.Sub ι} (t : Λ.To Z X) : ulim 𝒰 (Y X) = ulim 𝒰 Z := ultralimit_eq_iff.2 ((y X).dist_zero t)
  exact ⟨⟨⟨.mk' (fun X => ulim 𝒰 (Y X)) (fun X Z => by simp [e ((y X).inf (y Z))]) (fun f X => by simp [e ((y X).map f)])
    fun f X => by simp [e ((y X).comap f)], fun X => rk_ultralimit_eq (y X).tendsto_rk⟩, fun g X => (e (Λ.to_perm g (y X))).trans (ultralimit_perm ..)⟩,
    ⟨e, fun h => (y _).congr_dist (ultralimit_eq_iff.1 h.symm)⟩⟩

def toUProd : SitedFieldEmbedding M (FieldUltraproduct 𝒰 L) := Λ.exists_toUProd.choose

theorem to_iff : Λ.To X Y ↔ Λ.toUProd Y = ulim 𝒰 X := Λ.exists_toUProd.choose_spec

theorem range_toUProd : Λ.toUProd.range (ulim 𝒰 X) ↔ Tame 𝒰 c X := by
  simp only [SitedFieldEmbedding.range_apply, ← to_iff]; exact ⟨fun ⟨_, h⟩ => h.tame, Λ.exists_lim⟩

include Λ in
theorem hasSwaps (h : ∀ k, (Neutral : Class (L k)).HasSwaps) : (Neutral : Class M).HasSwaps := Λ.hasSwaps_neutral h

variable {Λ}

theorem to_natural₂ (E : ∀ {L : Lin}, L.Sub ι → L.Sub κ → L.Sub μ) (e : ∀ {L L' : Lin} (φ : Hom L L') X Z, φ (E X Z) = E (φ X) (φ Z)) {X' Y'}
    (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun k => E (X k) (X' k)) (E Y Y') := by
  rw [to_iff] at *; rw [(ultralimit_natural₂ 𝒰 X X' E e).2, ← h, ← h', e]

theorem to_relComp {S : ∀ k, (L k).Sub (κ ⊕ μ)} {R : ∀ k, (L k).Sub (ι ⊕ κ)} {S' R'} (h : Λ.To S S') (h' : Λ.To R R') :
    Λ.To (fun k => (S k).relComp (R k)) (S'.relComp R') := to_natural₂ relComp (by simp) h h'

theorem to_relImage {R : ∀ k, (L k).Sub (ι ⊕ κ)} {R'} (h : Λ.To R R') (h' : Λ.To X Y) : Λ.To (fun k => (R k).relImage (X k)) (R'.relImage Y) :=
  to_natural₂ relImage (by simp) h h'

theorem tendsto_tiltHt (h : Λ.To X Y) (p : 0 ≤ t) : Tendsto (fun k => tiltHt (t * c k) (X k) / c k) 𝒰 (𝓝 (tiltHt t Y)) := by
  have q k := mul_nonneg p (Λ.pos k).le
  have div k (a b : ℝ) : (a + t * c k * b) / c k = a / c k + t * b := by field [(Λ.pos k).ne']
  refine tendsto_order.2 ⟨fun d lt => by_contra fun low => ?_, fun d lt => ?_⟩
  · choose B b o e using fun k => exists_tiltHt' (q k) (X k)
    have l : ∀ᶠ k in 𝒰, Bdl (B k) ∧ ht (B k) / c k ≤ d - t * dist (B k) (X k) :=
      (Ultrafilter.eventually_not.2 low).mono fun k h => ⟨b k, by rw [← e, div] at h; linarith⟩
    obtain ⟨A, a⟩ := Λ.exists_lim (.of_ht_le (l.mono fun k h => ⟨h.1, h.2.trans (sub_le_self _ (by positivity))⟩))
    have := a.ht_le_of_tendsto l (((a.tendsto_dist h).const_mul t).const_sub _)
    linarith [tiltHt_le p this.1 Y, this.2]
  obtain ⟨A, b, -, e⟩ := exists_tiltHt' p Y
  obtain ⟨δ, pos, lt⟩ := exists_pos_mul_lt (sub_pos.2 lt) (1 + 2 * t)
  obtain ⟨B, a⟩ := Λ.exists_to A
  filter_upwards [(Λ.ht_le_iff a).1 ⟨b, le_rfl⟩ δ pos, (a.tendsto_dist h).eventually_le_const (lt_add_of_pos_right _ pos)] with k ⟨C, z, u, v⟩ w
  grw [tiltHt_le (q k) z, div, dist_triangle C (B k), u, v, w]
  exacts [by linarith, (Λ.pos k).le]

theorem hasSize_iff (h : Λ.To X Y) : HasSize Y s δ ↔ ∀ ε > 0, ∀ᶠ k in 𝒰, HasSize (X k) ((s + ε) * c k) (δ + ε) := by
  refine ⟨fun ⟨A, b, l, d⟩ ε p => ?_, fun z => .of_forall_pos fun ε p => hasSize_iff_tiltHt.2 fun t q => le_of_tendsto (tendsto_tiltHt h q) ?_⟩
  · obtain ⟨B, a⟩ := Λ.exists_to A
    filter_upwards [(Λ.ht_le_iff a).1 ⟨b, l⟩ _ (half_pos p), (a.tendsto_dist h).eventually_le_const (lt_add_of_pos_right _ (half_pos p))] with k ⟨C, z, u, v⟩ w
    exact ⟨C, z, (div_le_iff₀ (Λ.pos k)).1 (by linarith), by linarith [dist_triangle C (B k) (X k)]⟩
  · exact (z ε p).mono fun k z => (div_le_iff₀ (Λ.pos k)).2 (by linarith [z.tiltHt_le (mul_nonneg q (Λ.pos k).le)])

theorem hasSize_of_eventually (h : Λ.To X Y) (z : ∀ᶠ k in 𝒰, HasSize (X k) (s * c k) δ) : HasSize Y s δ :=
  (hasSize_iff h).2 fun ε p => z.mono fun k z => z.mono (by linarith [mul_pos p (Λ.pos k)]) (by linarith)

variable {a b : ∀ k, Auto (L k)} {a' b' : Auto M}

theorem exists_auto {G} (h : Λ.To (fun k => (a k).1.graph) G) : ∃ a' : Auto M, a'.1.graph = G :=
  Auto.exists_graph ⟨(h.map .fst).unique (by simpa using Λ.to_top), (h.comap .inl).unique (by simpa only [(Auto.graphIso _).kernel] using Λ.to_bot),
    (h.map .snd).unique (by simpa only [(Auto.graphIso _).target] using Λ.to_top), (h.comap .inr).unique (by simpa using Λ.to_bot)⟩

theorem to_mul (h : Λ.To (fun k => (a k).1.graph) a'.1.graph) (h' : Λ.To (fun k => (b k).1.graph) b'.1.graph) :
    Λ.To (fun k => (a k * b k).1.graph) (a' * b').1.graph := by simpa only [Auto.graph_mul] using to_relComp h h'

theorem to_inv (h : Λ.To (fun k => (a k).1.graph) a'.1.graph) : Λ.To (fun k => (a k)⁻¹.1.graph) a'⁻¹.1.graph := by
  simp only [Auto.graph_inv]; exact h.comap _

end GaussianFoundations.ModelUltralimit
