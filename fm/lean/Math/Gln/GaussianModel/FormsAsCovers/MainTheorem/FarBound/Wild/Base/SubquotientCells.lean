import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.BoxCells
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.BoundedAreaLattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.LatticeLayers

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Submodule Words Boxes
open Filter (Tendsto atTop)
open Tiles (cone cone_mono le_of_null gauge_sup_le)
open scoped Filter

variable {K F P κ I : Type} [OpField K] [OpField F] [Consts K F] {Λ Λ₀ : Degrees K F} {u z : F} {w : κ → F}

namespace Words.Lat

theorem layers_of_cells {W : Lat Λ} {J top bot m M ε δ} (h : Cells u z w (length W.V) W.φ J top bot m M ε δ) (hi : length W.V W.hi top = 0) (lo : length W.V bot W.lo = 0)
    (has : ∀ c, Λ.sec c ⊆ J) (keeps : ∀ ⦃Z⦄, W.Between Z → J ≤ transporterSubgroupSender W.φ Z Z) : Nonempty (Layers W u z w m M ε δ) := by
  let Z i := W.hi ⊓ (h.H i ⊔ W.lo)
  have stable i {x} (m : x ∈ J) : (h.H i ⊔ W.lo).map (W.φ x) ≤ h.H i ⊔ W.lo :=
    (Submodule.map_sup ..).trans_le (sup_le_sup (map_le_iff_le_comap.2 (h.stable i m)) (map_le_iff_le_comap.2 (keeps W.between_lo m)))
  have between i : W.Between (Z i) := ⟨le_inf W.le le_sup_right, inf_le_left, fun m v k => ⟨W.between_hi.stable m v k.1, stable i (has _ m) (mem_map_of_mem k.2)⟩⟩
  have null (X Y) : length W.V X (Y ⊔ W.lo) ≤ length W.V X (Y ⊔ bot) := by grw [Gauge.triangle _ X (Y ⊔ bot), Gauge.sup_sup, lo]; simp
  have cut {X} (l : X ≤ W.hi) (Y) : length W.V X (W.hi ⊓ Y) = length W.V X Y := by rw [← Gauge.self_inf, ← inf_assoc, inf_of_le_left l, Gauge.self_inf]
  have kill {i x} (m : x ∈ J ⊓ transporterSubgroupSender W.φ (h.H (i + 1)) (h.H i ⊔ bot)) : length W.V ((Z (i + 1)).map (W.φ x)) (Z i) = 0 := bot_unique <| by
    rw [cut ((map_le_iff_le_comap.2 (keeps (between _) m.1)).trans inf_le_left)]
    exact (Gauge.mono_left _ ((map_mono inf_le_right).trans (Submodule.map_sup ..).le)).trans ((gauge_sup_le (le_sup_of_le_right (map_le_iff_le_comap.2 (keeps W.between_lo m.1)))).trans
      ((null ..).trans (Gauge.eq_zero _ (map_le_iff_le_comap.2 m.2)).le))
  have cones {x} (m : x ∈ J) (i) : cone (length W.V) (W.φ x) (Z (i + 1)) (Z i) ≤ cone (length W.V) (W.φ x) (h.H (i + 1)) (h.H i ⊔ bot) := by
    have own : (Z (i + 1)).map (W.φ x) ≤ Z (i + 1) := map_le_iff_le_comap.2 (keeps (between (i + 1)) m)
    refine le_trans (b := cone (length W.V) (W.φ x) (Z (i + 1)) (h.H i ⊔ W.lo)) ?_ ((cone_mono _ inf_le_right (stable _ m) own (stable _ m) ?_).trans ?_)
    · exact le_trans (Gauge.anti_right _ (by rw [inf_comm, sup_inf_assoc_of_le _ (own.trans inf_le_left), inf_comm _ W.hi])) (cut inf_le_left _).le
    · exact ne_top_of_le_ne_top (h.finite (i + 1)) ((gauge_sup_le le_sup_right).trans ((null ..).trans (Gauge.anti_right _ le_sup_right)))
    simp only [cone, ← sup_assoc]
    exact (gauge_sup_le le_sup_right).trans ((null ..).trans (Gauge.anti_right _ (by gcongr; exact le_sup_left)))
  refine ⟨h.k, ⟨Z, fun _ _ l => inf_le_inf_left _ (sup_le_sup_right (h.H.mono l) _)⟩, between, ?_, (cut le_rfl _).trans_le ((null ..).trans ((le_of_null hi).trans h.fills)),
    fun i l => kill (h.rel i l).1, fun i l H mem le => ?_, (Finset.sum_le_sum fun i _ => cones h.mem.1 i).trans h.deep, (Finset.sum_le_sum fun i _ => cones h.mem.2 i).trans h.long⟩
  · change _ ⊓ _ = _; rw [h.zero, bot_sup_eq]; exact inf_of_le_right W.le
  refine (Gauge.le_closure_iff _).1 (map_le_iff_le_comap.2 ((show _ ≤ transporterSubgroupSender W.φ H ((length W.V).closure (Z i ⊔ ⨆ j, H.map (W.φ (w j ^ h.k)))) from
    sup_le (iSup_le fun j => ?_) fun x m v k => ?_) (h.rel i l).2))
  · rintro _ ⟨c, m, rfl⟩ v k
    exact Gauge.le_closure _ _ (mem_sup_right (mem_iSup_of_mem j ⟨_, keeps mem m v k, (LinearMap.congr_fun (map_mul W.φ ..) v).symm⟩))
  exact Gauge.closure_mono _ le_sup_left ((Gauge.le_closure_iff _).2 (kill m) (mem_map_of_mem (le k)))

end Words.Lat

namespace Boxes
variable {S : Surface K F P} {r : ℕ} {D₀ : S.Excess} {f V Z : P → ℝ} {area : ℝ} {X : Cross S f} {C : Chart S}

variable (X r D₀ area Λ) in
def Cross.squared : Filter (Lat Λ) := ⨅ n : ℕ, 𝓟 {W | ∃ (B : Rows S r D₀ (space W.V W.φ)) (G : _) (a : ℕ), n ≤ a ∧ a * (a * B.u) ≤ area ∧ G ∈ X.flat ∧
  length W.V W.hi (X.top (Cross.sheet B) G) = 0 ∧ length W.V (X.bot (Cross.sheet B) a a G) W.lo = 0}

theorem Cross.tendsto_squared {l : Filter I} {W : I → Lat X.degrees} (h : ∀ n, ∀ᶠ i in l, ∃ (B : Rows S r D₀ _) (G : _) (b m : ℕ), n ≤ m ∧ m * (m * B.u) ≤ area ∧ X.Inside G b m (W i) B) :
    Tendsto W l (X.squared _ r D₀ area) := Filter.tendsto_iInf.2 fun n => Filter.tendsto_principal.2 <| (h n).mono fun _ ⟨B, G, _, m, l, size, k⟩ =>
  ⟨B, G, m, l, size, k.flat, k.hi, Gauge.zero_trans _ (Gauge.eq_zero _ (sup_le_sup_right (X.hi_mono B.bundle (sub_le_sub_left (nsmul_le_nsmul_left X.U_nonneg k.le) G)) _)) k.lo⟩

theorem Cross.tendsto_restrict {t} (le : ∀ c, Λ₀.sec c ⊆ Λ.sec ((t + 1) * c)) : Tendsto (Lat.restrict · le) (X.squared Λ r D₀ area) (X.squared Λ₀ r D₀ area) :=
  Filter.tendsto_iInf_iInf fun _ => Filter.tendsto_principal_principal.2 fun W ⟨B, G, a, l, size, flat, hi, lo⟩ =>
    ⟨B, G, a, l, size, flat, Gauge.zero_trans _ (Gauge.eq_zero _ (iSup_le fun _ => W.row_le _)) hi, lo⟩

theorem Chart.exists_restrict {C' : Chart S} : C.A ∈ C'.holo → ∃ t, ∀ c, C.degrees.sec c ⊆ C'.degrees.sec ((t + 1) * c) :=
  .imp fun _ l c => S.mono ((nsmul_le_nsmul_right l c).trans (C'.more c))

theorem Chart.Certifies.isLayered (h : C.Certifies V Z u z w) (on : X.Upon C)
    (nil : ∀ D ∈ ({V, Z} : Set _), ∃ c : ℕ, ∀ p, 0 < X.U p → 0 < X.z p → min (X.U p) (X.z p) + c * D p ≤ 0) {l : Filter I} {W : I → Lat C.degrees}
    (lim : Tendsto W l (X.squared _ r D₀ area)) : Lat.IsLayered l W u z w := fun ε p =>
  (h.exists_cells r D₀ on nil (lt_max_of_lt_right (b := area) one_pos) ε p).imp fun m k δ q => (k δ q).imp fun M cells => by
    obtain ⟨n, cells⟩ := Filter.eventually_atTop.1 cells
    refine (Filter.tendsto_principal.1 (Filter.tendsto_iInf.1 lim n)).mono fun i ⟨B, G, a, late, size, flat, hi, lo⟩ => ?_
    exact Lat.layers_of_cells (cells a late B.bundle G flat (le_max_of_le_left size)).some hi lo
      (fun c _ m => Chart.mem_sections (nsmul_mem C.mem c) m (nsmul_mem C.poles_holo c)) fun _ k => iSup₂_le fun E ⟨_, t, l⟩ _ m => k.stable (c := t) (S.mono ((sub_zero E).ge.trans l) m)

end Boxes
end FormsAsCovers.Summit.Far
