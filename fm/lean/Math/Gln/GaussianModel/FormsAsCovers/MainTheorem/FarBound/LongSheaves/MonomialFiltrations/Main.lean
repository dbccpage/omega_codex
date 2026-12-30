import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.GeneralConstruction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.LengthContinuity

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Supply

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Diagonal
open Submodule (map_le_iff_le_comap)
open Second (native cover cover_mono cover_keeps full_cover)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open Wide (acting IsLadder)
open scoped NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {K F P J Q E : Type} [Divisors Q] {r : ℕ} [NeZero r] {X : Summit.Model Q r} {𝓑 : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)}
  {F₀ : Subring X.F} {κ : Diagonal.Kernel 𝓑 wide β F₀} {t ρ : ℝ} (f : Subquotient₃.ScaledKernel κ t) {a₀ a₁ b b₀ b₁ w C D D₀ D₁ G H U Z : Q → ℝ}

theorem closure_keeps {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (G : Gauge R) {U W : Submodule R V} {u : Module.End R V} (h : U ≤ W.comap u) :
    G.closure U ≤ (G.closure W).comap u := (G.closure_mono h).trans_eq (G.closure_comap ..)

def longRow {A : MatrixSequenceModule X} (Y Z : A.Sub) (D Θ G G' : Q → ℝ) : (native f A).Sub := (ParametrisedFamilies.gauge (native f A).R).closure (cover f A (t • G + D) Y ⊔ cover f A (t • (G' + Θ) + D) Z)

variable {f} {N : Native X} {M : N.Limit} [Boxes.Faithful M] {Γ : (Q → ℝ) → N.Sub}

variable (t a₀ a₁ b₀ b₁ w C D₀ D₁ G) in
structure CompatibleDegreeBounds (𝓑 : Diagonal.Base X) : Prop where
  convex : IsConvex w ∧ IsConvex D₀ ∧ IsConvex a₀ ∧ IsConvex b₀ ∧ IsConvex D₁ ∧ IsConvex a₁ ∧ IsConvex b₁
  large : IsLarge w ∧ IsBroad a₁
  mem : C ∈ 𝓑.cone ∧ G ∈ 𝓑.cone
  margin : w ≤ b₁ ∧ D₀ + (2 + 2 * t) • w ≤ D₁
  le : a₀ + (b₀ + w + C) ≤ a₁ + G

theorem CompatibleDegreeBounds.inside (p : CompatibleDegreeBounds t a₀ a₁ b₀ b₁ w C D₀ D₁ G 𝓑) (k : KernelExchangeHypotheses f) (free : Boxes.IsFree N Γ ρ) : ∃ T ⊆ centralSections X G, T.Finite ∧ ∀ s ∈ centralSections X (C + w),
    𝔤 ((cover f M.host D₀ (M.hull (Γ a₀) b₀)).map (acting _ s)) (multiples T (cover f M.host D₁ (M.hull (Γ a₁) b₁))) = 0 := by
  obtain ⟨⟨cw, cD, ca, cb, -, c₁, -⟩, t0⟩ := And.intro p.convex k.pos
  have first := isConvex_add₂ cD (isConvex_smul cw t)
  have there := (k.trade (hasHulls M free ca le_rfl) ⟨cw, first, cb⟩ p.large.1 p.mem.1).1
  have across := cover_null f (A := M.host) (D := D₀ + t • w + w) (hull_free M (b' := 0 + G) free
    ⟨ca, isConvex_add₂ (isConvex_add₂ cb cw) (𝓑.convex p.mem.1), c₁, isConvex_congr (𝓑.convex p.mem.2)⟩ p.large.2 (by simpa only [zero_add] using p.le))
  have back := (k.trade (hasHulls M free c₁ le_rfl) ⟨cw, isConvex_add₂ first cw, Wild.Base.convex_zero⟩ p.large.1 p.mem.2).2
  obtain ⟨s, sub, le⟩ := (Second.spanned_cover f (A := M.host) (M.hull (Γ a₁) b₁) t0.le).exists_generators (isConvex_smul (isConvex_add₂ (isConvex_add₂ first cw) cw) t⁻¹) (𝓑.convex p.mem.2) (k.nonneg p.mem.2) p.large.1
  obtain ⟨T, some, few, eq⟩ := s.finite_toSet.exists_subset_finite_image_eq (f := X.self.fn) (s := centralSections X G) fun _ m => let ⟨z, a, e⟩ := sub m; ⟨z, ⟨z.2, a⟩, e⟩
  simp only [smul_add t (t⁻¹ • _ : Q → ℝ), smul_inv_smul₀ t0.ne'] at le
  refine ⟨T, some, few, fun s m => null_mono (Gauge.zero_trans _ there (Gauge.zero_trans _ across back)) (map_le_iff_le_comap.2 (cover_keeps f (PartialClassEmbedding.fn_mem m.2) (le_of_eq (by module))))
    ((cover_mono f (A := M.host) (add_comm ..).le (LatticeTranslates.spanned_mono ((zero_add w).trans_le p.margin.1))).trans (le.trans (Finset.sup_le fun _ m => ?_)))⟩
  obtain ⟨z, i, rfl⟩ := eq.ge m
  exact le_iSup₂_of_le z i (Submodule.map_mono (cover_mono f (le_of_eq_of_le (by module) p.margin.2) le_rfl))

variable [OpField K] [OpField F] [Consts K F] {S : Boxes.Surface K F P} {π : Boxes.Link S X} {𝓔 : S.Excess} {lv : J → ℝ≥0} {A R v : P → ℝ} {c m g k k₁ : ℕ} {ℓ : ℝ≥0}
  {L : (native f M.host).Limit} {B : J → Boxes.Rows S r 𝓔 (Boxes.space ⟨L.R⟩ (L.w.comp π.j))} [AddCommGroup E] {μ : Torus E X} {φ : E}

set_option maxHeartbeats 800000 in
theorem exists_stock (exchange_hypotheses : KernelExchangeHypotheses f) (free : Boxes.IsFree N Γ ρ) (bounds : Long.Bounds S A R v) (rung : MonomialFiltrationStep π A R g k₁) 
    (base : π.pull A ∈ 𝓑.cone ∧ Z ∈ 𝓑.cone ∧ rung.z + rung.R₀⁺ ∈ 𝓑.cone)
    (same : Double.Agrees M f (Double.monomial μ φ)) (deep : π.pull (k₁ • R) + μ.ord φ ∈ 𝓑.cone)
    (pays : CompatibleDegreeBounds t a₀ a₁ b₀ b₁ w (r • π.pull v⁺ + rung.room + c • Z) D₀ D₁ (π.pull (k • A)) 𝓑)
    (rows : ∀ j D, (B j).row D = L.hull (cover f M.host D₁ (M.hull (Γ a₁) b₁)) (b + (lv j : ℝ) • U + π.pull D)) (levels : ∀ j, lv j ≤ ℓ)
    (pos : 0 < c ∧ 0 ≤ H ∧ 0 ≤ Z) (more : H ≤ U) (cv : IsConvex H ∧ IsConvex Z ∧ IsConvex U ∧ IsConvex b) (large : IsLarge b) {N₀ : N.Sub}
    {a₂} (under : IsConvex a₂ ∧ a₀ ≤ a₂ ∧ N₀ ≤ Γ a₂)
    {gen : J → ℕ → (native f M.host).Sub} (ladder : ∀ j, IsLadder (acting _) rung.scalars (c ^ 2 * (m + m)) (gen j) (fun _ => cover f M.host D₁ (M.hull N₀ b₀)) ∧
      gen j (c ^ 2 * (m + m)) ≤ cover f M.host D₀ (M.hull (Γ a₀) b₀))
    {𝓝 : M.host.Sub} (long : (c ^ 2 * (m + m)) • (rung.z + rung.R₀⁺) + c • Z ≤ G) (old : 𝔤 (M.hull N₀ (b₀ + w + G)) 𝓝 = 0)
    (new : 𝔤 (M.hull (Γ (a₂ ⊔ a₁)) (b₀ ⊔ b₁ + w + ((c ^ 2 * (m + m) * rung.long) • π.pull A + c • Z + π.pull (k₁ • R)))) 𝓝 = 0) :
    ∃ x : Long.Stock π 𝓔 H Z lv L A R v, Holds x B gen (cover f M.host D₀ (M.hull (Γ a₀) b₀)) ((𝔤).closure (cover f M.host D₁ (M.hull N₀ b₀)))
      ((𝔤).closure (cover f M.host (D₁ + t • (b + (ℓ : ℝ) • U) + w) 𝓝)) (rung.room + w) c m g k k₁ := by
  obtain ⟨⟨cw, -, ca, cb, cD, c₁, c₂⟩, t0⟩ := And.intro pays.convex exchange_hypotheses.pos
  have less : D₀ ≤ D₁ := (le_add_of_nonneg_right (smul_nonneg (by positivity) pays.large.1.nonneg)).trans pays.margin.2
  have start {Z Θ} : (𝔤).closure (cover f M.host D₁ (M.hull N₀ b₀)) ≤ longRow f (A := M.host) (M.hull N₀ b₀) Z D₁ Θ 0 0 :=
    Gauge.closure_mono _ (le_sup_of_le_left (cover_mono f (by simp) le_rfl))
  obtain ⟨x, h⟩ := exists_general (W := longRow f (A := M.host) (M.hull N₀ b₀) (M.hull (Γ (a₂ ⊔ a₁)) (b₀ ⊔ b₁)) D₁ (π.pull (k₁ • R))) (k := k) (m := m) (gen := gen)
    (top := cover f M.host D₀ (M.hull (Γ a₀) b₀)) bounds rung rows levels pos more ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2, cw⟩ ⟨large, pays.large.1⟩ ⟨full_cover f, full_cover f⟩
    (fun _ _ => ⟨fun c => closure_keeps _ (Wide.full_join (full_cover f) (full_cover f) c), fun _ _ s m o => map_le_iff_le_comap.2 (closure_keeps _ (sup_le
      ((cover_keeps f (PartialClassEmbedding.fn_mem m.2) (le_of_eq (by module))).trans (Submodule.comap_mono le_sup_left))
      ((cover_keeps f (PartialClassEmbedding.fn_mem o.2) (le_of_eq (by module))).trans (Submodule.comap_mono le_sup_right))))⟩)
    (fun _ _ _ s m o => map_le_iff_le_comap.2 (closure_keeps _ ((sup_le ((cover_mono f (A := M.host) le_rfl
      ((M.hull_mono (under.2.2.trans (free.mono (le_sup_left (b := a₁))))).trans (LatticeTranslates.spanned_mono (le_sup_left (b := b₁))))).trans (cover_keeps f (PartialClassEmbedding.fn_mem m.2) (le_of_eq (by module))))
        (cover_keeps f (PartialClassEmbedding.fn_mem o.2) (le_of_eq (by module)))).trans (Submodule.comap_mono le_sup_right))))
    (fun D s m => map_le_iff_le_comap.2 ((sup_le (cover_mono f (A := M.host) less ((M.hull_mono (free.mono (le_sup_of_le_left under.2.1))).trans (LatticeTranslates.spanned_mono le_sup_left)))
      (cover_mono f (A := M.host) le_rfl ((M.hull_mono (free.mono le_sup_right)).trans (LatticeTranslates.spanned_mono le_sup_right)))).trans
        ((cover_keeps f (PartialClassEmbedding.fn_mem m.2) le_rfl).trans (Submodule.comap_mono (le_sup_right.trans (Gauge.le_closure ..))))))
    ((pays.inside exchange_hypotheses free).imp fun _ => .imp_right <| .imp_right fun h s m => h s (centralSections_mono (le_of_eq (by abel)) m))
    fun j => ⟨⟨(ladder j).1.mono, fun _ _ l m => ((ladder j).1.step l m).trans (sup_le_sup_left ((Gauge.le_closure ..).trans start) _)⟩, (ladder j).2⟩
  refine (fun le => ⟨x, { h with rel := fun i => ⟨(h.rel i).1, start.trans (h.rel i).2.1, fun l => ((h.rel i).2.2 l).trans le⟩, twisted := h.twisted.trans le }⟩)
    ((Gauge.le_closure_iff _).2 ((Gauge.closure_left ..).trans ?_))
  have mem := add_mem (nsmul_mem base.1 (c ^ 2 * (m + m) * rung.long)) (nsmul_mem base.2.1 c); have wide := isConvex_add₂ cD (isConvex_smul (isConvex_add₂ cv.2.2.2 (isConvex_smul cv.2.2.1 ℓ)) t)
  exact nonpos_iff_eq_zero.1 ((Gauge.sup_le_add ..).trans (add_nonpos
    (Gauge.zero_trans _ (null_mono (exchange_hypotheses.trade (hasHulls M free under.1 under.2.2) ⟨cw, wide, cb⟩ pays.large.1 (add_mem (nsmul_mem base.2.2 (c ^ 2 * (m + m))) (nsmul_mem base.2.1 c))).1
      (cover_mono f (add_le_add le_rfl (le_add_of_nonneg_right (smul_nonneg t0.le (add_nonneg large.nonneg (smul_nonneg ℓ.coe_nonneg (pos.2.1.trans more)))))) le_rfl)
      (cover_mono f (A := M.host) le_rfl (LatticeTranslates.spanned_mono (add_le_add le_rfl long)))) (cover_null f (A := M.host) old)).le
    (Gauge.zero_trans _ (null_mono (exchange_hypotheses.trade_twisted (hasHulls M free (Divisors.sup_mem under.1 c₁) le_rfl) ⟨cw, wide, Divisors.sup_mem cb c₂⟩ pays.large.1 same
      (Set.mem_of_eq_of_mem (add_assoc ..) (add_mem mem deep))) (cover_mono f (le_of_eq (by rw [map_nsmul π.pull rung.long]; module)) le_rfl)
        le_rfl) (cover_null f (A := M.host) new)).le))

end FormsAsCovers.Summit.Far.Supply
