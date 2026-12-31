import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.ExactSubspacePart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.ConvexTwistSplitting
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.RegularTowers

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Supply

open GaussianFoundations.Laurent QuaternionForms Grand.Variety Diagonal Wide
open Diagonal.LatticeTranslates (spanned_mono)
open Grand.Limit (Divisors IsConvex)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open scoped NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {K F P J Q : Type} [OpField K] [OpField F] [Consts K F] {S : Boxes.Surface K F P} {r : ℕ} [NeZero r] [Divisors Q] {X : Summit.Model Q r} (π : Boxes.Link S X)
  {D₀ : S.Excess} {H Z U b C : Q → ℝ} {lv : J → ℝ≥0} (A R : P → ℝ) {v : P → ℝ}

structure MonomialFiltrationStep (g k₁ : ℕ) where
  scalars : Set X.self.Ring
  (room z R₀ : Q → ℝ)
  long : ℕ
  finite : scalars.Finite
  one : 1 ∈ scalars
  le : scalars ⊆ centralSections X (π.pull (long • A))
  narrow : scalars ⊆ centralSections X (z + R₀⁺) ∧ z + R₀⁺ ∈ Set.Icc 0 (π.pull (long • A))
  splits : Splits room (z + R₀⁺) scalars
  convex : IsConvex room ∧ IsConvex z ∧ IsConvex R₀
  nonneg : 0 ≤ room
  on : π.pull (g • A) + R₀⁺ ≤ (z + R₀⁺) ⊔ (π.pull (g • A) + R₀)
  short : π.pull (g • A) ⊔ z + R₀ ≤ π.pull (long • A)
  deep : π.pull (g • A) ⊔ z + R₀ ≤ π.pull (long • A) + π.pull (k₁ • R)

variable {π A R} {N : Native X} {L : N.Limit} {c m g k k₁ : ℕ}

structure Holds (x : Long.Stock π D₀ H Z lv L A R v) (B : J → Boxes.Rows S r D₀ (Boxes.space ⟨L.R⟩ (L.w.comp π.j))) (gen : J → ℕ → N.Sub) (top W₀ W : N.Sub)
    (a : Q → ℝ) (c m g k k₁ : ℕ) : Prop where
  rows : x.B = B
  numbers : x.c = c ∧ x.m = m ∧ x.g = g ∧ x.k = k ∧ x.k₁ = k₁ ∧ x.k₂ = 0
  degree : x.a ∈ Set.Icc 0 (r • π.pull v⁺ + a)
  top : x.top ≤ top
  le : x.gen ≤ gen
  null (j) ⦃i⦄ : i ≤ c ^ 2 * (m + m) → 𝔤 (gen j i) (x.gen j i) = 0
  mono ⦃j j'⦄ : gen j ≤ gen j' → x.gen j ≤ x.gen j'
  full (j) : (∀ i, N.Full (gen j i)) → ∀ i, N.Full (x.gen j i)
  rel (i) : N.Full (x.rel i) ∧ W₀ ≤ x.rel i ∧ (i ≤ c ^ 2 * (m + m) → x.rel i ≤ W)
  twisted : multiples (centralSections X (c • Z)) (x.rel (c ^ 2 * (m + m))) ≤ W

set_option maxHeartbeats 800000 in
theorem exists_general (bounds : Long.Bounds S A R v) (ρ : MonomialFiltrationStep π A R g k₁) {B : J → Boxes.Rows S r D₀ (Boxes.space ⟨L.R⟩ (L.w.comp π.j))} {V top : N.Sub} {w : Q → ℝ} {ℓ : ℝ≥0}
    (rows : ∀ j D, (B j).row D = L.hull V (b + (lv j : ℝ) • U + π.pull D)) (levels : ∀ j, lv j ≤ ℓ) (pos : 0 < c ∧ 0 ≤ H ∧ 0 ≤ Z) (more : H ≤ U)
    (cv : IsConvex H ∧ IsConvex Z ∧ IsConvex U ∧ IsConvex b ∧ IsConvex w) (large : IsLarge b ∧ IsLarge w) (full : N.Full V ∧ N.Full top)
    {W : (Q → ℝ) → (Q → ℝ) → N.Sub} (lattice : ∀ D D', N.Full (W D D') ∧ ∀ E E', ∀ s ∈ centralSections X (E - D), s ∈ centralSections X (E' - D') → (W D D').map (acting N s) ≤ W E E')
    (sinks : ∀ D D' E, ∀ s ∈ centralSections X (E - D + π.pull (k₁ • R)), s ∈ centralSections X (E - D') → (W D D').map (acting N s) ≤ W 0 E)
    (deep : ∀ D, ∀ s ∈ centralSections X (D + π.pull (k₁ • R)), (top ⊔ V).map (acting N s) ≤ W 0 D)
    (inside : ∃ T ⊆ centralSections X (π.pull (k • A)), T.Finite ∧ ∀ s ∈ centralSections X (r • π.pull v⁺ + (ρ.room + w) + c • Z), 𝔤 (top.map (acting N s)) (multiples T V) = 0)
    {gen : J → ℕ → N.Sub} (ladder : ∀ j, IsLadder (acting N) ρ.scalars (c ^ 2 * (m + m)) (gen j) (fun _ => W 0 0) ∧ gen j (c ^ 2 * (m + m)) ≤ top) :
    ∃ x : Long.Stock π D₀ H Z lv L A R v, Holds x B gen top (W 0 0)
      (W ((c ^ 2 * (m + m)) • (ρ.z + ρ.R₀⁺) + c • Z) (b + (ℓ : ℝ) • U + (c ^ 2 * (m + m)) • π.pull (ρ.long • A) + c • Z)) (ρ.room + w) c m g k k₁ := by
  obtain ⟨⟨cH, cZ, cU, cb, cw⟩, T, sub, few, inside⟩ := And.intro cv inside
  generalize hn : c ^ 2 * (m + m) = n at ladder
  have half := Second.large_smul (c := 2⁻¹) (by simp) large.2
  have U0 := pos.2.1.trans more
  have up {D} (z : 0 ≤ D) : 0 ≤ π.pull D := (map_zero π.pull).ge.trans (π.mono z)
  have G0 := up (nsmul_nonneg ((posPart_nonneg R).trans bounds.flat) ρ.long)
  have fast := isConvex_nsmul (π.convex (S.sup_mem bounds.mem.2.2 (zero_mem _))) r
  have mono {D D' E E'} (l : D ≤ E) (l' : D' ≤ E') : W D D' ≤ W E E' := by
    simpa [Module.End.one_eq_id] using (lattice D D').2 E E' 1 ⟨one_mem _, X.self.all.one (sub_nonneg.2 l)⟩ ⟨one_mem _, X.self.all.one (sub_nonneg.2 l')⟩
  have P0 := nsmul_nonneg ρ.narrow.2.1
  obtain ⟨w₂, i₂, c₂, S₂, sub₂, few₂, split₂⟩ := ρ.splits.exists_deep ⟨ρ.convex.1, π.convex (nsmul_mem bounds.mem.1 g), ρ.convex.2.1, ρ.convex.2.2, isConvex_smul cw 2⁻¹⟩ half ρ.on
  obtain ⟨w₃, i₃, c₃, S₃, sub₃, -, split₃⟩ := exists_narrow X (isConvex_smul cw 2⁻¹) half (isConvex_add₂ (isConvex_add₂ cb (isConvex_smul cU ℓ)) (π.convex (nsmul_mem bounds.mem.2.1 k₁)))
  obtain ⟨w₄, i₄, -, S₄, sub₄, few₄, split₄⟩ := exists_narrow X cb large.1 (isConvex_add₂ (isConvex_add₂ fast (isConvex_add₂ ρ.convex.1 cw)) (isConvex_nsmul cZ c))
  have := few₄.fintype
  have sum : w₂ + w₃ ≤ w := (add_le_add i₂.2 i₃.2).trans_eq (by module)
  have a0 : 0 ≤ r • π.pull v⁺ + (ρ.room + (w₂ + w₃)) := add_nonneg (nsmul_nonneg (up (posPart_nonneg v)) r) (add_nonneg ρ.nonneg (add_nonneg i₂.1 i₃.1))
  let core := top ⊓ ⨅ s : S₄, (multiples T V).comap (acting N s)
  let rel (i : ℕ) := W (i • (ρ.z + ρ.R₀⁺)) (b + (ℓ : ℝ) • U + i • π.pull (ρ.long • A))
  have first i : 0 ≤ b + (ℓ : ℝ) • U + (i : ℕ) • π.pull (ρ.long • A) := add_nonneg (add_nonneg large.1.nonneg (smul_nonneg ℓ.2 U0)) (nsmul_nonneg G0 i)
  have bound j : IsLadder (acting N) (ρ.scalars ∪ S₂) n (gen j) rel := ⟨(ladder j).1.mono, fun i s l => Or.rec (fun m => ((ladder j).1.step l m).trans (sup_le_sup_left (mono (P0 _) (first _)) _))
    fun m => le_sup_of_le_right ((Submodule.map_mono (le_sup_of_le_left (((ladder j).1.mono l.le).trans (ladder j).2))).trans ((deep _ s (centralSections_mono ρ.deep (sub₂ m))).trans
      (mono (P0 _) (by rw [succ_nsmul, ← add_assoc]; exact le_add_of_nonneg_left (first i)))))⟩
  have null : 𝔤 top core = 0 := (Gauge.self_inf ..).trans (nonpos_iff_eq_zero.1 ((Gauge.iInf_le_sum ..).trans
    (Finset.sum_nonpos fun s _ => (Gauge.map_left ..).ge.trans (inside s (sub₄ s.2)).le)))
  have all : ρ.scalars ∪ S₂ ⊆ centralSections X (π.pull (ρ.long • A)) := Set.union_subset ρ.le (sub₂.trans (centralSections_mono ρ.short))
  have raises : Wide.Raises (acting N) (ρ.scalars ∪ S₂) rel := fun i s m =>
    have round : s ∈ centralSections X (b + (ℓ : ℝ) • U + (i + 1) • π.pull (ρ.long • A) - (b + (ℓ : ℝ) • U + i • π.pull (ρ.long • A))) := centralSections_mono (le_of_eq (by module)) (all m)
    m.elim (fun m => (lattice _ _).2 _ _ s (centralSections_mono (le_of_eq (by module)) (ρ.narrow.1 m)) round) fun m =>
      (sinks (i • (ρ.z + ρ.R₀⁺)) _ _ s (centralSections_mono (ρ.deep.trans (sub_nonneg.1 ((add_nonneg (first 0) (nsmul_nonneg (sub_nonneg.2 ρ.narrow.2.2) i)).trans_eq (by module)))) (sub₂ m))
        round).trans (mono (P0 _) le_rfl)
  refine ⟨{ toBounds := bounds, B, scalars := ρ.scalars ∪ S₂, gen := fun j => trimmed (acting N) (ρ.scalars ∪ S₂) core rel (gen j) n, rel, top := core
            a := r • π.pull v⁺ + (ρ.room + (w₂ + w₃)), c, m, g, k, k₁, k₂ := 0, pos, convex := ⟨cH, cZ, isConvex_congr (isConvex_add₂ ρ.convex.1 (isConvex_add₂ c₂ c₃))⟩
            ladder := fun j => ⟨hn ▸ ladder_trimmed (ladder j).1.mono, (staying_le ..).trans inf_le_right⟩
            raises := ⟨raises, .inl ρ.one⟩
            split := fun D k V => split₂ L V (isConvex_congr (isConvex_add₂ k (isConvex_add₂ fast c₃)) (by rw [posPart_def]; module)), rows := ⟨V, b, U, more, rows⟩
            inside := fun j D mem => ?_, deep := fun j t => ?_ },
    rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨a0, add_le_add le_rfl (add_le_add le_rfl sum)⟩, inf_le_left, fun j i => (staying_le ..).trans inf_le_left,
    fun j i l => null_trimmed _ (bound j) (ρ.finite.union few₂) (Gauge.zero_trans _ (Gauge.eq_zero _ (ladder j).2) null) (l.trans hn.le), fun _ _ l _ => staying_mono l ..,
    fun j h _ => full_staying (fun _ m => (all m).1) (full_inf full.2 (full_iInf fun s : S₄ => full_comap (sub₄ s.2).1 (full_iSup fun z => full_iSup fun m : z ∈ T => full_map (sub m).1 full.1)))
      (N := rel) (fun _ => (lattice _ _).1) h _ _, fun i => ⟨(lattice _ _).1, mono (P0 i) (first i), fun l =>
      mono (le_add_of_le_of_nonneg (nsmul_le_nsmul_left ρ.narrow.2.1 (l.trans hn.le)) (nsmul_nonneg pos.2.2 c)) (le_add_of_le_of_nonneg (add_le_add le_rfl (nsmul_le_nsmul_left G0 (l.trans hn.le))) (nsmul_nonneg pos.2.2 c))⟩,
    iSup₂_le fun s m => (lattice _ _).2 _ _ s (by rwa [hn, add_sub_cancel_left]) (by rwa [hn, add_sub_cancel_left])⟩
  · rw [rows]
    exact (spanned_mono (sub_nonneg.1 ((add_nonneg i₄.1 (sub_nonneg.2 sum)).trans_eq (by rw [posPart_def]; module)))).trans ((split₄ L core (D := w₄ + ((lv j : ℝ) • H + π.pull D))
      (isConvex_congr (isConvex_add₂ (isConvex_smul cH (lv j)) (π.convex mem)))).trans ((L.hull_mono (iSup₂_le fun s m => Submodule.map_le_iff_le_comap.2
        (inf_le_of_right_le (iInf_le _ (⟨s, m⟩ : S₄))))).trans ((hull_multiples L few sub).trans (spanned_mono
          ((add_le_add (add_le_add i₄.2 (add_le_add (smul_le_smul_of_nonneg_left more (lv j).coe_nonneg) le_rfl)) le_rfl).trans_eq (by rw [map_add]; abel))))))
  rw [rows]
  exact (spanned_mono (sub_nonneg.1 ((add_nonneg (add_nonneg a0 (smul_nonneg (lv j).2 pos.2.1)) (smul_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (levels j))) U0)).trans_eq
    (by rw [map_add, add_zero, NNReal.val_eq_coe]; module)))).trans ((split₃ L V (isConvex_congr (isConvex_add₂ (isConvex_add₂ fast (isConvex_add₂ ρ.convex.1 c₂)) (isConvex_add₂ (isConvex_smul cH (lv j))
      (π.convex (nsmul_mem bounds.mem.1 (t + 0))))) (by rw [posPart_def]; module))).trans (L.hull_mono (iSup₂_le fun s m =>
        (Submodule.map_mono le_sup_right).trans ((deep _ s (sub₃ m)).trans (mono (P0 0) (by simp))))))

end FormsAsCovers.Summit.Far.Supply
