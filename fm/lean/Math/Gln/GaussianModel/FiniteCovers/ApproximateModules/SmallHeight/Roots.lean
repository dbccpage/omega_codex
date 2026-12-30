import Gln.GaussianModel.RankTwo.Arithmetic.Closure.ClosedFields
import Gln.GaussianModel.Foundations.LargeExtensions.Roots.Main
import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.Galois.Main

noncomputable section
namespace FiniteCoverTheory.ApproximateModules.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Roots Maass Filter Topology

variable {L M A : Lin} [World L] [World M] [Tensor A] [Complete A] {ι : Type} [Finite ι] {𝒰 : Ultrafilter ℕ} {c c' : ℕ → ℝ}

section
variable {X : ℕ → L.Sub ι}

def Low (𝒰 : Ultrafilter ℕ) (c : ℕ → ℝ) (X : ℕ → L.Sub ι) : Prop :=
  ∀ ε > 0, ∀ᶠ n in 𝒰, ∃ Z, Bdl Z ∧ dist Z (X n) ≤ ε ∧ ht Z / c n ≤ ε

theorem Low.mono {C : ℝ} (h : Low 𝒰 c X) (p : ∀ n, 0 < c n) (p' : ∀ n, 0 < c' n) (C1 : 1 ≤ C) (l : ∀ᶠ n in 𝒰, c n ≤ C * c' n) :
    Low 𝒰 c' X := fun ε e => by
  filter_upwards [h (ε / C) (by positivity), l] with n ⟨Z, b, d, t⟩ l
  refine ⟨Z, b, d.trans (div_le_self e.le C1), (div_le_iff₀ (p' n)).2 ?_⟩
  calc ht Z ≤ ε / C * c n := (div_le_iff₀ (p n)).1 t
    _ ≤ ε / C * (C * c' n) := by gcongr
    _ = _ := by field_simp

theorem neutral_iff {Λ : ModelUltralimit 𝒰 (fun _ => L) c M} {Y} (t : Λ.To X Y) : Neutral Y ↔ Low 𝒰 c X := by
  have := Λ.ht_le_iff (C := 0) t
  simp only [zero_add] at this
  exact Iff.trans ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.1, h.2.antisymm (Degrees.ht_nonneg h.1)⟩⟩ this

theorem exists_toUPow (Λ : ModelUltralimit 𝒰 (fun _ => L) c M) :
    ∃ j : SitedFieldEmbedding M (FieldUltrapower 𝒰 L), ∀ {ι : Type} [Finite ι] {X} {Y : M.Sub ι}, Λ.To X Y ↔ j Y = ulim 𝒰 X := by
  choose Y y using fun {ι : Type} [Finite ι] (X : M.Sub ι) => Λ.exists_to X
  have e {ι : Type} [Finite ι] {Z} {X : M.Sub ι} (t : Λ.To Z X) : ulim 𝒰 (Y X) = ulim 𝒰 Z := ultralimit_eq_iff.2 ((y X).dist_zero t)
  exact ⟨⟨⟨.mk' (fun X => ulim 𝒰 (Y X)) (fun X Z => by simp [e ((y X).inf (y Z))]) (fun f X => by simp [e ((y X).map f)])
    fun f X => by simp [e ((y X).comap f)], fun X => rk_ultralimit_eq (y X).tendsto_rk⟩, fun g X => (e (Λ.to_perm g (y X))).trans (ultralimit_perm ..)⟩,
    ⟨e, fun h => (y _).congr_dist (ultralimit_eq_iff.1 h.symm)⟩⟩

end

variable {K N : SubField A} {G : Type} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] (E : GalExt K N G) (r : K.Rich)
include E r

theorem exists_primitive (lie : NoSmallSubgroups G) : ∃ (κ : Type) (_ : Finite κ) (B : A.Sub κ), N B ∧ ∃ γ > 0,
    ∀ {U : Lin} [Tensor U] [Complete U] (σ : PartialFieldEmb N U) (F : SubField U) (B'), (∀ (ι : Type) [Finite ι] (X : A.Sub ι), K X → F (σ X)) →
      F B' → dist B' (σ B) ≤ γ → ∀ (ι : Type) [Finite ι] (X : A.Sub ι), N X → F (σ X) := by
  obtain ⟨κ, _, B, b, free⟩ := ((Theory.out A).facts E r).primitive lie
  obtain ⟨V, v, small⟩ := lie
  obtain ⟨γ, pos, far⟩ := (isOpen_interior (s := V)).isClosed_compl.isCompact.exists_forall_le' (a := 0)
    ((E.continuous b).dist (continuous_const (y := B))).continuousOn fun g n => dist_pos.2 fun e => n (free g e ▸ mem_interior_iff_mem_nhds.2 v)
  refine ⟨κ, _, B, b, γ / 3, by positivity, fun {U} _ _ σ F B' h b' d ι _ X x => ?_⟩
  obtain ⟨H, E', -, act⟩ := Roots.exists_compositum E r σ F h
  let π : H →* G := (Pi.evalMonoidHom _ ()).comp H.subtype
  have triv : π.range = ⊥ := small _ <| by
    rintro _ ⟨g, rfl⟩
    refine interior_subset (by_contra fun n => ?_)
    have l : γ ≤ dist (σ (E (g.1 ()) B)) (σ B) := (far _ n).trans (σ.dist_eq (E.mem _ b) b).ge
    have e : dist (E' g B') (E' g (σ B)) = dist B' (σ B) := (E' g).dist_eq (E'.le b') (SubField.sup_right ⟨B, b, rfl⟩)
    rw [(E'.fixed_iff.1 b').2, act g () b] at e
    linarith [dist_triangle_left (σ (E (g.1 ()) B)) (σ B) B']
  refine E'.fixed_iff.2 ⟨SubField.sup_right ⟨X, x, rfl⟩, fun g => ?_⟩
  rw [act g () x, show g.1 () = 1 from triv.le ⟨g, rfl⟩, E.one_apply x]

theorem neutral_of_root {U : Lin} [Tensor U] [Complete U] (s : (Neutral : Class M).HasSwaps) (σ : PartialFieldEmb N U) (j : SitedFieldEmbedding M U)
    (h : ∀ (ι : Type) [Finite ι] (X : A.Sub ι), K X → (neutralSubfield M).image j (σ X)) {X : A.Sub ι} {Y} (x : N X) (e : j Y = σ X) : Neutral Y := by
  obtain ⟨H, E', c, -⟩ := Roots.exists_compositum E r σ _ h
  have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set (Unit → G))
  have m : ((neutralSubfield M).image j ⊔ σ.range) (j Y) := SubField.sup_right ⟨X, x, e.symm⟩
  obtain ⟨Z, z, q⟩ := SubField.image_apply.1 (E'.fixed_iff.2 ⟨m, fixed_of_mem E' s m⟩)
  exact j.eq_iff.1 q ▸ z

theorem low_of_root (lie : NoSmallSubgroups G) (s : (Neutral : Class L).HasSwaps) (le : (𝒰 : Filter ℕ) ≤ atTop) (σ : PartialFieldEmb N (FieldUltrapower 𝒰 L))
    (h : ∀ (ι : Type) [Finite ι] (Y : A.Sub ι) X, K Y → ulim 𝒰 X = σ Y → Low 𝒰 (fun _ => 1) X) {Y : A.Sub ι} {X} (y : N Y)
    (e : ulim 𝒰 X = σ Y) : Low 𝒰 (fun _ => 1) X := by
  obtain ⟨κ, _, B, b, γ, γ0, gen⟩ := exists_primitive E r lie
  obtain ⟨P, -, eP⟩ := exists_ultralimit_eq (σ B)
  have (n : ℕ) : ∃ Z, (Bdl Z ∧ dist Z (P n) ≤ γ) ∧ ∀ Z', Bdl Z' → dist Z' (P n) ≤ γ → ht Z ≤ ht Z' + 1 := by
    obtain ⟨Z, z, d⟩ := (Degrees.dense (L := L) (ι := κ)).exists_dist_lt (P n) γ0
    obtain ⟨_, ⟨Z, z, rfl⟩, l⟩ := Real.lt_sInf_add_pos (s := ht '' {Z | Bdl Z ∧ dist Z (P n) ≤ γ})
      ⟨_, Z, ⟨z, by rw [dist_comm]; exact d.le⟩, rfl⟩ one_pos
    refine ⟨Z, z, fun Z' b d => l.le.trans ?_⟩
    gcongr
    exact csInf_le ⟨0, by rintro _ ⟨Z, z, rfl⟩; exact Degrees.ht_nonneg z.1⟩ ⟨Z', ⟨b, d⟩, rfl⟩
  choose Z z least using this
  let c (n : ℕ) := ht (Z n) + 1
  have c1 (n) : 1 ≤ c n := le_add_of_nonneg_left (Degrees.ht_nonneg (z n).1)
  have c0 (n) : 0 < c n := one_pos.trans_le (c1 n)
  obtain ⟨M, _, ⟨Λ⟩⟩ := HasLimits.out 𝒰 (fun _ => L) c le c0
  obtain ⟨j, hj⟩ := exists_toUPow Λ
  have base (ι : Type) [Finite ι] (Y : A.Sub ι) (y : K Y) : (neutralSubfield M).image j (σ Y) := by
    obtain ⟨X, -, e⟩ := exists_ultralimit_eq (σ Y)
    have l : Low 𝒰 c X := (h ι Y X y e).mono (by simp) c0 le_rfl (by simp [c1])
    obtain ⟨W, t⟩ := Λ.exists_lim (X := X) fun ε p => ⟨ε, l ε p⟩
    exact ⟨W, (neutral_iff t).2 l, (hj.1 t).trans e⟩
  obtain ⟨W, t⟩ := Λ.exists_lim (X := Z) (.of_ht_le (C := 1) (.of_forall fun n => ⟨(z n).1, (div_le_one (c0 n)).2 (by simp [c])⟩))
  have inside := gen σ j.range (j W) (fun ι _ Y y => j.image_le_range _ (base ι Y y)) (j.range_self W)
    (by rw [hj.1 t, ← eP]; exact dist_ultralimit_le (.of_forall fun n => (z n).2))
  have low {ι : Type} [Finite ι] {Y : A.Sub ι} {X} (y : N Y) (e : ulim 𝒰 X = σ Y) : Low 𝒰 c X :=
    let ⟨W, w⟩ := j.range_apply.1 (inside ι Y y)
    (neutral_iff (hj.2 (w.trans e.symm))).1 (neutral_of_root E r (Λ.hasSwaps_neutral fun _ => s) σ j base y w)
  refine (low y e).mono (C := 4) c0 (by simp) (by norm_num) ?_
  filter_upwards [low b eP (min γ (1 / 2)) (by positivity)] with n ⟨Z', b, d, l⟩
  have := (div_le_iff₀ (c0 n)).1 (l.trans (min_le_right ..))
  have := least n Z' b (d.trans (min_le_left ..))
  simp only [c] at *; linarith

end FiniteCoverTheory.ApproximateModules.Small
