import Gln.GaussianModel.FiniteCovers.ApproximateModules.BlindFiniteForm
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

noncomputable section
namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Flag Set Equiv Filter Topology
open Maass (FieldUltrapower ulim udiag tendsto_rk_ultralimit exists_ultralimit_eq exists_ultralimit_on on_ultralimit Cancel)

variable {K F : Lin} [Tensor K] [Tensor F] {κ J : Type} [Fintype κ] [Fintype J] {R T : Set Site} {j : SitedFieldEmbedding K F} {M : κ → F.Sub Unit} {t ε c γ δ : ℝ}

section
variable {E' E X X' Y : F.Sub Unit} (d : Cancel R E' E)

theorem rk_down (x : On d.newᶜ X) (m : X ∈ Icc E' E) : rk (d.down X) = (rk X - rk E') / (rk E - rk E') := by
  simpa using d.rk_down_of_le x (by simpa using m.1) (by simpa using m.2)

theorem down_inf (l : E' ≤ X) (Y) : d.down X ⊓ d.down Y = d.down (X ⊓ Y) := (d.down_inf (by simpa using l) Y).symm

theorem rk_down_inf (y : On d.newᶜ Y) (x : On d.newᶜ X) (m : Y ∈ Icc E' E) (l : E' ≤ X) :
    rk (d.down Y ⊓ d.down X) = (rk (Y ⊓ X) - rk E') / (rk E - rk E') := by
  rw [down_inf d m.1, rk_down d (by in_class) ⟨le_inf m.1 l, inf_le_of_left_le m.2⟩]

theorem rk_down_piece {M : F.Sub Unit} (o : On (R ∪ d.new)ᶜ M) (y : On d.newᶜ Y) (x' : On d.newᶜ X') (x : On d.newᶜ X) (m : Y ∈ Icc E' E)
    (m' : X' ∈ Icc E' E) (l : E' ≤ X) : rk (d.down Y ⊓ ((M ⊔ d.down X') ⊓ d.down X)) = (rk (Y ⊓ ((M ⊔ X') ⊓ X)) - rk E') / (rk E - rk E') := by
  have : On d.newᶜ M := by sites
  rw [sup_comm, ← d.down_sup_off x' o (by simpa using m'.2), down_inf d (le_sup_of_le_left m'.1),
    rk_down_inf d y (by in_class) m (le_inf (le_sup_of_le_left m'.1) l), sup_comm]

theorem bound_down [Complete F] (r : R.Countable) (dj : Disjoint (R ∪ d.new) T) (y : On d.newᶜ Y) (m : Y ∈ Icc E' E) {ρ : ℝ}
    (h : ∀ Z, On Tᶜ Z → Z ∈ Icc E' E → rk (Y ⊓ Z) - rk E' ≤ ρ * (rk Z - rk E') + δ * (rk E - rk E')) (o : On Tᶜ X) :
    rk (d.down Y ⊓ X) ≤ ρ * rk X + δ := by
  obtain ⟨S, l, s, o⟩ := On.exists_countable o
  have z := d.pos
  let A := {Z | On d.newᶜ Z} ∩ Icc E' E
  have dist {Z W} (z : Z ∈ A) (w : W ∈ A) : dist (d.down Z) (d.down W) = dist Z W / (rk E - rk E') := by
    simpa [z.2.1, z.2.2, w.2.1, w.2.2] using d.dist_down z.1 w.1
  have cl : IsClosed (d.down '' A) := by
    have := ((On.closed (L := F) d.newᶜ Unit).inter (isClosed_Icc (a := E') (b := E))).completeSpace_coe
    rw [image_eq_range]
    refine AntilipschitzWith.isClosed_range (K := ⟨_, z.le⟩) (.of_le_mul_dist fun Z W => ?_)
      (LipschitzWith.uniformContinuous (.of_dist_le' (K := (rk E - rk E')⁻¹) fun Z W => ?_)) <;> rw [dist Z.2 W.2]
    exacts [(mul_div_cancel₀ _ z.ne').ge, (div_eq_inv_mul ..).le]
  have inv {g : Perm Site} {Z} (f : ∀ s ∈ R ∪ d.new ∪ S, g s = s) (z : Z ∈ A) : perm g Z ∈ A := by
    refine ⟨On.mono (On.image z.1 g) ?_, ?_⟩
    · rw [g.image_compl, Site.image_of_fix fun s m => f s (.inl (.inr m))]
    · rw [← On.fixed d.on_bot fun s m => f s (.inl (.inl m)), ← On.fixed d.on_top fun s m => f s (.inl (.inl m))]; simpa using z.2
  have le := d.le
  have := bound_of_lattice (κ := Unit) (P := (· ∈ d.down '' A)) (c := ρ) (b := δ) (C := fun _ => d.down Y)
    ⟨⟨E', ⟨d.off_new d.on_bot, le_rfl, le⟩, by simpa using d.down_kernel (κ := Unit)⟩,
      ⟨E, ⟨d.off_new d.on_top, le, le_rfl⟩, by simpa using d.down_source (κ := Unit)⟩,
      by rintro _ _ ⟨Z, z, rfl⟩ ⟨W, w, rfl⟩
         exact ⟨_, ⟨(On _).inf z.1 w.1, le_inf z.2.1 w.2.1, inf_le_of_left_le z.2.2⟩, (down_inf d z.2.1 W).symm⟩,
      by rintro _ _ ⟨Z, z, rfl⟩ ⟨W, w, rfl⟩
         exact ⟨_, ⟨(On _).sup z.1 w.1, le_sup_of_le_left z.2.1, sup_le z.2.2 w.2.2⟩, d.down_sup z.1 w.1 (by simpa using z.2.2)⟩⟩
    cl ((r.union d.countable).union s) (by rintro g _ f ⟨Z, z, rfl⟩; exact ⟨_, inv f z, (d.perm_down (fun s m => f s (.inl m)) Z).symm⟩)
    (On.inr o) (fun _ => ⟨Y, ⟨y, m⟩, rfl⟩) (by
      rintro _ ⟨Z, a, rfl⟩ o
      have o : On (R ∪ d.new ∪ S) Z := (on_iff ((r.union d.countable).union s)).2 fun g f => by
        simpa [← d.perm_down fun s m => f s (.inl m), On.fixed o f, z.ne'] using (dist (inv f a) a).symm
      rw [Fintype.sum_unique, rk_down_inf d y a.1 m a.2.1, rk_down d a.1 a.2]
      grw [h Z (by sites) a.2]; apply le_of_eq; field_simp)
  simpa using this
end

variable [Complete K] [Complete F]

theorem Closed.exists_cancel (h : Closed K) {E' E : K.Sub Unit} (l : E' < E) (r : R.Countable) (o' : On R E') (o : On R E) (c : T.Countable) :
    ∃ d : Cancel R E' E, Disjoint d.new T := have : Maass.IsRich K := ⟨h.rich⟩; Maass.exists_cancel l r o' o c

omit [Fintype J] in
theorem IsBlindHiddenFromClosedField.submod (h : IsBlindHiddenFromClosedField j T M t ε) {Y : J → K.Sub Unit} (y : Members R T Y) {B} (b : Submod T Y B) (oB : On R B) (ne : B ≠ ⊥)
    {X : ℕ → F.Sub Unit} {n} (mono : Monotone X) (bot : X 0 = ⊥) (top : ∀ a ≥ n, X a = j B) (o : ∀ a, On Tᶜ (X a)) (i) :
    ∑ a ∈ .range n, gain M (j (Y i)) (X a) (X (a + 1)) ≤ (ε + t * rk (Y i)) * rk B := by
  obtain ⟨S, l, s, oS⟩ := On.exists_countable_family o
  obtain ⟨d, dj⟩ := h.exists_cancel ne.bot_lt y.space (Class.bot _) oB (s.union y.spin)
  have RT := y.disjoint; have oY := y.lies i
  have z : 0 < rk B := by simpa [rk_bot] using d.pos
  have r : rk (d.down (Y i ⊓ B)) = rk (Y i) := by rw [rk_down d (by sites) (by simp)]; simp [rk_bot, y.rk_inf b, z.ne']
  have le (a) : X a ≤ j B := (mono (le_max_left a n)).trans (top _ (le_max_right ..)).le
  have H := h.le (Y := d.down (Y i ⊓ B)) (X := fun a => (d.map j).down (X a)) (n := n) (s := 0) (fun _ _ l => Cancel.down_mono _ (mono l))
    (by simp [bot]) (by simpa [top n le_rfl] using (d.map j).down_source (κ := Unit))
    (fun a => On.mono ((d.map j).on_down (o a)) (by rw [d.map_new]; sites)) fun Z o => r ▸ bound_down d y.space (by sites) (by sites) (by simp)
      (fun Z o m => by simpa [rk_bot, inf_assoc, m.2] using y.thin i o) o
  rw [r, mul_zero, add_zero] at H
  rw [← div_le_iff₀ z]; convert H
  simp only [gain, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
  have x (a) : On (d.map j).newᶜ (X a) := by rw [d.map_new]; sites [oS a]
  rw [j.rk_eq, j.rk_eq, r, d.map_down, rk_down_piece _ (by rw [d.map_new]; sites [h.lies k]) (by rw [d.map_new]; apply j.on; sites) (x _) (x _)
    (by simp) (by simp [le]) (by simp), rk_down _ (x a) (by simp [le])]
  simp only [Lax.map_bot, rk_bot, j.rk_eq, Hom.map_inf, inf_assoc, inf_eq_right.2 (inf_le_of_right_le (le (a + 1)))]; ring

variable (j T M t c γ) in
structure Nearly (δ : ℝ) (ρ : J → ℝ) (R : Set Site) (E' E : K.Sub Unit) (Y : J → K.Sub Unit) (X' X : F.Sub Unit) : Prop where
  space : R.Countable
  disjoint : Disjoint R T
  lt : E' < E
  ends : On R E' ∧ On R E ∧ On R X' ∧ On R X
  le : j E' ≤ X' ∧ X' ≤ X ∧ X ≤ j E
  lies (a) : On (R ∪ T) (Y a)
  mem (a) : Y a ∈ Icc E' E
  rank (a) : (ρ a - δ) * (rk E - rk E') ≤ rk (Y a) - rk E'
  thin (a Z) : On Tᶜ Z → Z ∈ Icc E' E → rk (Y a ⊓ Z) - rk E' ≤ ρ a * (rk Z - rk E') + δ * (rk E - rk E')
  comm (a b) {g : Perm Site} : (∀ s ∈ R, g s = s) → Disjoint T (g '' T) → (ρ a * ρ b - δ) * (rk E - rk E') ≤ rk (Y a ⊓ perm g (Y b)) - rk E'
  tight (Z) : Z = X' ∨ Z = X → ∑ a, ρ a * (rk Z - rk E') ≤ ∑ a, (rk (j (Y a) ⊓ Z) - rk E') + δ * (rk E - rk E')
  gain : ∑ a, (c + t * ρ a) * (rk X - rk X') + γ * (rk E - rk E') ≤ ∑ a, ∑ k, (rk (j (Y a) ⊓ ((M k ⊔ X') ⊓ X)) - rk E' - ρ a * (rk X' - rk E'))

omit [Complete K] in
theorem rk_inf_copy {A B : K.Sub Unit} (r : R.Countable) (s : T.Countable) (d : Disjoint R T) (a : On (R ∪ T) A) (b : On (R ∪ T) B) {g g' : Perm Site}
    (f : ∀ s ∈ R, g s = s) (dg : Disjoint T (g '' T)) (f' : ∀ s ∈ R, g' s = s) (dg' : Disjoint T (g' '' T)) : rk (A ⊓ perm g B) = rk (A ⊓ perm g' B) := by
  have D {g : Perm Site} (f : ∀ s ∈ R, g s = s) : Disjoint R (g '' T) := by
    rw [← Site.image_of_fix f]; exact (disjoint_image_iff g.injective).2 d
  obtain ⟨k, e, e'⟩ := Site.exists_glue₂ (r.union s) (s.image g) 1 (g' * g⁻¹) ((D f).union_left dg)
    (by simpa [image_image] using And.intro (D f') dg')
  rw [← (perm k).rk_eq, Hom.map_inf, On.fixed a e, ← perm_mul, On.congr b (h := g')]
  rintro s (m | m)
  · simp [f s m, f' s m, e s (.inl m)]
  · simpa using e' _ ⟨s, m, rfl⟩

omit [Complete F] in
theorem Nearly.whole {ρ : J → ℝ} {E' E Y X' X} (h : Nearly T j M t c γ δ ρ R E' E Y X' X) (cl : Closed K) (s : T.Countable) (oM : ∀ k, On T (M k)) :
    ∃ R Y X' X, Nearly T j M t c γ δ ρ R ⊥ ⊤ Y X' X := by
  obtain ⟨e', e, x', x⟩ := h.ends; obtain ⟨lo, le, hi⟩ := h.le
  obtain ⟨d, dj⟩ := cl.exists_cancel h.lt h.space e' e s
  have z := d.pos; have RT := h.disjoint; have Rd := d.disjoint
  have y (a) : On d.newᶜ (Y a) := by sites [h.lies a]
  have lies (a) : On (R ∪ d.new ∪ T) (d.down (Y a)) := by sites [d.on_down (h.lies a)]
  have y' (a) : On (d.map j).newᶜ (j (Y a)) := by simpa using y a
  have oM (k) : On (R ∪ (d.map j).new)ᶜ (M k) := d.map_new j ▸ On.compl (oM k) (RT.union_left dj)
  have m (a) : j (Y a) ∈ Icc (j E') (j E) := by simpa using h.mem a
  have n' := (d.map j).off_new x'; have n := (d.map j).off_new x
  have r' := rk_down (d.map j) n' ⟨lo, le.trans hi⟩; have r := rk_down (d.map j) n ⟨lo.trans le, hi⟩
  refine ⟨R ∪ d.new, fun a => d.down (Y a), (d.map j).down X', (d.map j).down X, h.space.union d.countable, RT.union_left dj,
    bot_le.lt_of_ne fun h => by simpa [rk_bot] using congrArg rk h,
    ⟨Class.bot _, Class.top _, (d.map j).on_down_of_subset (On.inl x') (by simp) (by simp), (d.map j).on_down_of_subset (On.inl x) (by simp) (by simp)⟩,
    ⟨by simp, Cancel.down_mono _ le, by simp⟩, lies, by simp, fun a => ?_, fun a Z o _ => ?_, fun a b g f dg => ?_, fun _ z' => ?_, ?_⟩
  · simpa [rk_bot, rk_down d (y a) (h.mem a), le_div_iff₀ z, -tsub_le_iff_right] using h.rank a
  · simpa [rk_bot] using bound_down d h.space (RT.union_left dj) (y a) (h.mem a) (h.thin a) o
  · have f' (s) (m : s ∈ R) := f s (.inl m)
    rw [d.perm_down f, rk_down_inf d (y a) _ (h.mem a) (by rw [← On.fixed e' f']; simpa using (h.mem b).1)]
    · simpa [rk_bot, le_div_iff₀ z, -tsub_le_iff_right] using h.comm a b f' dg
    · exact On.mono (On.image (y b) g) (by rw [g.image_compl, Site.image_of_fix fun s m => f s (.inr m)])
  · obtain ⟨Z, e, rfl⟩ : ∃ Z, (Z = X' ∨ Z = X) ∧ _ = (d.map j).down Z := z'.elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)
    obtain ⟨n, l⟩ : On (d.map j).newᶜ Z ∧ Z ∈ Icc (j E') (j E) := by rcases e with rfl | rfl; exacts [⟨n', lo, le.trans hi⟩, ⟨n, lo.trans le, hi⟩]
    simp only [d.map_down, rk_down _ n l, rk_down_inf (d.map j) (y' _) n (m _) l.1, j.rk_eq, rk_bot, sub_zero, ← mul_div_assoc, ← Finset.sum_div]
    grw [h.tight Z e]; simp [add_div, z.ne']
  · simp only [d.map_down, r', r, rk_down_piece (d.map j) (oM _) (y' _) n' n (m _) ⟨lo, le.trans hi⟩ (lo.trans le), j.rk_eq,
      rk_bot, sub_zero, ← mul_div_assoc, ← sub_div, ← Finset.sum_div, sub_sub_sub_cancel_right]
    grw [← h.gain]; simp [add_div, z.ne']

variable (j T M t c) in
def Witness (R : Set Site) (Y : J → K.Sub Unit) : Prop := ∃ X' X, X' ≤ X ∧ Submod T (fun a => j (Y a)) X' ∧ Submod T (fun a => j (Y a)) X ∧
  On R X' ∧ On R X ∧ ∑ a, (c + t * rk (Y a)) * (rk X - rk X') < ∑ a, gain M (j (Y a)) X' X

local notation "𝒰" => hyperfilter ℕ

theorem IsBlindHiddenFromClosedField.exists_limit (b : IsBlindHiddenFromClosedField j T M t ε) {C : Set (J → ℝ)} (cl : IsClosed C) (g0 : 0 < γ)
    (h : ∀ δ > 0, ∃ ρ ∈ C, ∃ R E' E Y X' X, Nearly T j M t c γ δ ρ R E' E Y X' X) : ∃ (R : _) (Y : J → _),
      Members R T Y ∧ Witness T (j.upow (hyperfilter ℕ)) (fun k => udiag _ F (M k)) t c R Y ∧ (fun a => rk (Y a)) ∈ C := by
  have (n : ℕ) : ∃ ρ ∈ C, ∃ R Y X' X, Nearly T j M t c γ (1 / (n + 1)) ρ R ⊥ ⊤ Y X' X :=
    let ⟨ρ, m, _, _, _, _, _, _, h⟩ := h (1 / (n + 1)) (by positivity); ⟨ρ, m, h.whole b.toClosed b.spin b.lies⟩
  choose ρ m R Y X' X h using this
  have z : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) 𝒰 (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have r (a) : Tendsto (ρ · a) 𝒰 (𝓝 (rk (ulim 𝒰 (Y · a)))) := by
    have y := tendsto_rk_ultralimit 𝒰 (Y · a)
    have lo := y.sub z; have hi := y.add z; rw [sub_zero] at lo; rw [add_zero] at hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun n => by simpa [rk_bot] using (h n).thin a ⊤ (Class.top _))
      fun n => by simpa [rk_bot] using (h n).rank a
  have y : Members (⋃ n, R n) T fun a => ulim 𝒰 (Y · a) := by
    refine ⟨countable_iUnion fun n => (h n).space, b.spin, disjoint_iUnion_left.2 fun n => (h n).disjoint,
      fun a => on_ultralimit (.of_forall fun n => On.mono ((h n).lies a) (union_subset_union_left _ (subset_iUnion R n))), fun a Z o => ?_, fun a b g f d => ?_⟩
    · obtain ⟨Z, -, oZ, rfl⟩ := exists_ultralimit_on o
      simpa using le_of_tendsto_of_tendsto' (tendsto_rk_ultralimit 𝒰 fun n => Y n a ⊓ Z n) (((r a).mul (tendsto_rk_ultralimit 𝒰 Z)).add z)
        fun n => by simpa [rk_bot] using (h n).thin a _ (oZ n)
    · simpa using le_of_tendsto_of_tendsto' (((r a).mul (r b)).sub z) (tendsto_rk_ultralimit 𝒰 fun n => Y n a ⊓ perm g (Y n b))
        fun n => by simpa [rk_bot] using (h n).comm a b (fun s m => f s (mem_iUnion_of_mem n m)) d
  have on {Z : ℕ → F.Sub Unit} (e : ∀ n, Z n = X' n ∨ Z n = X n) : On (⋃ n, R n) (ulim 𝒰 Z) :=
    on_ultralimit (.of_forall fun n => On.mono (by rcases e n with e | e <;> simp only [e, (h n).ends]) (subset_iUnion R n))
  have sub {Z : ℕ → F.Sub Unit} (e : ∀ n, Z n = X' n ∨ Z n = X n) : Submod T (fun a => j.upow 𝒰 (ulim 𝒰 (Y · a))) (ulim 𝒰 Z) := by
    have o := On.compl (on e) y.disjoint.symm
    have le (a) (_ : a ∈ Finset.univ) := (y.image (j.upow 𝒰)).thin a o
    refine ⟨o, fun a => ((Finset.sum_eq_sum_iff_of_le le).1 ((Finset.sum_le_sum le).antisymm ?_) a (by simp)).ge⟩
    simp only [Emb.rk_eq]
    simpa [SitedFieldEmbedding.uprod_ultralimit] using le_of_tendsto_of_tendsto' (tendsto_finsetSum .univ fun a _ => (r a).mul (tendsto_rk_ultralimit 𝒰 Z))
      ((tendsto_finsetSum .univ fun a _ => tendsto_rk_ultralimit 𝒰 fun n => j (Y n a) ⊓ Z n).add z) fun n => by simpa [rk_bot] using (h n).tight _ (e n)
  refine ⟨_, _, y, ⟨ulim 𝒰 X', ulim 𝒰 X, Maass.ultralimit_mono₄ (.of_forall fun n => (h n).le.2.1), sub (by simp), sub (by simp), on (by simp), on (by simp),
    (lt_add_of_pos_right _ g0).trans_le ?_⟩, cl.mem_of_tendsto (tendsto_pi_nhds.2 r) (.of_forall m)⟩
  simp only [gain, Emb.rk_eq]
  simpa [SitedFieldEmbedding.uprod_ultralimit] using le_of_tendsto_of_tendsto'
    ((tendsto_finsetSum .univ fun a _ => (((r a).const_mul t).const_add c).mul ((tendsto_rk_ultralimit 𝒰 X).sub (tendsto_rk_ultralimit 𝒰 X'))).add_const γ)
    (tendsto_finsetSum .univ fun a _ => tendsto_finsetSum .univ fun k _ =>
      (tendsto_rk_ultralimit 𝒰 fun n => j (Y n a) ⊓ ((M k ⊔ X' n) ⊓ X n)).sub ((r a).mul (tendsto_rk_ultralimit 𝒰 X'))) fun n => by simpa [rk_bot] using (h n).gain

end FiniteCoverTheory.ApproximateModules
