import Gln.ArtinConjecture.AllFields.EveryField.Operators.MayerVietoris.AdelicDomains
import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.CosetCount
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.RationalPoints
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter Function Topology
namespace ArtinAllFields.EF.Op.Tm
open Ch ArtinAllFields.Cx
open Kron (IsTest IsDist)
open Lc (IsSch)
variable {p j a b N n : ℕ} [Fact p.Prime] {k K L L' B : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [CommRing B]

theorem rad_add (w w' : Matrix (Fin a) (Fin b) B) : Op.rad (w + w') = Op.rad w * Op.rad w' := Units.ext (by simp [Op.rad, tri_mul, add_comm])

theorem inv_tri (c : B) (l : SquareMatrix₁₃ a B × SquareMatrix₁₃ b B) (w) :
    (c • (tri l w - 1) + 1)⁻¹ = 0 ∨ ∃ w', (c • (tri l w - 1) + 1)⁻¹ = tri ((c • (l.1 - 1) + 1)⁻¹, (c • (l.2 - 1) + 1)⁻¹) w' := by
  have : c • (tri l w - 1) + 1 = tri (c • (l.1 - 1) + 1, c • (l.2 - 1) + 1) (c • w) := by
    rw [← tri_one, show tri l w - tri 1 0 = tri (l - 1) w from sub_eq_of_eq_add (by simp only [tri_add, sub_add_cancel, add_zero]), tri_smul, tri_add, add_zero]; rfl
  rw [this]
  generalize c • (l.1 - 1) + 1 = x, c • (l.2 - 1) + 1 = y, c • w = w
  refine (em' _).imp (nonsing_inv_apply_not_isUnit _) fun u => ⟨-(x⁻¹ * (w * y⁻¹)), inv_eq_right_inv ?_⟩
  simp only [det_tri, IsUnit.mul_iff] at u
  simp [tri_mul, u, Prod.mk_one_one, tri_one]

variable {l : Mat K a a × Mat K b b} {w : Matrix (Fin a) (Fin b) (Af K)} {Y : Set (Mat K (a + b) (a + b))}

theorem near_tri {T : Set (Pl K)} {U₁ U₂ U} (h₁ : Near T U₁ l.1) (h₂ : Near T U₂ l.2) (h : ∀ x ∈ U₁, ∀ y ∈ U₂, ∀ w, tri (x, y) w ∈ U) : Near T U (tri l w) := by
  have d : DenseRange (algebraMap K (Af K)) := fun x => mem_closure_of_tendsto (b := comap (algebraMap K _) (𝓝 x)) tendsto_comap (.of_forall Set.mem_range_self)
  have d : DenseRange fun w : Matrix (Fin a) (Fin b) K => w.map (algebraMap K (Af K)) := .piMap fun _ => .piMap fun _ => d
  have := Set.mk_mem_prod (Set.mk_mem_prod h₁ h₂) (map_mem_closure (continuous_const_smul (idem T)) (d w) (Set.mapsTo_image ..))
  rw [← closure_prod_eq, ← closure_prod_eq] at this
  rw [Near, tri_smul]
  have key {t} := map_mem_closure (t := t) continuous_tri this
  refine key ?_
  rintro ⟨⟨_, _⟩, _⟩ ⟨⟨⟨x, m, rfl⟩, y, m', rfl⟩, _, ⟨w, rfl⟩, rfl⟩
  exact ⟨_, h x m y m' w, by simp only [tri_map, tri_smul]; rfl⟩

theorem bad_tri {E : Set (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)} {U₁ U₂} (e : Submodule.span k E = .prod U₁ U₂) :
    (Has p j U₁ l.1 → Has p j U₂ l.2 → Has p j (above k E) (tri l w)) ∧ (Kills j U₁ l.1 → Kills j U₂ l.2 → Kills j (above k E) (tri l w)) := by
  refine ⟨fun h₁ h₂ => near_tri h₁ h₂ fun x m y m' w => mem_above.2 ⟨(x, y), e.ge ⟨m, m'⟩, w, rfl⟩, fun h₁ h₂ => ?_⟩
  obtain z | ⟨w', z⟩ := inv_tri (idem (wild j K)) l w <;> rw [Kills, z]
  · exact subset_closure ⟨0, by simp, by simp⟩
  refine near_tri h₁ h₂ fun x m y m' w _ h => ?_
  obtain ⟨z, s, w', rfl⟩ := mem_above.1 h
  have tr (l : SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) (w) : (tri l w).trace = l.1.trace + l.2.trace := by simp [trace, Fin.sum_univ_add, tri, blk]
  simp [tri_mul, tr, m _ (e.le s).1, m' _ (e.le s).2]

variable (p j) in
def fine (e : Module.Basis L k (SquareMatrix₁₃ N K)) : Set (Mat K N N) :=
  {y ∈ dom p j K N | ∀ T, T ≠ ∅ → T ≠ .univ → ¬ Has p j (.span k (e '' T)) y ∧ ¬ Kills j (.span k (e '' T)) y}

theorem exists_steps {X V : Type} [TopologicalSpace X] [T2Space X] [AddCommGroup V] {O : Set X} {f : X → V} (h : IsSch O f) :
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → Set X) (x : ι → X), (∀ i, IsTest O (A i)) ∧
    ∀ μ : Set X → B, IsDist O μ → ∀ φ : V → B, φ 0 = 0 → (integ μ fun y => φ (f y)) = ∑ i, μ (A i) * φ (f (x i)) := by
  choose x e using fun v : h.finite.toFinset.erase 0 => h.finite.mem_toFinset.1 (Finset.mem_of_mem_erase v.2)
  refine ⟨_, inferInstance, _, x, fun v => h.fibre (Finset.ne_of_mem_erase v.2), fun μ d φ z => ?_⟩
  rw [Lc.integ_comp d h φ z, ← Finset.sum_erase (a := 0) _ (by simp [z]), ← Finset.sum_coe_sort]
  simp only [e, smul_eq_mul]

variable (B n) in
theorem exists_boxes (e₁ : Module.Basis L k (SquareMatrix₁₃ a K)) (e₂ : Module.Basis L' k (SquareMatrix₁₃ b K)) (t : IsTest (dom p j K _) Y) (g : ∀ U ∈ inner k (e₁.prod e₂), GoodOn p j U Y) :
    ∃ (ι : Type) (_ : Fintype ι) (Y₁ : ι → Set _) (Y₂ : ι → Set _) (c : ι → B), (∀ i, IsTest (fine p j e₁) (Y₁ i)) ∧ (∀ i, IsTest (fine p j e₂) (Y₂ i)) ∧
    ∀ (μ : _ → B) (ν : _ → B), IsDist (dom p j K a) μ → IsDist (dom p j K b) ν →
      (integ μ fun y₁ => integ ν fun y₂ => (tameTerm p n Y (y₁, y₂) : B)) = ∑ i, μ (Y₁ i) * (ν (Y₂ i) * c i) := by
  have cp := t.compact.image (f := dg (Af K) a b) ((continuous_id.matrix_submatrix _ _).prodMk (continuous_id.matrix_submatrix _ _))
  have su {l} (h : tameTerm p n Y l ≠ 0) : l ∈ dg _ a b '' Y ∧ l.1 ∈ fine p j e₁ ∧ l.2 ∈ fine p j e₂ := by
    obtain ⟨w, m⟩ : ∃ w, tri l w ∈ Y := by_contra fun z => h (finsum_eq_zero_of_forall_eq_zero fun _ => Set.indicator_of_notMem (not_exists.1 z _) _)
    obtain ⟨d, v, nv, d'⟩ := t.sub m
    simp only [det_tri, map_mul, mul_ne_zero_iff] at d d'
    have key (T₁ T₂) := bad_tri (p := p) (j := j) (l := l) (w := w) (E := e₁.prod e₂ '' {x | x.elim (· ∈ T₁) (· ∈ T₂)}) (U₁ := .span k (e₁ '' T₁))
      (U₂ := .span k (e₂ '' T₂)) (by ext; simp only [Submodule.mem_prod, Module.Basis.mem_span_image]; simp [Set.subset_def])
    have g {T : Set _} (x y) (h : x ∈ T) (h' : y ∉ T) := g _ ⟨T, Set.Nonempty.ne_empty ⟨x, h⟩, fun e => h' (e ▸ trivial), rfl⟩ _ m
    refine ⟨⟨_, m, diagonalBlocks_blockTriangular ..⟩, ⟨⟨fun v m => (d v m).1, v, nv, d'.1⟩, ?_⟩, ⟨fun v m => (d v m).2, v, nv, d'.2⟩, ?_⟩ <;>
      simp only [← Set.nonempty_iff_ne_empty, Set.ne_univ_iff_exists_notMem] <;> rintro T ⟨x, hx⟩ ⟨y, hy⟩
    · exact ⟨fun h => absurd ((key T .univ).1 h (MayerVietoris₅.near_mono (by simp) MayerVietoris₅.near_univ)) (g (.inl x) (.inl y) hx hy).1,
        fun h => absurd ((key T ∅).2 h (by simpa using MayerVietoris₅.kills_bot)) (g (.inl x) (.inl y) hx hy).2⟩
    · exact ⟨fun h => absurd ((key .univ T).1 (MayerVietoris₅.near_mono (by simp) MayerVietoris₅.near_univ) h) (g (.inr x) (.inr y) hx hy).1,
        fun h => absurd ((key ∅ T).2 (by simpa using MayerVietoris₅.kills_bot) h) (g (.inr x) (.inr y) hx hy).2⟩
  have per : ∀ᶠ l in 𝓝 0, Periodic (tameTerm p n Y) l := by
    obtain ⟨V, v, le⟩ := compact_open_separated_add_right t.compact t.isOpen le_rfl
    have c : Continuous fun l : Mat K a a × Mat K b b => tri l 0 := continuous_tri.comp (.prodMk_left 0)
    filter_upwards [c.tendsto' 0 0 tri_zero v, c.neg.tendsto' 0 0 (by simp) v] with l m m' x
    have this (y) : y + tri l 0 ∈ Y ↔ y ∈ Y := ⟨fun h => le ⟨_, h, _, m', by simp⟩, fun h => le ⟨_, h, _, m, rfl⟩⟩
    exact congrArg (cosetSum _) (funext fun w => if_congr (by rw [← this (tri x _), tri_add, add_zero]) rfl rfl)
  have s₁ : IsSch (fine p j e₁) fun x y => tameTerm p n Y (x, y) :=
    ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ((Continuous.tendsto' (f := fun z => (z - x, 0)) (by fun_prop) x 0 (by simp)).eventually per).mono
      fun z h => funext fun y => by simpa using h (x, y),
    .of_support_subset_isCompact (cp.image continuous_fst) fun x h => (ne_iff.1 h).elim fun y h => ⟨_, (su h).1, rfl⟩, fun x h => (ne_iff.1 h).elim fun y h => (su h).2.1⟩
  have s₂ (x) : IsSch (fine p j e₂) fun y => tameTerm p n Y (x, y) :=
    ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ((Continuous.tendsto' (f := fun z => (0, z - y)) (by fun_prop) y 0 (by simp)).eventually per).mono
      fun z h => by simpa using h (x, y), .of_support_subset_isCompact (cp.image continuous_snd) fun y h => ⟨_, (su h).1, rfl⟩, fun y h => (su h).2.2⟩
  obtain ⟨ι, _, A, x, tA, eA⟩ := exists_steps (B := B) s₁
  choose ι' _ A' y tA' eA' using fun i => exists_steps (B := B) (s₂ (x i))
  refine ⟨Σ i, ι' i, inferInstance, _, _, fun i => tameTerm p n Y (x i.1, y i.1 i.2), (tA ·.1), fun i => tA' i.1 i.2, fun μ ν d d' => ?_⟩
  have res {N L μ} (e : Module.Basis L k (SquareMatrix₁₃ N K)) (d : IsDist (M := B) (dom p j K N) μ) : IsDist (fine p j e) μ := fun _ _ t t' =>
    d _ _ ⟨t.1, t.2, fun _ h => (t.3 h).1⟩ ⟨t'.1, t'.2, fun _ h => (t'.3 h).1⟩
  rw [Fintype.sum_sigma, eA μ (res _ d) (fun f => integ ν fun y => (f y : B)) (by simpa using Lc.integ_zero (W := B) d'.empty)]
  exact Fintype.sum_congr _ _ fun i => by rw [eA' i ν (res _ d') Int.cast Int.cast_zero, Finset.mul_sum]

theorem big_move {O} (t : IsTest O Y) : ∀ᶠ n in big p, ∀ w ∈ lt K a b n, move (wild p K)ᶜ (1, Op.rad w) '' Y = Y := by
  have c : Continuous fun z : Matrix (Fin a) (Fin b) (Af K) × Mat K (a + b) (a + b) => tri 1 z.1 * z.2 :=
    (continuous_tri.comp (continuous_const.prodMk continuous_fst)).mul continuous_snd
  have : ∀ᶠ w in 𝓝 0, ∀ y ∈ Y, tri 1 w * y ∈ Y := t.compact.eventually_forall_of_forall_eventually fun y m =>
    c.tendsto' (0, y) y (by simp [tri_one]) (t.isOpen.mem_nhds m)
  filter_upwards [KernelFaces.eventually_big this] with n h
  have key {w} (m : w ∈ lt K a b n) (y) (hy : y ∈ Y) : move (wild p K)ᶜ (1, Op.rad w) y ∈ Y := by
    choose x e using mem_lt.1 m
    convert h.2 (.of fun r c => algebraMap K _ (x r c)) (fun r c => fun v => v.coe_mem_adicCompletionIntegers (K := K) (x r c)) y hy using 1
    rw [MayerVietoris₅.move_eq, inv_one, map_one, Units.val_one, mul_one, ← smul_mul_assoc, ← smul_one_mul _ y, ← add_mul, ← tri_one,
      show (rat (Op.rad w)).val = _ from tri_map 1 w (algebraMap K (Af K)), tri_smul, tri_smul, tri_add, smul_zero, add_zero]
    refine congrArg₂ (fun l w => tri l (idem (wild p K)ᶜ • w) * y) ?_ (Matrix.ext fun r c => by simp [e])
    simp [Prod.mk_one_one, ← add_smul, Lc.idem_compl]
  have z : Op.rad (0 : Matrix (Fin a) (Fin b) K) = 1 := Units.ext tri_one
  exact fun w m => (Set.image_subset_iff.2 (key m)).antisymm fun y hy => ⟨_, key (neg_mem m) y hy, by simp [← MayerVietoris₅.move_mul, ← rad_add, z, Prod.mk_one_one, MayerVietoris₅.move_one]⟩

end ArtinAllFields.EF.Op.Tm
