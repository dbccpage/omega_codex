import Gln.GaussianModel.AllRanks.ShtukaField.ChangeOfBasis
import Gln.GaussianModel.AllRanks.Heights.Pencil.MonomialModel

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Matrix Far
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} [HasField n] {ε : ℝ} {P : (Fin n → Qbar) → Prop}

theorem FarPoint.leastCount_le (x : FarPoint n) (t : FarTest L n) (m : x.α ∈ linearAt x.g) : leastCount W t x.g ≤ x.count W t :=
  ciInf_le (f := fun α : linearAt x.g => FarPoint.count W ⟨x.g, α⟩ t) ⟨0, Set.forall_mem_range.2 fun _ => t.value_nonneg ..⟩ ⟨x.α, m⟩

namespace Far

def LineOpen (P : (Fin n → Qbar) → Prop) : Prop := ∀ α, P α → ∀ β, ∀ᶠ c : Qbar in cofinite, P (α + c • β)

def directions (g : GL (Fin n) 𝔸) : Filter (Fin n → Qbar) where
  sets := {s | ∃ P, LineOpen P ∧ (∃ α ∈ linearAt g, P α) ∧ ∀ α ∈ linearAt g, P α → α ∈ s}
  univ_sets := ⟨fun _ => True, by simp [LineOpen], ⟨0, zero_mem _, trivial⟩, by simp⟩
  sets_of_superset := fun ⟨P, o, e, h⟩ l => ⟨P, o, e, fun α m a => l (h α m a)⟩
  inter_sets := fun ⟨P, o, ⟨α, m, a⟩, h⟩ ⟨P', o', ⟨β, m', b⟩, h'⟩ => by
    obtain ⟨c, x, y⟩ := ((o α a (β - α)).and ((sub_left_injective (b := 1)).tendsto_cofinite.eventually (o' β b (β - α)))).exists
    exact ⟨fun α => P α ∧ P' α, fun α a β => (o α a.1 β).and (o' α a.2 β),
      ⟨_, add_mem m (Submodule.smul_mem _ c (sub_mem m' m)), x, by convert y using 1; module⟩, fun α m => And.imp (h α m) (h' α m)⟩

variable {g : GL (Fin n) 𝔸}

theorem LineOpen.eventually (o : LineOpen P) {α} (m : α ∈ linearAt g) (a : P α) : ∀ᶠ α in directions g, P α := ⟨P, o, ⟨α, m, a⟩, fun _ _ => id⟩

theorem directions_mem (g : GL (Fin n) 𝔸) : ∀ᶠ α in directions g, α ∈ linearAt g :=
  ⟨fun _ => True, by simp [LineOpen], ⟨0, zero_mem _, trivial⟩, fun _ m _ => m⟩

theorem directions_isLinear (s : IsStable g) : ∀ᶠ α in directions g, FarPoint.IsLinear ⟨g, α⟩ := (directions_mem g).mono fun _ m => ⟨s, m⟩

theorem directions_congr {h : GL (Fin n) 𝔸} (e : linearAt g = linearAt h) : directions g = directions h := by simp only [directions, e]

@[simp] theorem directions_shrink (X : ℝ) : directions (shrink n X) = directions 1 := directions_congr (linearAt_shrink X)

theorem exists_int (h : ∀ᶠ α in directions g, P α) : ∃ α, P (intDir α) := by
  obtain ⟨Q, o, ⟨α, m, e⟩, l⟩ := h
  obtain ⟨B, mem, span, -⟩ := exists_basis_linearAt g
  have (F : Finset (Fin (frank n))) : ∃ a : _ → Qbar, Q (∑ i, a i • intDir (B i)) ∧ ∀ i ∈ F, ∃ m : ℤ, m = a i := by
    induction F using Finset.induction with
    | empty => obtain ⟨a, rfl⟩ := span α m; exact ⟨a, e, by simp⟩
    | insert i F new ih =>
      obtain ⟨a, q, h⟩ := ih
      obtain ⟨m, b⟩ := (((sub_left_injective (b := a i)).comp Int.cast_injective).tendsto_cofinite.eventually (o _ q (intDir (B i)))).exists
      exact ⟨a + Pi.single i (m - a i), by simpa [add_smul, Finset.sum_add_distrib, Pi.single_apply] using b,
        Finset.forall_mem_insert .. |>.2 ⟨⟨m, by simp⟩, fun j k => by simpa [ne_of_mem_of_not_mem k new] using h j k⟩⟩
  obtain ⟨a, q, h⟩ := this .univ
  choose m e using fun i => h i (Finset.mem_univ i)
  refine ⟨∑ i, m i • B i, ?_⟩
  convert show P _ from l _ (sum_mem fun i _ => Submodule.smul_mem _ _ (mem i)) q
  ext j; simp [intDir, ← e]

instance : (directions g).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ h => let ⟨_, m⟩ := exists_int h; ⟨_, m⟩

theorem lineOpen_count_lt (t : FarTest L n) (g : GL (Fin n) 𝔸) (r : ℝ) : LineOpen fun α => FarPoint.count W ⟨g, α⟩ t < r := fun α a β => by
  have e (c : Qbar) : FarPoint.site ⟨g, α + c • β⟩ = fun v => FarPoint.site ⟨g, α⟩ v + c * FarPoint.site ⟨g, β⟩ v := by
    ext; simp [FarPoint.site, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  filter_upwards [Pencil.eventually_countAt_lt (fun s => (levels W).frame (t.kind (t.frame s) * density g))
    (fun s => have p := mul_pos (t.kind (t.frame s)).2 (density_pos g); ((levels W).scale_width p).symm ▸ p) t.frame ((constants L).incl t.coeff)
    (fun s => (t.label s).2 / t.kind (t.frame s)) (fun s => vectors g (t.label s).1) (fun _ => FarPoint.site ⟨g, α⟩) (fun _ => FarPoint.site ⟨g, β⟩)
    (fun s v => (t.label s).1 (address g v) / (t.kind (t.frame s) * density g)) (sub_pos.2 a)] with c h
  have := h 0
  unfold FarPoint.count RankTest.value Layout.kernels FarPoint.model FarPoint.frame at this ⊢
  simp only [Pencil.countAt, zero_mul, add_zero, add_sub_cancel] at this
  simpa only [e] using this

theorem directions_count_lt (t : FarTest L n) (g : GL (Fin n) 𝔸) (p : 0 < ε) : ∀ᶠ α in directions g, FarPoint.count W ⟨g, α⟩ t < leastCount W t g + ε :=
  (exists_lt_of_ciInf_lt (lt_add_of_pos_right (leastCount W t g) p)).elim fun α => (lineOpen_count_lt W t g _).eventually α.2

theorem directions_site_ne (g : GL (Fin n) 𝔸) {t} (z : t ≠ 0) : ∀ᶠ α in directions g, FarPoint.site ⟨g, α⟩ t ≠ 0 := by
  obtain ⟨B, mem, -, inj⟩ := exists_basis_linearAt g
  obtain ⟨i, z⟩ := inj t z
  refine LineOpen.eventually (P := fun α => FarPoint.site ⟨g, α⟩ t ≠ 0) (fun α a β => ?_) (mem i) z
  filter_upwards [eventually_cofinite_ne (-FarPoint.site ⟨g, α⟩ t / FarPoint.site ⟨g, β⟩ t)] with c h
  have : FarPoint.site ⟨g, α + c • β⟩ t = FarPoint.site ⟨g, α⟩ t + c * FarPoint.site ⟨g, β⟩ t := by
    simp [FarPoint.site, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  grind

theorem directions_injOn (g : GL (Fin n) 𝔸) {S : Set (Fin n → ℚ)} (f : S.Finite) : ∀ᶠ α in directions g, S.InjOn (FarPoint.site ⟨g, α⟩) :=
  f.eventually_all.2 fun s _ => f.eventually_all.2 fun t _ => (eventually_imp_distrib_left.2 (directions_site_ne g (t := s - t))).mono fun α h => by
    simpa [FarPoint.site_sub, sub_eq_zero, not_imp_not] using h

theorem exists_int_direction {I : Type*} [Finite I] (t : I → FarTest L n) (g : GL (Fin n) 𝔸) {K : Set (Fin n → 𝔸)} (c : IsCompact K) (p : 0 < ε) :
    ∃ α, intDir α ∈ linearAt g ∧ Set.InjOn (FarPoint.site ⟨g, intDir α⟩) (address g ⁻¹' K) ∧ ∀ i, FarPoint.count W ⟨g, intDir α⟩ (t i) ≤ leastCount W (t i) g + ε :=
  exists_int ((directions_mem g).and ((directions_injOn g (finite_address g c)).and (eventually_all.2 fun i => (directions_count_lt W (t i) g p).mono fun _ => le_of_lt)))

end Far
end Grand
