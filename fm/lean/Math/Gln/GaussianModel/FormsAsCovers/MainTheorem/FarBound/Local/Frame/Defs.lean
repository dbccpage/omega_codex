import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.LatticeRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LatticeLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.SectionLimits

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Diagonal Diagonal.Seeds
open scoped Pointwise

section

variable {K E α : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} (Y : Variety K E d) {D D' : Val E → ℝ}

theorem tendsto_mul {l : Filter α} {a b : α → Y.F} (h : Tendsto (fun i => {a i}) l (Y.sections D)) (k : Tendsto (fun i => {b i}) l (Y.sections D')) :
    Tendsto (fun i => {a i * b i}) l (Y.sections (D + D')) := by
  refine Tendsto.comp (g := fun p : Y.F × Y.F => ({p.1 * p.2} : Set Y.F)) (tendsto_of_seq_tendsto fun p t => ?_)
    ((tendsto_comap_iff (g := fun a : Y.F => ({a} : Set Y.F)).2 h).prodMk (tendsto_comap_iff (g := fun a : Y.F => ({a} : Set Y.F)).2 k))
  refine fun U m => by_contra fun no => ?_
  obtain ⟨f, mono, out⟩ := extraction_of_frequently_atTop (not_eventually.1 no)
  replace t := (t.comp mono.tendsto_atTop).mono_left Nat.hyperfilter_le_atTop
  have x := Y.mk_mem_iff.2 (tendsto_comap_iff.1 t.fst)
  have y := Y.mk_mem_iff.2 (tendsto_comap_iff.1 t.snd)
  have : UltraPower.mk late ((fun n => (p (f n)).1) * fun n => (p (f n)).2) ∈ Y.𝒜 (D + D') := fun R ξ m => by
    rw [map_mul, mul_smul, add_assoc]; exact x _ _ (y R ξ m)
  exact let ⟨n, i⟩ := ((Y.mk_mem_iff.1 this).eventually_mem m).exists; out n i

end

variable {P V : Type} [Divisors P] {d : ℕ} {X : Model P d} (B : Fibration X)

def degrees : Degrees (UltraPower X.k tripleUltrafilter) (UltraPower B.Ω tripleUltrafilter) where
  sec b := {φ | ∃ p : ℕ × ℕ × ℕ → B.Ω, Tendsto (fun q => ({p q} : Set B.Ω)) tripleUltrafilter (B.chart.variety.sections ((b : ℝ) • B.cube)) ∧ .mk tripleUltrafilter p = φ}
  const b := (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun c => ⟨_, fun U m => mem_map.2 <| Eventually.of_forall fun q => by
    have one := B.chart.variety.one_mem_sections (B.chart.variety.sections_mono (a := 0) (smul_nonneg b.cast_nonneg
      (Finset.sum_nonneg fun _ _ _ => le_max_right ..)) (B.chart.variety.eventually_span m))
    refine one 1 _ (finite_singleton _) ?_
    simpa using Submodule.smul_mem _ (MulOpposite.op (c q)) (Submodule.subset_span (s := (1 : Set B.Ω)) rfl), (emb_mk c).symm⟩
  mul := fun ⟨a, h, e⟩ ⟨b, k, f⟩ => ⟨a * b, by rw [Nat.cast_add, add_smul]; exact tendsto_mul B.chart.variety h k, by rw [map_mul, e, f]⟩
  copy γ := fun ⟨p, h, e⟩ =>
    ⟨(γ • p ·), fun _ m => (h.eventually (Free.eventually_copy m)).mono fun _ h => by simpa using h γ, by simp [← e, UltraPower.smul_mk]⟩

variable [Fintype V] (deg : V → P → ℝ)

abbrev Rows := (degrees B).Frame fun v w => secs X (deg w - deg v)

variable {B deg} (F : Rows B deg)

structure Rows.IsTrue (ρ : (P → ℝ) → ℝ) : Prop where
  mul_base (v w s x) : F.act v w (s * twice (emb B.Ω X.F) x) = F.act v w s * ev (raise x)
  base_mul {v w s} (x) : s ∈ secs X (deg w - deg v) → F.act v w (twice (emb B.Ω X.F) x * s) = ev (raise x) * F.act v w s
  lies {v w s T} : s ∈ secs X (deg w - deg v) → Lies T s → Lies (F.S ∪ TestsBoundedBy.even '' T) (F.act v w s)
  rank (v) : ‖F.act v v 1‖ = ρ (deg v) / ∑ w, ρ (deg w)
  le_norm {v w s} : s ∈ secs X (deg w - deg v) → ‖s‖ * ‖F.act v v 1‖ ≤ ‖F.act v w s‖
  calm {u v w a y x} : (0, x) ∈ F.graph u v w a y → ‖x‖ ≤ ‖y‖ * ‖F.act w w 1‖

variable (B) in
structure HasFrames (ρ : (P → ℝ) → ℝ) : Prop where
  mono {D D'} : IsConvex D' → D ≤ D' → ρ D ≤ ρ D'
  pos {D} : IsConvex D → 0 ≤ D → 0 < ρ D
  frame {V : Type} [Fintype V] {deg : V → P → ℝ} : (∀ v, IsConvex (deg v)) → (∃ v, 0 ≤ deg v) → ∃ F : Rows B deg, F.IsTrue ρ

end FormsAsCovers.Summit.Far
