import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Atlas
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Minors
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.PlaceLabels

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Grand.Limit hiding Tame
open Filter Topology Set
open Norm (Fibre Atlas Size by₁)
open scoped Matrix

variable {n N : ℕ} {x : Point n} {P : Type} [Divisors P] {Y : Tests.Space P}

def domain (n : ℕ) (y₀ : ℝ) : Set (Point n) := {x | x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧ detAt x ≠ 0 ∧ ‖yAt x‖ < y₀}

theorem isOpen_domain (y₀) : IsOpen (domain n y₀) := isOpen_iff_eventually.2 fun _ ⟨a, b, c, d⟩ => (continuous_snd.fst.continuousAt.eventually_ne a).and <|
  (continuous_snd.snd.continuousAt.eventually_ne b).and ((continuous_det.continuousAt.eventually_ne c).and ((continuousAt_y c).norm.eventually_lt_const d))

def IsSharp {F : Fibre Y} (A : Atlas n F) : Prop := ∀ (D : ℕ), ∀ ε > (0 : ℝ), ∃ C : ℕ, ∀ K ≥ 2, ∀ x ∈ A.Ω, ∀ i, Natural K i x → Within ((K * (1 + ‖x.2.1‖)) ^ D) x →
  ∀ k, Size (A.short x) 1 (by₁ (Norm.lower x i k) exteriorUnit) (K ^ C * (1 + ‖x.2.1‖) ^ (1 + ε))

namespace Labels

variable (L : Labels n P)

def fibre (hY : ∀ u, u ∈ Y.Convex ↔ IsConvex u) {H : P → ℝ} (h : IsConvex fun p => H p - L.z p) : Fibre Y where
  z := L.z
  H := H
  nonneg := L.z_nonneg
  dom := ⟨(hY _).2 (L.convex_z.dominates.mono h).1, (hY _).2 h⟩
  unit := let ⟨u, m, e⟩ := L.unit; ⟨u, (hY _).2 (.of_unit m), (hY _).2 (.of_unit (neg_mem m)), funext fun p => (e p).symm⟩
  closed h := (hY _).2 <| .of_limit fun ε p => by
    obtain ⟨S, s⟩ := L.convex_z.exists_size
    have := s.nonneg
    obtain ⟨v, c, l⟩ := h (ε / (S + 1)) (by positivity)
    exact ⟨v, (hY _).1 c, fun q => (l q).trans (by grw [(s.mono (le_add_of_nonneg_right zero_le_one)).le q]; exact le_of_eq (by field_simp))⟩

structure IsAtlas {F : Fibre Y} (A : Atlas n F) (N : ℕ) (κ : L.Cell) (y₀ : ℝ) : Prop where
  group : A.Γ = congruence n N
  labels : A.At = L.Lies N κ
  domain : A.Ω = domain n y₀
  crude : A.WeakAtlasBound y₀
  sharp : IsSharp A
  base : ∃ C : ℕ, ∀ K ≥ 2, ∀ x ∈ A.Ω, ‖detAt x‖⁻¹ ≤ K → ‖detAt x‖ ≤ K → ∀ e, Size (A.short x) 1 (by₁ (dy x e) exteriorUnit) (K ^ C)

theorem exists_atlas [NeZero n] : ∃ y₀ > 0, ∀ᶠ H in large P, ∀ {Y : Tests.Space P} (F : Fibre Y), (∀ u, u ∈ Y.Convex ↔ IsConvex u) → F.z = L.z → F.H = H →
    ∀ N ≥ 3, ∀ κ, ∃ A : Atlas n F, L.IsAtlas A N κ y₀ := by
  obtain ⟨y₁, p₁, lifts⟩ := L.eventually_lifts
  obtain ⟨y₂, p₂, flat⟩ := L.eventually_flat
  obtain ⟨y₃, p₃, c, crude⟩ := L.eventually_frame_covectors_pow
  obtain ⟨y₄, p₄, sharp⟩ := L.eventually_sharp
  obtain ⟨y₅, p₅, c', base⟩ := L.eventually_base
  obtain ⟨y₀, y0, l₁, l₂, l₃, l₄, l₅⟩ : ∃ y₀ > 0, y₀ ≤ y₁ ∧ y₀ ≤ y₂ ∧ y₀ ≤ y₃ ∧ y₀ ≤ y₄ ∧ y₀ ≤ y₅ := ⟨_, lt_min (lt_min p₁ p₂) (lt_min p₃ (lt_min p₄ p₅)), by simp⟩
  refine ⟨y₀, y0, ?_⟩
  filter_upwards [lifts, flat, crude, sharp, base] with H lifts flat crude sharp base Y F hY ez eH N N3 κ
  have charts {x} (m : x ∈ Polar.domain n y₀) := lifts F hY ez eH x m.1 m.2.2.1 (m.2.2.2.le.trans l₁)
  subst eH
  let A : Atlas n F :=
    { Γ := congruence n N
      discrete R := let ⟨s, _, h⟩ := (count_congruence n N).choose_spec _ (le_max_left 2 R)
        (s.finite_toSet.image (·.1)).subset fun γ m => ⟨⟨γ, m.1⟩, h _ fun i k => le_max_of_le_right (m.2 i k), rfl⟩
      At := L.Lies N κ
      same := Lies.same (by omega)
      Ω := Polar.domain n y₀
      isOpen := isOpen_domain y₀
      ne m := ⟨m.1, m.2.1, m.2.2.1⟩
      coord := fun h inv ⟨K, sub, compact, supp⟩ => (exists_coord hY N3 h inv compact (fun _ m => ⟨(sub m).1, (sub m).2.1, charts (sub m)⟩) supp).imp
        fun _ k => ⟨k.1, k.2.1, fun p _ => k.2.2 p⟩
      flat {x} h m zero ε ε0 :=
        have s : ContDiffAt ℝ 2 h.1 x := h.2.1.contDiffAt.of_le (by norm_cast)
        Loc.cover hY (charts m) m.1 m.2.1 m.2.2.1 (fun _ c d e y => congrArg (_ * ·) (h.2.2 c d e y))
          (ez ▸ flat x m.1 m.2.1 m.2.2.1 (m.2.2.2.le.trans l₂) 0 _ (weight_zero h.2.2) s (Unit.flatJet_of_hessian (weight_zero h.2.2) s m.1 zero) ε ε0) }
  have short {x} (m : x ∈ Polar.domain n y₀) : L.covectors F.H x ⊆ A.short x := fun _ ⟨s, f, loc, e⟩ =>
    ⟨s, f, Loc.cover hY (charts m) m.1 m.2.1 m.2.2.1 (fun _ c d e y => by simp only [f.2.2 c d e y]) (loc.congr fun _ _ => by rw [ez]; ring), e⟩
  obtain ⟨C, hC⟩ := pol fun R => (n * R) ^ c
  refine ⟨A, rfl, rfl, rfl, ⟨count_congruence n N, fun a b c d => ⟨a, b, c, d⟩, C, fun R x m b => (exists_norm_eq x.2.1).imp fun i top => ?_⟩,
    fun D ε ε0 => (sharp D ε ε0).imp fun C h K K2 x m i nat w k => (h K K2 x i nat w (m.2.2.2.trans_le l₄) k).mono (short m),
    c', fun K K2 x m a b e => (base K K2 x m.1 m.2.1 m.2.2.1 (m.2.2.2.le.trans l₅) a b e).mono (short m)⟩
  have R2 := b.two
  have le : R ≤ n * R := le_mul_of_one_le_left (by linarith) (by exact_mod_cast NeZero.one_le)
  have f := crude _ (R2.trans le) x (within_of_inv (b.norm.trans le) b.det (fun i => by grw [(pi_norm_le_iff_of_nonneg (by linarith)).2 (b.inv i)])
    (by grw [← le, ← b.p, mul_inv_cancel₀ (by linarith)])) (le_trans (by gcongr) b.α) (m.2.2.2.le.trans l₃) i top
  exact ⟨f.ne, by positivity, fun k => size_mono ((f.size k).mono (short m))
    (mul_le_mul_of_nonneg_left (hC R R2) (by obtain (_ | _) | _ | _ := k <;> simp [Norm.unitOf]))⟩

end Labels

end FormsAsCovers.Infinity.Polar
