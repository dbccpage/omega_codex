import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.PolarisedConstruction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.RowHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.KernelAdmissibility
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.ScalarAgreement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.Flat

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Supply

open Filter GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit _root_.FormsAsCovers.Summit.Main Diagonal
open Grand.Variety hiding Term

variable {G : Given} {C : Choices G} {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → FormsAsCovers.Cover.Model.Special G.n) → P → P} {c : P → Chain (Graph.base G.n)} {atlas : C.chained.counted.Atlas}
  {small : C.target.square.full.source.Small} {R : Seeded C.o ι C.𝓖 X X₀ turn c} {t : ℚ} {H Z : P → ℝ}

theorem exchange_hypotheses {V} (T : R.Thin V) (p : 0 < t) : KernelExchangeHypotheses (T.flowed p) :=
  have nonneg {D} (m : D ∈ R.map.base.cone) : 0 ≤ D := (True.Footed.mem_cone.1 m).2
  have : IsDirectedOrder R.map.base.cone := ⟨fun a b => ⟨a + b, le_add_of_nonneg_right (a := a.1) (nonneg b.2), le_add_of_nonneg_left (a := b.1) (nonneg a.2)⟩⟩
  ⟨mod_cast p, R.shares, nonneg, atTop_neBot, _, R.flow_over_base.spans⟩

variable (S : R.Stands atlas small)

abbrev torus : Torus (reached atlas) X := ((torusOf atlas).map S.upon.toHom).map R.along.hom

theorem agrees {V} (T : R.Thin V) (p : 0 < t) {N : Native X} (M : N.Limit) (φ) (m : φ ∈ linearExponents atlas small) : Double.Agrees M (T.flowed p) (Double.monomial (torus S) φ) :=
  let ⟨a, e⟩ := S.upon.small φ m
  Double.over_limit T p M (Subring.subset_closure ⟨_, ⟨(torus S).fixed φ, _, (R.along.emb_low a).trans (congrArg _ e)⟩, rfl⟩)

set_option maxHeartbeats 800000 in
theorem exists_ground {T : Steady.Strip (linearExponents atlas small)} {F : Steady.Foot T (torusOf atlas)} (flat : Boxes.Flattens F.A) (slow : IsConvex H ∧ IsLarge H)
    (mem : Z ∈ R.map.base.cone) (deep : ∃ x : ℝ, R.size ≤ x • Z) : ∃ ν C₀, Ground F (S.link ⊤) (torus S) H Z (R.along.up 0 1) R.map.base ν C₀ := by
  obtain ⟨⟨ν, first, second, le⟩, x, low⟩ := And.intro flat deep
  have nonneg {D} (m : D ∈ R.map.base.cone) : 0 ≤ D := (True.Footed.mem_cone.1 m).2
  have base ⦃D⦄ (cv : IsConvex D) (z : 0 ≤ D) : (S.link ⊤).pull D ∈ R.map.base.cone := True.Footed.mem_cone.2 ⟨S.comes cv, (map_zero (S.link ⊤).pull).ge.trans ((S.link ⊤).mono z)⟩
  have tips := nonneg (Second.lines_mem (R := R) zero_le_one)
  have eq : (S.link ⊤).pull majorant + R.along.up 0 1 = R.size := funext fun p => by
    rw [S.size, Pi.add_apply, show R.along.up 0 1 p = ∑ i, |R.along.υ i p| by simp [Lined.up]]; rfl
  obtain ⟨n, top⟩ : ∃ n : ℝ, Z ≤ n • R.size := let ⟨u, cv, e⟩ := mem
    (Pairing.eventually_le_majorant cv.1).exists.elim fun _ top => ⟨_, e.ge.trans ((R.map.isPull.monotone top).trans_eq (R.map.pull_linear _ u _).2)⟩
  obtain ⟨C₀, big⟩ := exists_nat_ge (max n x)
  refine ⟨ν, C₀, nonneg, fun _ => rfl, base, slow, ⟨mem, tips⟩, ⟨⟨first, second⟩, le⟩, ?_, ?_⟩ <;> rw [← Nat.cast_smul_eq_nsmul ℝ]
  · exact (eq ▸ top).trans (smul_le_smul_of_nonneg_right (le_of_max_le_left big) (add_nonneg (nonneg (base Divisors.majorant_mem (Divisors.majorant_pos · |>.le))) tips))
  exact ((le_add_of_nonneg_right tips).trans (eq.trans_le low)).trans (smul_le_smul_of_nonneg_right (le_of_max_le_right big) (nonneg mem))

end FormsAsCovers.Summit.Far.Supply
