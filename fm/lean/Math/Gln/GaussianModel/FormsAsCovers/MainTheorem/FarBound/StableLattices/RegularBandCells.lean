import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.CompatibilityPreserved

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Tests.Filtration Robustness.Ranks
open GaussianFoundations.Laurent (OpField)
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Lift (Frac numbers)
open scoped Grand.GradedComplexes
open Grand.GradedComplexes (Kills)
open Grand.Limit (IsConvex)
open Lift (huge huge_pos lean partAlongDirection)
open Lift.Wider (Walled gap Bonds)
open Far.Scales (Lies)
open FormsAsCovers.Bound.Flat (Values)
open scoped NNReal Topology

variable {P P' P₀ ι V K Φ E J : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Fintype J] {d d' N r : ℕ} [NeZero d'] {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {L : Levels f.lines H H'} [Fintype V] [OpField K] [OpField Φ]
  [Grand.Variety.Consts K Φ] [Grand.Variety.Serves K Φ] {Λ₀ : Degrees K Φ} {deg : V → Deg H} [AddCommGroup E] [Module ℚ E] [Countable E]
  {F : Λ₀.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (σ : Scalars f E F.act) {S : Boxes.Surface K Φ P₀} {D₀ : S.Excess} (val : E →+ P₀ → ℝ) {g g' : ℕ → P₀ → ℝ}

local notation "𝐀" => X'.self.all.rich H'

open Side (root isRegular means eventually_means) in
set_option maxHeartbeats 800000 in
variable (r D₀) in
abbrev Scalars.cells {I : Type} {val} (sec : σ.HasOrders (S := S) val) {g w core s h} {Z : Boxes.Cross S g} {φ : I → σ.Ω} {u : J → σ.Ω} {t : σ.Ω} (j₀ : J)
    (cls : Lift.PointClass X'.self.all core L.h (σ.ord <| φ ·) (σ.roots φ) s (N : ℝ)⁻¹) (nef : h - cls.D.h ∈ (𝐀).nef) (wide : Z.width ∈ Set.Icc 0 w) (tame : Z.degrees.IsTame F.ring)
    (regular : ∀ i, Z.Divides 0 (val (φ i))) (band : ∀ j, Z.Divides Z.U (val (u j))) (fibre : Z.Divides 0 (val (-t.1)))
    (nil : Z.Kills r D₀ ((fun i => σ.χ ((cls.k : ℚ)⁻¹ • φ i : σ.Ω) |>.1) '' s)) : Cells N σ h (4 * (w + 1)) core (Far.Scales.deeper u j₀ t) 0 (-t) :=
  have le : atTop.bind (means r D₀ Z) ≤ Z.means r D₀ 4 := bind_mono le_rfl <| .of_forall fun k => le_principal_iff.2 <|
    eventually_means.2 ((eventually_ge_atTop k).mono fun m l W => ⟨m, l, W, rfl⟩)
  have deep := (Words.Lat.tendsto_deep (𝓐 := {F.ring}) (by simpa)).1 (tendsto_id'.2 (le.trans ((Z.exists_deep r D₀).choose_spec 4 nil (by simpa))))
  have split (l i) : ∃ j ψ, Z.Admits (val ψ) ∧ (0 : ℕ → E) l + (Far.Scales.deeper u j₀ t l i).1 = (u j).1 + ψ :=
    ⟨i.getD j₀, _, root (fibre.admits le_rfl) (i.elim l 0 : ℕ).cast_nonneg, by cases i <;> simp [Far.Scales.deeper, sub_eq_add_neg, Nat.cast_smul_eq_nsmul]⟩
  { tame, 𝓦 := means r D₀ Z, cls, le := nef, fibre := fun _ p => isRegular sec (root (fibre.admits le_rfl) p), deep := deep.1
    regular _ p := ⟨fun i => isRegular sec (root ((regular i).admits le_rfl) p), fun l => ⟨isRegular sec ⟨0, by simp⟩, fun i =>
      let ⟨j, _, x, e⟩ := split l i; isRegular sec (root (by rw [e, map_add]; exact ((band j).admits Z.U_nonneg).add x) p)⟩⟩
    short := by
      filter_upwards [deep.2, le (Z.means_short wide.1)] with W x y
      exact ⟨y.trans (by grw [wide.2]), fun i m => x.2 _ ⟨i, m, rfl⟩⟩
    kills k := by
      have each := band
      choose c _ kill using each
      refine (eventually_all.2 (eventually_ge_atTop <| k * c ·)).mono fun κ big l i => eventually_means.2 (.of_forall fun m W => ?_)
      obtain ⟨j, ψ, y, e⟩ := split l i
      have x := Side.scalar sec ((band j).admits Z.U_nonneg)
      rw [e, σ.χ.map_add_eq_mul, ← SubmonoidClass.coe_pow, mul_pow, ← pow_mul_pow_sub _ (big j), Submonoid.coe_mul, Submonoid.coe_mul, RingHom.map_mul, RingHom.map_mul]
      exact fun _ m => x.kills (kill j) W tame ((W.lat.mem_ring tame (x.pow _).acts).1 _ ((W.lat.mem_ring tame ((Side.scalar sec y).pow κ).acts).1 _ m))
    cone _ _ _ _ ε p := .of_forall fun W => by
      rw [Pi.zero_apply, smul_zero, σ.χ.map_zero_eq_one, OneMemClass.coe_one, onPairs_id (sends_pair tame W (one_mem _)) (by simp), isoError_of_isIso]; exact p.le }

end FormsAsCovers.Summit.Far.Line
