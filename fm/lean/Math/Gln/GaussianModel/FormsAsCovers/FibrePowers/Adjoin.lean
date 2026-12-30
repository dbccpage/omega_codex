import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Monomials
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Main
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Main

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open Grand.Volume (IsUnits)
open Grand.Variety (late)

namespace Factor
variable (𝓕 : Factor) {E : Type} [AddCommGroup E] [Module ℚ E] {u : E → ℕ → InvertibleMatrixClass 𝓕.F} (U : IsUnits 𝓕.φ 𝓕.H late u)

include U in
theorem isUnits_mul : IsUnits 𝓕.φ 𝓕.H late fun (ψ : 𝓕.E × E) n => 𝓕.u ψ.1 n * u ψ.2 n where
  bounded m ψ := (𝓕.isUnits.bounded m ψ.1).mul (U.bounded m ψ.2)
  add m ψ χ := by simpa only [mul_mul_mul_comm (𝓕.u ψ.1 _) (𝓕.u χ.1 _)] using! (𝓕.isUnits.add m ψ.1 χ.1).mul (U.add m ψ.2 χ.2)
  flow m ψ t p := by simpa only [map_mul] using! (𝓕.isUnits.flow m ψ.1 t p).mul (U.flow m ψ.2 t p)

theorem vol_inl {P : Val 𝓕.E → ℝ} (p : IsPolytope P) :
    Volume.vol ((𝓕.isUnits_mul U).numbers 𝓕.stable) (fun G => P (G.comp (.inl ..))) = Volume.vol 𝓕.numbers P := by
  have iff ψ a : ((𝓕.isUnits_mul U).monos 𝓕.stable).Mono (ψ, 0) a ↔ 𝓕.monos.Mono ψ a := by
    refine exists_congr fun a => and_congr_left' (forall₂_congr fun h m => ?_)
    have : h.matrixSizes.Agree late (𝓕.u ψ) fun n => 𝓕.u ψ n * u 0 n := by simpa [Pi.mul_def] using (𝓕.isUnits.agrees_rep ψ h m).mul (U.agrees_one h m)
    exact ⟨(·.trans this.symm), (·.trans this)⟩
  obtain ⟨W, f, -⟩ := (𝓕.isUnits.filled 𝓕.stable).fill p
  have key {v w} (a : (Volume.counter 𝓕.stable).HasMult W v) (b : (Volume.counter 𝓕.stable).HasMult W w) : v = w := by
    obtain ⟨Λ, z, x, y⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop v).and (eventually_ge_atTop w))).exists
    simpa [x, y] using (a Λ z).symm.trans (b Λ z)
  refine key ((𝓕.isUnits_mul U).hasMult 𝓕.stable (p.comp _) ?_) (𝓕.isUnits.hasMult 𝓕.stable p f)
  rw [Vol.points_comp p]
  obtain ⟨a, b⟩ := f
  constructor
  all_goals simp only [Volume.Monos.Below, Volume.Monos.Above, Volume.Monos.Takes, Set.forall_mem_image, AddMonoidHom.inl_apply, iff]; assumption

abbrev adjoin (cauchy : ∀ h ∈ 𝓕.H, ∀ ψ, h.matrixSizes.Agree (late.toFilter ×ˢ late.toFilter) (u ψ ·.1) (u ψ ·.2)) : Factor := { 𝓕 with
  E := 𝓕.E × E
  group := inferInstance
  module := inferInstance
  u := _
  isUnits := 𝓕.isUnits_mul U
  cauchy := fun h m ψ => (𝓕.cauchy h m ψ.1).mul (cauchy h m ψ.2)
  big := have ⟨_, p, big⟩ := 𝓕.big; ⟨_, p.comp _, big.trans_eq (𝓕.vol_inl U p).symm⟩ }

end Factor

theorem exists_units_adjoin_sqFactor {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z}
    (R : Integers.Realisation N L') (rich : (Bands.consts R.curve).Rich) (𝓜 : (CoverField.of N).Moderate) (𝓣 : (CoverField.of N).Two) :
    ∃ e : Bands.profiles R → ℕ → Bands.Eqn R.curve, (∀ θ n, (e θ n).IsFor θ (1 / (n + 1))) ∧ ∀ᶠ p in R.ext.copies,
      ∃ U cauchy, ((𝓜.sqFactor 𝓣).adjoin (u := fun θ n => (e θ n).matrix p) U cauchy).IsSharp :=
  (Bands.exists_units rich).imp fun _ h => ⟨h.1, h.2.mono fun _ h => ⟨h.1, h.2, { 𝓜.isSharp_sq 𝓣 with }⟩⟩

end FormsAsCovers.Powers
