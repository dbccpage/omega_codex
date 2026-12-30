import Gln.GaussianModel.FormsAsCovers.FibrePowers.Main
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.Projection
import Gln.GaussianModel.AllRanks.HodgeSign.Main02
import Gln.GaussianModel.AllRanks.HodgeSign.Variety

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open GaussianFoundations.Laurent (Products Op)
open Grand.Variety (late HasPoints)
open Grand.Volume (Exact)
open Grand.Chow (of)
open Grand.Sign (poles IsSteady isPolytope_poles poles_nonneg)

theorem exists_vol_le {E : Type} [AddCommGroup E] [Module ℝ E] {d : ℕ} {Y : Numbers E d} (h : IsSteady Y) {Q : Val E → ℝ} (q : IsPolytope Q) (ψ : E) :
    ∃ P C, IsPolytope P ∧ Q ≤ P ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, Volume.vol Y (P + poles (t • ψ)) ≤ C := by
  obtain ⟨s, -, eq⟩ := isPolytope_iff.1 q
  choose C le using fun u : Fin (d - 1) → s => h ψ (d - 1) (u ·)
  have p : IsPolytope (∑ χ : s, poles χ.1) := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun _ _ => isPolytope_poles _
  refine ⟨_, (Y.num (of (∑ χ : s, poles χ.1) ^ d) + d * ∑ u, C u) / d.factorial, p, fun G => ?_, fun t m => ?_⟩
  · obtain ⟨χ, m, e⟩ := eq G
    rw [Finset.sum_apply]
    exact le_trans (by simp [← e, poles]) (Finset.single_le_sum (fun _ _ => poles_nonneg _ _) (Finset.mem_univ ⟨χ, m⟩))
  have e := Polynomial.eval_add_of_sq_eq_zero (.X ^ d) (of (∑ χ : s, poles χ.1)) (of (poles (t • ψ))) (Chow.of_posPart_sq _)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C] at e
  rw [Volume.vol, Chow.of_add p.toric (isPolytope_poles _).toric, e, map_add, mul_assoc, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  gcongr
  rw [mul_comm, Chow.of_sum fun _ _ => (isPolytope_poles _).toric, Fintype.sum_pow, Finset.mul_sum, map_sum]
  exact Finset.sum_le_sum fun u _ => le u t m

namespace Compositum
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {J : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Factor} {φ : Flow k}
  (𝓚 : Compositum 𝓕 φ) {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) {d : ℕ} [∀ j, Module ℝ (𝓕 j).E] (steady : ∀ j, IsSteady (𝓕 j).numbers)
include steady

theorem isSteady (e : 𝓢.D = d) : IsSteady (𝓚.numbers 𝓢 e) := fun ψ n u => by
  obtain rfl | ne := eq_or_ne (n + 1) d
  swap; · exact ⟨0, fun t _ => by simpa [Fin.prod_univ_succ, Sign.fibre] using ((𝓚.numbers 𝓢 e).graded (Fin.cons (poles (t • ψ)) fun i => poles (u i)) ne).le⟩
  choose P C p le bound using fun j => exists_vol_le (steady j) (R j).polytope (ψ j)
  have poly : IsPolytope (∑ i, poles (u i)) := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun _ _ => isPolytope_poles _
  have z : 0 ≤ ∑ i, poles (u i) := Finset.sum_nonneg fun _ _ => poles_nonneg _
  refine ⟨∑ j, |Volume.vol (𝓚.numbers 𝓢 e) (lift j (P j) + ∑ i, poles (u i)) / Volume.vol (𝓕 j).numbers (P j)| * C j * (n + 1).factorial, fun t m => ?_⟩
  have q j := isPolytope_lift (𝓕 := 𝓕) (isPolytope_poles (t • ψ j))
  refine ((𝓚.numbers 𝓢 e).mul_prod_mono (D' := ∑ j, lift j (poles (t • ψ j))) (isPolytope_poles _).toric
    (Finset.sum_induction _ IsPolytope (fun _ _ => .add) .zero fun j _ => q j).toric (fun G => ?_) fun _ _ => isPolytope_poles _).trans ?_
  · rw [Finset.sum_apply]
    refine max_le ?_ (Finset.sum_nonneg fun _ _ => le_max_right _ _)
    rw [← Finset.univ_sum_single (t • ψ), map_sum]
    exact Finset.sum_le_sum fun _ _ => le_max_left _ _
  rw [Chow.of_sum fun j _ => (q j).toric, Finset.sum_mul, map_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have big := (R j).big.trans_le (Volume.vol_mono _ (R j).polytope (p j) (le j))
  have pos := big.trans_le (Volume.vol_mono _ (p j) ((p j).add (isPolytope_poles (t • ψ j))) (le_add_of_nonneg_right (poles_nonneg _)))
  grw [← bound j t m, ← le_abs_self, ← 𝓚.vol_le_ratio 𝓢 e j (p j) (isPolytope_poles _) poly ((R j).nonneg.trans (le j)) (poles_nonneg _) z big, Volume.vol,
    div_mul_cancel₀ _ (by positivity)]
  simpa [Fin.prod_univ_succ] using (𝓚.numbers 𝓢 e).prod_mono (s := .univ) (F := Fin.cons (lift j (poles (t • ψ j))) fun i => poles (u i))
    (fun i _ => i.cases (q j) fun _ => isPolytope_poles _) (fun _ _ => (q j).add poly) fun i _ => i.cases (le_add_of_nonneg_right z) fun i =>
      le_add_of_nonneg_of_le (fun _ => le_max_right _ _) (Finset.single_le_sum (f := fun i => poles (u i)) (fun _ _ => poles_nonneg _) (Finset.mem_univ i))

theorem signed [HasPoints (Op k.lin) (Op Ω)] [Algebra ℚ (Op Ω)] [Algebra ℚ (Op k.lin)] [RamanujanBound.IsHard (Laurent.lin (Op k.lin))] (e : 𝓢.D = (2 * d : ℕ)) (pos : 0 < d) :
    (𝓚.numbers 𝓢 e).Signed := Sign.signed pos (Sign.hasPowers (K := Op k.lin) fun s =>
  have ⟨M, sub⟩ := 𝓚.exists_model 𝓢 e (by positivity) s
  ⟨M.E, _, _, M.f, M.X, sub, 1, one_ne_zero, by rw [M.numbers, one_smul]⟩) (𝓚.isSteady 𝓢 steady e)

end Compositum
end FormsAsCovers.Powers
