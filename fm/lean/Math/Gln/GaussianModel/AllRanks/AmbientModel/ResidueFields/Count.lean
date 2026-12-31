import Gln.GaussianModel.AllRanks.AmbientModel.ResidueFields.Main
import Gln.GaussianModel.AllRanks.AmbientModel.ErrorTermRules
import Gln.GaussianModel.AllRanks.ShtukaField.FrameComparison

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {k L : Lin} [Sited k] [World L] {W : AllFields τ L} {B Λ P : Type} {p : Nat.Primes} {V : L.Div} {θ ε : ℝ}

namespace RankTest
variable (t : RankTest k B Λ) (j : SitedFieldEmbedding k L) (T T' : B → Λ → L.Sub Unit)

def redLoss (V : L.Div) : ℝ := atFresh t.frame (t.kernels T) fun Z => (red V).loss Z (j t.coeff)

theorem eventually_redLoss (o : PosDiv V) : ∀ᶠ g in fresh t.Frames, (red V).loss (t.input T g) (j t.coeff) = t.redLoss j T V := by
  obtain ⟨S, c, on⟩ := exists_on (j t.coeff)
  refine eventually_atFresh (Φ := fun Z => (red V).loss Z (j t.coeff)) _ _ c fun π f Z => ?_
  rw [loss_red_eq o, loss_red_eq o, ← distAt_perm π V Z, ← (perm π).dist_eq Z, On.fixed on f]

theorem redLoss_nonneg (o : PosDiv V) : 0 ≤ t.redLoss j T V := let ⟨_, h⟩ := (t.eventually_redLoss j T o).exists; h ▸ Spec.loss_nonneg ..

theorem sum_redLoss_le (D : PrimeDivisors L P) {S : Finset P} {θ : P → ℝ} (z : ∀ p ∈ S, 0 < θ p) (c : Bdl (j t.coeff)) (b : ∀ s, Bdl (t.kernels T s)) :
    ∑ p ∈ S, θ p * t.redLoss j T (θ p • D.div p) ≤ ∑ s, ht (t.kernels T s) + ht (j t.coeff) := by
  obtain ⟨g, e⟩ := (S.eventually_all.2 fun p m => t.eventually_redLoss j T (Reduction.posDiv_prime D p (z p m))).exists
  have o (s) := (subbundle_perm_iff (g (t.frame s))).2 (b s)
  refine (sum_congr rfl fun p m => congrArg _ (e p m).symm).trans_le ((sum_loss_primes_le D (fun p m => (z p m).le) (Bdl.directSumSub_mem o) c).trans_eq ?_)
  rw [directSumSub₂, ht_reindex _ (Bdl.pi o), ht_pi o]; simp only [ht_perm _ (b _)]

theorem value_add_redLoss_le (o : PosDiv V) :
    t.value j T' + t.redLoss j T' V ≤ t.value j T + t.redLoss j T V + ∑ s, distAt V (t.kernels T s) (t.kernels T' s) := by
  obtain ⟨g, ⟨a, b⟩, c, d⟩ := (((t.eventually_value j T).and (t.eventually_value j T')).and ((t.eventually_redLoss j T o).and (t.eventually_redLoss j T' o))).exists
  have : dist (red V (t.input T g)) (red V (t.input T' g)) = ∑ s, distAt V (t.kernels T s) (t.kernels T' s) := by
    simp only [Layout.input, spread, map_directSumSub, dist_directSum₂]; simp only [← distAt_eq o, distAt_perm]
  linarith [(red V).loss_le_of_near (t.input T' g) (j t.coeff) (t.input T g) (j t.coeff), excess_self₃ (red V (j t.coeff)),
    dist_eq_excess_add_excess (red V (t.input T g)) (red V (t.input T' g)), exc_nonneg (red V (t.input T g)) (red V (t.input T' g))]

end RankTest

namespace Residue

theorem alike_lim (𝕜 : Residue W p) {Q : Width (deepScale τ p)} [Q.Linear] (F : 𝕜.ordinary.Frame Q) (G : Levels W) {l : ℝ} (z : 0 < l) (e : Q.scale = l) {α : Type} (w : Λ → ℝ)
    (S : Λ → Finset α) (ψ : Λ → α → ℝ) {s s' : α → Qbar} (h : ∀ i, ∀ t ∈ S i, ‖𝕜.num (s' t)‖ ≤ 1 ∧ ‖𝕜.num (s' t - s t)‖ < 1) :
    Alike (fun i => F.model (w i) (S i) s' (ψ i)) fun i => 𝕜.lim fun m => (G.frame ((p : ℕ) ^ m * l)).model (w i) (S i) s (ψ i) := by
  obtain ⟨G', -, lim⟩ := 𝕜.exists_levels_of G
  obtain ⟨u, b, turn⟩ := F.exists_turn (G'.frame l) (e.trans (G'.scale_width z).symm) (e ▸ z)
  convert (Alike.image b fun i => F.model (w i) (S i) s' (ψ i)).symm using 2 with i
  rw [turn _ _ _ _ fun t m => powers_of_norm (h i t m).1, ← 𝕜.motion _ (by rwa [G'.scale_width z]) (h i), lim l z _ _ _ _ fun t m => ?_]
  simpa using (IsUltrametricDist.norm_add_le_max (𝕜.num (s' t)) (-𝕜.num (s' t - s t))).trans (max_le (h i t m).1 ((norm_neg _).trans_le (h i t m).2.le))

theorem le_value (𝕜 : Residue W p) (t : RankTest k B Λ) (j : SitedFieldEmbedding k L) {T : ℕ → B → Λ → L.Sub Unit} {c : ℝ} (h : ∀ m, c ≤ t.value j (T m)) :
    c ≤ t.value (𝕜.emb.comp j) fun b l => 𝕜.lim (T · b l) :=
  (ge_of_tendsto' (t.tendsto_value (hyperfilter ℕ) (fun _ => j) T) h).trans (t.value_le_point (y := 𝕜.point) (j := .ulim _ fun _ => j) (j' := 𝕜.emb.comp j) ⟨fun _ => 𝕜.point_udiag _⟩ _)

theorem exists_value_lt [HasCopies L] {J : Type} [Fintype J] (t : J → RankTest k B Λ) (j : SitedFieldEmbedding k L) {T : J → ℕ → B → Λ → L.Sub Unit} {d : J → ℝ} (z : 0 < θ)
    (e : 0 < ε) (h : ∀ i m, ∑ s, distAt (θ • W.splitting.div p) ((t i).kernels (T i 0) s) ((t i).kernels (T i m) s) ≤ d i) :
    ∃ 𝕜 : Residue W p, ∑ i, (t i).value (𝕜.emb.comp j) (fun b l => 𝕜.lim (T i · b l)) <
      ∑ i, ((t i).value j (T i 0) + (t i).redLoss j (T i 0) (θ • W.splitting.div p) + d i) + ε := by
  have o : PosDiv (θ • W.splitting.div p) := Reduction.posDiv_prime (primeDivisorsOfAllFields W) p z
  have (i : J) : ∃ g, (∀ m, rk ((t i).input (T i m) g ⊓ j (t i).coeff) = (t i).value j (T i m) ∧
      (red (θ • W.splitting.div p)).loss ((t i).input (T i m) g) (j (t i).coeff) = (t i).redLoss j (T i m) (θ • W.splitting.div p)) ∧
      ∀ 𝕜 : Residue W p, rk (𝕜.lim (fun m => (t i).input (T i m) g) ⊓ 𝕜.lim fun _ => j (t i).coeff) = (t i).value (𝕜.emb.comp j) fun b l => 𝕜.lim (T i · b l) := by
    obtain ⟨S, c, on, on'⟩ := Site.exists_large ((eventually_on (j (t i).coeff)).and
      (eventually_countable_forall.2 fun x : ℕ × (t i).Slots => eventually_on ((t i).kernels (T i x.1) x.2)))
    obtain ⟨g, f, k⟩ := ((eventually_isFresh (c.union c)).and (eventually_countable_forall.2 fun m => ((t i).eventually_value j (T i m)).and ((t i).eventually_redLoss j (T i m) o))).exists
    refine ⟨g, k, fun 𝕜 => ?_⟩
    rw [RankTest.value, ← solCount_perm _ _ _ g]
    refine .trans ?_ ((f.placed _ fun s => 𝕜.point.on (on_ultralimit (.of_forall fun m => on' (m, s)))).solCount_eq (𝕜.emb.on on)).symm
    simp [lim, Layout.input, spread, directSumSub₂, 𝕜.point_udiag]
  choose g old new using this
  simpa only [one_mul, new] using exists_rk_inf_lt (W := W) (p := p) (a := fun _ => 1) (X := fun i m => (t i).input (T i m) (g i)) (Y := fun i _ => j (t i).coeff)
    (fun _ => zero_le_one) z (lt_add_of_pos_right (∑ i, ((t i).value j (T i 0) + (t i).redLoss j (T i 0) (θ • W.splitting.div p) + d i)) e)
    (.of_forall fun m => sum_le_sum fun i _ => by
      have := old i m
      rw [Spec.loss] at this; linarith [h i m, (t i).value_add_redLoss_le j (T i 0) (T i m) o])

end Residue
end Grand
