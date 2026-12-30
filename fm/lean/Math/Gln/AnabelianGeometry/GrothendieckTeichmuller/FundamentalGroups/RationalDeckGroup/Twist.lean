import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part09
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part15
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Value
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem affine_mul_formula (g h : M2) (t s : Fin 2 → ProfiniteIntegerRing₂) :
    aff g t * aff h s = aff (g * h) (t ᵥ* h + s) := by
  ext1 i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [aff, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks, vecMul, dotProduct]

private theorem eq_affine_neg_one_of_mul_eq (h : M2) (t q : Fin 2 → ProfiniteIntegerRing₂) (Z : M3) (hu : IsUnit h)
    (H : aff h (2 • t) * Z = aff (-1) (2 • q) * aff h (2 • t)) :
    Z = aff (-1) (2 • (q ᵥ* h + 2 • t)) := by
  obtain ⟨u, rfl⟩ := hu
  have a : aff (↑u⁻¹) (-(2 • t) ᵥ* (↑u⁻¹ : M2)) * aff u (2 • t) = 1 := by
    rw [affine_mul_formula, vecMul_vecMul, Units.inv_mul, vecMul_one, neg_add_cancel]
    exact fromBlocks_one
  have b : aff u (2 • t) * Z = aff u (2 • t) * aff (-1) (2 • (q ᵥ* (u : M2) + 2 • t)) := by
    rw [H, affine_mul_formula, affine_mul_formula, vecMul_neg, vecMul_one]
    congr 1
    · simp
    · simp only [two_smul, add_vecMul]; abel
  rw [← one_mul Z, ← a, mul_assoc, b, ← mul_assoc, a, one_mul]

private theorem isClusterTwist_mem_fundamentalGroup {J : Type} {A : Set J} {a : M J} {g} (h : IsClusterTwist A a g) : g ∈ ProfiniteFundamentalGroup a := by
  obtain ⟨b, γ, -, t, ht, rfl⟩ := h
  exact mem_Pi.2 (P.mul (P.mul ht (P.map mk (cls_mem γ))) (P.inv ht))

theorem exists_isPairTwist_monodromy_eq (L : BaseFacts) (e : El) (K : Type) [Finite K] (x : X K) (u : K) (q : Fin 2 → ℤ) (w)
    (hw : IsLatticeClassLabel (rv q) w) : ∃ m, IsPairTwist (.inr u) w (e.Wm K x) m ∧ e.om x u m = oo (-1) (zv q) := by
  obtain ⟨h1, h2, -⟩ := k1_of_lib_k0 L (K0_of_Lib L) e K x u
  have := pathConnectedSpace_of_embedding_codiscrete _ h1 h2
  have h3 := h2 (zz Complex.I (rv q))
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h3)
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ :=
    (h3.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ e0))).exists
  obtain ⟨g, hg, -⟩ := exists_half_circle_sq e y.1 u q fun v hv hn => by
    rw [zz_sub₂, zz_sub₂, ← dist_eq_norm, ← dist_eq_norm] at hn
    obtain ⟨y', hy'⟩ := hε (hn.trans_lt hy) fun c => hv (zz_injective₂ c)
    convert y'.1.2
    funext i
    by_cases c : i = u
    · rw [c, Function.update_self, zz_injective₂ hy']
    · rw [Function.update_of_ne c, y.2.2 i c, y'.2.2 i c]
  have hp : profinitePathMap (fb x u) (cls (PathConnectedSpace.somePath y (fb0 x u))) ∈ P y.1 x :=
    P.map (fb x u) (x := y) (y := fb0 x u) (cls_mem _)
  have hx := isPairTwist_of_half_circle L e y.1 u q g w hg hw
  refine ⟨_, isClusterTwist_conj_path hx (P.map _ hp), ?_⟩
  exact (monodromy_conj_path e K y.1 x u _ hp g (isClusterTwist_mem_fundamentalGroup hx)).trans (om_eq_oo_neg_one_of_Ci e y.1 u q g hg)

theorem monodromy_twist_eq_reflection (L : BaseFacts) (e : El) (x : X Unit) (w : Option (Fin 3)) (g : G (MM Unit))
    (h : IsPairTwist (.inr ()) (w.map .inl) (e.Wm _ x) g) : ∃ p : Fin 2 → ProfiniteIntegerRing₂,
      (∀ n, (2 : ProfiniteIntegerRing₂) ∣ p n - (w.elim ![0, 1] OrderTwoPoints) n) ∧ e.om x () g = aff (-1) (2 • p) := by
  obtain ⟨q, hq, hz⟩ : ∃ q : Fin 2 → ℤ, IsLatticeClassLabel (K := Unit) (rv q) (w.map .inl) ∧
      zv q = w.elim ![0, 1] OrderTwoPoints := by
    rcases w with _ | k
    · refine ⟨![0, 1], .inl ⟨rfl, fun i => ⟨0, ?_⟩⟩, funext fun i => ?_⟩ <;>
        fin_cases i <;> simp [rv, zv]
    · refine ⟨![![0, 0], ![1, 0], ![1, 1]] k, .inr ⟨k, rfl, fun i => ⟨0, ?_⟩⟩,
        funext fun i => ?_⟩ <;> fin_cases k <;> fin_cases i <;> simp [rv, zv, ep, OrderTwoPoints]
  obtain ⟨m, hm, om⟩ := exists_isPairTwist_monodromy_eq L e Unit x () q _ hq
  obtain ⟨g0, -, h0⟩ := (L.b.on _).1 _ (e.Wm _ x)
  obtain ⟨c1, hc1, e1⟩ := (h0 _).1 h
  obtain ⟨c2, hc2, e2⟩ := (h0 _).1 hm
  have hc := mul_mem hc2 (inv_mem hc1)
  have a1 : c2 * c1⁻¹ * g = m * (c2 * c1⁻¹) := by rw [e1, e2]; group
  have a2 := congrArg (e.om x ()) a1
  obtain ⟨A, t, hu, h2, hA⟩ := exists_monodromy_eq_affine e Unit x () _ hc
  rw [(e.omega_compatibility _ x ()).2 _ hc _ (isClusterTwist_mem_fundamentalGroup h), (e.omega_compatibility _ x ()).2 _ (isClusterTwist_mem_fundamentalGroup hm) _ hc, hA, om,
    show oo (-1) (zv q) = aff (-1) (2 • zv q) by simp [oo]] at a2
  refine ⟨_, fun n => ?_, eq_affine_neg_one_of_mul_eq A t _ _ hu a2⟩
  rw [← hz]
  have : ∀ n, (zv q ᵥ* A + 2 • t) n - zv q n =
      zv q 0 * (A 0 n - (1 : M2) 0 n) + zv q 1 * (A 1 n - (1 : M2) 1 n) + 2 * t n := by
    rw [Fin.forall_fin_two]; constructor <;> simp [vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  rw [this]
  exact (((h2 0 n).mul_left _).add ((h2 1 n).mul_left _)).add (dvd_mul_right _ _)

end PadicSections.GrothendieckTeichmullerTheory.R
