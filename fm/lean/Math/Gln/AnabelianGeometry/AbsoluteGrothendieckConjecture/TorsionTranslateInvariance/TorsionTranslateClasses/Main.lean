import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.EigenvalueCounts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.FibreCountPermutation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.SplittingTwist

namespace AbsoluteGrothendieck.W72.U
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

theorem exists_gaussField_embedding_of_injection {p : ℕ} [Fact p.Prime] {d d0 : ℕ} (hEmb : EmbeddingStatement p) (G : GaussField₂ p (d0 + 1)) (G' : GaussField₂ p (d + 1))
    (ι : Fin (d0 + 1) ↪ Fin (d + 1)) : ∃ φ : G.CC →+* G'.CC, (∀ a, ‖φ a‖ = ‖a‖) ∧
      (∀ a, φ (G.io a) = G'.io a) ∧ ∀ j, φ (G.θ j) = G'.θ (ι j) := by
  have hn : ∀ (l : Fin (d + 1)) (j : Fin (d0 + 1)), ‖(if l = ι j then 1 else 0 : ℂ_[p])‖ ≤ 1 := fun l j => by
    split_ifs <;> simp
  obtain ⟨φ, h1, h2, h3, -⟩ := (hEmb (d0 + 1) (d + 1) G G' 1 (Matrix.of fun l j => if l = ι j then 1 else 0)
    (Matrix.of fun j l => if l = ι j then 1 else 0) hn (fun j l => hn l j)
    (Matrix.ext fun j j' => by simp [Matrix.mul_apply, Matrix.one_apply, eq_comm])).1
  refine ⟨φ, h1, fun a => (h2 a).trans (congrArg G'.io (one_smul (padicAbsGaloisGroup p) a)), fun j => ?_⟩
  rw [h3, Finset.sum_eq_single (ι j)]
  · simp
  · intro l _ hl; simp [hl]
  · simp

theorem u_main (p : ℕ) [Fact p.Prime] : BU p := by
  classical
  intro hEx hEmb hO hSpl hCL0 hCLg hBC hF hCmp hTau hp d e R act c up U T hB d0 G ι hla
  obtain ⟨G'⟩ := hEx.2.1 (d + 1)
  obtain ⟨φ, hφ, hio, hθ⟩ := exists_gaussField_embedding_of_injection hEmb G G' ι
  have hL := lin_beta_comp_embedding hO G G' ι φ hio hθ c up hB.1.2.2.1
  have hc0 := continuous_of_lin G'.zp_cont (lin_comp_ringHom₂ φ hio hL)
  have h1 : ∃ n : ℕ, ∀ i : Fin (d + 1 + e), (fun _ => (1 : ℂ_[p])) i ^ p ^ n = 1 := ⟨0, fun _ => one_pow _⟩
  obtain ⟨x1, w1, hE1⟩ := hCLg hp d e R act c up U T hB d0 (d0 + 1) G (Function.Embedding.refl _) ι hla _ h1
  refine ⟨x1, fun ζ hζ => ?_⟩
  obtain ⟨xz, wz, hEz⟩ := hCLg hp d e R act c up U T hB d0 (d0 + 1) G (Function.Embedding.refl _) ι hla ζ hζ
  have hcnt := eigenvalue_count_torsionTranslate hp hF hTau hO hBC hCmp hCL0 hB G G' ι φ hφ hio hθ _ ζ h1 hζ hE1 hEz
  generalize hβ : (beta p G.io G.θ fun j => c (ι j)) = β at hL hc0 hcnt ⊢
  have hS : Split p β (T.map fun f => onS G.io β (shift p ζ f)) xz wz := by rw [← hβ]; exact hEz.1
  let v : Fin R ⊕ Fin R → G.CC := Sum.elim x1 xz
  have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ a b, (IsNearModLattice (fun a => φ (β a)) μ (φ (v a)) (φ (v b)) ↔
      Eqv (fun a => φ (β a)) (φ (v a)) (φ (v b))) :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => eventually_near_iff_eqv hc0 _ _
  obtain ⟨μ, hμ, hμ0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hEq : ∀ a b, IsNearModLattice (fun a => φ (β a)) μ (φ (v a)) (φ (v b)) ↔ latticeCosetSetoid hL (v a) (v b) := fun a b =>
    (hμ a b).trans ⟨fun ⟨t, ht⟩ => ⟨t, φ.injective (by rw [map_add]; exact ht)⟩,
      fun ⟨t, ht⟩ => ⟨t, by rw [ht, map_add]⟩⟩
  have key : ∀ a, (Finset.univ.filter fun i => latticeCosetSetoid hL (v a) (x1 i)).card =
      (Finset.univ.filter fun i => latticeCosetSetoid hL (v a) (xz i)).card := fun a => by
    refine Eq.trans ?_ ((hcnt μ hμ0 (φ (v a))).trans ?_)
    · exact congrArg _ (Finset.filter_congr fun i _ => (hEq a (Sum.inl i)).symm)
    · exact congrArg _ (Finset.filter_congr fun i _ => hEq a (Sum.inr i))
  obtain ⟨σ, hσ⟩ := exists_perm_of_fibre_card_eq (latticeCosetSetoid hL) x1 xz (fun j => key (Sum.inl j)) fun j => key (Sum.inr j)
  choose a ha using fun i => (show Eqv β (x1 i) (xz (σ i)) from hσ i)
  have h2 := split_perm_twist_exp hF G.io_norm hL hS σ fun i => -a i
  have e : (fun i => xz (σ i) + β (-a i)) = x1 := funext fun i => by rw [ha i, lin_map_neg hL]; ring
  rw [e] at h2
  exact ⟨_, hSpl G.CC G.io _ R β _ _ _ G.io_norm hL h2⟩

end
end AbsoluteGrothendieck.W72.U
