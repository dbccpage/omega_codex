import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.ComponentElements

open Matrix Function Complex Module Topology
open GaussianFoundations.Lie (IsLie Exp Ad diff dmap)
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.RigP
open McMullenTheorem₂ ActP OrbitP TwistP GaussianFoundations.Lie Filter
variable {G : Cpt} [IsLie G] {d r : ℕ}

open scoped Matrix.Norms.L2Operator in
theorem comm_of_Exp (ρ : Rep G d) {B : Mat d} {X} (h : ∀ u : ℝ, Commute B (ρ (Exp (u • X))).1) : Commute B (HermitianGenerator ρ X) := by
  have k := hasDerivAt_diff (continuous_mats ρ) X
  have : B * diff (mats ρ) X = diff (mats ρ) X * B := (k.const_mul B).unique (by simpa only [mats_apply, fun u => (h u).eq] using k.mul_const B)
  exact Commute.smul_right this _

theorem onto {K : Cpt} [IsLie K] (f : K →* G) (c : Continuous f) (s : CompactLieAlgebra G → K) (s0 : Tendsto s (𝓝 0) (𝓝 1)) (e : ∀ X, f (s X) = Exp X) : Surjective (dmap f c) := by
  refine mem_of_eventually (dmap f c).toLinearMap.range ?_
  have : Tendsto (fun X => dmap f c (Log (s X))) (𝓝 0) (𝓝 0) :=
    ((dmap f c).toLinearMap.continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)).comp (tendsto_Log.comp s0)
  filter_upwards [Log_Exp, this.eventually Log_Exp, s0.eventually Exp_Log] with X a b q
  exact ⟨Log (s X), by rw [Exp_differential, q, e, a] at b; exact b.symm⟩

theorem sharp (h14 : St_wt) (h19 : St_roots) (h20 : St_pin) (h21 : St_top) {K : Cpt} [IsLie K] [ConnectedSpace K] (f : K →* G) (c : Continuous f) (i : Injective f)
    (s : Surjective (dmap f c)) {j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G} {H} (R : Reg j H) (t : K) (h : ∀ u : ℝ, Exp (u • j H) ∈ closure (Set.range fun n : ℕ => f t ^ n)) : Sharp t := by
  intro d ρ B ir cm
  let D := LinearEquiv.ofBijective (dmap f c).toLinearMap ⟨differential_injective f c i, s⟩
  let j' : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra K := D.symm.toLinearMap ∘ₗ j
  have e : ∀ Z, dmap f c (j' Z) = j Z := fun Z => D.apply_symm_apply _
  have l : ∀ Z W, ⁅j' Z, W⁆ = 0 ↔ ⁅j Z, dmap f c W⁆ = 0 := fun Z W => by rw [← e, ← LieHom.map_lie, map_eq_zero_iff _ (differential_injective f c i)]
  have m : ∀ W, W ∈ Set.range j' ↔ dmap f c W ∈ Set.range j := fun W => exists_congr fun Z => by rw [← e, (differential_injective f c i).eq_iff]
  have T : Torus j' := ⟨D.symm.injective.comp R.1.1, fun W => by simp only [l, m, R.1.2]⟩
  have R' : Reg j' H := (((h19 K).2.2 r j' T).2 H).2 fun W q => (m W).2 ((((h19 G).2.2 r j R.1).2 H).1 R _ ((l _ _).1 q))
  obtain ⟨n, π, fi⟩ := exists_faithful K
  obtain ⟨P, -⟩ := h20 K r n j' H π fi R'
  obtain ⟨μ, v, hv⟩ := (h21 K r j' H P d ρ).2.1 ir.1
  by_contra! z
  have k : IsClosed {k : K | B.1 * (ρ k).1 = (ρ k).1 * B.1 ∧ (B.1 * (ρ k).1).trace = 0} :=
    (isClosed_eq (continuous_const.matrix_mul (continuous_mats ρ)) ((continuous_mats ρ).matrix_mul continuous_const)).inter
      (isClosed_eq (continuous_const.matrix_mul (continuous_mats ρ)).matrix_trace continuous_const)
  have q : ∀ u : ℝ, B.1 * (ρ (Exp (u • j' H))).1 = (ρ (Exp (u • j' H))).1 * B.1 ∧ (B.1 * (ρ (Exp (u • j' H))).1).trace = 0 := fun u => by
    obtain ⟨y, hy, w⟩ := closure_minimal (by
      rintro _ ⟨n, rfl⟩
      exact ⟨t ^ n, by rw [Set.mem_ofPred_eq, map_pow]; exact ⟨congrArg Subtype.val (cm.pow_right n).eq, z n⟩, map_pow f t n⟩) (c.isClosedMap _ k) (h u)
    rwa [i (w.trans (by rw [← Exp_differential f c, map_smul, e]) : f y = f (Exp (u • j' H)))] at hy
  obtain ⟨u, hu⟩ := peak_trace h14 (isHermitian_Hm _ _) (((h21 K r j' H P d ρ).2.2 μ v hv).2 (irr_top ir)).2.1 (comm_of_Exp ρ fun u => (q u).1) fun e => hv.1 (by
    rw [← one_mulVec v, ← B.2.1, ← mulVec_mulVec, e, mulVec_zero])
  exact hu (by rw [← hermitianGenerator_smul, ← rep_Exp, (q u).2])

end GeneralLinearForms.Unique.RigP

namespace GeneralLinearForms.Unique
open McMullenTheorem₂ ActP OrbitP TwistP RigP GaussianFoundations.Lie
theorem s_rig (h14 : St_wt) (h18 : St_mono) (h19 : St_roots) (h20 : St_pin) (h21 : St_top) (h27 : GantmacherDeSiebenthal) (h28 : St_act) (h31 : St_twist) : St_rig := by
  intro G _ g₀ m top m0 gm
  obtain ⟨g, r, j, H, gg, R, gH⟩ := h27 G g₀
  obtain ⟨n, π, fi⟩ := exists_faithful G
  obtain ⟨P, -⟩ := h20 G r n j H π fi R
  obtain ⟨_, ⟨⟨Z₀, rfl⟩, -⟩, den⟩ := h18 G (j.range ⊓ LinearMap.eqLocus (Ad g).toLinearMap .id) g (by
    rintro _ ⟨⟨Z, rfl⟩, e⟩
    refine ⟨e, ?_⟩
    rintro _ ⟨⟨Z', rfl⟩, -⟩
    exact R.1.lie _ _)
  have tv : ∀ Z Z', Ad (Exp (j Z)) (j Z') = j Z' := fun Z Z' => by simpa using lie_eq_zero_iff.1 (R.1.lie Z Z') 1
  have xx : g₀⁻¹ * (g * Exp (j Z₀)) ∈ G0 G := mul_assoc g₀⁻¹ g _ ▸ mul_mem gg (Exp_mem_component _)
  have ax : ∀ Z, Ad (g * Exp (j Z₀)) (j Z) = Ad g (j Z) := fun Z => by rw [Ad_mul, tv]
  generalize g * Exp (j Z₀) = x at xx ax den
  have xH := (ax H).trans gH
  have den' : ∀ Z, Ad x (j Z) = j Z → Exp (j Z) ∈ closure (Set.range fun n : ℕ => (x ^ m) ^ n) := fun Z e => by
    simpa only [pow_mul] using den m m0 (j Z) ⟨⟨Z, rfl⟩, (ax Z).symm.trans e⟩
  have dH : ∀ u : ℝ, Exp (u • j H) ∈ closure (Set.range fun n : ℕ => (x ^ m) ^ n) := fun u => map_smul j u H ▸ den' _ (by rw [map_smul, map_smul, xH])
  have := normal_component (G := G)
  have xm : x ^ m ∈ G0 G := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow] at gm ⊢
    rwa [← QuotientGroup.eq.2 xx]
  refine ⟨x, ⟨_, xm⟩, xx, rfl, ?_, fun x₁ x1 cm hyp => ?_⟩
  · let K := G.sub (G0 G) isClosed_connectedComponent
    have : IsLie K := IsLie.subgroup _
    have : ConnectedSpace K := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    exact sharp h14 h19 h20 h21 (K := K) (G0 G).subtype continuous_subtype_val Subtype.val_injective
      (onto (K := K) _ _ (fun X => ⟨Exp X, Exp_mem_component X⟩) (tendsto_subtype_rng.2 tendsto_Exp) fun _ => rfl) R _ dH
  obtain ⟨Z, e⟩ := h31 G r j H P x x₁ (sup_top top xx) x1 xH (Ad_eq_iff.2 fun u => closure_minimal (t := {y | x₁ * y = y * x₁})
    (by rintro _ ⟨n, rfl⟩; exact cm.pow_right n) (isClosed_eq (continuous_const_mul _) (continuous_mul_const _)) (dH u)) fun d k ρ ir => by
      obtain ⟨s, hs⟩ := hyp d k ρ ir
      exact ⟨s, fun Z q => closure_minimal (t := {y | tr ρ (x₁ ^ k * y) = s * tr ρ (x ^ k * y)}) (by rintro _ ⟨n, rfl⟩; exact hs n)
        (isClosed_eq ((isCh_tr_rep ρ).continuous.comp (continuous_const_mul _)) (continuous_const.mul ((isCh_tr_rep ρ).continuous.comp (continuous_const_mul _)))) (den' Z q)⟩
  obtain ⟨Z', e'⟩ := (h28 G r j H P _ (Ad_pow xH m)).1 xm
  exact ⟨_, Exp_mem_component (j Z), (comm_Exp (by rw [e', tv])).symm, mem_centralizer_of_ad_eq_one (by rw [map_mul, e, ← map_mul, inv_mul_cancel, map_one])⟩
end GeneralLinearForms.Unique
