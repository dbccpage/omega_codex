import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.EmbeddingExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Inertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.InertiaGroups.Decomposition.SmallElements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.X
open Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NumberField
open ProPGrothendieck.MeasureValuedCocycles (cy)
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {N : Subgroup (Ω ≃ₐ[ℚ] Ω)}
def embeddingTwistedByAutomorphism (ι : Ω →+* PadicAlgCl p) (a : Ω ≃ₐ[ℚ] Ω) : Ω →+* PadicAlgCl p := ι.comp (RingHomClass.toRingHom a)
def isCyclotomicPowerOnInertia (ι : Ω →+* PadicAlgCl p) (θ : N →* ℤ_[p]ˣ) (m : ℕ) : Prop :=
  ∀ᶠ z : N × padicAbsGaloisGroup p in 𝓝 1, (∀ y, ι (z.1.1 y) = z.2 (ι y)) → z.2 ∈ padicInertiaSubgroup p → θ z.1 = cy p ℚ Ω z.1.1 ^ m
omit [IsAlgClosure ℚ Ω] in
theorem isCyclotomicPowerOnInertia_comp_conjNormal [N.Normal] {ι : Ω →+* PadicAlgCl p} {θ : N →* ℤ_[p]ˣ} {m : ℕ} (a : Ω ≃ₐ[ℚ] Ω) (h : isCyclotomicPowerOnInertia (embeddingTwistedByAutomorphism ι a⁻¹) θ m) : isCyclotomicPowerOnInertia ι (θ.comp (MulAut.conjNormal a).toMonoidHom) m := by
  have c : Continuous fun z : N × padicAbsGaloisGroup p => (MulAut.conjNormal a z.1, z.2) :=
    (continuous_induced_rng.2 (by simp only [Function.comp_def, MulAut.conjNormal_apply]; fun_prop)).prodMk continuous_snd
  have t : Tendsto (fun z : N × padicAbsGaloisGroup p => (MulAut.conjNormal a z.1, z.2)) (𝓝 1) (𝓝 1) := c.tendsto' 1 1 (by simp)
  refine (t.eventually h).mono fun z hz k s => ?_
  have e := hz (fun y => by
    have := k (a⁻¹ y)
    simp only [MulAut.conjNormal_apply]
    change ι (a⁻¹ (a (z.1.1 (a⁻¹ y)))) = z.2 (ι (a⁻¹ y))
    rw [← this]
    exact congrArg ι (a.symm_apply_apply _)) s
  simp only [MulAut.conjNormal_apply, map_mul, map_inv, mul_inv_cancel_comm] at e
  exact e
omit [IsAlgClosure ℚ Ω] in
theorem isCyclotomicPowerOnInertia_prod {I : Type} [Fintype I] {ι : Ω →+* PadicAlgCl p} {θ : I → N →* ℤ_[p]ˣ} {m : I → ℕ} (h : ∀ i, isCyclotomicPowerOnInertia ι (θ i) (m i)) : isCyclotomicPowerOnInertia ι (∏ i, θ i) (∑ i, m i) :=
  (eventually_all.2 h).mono fun z hz k s => by rw [MonoidHom.finsetProd_apply, Finset.prod_congr rfl fun i _ => hz i k s, Finset.prod_pow_eq_pow_sum]
omit [IsAlgClosure ℚ Ω] in
theorem embedding_pow_apply_eq_pow_apply {ι : Ω →+* PadicAlgCl p} {g : Ω ≃ₐ[ℚ] Ω} {τ : padicAbsGaloisGroup p} (c : ∀ y, ι (g y) = τ (ι y)) (k : ℕ) (y) : ι ((g ^ k) y) = (τ ^ k) (ι y) := by
  induction k generalizing y with
  | zero => simp
  | succ k i => rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, i, c]
theorem xa_in (oN : IsOpen (N : Set (Ω ≃ₐ[ℚ] Ω))) {θ : N →* ℤ_[p]ˣ} {m : ℕ} (h : ∀ ι, isCyclotomicPowerOnInertia ι θ m) (w : Ideal (𝓞 Ω)) (hm : w.IsMaximal) (hw : (p : 𝓞 Ω) ∈ w) (g : N) (hg : g.1 ∈ w.inertia (Ω ≃ₐ[ℚ] Ω)) :
    ∃ k : ℕ, k ≠ 0 ∧ θ (g ^ k) = cy p ℚ Ω (g.1 ^ k) ^ m := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen N oN).isCompact
  obtain ⟨ι, τ, c, i⟩ := IR.SingleIrreducibleLayer.hp_loc p w hm hw g.1 hg
  obtain ⟨V, hV⟩ := HyperbolicCurves.exists_openSubgroup_of_eventually_nhds_one₂ (h ι)
  have := Subgroup.quotient_finite_of_isOpen V.toSubgroup V.isOpen
  obtain ⟨k, k0, -, hk⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := V.toSubgroup) Subgroup.index_ne_zero_of_finite ((g, τ) : N × padicAbsGaloisGroup p)
  rw [Prod.pow_mk] at hk
  exact ⟨k, k0.ne', hV (g ^ k, τ ^ k) hk (fun y => embedding_pow_apply_eq_pow_apply c k y) (pow_mem ((mem_padicInertiaSubgroup_iff τ).2 i) k)⟩
theorem isOfFinOrder_div_cyclotomic_pow (ar : MeasureValuedCocycles.CyclotomicArithmeticCondition) (oN : IsOpen (N : Set (Ω ≃ₐ[ℚ] Ω))) {θ : N →* ℤ_[p]ˣ} (cθ : Continuous θ) {m : ℕ} (h : ∀ ι, isCyclotomicPowerOnInertia ι θ m) (n : N) : IsOfFinOrder (θ n / cy p ℚ Ω n.1 ^ m) := by
  obtain ⟨a1, -, a3⟩ := ar p ℚ Ω
  obtain ⟨f, cf, hf⟩ := IR.SingleIrreducibleLayer.exists_padicUnits_hom_ker_isOfFinOrder p
  obtain ⟨κ, hκ⟩ : ∃ κ : N →* ℤ_[p]ˣ, ∀ n, κ n = θ n / cy p ℚ Ω n.1 ^ m :=
    ⟨MonoidHom.mk' (fun n : N => θ n / cy p ℚ Ω n.1 ^ m) fun a b => by simp only [map_mul, Subgroup.coe_mul, mul_pow, mul_div_mul_comm], fun _ => rfl⟩
  have cκ : Continuous κ := (cθ.div' ((a1.comp continuous_subtype_val).pow m)).congr fun n => (hκ n).symm
  obtain ⟨j, hj⟩ : ∃ j : (⟨N, oN⟩ : OpenSubgroup (Ω ≃ₐ[ℚ] Ω)) →* N, ∀ g, (j g).1 = g.1 := ⟨MonoidHom.mk' (fun g => ⟨g.1, g.2⟩) fun _ _ => rfl, fun _ => rfl⟩
  have cj : Continuous j := continuous_induced_rng.2 (continuous_subtype_val.congr fun g => (hj g).symm)
  have e := a3 ⟨N, oN⟩ ((f.comp κ).comp j) (cf.comp (cκ.comp cj)) fun w g hg => by
    obtain ⟨k, k0, q⟩ := xa_in oN h w.1 w.2.1 w.2.2 (j g) ((hj g).symm ▸ hg)
    have q' : κ (j g) ^ k = 1 := by rw [← map_pow, hκ, Subgroup.coe_pow]; exact div_eq_one.2 q
    have t := congrArg toAdd (congrArg f q')
    rw [map_pow, toAdd_pow, map_one, toAdd_one, nsmul_eq_mul, mul_eq_zero] at t
    exact toAdd.injective (t.resolve_left (Nat.cast_ne_zero.2 k0))
  have e' : f (κ (j ⟨n.1, n.2⟩)) = 1 := DFunLike.congr_fun e ⟨n.1, n.2⟩
  rw [show j ⟨n.1, n.2⟩ = n from Subtype.ext (hj _), hκ] at e'
  exact (hf _).1 e'
end ProPGrothendieck.MotivicMarkedExtensions.X
