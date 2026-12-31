import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.FiniteDifferences
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.TotallyComplexGaloisField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.Existence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.Part05

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
theorem norm_embedding_unit_eq_one₂ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (σ : K →+* ℂ_[p]) (u : (𝓞 K)ˣ) : ‖σ (u : 𝓞 K)‖ = 1 := by
  have : ‖σ (u : 𝓞 K)‖ * ‖σ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)‖ = 1 := by rw [← norm_mul, ← map_mul, ← map_mul (algebraMap (𝓞 K) K), u.mul_inv, map_one, map_one, norm_one]
  exact le_antisymm (ap_le σ _) (this.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (ap_le σ _)))
theorem rayCharacter_LE : KX → KummerCharacterProperties → KummerCharacterUnitLogarithm → IndependentUnitsIndependentCharacters → DescentOfUnitRelations → NoNewWeightOnePart → KummerCharacterStatement₂ := by
  intro kx ky kl kn lq lv p _ Ω _ _ _ p2 U lg ι H
  obtain ⟨κ, k⟩ := kx p Ω p2
  refine (lv p Ω p2 U).imp fun r₀ v r hr F _ _ _ e ϱ s d dU d1 n ε L l a b => lq p F lg _ n ε L H l (Fintype.linearIndependent_iff.2 fun c₀ z => ?_)
  obtain ⟨m, c⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) c₀
  choose c hc using c
  replace hc (i) : (c i : ℚ_[p]) = (m : ℤ_[p]) * c₀ i := hc i
  suffices c = 0 from fun i => by simpa [this] using hc i
  have fo := ((padic_log_existence p).2 lg H).2.1
  have n1 (g : F ≃ₐ[ℚ] F) (i) : ‖ι (e (g (ε i : 𝓞 F)))‖ = 1 := norm_embedding_unit_eq_one₂ ((ι.comp e).comp g) (ε i)
  have n0 (i) : ((ε i : 𝓞 F) : F) ≠ 0 := fun h => by simpa [h] using n1 1 i
  obtain ⟨t, t0, ht⟩ : ∃ t : ℕ, t ≠ 0 ∧ ∀ (w : F ≃ₐ[ℚ] F) i, L i w = L i 1 → w ((ε i : 𝓞 F) : F) ^ t = ((ε i : 𝓞 F) : F) ^ t := by
    refine ⟨∏ y : (F ≃ₐ[ℚ] F) × Fin n, max 1 (orderOf (y.1 (ε y.2 : 𝓞 F) * ((ε y.2 : 𝓞 F) : F) ^ (-1 : ℤ))), Finset.prod_ne_zero_iff.2 fun _ _ => by omega, fun w i h => ?_⟩
    have u : ‖ι (e (ε i : 𝓞 F))‖ = 1 := n1 1 i
    have : IsOfFinOrder (w (ε i : 𝓞 F) * ((ε i : 𝓞 F) : F) ^ (-1 : ℤ)) := (ι.comp e).injective.isOfFinOrder_iff (f := (ι.comp e).toMonoidHom) |>.1 <| by
      show IsOfFinOrder (ι (e _))
      rw [map_mul, map_mul, map_zpow₀, map_zpow₀, ← fo _ (by simp [n1, u]), H.1 _ _ (n1 w i) (by simp [u]), padicLog_zpow H _ u]
      simpa [l, add_neg_eq_zero] using h
    rw [← mul_inv_eq_one₀ (pow_ne_zero _ (n0 i)), ← inv_pow, ← mul_pow, ← zpow_neg_one, ← orderOf_dvd_iff_pow_eq_one, ← max_eq_right (show 1 ≤ _ from this.orderOf_pos)]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ (w, i))
  let η (i) : (𝓞 Ω)ˣ := Units.map (RingOfIntegers.mapRingHom e).toMonoidHom (ε i ^ t)
  have η1 (i) : ((η i : 𝓞 Ω) : Ω) = e (ε i : 𝓞 F) ^ t := by simp [η]
  have η0 (i) : ((η i : 𝓞 Ω) : Ω) ≠ 0 := fun h => by simpa [h] using norm_embedding_unit_eq_one₂ ι (η i)
  have ηl (g : Ω ≃ₐ[ℚ] Ω) (i) : lg (ι (g (η i : 𝓞 Ω))) = t * L i (ϱ g) := by rw [η1, map_pow, map_pow, ← s, padicLog_pow_of_norm_eq_one₂ H (n1 _ i), l]; rfl
  have fx (g) (u : g ∈ U) (h : PadicInt.toZModPow (r + 1) (cy p ℚ Ω g : ℤ_[p]) = 1) (i) : g ((η i : 𝓞 Ω) : Ω) = (η i : 𝓞 Ω) := by
    rw [η1, map_pow, ← s, ← map_pow, ht _ i (by simpa using (a i 1).1 _ ⟨g, ⟨u, h⟩, rfl⟩), map_pow]
  have f1 (g) (u : g ∈ U) (h : cy p ℚ Ω g = 1) := fx g u (by simp [h])
  have y := ky p Ω p2 κ k
  refine kn p Ω p2 κ ⟨U.toSubgroup ⊓ ((PadicInt.toZModPow (r + 1)).toMonoidHom.comp ((Units.coeHom _).comp (cy p ℚ Ω))).ker, U.isOpen.inter ((isOpen_discrete {1}).preimage
    ((continuous_toZModPow₃ (r + 1)).comp (Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ Ω))))⟩ n η c k (fun g u => fx g u.1 u.2) (fun x o => funext fun i => ?_) fun g u =>
    v r hr d dU d1 (fun g => ∑ i, c i * κ (η i : 𝓞 Ω) g) (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ((y _ (η0 i)).1.mono fun g u => ⟨u.2, f1 g u.1 u.2 i⟩))
      (fun g u h => ⟨fun g' u' h' => ?_, ?_, fun g' u' h' => ?_, ?_⟩) g u.1
  · refine Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 b (fun i => x i) (funext fun g => mul_left_cancel₀ (Nat.cast_ne_zero.2 t0) ?_) i)
    have o1 : IsOfFinOrder (∏ i, (((ε i : 𝓞 F) : F) ^ t) ^ x i) := e.injective.isOfFinOrder_iff (f := e.toMonoidHom) |>.1 <| by
      convert ((Units.coeHom Ω).comp (Units.map (algebraMap (𝓞 Ω) Ω).toMonoidHom)).isOfFinOrder o
      simp [← η1]
    have o2 := ((ι.comp e).comp g).toMonoidHom.isOfFinOrder o1
    change IsOfFinOrder (ι (e (g _))) at o2
    simp only [map_prod, map_zpow₀, map_pow] at o2
    rw [← fo _ (by simp [n1]), padicLog_prod H _ _ fun i => by simp [n1]] at o2
    rw [Pi.zero_apply, mul_zero, ← o2, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [padicLog_zpow H _ (by simp [n1]), padicLog_pow_of_norm_eq_one₂ H (n1 g i), Int.cast_smul_eq_zsmul, zsmul_eq_mul, Pi.mul_apply, l, mul_left_comm]; rfl
  · simp only [((y _ (η0 _)).2 g h (f1 g u h _)).1 g' h' (f1 g' u' h' _), mul_add, Finset.sum_add_distrib]
  · rintro ⟨w, wm, o⟩
    by_cases q : (p : 𝓞 Ω) ∈ w
    · obtain ⟨τ, ov⟩ := ((padic_log_lemma_five p Ω).2.2 w wm q).1
      obtain ⟨g₀, rfl⟩ := (padic_log_lemma_five p Ω).2.1 ι τ
      refine kl p Ω p2 κ lg _ w n η c g k H ov (o.elim (·.2) fun o => Ideal.inertia_le_stabilizer w o) h (f1 g u h) ?_
      have := congrArg (fun x => ((m : ℤ_[p]) : ℚ_[p]) • ((t : ℂ_[p]) * x (ϱ g₀))) z
      simp only [Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul, ← hc, ← ηl, Pi.zero_apply, mul_zero, smul_zero] at this
      exact this
    · exact Finset.sum_eq_zero fun i _ => by rw [((y _ (η0 i)).2 g h (f1 g u h i)).2.2.2.2 _ w rfl wm q (o.resolve_left fun o => q o.1), mul_zero]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, ← ((y _ (η0 i)).2 g h (f1 g u h i)).2.2.2.1 g', fx g' u' h']
  simp only [Finset.mul_sum, mul_left_comm _ (c _)]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have j (γ : Ω ≃ₐ[ℚ] Ω) : g (γ (η i : 𝓞 Ω)) = γ (η i : 𝓞 Ω) ∧ cy p ℚ Ω γ * κ (η i : 𝓞 Ω) (γ⁻¹ * g * γ) = κ (γ (η i : 𝓞 Ω)) g := by
    have h' : cy p ℚ Ω (γ⁻¹ * g * γ) = 1 := by simp [h]
    have := f1 _ (U.isNormal'.conj_mem' g u γ) h' i
    exact ⟨by simpa using congrArg γ this, by rw [← ((y _ (η0 i)).2 _ h' this).2.2.2.1 γ]; simp [mul_assoc]⟩
  have j0 (γ : Ω ≃ₐ[ℚ] Ω) : γ (η i : 𝓞 Ω) ≠ 0 := (map_ne_zero γ).2 (η0 i)
  have j1 (N) : g (∏ e ∈ Finset.range N, (d ^ e) (η i : 𝓞 Ω)) = ∏ e ∈ Finset.range N, (d ^ e) (η i : 𝓞 Ω) := by simp only [map_prod, (j _).1]
  have j2 (N) := (y _ (Finset.prod_ne_zero_iff.2 fun _ _ => j0 _)).2 g h (j1 N)
  have j3 (N) : ∑ e ∈ Finset.range N, κ ((d ^ e) (η i : 𝓞 Ω)) g = κ (∏ e ∈ Finset.range N, (d ^ e) (η i : 𝓞 Ω)) g := by
    induction N with
    | zero => exact ((j2 0).2.2.1 IsOfFinOrder.one).symm
    | succ N q => rw [Finset.sum_range_succ, Finset.prod_range_succ, (j2 N).2.1 _ (j0 _) (j _).1, q]
  have n2 (γ : Ω ≃ₐ[ℚ] Ω) : ‖ι (γ (η i : 𝓞 Ω))‖ = 1 := norm_embedding_unit_eq_one₂ (ι.comp γ) (η i)
  simp only [(j _).2, ← Finset.mul_sum]
  rw [j3, (j2 p).2.2.1 (ι.injective.isOfFinOrder_iff (f := ι.toMonoidHom) |>.1 ?_), mul_zero]
  show IsOfFinOrder (ι _)
  rw [map_prod, ← fo _ (by simp only [norm_prod, n2, Finset.prod_const_one]), padicLog_prod H _ _ fun _ => n2 _]
  simpa only [ηl, ← Finset.mul_sum, map_pow ϱ, one_mul, mul_zero] using congrArg ((t : ℂ_[p]) * ·) (a i 1).2
end ProPGrothendieck.KummerCharacters₂.E
