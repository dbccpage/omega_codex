import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.LinearPowerOfLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.LevelSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.LargerPowers

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem e_L0 {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (φ : MulAut F)
    (E : ℤ_[p] → ℤ_[p]) (hCA : CoreAb p φ E) (V : Subgroup F) (hV : IsOpen (V : Set F))
    {h : ℕ} {π : Fin h → F → ℤ_[p]} (hc : isAbelianizationCoords p V h π) :
    ∃ c0 : ℕ, Keeps (φ ^ p ^ c0 : MulAut F) V ∧
      (∀ y ∈ V, y⁻¹ * (φ ^ p ^ c0 : MulAut F) y ∈ NN p 1 V) ∧
      ∀ n : ℕ, ∃ A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n,
        (∀ y ∈ V, A (levelClass₂ p π n y) = levelClass₂ p π n ((φ ^ p ^ c0 : MulAut F) y)) ∧
        (∀ q, ∃ q', A q - q = p • q') ∧
        ∀ s : ℕ, n ≤ s + 1 → ∀ y ∈ V,
          levelClass₂ p π n ((φ ^ p ^ (c0 + s) : MulAut F) y) = levelClass₂ p π n y := by
  classical
  have hUo : IsOpen ((levelKernelSubgroup p hc 1 : Subgroup F) : Set F) := lev_isOpen p hV hc 1
  haveI : Finite (F ⧸ levelKernelSubgroup p hc 1) := Subgroup.quotient_finite_of_isOpen _ hUo
  haveI : (levelKernelSubgroup p hc 1).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hWo : IsOpen ((levelKernelSubgroup p hc 1).normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      ((levelKernelSubgroup p hc 1).normalCore_isClosed (Subgroup.isClosed_of_isOpen _ hUo))
  obtain ⟨c0, hT⟩ := hCA.1.2.2.2.1 _ hWo (levelKernelSubgroup p hc 1).normalCore_normal
  have hTc : Continuous (φ ^ p ^ c0 : MulAut F) := continuous_mulAut_pow₄ φ hCA.1.1 _
  have hTU : ∀ y, y⁻¹ * (φ ^ p ^ c0 : MulAut F) y ∈ NN p 1 V := fun y =>
    (levelKernelSubgroup p hc 1).normalCore_le (hT y)
  have hTV : ∀ y, y⁻¹ * (φ ^ p ^ c0 : MulAut F) y ∈ V := fun y => (hTU y).1
  have hK : Keeps (φ ^ p ^ c0 : MulAut F) V := by
    intro x
    constructor
    · intro hx
      have := V.mul_mem hx (V.inv_mem (hTV x))
      simpa using this
    · intro hx
      have := V.mul_mem hx (hTV x)
      simpa using this
  have hπT : ∀ i, IsHom p V (fun x => π i ((φ ^ p ^ c0 : MulAut F) x)) := fun i =>
    ⟨(hc.1 i).1.comp hTc.continuousOn (fun x hx => (hK x).2 hx), fun x hx y hy => by
      simp only [map_mul]; exact (hc.1 i).2 _ ((hK x).2 hx) _ ((hK y).2 hy)⟩
  choose M hM using fun i => hc.2.2 _ (hπT i)
  choose e heV he using fun j => hc.2.1 (Pi.single j (1 : ℤ_[p]))
  have hMij : ∀ i j, M i j = π i ((φ ^ p ^ c0 : MulAut F) (e j)) := by
    intro i j
    rw [hM i (e j) (heV j)]
    simp [he j, Pi.single_apply]
  have hdiff : ∀ i j, π i ((e j)⁻¹ * (φ ^ p ^ c0 : MulAut F) (e j)) =
      M i j - (if i = j then 1 else 0) := by
    intro i j
    rw [(hc.1 i).2 _ (V.inv_mem (heV j)) _ ((hK _).2 (heV j)),
      lev_hom_inv p V _ (hc.1 i) _ (heV j), he j, Pi.single_apply, hMij]
    ring
  have hN0 : ∀ i j, ∃ N : ℤ_[p], M i j = (if i = j then 1 else 0) + p * N := by
    intro i j
    have hn := (hTU (e j)).2 (π i) (hc.1 i)
    rw [hdiff, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at hn
    obtain ⟨N, hN⟩ := hn
    refine ⟨N, ?_⟩
    rw [pow_one] at hN
    linear_combination hN
  choose N hN using hN0
  let X : Module.End ℤ_[p] (Fin h → ℤ_[p]) := Matrix.mulVecLin (M : Matrix (Fin h) (Fin h) ℤ_[p])
  have hXapp : ∀ v i, X v i = ∑ j, M i j * v j := fun v i => rfl
  have hXk : ∀ k : ℕ, ∀ y ∈ V, (fun i => π i (((φ ^ p ^ c0 : MulAut F) ^ k : MulAut F) y)) =
      (X ^ k) (fun i => π i y) := by
    intro k
    induction k with
    | zero => intro y hy; simp
    | succ k ih =>
      intro y hy
      rw [pow_succ' (φ ^ p ^ c0 : MulAut F) k, pow_succ' X k, Module.End.mul_apply, ← ih y hy]
      funext i
      rw [MulAut.mul_apply, hM i _ ((keeps_mulAut_pow₂ _ V hK k _).2 hy), hXapp]
  have hX : ∀ v, ∃ w, X v - v = (p : ℤ_[p]) ^ 1 • w := by
    intro v
    refine ⟨fun i => ∑ j, N i j * v j, funext fun i => ?_⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hXapp, hN, add_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, pow_one,
      Finset.mul_sum, mul_assoc]
    ring
  refine ⟨c0, hK, fun y _ => hTU y, fun n => ?_⟩
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let Al : levelQuotientGroup₂ p h n →+ levelQuotientGroup₂ p h n :=
    { toFun := fun q i => ∑ j, PadicInt.toZModPow n (M i j) * q j
      map_zero' := by funext i; simp
      map_add' := fun q q' => by funext i; simp [mul_add, Finset.sum_add_distrib] }
  have hAl : ∀ q i, Al q i = ∑ j, PadicInt.toZModPow n (M i j) * q j := fun q i => rfl
  have hAbar : ∀ y ∈ V, Al (levelClass₂ p π n y) = levelClass₂ p π n ((φ ^ p ^ c0 : MulAut F) y) := by
    intro y hy
    funext i
    rw [hAl]
    show _ = PadicInt.toZModPow n (π i ((φ ^ p ^ c0 : MulAut F) y))
    rw [hM i y hy, map_sum]
    simp only [map_mul]
    rfl
  have hsurj : Function.Surjective Al := by
    intro q
    obtain ⟨x, hx, hxq⟩ := lev_bar_surj p hc n q
    have hx' : (φ ^ p ^ c0 : MulAut F).symm x ∈ V :=
      (hK _).1 (by rw [MulEquiv.apply_symm_apply]; exact hx)
    exact ⟨levelClass₂ p π n ((φ ^ p ^ c0 : MulAut F).symm x), by
      rw [hAbar _ hx', MulEquiv.apply_symm_apply, hxq]⟩
  have hinj : Function.Injective Al := Finite.injective_iff_surjective.2 hsurj
  have hN' : ∀ i j, PadicInt.toZModPow n (M i j) =
      (if i = j then 1 else 0) + (p : ZMod (p ^ n)) * PadicInt.toZModPow n (N i j) := by
    intro i j
    rw [hN, map_add, map_mul, map_natCast]
    split_ifs <;> simp
  refine ⟨AddEquiv.ofBijective Al ⟨hinj, hsurj⟩, fun y hy => hAbar y hy,
    fun q => ⟨fun i => ∑ j, PadicInt.toZModPow n (N i j) * q j, funext fun i => ?_⟩, ?_⟩
  · show Al q i - q i = p • ∑ j, PadicInt.toZModPow n (N i j) * q j
    simp only [hAl, hN', add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, nsmul_eq_mul, Finset.mul_sum, mul_assoc]
    ring
  · intro s hs y hy
    have e1 : (φ ^ p ^ (c0 + s) : MulAut F) = (φ ^ p ^ c0) ^ p ^ s := by rw [pow_add, pow_mul]
    rw [e1]
    obtain ⟨w, hw⟩ := exists_pow_prime_pow_apply_sub_eq_smul p X hX s (fun i => π i y)
    rw [← hXk _ y hy] at hw
    funext i
    have hi := congrFun hw i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    show PadicInt.toZModPow n (π i _) = PadicInt.toZModPow n (π i y)
    rw [← sub_eq_zero, ← map_sub, hi, map_mul, map_pow, map_natCast]
    have hz : ((p : ZMod (p ^ n)) ^ (s + 1)) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p hs
    rw [hz, zero_mul]

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
