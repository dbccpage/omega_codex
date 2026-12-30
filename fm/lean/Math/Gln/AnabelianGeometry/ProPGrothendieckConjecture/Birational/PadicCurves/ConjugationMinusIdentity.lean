import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RankOneValuationStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.Assembly.KummerAndValuations

noncomputable section
namespace ProPGrothendieck.Birational₂
open Module LinearMap
section
variable {l : ℕ} [Fact l.Prime] {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {f : (Ω ≃ₐ[F] Ω) → Ω → ℚ_[l]} (M : IntermediateField F Ω) [IsGalois F M]
variable (l) in
def conjSubIdOnFunctions (s : Ω ≃ₐ[F] Ω) : Module.End ℚ_[l] ((M ≃ₐ[F] M) → ℚ_[l]) :=
  twistedShift ((cyclotomicCharacter Ω l s.toRingEquiv : ℤ_[l]) : ℚ_[l]) (AlgEquiv.restrictNormalHom M s)⁻¹ - 1
theorem conjSubIdOnFunctions_apply_of_cy (hf : Kf l f) (a : M) (s g : Ω ≃ₐ[F] Ω) (h : FixesPowerRootsOfUnity l g) :
    conjSubIdOnFunctions l M s (fun σ => f g (σ a)) = (fun σ : M ≃ₐ[F] M => f (s * g * s⁻¹) (σ a)) - fun σ : M ≃ₐ[F] M => f g (σ a) := funext fun σ => by
  have e : s (((AlgEquiv.restrictNormalHom M s)⁻¹ * σ) a : M) = σ a := by
    have := s.restrictNormal_commutes M (((AlgEquiv.restrictNormalHom M s)⁻¹ * σ) a)
    change ((AlgEquiv.restrictNormalHom M s * (_ * σ)) a : Ω) = _ at this
    rw [mul_inv_cancel_left] at this
    exact this.symm
  have := hf.cj g (s * g * s⁻¹) s.toRingEquiv (((AlgEquiv.restrictNormalHom M s)⁻¹ * σ) a : M) h fun x => by simp
  change f _ (s _) = _ at this
  rw [e] at this
  change _ * f g _ - f g _ = f _ _ - f g _
  rw [this]
theorem conjugationSubId_key [IsAlgClosed Ω] [CharZero Ω] [FiniteDimensional F M] (hf : Kf l f) (a : M) (ht : ConjugateKummerClassSpan l f a ⊤ = ⊤) (s : Ω ≃ₐ[F] Ω) (n : ℕ) (B : Subgroup (Ω ≃ₐ[F] Ω)) (hB : IsSubnormalUpToFiniteIndex n B) (hs : s ∈ B) :
    range (conjSubIdOnFunctions l M s) ≤ ConjugateKummerClassSpan l f a B := by
  have fx : ∀ g ∈ M.fixingSubgroup, ∀ x : M, g x = x := fun g h x => (IntermediateField.mem_fixingSubgroup_iff _ _).1 h x x.2
  have nm : M.fixingSubgroup.Normal := M.restrictNormalHom_ker ▸ MonoidHom.normal_ker _
  let v : (Ω ≃ₐ[F] Ω) → (M ≃ₐ[F] M) → ℚ_[l] := fun g σ => f g (σ a)
  have cj : ∀ g : Ω ≃ₐ[F] Ω, FixesPowerRootsOfUnity l g → conjSubIdOnFunctions l M s (v g) = v (s * g * s⁻¹) - v g := conjSubIdOnFunctions_apply_of_cy M hf a s
  have ad : ∀ g ∈ M.fixingSubgroup, ∀ h ∈ M.fixingSubgroup, g ∈ fixingPrimePowerRootsOfUnity l F Ω → h ∈ fixingPrimePowerRootsOfUnity l F Ω → v (g * h) = v g + v h := fun g g1 h h1 g2 h2 => funext fun σ => by
    obtain ⟨κ, -, k⟩ := hf.co (σ a)
    have e := (k g (fx g g1 _)).2 h (fx h h1 _)
    rw [cyclotomicCharacter_eq_one_of_fixesPowerRoots g.toRingEquiv g2, (k g (fx g g1 _)).1 g2, (k h (fx h h1 _)).1 h2, (k _ (fx _ (mul_mem g1 h1) _)).1 (mul_mem g2 h2)] at e
    simpa using e
  induction n generalizing B with
  | zero => rw [show B = ⊤ from hB, ht]; exact le_top
  | succ n ih =>
    obtain ⟨-, A, le, h, hA⟩ := hB
    have i := ih A hA (le hs)
    rcases h with h | h
    · refine i.trans (Submodule.span_le.2 ?_)
      rintro _ ⟨g, g0, g1, g2, rfl⟩
      obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero h g0
      have : v (g ^ m) ∈ ConjugateKummerClassSpan l f a B := Submodule.subset_span ⟨_, hm.1, pow_mem g1 m, pow_mem (show g ∈ fixingPrimePowerRootsOfUnity l F Ω from g2) m, rfl⟩
      rw [show v (g ^ m) = (m : ℚ_[l]) • v g from funext fun σ => hf.pow g _ m g2] at this
      exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 m0.ne')).1 this
    · rw [← show (range (conjSubIdOnFunctions l M s)).map (conjSubIdOnFunctions l M s) = range (conjSubIdOnFunctions l M s) from map_range_twistedShift_sub_one _ _]
      refine (Submodule.map_mono i).trans (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_))
      rintro _ ⟨g, g0, g1, g2, rfl⟩
      have u1 := mul_mem (nm.conj_mem g g1 s) (inv_mem g1)
      have u2 := mul_mem (conj_mem_fixingPrimePowerRootsOfUnity s g g2) (inv_mem (show g ∈ fixingPrimePowerRootsOfUnity l F Ω from g2))
      have e := ad _ u1 g g1 u2 g2
      rw [inv_mul_cancel_right] at e
      change conjSubIdOnFunctions l M s (v g) ∈ ConjugateKummerClassSpan l f a B
      rw [cj g g2, e, add_sub_cancel_right]
      refine Submodule.subset_span ⟨_, ?_, u1, u2, rfl⟩
      have : g * s⁻¹ * g⁻¹ ∈ B := h.conj_mem ⟨s⁻¹, le (inv_mem hs)⟩ (inv_mem hs) ⟨g, g0⟩
      simpa only [mul_assoc] using mul_mem hs this
end
theorem subnormalCentralizerTrivial_holds : SubnormalCentralizerTrivial := by
  intro l _ F Ω _ _ _ _ _ ba n B c sn ne cm
  classical
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  obtain ⟨f, hf⟩ := kf_holds l F Ω
  have inf : (B : Set (Ω ≃ₐ[F] Ω)).Infinite := Set.infinite_coe_iff.1 (k2_of kf_holds (k0_of k0a_holds) subnormalKummerSpanBound_holds l F Ω ba n B sn ne).1
  obtain ⟨s, sB, hs⟩ := inf.exists_notMem_finset {1, c⁻¹}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  by_contra c1
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 c1
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 hs.1
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 (show c * s ≠ 1 from fun e => hs.2 (eq_inv_of_mul_eq_one_right e))
  let N := FiniteGaloisIntermediateField.adjoin F ({x, y, z} : Set Ω)
  have sub := FiniteGaloisIntermediateField.subset_adjoin F ({x, y, z} : Set Ω)
  let M := N.toIntermediateField
  have r : ∀ (g : Ω ≃ₐ[F] Ω) w, w ∈ ({x, y, z} : Set Ω) → g w ≠ w → (AlgEquiv.restrictNormalHom M g)⁻¹ ≠ 1 := fun g w m o e =>
    o ((IntermediateField.mem_fixingSubgroup_iff _ _).1 (show g ∈ M.fixingSubgroup from M.restrictNormalHom_ker ▸ inv_eq_one.1 e) w (sub m))
  obtain ⟨a, -, t⟩ := k0_of k0a_holds l F Ω f hf M ba
  have k : ConjugateKummerClassSpan l f a B ≤ ker (conjSubIdOnFunctions l M c) := Submodule.span_le.2 (by
    rintro _ ⟨g, g0, -, g2, rfl⟩
    change conjSubIdOnFunctions l M c _ = 0
    rw [conjSubIdOnFunctions_apply_of_cy M hf a c g g2, (cm g g0).eq, mul_inv_cancel_right, sub_self])
  have e := congrFun (k (conjugationSubId_key M hf a t s n B sn sB ⟨Pi.single 1 1, rfl⟩)) 1
  have ev : ∀ (g : Ω ≃ₐ[F] Ω) u σ, conjSubIdOnFunctions l M g u σ = ((cyclotomicCharacter Ω l g.toRingEquiv : ℤ_[l]) : ℚ_[l]) * u ((AlgEquiv.restrictNormalHom M g)⁻¹ * σ) - u σ := fun _ _ _ => rfl
  have r1 := r c x (by simp) hx
  have r2 := r s y (by simp) hy
  have r3 := r (c * s) z (by simp) hz
  rw [map_mul, mul_inv_rev] at r3
  rw [ev, ev, ev, mul_one, mul_one, Pi.single_eq_of_ne r1, Pi.single_eq_of_ne r2, Pi.single_eq_of_ne r3] at e
  simp at e
end ProPGrothendieck.Birational₂
