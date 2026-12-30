import Gln.AnabelianGeometry.Foundations.RepresentationTheory.DeterminantCongruence.UniversalTopTerm
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G
open FunctionFieldLanglands FunctionFieldLanglands.ProductFormulaTraceTheory HE HR
open BrauerInductionTensorProduct LocalFrobenius EulerProducts₂ TwistingFormula TopTermIdentity UniversalTopTerm
theorem determinantCongruence_implication_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.DeterminantCongruenceImplication := by
  intro hG hR hO h1 h2 hS l p _ ka K _ _ _ hB R _ _ _ _ Rr S J c₀ D a hl hF hT hFT H χ χ' d d' M W hA r1 r2 r3 r4 b1 b2
  have E : LocalFrobeniusFacts p K := fun H h => (h1 l p ka K hB H h).2
  have L : EulerProductFacts p K (PadicAlgClosure₃ l) := h2 l p ka K hB _
  have o := hA.1
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := hF.fin
  obtain ⟨w1, -, w2, w3, w4⟩ := hF.wi
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen o).isCompact
  obtain ⟨N₀, De, n0, x1, x2, x3, x4, x5, ⟨F, x6⟩, x7⟩ := hG l p ka K hB H Rr o f1 f4
  obtain ⟨N₁, De', n1, y1, y2, y3, y4, y5, -, y7⟩ := hG l p ka K hB H S o f2 f5
  obtain rfl : De = De' := Subgroup.ext fun g => (x2 g).trans (y2 g).symm
  obtain ⟨σ, s1, s2, s3⟩ := res r2 b1 De
  obtain ⟨τ, t1, t2, t3⟩ := res (isOpenKernelRepresentation_mono r4 o le_rfl Set.subset_union_left) b2 De
  obtain ⟨-, -, e, _, e1, -, -, e2⟩ := b1
  obtain ⟨-, -, e', _, e1', -, -, e2'⟩ := b2
  have lp : l.Prime := Fact.out
  have nl : ¬ l ∣ p * e * e' := lp.not_dvd_mul (lp.not_dvd_mul (fun h => hB.2.1 ((Nat.prime_dvd_prime_iff_eq lp hB.1).1 h)) (nd hl e1)) (nd hl e1')
  obtain ⟨O, si, u1, u2⟩ := hO l _ nl
  have : ∀ i, ((![N₀, N₁] : Fin 2 → Subgroup H) i).Normal := Fin.forall_fin_two.2 ⟨n0, n1⟩
  obtain ⟨U, V, k1, k2, k3, k4, k5, k6⟩ := core (O := O) (R := R) hS u1 ![N₀, N₁] (Fin.forall_fin_two.2 ⟨x1, y1⟩) x3 x6
    (Fin.forall_fin_two.2 ⟨x7 F x6, y7 F x6⟩) hl σ τ s2 t2 (s3 _ x5) (t3 _ y5)
  have i1 : InertiaOff₂ (Rr ∪ S) ⊆ InertiaOff₂ Rr := iz_antitone Set.subset_union_left
  have i2 : InertiaOff₂ (Rr ∪ S) ⊆ InertiaOff₂ S := iz_antitone Set.subset_union_right
  have hU : ∀ g : H, g.1 ∈ InertiaOff₂ (Rr ∪ S) → g ∈ U ⊓ V := fun g hg => ⟨k1 (x4 g (.inl (i1 hg))), k2 (y4 g (.inl (i2 hg)))⟩
  have q1 := isOpenKernelRepresentation_mul (isOpenKernelRepresentation_mono w2 o le_top i2) (isOpenKernelRepresentation_mono r1 o le_rfl i1)
  have q2 := isOpenKernelRepresentation_mono r3 o le_rfl (i2.trans Set.subset_union_left)
  have pd : ∀ {x : PadicAlgClosureIntegers₅ l} {m : ℕ}, x ^ m = 1 → m ∣ p * e * e' → x ^ (p * e * e') = 1 := fun h ⟨c, hc⟩ => by rw [hc, pow_mul, h, one_pow]
  have p1 : ∀ g ∈ H, (c₀ * χ) g ^ (p * e * e') = 1 := fun g hg => by
    rw [Pi.mul_apply, mul_pow, pd (w3 g) ⟨e * e', by ring⟩, pd (e2 g hg).1 ⟨p * e', by ring⟩, mul_one]
  have p2 : ∀ g ∈ H, χ' g ^ (p * e * e') = 1 := fun g hg => pd (e2' g hg).1 ⟨p * e, by ring⟩
  have p3 : ∀ g ∈ H, (c₀ * χ * χ') g ^ (p * e * e') = 1 := fun g hg => by rw [Pi.mul_apply, mul_pow, p1 g hg, p2 g hg, mul_one]
  obtain ⟨T, hT1, hT2⟩ := f5
  obtain ⟨s, rfl⟩ := ptAvgVal_ext (E := Cl K) T
  obtain ⟨g, g1, -, g3⟩ := w4 s (by rintro rfl; exact hT2 rfl) hT1
  have g4 : g ∈ H := hA.2 (.inr g1)
  have g5 : (⟨g, g4⟩ : H) ∈ De := y3 (y4 _ (.inr (w1 g1)))
  have g6 : χ g = 1 := o1_one.1 (r1.2.2 g g4 (wildInertiaOver_subset_inertiaOff f3.symm (w1 g1)))
  have g7 : χ' g = 1 := o1_one.1 (r3.2.2 g g4 (.inr g1))
  obtain ⟨n, h, u, a1, -, a3⟩ := hR l p ka K hB H _ O si _ De o (f1.union f2) u1 q1 ⟨_, nl, fun g hg => ⟨u2 _ (p1 g hg), p1 g hg⟩⟩ x2
    ⟨_, g5, by simpa [g6] using g3⟩ _ hU k5
  obtain ⟨n', k, v, c1, c2, c3⟩ := hR l p ka K hB H _ O si _ De o (f1.union f2) u1 (isOpenKernelRepresentation_mul q1 q2) ⟨_, nl, fun g hg => ⟨u2 _ (p3 g hg), p3 g hg⟩⟩ x2
    ⟨_, g5, by simpa [g6, g7] using g3⟩ _ hU k5
  obtain ⟨γ, hγ⟩ := gam E o (divisorCondition E hF hT o (isOpenKernelRepresentation_mono r1 o le_rfl (Set.empty_subset _)) 1)
  simp only [one_mul] at hγ
  let z : O := ⟨_, u2 _ (p2 _ γ.2)⟩
  have key : ∀ m m' (α : H →* Matrix (Fin m) (Fin m) (PadicAlgClosure₃ l)) (β : H →* Matrix (Fin m') (Fin m') (PadicAlgClosure₃ l)), (∀ g ∈ U.toSubgroup, α g = 1) → (∀ g ∈ V.toSubgroup, β g = 1) →
      (m' * (m * n') : ℤ) = m' * (m * n) ∧ Eqn u v h k γ z α β := fun m m' α β d1 d2 => by
    obtain ⟨A, A1, A2⟩ := ext o α d1
    obtain ⟨B, B1, B2⟩ := ext o β d2
    have A3 := A2 _ fun g hg => k1 (x4 g hg)
    have B3 := B2 (InertiaOff₂ S ∪ J) fun g hg => k2 (y4 g (hg.imp_right (w1 ·)))
    rw [← A1, ← B1]
    exact of_topTermTwistingFormula L o a3 c3 hU q1 q2 A3.1 B3.1 (fun g hg => (congrFun A1 g).trans (d1 g hg.1)) (fun g hg => (congrFun B1 g).trans (d2 g hg.2))
      (hγ _ _ _ (hm_sc_algebraMap r3.1 B3.1) m) (hFT H χ χ' m m' A B hA r1 (isOpenKernelRepresentation_mono A3 o le_rfl Set.subset_union_left) r3 B3 (fun g hg hw => A3.2.2 g hg (.inr hw)) trivial)
  obtain rfl : n' = n := by simpa using (key 1 1 1 1 (fun _ _ => rfl) fun _ _ => rfl).1
  have := k6 u v h k γ z a1 c1 c2 fun m m' α β d1 d2 => (key m m' α β d1 d2).2
  rw [← s1, ← t1] at this
  exact topTermTwistingFormula_of (z := z) (γ := γ) a3 c3 r2.1 r4.1 (fun g hg => (congrFun s1 g).trans (k3 g hg.1)) (fun g hg => (congrFun t1 g).trans (k4 g hg.2)) (hγ _ _ _ (hm_sc_algebraMap r3.1 r4.1) d) this
end PadicSections.G
