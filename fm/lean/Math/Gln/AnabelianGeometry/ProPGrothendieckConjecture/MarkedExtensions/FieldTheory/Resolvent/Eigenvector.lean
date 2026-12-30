import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.PowerValueStatements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative Topology
theorem exists_sub_algebraMap_mem_maximal {k S B : Type} [Field k] [IsAlgClosed k] [CommRing S] [CommRing B] [Algebra k S] [Algebra S B] [Algebra.FiniteType k S] [Algebra.IsIntegral S B]
    (m : Ideal B) [m.IsMaximal] (y : B) : ∃ c : k, y - algebraMap S B (algebraMap k S c) ∈ m := by
  have : (m.comap (algebraMap S B)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal m
  let := Ideal.Quotient.field (m.comap (algebraMap S B))
  have : Module.Finite k (S ⧸ m.comap (algebraMap S B)) := finite_of_finite_type_of_isJacobsonRing _ _
  have a : (algebraMap k (S ⧸ m.comap (algebraMap S B))).IsIntegral := Algebra.IsIntegral.isIntegral
  have b : (algebraMap S B).IsIntegral := Algebra.IsIntegral.isIntegral
  obtain ⟨c, e⟩ := (IsAlgClosed.ringHom_bijective_of_isIntegral _ (a.trans _ _ (b.quotient (I := m)))).2 (Ideal.Quotient.mk m y)
  exact ⟨c, Ideal.Quotient.eq.1 e.symm⟩
theorem smul_sub_mem_of_eigenvectors_mem {p : ℕ} [Fact p.Prime] {G B : Type} [Group G] [CommRing B] [IsDomain B] [MulSemiringAction G B] (ψ : AddChar (ZMod p) B) (hψ : ψ.IsPrimitive) (hf : ∀ (g : G) a, g • ψ a = ψ a)
    (l : G →* Multiplicative (ZMod p)) (m : Ideal B) [hm : m.IsPrime] (hp : (p : B) ∉ m) (h : ∀ i ≠ 0, ∀ w : B, (∀ g, g • w = ψ (i * (l g).toAdd) * w) → w ∈ m)
    (z : B) (hz : ∀ g ∈ l.ker, g • z = z) (s : G) : s • z - z ∈ m := by
  by_cases o : l s = 1
  · rw [hz s o, sub_self]; exact zero_mem _
  have o' : (l s).toAdd ≠ 0 := o
  obtain ⟨g, hg⟩ : ∃ g : ZMod p → G, ∀ j, (l (g j)).toAdd = j := ⟨fun j => s ^ (j / (l s).toAdd).val, fun j => by simp [o']⟩
  have e : ∀ u, u • z = g (l u).toAdd • z := fun u => by
    have := hz ((g (l u).toAdd)⁻¹ * u) (by rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]; exact toAdd.injective (hg _))
    rwa [mul_smul, inv_smul_eq_iff] at this
  let w : ZMod p → B := fun i => ∑ j, ψ (-(i * j)) * g j • z
  have w1 : ∀ i u, u • w i = ψ (i * (l u).toAdd) * w i := fun i u => by
    simp only [w, Finset.smul_sum, Finset.mul_sum, smul_mul', hf, ← mul_smul]
    refine Fintype.sum_equiv (Equiv.addLeft (l u).toAdd) _ _ fun j => ?_
    rw [e (u * g j), ← mul_assoc, ← ψ.map_add_eq_mul, map_mul, toAdd_mul, hg]
    congr 2
    simp only [Equiv.coe_addLeft]
    ring
  have w2 : ∑ i, w i = p * z := by
    simp only [w]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← mul_neg, AddChar.sum_mulShift _ hψ, neg_eq_zero]
    have := e 1
    simp only [one_smul, map_one, toAdd_one] at this
    simp [← this]
  refine (hm.mem_or_mem (x := p) ?_).resolve_left hp
  have : (p : B) * s • z = s • (p * z) := by rw [smul_mul']; exact congrArg (· * _) (map_natCast (MulSemiringAction.toRingHom G B s) p).symm
  rw [mul_sub, this, ← w2, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun i _ => ?_
  rw [w1]
  by_cases i0 : i = 0
  · simp [i0]
  · exact sub_mem (m.mul_mem_left _ (h i i0 _ (w1 i))) (h i i0 _ (w1 i))
variable {L Ω : Type} [Field L] [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra.IsAlgebraic L Ω]
open scoped Pointwise in
theorem exists_conj_primes_of_agree_on_invariants (H : Subgroup (Ω ≃ₐ[L] Ω)) {R : Subring Ω} (hR : ∀ s : Ω ≃ₐ[L] Ω, ∀ x ∈ R, s x ∈ R) (P Q : Ideal R) [P.IsPrime] [Q.IsPrime]
    (e : ∀ z : R, (∀ s ∈ H, s z = z) → (z ∈ P ↔ z ∈ Q)) : ∃ t : Ω ≃ₐ[L] Ω, (∀ y, (∀ s ∈ H, s y = y) → t y = y) ∧ ∀ y z : R, z.1 = t y → y ∈ P → z ∈ Q := by
  let N := IntermediateField.fixedField H
  have hN : ∀ y, y ∈ N ↔ ∀ s ∈ H, s y = y := fun y => IntermediateField.mem_fixedField_iff H y
  obtain ⟨q, _⟩ := ExpChar.exists N
  have := expChar_of_injective_algebraMap (algebraMap N Ω).injective q
  have := PerfectRing.ofSurjective N q fun x => by
    obtain ⟨y, h⟩ := IsAlgClosed.exists_pow_nat_eq (x : Ω) (expChar_pos N q)
    exact ⟨⟨y, (hN y).2 fun s o => frobenius_inj Ω q (by rw [frobenius_def, frobenius_def, ← map_pow, h, (hN _).1 x.2 s o])⟩, Subtype.ext h⟩
  have := PerfectRing.toPerfectField N q
  have : IsAlgClosure N Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois N Ω := ⟨⟩
  have : IsInvariantSubring (Ω ≃ₐ[N] Ω) R := ⟨fun g _ hx => hR (g.restrictScalars L) _ hx⟩
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[N] Ω) R := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    convert stabilizer_isOpen_of_isIntegral (K := N) (x : Ω) using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    exact Subtype.ext_iff
  have : Algebra.IsInvariant (FixedPoints.subring R (Ω ≃ₐ[N] Ω)) R (Ω ≃ₐ[N] Ω) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := FixedPoints.subring R (Ω ≃ₐ[N] Ω)) (G := Ω ≃ₐ[N] Ω) P Q (by
    ext ⟨b, hb⟩
    exact e b fun s o => congrArg Subtype.val (hb { s.toRingEquiv with commutes' := fun x => (hN _).1 x.2 s o }))
  refine ⟨g.restrictScalars L, fun y o => g.commutes ⟨y, (hN y).2 o⟩, fun y z h y0 => ?_⟩
  have := (Ideal.smul_mem_pointwise_smul_iff (a := g) (S := P) (x := y)).2 y0
  rw [← hg] at this
  rwa [show z = g • y from Subtype.ext h]
theorem exists_resolvent_ne_zero₂ (c : (Ω ≃ₐ[L] Ω) →* Lˣ) (hc : (c.ker : Set (Ω ≃ₐ[L] Ω)) ∈ 𝓝 1) : ∃ y : Ω, y ≠ 0 ∧ ∀ s, s y = algebraMap L Ω (c s) * y := by
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal L Ω _).1 hc
  have su := AlgEquiv.restrictNormalHom_surjective (F := L) (K₁ := E) Ω
  have q := fun s => (AlgEquiv.restrictNormalHom E).liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv su) ⟨c, (IntermediateField.restrictNormalHom_ker E).le.trans hE⟩ s
  generalize (AlgEquiv.restrictNormalHom E).liftOfRightInverse _ (Function.rightInverse_surjInv su) ⟨c, _⟩ = d at q
  obtain ⟨y, hy⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units (fun σ => Units.map (algebraMap L E : L →* E) (d σ)) fun g h => Units.ext (by
    simp [AlgEquiv.smul_units_def, mul_comm])
  refine ⟨(y : E), by simp, fun s => ?_⟩
  have := congrArg (fun u : Eˣ => ((u : E) : Ω)) (div_eq_iff_eq_mul.1 (hy (AlgEquiv.restrictNormalHom E s)))
  simp only [q] at this
  rw [← AlgEquiv.restrictNormalHom_apply]
  exact this
end ProPGrothendieck.MarkedExtensions₂
