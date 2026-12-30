import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.CartierOperator.MatrixIdentity

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res MvPowerSeries AbsoluteGrothendieck.ClassGroupPTorsion.C TensorProduct Matrix
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
section
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k} {g : ℕ} {d : Derivation k Y.F Y.F} {K D : Dv k Y.F} {P : Fin g → Place k Y.F} {u : Fin g → Y.F}
  {θ : Fin g → Y.F →ₐ[k] LaurentSeries k}
theorem eq_zero_of_componentMatrix_operatorMatrixPow_mulVec (la : LA) {n a a' : ℕ} [hp : Fact (n + 1).Prime] [CharP k (n + 1)] (H : ijD d K D P u θ) (DUi : dualFunctionProperty (n + 1) d K D θ) (PRi : boundedOrderProperty (n + 1) g d K D)
    (c : Y.F →+ Y.F) (h0 : ∀ h, c h ^ (n + 1) = -d^[n + 1 - 1] h) (bh : Module.Basis (Fin a) k (RiemannRochSubmodule₅ (K + (n + 1) • D))) (bw : Module.Basis (Fin a') k (RiemannRochSubmodule₅ (K + (0 + 1) • D)))
    (cw : ∀ h : RiemannRochSubmodule₅ (K + (n + 1) • D), c h ∈ RiemannRochSubmodule₅ (K + (0 + 1) • D)) (o : Fin g) (V : Fin a → MvPowerSeries (Fin g) k) (hV : componentMatrix θ (n + 1) bh *ᵥ V = 0)
    (hc : operatorMatrixPow c bh bw cw g (n + 1) *ᵥ V = 0) : V = 0 := by
  have ha : a + 1 = Fintype.card (Fin g × Fin (n + 1)) + g := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← dim_canonical_add_nsmul_add_one H n o, riemannRochDim_eq_finrank, Module.finrank_eq_card_basis bh, Fintype.card_fin]
  have ha' : a' + 1 = Fintype.card (Fin g × Fin (0 + 1)) + g := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← dim_canonical_add_nsmul_add_one H 0 o, riemannRochDim_eq_finrank, Module.finrank_eq_card_basis bw, Fintype.card_fin]
  have sS := coeffFrobenius_surjective (k := k) (g := g) (n + 1)
  have sI := coeffFrobenius_injective (k := k) (g := g) (n + 1)
  have tw : ∀ v, coeffFrobenius k g (n + 1) ∘ (componentMatrix θ (0 + 1) bw *ᵥ v) = (componentMatrix θ (0 + 1) bw).map (coeffFrobenius k g (n + 1)) *ᵥ (coeffFrobenius k g (n + 1) ∘ v) := fun v =>
    funext fun i => RingHom.map_mulVec (coeffFrobenius k g (n + 1)) _ v i
  have se : ∀ r : MvPowerSeries (Fin g) k, coeffFrobenius k g (n + 1) ∘ (r • (Pi.single (o, Fin.last 0) 1 : Fin g × Fin (0 + 1) → MvPowerSeries (Fin g) k)) = coeffFrobenius k g (n + 1) r • Pi.single (o, Fin.last 0) 1 := fun r => by
    ext1 x
    by_cases h : x = (o, Fin.last 0)
    · simp [h]
    · have e0 : (Pi.single (o, Fin.last 0) 1 : Fin g × Fin (0 + 1) → MvPowerSeries (Fin g) k) x = 0 := Pi.single_eq_of_ne h _
      simp only [Function.comp_apply, Pi.smul_apply, e0, smul_zero, map_zero]
  have t4 : ∀ (q : ℕ) {a₀ : ℕ} (b : Module.Basis (Fin a₀) k (RiemannRochSubmodule₅ (K + (q + 1) • D))) w, ∃ v r, w = componentMatrix θ (q + 1) b *ᵥ v + (r : MvPowerSeries (Fin g) k) • Pi.single (o, Fin.last q) 1 := fun q _ b w => by
    obtain ⟨y, hy, z, hz, e0⟩ := Submodule.mem_sup.1 (sectionComponentModule_sup_span_eq_top H q o ▸ Submodule.mem_top : w ∈ _)
    obtain ⟨v, rfl⟩ := (mem_sectionComponentModule_iff θ (q + 1) b y).1 hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨v, r, e0.symm⟩
  refine eq_zero_of_mulVec_eq_zero_pair la a a' _ _ (componentMatrix θ (n + 1) bh) ((componentMatrix θ (0 + 1) bw).map (coeffFrobenius k g (n + 1))) (operatorMatrixPow c bh bw cw g (n + 1)) (lastComponentProjection k g n) (Pi.single (o, Fin.last n) 1) ha ha'
    (lastComponentProjection_mul_componentMatrix H c h0 bh bw cw) (t4 n bh) (fun w => ?_) (fun r => ?_) (fun i => ⟨_, (mem_sectionComponentModule_iff θ (n + 1) bh _).1 (pow_smul_single_mem_sectionComponentModule H n DUi PRi o i)⟩) V hV hc
  · choose w0 hw0 using fun x => sS (w x)
    obtain ⟨v, r, h⟩ := t4 0 bw w0
    refine ⟨coeffFrobenius k g (n + 1) ∘ v, coeffFrobenius k g (n + 1) r, ?_⟩
    rw [lastComponentProjection_mulVec_single, ← tw, ← se]
    ext1 x
    rw [← hw0 x, h]
    exact map_add (coeffFrobenius k g (n + 1)) _ _
  · rw [lastComponentProjection_mulVec_single]
    obtain ⟨r0, rfl⟩ := sS r
    have un : ¬ IsUnit (coeffFrobenius k g (n + 1) r0) ↔ constantCoeff r0 = 0 := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not, constantCoeff_coeffFrobenius, pow_eq_zero_iff (Nat.succ_ne_zero n)]
    rw [un, ← mem_sectionComponentModule_one_iff H DUi o r0, mem_sectionComponentModule_iff θ (0 + 1) bw]
    constructor
    · rintro ⟨v, hv⟩
      choose v0 hv0 using fun j => sS (v j)
      have e : coeffFrobenius k g (n + 1) ∘ (r0 • (Pi.single (o, Fin.last 0) 1 : Fin g × Fin (0 + 1) → MvPowerSeries (Fin g) k)) = coeffFrobenius k g (n + 1) ∘ (componentMatrix θ (0 + 1) bw *ᵥ v0) := by
        rw [se, tw, hv]
        congr 1
        exact funext fun j => (hv0 j).symm
      exact ⟨v0, funext fun x => sI (congrFun e x)⟩
    · rintro ⟨v0, h0⟩
      exact ⟨coeffFrobenius k g (n + 1) ∘ v0, by rw [← se, h0, tw]⟩
theorem eq_zero_of_exact_forms_components_relation (la : LA) {p : ℕ} [hp : Fact p.Prime] [CharP k p] (H : ijD d K D P u θ) (DUi : dualFunctionProperty p d K D θ) (PRi : boundedOrderProperty p g d K D) (c : Y.F →+ Y.F)
    (hc : ∀ h, c h ^ p = -d^[p - 1] h ∧ (∀ a, c (a ^ p * h) = a * c h) ∧ (c h = 0 ↔ ∃ f, h = d f) ∧ (c h = h ↔ ∃ f, h = d f / f) ∧ ∀ E, h ∈ LL (K + p • E) → c h ∈ LL (K + E))
    (m : ℕ) (f : Fin m → Y.F) (v : Fin m → MvPowerSeries (Fin g) k) (hf : ∀ a, d (f a) ∈ LL (K + p • D)) (li : LinearIndependent k fun a => d (f a))
    (hv : ∀ i, ∀ r < p, ∑ a, v a * al θ p i r (d (f a)) = 0) : v = 0 := by
  rcases Nat.eq_zero_or_pos g with g0 | gp
  · ext1 a
    exfalso
    have : FiniteDimensional k (RiemannRochSubmodule₅ K) := finiteDimensional_riemannRochSpace₂ K
    have bot : RiemannRochSubmodule₅ K = ⊥ := Submodule.finrank_eq_zero.1 (by rw [← riemannRochDim_eq_finrank, (dm_and_deg_canonical H).1, g0])
    have : IsEmpty (Fin g) := by
      rw [g0]
      infer_instance
    have D0 : D = 0 := by rw [H.hD, Finset.univ_eq_empty, Finset.sum_empty]
    have m0 : d (f a) ∈ RiemannRochSubmodule₅ K := Submodule.subset_span (by
      have := hf a
      rwa [D0, smul_zero, add_zero] at this)
    rw [bot, Submodule.mem_bot] at m0
    exact li.ne_zero a m0
  · obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
    have : FiniteDimensional k (RiemannRochSubmodule₅ (K + (n + 1) • D)) := finiteDimensional_riemannRochSpace₂ _
    have : FiniteDimensional k (RiemannRochSubmodule₅ (K + (0 + 1) • D)) := finiteDimensional_riemannRochSpace₂ _
    have cw : ∀ h : RiemannRochSubmodule₅ (K + (n + 1) • D), c h ∈ RiemannRochSubmodule₅ (K + (0 + 1) • D) := fun h => Submodule.subset_span (by
      rw [zero_add, one_smul]
      exact (hc h).2.2.2.2 D ((mem_riemannRochSpace _ _).1 h.2))
    obtain ⟨bh⟩ : Nonempty (Module.Basis (Fin (Module.finrank k (RiemannRochSubmodule₅ (K + (n + 1) • D)))) k (RiemannRochSubmodule₅ (K + (n + 1) • D))) := ⟨Module.finBasis k _⟩
    obtain ⟨bw⟩ : Nonempty (Module.Basis (Fin (Module.finrank k (RiemannRochSubmodule₅ (K + (0 + 1) • D)))) k (RiemannRochSubmodule₅ (K + (0 + 1) • D))) := ⟨Module.finBasis k _⟩
    obtain ⟨w, hw⟩ : ∃ w : Fin m → RiemannRochSubmodule₅ (K + (n + 1) • D), ∀ a, (w a : Y.F) = d (f a) := ⟨fun a => ⟨_, Submodule.subset_span (hf a)⟩, fun _ => rfl⟩
    obtain ⟨V, hV⟩ : ∃ V : Fin (Module.finrank k (RiemannRochSubmodule₅ (K + (n + 1) • D))) → MvPowerSeries (Fin g) k, ∀ j, V j = ∑ a, C (bh.repr (w a) j) * v a := ⟨_, fun _ => rfl⟩
    have hA : componentMatrix θ (n + 1) bh *ᵥ V = 0 := by
      ext1 x
      have e3 : ∀ a, componentVector θ (n + 1) (d (f a)) x = ∑ j, componentVector θ (n + 1) (bh j : Y.F) x * C (bh.repr (w a) j) := fun a => by
        rw [← hw a]
        exact congrFun (componentVector_eq_mulVec θ (n + 1) bh (w a)) x
      show ∑ j, componentVector θ (n + 1) (bh j : Y.F) x * V j = 0
      simp_rw [hV, Finset.mul_sum]
      rw [Finset.sum_comm, ← hv x.1 x.2 x.2.2]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← componentVector_apply θ (n + 1) (d (f a)) x, e3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hC : operatorMatrixPow c bh bw cw g (n + 1) *ᵥ V = 0 := by
      ext1 b
      show ∑ j, C (bw.repr ⟨c (bh j), cw (bh j)⟩ b ^ (n + 1)) * V j = 0
      simp_rw [hV, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      have key := operator_matrix_pow_exact_form_eq_zero c (fun h z => (hc h).2.1 z) bh bw cw (w a) (by
        rw [hw]
        exact ((hc _).2.2.1).2 ⟨f a, rfl⟩) b
      have e4 : ∑ j, C (bw.repr ⟨c (bh j), cw (bh j)⟩ b ^ (n + 1)) * (C (bh.repr (w a) j) * v a) =
          C (∑ j, bw.repr ⟨c (bh j), cw (bh j)⟩ b ^ (n + 1) * bh.repr (w a) j) * v a := by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by
          rw [map_mul]
          ring
      rw [e4, key, map_zero, zero_mul]
    have V0 := eq_zero_of_componentMatrix_operatorMatrixPow_mulVec la H DUi PRi c (fun h => (hc h).1) bh bw cw ⟨0, gp⟩ V hA hC
    ext a e
    have z : ∀ j, ∑ a, bh.repr (w a) j * coeff e (v a) = 0 := fun j => by
      have := congrArg (coeff e) (congrFun V0 j)
      rw [hV, map_sum] at this
      simpa [coeff_C_mul] using this
    have s0 : ∑ a, coeff e (v a) • w a = 0 := bh.repr.injective (by
      ext j
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply]
      rw [← z j]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _)
    have s : ∑ a, coeff e (v a) • d (f a) = 0 := by
      have := congrArg Subtype.val s0
      simpa [AddSubmonoidClass.coe_finsetSum, hw] using this
    simpa using Fintype.linearIndependent_iff.1 li _ s a
end
theorem noExactFormAtMovingPoint_of : HS → FunctionFieldAuxiliaryStatement → RiemannRochWithForms → PrescribedPrincipalParts → OperatorOnForms → LA → DualFunctionStatement → BoundedOrderStatement → NoExactFormAtMovingPoint := by
  intro _ hl rk sd ca la du pr p hp k _ _ _ Y d x dx g t K hg ht hk P u θ D inj lx hD ns m f v hf li hv
  have H : ijD d K D P u θ :=
    { lx := fun i => (lx i).1
      du := fun i => (lx i).2
      hD := hD
      ns := ns
      sd := fun n φ => sd p k Y d x dx g t K hg ht hk (Fin g) P u θ n φ inj fun i => (lx i).1
      rk := rk p k Y d x dx g t K hg ht hk
      hl := fun i a j => by
        have := (hl p k Y d x dx (P i) (u i) (lx i).1.1).2 (θ i) (lx i).1 a j
        rwa [(lx i).2, div_one] at this }
  obtain ⟨c, hc, -⟩ := ca p k Y d x dx g t K hg ht hk
  exact eq_zero_of_exact_forms_components_relation la H (du p k Y d x dx g t K hg ht hk P u θ D inj lx hD ns) (pr p k Y d x dx g t K hg ht hk P u θ D inj lx hD ns) c hc m f v hf li hv
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
