import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CompleteCurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightsOfDouble.RationalCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.ImageOverPadicClosure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CurvesBelowTowersStatements Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily Ine)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [T2Space Q]
theorem three_le_two_mul_genus_add_of_noncomm {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n Q) {u v : Q} (h : u * v * u⁻¹ * v⁻¹ ≠ 1) : 3 ≤ 2 * g + n := by
  by_contra c
  have k : ∀ a : Q, (∀ b ∈ Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (ofAdd 1), Commute a b) → ∀ b, Commute a b := fun a o b =>
    mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun (continuous_hom_ext_of_topological_generators S.dense (MulAut.conj a).toMonoidHom (.id Q) (continuous_mulAut_conj₅ a) continuous_id fun b m => (o b m).mul_inv_cancel) b)
  refine h (mul_inv_eq_one.2 (k u (fun a m => (k a ?_ u).symm) v).mul_inv_cancel)
  have o := S.one
  have : g = 0 ∧ n = 0 ∨ g = 0 ∧ n = 1 ∨ g = 0 ∧ n = 2 ∨ g = 1 ∧ n = 0 := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp
  · simp [CuspidalExtension.rel] at o
    simp [o]
  · simp only [CuspidalExtension.rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, one_mul] at o
    have e : Commute (S.c 0 (ofAdd 1)) (S.c 1 (ofAdd 1)) := o.trans (mul_eq_one_comm.1 o).symm
    obtain (⟨i, -⟩ | ⟨i, -⟩) | ⟨i, rfl⟩ := m
    exacts [i.elim0, i.elim0, by fin_cases i <;> simp [or_imp, forall_and, e, e.symm]]
  · simp only [CuspidalExtension.rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at o
    have e : Commute (S.a 0) (S.b 0) := mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 o)
    obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, -⟩ := m
    exacts [by simp [Subsingleton.elim i 0, or_imp, forall_and, e], by simp [Subsingleton.elim i 0, or_imp, forall_and, e.symm], i.elim0]
theorem nonempty_algebraicClosure_algEquiv (N Ω : Type) [Field N] [Field Ω] [Algebra N Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic N Ω] : Nonempty (AlgebraicClosure N ≃ₐ[N] Ω) :=
  have : IsAlgClosure N Ω := ⟨‹_›, ‹_›⟩
  ⟨IsAlgClosure.equiv N _ Ω⟩
section
variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {M : IntermediateField k Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Q} {𝓘 : Set (Set Q)}
theorem mem_sUnion_of_mem_cyc_conj_stabilizer (H : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M C h) {V : ValuationSubring Ω} (hV : IsPlaceTrivialOnConstants k V) {s : Ge M} (hs : ∀ z, z ∈ V ↔ s.1 z ∈ V) (q : Q) {y : Q} (hy : y ∈ Cyc (q * h s * q⁻¹)) : y ∈ ⋃₀ 𝓘 := by
  obtain ⟨hC, hc, sj, -, -, rfl⟩ := H
  have : IsAlgClosed (algebraicClosure k Ω) := IsAlgClosure.isAlgClosed k
  have : CharZero (algebraicClosure k Ω) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have := hC.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨u, rfl⟩ := sj q
  let W := V.comap u.1.symm.toRingEquiv.toRingHom
  have mW : ∀ z, z ∈ W ↔ u.1.symm z ∈ V := fun _ => .rfl
  have hW : IsPlaceTrivialOnConstants k W := ⟨fun e => hV.1 (eq_top_iff.2 fun z _ => by simpa using (mW (u.1 z)).1 (e ▸ trivial)), fun z a => (mW z).2 (hV.2 _ (isAlgebraic_algEquiv_apply M u.1⁻¹ a))⟩
  let D : Subgroup (Ge M) :=
    { carrier := {t | ∀ z, z ∈ W ↔ t.1 z ∈ W}
      one_mem' := fun _ => .rfl
      mul_mem' := fun {a b} ha hb z => (hb z).trans (ha _)
      inv_mem' := fun {a} ha z => by rw [ha (a⁻¹.1 z)]; simp }
  have cD : IsClosed (D : Set (Ge M)) := by
    show IsClosed {t : Ge M | ∀ z, z ∈ W ↔ t.1 z ∈ W}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z => ⟨((isLocallyConstant_algEquiv_apply₄ z).comp_continuous continuous_subtype_val) {w | z ∈ W ↔ w ∈ W}ᶜ⟩
  obtain ⟨t, m, rfl⟩ := cyc_le_of_isClosed_of_mem (D := D.map h) (cD.isCompact.image hc).isClosed ⟨u * s * u⁻¹, fun z => by
    rw [mW, mW, hs]; simp [AlgEquiv.aut_inv], by simp⟩ hy
  exact ⟨_, ⟨W, hW, rfl⟩, t, ((geometricGroup_comparison p k Ω M C hC).2.2.2.1 W hW t).1 m, rfl⟩
omit [Pf Q] [T2Space Q] in
theorem exists_curve_over_closure_of_constants (H : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M C h) (θ : Qb p →+* Ω) (ι : Qb p ≃+* algebraicClosure k Ω) (hι : ∀ c, (ι c : Ω) = θ c) : ∃ (N : Type) (_ : Field N) (_ : Algebra (RatFunc (Qb p)) N)
    (_ : FiniteDimensional (RatFunc (Qb p)) N) (_ : Algebra (Qb p) N) (_ : IsScalarTower (Qb p) (RatFunc (Qb p)) N) (_ : Algebra M N) (_ : Normal M N) (e : AlgebraicClosure N ≃+* Ω)
    (ω : ClassGroupPTorsion.GaM N ≃* Ge M) (S : Finset (Place (Qb p) N)), (∀ c, e (algebraMap N _ (algebraMap _ _ c)) = θ c) ∧ (∀ c : M, e (algebraMap N _ (algebraMap _ _ c)) = c) ∧
      (∀ δ z, (ω δ).1 (e z) = e (δ z)) ∧ (∀ V, V ∈ S ↔ V.1.comap (algebraMap M N) ∈ C) ∧ Grp p S (h.comp ω.toMonoidHom) := by
  classical
  obtain ⟨hC, hc, sj, hk, -⟩ := H
  let K := algebraicClosure k Ω
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k _).injective
  have := hC.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  obtain ⟨⟨g, gn⟩, _, fx, -, ψ, S, c1, -, ψ1, mS, nu⟩ := geometricGroup_comparison p k Ω M C hC
  let _ : Algebra M (GeometricFunctionField M) := (geometricFunctionFieldInclusion M).toAlgebra
  have : Normal M (GeometricFunctionField M) := by
    let N : IntermediateField M Ω := (GeometricFunctionField M).toSubfield.toIntermediateField fun x => (geometricFunctionFieldInclusion M x).2
    have : Normal M N := IntermediateField.normal_iff_forall_map_le'.2 fun σ => by
      rintro _ ⟨x, m, rfl⟩
      refine (fx _).2 fun s => ?_
      have := (fx x).1 m ⟨σ⁻¹ * s.1 * σ, (mem_Ge_iff_fixes_algebraic _ _).2 fun z a => by simp [(mem_Ge_iff_fixes_algebraic _ _).1 s.2 _ (isAlgebraic_algEquiv_apply M σ a)]⟩
      simpa using congrArg σ this
    exact this
  let _ : Algebra (Qb p) (GeometricFunctionField M) := ((algebraMap K (GeometricFunctionField M)).comp ι.toRingHom).toAlgebra
  obtain ⟨_, _, _, -⟩ : IsFunctionFieldOfGenus (Qb p) (GeometricFunctionField M) g := @genus_transport_of_ringEquiv K (Qb p) _ _ _ _ _ _ ι.symm.toRingHom.toAlgebra ι.symm.surjective _ _ _ _ _ _ (.refl _)
    (fun c => congrArg (algebraMap K (GeometricFunctionField M)) (ι.apply_symm_apply c).symm) g gn
  obtain ⟨e⟩ := nonempty_algebraicClosure_algEquiv (GeometricFunctionField M) Ω
  let τ : Place K (GeometricFunctionField M) ≃ Place (Qb p) (GeometricFunctionField M) := Equiv.subtypeEquivRight fun V => and_congr_left' ι.surjective.forall
  have G : Grp p (S.map τ.toEmbedding) (h.comp ψ.toMonoidHom) := ⟨hc.comp c1, sj.comp ψ.surjective, fun γ => by
    refine .trans (by rw [← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out, ← hk]; rfl) ((nu γ).trans (forall₄_congr fun N _ _ _ => imp_congr_left ?_))
    exact τ.forall_congr fun V => by simp only [Finset.mem_map_equiv, τ.symm_apply_apply]; rfl⟩
  refine ⟨GeometricFunctionField M, _, _, ‹_›, _, ‹_›, _, ‹_›, e.toRingEquiv, (AlgEquiv.autCongr e).trans ψ, _, fun c => (e.commutes _).trans (hι c), fun c => e.commutes _,
    fun δ z => (ψ1 _ _).trans (congrArg (fun y => e (δ y)) (e.symm_apply_apply z)), fun V => Finset.mem_map_equiv.trans (mS _), maxProPQuotient_comp_autCongr e G⟩
end
end ProPGrothendieck.MarkedSurfaceGroups
