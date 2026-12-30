import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Traces.UnipotentMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.TwistedRanks.FiniteOrderTwists

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Multiplicative Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q]
theorem dr_add_le {K K' : Subgroup (MulAut Q)} {a} (h : dr K a ≤ K') (b) : dr K (a + b) ≤ dr K' b := by
  induction b with
  | zero => simpa [dr, ← MonoidHom.range_eq_map] using h
  | succ b i => rw [← add_assoc, dr, dr, derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator, Subgroup.map_commutator]; exact Subgroup.commutator_mono i i
theorem exists_matrix_rep_of_comp_mem_span {G : Subgroup (MulAut Q)} {r} {l : Fin r → Q → ℂ_[p]} (li : LinearIndependent ℂ_[p] l) (h : ∀ k ∈ G, ∀ i, l i ∘ k ∈ span ℂ_[p] (Set.range l)) :
    ∃ ρ : G →* Matrix (Fin r) (Fin r) ℂ_[p], ∀ k i, l i ∘ k.1 = ∑ j, ρ k i j • l j := by
  choose ρ e using fun (k : G) i => (mem_span_range_iff_exists_fun _).1 (h k k.2 i)
  have u := Fintype.linearIndependent_iffₛ.1 li
  refine ⟨⟨⟨fun k => Matrix.of (ρ k), Matrix.ext fun i => u _ _ ((e 1 i).trans (by simp [Matrix.one_apply]))⟩, fun k k' => Matrix.ext fun i => u _ _ ((e _ i).trans ?_)⟩, fun k i => (e k i).symm⟩
  simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, e]
  show (l i ∘ k.1) ∘ k'.1 = _
  rw [← e]; ext; simp
theorem ul_of_dense {E Γ Γ' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group Γ] [Group Γ'] {r s} {ρ : Γ' →* Matrix (Fin r) (Fin r) ℂ_[p]} {ρ' : Γ' →* Matrix (Fin s) (Fin s) ℂ_[p]}
    (π : E →* Γ') (i : Γ →* Γ') (o : Function.Surjective π) (d : Dense (π ⁻¹' Set.range i)) (c : Continuous (ρ ∘ π)) (h : HasNoCommonFactor (ρ.comp i) (ρ'.comp i)) : HasNoCommonFactor ρ ρ' := by
  obtain ⟨b, u, v⟩ := h
  simp only [MonoidHom.comp_apply, map_inv] at u v
  refine ⟨b.mapDomain i, fun a => by rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul]), u], fun S S' t l m => ?_⟩
  obtain ⟨a, x, y, z⟩ := v S S' (fun k => t _) l fun a n => by have := m a n; rwa [Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])] at this
  refine ⟨a, x, y, o.forall.2 fun g => closure_minimal (s := π ⁻¹' Set.range i) (t := {g | ρ (π g) * a * ρ (π g)⁻¹ - a ∈ S'}) (fun g ⟨k, e⟩ => show _ ∈ S' from e ▸ z k) ?_ (d g)⟩
  simp only [← map_inv π]
  exact S'.closed_of_finiteDimensional.preimage (((c.mul continuous_const).mul (c.comp continuous_inv)).sub continuous_const)
variable {O U : Subgroup Q}
def kaE (h : O ≤ U) : (U → ℂ_[p]) →ₗ[ℂ_[p]] Q → ℂ_[p] := .pi fun q => if m : q ∈ O then .proj ⟨q, h m⟩ else 0
variable (h : O ≤ U)
theorem extendByZero_of_mem₃ (c : U → ℂ_[p]) {q} (m : q ∈ O) : kaE h c q = c ⟨q, h m⟩ := by simp [kaE, m]
theorem extendByZero_of_notMem₂ (c : U → ℂ_[p]) {q} (m : q ∉ O) : kaE h c q = 0 := by simp [kaE, m]
variable {χ : Pt p U} (o : ∀ y : U, y.1 ∈ O ↔ χ y = 1)
include o
theorem extendByZero_comp_aut {k : MulAut Q} {k' : MulAut U} (e : ∀ y, (k' y).1 = k y) (t : ∀ y, χ (k' y) = χ y) : (∀ q, k q ∈ O ↔ q ∈ O) ∧ ∀ c : U → ℂ_[p], kaE h (c ∘ k') = kaE h c ∘ k := by
  have a : ∀ y : U, k y ∈ O ↔ y.1 ∈ O := fun y => by rw [← e, o, o, t]
  have b : ∀ q, k q ∈ O ↔ q ∈ O := fun q => ⟨fun m => by
    obtain ⟨y, s⟩ := k'.surjective ⟨_, h m⟩
    obtain rfl := k.injective ((e y).symm.trans (congrArg Subtype.val s))
    exact (a y).1 m, fun m => (a ⟨q, h m⟩).2 m⟩
  refine ⟨b, fun c => funext fun q => (em (q ∈ O)).elim (fun m => ?_) fun m => (extendByZero_of_notMem₂ h _ m).trans (extendByZero_of_notMem₂ h _ (mt (b q).1 m)).symm⟩
  exact (extendByZero_of_mem₃ h _ m).trans (.trans (congrArg c (Subtype.ext (e _))) (extendByZero_of_mem₃ h _ ((b q).2 m)).symm)
theorem bc_le_ker_extendByZero : TwistedCoboundaries χ ≤ LinearMap.ker (kaE h) := span_le.2 (Set.singleton_subset_iff.2 (funext fun q => (em (q ∈ O)).elim (fun m => (extendByZero_of_mem₃ h _ m).trans (sub_eq_zero.2 ((o _).1 m))) (extendByZero_of_notMem₂ h _)))
variable [TopologicalSpace Q]
theorem mem_bc_of_extendByZero_eq_zero {c} (m : c ∈ ContinuousTwistedCocycles χ) (z : kaE h c = 0) : c ∈ TwistedCoboundaries χ := by
  have c1 := (mem_continuousTwistedCocycles_iff₂.1 m).2
  have a : ∀ y, χ y = 1 → c y = 0 := fun y e => (extendByZero_of_mem₃ h c ((o y).2 e)).symm.trans (congrFun z y)
  by_cases n : ∀ y, χ y = 1
  · exact (funext fun y => a y (n y) : c = 0) ▸ zero_mem _
  obtain ⟨v, n⟩ := not_forall.1 n
  refine mem_span_singleton.2 ⟨c v / (χ v - 1), funext fun u => ?_⟩
  have := c1 (u * v) ((u * v)⁻¹ * (v * u))
  rw [a ((u * v)⁻¹ * _) (by rw [map_mul, map_mul, mul_comm (χ v), ← map_mul, ← map_mul, inv_mul_cancel, map_one]), mul_inv_cancel_left, c1, c1] at this
  have := sub_ne_zero.2 n
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  grind
theorem hom_extendByZero_of_mem_cocycles [IsTopologicalGroup Q] (op : IsOpen (O : Set Q)) {c} (m : c ∈ ContinuousTwistedCocycles χ) : IsZeroExtendedHom O (kaE h c) := by
  obtain ⟨c0, c1⟩ := mem_continuousTwistedCocycles_iff₂.1 m
  refine ⟨?_, fun _ => extendByZero_of_notMem₂ h c, fun x a y b => ?_⟩
  · rw [← continuousOn_univ, ← Set.union_compl_self (O : Set Q)]
    exact .union_of_isOpen (continuousOn_iff_continuous_domRestrict.2 ((c0.comp (continuous_inclusion h)).congr fun y => (extendByZero_of_mem₃ h c y.2).symm))
      (continuousOn_const.congr fun _ => extendByZero_of_notMem₂ h c) op (O.isClosed_of_isOpen op).isOpen_compl
  · rw [extendByZero_of_mem₃ h c a, extendByZero_of_mem₃ h c b, extendByZero_of_mem₃ h c (mul_mem a b), ← one_mul (c ⟨y, _⟩), ← (o ⟨x, h a⟩).1 a, ← c1]; rfl
theorem extendByZero_basis_sub_mem_bc {r} {c : Fin r → ContinuousTwistedCocycles χ} (li : LinearIndependent ℂ_[p] fun i => kaE h (c i).1) : LinearIndependent ℂ_[p] ((TwistedCoboundaries χ).mkQ ∘ (↑) ∘ c) ∧ ∀ (k : MulAut Q) (k' : MulAut U) (ρ : Fin r → ℂ_[p]) i, Continuous k' → (∀ y, (k' y).1 = k y) →
    (∀ y, χ (k' y) = χ y) → kaE h (c i).1 ∘ k = ∑ j, ρ j • kaE h (c j).1 → (c i).1 ∘ k' - ∑ j, ρ j • (c j).1 ∈ TwistedCoboundaries χ :=
  ⟨.of_comp (liftQ _ _ (bc_le_ker_extendByZero h o)) li, fun _ _ _ _ a e t s => mem_bc_of_extendByZero_eq_zero h o (sub_mem (comp_aut_mem_zc a t (c _).2) (sum_mem fun j _ => smul_mem _ _ (c j).2)) (by simp [(extendByZero_comp_aut h o e t).2, s])⟩
omit o h
theorem pq_of_ho₂ {N : Subgroup Q} (n : IsOpenCharacteristicSubgroup N) (le : N ≤ O) {φ : Q → ℂ_[p]} (h : IsZeroExtendedHom O φ) : IsPolynomialAlongLayer φ := by
  refine ⟨h.1, N, 2, n, fun l e m => funext fun q => ?_⟩
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 e
  have a := le (m x (by simp))
  have b := le (m y (by simp))
  show φ (y * (x * q)) - φ (x * q) - (φ (y * q) - φ q) = 0
  by_cases c : q ∈ O
  · rw [h.2.2 _ b _ (mul_mem a c), h.2.2 _ b _ c]; ring
  · simp [h.2.1, O.mul_mem_cancel_left, a, b, c]
theorem hasNoCommonFactor_of_automorphism_closure [IsTopologicalGroup Q] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (κ : E →* MulAut Q) (c : Continuous fun z : E × Q => κ z.1 z.2) {D} (le : D ≤ κ.range) (op : IsOpen (O : Set Q))
    {r} {l : Fin r → Q → ℂ_[p]} (li : LinearIndependent ℂ_[p] l) (cl : ∀ i, Continuous (l i)) (h : ∀ k ∈ D, (∀ y ∈ O, k y ∈ O) ∧ ∀ i, l i ∘ k ∈ span ℂ_[p] (Set.range l)) :
    ∃ (F : Subgroup E) (t : D ≤ (κ.comp F.subtype).range) (ρ : _ →* Matrix (Fin r) (Fin r) ℂ_[p]), IsClosed (F : Set E) ∧ (∀ k ∈ (κ.comp F.subtype).range, ∀ y ∈ O, k y ∈ O) ∧ (∀ k i, l i ∘ k.1 = ∑ j, ρ k i j • l j) ∧
      ∀ s (ρ' : _ →* Matrix (Fin s) (Fin s) ℂ_[p]), HasNoCommonFactor (ρ.comp (Subgroup.inclusion t)) (ρ'.comp (Subgroup.inclusion t)) → HasNoCommonFactor ρ ρ' := by
  let F := (D.comap κ).topologicalClosure
  have t : D ≤ (κ.comp F.subtype).range := fun k m => by obtain ⟨g, rfl⟩ := le m; exact ⟨⟨g, Subgroup.le_topologicalClosure _ m⟩, rfl⟩
  have a : ∀ y, Continuous (κ · y) := fun y => c.comp (.prodMk_left y)
  have b : ∀ i, Continuous fun g => l i ∘ κ g := fun i => continuous_pi fun y => (cl i).comp (a y)
  have : FiniteDimensional ℂ_[p] (span ℂ_[p] (Set.range l)) := .span_of_finite _ (Set.finite_range _)
  obtain ⟨ρ, e⟩ := exists_matrix_rep_of_comp_mem_span (G := (κ.comp F.subtype).range) li (by
    rintro _ ⟨g, rfl⟩ i
    exact ((span ℂ_[p] (Set.range l)).closed_of_finiteDimensional.preimage (b i)).closure_subset_iff.2 (fun g m => (h (κ g) m).2 i) g.2)
  refine ⟨F, t, ρ, isClosed_closure, ?_, e, fun s ρ' => ul_of_dense _ _ (MonoidHom.rangeRestrict_surjective _) (Subtype.dense_iff.2 (closure_mono fun g m => ⟨⟨g, Subgroup.le_topologicalClosure _ m⟩, ⟨⟨_, m⟩, rfl⟩, rfl⟩)) (continuous_pi fun i => ?_)⟩
  · rintro _ ⟨g, rfl⟩ y m
    exact ((O.isClosed_of_isOpen op).preimage (a y)).closure_subset_iff.2 (fun g n => (h (κ g) n).1 y m) g.2
  · exact (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 li.fintypeLinearCombination_injective)).isInducing.continuous_iff.2 (((b i).comp continuous_subtype_val).congr fun g => e ⟨_, g, rfl⟩ i)
end ProPGrothendieck.VirtuallySolubleAction
