import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Restriction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Level
open scoped Pointwise TensorProduct

variable {F : Type} [Field F] [Algebra Qbar F] {d : ℕ} {Z : IntermediateField Qbar F}

def IsDiagonal (Y Z : Set F) (B : Subalgebra Qbar F) (Δ : F) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f g : I → F), (∀ k, f k ∈ B ∧ g k ∈ B) ∧ ∑ k, f k * g k = Δ ∧
    ∀ σ : F →ₐ[Qbar] AlgebraicClosure F, Set.EqOn σ (algebraMap F _) Y → ¬ Set.EqOn σ (algebraMap F _) Z →
      ∑ k, algebraMap F _ (f k) * σ (g k) = 0

namespace IsDiagonal
variable {Y Y' X S : Set F} {B B' : Subalgebra Qbar F} {Δ Δ' : F}

theorem mem (h : IsDiagonal Y S B Δ) : Δ ∈ B := by
  obtain ⟨I, _, f, g, hB, rfl, -⟩ := h
  exact sum_mem fun k _ => mul_mem (hB k).1 (hB k).2

theorem mono (h : IsDiagonal Y S B Δ) (hY : Y ⊆ Y') (hle : B ≤ B') : IsDiagonal Y' S B' Δ := by
  obtain ⟨I, _, f, g, hB, e, h⟩ := h
  exact ⟨I, ‹_›, f, g, fun k => ⟨hle (hB k).1, hle (hB k).2⟩, e, fun σ hσ => h σ (hσ.mono hY)⟩

theorem mul (h : IsDiagonal Y X B Δ) (h' : IsDiagonal X S B Δ') : IsDiagonal Y S B (Δ * Δ') := by
  obtain ⟨I, _, f, g, hB, rfl, h⟩ := h
  obtain ⟨I', _, f', g', hB', rfl, h'⟩ := h'
  refine ⟨I × I', inferInstance, fun k => f k.1 * f' k.2, fun k => g k.1 * g' k.2,
    fun k => ⟨mul_mem (hB _).1 (hB' _).1, mul_mem (hB _).2 (hB' _).2⟩, ?_, fun σ h₁ h₂ => ?_⟩
  · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · trans (∑ k, algebraMap F _ (f k) * σ (g k)) * ∑ k, algebraMap F _ (f' k) * σ (g' k)
    · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [map_mul]; ring
    by_cases hX : Set.EqOn σ (algebraMap F _) X
    · rw [h' σ hX h₂, mul_zero]
    · rw [h σ h₁ hX, zero_mul]

variable (Y S B) in
def ideal : Ideal B where
  carrier := {Δ | IsDiagonal Y S B Δ}
  zero_mem' := ⟨Empty, inferInstance, 0, 0, by simp, by simp, by simp⟩
  add_mem' := by
    rintro Δ Δ' ⟨I, _, f, g, hB, e, h⟩ ⟨I', _, f', g', hB', e', h'⟩
    exact ⟨I ⊕ I', inferInstance, Sum.elim f f', Sum.elim g g', Sum.rec hB hB', by simp [e, e'],
      fun σ h₁ h₂ => by simp [h σ h₁ h₂, h' σ h₁ h₂]⟩
  smul_mem' b Δ h := IsDiagonal.mul (X := Y) (Δ := b.1)
    ⟨Unit, inferInstance, fun _ => b, 1, by simp, by simp, fun σ h₁ h₂ => (h₂ h₁).elim⟩ h

theorem inDifferent {C : Coordinates F d} (hx : ∀ i, C.x i ∈ Z) (hZ : Z.FG) {Δ : Z}
    (h : IsDiagonal (Set.range C.x) Z (Z.toSubalgebra ⊓ regular C.x) Δ) :
    InDifferent (restrict C hx).x Δ := by
  obtain ⟨I, _, f, g, hB, e, h⟩ := h
  have := essFiniteType hZ
  have := isAlgebraic C hx
  have := finiteDimensional (restrict C hx)
  let K := IntermediateField.adjoin Qbar (Set.range (restrict C hx).x)
  let f' (k : I) : Z := ⟨f k, (hB k).1.1⟩
  let g' (k : I) : Z := ⟨g k, (hB k).2.1⟩
  refine ⟨_, f' ∘ (Fintype.equivFin I).symm, g' ∘ (Fintype.equivFin I).symm, fun k =>
    ⟨(mem_regular_restrict C hx).2 (hB _).1.2, (mem_regular_restrict C hx).2 (hB _).2.2⟩, fun δ => ?_⟩
  refine Eq.trans ?_ ((Fintype.equivFin I).symm.sum_comp
    fun k => f' k * trace (restrict C hx).x (g' k * δ)).symm
  apply (algebraMap Z (AlgebraicClosure F)).injective
  have htr (b : Z) : algebraMap Z (AlgebraicClosure F) (trace (restrict C hx).x b) =
      ∑ σ : Z →ₐ[K] AlgebraicClosure F, σ b := trace_eq_sum_embeddings (K := K) _
  simp only [map_sum, map_mul, htr, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm, Finset.sum_eq_single (IsScalarTower.toAlgHom K Z (AlgebraicClosure F))]
  · have : Δ = ∑ k, f' k * g' k := Subtype.ext (by simp [← e, f', g'])
    rw [this, map_sum, Finset.sum_mul]
    simp only [map_mul]
    rfl
  · intro σ _ hσ
    obtain ⟨τ, hτ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := F) (σ.restrictScalars Qbar)
    have hτ (b : Z) : τ b = σ b := DFunLike.congr_fun hτ b
    rw [← Finset.sum_mul]
    refine mul_eq_zero_of_left ?_ _
    simp only [← hτ]
    refine h τ ?_ fun h => hσ (AlgHom.ext fun b => (hτ b).symm.trans (h b.2))
    rintro _ ⟨i, rfl⟩
    exact (hτ ((restrict C hx).x i)).trans (σ.commutes ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩)
  · simp

end IsDiagonal

theorem isDiagonal_one (C : Coordinates F d) {A : Subalgebra Qbar F} (hA : A.FG) (hx : ∀ i, C.x i ∈ A)
    (hD : ∀ i, ∀ f ∈ A, C.D i f ∈ A) : IsDiagonal (Set.range C.x) A A 1 := by
  let P := MvPolynomial (Fin d) Qbar
  let j : P →ₐ[Qbar] A := MvPolynomial.aeval fun i => ⟨C.x i, hx i⟩
  let _ : Algebra P A := j.toRingHom.toAlgebra
  have : Algebra.Etale P A := C.etale hA hx hD
  obtain ⟨e, he, h₁⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := P) (S := A)).1 inferInstance
  obtain ⟨T, rfl⟩ := TensorProduct.exists_finset e
  refine ⟨T, inferInstance, fun k => k.1.1, fun k => k.1.2, fun k => ⟨k.1.1.2, k.1.2.2⟩, ?_, fun σ hσ hne => ?_⟩
  · rw [Finset.sum_coe_sort T fun k => (k.1 * k.2 : F)]
    simpa using congrArg Subtype.val h₁
  let ι := (IsScalarTower.toAlgHom Qbar F (AlgebraicClosure F)).comp A.val
  have hj : (σ.comp A.val).comp j = ι.comp j :=
    MvPolynomial.algHom_ext fun i => by simpa [j, ι, P] using hσ ⟨i, rfl⟩
  let _ : Algebra P (AlgebraicClosure F) := (ι.comp j).toRingHom.toAlgebra
  let φ : A →ₐ[P] AlgebraicClosure F := ⟨ι.toRingHom, fun _ => rfl⟩
  let ψ : A →ₐ[P] AlgebraicClosure F := ⟨(σ.comp A.val).toRingHom, DFunLike.congr_fun hj⟩
  rw [Finset.sum_coe_sort T fun k => algebraMap F _ k.1.1 * σ k.2.1]
  by_contra h₀
  refine hne fun b hb => ?_
  have := congrArg (Algebra.TensorProduct.productMap φ ψ) (he ⟨b, hb⟩)
  simp only [map_mul, map_sub, map_sum, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul,
    mul_one, map_zero] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h₀)

theorem derivation_mem_of_mem_adjoin (D : Derivation Qbar F F) {A : Subalgebra Qbar F} {G : Set F}
    (hG : G ⊆ A) (hD : ∀ g ∈ G, D g ∈ A) {f : F} (hf : f ∈ Algebra.adjoin Qbar G) : D f ∈ A := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg => exact hD g hg
  | algebraMap c => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | mul a b ha' hb' ha hb =>
    simpa using add_mem (mul_mem (Algebra.adjoin_le hG ha') hb) (mul_mem (Algebra.adjoin_le hG hb') ha)

theorem exists_isDiagonal {C : Coordinates F d} {t : Set F} {s : F} {z : Point F} (h : C.IsEtaleAt Z t z)
    (ht : IsLinearSystem Z t) (hZ : Z.FG) (hs : z.InChart t s)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin Qbar ((· / s) '' t)) F) :
    ∃ Δ, z Δ ≠ 0 ∧ IsDiagonal (Set.range C.x) Z (chart Z t s) Δ := by
  obtain ⟨G, hfin, hG⟩ := Subalgebra.fg_def.1 (chart_fg ht hs.1 hZ)
  have hGc : G ⊆ chart Z t s := hG ▸ Algebra.subset_adjoin
  obtain ⟨b, hb, hzb, hu⟩ := hs.exists_denominator ht (u := Set.range C.x ∪ ⋃ i, C.D i '' G)
    ((Set.finite_range _).union (Set.finite_iUnion fun i => hfin.image _)) (by
      simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff, Set.image_subset_iff]
      exact ⟨h.x_mem, fun i g hg => h.D_mem i g (hs.mem_stalk (hGc hg))⟩)
  let A := Algebra.adjoin Qbar (insert b⁻¹ G)
  have hle : chart Z t s ≤ A := hG ▸ Algebra.adjoin_mono (Set.subset_insert _ _)
  have hinv : b⁻¹ ∈ A := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hmem (f) (hf : f ∈ Set.range C.x ∪ ⋃ i, C.D i '' G) : f ∈ A := by
    simpa [z.ne_zero_of_value_ne_zero hzb] using mul_mem hinv (hle (hu f hf))
  have hD (i g) (hg : g ∈ G) : C.D i g ∈ A := hmem _ (.inr (Set.mem_iUnion.2 ⟨i, g, hg, rfl⟩))
  have hA : A ≤ z.localRing ht := Algebra.adjoin_le (Set.insert_subset
    (Point.inv_mem_stalk (hs.mem_stalk hb) hzb) fun g hg => hs.mem_stalk (hGc hg))
  obtain ⟨I, _, f, g, hB, e, hσ⟩ := isDiagonal_one C (A := A) (Subalgebra.fg_def.2 ⟨_, hfin.insert _, rfl⟩)
    (fun i => hmem _ (.inl ⟨i, rfl⟩)) fun i f => derivation_mem_of_mem_adjoin _ Algebra.subset_adjoin (by
      refine Set.forall_mem_insert.2 ⟨?_, hD i⟩
      rw [Derivation.leibniz_inv]
      exact mul_mem (neg_mem (pow_mem hinv 2))
        (derivation_mem_of_mem_adjoin _ (hGc.trans hle) (hD i) (hG ▸ hb)))
  obtain ⟨c, -, hzc, hc⟩ := hs.exists_denominator ht ((Set.finite_range f).union (Set.finite_range g))
    (by rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩); exacts [hA (hB k).1, hA (hB k).2])
  refine ⟨c ^ 2, by simpa using hzc, I, ‹_›, fun k => c * f k, fun k => c * g k,
    fun k => ⟨hc _ (.inl ⟨k, rfl⟩), hc _ (.inr ⟨k, rfl⟩)⟩, ?_, fun σ h₁ h₂ => ?_⟩
  · simp only [mul_mul_mul_comm c _ c, ← Finset.mul_sum, e]; ring
  simp only [map_mul, mul_mul_mul_comm _ _ (σ c), ← Finset.mul_sum]
  refine mul_eq_zero_of_right _ (hσ σ h₁ fun h₃ => h₂ fun y hy => ?_)
  obtain ⟨q, hq, hq₀, hqy⟩ := exists_mul_mem_chart (halg.1 y)
  have hq : q ∈ chart Z t s := Algebra.adjoin_le (by rintro _ ⟨s', hs', rfl⟩; exact div_mem_chart ht hs.1 hs') hq
  have := h₃ (hle (mem_chart.2 ⟨Z.mul_mem hq.1 hy, hqy⟩))
  rw [map_mul, map_mul, h₃ (hle hq)] at this
  exact mul_left_cancel₀ ((map_ne_zero _).2 hq₀) this

theorem isLinearSystem_monomials (C : Coordinates F d) (hx : ∀ i, C.x i ∈ Z) :
    IsLinearSystem Z (insert 1 (Set.range C.x)) where
  finite := (Set.finite_range _).insert 1
  nonempty := Set.insert_nonempty _ _
  zero_notMem := by
    rintro (h | ⟨i, h⟩)
    · exact zero_ne_one h
    · simpa [h] using C.D_x i i
  subset := Set.insert_subset Z.one_mem (Set.range_subset_iff.2 hx)

theorem inChart_monomials {x : Fin d → F} {z : Point F} :
    z.InChart (insert 1 (Set.range x)) 1 ↔ ∀ i, x i ∈ z.ring := by
  simp [Point.InChart]

theorem chart_monomials (x : Fin d → F) : chart Z (insert 1 (Set.range x)) 1 = Z.toSubalgebra ⊓ regular x := by
  ext f
  rw [mem_chart_iff ((Set.finite_range _).insert 1) (Set.mem_insert _ _), Algebra.mem_inf, mem_regular]
  simp only [inChart_monomials]
  rfl

variable {p : ℕ} [Fact p.Prime]

structure NoetherChart (A : PeriodMap p F) (U : Set (Point F)) (z₀ : Point F) where
  d : ℕ
  C : Coordinates F d
  s : F
  Δ : F
  inChart : ∀ z : Point F, (∀ i, C.x i ∈ z.ring) → z.InChart A.t s
  mem : ∀ z : Point F, (∀ i, C.x i ∈ z.ring) → z ∈ U
  isEtaleAt : C.IsEtaleAt A.X A.t z₀
  value_ne_zero : z₀ Δ ≠ 0
  isDiagonal : IsDiagonal (Set.range C.x) A.X (chart A.X A.t s) Δ

theorem nonempty_noetherChart (A : PeriodMap p F) {u₀ : Set F} (hu : u₀.Finite) {z₀ : Point F}
    (hz : z₀ ∈ A.domain u₀) : Nonempty (NoetherChart A (A.domain u₀) z₀) := by
  have ht := A.isLinearSystem
  obtain ⟨d, C₀, -⟩ := A.isSmoothLevel.exists_coordinates
  obtain ⟨s, hs⟩ := ht.exists_inChart z₀
  obtain ⟨b, hb, hzb, hbu⟩ := hs.exists_denominator ht hu hz
  obtain ⟨C, hC, -, hint⟩ := A.isSmoothLevel.exists_normalization C₀
    ((chart_fg ht hs.1 A.fg).sup (Subalgebra.fg_def.2 ⟨{b⁻¹}, Set.finite_singleton _, rfl⟩)) hs
    le_sup_left (show _ ≤ z₀.localRing ht from sup_le (fun _ => hs.mem_stalk)
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 (Point.inv_mem_stalk (hs.mem_stalk hb) hzb))))
  obtain ⟨Δ, hzΔ, hΔ⟩ := exists_isDiagonal hC ht A.fg hs (A.isSmoothLevel.isAlgebraic s hs.1)
  have hin (z : Point F) (h : ∀ i, C.x i ∈ z.ring) : z.InChart A.t s :=
    ⟨hs.1, fun s' hs' => mem_regular.1 (hint _ (Algebra.mem_sup_left (div_mem_chart ht hs.1 hs'))) z h⟩
  refine ⟨d, C, s, Δ, hin, fun z h f hf => ⟨s, hin z h, b, hb, ?_, hbu f hf⟩, hC, hzΔ, hΔ⟩
  exact z.value_ne_zero_iff.2 ⟨z₀.ne_zero_of_value_ne_zero hzb, (hin z h).chart_le hb,
    mem_regular.1 (hint _ (Algebra.mem_sup_right (Algebra.subset_adjoin rfl))) z h⟩

namespace NoetherChart
variable {A : PeriodMap p F} {U : Set (Point F)} {z₀ : Point F} (N : NoetherChart A U z₀)

theorem x_mem (i) : N.C.x i ∈ A.X := Point.mem_of_mem_stalk (N.isEtaleAt.x_mem i)

theorem inChart₀ : z₀.InChart A.t N.s :=
  N.inChart z₀ fun i => Point.mem_ring_of_mem_stalk (N.isEtaleAt.x_mem i)

theorem Δ_mem : N.Δ ∈ chart A.X A.t N.s := N.isDiagonal.mem

theorem chart_le : chart Z A.t N.s ≤ Z.toSubalgebra ⊓ regular N.C.x := fun _ hf =>
  ⟨hf.1, mem_regular.2 fun z hz => (N.inChart z hz).chart_le hf⟩

theorem inDifferent (hZ : Z.FG) (hX : A.X ≤ Z) (he : A.IsEtaleOn Z U) (a : Fin N.d → Qbar) :
    InDifferent (restrict (translate N.C a) (translate_mem N.C (fun i => hX (N.x_mem i)) a)).x
      ⟨N.Δ, hX N.Δ_mem.1⟩ := by
  have h₁ : IsDiagonal.ideal A.X Z (chart Z (insert 1 (Set.range N.C.x)) 1) = ⊤ := by
    by_contra h
    obtain ⟨z, hz, h⟩ := exists_point_of_ne_top (isLinearSystem_monomials N.C fun i => hX (N.x_mem i))
      (Set.mem_insert _ _) h
    rw [inChart_monomials] at hz
    obtain ⟨C, hC⟩ := A.isSmoothLevel.exists_isEtaleAt N.C z
    obtain ⟨Δ, hzΔ, hΔ⟩ := exists_isDiagonal
      (Point.IsUnramified.isEtaleAt (he z (N.mem z hz)) A.isLinearSystem hX hC) (A.isLinearSystem.mono hX) hZ
      (N.inChart z hz) (A.isSmoothLevel.isAlgebraic _ N.inChart₀.1)
    have := hΔ.mono (Y' := A.X) (Set.range_subset_iff.2 fun i => Point.mem_of_mem_stalk (hC.x_mem i))
      (N.chart_le.trans (chart_monomials _).ge)
    exact hzΔ (h ⟨Δ, this.mem⟩ this)
  have h₂ : IsDiagonal A.X Z (chart Z (insert 1 (Set.range N.C.x)) 1) 1 := (Ideal.eq_top_iff_one _).1 h₁
  rw [chart_monomials] at h₂
  obtain ⟨I, _, f, g, hB, e, h⟩ := (N.isDiagonal.mono subset_rfl ((chart_mono hX).trans N.chart_le)).mul h₂
  refine IsDiagonal.inDifferent _ hZ ⟨I, ‹_›, f, g, by rwa [regular_translate], e.trans (mul_one _),
    fun σ hσ => h σ ?_⟩
  rintro _ ⟨i, rfl⟩
  simpa [translate, ← IsScalarTower.algebraMap_apply] using hσ ⟨i, rfl⟩

end NoetherChart
end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Level
