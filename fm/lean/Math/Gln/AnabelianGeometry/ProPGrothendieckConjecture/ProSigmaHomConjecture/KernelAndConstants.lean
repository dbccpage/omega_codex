import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.AlgebraicSubextensionFinite

noncomputable section
namespace ProPGrothendieck
open IntermediateField

theorem proSigmaKernel_singleton_eq_maxProPUnramifiedKernel {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (C : Set (ValuationSubring L)) {p : ℕ}
    (hp : p.Prime) : NuS L C {p} = MaxProPUnramifiedKernel L C p := by
  refine congrArg sInf (Set.ext fun U => and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ⟨fun h => ?_, ?_⟩)
  · refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (fun z => ?_) fun a b => h _ a b⟩
    have h2 : 2 = p := h 2 Nat.prime_two (z ▸ dvd_zero 2)
    have h3 : 3 = p := h 3 Nat.prime_three (z ▸ dvd_zero 3)
    omega
  · rintro ⟨n, h⟩ q a b
    exact (Nat.prime_dvd_prime_iff_eq a hp).1 (a.dvd_of_dvd_pow (h ▸ b))

section
variable {K K1 Ω : Type} [Field K] [Field K1] [Field Ω] [Algebra K K1] [Algebra K1 Ω] [Algebra K Ω] [IsScalarTower K K1 Ω]
  [Algebra.IsAlgebraic K K1]
variable (K K1) in
theorem isAlgebraic_iff_of_constantExtension (x : Ω) : IsAlgebraic K1 x ↔ IsAlgebraic K x := ⟨fun h => h.restrictScalars K, fun h => h.tower_top K1⟩

def constantsKernel (M : IntermediateField K1 Ω) (C : Set (ValuationSubring M)) (p : ℕ) (S : Set Ω) : Subgroup (Ω ≃ₐ[M] Ω) :=
  (sInf {U : Subgroup (fixingSubgroup (Ω ≃ₐ[M] Ω) S) | U.Normal ∧ IsOpen (U : Set (fixingSubgroup (Ω ≃ₐ[M] Ω) S)) ∧ (∃ e, U.index = p ^ e) ∧
    ∀ V : ValuationSubring Ω, (V ≠ ⊤ ∧ ∀ x, x ∈ S → x ∈ V) → V.comap (algebraMap M Ω) ∉ C →
      ∀ s : fixingSubgroup (Ω ≃ₐ[M] Ω) S, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U}).map (Subgroup.subtype _)

theorem setOf_isAlgebraic_eq_of_constantExtension : {x : Ω | IsAlgebraic K x} = {x : Ω | IsAlgebraic K1 x} := Set.ext fun x => (isAlgebraic_iff_of_constantExtension K K1 x).symm

theorem hn_ge (M : IntermediateField K1 Ω) : Ge (M.restrictScalars K) = Ge M :=
  congrArg (fixingSubgroup (Ω ≃ₐ[M] Ω)) setOf_isAlgebraic_eq_of_constantExtension

theorem maxProPUnramifiedKernel_restrictScalars_map (M : IntermediateField K1 Ω) (C : Set (ValuationSubring M)) (p : ℕ) :
    (MaxProPUnramifiedKernel (M.restrictScalars K) C p).map (Ge (M.restrictScalars K)).subtype = (MaxProPUnramifiedKernel M C p).map (Ge M).subtype :=
  congrArg (constantsKernel M C p) (setOf_isAlgebraic_eq_of_constantExtension (K := K))

variable {Ω' : Type} [Field Ω'] [Algebra K1 Ω'] [Algebra K Ω'] [IsScalarTower K K1 Ω']
variable (K K1) in
def hnD (x : algebraicClosure K1 Ω) : algebraicClosure K Ω :=
  ⟨x, mem_algebraicClosure_iff.2 ((isAlgebraic_iff_of_constantExtension K K1 _).1 (mem_algebraicClosure_iff.1 x.2))⟩
variable (K K1) in
def hnU (x : algebraicClosure K Ω) : algebraicClosure K1 Ω :=
  ⟨x, mem_algebraicClosure_iff.2 ((isAlgebraic_iff_of_constantExtension K K1 _).2 (mem_algebraicClosure_iff.1 x.2))⟩
def hnE (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω)
    (he : ∀ c : K1, (e (hnD K K1 (algebraMap K1 _ c)) : Ω) = algebraMap K1 Ω c) : algebraicClosure K1 Ω' ≃ₐ[K1] algebraicClosure K1 Ω where
  toFun x := hnU K K1 (e (hnD K K1 x))
  invFun x := hnU K K1 (e.symm (hnD K K1 x))
  left_inv x := congrArg (hnU K K1) (e.symm_apply_apply (hnD K K1 x))
  right_inv x := congrArg (hnU K K1) (e.apply_symm_apply (hnD K K1 x))
  map_mul' x y := congrArg (hnU K K1) (map_mul e (hnD K K1 x) (hnD K K1 y))
  map_add' x y := congrArg (hnU K K1) (map_add e (hnD K K1 x) (hnD K K1 y))
  commutes' c := Subtype.ext (he c)
end

theorem kernelAndConstants_core (hv : UnramifiedOnModelStatement) (p : ℕ) [Fact p.Prime] (K K1 Ω Ω' E : Type) [Field K] [CharZero K] [Field K1] [Algebra K K1]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] [Algebra K1 Ω] [Algebra K1 Ω']
    [IsScalarTower K K1 Ω] [IsScalarTower K K1 Ω'] [Module.Finite K K1]
    (L : IntermediateField K Ω) [ha : Algebra.IsAlgebraic L Ω] (L' : IntermediateField K Ω') [ha' : Algebra.IsAlgebraic L' Ω']
    (C' : Set (ValuationSubring L')) (A : Finset Ω) (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω' ≃ₐ[L'] Ω') →* E)
    (he : ∀ c : K1, (e (hnD K K1 (algebraMap K1 _ c)) : Ω) = algebraMap K1 Ω c)
    (m : ∀ c, algebraMap K1 Ω c ∈ L) (m' : ∀ c, algebraMap K1 Ω' c ∈ L') (b : ∀ x ∈ L', IsAlgebraic K x → ∃ c, algebraMap K1 Ω' c = x)
    (h2 : p ≠ 2) (sp : IsSubPadic p K) (hA : L = adjoin K A) (fg : L'.FG) (tr : Algebra.trdeg K L' = 1) (hC : C'.Finite)
    (jc : Continuous j) (js : Function.Surjective j) (jk : j.ker = (MaxProPUnramifiedKernel L' C' p).map (Ge L').subtype)
    (na : ∃ x ∈ Ge L', ∃ y ∈ Ge L', j (x * y) ≠ j (y * x)) (fc : Continuous φ) (fo : IsOpen (φ.range : Set E))
    (un : ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω,
      (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1)
    (ov : ∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x)) :
    ∃! f : L' →ₐ[K] L, ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : L', θ z = f z) ∧
      ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s := by
  obtain ⟨M, rfl⟩ : ∃ M : IntermediateField K1 Ω, M.restrictScalars K = L := ⟨L.toSubfield.toIntermediateField m, rfl⟩
  obtain ⟨M', rfl⟩ : ∃ M : IntermediateField K1 Ω', M.restrictScalars K = L' := ⟨L'.toSubfield.toIntermediateField m', rfl⟩
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  have : Algebra.IsAlgebraic M Ω := ha
  have ad : ∀ {Θ : Type} [Field Θ] [Algebra K Θ] [Algebra K1 Θ] [IsScalarTower K K1 Θ] (N : IntermediateField K1 Θ) (B : Set Θ),
      N.restrictScalars K = adjoin K B → N = adjoin K1 B := fun N B h =>
    le_antisymm (fun x hx => (show adjoin K B ≤ (adjoin K1 B).restrictScalars K from adjoin_le_iff.2 (subset_adjoin K1 B)) (h.le hx))
      (adjoin_le_iff.2 fun x hx => h.ge (subset_adjoin K B hx))
  have cv : Cv M' C' := by
    obtain ⟨t, ht⟩ := fg
    refine ⟨⟨t, (ad M' t ht.symm).symm⟩, ?_, eq_bot_iff.2 fun x hx => ?_, ha', hC⟩
    · have := trdeg_add_eq K K1 (A := M')
      rw [trdeg_eq_zero, zero_add] at this
      exact this.trans tr
    · obtain ⟨c, hc⟩ := b x x.2 ((isAlgebraic_iff_of_constantExtension K K1 _).1 (IntermediateField.isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 hx)))
      exact ⟨c, Subtype.ext hc⟩
  obtain ⟨f, ⟨θ, h1, h3, h4⟩, u⟩ := hv p K1 Ω Ω' E M M' C' A (hnE e he) φ j h2 (vs_holds₂ p K K1 (fg_top_iff.2 inferInstance) sp)
    (ad M A hA) cv jc js (jk.trans (maxProPUnramifiedKernel_restrictScalars_map M' C' p)) (hn_ge (K := K) M' ▸ na) fc fo
    (fun V h => un V fun c => IsScalarTower.algebraMap_apply K K1 Ω c ▸ h _)
    fun s t h x y hy => ov s t h (hnD K K1 x) (hnD K K1 y) hy
  refine ⟨f.restrictScalars K, ⟨θ.restrictScalars K, fun x => h1 (hnU K K1 x), h3, h4⟩, ?_⟩
  rintro g ⟨η, k1, k3, k4⟩
  have hη : ∀ c, η (algebraMap K1 Ω' c) = algebraMap K1 Ω c := fun c => (k1 (hnD K K1 (algebraMap K1 _ c))).trans (he c)
  let g1 : M' →ₐ[K1] M := ⟨g.toRingHom, fun c => Subtype.ext ((k3 (algebraMap K1 M' c)).symm.trans (hη c))⟩
  have := u g1 ⟨⟨η.toRingHom, hη⟩, fun x => k1 (hnD K K1 x), k3, k4⟩
  exact AlgHom.ext fun z => DFunLike.congr_fun this z

theorem homConjectureSinglePrime_of_hypothesis (hv : UnramifiedOnModelStatement) : HomConjectureSinglePrime := by
  intro p _ P K Ω Ω' E _ _ _ _ _ _ _ _ L _ L' _ C' A e _ _ _ _ φ j h2 hP sp hA fg tr hC jc js jk na fc fo un ov
  obtain rfl : P = {p} := hP
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L' C' Fact.out] at jk na
  have : Algebra.EssFiniteType K L' := essFiniteType_iff.2 fg
  have := finite_of_isAlgebraic_of_essFiniteType K (algebraicClosure K L') L'
  let i : algebraicClosure K L' →ₐ[K] algebraicClosure K Ω' := ((L'.val.comp (algebraicClosure K L').val).codRestrict
    (algebraicClosure K Ω').toSubalgebra fun c => mem_algebraicClosure_iff.2
      (IntermediateField.isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 c.2)))
  let k : algebraicClosure K L' →ₐ[K] Ω := (algebraicClosure K Ω).val.comp (e.toAlgHom.comp i)
  let : Algebra (algebraicClosure K L') Ω := k.toRingHom.toAlgebra
  have : IsScalarTower K (algebraicClosure K L') Ω := IsScalarTower.of_algebraMap_eq fun c => (k.commutes c).symm
  have : IsScalarTower K (algebraicClosure K L') Ω' := IsScalarTower.of_algebraMap_eq fun c => rfl
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois L Ω := inferInstance
  refine kernelAndConstants_core hv p K (algebraicClosure K L') Ω Ω' E L L' C' A e φ j (fun _ => rfl) (fun c => ?_) (fun c => c.1.2)
    (fun x hx h => ⟨⟨⟨x, hx⟩, mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_iff.2 h)⟩, rfl⟩)
    h2 sp hA fg tr hC jc js jk ?_ fc fo un ov
  · obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (k c)).2 fun s => by
      obtain ⟨t, ht⟩ := js (φ s)
      exact (ov s t ht.symm (i c) (i c) (t.commutes c.1).symm).symm
    exact (show (z : Ω) = algebraMap _ Ω c from hz) ▸ z.2
  · obtain ⟨x, y, h⟩ := na
    refine ⟨x, x.2, y, y.2, fun q => h ((Subgroup.mem_map_iff_mem (Ge L').subtype_injective).1 (jk.le ?_))⟩
    rw [MonoidHom.mem_ker]
    simp only [map_mul, map_inv, Subgroup.coe_subtype] at q ⊢
    rw [q]; group
end ProPGrothendieck
