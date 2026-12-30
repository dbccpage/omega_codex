import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.Part05
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.CanonicalDegree
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {I : Type} [Fintype I]

theorem forall_differential_eq_zero_iff_mem {gen K0 om} (hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om) (D : B.HDiv ka K) (x : P ka K → K) :
    (∀ u ∈ PadicSections.K.RrA D, om (u * x) = 0) ↔ x ∈ PadicSections.K.RrA (K0 - D) := by
  have h6 := hW.2.2.2.2.2.1
  refine ⟨fun h V t ht => ?_, fun h u hu => (h6 K0).2 le_rfl _ fun V t ht => ?_⟩
  · by_contra q
    have x0 : x V ≠ 0 := fun e => q (by simp [e])
    obtain ⟨E, hE⟩ := hW.2.2.2.1 _ x0
    have n : E V < -((K0 - D) V) := by
      by_contra n
      rw [hE V t ht] at q
      exact q (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1.le (not_lt.1 n))
    have := (h6 (K0 + Finsupp.single V 1)).1 (fun a ha => by
      have h1 := h (Pi.single V (a V / x V)) fun W s hs => by
        by_cases e : W = V
        · subst e
          have s0 := B.Voc_unif_ne_zero W hs
          rw [Pi.single_eq_same, map_div₀, hE W s hs, div_le_iff₀ (zpow_pos (zero_lt_iff.2 s0) _), ← zpow_add₀ s0]
          refine (ha W s hs).trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 s0) hs.1.le ?_)
          simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same] at n ⊢
          omega
        · simp [Pi.single_eq_of_ne e]
      have h2 := (h6 K0).2 le_rfl (a - Pi.single V (a V / x V) * x) fun W s hs => by
        by_cases e : W = V
        · subst e
          simp [x0]
        · simpa [Pi.single_eq_of_ne e, Finsupp.single_eq_of_ne e] using ha W s hs
      simpa [h1] using h2) V
    simp at this
  · rw [Pi.mul_apply, map_mul]
    refine (mul_le_mul' (hu V t ht) (h V t ht)).trans_eq ?_
    rw [← zpow_add₀ (B.Voc_unif_ne_zero V ht)]
    congr 1
    simp only [Finsupp.sub_apply]
    ring

theorem map_adelic_dotProduct_eq_sum (om : (P ka K → K) →ₗ[ka] ka) (u x : PlaceIndexedVector ka K I) : om (fun V => ∑ i, u i V * x i V) = ∑ i, om (u i * x i) := by
  rw [← map_sum]
  congr 1
  funext V
  simp [Finset.sum_apply]

theorem annihilator_adelicLattice_iff {gen K0 om} (hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om) (D : B.HDiv ka K) (x : PlaceIndexedVector ka K I) :
    (∀ u, InV D u → om (fun V => ∑ i, u i V * x i V) = 0) ↔ InV (K0 - D) x := by
  simp only [map_adelic_dotProduct_eq_sum]
  refine ⟨fun h i => (forall_differential_eq_zero_iff_mem hW D _).1 fun u hu => ?_, fun h u hu => Finset.sum_eq_zero fun i _ => (forall_differential_eq_zero_iff_mem hW D _).2 (h i) _ (hu i)⟩
  have := h (Pi.single i u) fun j => by
    by_cases e : j = i
    · subst e; simpa using hu
    · simp [Pi.single_eq_of_ne e]
  rwa [Finset.sum_eq_single i (fun j _ e => by simp [Pi.single_eq_of_ne e]) (by simp), Pi.single_eq_same] at this

variable (I) in
def RiemannRochSpacePi (D : B.HDiv ka K) : Submodule ka (I → K) := Submodule.pi Set.univ fun _ => B.LSp D
omit [Fintype I] in
theorem mem_riemannRochSpacePi_iff {D : B.HDiv ka K} {y : I → K} : y ∈ RiemannRochSpacePi I D ↔ InV D (cV y) :=
  ⟨fun h i => (FunctionFieldLFunctionRoots.mem_riemannRochSpace_iff_inL₄ D _).1 (h i trivial), fun h i _ => (FunctionFieldLFunctionRoots.mem_riemannRochSpace_iff_inL₄ D _).2 (h i)⟩

theorem card_riemannRochSpacePi [Finite ka] {gen K0 om} (hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om) (D : B.HDiv ka K) :
    Nat.card (RiemannRochSpacePi I D) = (Nat.card ka ^ Module.finrank ka (B.LSp D)) ^ Fintype.card I := by
  have := (hW.1.1 D).1
  rw [← Module.natCard_eq_pow_finrank, ← Nat.card_eq_fintype_card, ← Nat.card_fun]
  exact Nat.card_congr ⟨fun y i => ⟨y.1 i, y.2 i trivial⟩, fun y => ⟨fun i => y i, fun i _ => (y i).2⟩, fun _ => rfl, fun _ => rfl⟩

theorem sum_addChar_linear_eq_ite_card {V : Type} [AddCommGroup V] [Module ka V] (W : Submodule ka V) (S : Finset V) (hS : ∀ y, y ∈ S ↔ y ∈ W)
    (l : V →ₗ[ka] ka) {ψ : AddChar ka Om} (hψ : ψ ≠ 1) :
    ∑ y ∈ S, ψ (l y) = if ∀ u ∈ W, l u = 0 then (Nat.card W : Om) else 0 := by
  have := sum_mul_addChar_eq_ite_relIndex_mul (N₂ := ⊥) (M₂ := W.toAddSubgroup) (R := S) (S := ({0} : Finset V)) (s := id) bot_le le_rfl le_rfl
    (fun c u hu => W.smul_mem c hu) (fun r e => (hS r).1 e) (fun y hy => ⟨y, ⟨(hS y).2 hy, by simp⟩, fun z hz => (sub_eq_zero.1 hz.2).symm⟩)
    (by simp) (fun y hy => ⟨0, by simpa using hy, fun z hz => by simpa using hz.1⟩) (F := fun y => if y ∈ W then (1 : Om) else 0)
    (fun y e => by simpa using e) (fun y u hu => by simp only [W.add_mem_iff_left hu]) l hψ (by simp)
  rw [Finset.sum_congr rfl fun y e => by rw [if_pos ((hS y).1 e), one_mul]] at this
  simpa using this

def AdelicLinearForm (u : PlaceIndexedVector ka K I) : (I → K) →ₗ[ka] (P ka K → K) where
  toFun y := fun V => ∑ i, u i V * (cV y : PlaceIndexedVector ka K I) i V
  map_add' u v := by funext V; simp [cV, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by funext V; simp [cV, Finset.smul_sum]

theorem annihilates_riemannRochSpacePi_iff {gen K0 om} (hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om) (D : B.HDiv ka K) {r : PlaceIndexedVector ka K I} (hr : AdV r) :
    (∀ y ∈ RiemannRochSpacePi I (K0 - D), (om ∘ₗ AdelicLinearForm r) y = 0) ↔ ∃ y, InV D (cV y - r) := by
  have e : ∀ y, (om ∘ₗ AdelicLinearForm r) y = ∑ i, om (y i • r i) := fun y =>
    (map_adelic_dotProduct_eq_sum om r (cV y)).trans (Finset.sum_congr rfl fun i _ => congrArg om (funext fun V => mul_comm _ _))
  simp only [e]
  have h7 := fun i => hW.2.2.2.2.2.2.1 D _ (hr i)
  refine ⟨fun h => ?_, fun ⟨y, hy⟩ z hz => Finset.sum_eq_zero fun i _ => (h7 i).1 ⟨y i, ?_⟩ _ (hz i trivial)⟩
  · choose y hy using fun i => (h7 i).2 fun a ha => by
      have := h (Pi.single i a) fun j _ => by
        by_cases e : j = i
        · subst e; simpa using ha
        · simp [Pi.single_eq_of_ne e]
      rwa [Finset.sum_eq_single i (fun j _ e => by simp [Pi.single_eq_of_ne e]) (by simp), Pi.single_eq_same] at this
    exact ⟨y, fun i => sub_mem_comm_iff.1 (hy i)⟩
  · exact sub_mem_comm_iff.1 (hy i)

theorem relIndex_adelicVectorLattice [Finite ka] [CharZero Om] (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {E F : B.HDiv ka K} (h : E ≤ F) :
    (((AdelicVectorLattice fun _ : I => E).relIndex (AdelicVectorLattice fun _ => F) : ℕ) : Om) = (Nat.card ka : Om) ^ (Fintype.card I * (F.deg - E.deg)) := by
  have : (∑ _i : I, E).deg = ∑ _i : I, E.deg := map_sum (B.degHom ka K) _ _
  rw [relIndex_adelicVectorLattice_eq_card_zpow hB fun _ => h, this]
  simp [mul_sub]

theorem exists_finset_representatives_adelicLattice [Finite ka] (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {E F : B.HDiv ka K} (h : E ≤ F) :
    ∃ R : Finset (PlaceIndexedVector ka K I), (∀ y ∈ R, InV F y) ∧ ∀ y, InV F y → ∃! r, r ∈ R ∧ InV E (y - r) := by
  have q0 : (Nat.card ka : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have := exists_representatives_of_relIndex_ne_zero fun e => zpow_ne_zero _ q0 ((relIndex_adelicVectorLattice (I := I) hB h).symm.trans (by rw [e, Nat.cast_zero]))
  simpa only [mem_adelicVectorLattice_iff, InV] using this

theorem fourier_transform_eq_ite_sum_representatives [Finite ka] [CharZero Om] (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} (hψ : ψ ≠ 1) {gen}
    {Φ Φ' : PlaceIndexedVector ka K I → Om} (h : FT om ψ gen Φ Φ') : ∃ D₁ D₂ : B.HDiv ka K, D₂ ≤ D₁ ∧ ∀ E₁ E₂ : B.HDiv ka K, D₁ ≤ E₁ → E₂ ≤ D₂ →
      ∀ R : Finset (PlaceIndexedVector ka K I), (∀ y ∈ R, InV E₁ y) → (∀ y, InV E₁ y → ∃! r, r ∈ R ∧ InV E₂ (y - r)) → ∀ x, AdV x →
        Φ' x = if ∀ u, InV E₂ u → om (fun V => ∑ i, u i V * x i V) = 0 then
          (Nat.card ka : Om) ^ ((Fintype.card I : ℤ) * (E₂.deg + 1 - gen)) * ∑ y ∈ R, Φ y * pr om ψ y x else 0 := by
  obtain ⟨D₁, D₂, S, h21, F1, F2, hs, hS, hF⟩ := h
  have q0 : (Nat.card ka : Om) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine ⟨D₁, D₂, h21, fun E₁ E₂ e1 e2 R hr hR x hx => ?_⟩
  let N : B.HDiv ka K → AddSubgroup (PlaceIndexedVector ka K I) := fun E => AdelicVectorLattice fun _ => E
  have mN : ∀ E u, u ∈ N E ↔ InV E u := fun E u => mem_adelicVectorLattice_iff
  have mo : ∀ {E F}, E ≤ F → N E ≤ N F := fun h u hu => (mN _ _).2 fun i => boundedAdeles_mono h ((mN _ _).1 hu i)
  rw [hF x hx]
  by_cases q : ∀ u, InV E₂ u → om (fun V => ∑ i, u i V * x i V) = 0
  · have := sum_mul_addChar_eq_ite_relIndex_mul (R := R) (S := S) (s := id) (mo e2) (mo h21) (mo e1)
      (fun c u hu => (mN _ _).2 fun i => Submodule.smul_mem _ c ((mN _ _).1 hu i)) (by simpa only [mN] using hr)
      (by simpa only [mN] using hR) (by simpa only [mN, id] using hs) (by simpa only [mN, id] using hS) (F := Φ)
      (by simpa only [mN] using F1) (by simpa only [mN] using F2) (om ∘ₗ AdelicDotProductMap x) hψ fun u hu => q u ((mN _ _).1 hu)
    rw [if_pos q]
    refine Eq.trans ?_ (congrArg _ this.symm)
    by_cases q' : ∀ u, InV D₂ u → om (fun V => ∑ i, u i V * x i V) = 0
    · rw [if_pos q', if_pos (show ∀ u ∈ N D₂, (om ∘ₗ AdelicDotProductMap x) u = 0 from fun u hu => q' u ((mN _ _).1 hu)), relIndex_adelicVectorLattice hB e2, ← mul_assoc, ← zpow_add₀ q0]
      congr 1
      congr 1
      ring
    · rw [if_neg q', if_neg fun c => q' fun u hu => c u ((mN _ _).2 hu), mul_zero]
  · rw [if_neg q, if_neg fun c => q fun u hu => c u fun i => boundedAdeles_mono e2 (hu i)]

theorem poisson_summation_holds : AdelicPoissonSummation₂ := by
  intro ka K Om _ _ _ _ gen K0 om ψ _ ⟨_, hK, _, _, hW, hψ⟩ I _ Φ
  have hB := FunctionFieldLFunctionRoots.base_holds ka K hK
  have q0 : (Nat.card ka : Om) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine ⟨fun D₁ D₂ F1 F2 => ?_, fun Φ' h => ⟨fun Φ'' h' x hx => ?_, ?_⟩⟩
  · obtain ⟨R, hr, hR⟩ := exists_finset_representatives_adelicLattice (I := I) hB (inf_le_left : D₁ ⊓ D₂ ≤ D₁)
    exact ⟨_, D₁, D₁ ⊓ D₂, R, inf_le_left, F1, fun y u hu => F2 y u fun i => boundedAdeles_mono inf_le_right (hu i), hr, hR, fun _ _ => rfl⟩
  · obtain ⟨D₁, D₂, d, h⟩ := fourier_transform_eq_ite_sum_representatives hB hψ h
    obtain ⟨E₁, E₂, -, h'⟩ := fourier_transform_eq_ite_sum_representatives hB hψ h'
    obtain ⟨R, hr, hR⟩ := exists_finset_representatives_adelicLattice (I := I) hB (inf_le_left.trans (d.trans le_sup_left) : D₂ ⊓ E₂ ≤ D₁ ⊔ E₁)
    rw [h _ _ le_sup_left inf_le_left R hr hR x hx, h' _ _ le_sup_right inf_le_right R hr hR x hx]
  obtain ⟨D₁, D₂, R, h21, F1, F2, hr, hR, hF⟩ := h
  simp only [annihilator_adelicLattice_iff hW] at hF
  have s' : ∀ x, AdV x → Φ' x ≠ 0 → InV (K0 - D₂) x := fun x hx e => by_contra fun q => e (by rw [hF x hx, if_neg q])
  have ad : ∀ y : I → K, AdV (cV y : PlaceIndexedVector ka K I) := fun y i => diagonal_mem_repartitions (y i)
  have fin : ∀ D : B.HDiv ka K, ∃ S : Finset (I → K), ∀ y, y ∈ S ↔ y ∈ RiemannRochSpacePi I D := fun D => by
    have : (RiemannRochSpacePi I D : Set (I → K)).Finite :=
      Nat.finite_of_card_ne_zero ((card_riemannRochSpacePi hW D).trans_ne (pow_ne_zero _ (pow_ne_zero _ Nat.card_pos.ne')))
    exact ⟨this.toFinset, fun y => this.mem_toFinset⟩
  obtain ⟨S, hS⟩ := fin D₁
  obtain ⟨T, hT⟩ := fin (K0 - D₂)
  have a1 : Function.support (fun y => Φ (cV y)) ⊆ S := fun y e => (hS y).2 (mem_riemannRochSpacePi_iff.2 (F1 _ e))
  have a2 : Function.support (fun y => Φ' (cV y)) ⊆ T := fun y e => (hT y).2 (mem_riemannRochSpacePi_iff.2 (s' _ (ad y) e))
  refine ⟨⟨_, s'⟩, (S.finite_toSet.union T.finite_toSet).subset fun y e => Or.imp (@a1 y) (@a2 y) e, ?_⟩
  have b1 : ∀ y ∈ S, Φ (cV y) = ∑ r ∈ R, if InV D₂ (cV y - r) then Φ r else 0 := fun y hy => by
    obtain ⟨r, ⟨h1, h2⟩, u⟩ := hR _ (mem_riemannRochSpacePi_iff.1 ((hS y).1 hy))
    rw [Finset.sum_eq_single_of_mem r h1 fun b hb ne => if_neg fun q => ne (u b ⟨hb, q⟩), if_pos h2, ← F2 r _ h2, add_sub_cancel]
  rw [finsum_eq_sum_of_support_subset _ a1, finsum_eq_sum_of_support_subset _ a2, Finset.sum_congr rfl b1,
    Finset.sum_congr rfl fun y hy => (hF _ (ad y)).trans (if_pos (mem_riemannRochSpacePi_iff.1 ((hT y).1 hy))), ← Finset.mul_sum,
    Finset.sum_comm, Finset.sum_comm (s := T), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r e => ?_
  have c := sum_addChar_linear_eq_ite_card _ T hT (om ∘ₗ AdelicLinearForm r) hψ
  rw [annihilates_riemannRochSpacePi_iff hW D₂ fun i => mem_repartitions_of_mem_adeleSpace₂ (hr r e i)] at c
  rw [← Finset.mul_sum, show ∑ y ∈ T, pr om ψ r (cV y) = _ from c]
  split_ifs with q
  · obtain ⟨y, hy⟩ := q
    have y1 : y ∈ RiemannRochSpacePi I D₁ := mem_riemannRochSpacePi_iff.2 fun i => by
      simpa using Submodule.add_mem _ (boundedAdeles_mono h21 (hy i)) (hr r e i)
    have := card_filter_representatives_eq_relIndex (N₂ := ⊥) (M := (RiemannRochSpacePi I D₂).toAddSubgroup) (N₁ := (RiemannRochSpacePi I D₁).toAddSubgroup) (R := S) bot_le
      (fun z hz => mem_riemannRochSpacePi_iff.2 fun i => boundedAdeles_mono h21 (mem_riemannRochSpacePi_iff.1 hz i))
      (fun y hy => ⟨y, ⟨(hS y).2 hy, by simp⟩, fun z hz => (sub_eq_zero.1 hz.2).symm⟩) y1
    have k : ∀ z, InV D₂ (cV z - r) ↔ z - y ∈ (RiemannRochSpacePi I D₂).toAddSubgroup := fun z => by
      refine Iff.trans (forall_congr' fun i => ?_) mem_riemannRochSpacePi_iff.symm
      rw [← Submodule.sub_mem_iff_left _ (hy i)]
      refine Iff.of_eq (congrArg (· ∈ _) (funext fun V => ?_))
      simp [cV]
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_congr fun z _ => k z, this, AddSubgroup.relIndex_bot_left,
      show Nat.card (RiemannRochSpacePi I D₂).toAddSubgroup = _ from card_riemannRochSpacePi hW D₂, card_riemannRochSpacePi hW, ← hW.2.2.2.2.2.2.2 D₂, nsmul_eq_mul,
      mul_left_comm, mul_comm]
    congr 1
    simp only [Nat.cast_pow, ← pow_mul, ← zpow_natCast, ← zpow_add₀ q0]
    congr 1
    push_cast
    ring
  · rw [mul_zero, mul_zero]
    exact Finset.sum_eq_zero fun y _ => if_neg fun c => q ⟨y, c⟩
end PadicSections.G.FunctionFieldLanglands.B2
