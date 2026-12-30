import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.SymmetrisedFittingParts
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ComparisonAndCount
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Adjoin.Basic
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.ChainEndomorphismSymmetrisation
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {V S : Type} [AddCommGroup V] [Module (Ql B.p) V] [CommRing S] (σ : S →+* Module.End (Ql B.p) V)

abbrev ImageGeneratedSubalgebra : Subalgebra (Ql B.p) (Module.End (Ql B.p) V) := Algebra.adjoin (Ql B.p) (Set.range σ)

theorem sk_comm (a b : ImageGeneratedSubalgebra σ) : a * b = b * a := by
  have h : ∀ x ∈ Set.range σ, ∀ y ∈ Set.range σ, x * y = y * x := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  letI := Algebra.adjoinCommRingOfComm (Ql B.p) (s := Set.range σ) (fun a_ ha_ b_ hb_ _ => (h) a_ ha_ b_ hb_)
  exact mul_comm a b

instance : CommRing (ImageGeneratedSubalgebra σ) := { (ImageGeneratedSubalgebra σ).toRing with mul_comm := sk_comm σ }

def sg (a : S) : ImageGeneratedSubalgebra σ := ⟨σ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩

def sgH : S →+* ImageGeneratedSubalgebra σ := σ.codRestrict (ImageGeneratedSubalgebra σ) fun a => Algebra.subset_adjoin ⟨a, rfl⟩

def Chr (x : V) (χ : ImageGeneratedSubalgebra σ →ₐ[Ql B.p] Ql B.p) : Prop := ∀ a : ImageGeneratedSubalgebra σ, a.1 x = 0 → χ a = 0

theorem part_iff (T : ImageGeneratedSubalgebra σ) (s : Set (Ql B.p)) [FiniteDimensional (Ql B.p) V] (x : V) :
    x ∈ (⨆ a ∈ s, Module.End.maxGenEigenspace T.1 a) ↔ ∀ χ, Chr σ x χ → χ T ∈ s := by
  constructor
  · intro hx
    rw [iSup_subtype'] at hx
    induction hx using Submodule.iSup_induction' with
    | mem a y hy =>
      intro χ hχ
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hy
      have h : χ ((T - algebraMap (Ql B.p) (ImageGeneratedSubalgebra σ) a.1) ^ k) = 0 := hχ _ (by
        simpa [Algebra.algebraMap_eq_smul_one] using hk)
      rw [map_pow, map_sub, AlgHom.commutes] at h
      have := sub_eq_zero.1 (eq_zero_of_pow_eq_zero h)
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
      rw [this]; exact a.2
    | zero =>
      intro χ hχ
      exact absurd (hχ 1 (by simp)) (by simp)
    | add y z _ _ hy hz =>
      intro χ hχ
      by_cases h : Chr σ y χ
      · exact hy χ h
      refine hz χ fun b hb => ?_
      simp only [Chr, not_forall] at h
      obtain ⟨a, ha, ha0⟩ := h
      have h0 : χ (a * b) = 0 := hχ _ (by
        have e1 : (a * b : ImageGeneratedSubalgebra σ).1 y = 0 := by rw [mul_comm]; simp [ha]
        have e2 : (a * b : ImageGeneratedSubalgebra σ).1 z = 0 := by simp [hb]
        rw [map_add, e1, e2, add_zero])
      rw [map_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_left ha0
  · intro h
    let J : Ideal (ImageGeneratedSubalgebra σ) :=
      { carrier := {a | a.1 x = 0}
        add_mem' := fun {a b} (ha : a.1 x = 0) (hb : b.1 x = 0) => by simp [ha, hb]
        zero_mem' := by simp
        smul_mem' := fun r a (ha : a.1 x = 0) => by
          show (r * a).1 x = 0
          simp [ha] }
    let π : ImageGeneratedSubalgebra σ →ₐ[Ql B.p] ImageGeneratedSubalgebra σ ⧸ J := Ideal.Quotient.mkₐ (Ql B.p) J
    have hint : IsIntegral (Ql B.p) (π T) := IsIntegral.of_finite _ _
    let q := minpoly (Ql B.p) (π T)
    have hq0 : q ≠ 0 := minpoly.ne_zero hint
    have hx0 : aeval T.1 q x = 0 := by
      have : aeval T q ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change π (aeval T q) = 0
        rw [← aeval_algHom_apply, minpoly.aeval]
      have e : (aeval T q).1 = aeval T.1 q := (aeval_algHom_apply (ImageGeneratedSubalgebra σ).val T q).symm
      rw [← e]; exact this
    have hroot : ∀ a ∈ q.roots, a ∈ s := by
      intro a ha
      rw [mem_roots hq0] at ha
      have hnu : ¬ IsUnit (π T - algebraMap _ _ a) := by
        intro hu
        obtain ⟨r, hr⟩ := dvd_iff_isRoot.2 ha
        have h0 : (π T - algebraMap _ _ a) * aeval (π T) r = 0 := by
          have := minpoly.aeval (Ql B.p) (π T)
          change aeval (π T) q = 0 at this
          rw [hr] at this
          rwa [map_mul, map_sub, aeval_X, aeval_C] at this
        have hr0 : r ≠ 0 := fun h0 => hq0 (by rw [hr, h0, mul_zero])
        have hd : q.degree ≤ r.degree := minpoly.degree_le_of_ne_zero _ _ hr0 (hu.mul_right_eq_zero.1 h0)
        rw [hr, degree_mul, degree_X_sub_C, degree_eq_natDegree hr0] at hd
        norm_cast at hd
        omega
      obtain ⟨M, hM, haM⟩ := exists_max_ideal_of_mem_nonunits hnu
      letI := Ideal.Quotient.field M
      have hb : Function.Bijective (algebraMap (Ql B.p) ((ImageGeneratedSubalgebra σ ⧸ J) ⧸ M)) :=
        IsAlgClosed.algebraMap_bijective_of_isIntegral
      let e := (AlgEquiv.ofBijective (Algebra.ofId (Ql B.p) ((ImageGeneratedSubalgebra σ ⧸ J) ⧸ M)) hb).symm
      let χ : ImageGeneratedSubalgebra σ →ₐ[Ql B.p] Ql B.p := (e.toAlgHom.comp (Ideal.Quotient.mkₐ _ M)).comp π
      have hχ : Chr σ x χ := fun b hb' => by
        have : π b = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hb'
        simp [χ, this]
      have hT : χ T = a := by
        have h1 : Ideal.Quotient.mkₐ (Ql B.p) M (π T) = algebraMap _ _ a := by
          rw [← sub_eq_zero, ← (Ideal.Quotient.mkₐ (Ql B.p) M).commutes a, ← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.2 haM
        change e (Ideal.Quotient.mkₐ (Ql B.p) M (π T)) = a
        rw [h1, AlgEquiv.commutes]; rfl
      exact hT ▸ h χ hχ
    have hfac : q = ((q.roots.map fun a => X - C a)).prod := by
      have := (IsAlgClosed.splits q).eq_prod_roots_of_monic (minpoly.monic hint)
      exact this
    have key : ∀ F : Finset (Ql B.p), (∀ a ∈ F, a ∈ s) →
        LinearMap.ker (aeval T.1 (∏ a ∈ F, (X - C a) ^ q.roots.count a)) ≤ ⨆ a ∈ s, Module.End.maxGenEigenspace T.1 a := by
      intro F
      induction F using Finset.induction with
      | empty => intro _ y hy; simp at hy; simp [hy]
      | insert a F ha ih =>
        intro hF
        rw [Finset.prod_insert ha, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime]
        · refine sup_le ?_ (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))
          refine le_trans (fun y hy => ?_) (le_biSup _ (hF a (Finset.mem_insert_self a F)))
          exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨q.roots.count a, by
            simpa [Algebra.algebraMap_eq_smul_one] using hy⟩
        · exact IsCoprime.prod_right fun b hb => (isCoprime_X_sub_C_of_isUnit_sub
            (sub_ne_zero.2 (fun hab : a = b => ha (by rw [hab]; exact hb))).isUnit).pow
    refine key q.roots.toFinset (fun a ha => hroot a (Multiset.mem_toFinset.1 ha)) ?_
    rw [LinearMap.mem_ker, ← Finset.prod_multiset_map_count, ← hfac]
    exact hx0

theorem chr_eigen [FiniteDimensional (Ql B.p) V] (χ : ImageGeneratedSubalgebra σ →ₐ[Ql B.p] Ql B.p) (T : ImageGeneratedSubalgebra σ) :
    ∃ v : V, v ≠ 0 ∧ T.1 v = χ T • v := by
  by_contra hc
  simp only [not_exists, not_and] at hc
  let U : ImageGeneratedSubalgebra σ := T - algebraMap _ _ (χ T)
  have hi : Function.Injective U.1 := (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra hv0
    exact hc v hv0 (sub_eq_zero.1 (by simpa [U, Algebra.algebraMap_eq_smul_one] using hv))
  have hm : Function.Injective (LinearMap.mulLeft (Ql B.p) U) := fun p r hpr => by
    refine Subtype.ext (LinearMap.ext fun v => hi ?_)
    exact congrArg (fun z : ImageGeneratedSubalgebra σ => z.1 v) hpr
  obtain ⟨r, hr⟩ := LinearMap.injective_iff_surjective.1 hm 1
  have := congrArg χ hr
  simp [U] at this

variable [FiniteDimensional (Ql B.p) V]

theorem unit_prod {ι : Type} [Fintype ι] (hev : ∀ (z : S) (a : Ql B.p) (v : V), v ≠ 0 → σ z v = a • v → ‖a‖ ≤ 1)
    (u u' : ι → S) (r : ι → Ql B.p) (hr : ∀ j, ‖r j‖ = 1) (e : ι → ℕ) (he : ∀ j, 1 ≤ e j)
    (hu : ∀ j, σ (u' j) = r j • (σ (u j)) ^ e j) :
    (⨅ j, unitPart (B := B) (σ (u j))) = unitPart (B := B) (σ (∏ j, u' j)) := by
  ext x
  simp only [Submodule.mem_iInf]
  have hp : ∀ (a : S), x ∈ unitPart (B := B) (σ a) ↔ ∀ χ, Chr σ x χ → ‖χ (sgH σ a)‖ = 1 :=
    fun a => by
      have e : unitPart (B := B) (σ a) = ⨆ z ∈ {z : Ql B.p | ‖z‖ = 1}, Module.End.maxGenEigenspace (σ a) z :=
        iSup_subtype'' {z : Ql B.p | ‖z‖ = 1} fun z => Module.End.maxGenEigenspace (σ a) z
      rw [e]; exact part_iff σ (sgH σ a) {z | ‖z‖ = 1} x
  simp only [hp]
  have hle : ∀ (χ : ImageGeneratedSubalgebra σ →ₐ[Ql B.p] Ql B.p) a, ‖χ (sgH σ a)‖ ≤ 1 := fun χ a => by
    obtain ⟨v, hv, hev'⟩ := chr_eigen σ χ (sgH σ a)
    exact hev a _ v hv hev'
  have hn : ∀ (χ : ImageGeneratedSubalgebra σ →ₐ[Ql B.p] Ql B.p) j, ‖χ (sgH σ (u' j))‖ = ‖χ (sgH σ (u j))‖ ^ e j := fun χ j => by
    have : sgH σ (u' j) = r j • (sgH σ (u j)) ^ e j := Subtype.ext (hu j)
    rw [this, map_smul, map_pow, norm_smul, hr, one_mul, norm_pow]
  constructor
  · intro h χ hχ
    simp [map_prod, norm_prod, hn, h _ χ hχ]
  · intro h j χ hχ
    have h1 := h χ hχ
    rw [map_prod, map_prod, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at h1
    have hr1 : ∏ i ∈ Finset.univ.erase j, ‖χ (sgH σ (u' i))‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hle χ _
    have hge : 1 ≤ ‖χ (sgH σ (u' j))‖ := h1 ▸ mul_le_of_le_one_right (norm_nonneg _) hr1
    have := le_antisymm (hle χ _) hge
    rw [hn] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by have := he j; omega)).1 this

theorem iInf_nilPart_elementarySymmetric {κ : Type} [Fintype κ] (hev : ∀ (z : S) (a : Ql B.p) (v : V), v ≠ 0 → σ z v = a • v → ‖a‖ ≤ 1)
    (f : κ → S) :
    (⨅ j, nilPart (B := B) (σ (f j))) = ⨅ k : Fin (Fintype.card κ), nilPart (B := B) (σ (elementarySymmetricSum₂ f (k.val + 1))) := by
  ext x
  simp only [Submodule.mem_iInf]
  have hp : ∀ (a : S), x ∈ nilPart (B := B) (σ a) ↔ ∀ χ, Chr σ x χ → ‖χ (sgH σ a)‖ < 1 :=
    fun a => by
      have e : nilPart (B := B) (σ a) = ⨆ z ∈ {z : Ql B.p | ‖z‖ < 1}, Module.End.maxGenEigenspace (σ a) z :=
        iSup_subtype'' {z : Ql B.p | ‖z‖ < 1} fun z => Module.End.maxGenEigenspace (σ a) z
      rw [e]; exact part_iff σ (sgH σ a) {z | ‖z‖ < 1} x
  simp only [hp]
  have hle : ∀ (χ : ImageGeneratedSubalgebra σ →ₐ[Ql B.p] Ql B.p) a, ‖χ (sgH σ a)‖ ≤ 1 := fun χ a => by
    obtain ⟨v, hv, hev'⟩ := chr_eigen σ χ (sgH σ a)
    exact hev a _ v hv hev'
  constructor
  · intro h k χ hχ
    have hs : ∀ T : Finset (Finset κ), (∀ t ∈ T, t.Nonempty) → ‖χ (sgH σ (∑ t ∈ T, ∏ i ∈ t, f i))‖ < 1 := by
      intro T
      induction T using Finset.induction with
      | empty => simp
      | insert t T ht ih =>
        intro hT
        rw [Finset.sum_insert ht, map_add, map_add]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt ?_ (ih fun t' ht' => hT t' (Finset.mem_insert_of_mem ht')))
        obtain ⟨i, hi⟩ := hT t (Finset.mem_insert_self t T)
        rw [map_prod, map_prod, norm_prod, ← Finset.mul_prod_erase _ _ hi]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
          (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hle χ _)) (h i χ hχ)
    exact hs _ fun t ht => Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 ht).2]; omega)
  · intro h j χ hχ
    let φ : S →+* Ql B.p := χ.toRingHom.comp (sgH σ)
    have e := congrArg φ (neg_pow_card_eq_sum_elementarySymmetric f j)
    rw [map_pow, map_neg, map_neg, map_sum] at e
    by_contra hc
    have h1 : ‖φ (f j)‖ = 1 := le_antisymm (hle χ _) (not_lt.1 hc)
    have hs : ∀ T : Finset ℕ, (∀ k ∈ T, k < Fintype.card κ) →
        ‖∑ k ∈ T, φ (elementarySymmetricSum₂ f (k + 1) * (-f j) ^ (Fintype.card κ - (k + 1)))‖ < 1 := by
      intro T
      induction T using Finset.induction with
      | empty => simp
      | insert k T hk ih =>
        intro hT
        rw [Finset.sum_insert hk]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt ?_ (ih fun k' hk' => hT k' (Finset.mem_insert_of_mem hk')))
        rw [map_mul, map_pow, map_neg, norm_mul, norm_pow, norm_neg, h1, one_pow, mul_one]
        exact h ⟨k, hT k (Finset.mem_insert_self k T)⟩ χ hχ
    have h2 := hs _ fun k hk => Finset.mem_range.1 hk
    have h3 := congrArg (‖·‖) e
    simp only [norm_pow, norm_neg, h1, one_pow] at h3
    rw [← h3] at h2
    exact lt_irrefl _ h2

end ArtinGaloisProofs.ChainEndomorphismSymmetrisation
