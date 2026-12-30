import Gln.Functoriality.Statements.ArchimedeanExactness.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.InductionMackey
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.GaloisCharacters
open NumberField Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup
namespace MackeyInducedCharacter₂
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

def em (K : Fld) (φ : Qb →+* ℂ) (x : G) : K →+* ℂ := (φ.comp (x : Qb →+* Qb)).comp (algebraMap K Qb)

theorem em_apply (K : Fld) (φ : Qb →+* ℂ) (x : G) (z : K) : em K φ x z = φ (x (z : Qb)) := rfl

theorem em_eq_iff (K : Fld) (φ : Qb →+* ℂ) (x y : G) : em K φ x = em K φ y ↔ x⁻¹ * y ∈ Gal K := by
  rw [mem_Gal]
  constructor
  · intro e z hz
    have h2 : x z = y z := φ.injective (RingHom.congr_fun e ⟨z, hz⟩)
    rw [AlgEquiv.mul_apply, ← h2]
    exact x.symm_apply_apply z
  · intro h
    ext z
    have h1 : x⁻¹ (y (z : Qb)) = z := h z z.2
    have h2 : y (z : Qb) = x z := (x.apply_symm_apply (y z)).symm.trans (congrArg x h1)
    rw [em_apply, em_apply, h2]

theorem em_ex {k K : Fld} (h : k ≤ K) (φ : Qb →+* ℂ) (t : K →+* ℂ)
    (ht : t.comp (incl h) = φ.comp (algebraMap k Qb)) : ∃ g ∈ Gal k, em K φ g = t := by
  obtain ⟨j, hj⟩ := AutomorphicRepresentationsGL.exists_ext K t
  obtain ⟨g, hg⟩ := emb_rel φ j
  refine ⟨g, mem_Gal.2 fun z hz => φ.injective ?_, ?_⟩
  · rw [hg]
    exact (RingHom.congr_fun hj ⟨z, h hz⟩).trans (RingHom.congr_fun ht ⟨z, hz⟩)
  · ext z
    exact (hg _).trans (RingHom.congr_fun hj z)

abbrev GaloisCosets₂ (k K : Fld) : Type := Gal k ⧸ (Gal K).subgroupOf (Gal k)

def ph (k K : Fld) (φ : Qb →+* ℂ) (q : GaloisCosets₂ k K) : K →+* ℂ := em K φ ((q.out : Gal k) : G)

theorem cosetEmbedding_injective₂ (k K : Fld) (φ : Qb →+* ℂ) : Function.Injective (ph k K φ) := by
  intro q q' e
  have h1 := (em_eq_iff K φ _ _).1 e
  rw [← q.out_eq', ← q'.out_eq']
  refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
  simpa using h1

theorem cosetEmbedding_comp_incl₂ {k K : Fld} (h : k ≤ K) (φ : Qb →+* ℂ) (q : GaloisCosets₂ k K) :
    (ph k K φ q).comp (incl h) = φ.comp (algebraMap k Qb) := by
  ext z
  show φ (((q.out : Gal k) : G) (z : Qb)) = φ z
  rw [mem_Gal.1 q.out.2 z z.2]

theorem exists_cosetEmbedding_eq₂ {k K : Fld} (h : k ≤ K) (φ : Qb →+* ℂ) (t : K →+* ℂ)
    (ht : t.comp (incl h) = φ.comp (algebraMap k Qb)) : ∃ q, ph k K φ q = t := by
  obtain ⟨g, hg, rfl⟩ := em_ex h φ t ht
  refine ⟨QuotientGroup.mk (⟨g, hg⟩ : Gal k), ?_⟩
  refine (em_eq_iff K φ _ _).2 ?_
  have h1 : ((QuotientGroup.mk (⟨g, hg⟩ : Gal k) : GaloisCosets₂ k K).out)⁻¹ * (⟨g, hg⟩ : Gal k) ∈
      (Gal K).subgroupOf (Gal k) :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  simpa using Subgroup.mem_subgroupOf.1 h1

theorem finite_galoisCosets₂ (k K : Fld) [NumberField K] : Finite (GaloisCosets₂ k K) := by
  obtain ⟨φ⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)).toRingHom⟩
  exact Finite.of_injective _ (cosetEmbedding_injective₂ k K φ)

theorem finsum_galoisCosets_eq_sum_embeddings {k K : Fld} [NumberField K] (h : k ≤ K) (φ : Qb →+* ℂ) (τ : k →+* ℂ)
    (hτ : φ.comp (algebraMap k Qb) = τ) (F : (K →+* ℂ) → ℂ) :
    ∑ᶠ q : GaloisCosets₂ k K, F (ph k K φ q) = ∑ t : K →+* ℂ with t.comp (incl h) = τ, F t := by
  have := finite_galoisCosets₂ k K
  let _ : Fintype (GaloisCosets₂ k K) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_nbij (ph k K φ) ?_ ((cosetEmbedding_injective₂ k K φ).injOn) ?_ fun _ _ => rfl
  · intro q _
    simpa [hτ] using cosetEmbedding_comp_incl₂ h φ q
  · intro t ht
    have ht' : t.comp (incl h) = τ := by simpa using ht
    obtain ⟨q, hq⟩ := exists_cosetEmbedding_eq₂ h φ t (ht'.trans hτ.symm)
    exact ⟨q, by simp, hq⟩

theorem ind_eq (k K : Fld) (θ : G → ℂ) (g : Gal k) : induceCharacter (Gal k) (Gal K) θ g =
    ∑ᶠ x : GaloisCosets₂ k K, θ ((x.out⁻¹ * g * x.out : Gal k) : G) := by
  unfold induceCharacter subgroupExtendByZero₃
  rw [dif_pos g.2]

theorem emb_real {K : Fld} {t : K →+* ℂ} (hr : (InfinitePlace.mk t).IsReal) :
    (InfinitePlace.mk t).embedding = t :=
  InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 hr)

theorem comp_of_real {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) (v : RP k) (t : K →+* ℂ)
    (ht : (InfinitePlace.mk t).comap (incl h) = v.1) : t.comp (incl h) = v.1.embedding := by
  rw [InfinitePlace.comap_mk] at ht
  have hr : (InfinitePlace.mk (t.comp (incl h))).IsReal := ht ▸ v.2
  rw [← ht]
  exact (emb_real hr).symm

theorem over_iff {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) (v : RP k) (t : K →+* ℂ) :
    t.comp (incl h) = v.1.embedding ↔ (InfinitePlace.mk t).comap (incl h) = v.1 := by
  refine ⟨fun e => ?_, comp_of_real h v t⟩
  rw [InfinitePlace.comap_mk, e, InfinitePlace.mk_embedding]

theorem card_over {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) (v : RP k) :
    (Finset.univ.filter fun t : K →+* ℂ => t.comp (incl h) = v.1.embedding).card =
    (Finset.univ.filter fun w : RP K => w.1.comap (incl h) = v.1).card +
      2 * (Finset.univ.filter fun w : CP K => w.1.comap (incl h) = v.1).card := by
  set A : Finset (InfinitePlace K) := Finset.univ.filter fun w => w.comap (incl h) = v.1 with hA
  have e1 : (Finset.univ.filter fun t : K →+* ℂ => t.comp (incl h) = v.1.embedding).card =
      ∑ w ∈ A, InfinitePlace.mult w := by
    rw [Finset.card_eq_sum_card_fiberwise (f := InfinitePlace.mk) (t := A)]
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [← InfinitePlace.card_filter_mk_eq w]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun a => a.2, fun a => ⟨(over_iff h v t).2 ?_, a⟩⟩
      rw [a]
      simpa [hA] using hw
    · intro t ht
      have ht' : t.comp (incl h) = v.1.embedding := by simpa using ht
      simpa [hA] using (over_iff h v t).1 ht'
  have e2 : (Finset.univ.filter fun w : RP K => w.1.comap (incl h) = v.1).card =
      (A.filter InfinitePlace.IsReal).card := by
    rw [← Finset.card_subtype InfinitePlace.IsReal A]
    refine congrArg Finset.card ?_
    ext w
    simp [hA]
  have e3 : (Finset.univ.filter fun w : CP K => w.1.comap (incl h) = v.1).card =
      (A.filter fun w => ¬ InfinitePlace.IsReal w).card := by
    rw [Finset.filter_congr fun w _ => InfinitePlace.not_isReal_iff_isComplex, ← Finset.card_subtype InfinitePlace.IsComplex A]
    refine congrArg Finset.card ?_
    ext w
    simp [hA]
  rw [e1, e2, e3, ← Finset.sum_filter_add_sum_filter_not A InfinitePlace.IsReal]
  congr 1
  · rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp [InfinitePlace.mult, (Finset.mem_filter.1 hw).2]
  · rw [Finset.card_eq_sum_ones, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp [InfinitePlace.mult, (Finset.mem_filter.1 hw).2]

theorem conj_same {K : Fld} (χ : Gal K →* ℂˣ) (w : RP K) {y y' : Gal K} (hy : IsConjAt K w.1 y)
    (hy' : IsConjAt K w.1 y') : χ y = χ y' := by
  obtain ⟨φ, m1, c1⟩ := hy
  obtain ⟨ψ, m2, c2⟩ := hy'
  have r1 : (InfinitePlace.mk (φ.comp (algebraMap K Qb))).IsReal := m1 ▸ w.2
  have r2 : (InfinitePlace.mk (ψ.comp (algebraMap K Qb))).IsReal := m2 ▸ w.2
  have e : ψ.comp (algebraMap K Qb) = φ.comp (algebraMap K Qb) := by
    rw [← emb_real r1, ← emb_real r2, m1, m2]
  obtain ⟨g, hg⟩ := emb_rel φ ψ
  have gm : g ∈ Gal K := mem_Gal.2 fun z hz => φ.injective ((hg z).trans (RingHom.congr_fun e ⟨z, hz⟩))
  have rel : (⟨g, gm⟩ : Gal K) * y' = y * ⟨g, gm⟩ := by
    refine Subtype.ext (AlgEquiv.ext fun z => φ.injective ?_)
    show φ (g ((y' : G) z)) = φ ((y : G) (g z))
    rw [hg, c2, c1, hg]
  have := congrArg χ rel
  rw [map_mul, map_mul, mul_comm] at this
  exact (mul_right_cancel this).symm

theorem term {k K : Fld} [NumberField k] [NumberField K] (χ : Gal K →* ℂˣ) (φ : Qb →+* ℂ) (c : Gal k)
    (hc : ∀ z, φ ((c : G) z) = (starRingEnd ℂ) (φ z)) (cw : RP K → Gal K) (hcw : ∀ w, IsConjAt K w.1 (cw w))
    (x : Gal k) : (subgroupExtendByZero₃ fun g : Gal K => (χ g : ℂ)) ((x⁻¹ * c * x : Gal k) : G) =
      if hr : (InfinitePlace.mk (em K φ (x : G))).IsReal then (χ (cw ⟨_, hr⟩) : ℂ) else 0 := by
  set y : G := ((x⁻¹ * c * x : Gal k) : G) with hy
  have rel : ∀ z, (φ.comp ((x : G) : Qb →+* Qb)) (y z) = (starRingEnd ℂ) ((φ.comp ((x : G) : Qb →+* Qb)) z) := by
    intro z
    show φ ((x : G) (y z)) = (starRingEnd ℂ) (φ ((x : G) z))
    rw [← hc]
    congr 1
    show (x : G) (((x : G)⁻¹ * (c : G) * (x : G)) z) = _
    simp [AlgEquiv.mul_apply]
  have iff : y ∈ Gal K ↔ (InfinitePlace.mk (em K φ (x : G))).IsReal := by
    rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff, mem_Gal]
    constructor
    · intro a
      ext z
      have := rel z
      rw [a z z.2] at this
      exact this.symm
    · intro a z hz
      refine (φ.comp ((x : G) : Qb →+* Qb)).injective ?_
      rw [rel]
      exact RingHom.congr_fun a ⟨z, hz⟩
  by_cases hr : (InfinitePlace.mk (em K φ (x : G))).IsReal
  · rw [dif_pos hr]
    have hm := iff.2 hr
    unfold subgroupExtendByZero₃
    rw [dif_pos hm]
    have ca : IsConjAt K (⟨_, hr⟩ : RP K).1 (⟨y, hm⟩ : Gal K) := ⟨φ.comp ((x : G) : Qb →+* Qb), rfl, rel⟩
    exact congrArg Units.val (conj_same χ ⟨_, hr⟩ ca (hcw _))
  · rw [dif_neg hr]
    unfold subgroupExtendByZero₃
    rw [dif_neg (fun a => hr (iff.1 a))]

theorem sum_real {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) (v : RP k) (f : RP K → ℂ) :
    (∑ t : K →+* ℂ with t.comp (incl h) = v.1.embedding,
      if hr : (InfinitePlace.mk t).IsReal then f ⟨_, hr⟩ else 0) =
    ∑ w : RP K with w.1.comap (incl h) = v.1, f w := by
  rw [← Finset.sum_filter_of_ne (p := fun t : K →+* ℂ => (InfinitePlace.mk t).IsReal)]
  · symm
    refine Finset.sum_nbij (fun w : RP K => w.1.embedding) ?_ ?_ ?_ ?_
    · intro w hw
      have hw' : w.1.comap (incl h) = v.1 := by simpa using hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, InfinitePlace.mk_embedding]
      exact ⟨(over_iff h v _).2 (by rw [InfinitePlace.mk_embedding]; exact hw'), w.2⟩
    · intro w _ w' _ e
      refine Subtype.ext ?_
      have := congrArg InfinitePlace.mk e
      simpa [InfinitePlace.mk_embedding] using this
    · intro t ht
      have ht' := Finset.mem_filter.1 ht
      have h1 := Finset.mem_filter.1 ht'.1
      refine ⟨⟨InfinitePlace.mk t, ht'.2⟩, ?_, emb_real ht'.2⟩
      simpa using (over_iff h v t).1 h1.2
    · intro w _
      have hr : (InfinitePlace.mk w.1.embedding).IsReal := by rw [InfinitePlace.mk_embedding]; exact w.2
      rw [dif_pos hr]
      congr 1
      exact Subtype.ext (InfinitePlace.mk_embedding _).symm
  · intro t _ ne
    by_contra hr
    exact ne (dif_neg hr)

end MackeyInducedCharacter₂
open MackeyInducedCharacter₂
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

theorem mackeyInducedCharacter_holds : MackeyInducedCharacter₃ := by
  intro k K _ _ h χ
  refine ⟨fun τ => ?_, fun v => card_over h v, fun w => ?_, fun v c cw hc hcw => ?_⟩
  · obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.exists_ext k τ
    have e := ind_eq k K (subgroupExtendByZero₃ fun g : Gal K => (χ g : ℂ)) 1
    have e1 : ∀ q : GaloisCosets₂ k K, (subgroupExtendByZero₃ fun g : Gal K => (χ g : ℂ)) ((q.out⁻¹ * 1 * q.out : Gal k) : G) =
        (fun _ : K →+* ℂ => (1 : ℂ)) (ph k K φ q) := by
      intro q
      have : ((q.out⁻¹ * 1 * q.out : Gal k) : G) = 1 := by simp
      rw [this]
      unfold subgroupExtendByZero₃
      rw [dif_pos (one_mem _)]
      have : (⟨1, one_mem _⟩ : Gal K) = 1 := rfl
      simp [this]
    exact e.trans ((finsum_congr e1).trans ((finsum_galoisCosets_eq_sum_embeddings h φ τ hφ fun _ => (1 : ℂ)).trans (by simp)))
  · obtain ⟨c, φ, h1, -, -⟩ := conj_ex' K w
    exact ⟨c, h1⟩
  · obtain ⟨φ, m, hz⟩ := hc
    have hr : (InfinitePlace.mk (φ.comp (algebraMap k Qb))).IsReal := m ▸ v.2
    have hτ : φ.comp (algebraMap k Qb) = v.1.embedding := by
      rw [← emb_real hr, m]
    have e := ind_eq k K (subgroupExtendByZero₃ fun g : Gal K => (χ g : ℂ)) c
    have e1 : ∀ q : GaloisCosets₂ k K, (subgroupExtendByZero₃ fun g : Gal K => (χ g : ℂ)) ((q.out⁻¹ * c * q.out : Gal k) : G) =
        (fun t : K →+* ℂ => if hr : (InfinitePlace.mk t).IsReal then (χ (cw ⟨_, hr⟩) : ℂ) else 0) (ph k K φ q) :=
      fun q => term χ φ c hz cw hcw q.out
    exact e.trans ((finsum_congr e1).trans ((finsum_galoisCosets_eq_sum_embeddings h φ _ hτ _).trans (sum_real h v fun w => (χ (cw w) : ℂ))))

end ArchimedeanWeilGroup
end
