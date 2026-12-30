import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
open ArtinSoluble Polynomial
open scoped Classical
namespace ArtinGaloisProofs.FiniteOrderPointCountability

variable {p : ℕ} {A G K : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [PComplete p A]
  [CommRing K]

noncomputable def oneSet (F : Iwasawa A G →+* K) : Subgroup G :=
  (((F : Iwasawa A G →* K).comp (Iwasawa.of A)).toHomUnits).ker

theorem mem_oneSet {F : Iwasawa A G →+* K} {g : G} : g ∈ oneSet F ↔ F (Iwasawa.of A g) = 1 := by
  simp [oneSet, MonoidHom.mem_ker]

theorem augIdeal_oneSet (F : Iwasawa A G →+* K) {S : Set G} (h : S ⊆ oneSet F) :
    Iwasawa.augIdeal A S ≤ RingHom.ker F := by
  rw [Iwasawa.augIdeal, Ideal.span_le]
  rintro _ ⟨g, hg, rfl⟩
  simp [mem_oneSet.1 (h hg)]

theorem countable_roots [IsDomain K] : {u : K | IsOfFinOrder u}.Countable := by
  refine (Set.countable_iUnion fun n : ℕ => ((X ^ (n + 1) - C (1 : K)).rootSet_finite K).countable).mono ?_
  intro u hu
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
  refine Set.mem_iUnion.2 ⟨n - 1, ?_⟩
  rw [Nat.sub_add_cancel hn, mem_rootSet_of_ne (X_pow_sub_C_ne_zero hn _)]
  simp [e]

theorem finite_ext {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S] [IsDomain K] (f : R →+* K) :
    {X : S →+* K | X.comp (algebraMap R S) = f}.Finite := by
  obtain ⟨t, ht⟩ := (inferInstance : Module.Finite R S).fg_top
  choose P hP hP' using fun x : S => Algebra.IsIntegral.isIntegral (R := R) x
  have : ∀ x : t, Finite ((P x.1).map f |>.rootSet K) := fun x => (rootSet_finite _ K).to_subtype
  refine Set.finite_coe_iff.1 (Finite.of_injective (α := {X : S →+* K | X.comp (algebraMap R S) = f})
    (fun X => fun x : t => (⟨X.1 x.1, ?_⟩ : ((P x.1).map f).rootSet K)) ?_)
  · rw [mem_rootSet_of_ne ((hP x.1).map f).ne_zero]
    have e := congrArg X.1 (hP' x.1)
    rw [map_zero, hom_eval₂, X.2] at e
    simpa [coe_aeval_eq_eval, eval_map] using e
  · intro X Y h
    refine Subtype.ext (RingHom.ext fun z => ?_)
    have hz : z ∈ Submodule.span R (t : Set S) := ht ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem x hx => exact congrArg Subtype.val (congrFun h ⟨x, hx⟩)
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul r a _ ha =>
      rw [Algebra.smul_def, map_mul, map_mul, ha]
      exact congrArg (· * _) ((RingHom.congr_fun X.2 r).trans (RingHom.congr_fun Y.2 r).symm)

include p

theorem oneSet_closed (F : Iwasawa A G →+* K) : IsClosed (oneSet F : Set G) := by
  suffices (oneSet F).topologicalClosure ≤ oneSet F by
    have e := le_antisymm this (Subgroup.le_topologicalClosure _)
    rw [← e]; exact Subgroup.isClosed_topologicalClosure _
  intro g hg
  have : Iwasawa.of A g - 1 ∈ RingHom.ker F := by
    refine augIdeal_oneSet F (Set.Subset.refl _) ?_
    rw [← Iwasawa.augIdeal_topologicalClosure, Subgroup.closure_eq]
    exact Ideal.subset_span ⟨g, hg, rfl⟩
  exact mem_oneSet.2 (sub_eq_zero.1 (by simpa using this))

theorem isOpen_of_torsion (H : Subgroup G) (hc : IsClosed (H : Set G)) (h : ∀ g : G, ∃ n, 0 < n ∧ g ^ n ∈ H) :
    IsOpen (H : Set G) := by
  obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (p := p) (G := G)
  have : IsClosed (H : Set G) := hc
  let M : Subgroup (G ⧸ H) := (Subgroup.closure (s : Set G)).map (QuotientGroup.mk' H)
  have hfg : Group.FG M := (Group.fg_iff_subgroup_fg _).2 ⟨s.image (QuotientGroup.mk' H), by rw [Finset.coe_image, ← MonoidHom.map_closure]⟩
  have htor : IsMulTorsion M := by
    rintro ⟨x, hx⟩
    obtain ⟨g, -, rfl⟩ := Subgroup.mem_map.1 hx
    obtain ⟨n, hn, hg⟩ := h g
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Subtype.ext (by simpa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] using hg)⟩
  have : Finite M := CommGroup.finite_of_fg_isMulTorsion M htor
  have hMc : IsClosed (M : Set (G ⧸ H)) := (Set.toFinite _).isClosed
  have hd : Dense (((QuotientGroup.mk' H) '' (Subgroup.closure (s : Set G) : Set G))) :=
    (QuotientGroup.mk'_surjective H).denseRange.dense_image QuotientGroup.continuous_mk hs
  have hfin : Finite (G ⧸ H) := by
    have e := hd.closure_eq
    rw [← Subgroup.coe_map, hMc.closure_eq] at e
    exact Finite.of_surjective (Subtype.val : M → G ⧸ H) fun x => ⟨⟨x, by
      have : x ∈ (M : Set (G ⧸ H)) := e.symm ▸ Set.mem_univ x
      exact this⟩, rfl⟩
  have : H.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.2 hfin
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex H hc

theorem ext_of_finOrder {s : Set G} (hs : Dense (Subgroup.closure s : Set G)) (F F' : Iwasawa A G →+* K)
    (hF : ∀ g, IsOfFinOrder (F (Iwasawa.of A g))) (hF' : ∀ g, IsOfFinOrder (F' (Iwasawa.of A g)))
    (hA : ∀ a, F (algebraMap A _ a) = F' (algebraMap A _ a)) (hG : ∀ g ∈ s, F (Iwasawa.of A g) = F' (Iwasawa.of A g)) :
    F = F' := by
  let S : Subgroup G := oneSet F ⊓ oneSet F'
  have hS : IsOpen (S : Set G) := isOpen_of_torsion (p := p) S ((oneSet_closed F).inter (oneSet_closed F')) fun g => by
    obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hF g)
    obtain ⟨n, hn, e'⟩ := isOfFinOrder_iff_pow_eq_one.1 (hF' g)
    exact ⟨m * n, Nat.mul_pos hm hn, mem_oneSet.2 (by rw [map_pow, map_pow, pow_mul, e, one_pow]),
      mem_oneSet.2 (by rw [map_pow, map_pow, Nat.mul_comm, pow_mul, e', one_pow])⟩
  let U : OpenSubgroup G := ⟨S, hS⟩
  let E : Subgroup G :=
    { carrier := {g | F (Iwasawa.of A g) = F' (Iwasawa.of A g)}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by simp_all
      inv_mem' := fun {g} hg => by
        have a := congrArg F (show Iwasawa.of A g * Iwasawa.of A g⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
        have b := congrArg F' (show Iwasawa.of A g * Iwasawa.of A g⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
        simp only [map_mul, map_one] at a b
        show F (Iwasawa.of A g⁻¹) = F' (Iwasawa.of A g⁻¹)
        rw [← hg] at b
        exact (IsUnit.of_mul_eq_one _ a).mul_left_cancel (a.trans b.symm) }
  have hE : IsOpen (E : Set G) := Subgroup.isOpen_mono (H₁ := S) (fun g hg => by
    show F (Iwasawa.of A g) = F' (Iwasawa.of A g)
    rw [mem_oneSet.1 hg.1, mem_oneSet.1 hg.2]) hS
  have hall : ∀ g, F (Iwasawa.of A g) = F' (Iwasawa.of A g) := fun g => by
    have := hs.closure_eq ▸ closure_minimal ((Subgroup.closure_le E).2 hG) (E.isClosed_of_isOpen hE)
    exact this (Set.mem_univ g)
  ext x
  obtain ⟨y, hy, hxy⟩ : ∃ y, Iwasawa.proj U y = Iwasawa.proj U x ∧ F y = F' y := by
    induction Iwasawa.proj U x using Iwasawa.Level.induction with
    | single g a =>
      refine ⟨algebraMap A _ a * Iwasawa.of A g, ?_, by rw [map_mul, map_mul, hA, hall]⟩
      simp
    | add u v hu hv =>
      obtain ⟨a, rfl, ha⟩ := hu
      obtain ⟨b, rfl, hb⟩ := hv
      exact ⟨a + b, map_add _ _ _, by simp [ha, hb]⟩
  have hk : x - y ∈ Iwasawa.augIdeal A (U : Set G) := by
    rw [← Iwasawa.ker_proj]; simp [hy]
  have h1 : F (x - y) = 0 := augIdeal_oneSet F (fun g hg => hg.1) hk
  have h2 : F' (x - y) = 0 := augIdeal_oneSet F' (fun g hg => hg.2) hk
  simp only [map_sub, sub_eq_zero] at h1 h2
  rw [h1, h2, hxy]

theorem countable_finOrder [IsDomain K] (φ : A →+* K) :
    {F : Iwasawa A G →+* K | (∀ a, F (algebraMap A _ a) = φ a) ∧ ∀ g, IsOfFinOrder (F (Iwasawa.of A g))}.Countable := by
  obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (p := p) (G := G)
  have := (countable_roots (K := K)).to_subtype
  rw [← Set.countable_coe_iff]
  refine Function.Injective.countable
    (f := fun F => fun g : s => (⟨F.1 (Iwasawa.of A g.1), F.2.2 g.1⟩ : {u : K | IsOfFinOrder u})) ?_
  intro F F' h
  exact Subtype.ext (ext_of_finOrder hs F.1 F'.1 F.2.2 F'.2.2 (fun a => (F.2.1 a).trans (F'.2.1 a).symm)
    fun g hg => congrArg Subtype.val (congrFun h ⟨g, hg⟩))

end ArtinGaloisProofs.FiniteOrderPointCountability
