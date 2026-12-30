import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Small
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Sums
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {𝔞 : LevelAlphabet 𝔱 S} {K K' : Type} [Field K] [Field K'] {d : 𝔞.L → 𝔞.L →₀ C.𝕋₃ (OO W) D.K}
namespace TowerConstituents

theorem wt_shift (c v i) : (blk D (c + b)).wt v (c + i) = (blk D b).wt v i := by classical exact if_congr (and_congr_right' (by omega)) (by congr 2; omega) rfl

theorem ends_edge (C : Cut n) {j} (l : j < n) (h : j ∈ ends C.c C.k ∨ j ∈ ends C.c' C.k') : j = C.edge := by
  obtain ⟨k, k', _ | _, e⟩ := C <;> simp only [ends, Set.mem_setOf, Cut.c, Cut.c', Cut.edge, cond] at h ⊢ <;> omega

theorem blk_le_summand (h : (zer D (C.c + b) {C.edge}).all _ n S ≤ 𝔭) : (blk D b).all _ C.k S ≤ summand 𝔭 C.c C.k := by
  obtain ⟨a, w, -⟩ := (all_le_iff (S := S) (𝔭 := summand 𝔭 C.c C.k) (Z := (C.c + ·) ⁻¹' {C.edge}) (wt := fun v i => (blk D (C.c + b)).wt v (C.c + i))).1
    ((Cond.all_le_summand (O := OO W) (S := S) (𝔠 := zer D (C.c + b) {C.edge}) (cut_le C).1 fun j l m => ends_edge C l (.inl m)).trans (Ideal.comap_mono h))
  simp only [wt_shift] at w
  exact all_le_iff.2 ⟨a, w, fun _ h => h.elim⟩

theorem comp_in (C : Cut n) (s : 𝒰 (OO W) D.K n →+* K) :
    (s.comp (C.data₃ (OO W) D.K).toRingHom).comp (C.in₀ _ _).toRingHom = s.comp (data (OO W) D.K n).toRingHom ∧
    (s.comp (C.data₃ (OO W) D.K).toRingHom).comp (C.in₁ _ _).toRingHom = (s.comp (C.constituentSubMap (OO W) D.K).toRingHom).comp (data (OO W) D.K _).toRingHom ∧
    (s.comp (C.data₃ (OO W) D.K).toRingHom).comp (C.in₂ _ _).toRingHom = (s.comp (C.other (OO W) D.K).toRingHom).comp (data (OO W) D.K _).toRingHom := by
  refine (C.data₃_comp (O := OO W) (D := D)).imp ?_ (.imp ?_ ?_) <;> exact fun e => RingHom.ext fun x => congrArg s (AlgHom.congr_fun e x)

theorem ker_comp {R : Type} [CommRing R] [Algebra (OO W) R] (𝔭 : Ideal (𝒰 (OO W) D.K n)) (f : R →ₐ[OO W] 𝒰 (OO W) D.K n) : RingHom.ker ((gen 𝔭).comp f.toRingHom) = 𝔭.comap f := by
  rw [← RingHom.comap_ker, ker_gen]; rfl

theorem gen_sum (h : (zer D b {C.edge}).all _ n S ≤ 𝔭) {R : Type} [CommRing R] [Algebra (OO W) R] (f : R →ₐ[OO W] 𝒰 (OO W) D.K n)
    (e : ∀ r, sumMap _ D C (f r) - f r ∈ tIdeal _ D n {C.edge}) :
    ((gen 𝔭).comp (sumMap (OO W) D C).toRingHom).comp f.toRingHom = (gen 𝔭).comp f.toRingHom ∧ (sum C 𝔭).comap f = 𝔭.comap f := by
  have : tIdeal (OO W) D n {C.edge} ≤ 𝔭 := Ideal.span_le.2 (by rintro _ ⟨j, m, rfl⟩; exact (zero_condition_all_le_iff.1 h).2 j m)
  refine ⟨RingHom.ext fun z => (RingHom.sub_mem_ker_iff _).1 ((ker_gen _).ge (this (e z))), Ideal.ext fun z => ?_⟩
  simp only [Ideal.mem_comap]
  rw [← Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq.2 (this (e z)), Ideal.Quotient.eq_zero_iff_mem]

variable {𝔶' 𝔭' : Ideal (𝒰 (OO W) D.K C.k)} (r : Ready 𝔱 A 𝔶' S)
include r

theorem product_specialization (N : Nice (Cond.locus {} 𝔶' S) (summand 𝔮 C.c C.k) 𝔶') {s : _ →+* K} {s' : _ →+* K'} (e : RingHom.ker s = 𝔭) (e' : RingHom.ker s' = 𝔮)
    (k : Cond.locus {} 𝔶' S ≤ summand 𝔭 C.c C.k) (le : 𝔭 ≤ 𝔮) (l) :
    IsFractionSpecialization s s' (subst d (s.comp (C.data₃ (OO W) D.K).toRingHom) (𝔞.val 𝔶' (s.comp (C.constituentSubMap (OO W) D.K).toRingHom)) l)
      (subst d (s'.comp (C.data₃ (OO W) D.K).toRingHom) (𝔞.val 𝔶' (s'.comp (C.constituentSubMap (OO W) D.K).toRingHom)) l) := by
  subst e e'
  exact IsFractionSpecialization.subst (f := s) (f' := s') (fun _ => .of _) (val_specialization_of_ker_le r N (C.constituentSubMap (OO W) D.K).toRingHom k le le_rfl) d l

theorem prod_le (N : Nice (Cond.locus {} 𝔶' S) (summand 𝔮 C.c C.k) 𝔶') {s : _ →+* K} {s' : _ →+* K'} (e : RingHom.ker s = 𝔭) (e' : RingHom.ker s' = 𝔮)
    (k : Cond.locus {} 𝔶' S ≤ summand 𝔭 C.c C.k) (le : 𝔭 ≤ 𝔮) :
    kerOf (s.comp (data (OO W) D.K n).toRingHom) (subst d (s.comp (C.data₃ (OO W) D.K).toRingHom) (𝔞.val 𝔶' (s.comp (C.constituentSubMap (OO W) D.K).toRingHom))) ≤
      kerOf (s'.comp (data (OO W) D.K n).toRingHom) (subst d (s'.comp (C.data₃ (OO W) D.K).toRingHom) (𝔞.val 𝔶' (s'.comp (C.constituentSubMap (OO W) D.K).toRingHom))) :=
  IsFractionSpecialization.kerOf_le (f := s) (f' := s') (fun _ => .of _) (product_specialization r N e e' k le) (by rwa [e, e'])

variable (𝔞) in
theorem exists_low [𝔮.IsPrime] (N : Nice (Cond.locus {} 𝔶' S) (summand 𝔮 C.c C.k) 𝔶') (h : (zer D (C.c + b) {C.edge}).all _ n S ≤ 𝔮) (ch : (p : 𝒰 (OO W) D.K n) ∉ 𝔮) :
    ∃ (M : GeometricPointModule (C.𝕋₃ (OO W) D.K) 𝔞.L) (φ : _ →+* M.k), M.g = φ.comp ((gen 𝔮).comp (C.data₃ (OO W) D.K).toRingHom) ∧
      (M.ρ = fun l => algebraMap _ _ (φ (𝔞.val 𝔶' ((gen 𝔮).comp (C.constituentSubMap (OO W) D.K).toRingHom) l))) ∧
      ends₃ (OO W) C S ≤ RingHom.ker M.g ∧ 𝔞.Occurs true b (M.on (M.g.comp (C.in₁ _ _).toRingHom) M.ρ) := by
  have := charZero_gen ch
  obtain ⟨M, φ, eg, eρ, s, -⟩ := exists_char ((gen 𝔮).comp (C.data₃ (OO W) D.K).toRingHom) (𝔞.val 𝔶' ((gen 𝔮).comp (C.constituentSubMap (OO W) D.K).toRingHom))
  refine ⟨M, φ, eg, eρ, ?_, LevelAlphabet.occurs_of_le r N (blk_le_summand h) s ?_⟩
  · rw [eg, RingHom.ker_comp_of_injective _ φ.injective, ker_comp]; exact ends_le.trans (Ideal.comap_mono h)
  · show _ ≤ kerOf (M.g.comp _) M.ρ
    rw [eg, eρ, RingHom.comp_assoc, kerOf_char, (comp_in C _).2.1, kerOf_eq (s := (gen 𝔮).comp (C.constituentSubMap (OO W) D.K).toRingHom) r N (ker_comp ..)]

end TowerConstituents
end ArtinAllFields.EF.RankInduction₂.Purity₃
