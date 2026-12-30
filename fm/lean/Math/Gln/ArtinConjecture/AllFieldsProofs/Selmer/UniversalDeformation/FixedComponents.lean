import Gln.ArtinConjecture.AllFieldsProofs.Selmer.UniversalDeformation.Representability
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability.DeformationProblems
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClosedConditionRepresentability
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
open scoped ArtinAllFields.EF.RankInduction₂.Rep
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ}

theorem isCont_mat_iff {R T : Type} [CommRing R] [TopologicalSpace T] {x : T → Mat n R} :
    IsCont R x ↔ ∀ i k, IsCont R fun t => x t i k :=
  ⟨fun a i k => (a.apply i).apply k, fun a => .pi fun i => .pi fun k => a i k⟩

theorem map_sub_one {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (y : Mat n R) (i k) :
    (y.map f - 1) i k = f ((y - 1) i k) := by
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp

theorem chart_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (η : Fin (n + 1) → R) (M : Mat n R) :
    (1 + ∑ i, η i • (M - 1) ^ i.1).map f = 1 + ∑ i, f (η i) • (M.map f - 1) ^ i.1 := by
  change f.mapMatrix _ = _
  rw [map_add, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (M.map f - 1) ^ i.1 = f.mapMatrix ((M - 1) ^ i.1) := by rw [map_pow, map_sub, map_one]; rfl
  rw [e]
  ext a b
  simp [RingHom.mapMatrix_apply]

theorem res1_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') [IsLocalHom f] {y : Mat n R} (h : IsResiduallyTrivial y) :
    IsResiduallyTrivial (y.map f) := fun i k u => h i k ((isUnit_map_iff f _).1 (map_sub_one f y i k ▸ u))

theorem lift_map {G R R' : Type} [Group G] [TopologicalSpace G] [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
    (f : R →+* R') [IsLocalHom f] {x : G → Mat n R} (h : IsLift x) : IsLift fun g => (x g).map f :=
  ⟨fun g k => by rw [h.mul, Matrix.map_mul], isCont_mat_iff.2 fun i k => (isCont_mat_iff.1 h.cont i k).localHom f,
    fun g => res1_map f (h.res g)⟩

theorem solOf_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : Cmp F n R) (a : SolutionCoordinate F n → R) :
    (solOf c a).map f = solOf (cmpMap f c) fun i => f (a i) := by
  ext <;> simp [solOf, cmpMap, Matrix.one_apply]

theorem isSol_map {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R'] (f : R →+* R') [IsLocalHom f]
    {S : F.Lev} {P : Sol F n R} (h : IsSol S P) : IsSol S (P.map f) where
  rep := lift_map f h.rep
  comp v := lift_map f (h.comp v)
  unr g m := by simp [h.unr g m]
  chart v := by
    simp only [Sol.map_x, Sol.map_η, h.chart v, chart_map]
  η_res v i := fun u => h.η_res v i ((isUnit_map_iff f _).1 u)
  η_zero v m := by funext i; simp [h.η_zero v m]
  j_res v := res1_map f (h.j_res v)
  frame v g := by simp [← Matrix.map_mul, h.frame v g]

section sep
variable {B : Type} [CommRing B] {ι : Type 1} {C : ι → Type} [∀ i, CommRing (C i)] {f : ∀ i, B →+* C i} (s : RankInduction₂.Rep.Sep f)
  [Nonempty ι]

omit [Fact p.Prime] in
theorem sep_res1 {y : Mat n B} (h : ∀ i, IsResiduallyTrivial (y.map (f i))) : IsResiduallyTrivial y := fun a k u =>
  h (Classical.arbitrary ι) a k (by rw [map_sub_one]; exact u.map _)

include s
omit [Fact p.Prime] in
theorem sep_lift {G : Type} [Group G] [TopologicalSpace G] {x : G → Mat n B} (h : ∀ i, IsLift fun g => (x g).map (f i)) :
    IsLift x :=
  ⟨fun g k => s.mat fun i => by rw [Matrix.map_mul]; exact (h i).mul g k,
    isCont_mat_iff.2 fun a b => s.cont fun i => isCont_mat_iff.1 (h i).cont a b, fun g => sep_res1 fun i => (h i).res g⟩

theorem sep_sol {S : F.Lev} {P : Sol F n B} (h : ∀ i, IsSol S (P.map (f i))) : IsSol S P where
  rep := sep_lift s fun i => (h i).rep
  comp v := sep_lift s fun i => (h i).comp v
  unr g m := s.mat fun i => by simpa using (h i).unr g m
  chart v := s.mat fun i => by
    have := (h i).chart v
    simp only [Sol.map_x, Sol.map_η] at this
    rw [this, chart_map]
  η_res v a := fun u => (h (Classical.arbitrary ι)).η_res v a (u.map _)
  η_zero v m := funext fun a => s.eq fun i => by simpa using congrFun ((h i).η_zero v m) a
  j_res v := sep_res1 fun i => (h i).j_res v
  frame v g := s.mat fun i => by simpa [Matrix.map_mul] using (h i).frame v g
end sep

variable {E : PField p}

def Cond (L : Dom E) (c : Cmp F n L) (S : F.Lev) : ∀ (B : Type) [CommRing B] [Algebra L B], (Ser L (SolutionCoordinate F n) →ₐ[L] B) → Prop :=
  fun B _ _ f => IsSol S (solOf (cmpMap (algebraMap L B) c) fun a => f (Ser.X L a))

theorem solIdeal_eq (L : Dom E) (c : Cmp F n L) (S : F.Lev) : solIdeal c S = RankInduction₂.Rep.ideal (Cond L c S) := rfl

theorem cmpMap_comp {B C : Type} [CommRing B] [CommRing C] {L : Type} [CommRing L] [Algebra L B] [Algebra L C] (g : B →ₐ[L] C)
    (c : Cmp F n L) : cmpMap g.toRingHom (cmpMap (algebraMap L B) c) = cmpMap (algebraMap L C) c := by
  funext v h
  simp only [cmpMap, Matrix.map_map]
  congr 1
  funext a
  exact g.commutes a

theorem p_mem (L : Dom E) : (p : L) ∈ maximalIdeal L := by
  have u : ¬ IsUnit (p : IntegerSubring₂ E) := fun ⟨w, hw⟩ => by
    have h2 : ‖((w⁻¹ : (IntegerSubring₂ E)ˣ) : PadicAlgCl p)‖ ≤ 1 := ((w⁻¹ : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E).2.2
    have h3 : ‖(p : PadicAlgCl p)‖ < 1 := ComplementsTheory.InducedEmbeddings.B.norm_p
    have h4 : (p : PadicAlgCl p) * ((w⁻¹ : (IntegerSubring₂ E)ˣ) : PadicAlgCl p) = 1 := by
      have := congrArg (fun x : IntegerSubring₂ E => (x : PadicAlgCl p)) w.mul_inv
      simp only [Subring.coe_mul, Subring.coe_one, hw] at this
      exact_mod_cast this
    have h5 := congrArg norm h4
    rw [norm_mul, norm_one] at h5
    nlinarith [norm_nonneg (p : PadicAlgCl p), norm_nonneg ((w⁻¹ : (IntegerSubring₂ E)ˣ) : PadicAlgCl p)]
  have : (p : L) = algebraMap (IntegerSubring₂ E) L p := (map_natCast _ p).symm
  rw [mem_maximalIdeal, mem_nonunits_iff, this]
  exact fun h => u ((isUnit_map_iff (algebraMap (IntegerSubring₂ E) L) _).1 h)

theorem prob (L : Dom E) (c : Cmp F n L) (S : F.Lev) : Prob p (Cond L c S) where
  p_mem := p_mem L
  map {B C} _ _ _ _ _ _ f g l h := by
    have := isSol_map g.toRingHom h
    rw [solOf_map, cmpMap_comp] at this
    exact this
  sep {B} _ _ {ι C} _ _ f g ne s h := by
    refine sep_sol s fun i => ?_
    rw [solOf_map, cmpMap_comp]
    exact h i
  rigid := by
    classical
    obtain ⟨s, hs, hg⟩ := RankInduction₂.Rep.gens_lev S
    have : Finite s := hs
    have : Finite {v : TamePrime F // v.1 ∈ S.primes} :=
      Finite.of_injective (fun v : {v : TamePrime F // v.1 ∈ S.primes} => (⟨v.1.1, v.2⟩ : S.primes)) fun a b e =>
        Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val e))
    have fin : (Set.range (fun a : s × Fin (n + 1) × Fin (n + 1) => SolutionCoordinate.x a.1.1 a.2.1 a.2.2) ∪
        Set.range (fun a : {v : TamePrime F // v.1 ∈ S.primes} × Fin (n + 1) => (SolutionCoordinate.η a.1.1 a.2 : SolutionCoordinate F n)) ∪
        Set.range (fun a : WildPrime F × Fin (n + 1) × Fin (n + 1) => (SolutionCoordinate.j a.1 a.2.1 a.2.2 : SolutionCoordinate F n))).Finite :=
      ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
    refine ⟨fin.toFinset, fun B _ _ _ f ch nil m k z => ?_⟩
    have z' : ∀ i ∈ (Set.range (fun a : s × Fin (n + 1) × Fin (n + 1) => SolutionCoordinate.x a.1.1 a.2.1 a.2.2) ∪
        Set.range (fun a : {v : TamePrime F // v.1 ∈ S.primes} × Fin (n + 1) => (SolutionCoordinate.η a.1.1 a.2 : SolutionCoordinate F n)) ∪
        Set.range (fun a : WildPrime F × Fin (n + 1) × Fin (n + 1) => (SolutionCoordinate.j a.1 a.2.1 a.2.2 : SolutionCoordinate F n))), f (Ser.X L i) = 0 :=
      fun i hi => z i (fin.mem_toFinset.2 hi)
    have mul0 : ∀ a b : B, a ∈ maximalIdeal B → b ∈ maximalIdeal B → a * b = 0 := fun a b ha hb =>
      ((sq _).symm.trans nil).le (Ideal.mul_mem_mul ha hb)
    simp only [Cond] at k
    set P := solOf (cmpMap (algebraMap L B) c) fun a => f (Ser.X L a) with hP
    have xe : ∀ g a b, (P.x g - 1) a b = f (Ser.X L (SolutionCoordinate.x g a b)) := fun g a b => by simp [hP, solOf]
    intro i
    cases i with
    | x g a b =>
      rw [← xe]
      refine RankInduction₂.Rep.Gens.add ch nil hg (u := fun g => (P.x g - 1) a b) ?_ ?_ ?_ g
      · exact (isCont_mat_iff.1 k.rep.cont a b).sub (.const _)
      · rintro g (hgs | hgi)
        · rw [xe]; exact z' _ (Or.inl (Or.inl ⟨(⟨g, hgs⟩, a, b), rfl⟩))
        · simp [k.unr g hgi]
      · intro g h
        have e : P.x (g * h) - 1 = (P.x g - 1) + (P.x h - 1) + (P.x g - 1) * (P.x h - 1) := by
          rw [k.rep.mul]; noncomm_ring
        simp only [e, Matrix.add_apply, Matrix.mul_apply]
        rw [Finset.sum_eq_zero fun l _ => mul0 _ _ (by rw [xe]; exact m _) (by rw [xe]; exact m _), add_zero]
    | η v a =>
      by_cases hv : v.1 ∈ S.primes
      · exact z' _ (Or.inl (Or.inr ⟨(⟨v, hv⟩, a), rfl⟩))
      · have := congrFun (k.η_zero v hv) a
        simpa [hP, solOf] using this
    | j v a b => exact z' _ (Or.inr ⟨(v, a, b), rfl⟩)

theorem exists_pt (L : Dom E) (c : Cmp F n L) (S : F.Lev) (h : solIdeal c S ≠ ⊤) : Nonempty (RankInduction₂.Rep.Pt (Cond L c S)) := by
  by_contra hne
  apply h
  rw [solIdeal_eq, eq_top_iff]
  intro x _
  simp only [RankInduction₂.Rep.ideal, Ideal.mem_iInf]
  intro B _ _ _ f _ hf
  have : IsLocalHom ((Ideal.Quotient.mkₐ L (maximalIdeal B ^ (0 + 1))).comp f) :=
    ⟨fun x u => (RankInduction₂.Rep.localMk.1 (f x) u).of_map f x⟩
  exact (hne ⟨⟨(Ideal.Quotient.mkₐ L (maximalIdeal B ^ (0 + 1))).comp f, RankInduction₂.Rep.nil_quot le_rfl,
    (prob L c S).map _ RankInduction₂.Rep.localMk hf⟩⟩).elim

end ArtinAllFieldsProofs.ClosedConditionRepresentability
