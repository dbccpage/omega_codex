import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.ExchangeBlocks
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.GenericSmoothness
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.RepresentabilityStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.DivisorGermSmooth
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

def turnLoc {R : Type} [CommRing R] (ζ : R) (P : Loc D.K n R) : Loc D.K n R :=
  ⟨P.toPar.swap D, P.t, fun v g => unipotentConj P.t (turnMat D ζ P.t v) (P.c v g)⟩

theorem turnLoc_toLoc {R : Type} [CommRing R] (ζ : R) (P : Sol D.K n R) : (P.turn D ζ).toLoc = turnLoc ζ P.toLoc := rfl

section maps
variable {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')

theorem turnMat_map (ζ : R) (t : Fin n → R) (v) : (turnMat D ζ t v).map f = turnMat D (f ζ) (f ∘ t) v := by
  ext i k
  simp only [turnMat, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs <;> simp_all <;> (split_ifs <;> simp [map_prod])

theorem turnMat_zero (t : Fin n → R) (v) : turnMat D (0 : R) t v = 1 := by
  ext i k
  simp only [turnMat, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem val_map (g : El n R) (a : ElementCoordinate n) : a.val (g.map f) = f (a.val g) := by
  cases a <;> simp [ElementCoordinate.val, Matrix.sub_apply, Matrix.one_apply, apply_ite f]

theorem val_one (a : ElementCoordinate n) : a.val (1 : El n R) = 0 := by
  cases a <;> simp [ElementCoordinate.val]

theorem turnLoc_map (ζ : R) (P : Loc D.K n R) : (turnLoc ζ P).map f = turnLoc (f ζ) (P.map f) := by
  refine Loc.ext rfl ?_ rfl ?_
  · funext v g i; simp only [turnLoc, Par.swap, Par.map_δ, Loc.map_toPar]
  · funext v g; simp only [turnLoc, Loc.map_c, Loc.map_t]
    rw [map_uconj P.t f, turnMat_map]; rfl

theorem Loc.co_map' (P : Loc D.K n R) (a) : (P.map f).co a = f (P.co a) := by
  rcases a with (_ | ⟨v, g, i⟩) | j | ⟨v, g, a⟩
  · rfl
  · simp [Loc.co, Par.co]
  · rfl
  · simp only [Loc.co, Loc.map_c]; exact val_map f _ a
end maps

section local_
variable {B : Type} [CommRing B] [IsLocalRing B]

theorem map_residue_eq_one_of_coord_mem (g : El n B) (h : ∀ a : ElementCoordinate n, a.val g ∈ maximalIdeal B) : g.map (residue B) = 1 := by
  refine El.ext ?_ (funext fun j => ?_)
  · ext i k
    have := (residue_eq_zero_iff _).2 (h (.y i k))
    simp only [ElementCoordinate.val, Matrix.sub_apply, map_sub] at this
    simp only [El.map_y, Matrix.map_apply, El.one_y]
    rw [sub_eq_zero] at this; rw [this, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  · simpa [ElementCoordinate.val] using (residue_eq_zero_iff _).2 (h (.e j))

theorem turnLoc_co_mem (P : Loc D.K n B) (hP : ∀ a, P.co a ∈ maximalIdeal B) {ζ : B} (hζ : ζ ∈ maximalIdeal B) (a) :
    (turnLoc ζ P).co a ∈ maximalIdeal B := by
  rcases a with (_ | ⟨v, g, i⟩) | j | ⟨v, g, a⟩
  · exact hP (.par .w)
  · exact hP (.par (.δ v g _))
  · exact hP (.t j)
  · rw [← residue_eq_zero_iff]
    show residue B (a.val (unipotentConj P.t (turnMat D ζ P.t v) (P.c v g))) = 0
    rw [← val_map, map_uconj P.t, turnMat_map, (residue_eq_zero_iff _).2 hζ, turnMat_zero, one_unipotentConj,
      map_residue_eq_one_of_coord_mem _ fun a => hP (.c v g a), val_one]

theorem turn_co_mem (P : Sol D.K n B) (hP : ∀ a, P.co a ∈ maximalIdeal B) {ζ : B} (hζ : ζ ∈ maximalIdeal B) (a) :
    (P.turn D ζ).co a ∈ maximalIdeal B := by
  rcases a with a | ⟨g, a⟩ | ⟨v, i⟩ | ⟨v, a⟩
  · exact turnLoc_co_mem P.toLoc (fun a => hP (.loc a)) hζ a
  · exact hP (.x g a)
  · exact hP (.η v i)
  · rw [← residue_eq_zero_iff]
    show residue B (a.val (groupLaw₂ P.t (P.j v) ⟨turnMat D ζ P.t v, 0⟩)) = 0
    have ht : (residue B) ∘ P.t = 0 := funext fun j => (residue_eq_zero_iff _).2 (hP (.loc (.t j)))
    have h0 : El.map (residue B) (⟨turnMat D ζ P.t v, 0⟩ : El n B) = 1 := by
      refine El.ext ?_ (funext fun j => by simp)
      simp only [El.map_y]; rw [turnMat_map, (residue_eq_zero_iff _).2 hζ, turnMat_zero]; rfl
    rw [← val_map, map_groupMul P.t, h0, map_residue_eq_one_of_coord_mem _ fun a => hP (.j v a), one_groupMul, val_one]
end local_

theorem coord_universalLocal (a) : (uL O D.K n).co a = Ser.X O a := by
  rcases a with (_ | ⟨v, g, i⟩) | j | ⟨v, g, (⟨i, k⟩ | j)⟩
  · rfl
  · simp [uL, Loc.co, Par.co, Loc.of, Par.of]
  · rfl
  · simp [uL, Loc.co, Loc.of, ElementCoordinate.val, ElementCoordinate.of]
  · rfl

theorem coord_universalSolution (a) : (uS O D.K n).co a = Ser.X O a := by
  rcases a with ((_ | ⟨v, g, i⟩) | j | ⟨v, g, (⟨i, k⟩ | j)⟩) | ⟨g, (⟨i, k⟩ | j)⟩ | ⟨v, i⟩ | ⟨v, (⟨i, k⟩ | j)⟩
  all_goals first | rfl | simp [uS, Sol.co, Sol.of, Loc.co, Loc.of, Par.co, Par.of, ElementCoordinate.val, ElementCoordinate.of]

theorem p_mem' {σ : Type} : (p : Ser O σ) ∈ maximalIdeal (Ser O σ) := by
  have h1 : (p : O) ∈ maximalIdeal O := IsScal.p_mem
  haveI := (AnalyticLocalRing.loc (O := O) (B := Ser O σ))
  rw [← map_natCast (algebraMap O (Ser O σ))]
  exact map_nonunit (algebraMap O (Ser O σ)) _ h1


theorem map_turn_loc {B : Type} [CommRing B] [Algebra O B] (e : ℕ) (φ : 𝒰 O D.K n →ₐ[O] B) :
    ((uS O D.K n).map (φ.comp (turn O D n e))).toLoc = turnLoc ((p : B) ^ (e + 1)) ((uS O D.K n).map φ).toLoc := by
  have ζm' : ((p : 𝒰 O D.K n) ^ (e + 1)) ∈ maximalIdeal _ := Ideal.pow_mem_of_mem _ p_mem' _ (Nat.succ_pos _)
  have h2 : (uS O D.K n).map (turn O D n e) = (uS O D.K n).turn D ((p : 𝒰 O D.K n) ^ (e + 1)) :=
    Sol.map_hom (turn_co_mem _ (fun a => by rw [coord_universalSolution]; exact Ser.X_mem a) ζm')
  calc ((uS O D.K n).map (φ.comp (turn O D n e))).toLoc = ((uS O D.K n).map (turn O D n e)).toLoc.map (φ : 𝒰 O D.K n →+* B) := rfl
    _ = (turnLoc ((p : 𝒰 O D.K n) ^ (e + 1)) (uS O D.K n).toLoc).map (φ : 𝒰 O D.K n →+* B) := by rw [h2]; rfl
    _ = _ := by rw [turnLoc_map, map_pow, map_natCast]; rfl

section
variable {R : Type} [CommRing R] [Algebra O R] {k : ℕ}

variable (O) in
def Holds (𝔠 : Cond D.K) (P : Loc D.K n R) : Prop := ∀ r, 𝔠.Eqn O P r → r = 0

theorem holds_iff (𝔠 : Cond D.K) (φ : 𝒰 O D.K n →ₐ[O] R) :
    𝔠.ideal O (uS O D.K n).toLoc ≤ RingHom.ker φ ↔ Holds O 𝔠 ((uS O D.K n).map φ).toLoc := by
  rw [Sol.map_toLoc, RingHom.ker_eq_comap_bot, ← Ideal.map_le_iff_le_comap, Cond.map_ideal, Cond.ideal, Ideal.span_le]
  exact ⟨fun h r m => h m, fun h r m => h r m⟩

theorem Holds.tri {𝔠 : Cond D.K} {P : Loc D.K n R} (h : Holds O 𝔠 P) (v g) : (P.c v g).y ∈ tri n R (up v.1) :=
  fun i l o => h _ (.tri v g i l o)

theorem block_weight_swapHalves {b : ℕ} (h : b + 2 * D.b ≤ k) {v} (hv : v ∈ DistinguishedWildPrimes D) (i : Fin (k + k + 1 + 1)) :
    (RankInduction₂.blk D (k + 1 + b)).wt v i = (RankInduction₂.blk D b).wt v (swapHalves i) := by
  have hN : D.N = 2 * D.b + 1 := rfl
  obtain ⟨i | i, rfl⟩ := (eqv k).surjective i <;> have := i.2 <;>
    simp only [sw_eqv_inl, swapHalves_inr, eqv_inl_val, eqv_inr_val, RankInduction₂.blk, hv, true_and, hN]
  · rw [if_neg (by omega), if_neg (by omega)]
  · split_ifs <;> first | rfl | omega | (congr 2; push_cast; ring)

theorem holds_flip [IsDomain R] {b₁ b₂ : ℕ} (hw : ∀ v ∈ DistinguishedWildPrimes D, ∀ i : Fin (k + k + 1 + 1), (RankInduction₂.blk D b₂).wt v i = (RankInduction₂.blk D b₁).wt v (swapHalves i))
    {P P' : Loc D.K (k + k + 1) R} (H : Holds O (RankInduction₂.blk D b₁) P) (L : IsLoc P') (ht : ∀ j, P'.t j ≠ 0) (w : P'.w = P.w)
    (hδ : ∀ v g i, P'.δ v g i = P.δ v g (if v ∈ DistinguishedWildPrimes D then swapHalves i else i))
    (off : ∀ v ∉ DistinguishedWildPrimes D, ∀ g, (P'.c v g).y = (P.c v g).y) (on : ∀ v ∈ DistinguishedWildPrimes D, ∀ g, (P'.c v g).y = flip v (P.c v g).y) :
    Holds O (RankInduction₂.blk D b₂) P' := by
  have tr (v g) : (P'.c v g).y ∈ tri _ R (up v.1) := by
    by_cases hv : v ∈ DistinguishedWildPrimes D
    · rw [on v hv]; exact flip_tri (H.tri v g)
    · rw [off v hv]; exact H.tri v g
  have dg (v g i) : (P'.c v g).y i i = P'.δ v g i := by
    rw [hδ]
    by_cases hv : v ∈ DistinguishedWildPrimes D
    · rw [on v hv, if_pos hv, flip_diag]; exact sub_eq_zero.1 (H _ (.chr v g _))
    · rw [off v hv, if_neg hv]; exact sub_eq_zero.1 (H _ (.chr v g _))
  intro r hr
  cases hr with
  | w => rw [w]; exact H _ .w
  | tri v g i l o => exact tr v g i l o
  | chr v g i => exact sub_eq_zero.2 (dg v g i)
  | tors v g j a =>
    have := (L.tors v g a).2 j
    rw [El.a, minor_tri _ (tr v g), Finset.prod_eq_one fun i _ => (dg v g i).trans ((L.chr v i).tors g a), sub_eq_self] at this
    exact (mul_eq_zero.1 this).resolve_left (ht j)
  | wt v g i x a m =>
    have hv : v ∈ DistinguishedWildPrimes D := (FlaggedLoci.blk_wt.1 a).1.1
    rw [hδ, if_pos hv]
    exact H _ (.wt v g _ x (by rw [← hw v hv, a]) m)
  | zero j a => exact absurd a (Set.notMem_empty _)
  | cut v g i l a => obtain ⟨_, a, -⟩ := a; exact absurd a (Set.notMem_empty _)
  | half v g i l a _ => exact absurd a (Set.notMem_empty _)
  | tie v g i l a => exact absurd a (Set.notMem_empty _)
  | modp _ a _ => exact absurd a id

theorem locusPoint_of_nonZeroDivisor {S : D.K.Lev} {P : Sol D.K (k + k + 1) R} {β τ : R} {bb : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → Matrix (Fin (k + 1)) (Fin (k + 1)) R}
    (sol : IsSol S P) (tr : ∀ v g, (P.c v g).y ∈ tri _ R (up v.1)) (hτ : τ ∈ nonZeroDivisors R)
    (X : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1), upperRightBlock₆ k v.1 (P.c v.1 g).y = β • bb v g)
    (V : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1), lowerRightBlock₃ k v.1 (P.c v.1 g).y = upperLeftBlock₃ k v.1 (P.c v.1 g).y + (sgn v.1 * τ) • bb v g)
    (cont : ∀ (v : DistinguishedWildPrimes D) (i l : Fin (k + 1)), IsCont R fun g : Dec v.1.1 => bb v g i l) : WPt k S P β τ bb := by
  have reg (v : WildPrime D.K) : sgn v * τ ∈ nonZeroDivisors R := by
    unfold sgn; split_ifs
    · rwa [one_mul]
    · exact mul_mem (isUnit_one.neg.mem_nonZeroDivisors) hτ
  have can (v : WildPrime D.K) {A B : Matrix (Fin (k + 1)) (Fin (k + 1)) R} (e : (sgn v * τ) • A = (sgn v * τ) • B) : A = B := by
    ext i l; exact (mul_cancel_left_mem_nonZeroDivisors (reg v)).1 (congrFun₂ e i l)
  refine ⟨sol, X, V, fun v g i l a => ?_, fun v g h => ?_, cont⟩
  · have := congrFun₂ (V v g) i l
    rw [blkV'_tri (tr _ g) a, Matrix.add_apply, upperLeftBlock_eq_zero_of_triangular (tr _ g) a, zero_add] at this
    exact (mul_cancel_left_mem_nonZeroDivisors (reg v.1)).1 (this.symm.trans (mul_zero _).symm)
  have e : (P.c v.1 (g * h)).y = triangularAlgebraMul P.t (P.c v.1 g).y (P.c v.1 h).y := congrArg El.y ((sol.comp v.1).mul g h)
  have e' := congrArg (fun y => bl (hat k v.1 y)) e
  have V' (g) : (sgn v.1 * τ) • bb v g = lowerRightBlock₃ k v.1 (P.c v.1 g).y - upperLeftBlock₃ k v.1 (P.c v.1 g).y := by rw [V]; abel
  simp only [hat_omul_eq_ite] at e'
  simp only [tilde, ← V]
  split_ifs at e' ⊢ <;>
    rw [triangularAlgebraMul_eq_mul_of_triangular _ (hat_tri.2 (tr _ _)) (hat_tri.2 (tr _ _)), blockForm_mul, bl_hat_eq_fromBlocks (tr _ _), bl_hat_eq_fromBlocks (tr _ _), bl_hat_eq_fromBlocks (tr _ _)] at e' <;>
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, true_and] at e' ⊢ <;>
    obtain ⟨a, -, c⟩ := e' <;> refine ⟨a, can v.1 ?_, c⟩ <;>
    rw [smul_add, ← Matrix.mul_smul, ← Matrix.smul_mul, V', V', V', a, c, Matrix.mul_sub, Matrix.sub_mul] <;> abel
end

section
variable {B : Type} [CommRing B] [Algebra O B] [IsCNL B] {k : ℕ} {S : D.K.Lev}

theorem solutionInclusion_variable (s) : solutionInclusion O k (Ser.X O s) = Ser.X O (.inl s : WCo D k) := Ser.ev_X (fun _ => Ser.X_mem _) s

theorem map_solutionInclusion_universal : (uS O D.K (k + k + 1)).map (solutionInclusion O k) = tautologicalSolution₂ O k := by
  rw [uS, Rep.sol_map_of]; simp only [solutionInclusion_variable]; rfl

theorem restr_incl (r : 𝒰 O D.K (k + k + 1)) : restrW O k (solutionInclusion O k r) = r := by
  have : (restrW O k).comp (solutionInclusion O k) = AlgHom.id O (𝒰 O D.K (k + k + 1)) := Ser.hom_ext _ _ fun s => by
    rw [AlgHom.comp_apply, solutionInclusion_variable, restrW, Ser.ev_X (by rintro (s | s); exacts [Ser.X_mem s, zero_mem _])]; rfl
  exact AlgHom.congr_fun this r

theorem sol_comp (ψ : Ser O (WCo D k) →ₐ[O] B) :
    (uS O D.K (k + k + 1)).map (ψ.comp (solutionInclusion O k)) = Sol.of fun s => ψ (Ser.X O (.inl s)) := by
  rw [uS, Rep.sol_map_of]; simp only [AlgHom.comp_apply, solutionInclusion_variable]

theorem exists_lift (ψ₀ : Ser O (WCo D k) →ₐ[O] B) [IsLocalHom ψ₀] (φ : 𝒰 O D.K (k + k + 1) →ₐ[O] DualNumber B) [IsLocalHom φ]
    (hφ : ∀ r, (φ r).fst = ψ₀ (solutionInclusion O k r)) {β τ : DualNumber B} {bb : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → Matrix (Fin (k + 1)) (Fin (k + 1)) (DualNumber B)}
    (hβ : β.fst = ψ₀ (βW O k)) (hτ : τ.fst = ψ₀ (τW O k)) (hb : ∀ v g i l, (bb v g i l).fst = ψ₀ (Ser.X O (.inr (.b v g i l))))
    (W : WPt k S ((uS O D.K (k + k + 1)).map φ) β τ bb) {b₀ : ℕ} (H : (RankInduction₂.blk D b₀).ideal O (uS O D.K (k + k + 1)).toLoc ≤ RingHom.ker φ) :
    ∃ ψ : Ser O (WCo D k) →ₐ[O] DualNumber B, (∀ x, (ψ x).fst = ψ₀ x) ∧ (∀ r, ψ (solutionInclusion O k r) = φ r) ∧ ψ (βW O k) = β ∧ ψ (τW O k) = τ ∧
      wAll O k S b₀ ≤ RingHom.ker ψ := by
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom φ
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom ψ₀
  let a : WCo D k → DualNumber B := Sum.elim (fun s => φ (Ser.X O s)) fun x => match x with
    | .beta => β | .tau => τ | .b v g i l => bb v g i l
  have fa (x) : (a x).fst = ψ₀ (Ser.X O x) := by
    rcases x with s | (_ | _ | ⟨v, g, i, l⟩)
    exacts [(hφ _).trans (by rw [solutionInclusion_variable]), hβ, hτ, hb v g i l]
  have m (x) : a x ∈ maximalIdeal _ := fun u => Rep.X_mem ψ₀ x (fa x ▸ TrivSqZeroExt.isUnit_iff_isUnit_fst.1 u)
  have e := Ser.ev_X (O := O) m
  set ψ := Ser.ev O a
  have lψ : IsLocalHom ψ := (Ser.isLocalHom_iff ψ).2 fun x => by rw [e]; exact m x
  have := Rep.local_comp ψ (solutionInclusion O k)
  have c : ψ.comp (solutionInclusion O k) = φ := Ser.hom_ext _ _ fun s => by rw [AlgHom.comp_apply, solutionInclusion_variable, e]; rfl
  refine ⟨ψ, fun x => ?_, fun r => AlgHom.congr_fun c r, e _, e _, sup_le (fun x hx => ?_) ?_⟩
  · exact (AlgHom.congr_fun (Ser.hom_ext ψ₀ ((TrivSqZeroExt.fstHom O B B).comp ψ) fun x => by
      rw [AlgHom.comp_apply, e]; exact (fa x).symm) x).symm
  · simp only [wCore, Ser.cut, Ideal.mem_iInf] at hx
    refine hx _ _ _ inferInstance ψ lψ ?_
    rw [← sol_comp, c]
    simp only [e]
    exact W
  · rw [← map_solutionInclusion_universal, Sol.map_toLoc, ← Cond.map_ideal, Ideal.map_le_iff_le_comap]
    intro r hr
    have := H hr
    rw [← c] at this
    exact this
end

end ArtinAllFieldsProofs.TwoFlagLocus.DivisorGermSmooth
