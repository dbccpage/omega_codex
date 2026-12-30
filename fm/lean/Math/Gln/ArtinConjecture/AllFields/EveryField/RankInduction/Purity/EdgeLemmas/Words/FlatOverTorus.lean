import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.FlatOffDiscriminant
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.EdgeWords
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Fr NumberedRoots Iwasawa
open NumberedSplittingAlgebra (torusElementOf gens var_cases)
open Pat (OO ultraLimitHom StageIndex₂)
open Sh (Tame Datum)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {W A B C σ : Type} [CommRing W] [CommRing A] [CommRing B] [CommRing C]
  [IsScal p W] {O Γ : Type} [CommRing O] [IsCoef p O] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

theorem flat_cm [IsRegularLocalRing A] [IsLocalRing B] [IsNoetherianRing B] [IsCM B] (f : A →+* B) (l : IsLocalHom f)
    (h : ringKrullDim A + ringKrullDim (B ⧸ (maximalIdeal A).map f) ≤ ringKrullDim B) : f.Flat :=
  letI := f.toAlgebra; haveI : IsLocalHom (algebraMap A B) := l; RegularLocalRings.flat A B h

theorem flat_cut [IsRegularLocalRing A] [IsRegularLocalRing B] {w : B} (m : w ∈ maximalIdeal B) (r : w ∈ nonZeroDivisors B) (f : A →+* B) (l : IsLocalHom f)
    (h : ringKrullDim A + ringKrullDim (B ⧸ Ideal.span {w} ⊔ (maximalIdeal A).map f) + 1 ≤ ringKrullDim B) : ((Ideal.Quotient.mk (Ideal.span {w} : Ideal B)).comp f).Flat := by
  have := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ B
  have cm := IsCM.quotient_regular ((RingTheory.Sequence.isWeaklyRegular_singleton_iff B w).2 (isRegular_iff_mem_nonZeroDivisors.2 r).1)
  rw [Ideal.ofList_singleton] at cm
  have := Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top m)
  have su := Ideal.Quotient.mk_surjective (I := .span {w})
  have := IsLocalRing.of_surjective' _ su
  have := IsLocalHom.of_surjective _ su
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors r m, ENat.WithBot.add_le_add_one_right_iff,
    ← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup (.span {w}) ((maximalIdeal A).map f)), Ideal.map_map] at h
  exact flat_cm _ (RingHom.isLocalHom_comp _ _) h

theorem flat_comp {f : A →+* B} {g : B →+* C} {w v} (h : ((Ideal.Quotient.mk (Ideal.span {w} : Ideal B)).comp f).Flat) (fl : g.Flat) (e : g w = v) :
    (((Ideal.Quotient.mk (.span {v})).comp g).comp f).Flat := by
  rw [← e, ← Set.image_singleton, ← Ideal.map_span]
  exact h.comp (ArtinAllFields.Stalk.flat_quotient fl _)

include p in
theorem std_w [Fintype σ] (δ : ArtinAllFields.Pt O Γ (MvPowerSeries σ W)) (tf : tors O Γ ≤ RingHom.ker δ) (w : σ) (γ : σ → Γ) (x : ∀ k ≠ w, δ (of O (γ k)) = 1 + .X k)
    (gen : ∀ K : Subgroup Γ, IsClosed (K : Set Γ) → (∀ a, IsOfFinOrder a → a ∈ K) → (∀ k ≠ w, γ k ∈ K) → ∀ a, a ∈ K) :
    ((Ideal.Quotient.mk (Ideal.span {.X w} : Ideal (MvPowerSeries σ W))).comp (Ideal.Quotient.lift _ δ tf)).Flat := by
  have := regular_tors O Γ
  have hp := p_of (MvPowerSeries.C (σ := σ) (R := W))
  obtain ⟨a, aw, ak⟩ : ∃ a : σ → Iwasawa O Γ, a w = p ∧ ∀ k ≠ w, a k = of O (γ k) - 1 := ⟨update (of O <| γ ·) w (p + 1) - 1, by simp, by simp +contextual⟩
  replace x (k) (ne : k ≠ w) : δ (a k) = .X k := by simp [ak k ne, x k ne]
  have m (k) : δ (a k) ∈ maximalIdeal _ := if h : k = w then by rwa [h, aw, map_natCast] else x k h ▸ X_mem k
  have top (P : Ideal (Iwasawa O Γ)) (t : tors O Γ ≤ P) (h : ∀ k, a k ∈ P) : maximalIdeal _ ≤ P := fun b nu => by
    have le : {g | of O g - 1 ∈ P} ⊆ (Subgroup.closure {g | of O g - 1 ∈ P}).topologicalClosure := Subgroup.subset_closure.trans subset_closure
    have k : RingHom.ker (aug O Γ) ≤ P := by
      rw [ker_aug, ← Set.eq_univ_of_forall (s := SetLike.coe _) (gen _ (Subgroup.isClosed_topologicalClosure _) (fun g o => le (augIdeal_le.1 t g o))
        fun k ne => le (show _ - _ ∈ P from ak k ne ▸ h k)), augIdeal_topologicalClosure, augIdeal_le]
      exact fun _ => id
    obtain ⟨c, e⟩ : (p : O) ∣ aug _ _ b := by rw [← Ideal.mem_span_singleton, ← IsCoef.maximalIdeal_eq]; exact mt (Iwasawa.isUnit_iff b).2 nu
    exact (P.sub_mem_iff_left (P.mul_mem_right (algebraMap O _ c) (h w))).1 (k (by simp [aw, e]))
  refine flat_cut (A := Iwasawa O Γ ⧸ tors O Γ) (B := MvPowerSeries σ W) (w := .X w) (X_mem w) MvPowerSeries.X_mem_nonzeroDivisors (Ideal.Quotient.lift _ δ tf) ⟨Ideal.Quotient.mk_surjective.forall.2 fun b u => IsUnit.map _ (by_contra fun nu => top ((maximalIdeal _).comap δ) (tf.trans (Ideal.ker_le_comap _)) m nu u)⟩ ?_
  refine (add_le_add (add_le_add (dim_le _ a (fun k u => m k (u.map δ)) fun P _ => top P) (dim_le _ Empty.elim (fun k => k.elim) fun P _ le _ => ?_)) le_rfl).trans ?_
  · obtain ⟨h, le⟩ := sup_le_iff.1 le
    have this (k) : δ (a k) ∈ P := le (Ideal.mem_map_of_mem (Ideal.Quotient.lift _ δ tf) (x := Ideal.Quotient.mk _ (a k)) fun u => m k (u.map (Ideal.Quotient.lift _ δ tf)))
    exact ps_le (scal_le _ (by simpa [aw] using this w)) fun k => if e : k = w then e ▸ h (Ideal.mem_span_singleton_self _) else x k e ▸ this k
  · rw [ringKrullDim_mvPowerSeries, IsDiscreteValuationRing.ringKrullDim_eq_one]; simp [add_comm]

theorem flat_w {𝔣 : RankInduction₂.Frame W n S} (ν : NumberedSplittingAlgebra 𝔣) (dp : S.IsDeep) {O : Type} [CommRing O] [IsCoef p O] (δ : ArtinAllFields.Pt O (S.Tor (n + 1)) (OO ν.Λ)) (hδ : ∀ i a, δ (of O (S.emb i a)) = Fr.const _ (ν.y.δ i a).1) :
    ∃ tf : tors O _ ≤ RingHom.ker δ, ∀ {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [FFinite p B] {u : OO ν.Λ →+* B}, PEtale p u → (p : B) ∈ maximalIdeal B →
      IsUnit (u (Fr.const _ ν.y.disc)) → (((Ideal.Quotient.mk (.span {u (ν.oo (Fr.const _ (.X 𝔣.w)))})).comp u).comp (Ideal.Quotient.lift _ δ tf)).Flat := by
  obtain ⟨s, l, res, -, sw, x, et⟩ := ν.coords
  have hp := p_of (MvPowerSeries.C (σ := Fin 𝔣.r) (R := OO W))
  have hq := p_of (s.comp MvPowerSeries.C)
  have small {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (f : A →+* B) [IsLocalHom f] {a} (m : a - 1 ∈ maximalIdeal A) : f a - 1 ∈ maximalIdeal B := by
    simpa only [map_sub, map_one] using map_nonunit f _ m
  choose χ sm w g using fun i => exists_chr dp hp ((𝔣.y.map (MvPowerSeries.map (Fr.const W))).δ i) (fun a => small (MvPowerSeries.map (Fr.const W)) (𝔣.small.δ i a))
    (fun v b => .X (bif b then ke 𝔣 (v, i) else ka 𝔣 (v, i))) fun _ _ => X_mem _
  have t (i a) (o : IsOfFinOrder a) : χ i a = 1 := by simpa [torsion_wildProjection_of_isOfFinOrder dp o, Datum.map, 𝔣.tors i a o] using w i a
  have X (k) (ne : k ≠ 𝔣.w) : (χ (torusElementOf S (𝔣.var k)).1 (torusElementOf S (𝔣.var k)).2).1 = 1 + .X k := by
    obtain ⟨v, a, i, q⟩ | ⟨⟨v, i⟩, rfl⟩ | ⟨⟨v, i⟩, rfl⟩ := var_cases ne
    · simpa [q, torusElementOf, wildProjection_loc, Datum.map, var_δ 𝔣 q] using congrArg Units.val (w i (S.loc v.1.place a.1))
    · rw [var_aIndex]; exact g i v false
    · rw [var_etaIndex]; exact g i v true
  have same (i a) : s (χ i a) = Fr.const _ (ν.y.δ i a).1 := congrArg Units.val <| gens 𝔣 dp i (((Units.map s.toMonoidHom).comp (χ i)).eqLocus ((ν.y.map (Fr.const _)).δ i))
    (closed_eq hq (fun a => small s (sm i a)) fun a => small (Fr.const _) (ν.small.δ i a)) (fun a o => show _ = _ by simp [t i a o, Datum.map, ν.δ_tors dp i o])
    (fun k a ne e => Units.ext (by have := x k ne; rwa [← s.map_one, ← map_add, ← X k ne, e] at this)) a
  let ψ : S.Tor (n + 1) →* MvPowerSeries (Fin 𝔣.r) (OO W) := ⟨⟨fun a => ∏ i, (χ i (a i)).1, by simp⟩, by simp [Finset.prod_mul_distrib]⟩
  have ψe (i a) : ψ (S.emb i a) = χ i a := by
    change ∏ j, (χ j (Pi.mulSingle (M := fun _ => S.H) i a j)).1 = _
    rw [Fintype.prod_eq_single i fun j ne => by simp [ne], Pi.mulSingle_eq_same]
  obtain ⟨δ₀, e, rfl⟩ := pt_factor s hq res δ ψ (MonoidHom.pi_ext fun i a => (hδ i a).trans ((congrArg s (ψe i a)).trans (same i a)).symm)
  have tf : tors O _ ≤ RingHom.ker δ₀ := augIdeal_le.2 fun a o => by
    rw [RingHom.sub_mem_ker_iff, e, map_one]
    exact Finset.prod_eq_one (s := .univ) (f := fun i => (χ i (a i)).1) fun i _ => congrArg Units.val (t i _ (IsOfFinOrder.apply o i))
  have := isFFinite (OO W)
  refine ⟨fun a m => (congrArg s (tf m)).trans s.map_zero, fun {B} _ _ _ _ u h m un => ?_⟩
  convert! flat_comp (std_w δ₀ tf 𝔣.w (fun k => S.emb (torusElementOf S (𝔣.var k)).1 (torusElementOf S (𝔣.var k)).2) (fun k ne => by rw [e, ψe, X k ne]) fun K c t h a => ?_)
    ((et h un).flat (maximalIdeal_le_jacobson _ m)) (congrArg u sw) using 1
  · exact Ideal.Quotient.ringHom_ext rfl
  exact Subgroup.pi_mem_of_mulSingle_mem _ fun i => gens 𝔣 dp i (K.comap (S.emb i).toMonoidHom) (c.preimage (S.emb i).continuous)
    (fun a o => t _ ((S.emb i).toMonoidHom.isOfFinOrder o)) (fun k a ne e => by simpa only [e] using! h k ne) _

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.EdgeWords
