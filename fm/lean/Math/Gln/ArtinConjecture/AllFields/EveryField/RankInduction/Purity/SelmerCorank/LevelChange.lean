import Gln.ArtinConjecture.AllFields.GaloisPoints.VersalityProof
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrix
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.Spread
open ArtinSoluble ArtinSoluble.CA Gal Matrix
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {B k ι : Type} [CommRing B] [IsCNL B] [Field k] [CharP k p] [Algebra B k]
  [Fintype ι] [DecidableEq ι] {S T : F.Lev} {ρ : MatRep F.G ι k}

variable (B S T ρ) in
structure Up : Prop where
  rep : ρ.IsRep B S.set
  reg : ∀ v ∈ T.primes, v ∉ S.primes → (ρ (frob v) - 1).det ≠ 0

theorem Up.thick (h : Up B S T ρ) {ξ} (m : ξ ∈ S.homs k) : Up B S T (thick ρ ξ) := ⟨VersalityProof.thick_rep m h.1, fun v a b => by
  rw [VersalityProof.thick_apply m, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, add_neg_cancel, det_fromBlocks_zero₂₁, ← sub_eq_add_neg]
  exact mul_self_ne_zero.2 (h.2 v a b)⟩

theorem Up.rank (h : Up B S T ρ) (le : S ≤ T) : selmerCorank B T ρ = selmerCorank B S ρ := by
  have bal := IsBalanced.xi F.le S.isLevel
  obtain ⟨m, D, u, -, P, -⟩ := h.1.exists_square bal
  have reps : IsReps F.G (T.set \ S.set) fun v : ↥(T.primes \ S.primes) => v.1.place :=
    { mem v := by simpa only [Finset.mem_sdiff, Fld.Lev.mem_primes] using! v.2
      inj v w g m h := Subtype.ext (congrArg (fun v : T.primes => v.1) ((Mx.reps T).inj ⟨v, Finset.sdiff_subset v.2⟩ ⟨w, Finset.sdiff_subset w.2⟩ g m h))
      surj w h := ⟨⟨F.prime w, Finset.mem_sdiff.2 ⟨T.prime_mem_primes.2 h.1, mt S.prime_mem_primes.1 h.2⟩⟩, _, inv_mem (F.mover_mem w), by simp [← F.mover_smul]⟩ }
  obtain ⟨N, u', Q, -⟩ := Selmer.presents_level (K := F.K) S.isLevel.1.stable T.isLevel.1.stable bal.stable (fun _ h => h.1) le (E.nonempty_Pbar.mono bal.lower) h.1 reps
    (φ := fun v => frob v.1) (fun v => isFrob_frob v.1) P
  rw [show S.set \ E.P ∪ T.set \ S.set = T.set \ E.P from (Set.union_comm _ _).trans (sdiff_sup_sdiff_cancel (show S.set ≤ T.set from le) (E.P_subset.trans S.isLevel.2))] at Q
  refine (Mx.PresAt.finrank (Q k)).trans (.trans ?_ (Mx.PresAt.finrank (P k)).symm)
  have un : IsUnit (blockDiagonal fun v : ↥(T.primes \ S.primes) => 1 - ρ (frob v.1)) := by
    rw [isUnit_iff_isUnit_det, det_blockDiagonal]
    refine IsUnit.prod_univ_iff.2 fun v => ?_
    rw [← isUnit_iff_isUnit_det, IsUnit.sub_iff, isUnit_iff_isUnit_det]
    exact ((Finset.mem_sdiff.1 v.2).elim (h.2 v)).isUnit
  generalize blockDiagonal (fun v : ↥(T.primes \ S.primes) => 1 - ρ (frob v.1)) = G at un ⊢
  have mem (x) : x ∈ (fromBlocks D 0 N G).mulVecLin.ker ↔ D *ᵥ (x ∘ .inl) = 0 ∧ G *ᵥ (x ∘ .inr) = -(N *ᵥ (x ∘ .inl)) := by
    rw [LinearMap.mem_ker, mulVecLin_apply, fromBlocks_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff, zero_mulVec, add_zero, add_eq_zero_iff_eq_neg']
  refine (LinearEquiv.ofBijective ((LinearMap.funLeft k k Sum.inl).restrict fun x h => ((mem x).1 h).1) ⟨fun x y h => ?_, fun x => ?_⟩).finrank_eq
  · have l : x.1 ∘ Sum.inl = y.1 ∘ Sum.inl := congrArg Subtype.val h
    have r : x.1 ∘ Sum.inr = y.1 ∘ Sum.inr := mulVec_injective_iff_isUnit.2 un (by rw [((mem _).1 x.2).2, ((mem _).1 y.2).2, l])
    exact Subtype.ext (funext (Sum.rec (congrFun l) (congrFun r)))
  · obtain ⟨y, h⟩ := mulVec_surjective_iff_isUnit.2 un (-(N *ᵥ x.1))
    exact ⟨⟨Sum.elim x.1 y, (mem _).2 ⟨x.2, h⟩⟩, rfl⟩

theorem Up.versal (h : Up B S T ρ) (le : S ≤ T) {Z} : IsVersal B S ρ Z → IsVersal B T ρ Z := fun ⟨m, m', V, a, b, l, d, z, H⟩ =>
  have s := h.thick ((VersalityProof.sigma_spec F k).1 S)
  ⟨m, m', V, (h.rank le).trans a, (s.rank le).trans b, fun _ x => S.homs_mono le (l x), d, z, fun ξ x => by
    rw [(h.thick (l x)).rank le, (s.thick (l x)).rank le]; exact H ξ x⟩

theorem no_inv {v : F.Prime} (h : (ρ (frob v) - 1).det ≠ 0) : localInv ρ.lin v.place = ⊥ ∧ localInv ρ.dual.lin v.place = ⊥ := by
  refine ⟨VersalityProof.fr_iff.2 fun x e => eq_zero_of_mulVec_eq_zero h ?_, VersalityProof.fr_iff.2 fun x e => eq_zero_of_vecMul_eq_zero h ?_⟩
  · rw [sub_mulVec, e _ (frob_mem v), one_mulVec, sub_self]
  · simpa [vecMul_sub, sub_eq_zero, mulVec_transpose] using e (frob v)⁻¹ ((Dec v).inv_mem (frob_mem v))

end ArtinAllFields.EF.RankInduction₂.Purity₃.Spread
