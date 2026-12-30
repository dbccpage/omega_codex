import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.LocalCharacterPolydisc
import Gln.ArtinConjecture.AllFields.EveryField.BaseField
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TangentVectors
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability.DeformationProblems
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SmoothOverBlocks.Replacement
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.LocalDataOverBlocks
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.Smo
open scoped Classical

section dual
variable {O P U K : Type} [CommRing O] [CommRing P] [CommRing U] [CommRing K] [Algebra O P] [Algebra O U]
  (π : P →ₐ[O] U) (χ : U →+* K) {l : P → K} (hl : Fn (χ.comp π.toRingHom) (RingHom.ker π) l) (u : K)

def N : Ideal (DualNumber P) where
  carrier := {z | π z.fst = 0 ∧ χ (π z.snd) = -(u * l z.fst)}
  zero_mem' := by simp [show l 0 = 0 by simpa using hl.mul 0 0 (zero_mem _)]
  add_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    exact ⟨by simp [a1, b1], by simp [a2, b2, hl.add _ a1 _ b1]; ring⟩
  smul_mem' := by
    rintro x a ⟨a1, a2⟩
    refine ⟨by simp [a1], ?_⟩
    simp [a1, a2, hl.mul _ _ a1]; ring

abbrev Ext : Type := DualNumber P ⧸ N π χ hl u

theorem ext_eq {a b : DualNumber P} : (Ideal.Quotient.mk (N π χ hl u) a = Ideal.Quotient.mk _ b) ↔
    π (a.fst - b.fst) = 0 ∧ χ (π (a.snd - b.snd)) = -(u * l (a.fst - b.fst)) := by
  rw [Ideal.Quotient.eq]
  change π (a - b).fst = 0 ∧ _ ↔ _
  simp

def pr : Ext π χ hl u →ₐ[O] U :=
  Ideal.Quotient.liftₐ _ (π.comp (TrivSqZeroExt.fstHom O P P)) fun _ h => h.1

theorem proj_mk_eq_map_fst (a : DualNumber P) : pr π χ hl u (Ideal.Quotient.mk _ a) = π a.fst := rfl

theorem isCNL_extension [IsCNL P] [Nontrivial U] : IsCNL (Ext π χ hl u) := by
  have := FlaggedLoci.isCNL_dualNumber (B := P)
  have : Nontrivial (Ext π χ hl u) := (pr π χ hl u).toRingHom.domain_nontrivial
  exact isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective

theorem isLocalHom_proj_of_surjective [IsCNL P] [IsLocalRing U] (s : Function.Surjective π) : IsLocalHom (pr π χ hl u) := by
  have := isCNL_extension π χ hl u
  exact ⟨(IsLocalHom.of_surjective (pr π χ hl u).toRingHom fun y => let ⟨x, e⟩ := s y; ⟨Ideal.Quotient.mk _ (TrivSqZeroExt.inl x), e⟩).1⟩

theorem exists_hom {R V : Type} [CommRing R] [Algebra O R] [CommRing V] [Algebra O V] (ρ : R →ₐ[O] V) (sρ : Function.Surjective ρ) (θ : V →ₐ[O] U)
    (j : R →ₐ[O] P) (e : ∀ x, π (j x) = θ (ρ x)) (hχ : Function.Surjective fun x => χ (π x)) {d : R → K}
    (hd : Der ((χ.comp θ.toRingHom).comp ρ.toRingHom) d) (dc : ∀ a, d (algebraMap O R a) = 0) (k : ∀ x, ρ x = 0 → d x = u * l (j x)) :
    ∃ Ψ : V →ₐ[O] Ext π χ hl u, ∀ x, pr π χ hl u (Ψ x) = θ x := by
  let y (x : R) : P := Function.surjInv hχ (-d x)
  have hy (x) : χ (π (y x)) = -d x := Function.surjInv_eq hχ _
  have l0 : l 0 = 0 := by simpa using hl.mul 0 0 (zero_mem _)
  have d1 : d 1 = 0 := by simpa using dc 1
  have d0 : d 0 = 0 := by simpa using dc 0
  let Φ : R →ₐ[O] Ext π χ hl u :=
    { toFun := fun x => Ideal.Quotient.mk _ (TrivSqZeroExt.inl (j x) + TrivSqZeroExt.inr (y x))
      map_one' := (ext_eq ..).2 (by simp [hy, d1, l0])
      map_zero' := (ext_eq ..).2 (by simp [hy, d0, l0])
      map_add' := fun a b => by rw [← map_add]; exact (ext_eq ..).2 (by simp [hy, hd.add, l0]; ring)
      map_mul' := fun a b => by
        rw [← map_mul]; refine (ext_eq ..).2 ?_
        simp [hy, hd.mul, l0, e]; ring
      commutes' := fun a => (ext_eq ..).2 (by simp [hy, dc, l0, TrivSqZeroExt.algebraMap_eq_inl']) }
  have le : RingHom.ker ρ ≤ RingHom.ker Φ := fun x h => Ideal.Quotient.eq_zero_iff_mem.2 (by
    have h : ρ x = 0 := h
    refine ⟨?_, ?_⟩ <;> simp [e, h, hy, k x h])
  refine ⟨AlgHom.liftOfSurjective ρ sρ Φ le, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := sρ x
  refine (congrArg (pr π χ hl u) (AlgHom.liftOfSurjective_apply ρ sρ Φ le x)).trans ?_
  simp [Φ, proj_mk_eq_map_fst, e]

theorem exists_der {A : Type} [CommRing A] (c : A →+* P) (s : U →ₐ[O] Ext π χ hl u) (hs : ∀ x, pr π χ hl u (s x) = x)
    (hc : ∀ a, s (π (c a)) = Ideal.Quotient.mk _ (TrivSqZeroExt.inl (c a))) :
    ∃ d, Der (χ.comp π.toRingHom) d ∧ (∀ a, d (c a) = 0) ∧ ∀ x, π x = 0 → d x = u * l x := by
  have l0 : l 0 = 0 := by simpa using hl.mul 0 0 (zero_mem _)
  let w (x : P) : Ext π χ hl u := Ideal.Quotient.mk _ (TrivSqZeroExt.inl x) - s (π x)
  have ex (x) : ∃ z : DualNumber P, Ideal.Quotient.mk _ z = w x ∧ π z.fst = 0 := by
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (w x)
    exact ⟨z, hz, by rw [← proj_mk_eq_map_fst π χ hl u, hz]; simp [w, hs, proj_mk_eq_map_fst]⟩
  choose z hz z0 using ex
  let d (x : P) : K := χ (π (z x).snd) + u * l (z x).fst
  have val (x) {z' : DualNumber P} (h : Ideal.Quotient.mk _ z' = w x) (h0 : π z'.fst = 0) : d x = χ (π z'.snd) + u * l z'.fst := by
    obtain ⟨a, b⟩ := (ext_eq ..).1 ((hz x).trans h.symm)
    have q := hl.add _ a _ h0
    rw [sub_add_cancel] at q
    rw [map_sub, map_sub] at b
    simp only [d, q]
    linear_combination b
  refine ⟨d, ⟨fun x y => ?_, fun x y => ?_⟩, fun a => ?_, fun x hx => ?_⟩
  · rw [val (x + y) (z' := z x + z y) (by simp [hz, w]; ring) (by simp [z0])]
    simp [d, hl.add _ (z0 x) _ (z0 y)]; ring
  · obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (s (π y))
    have t0 : π t.fst = π y := by rw [← proj_mk_eq_map_fst π χ hl u, ht, hs]
    rw [val (x * y) (z' := TrivSqZeroExt.inl x * z y + t * z x) (by simp [hz, ht, w]; ring) (by simp [z0])]
    have a : x * (z y).fst ∈ RingHom.ker π := by simp [z0]
    have b : t.fst * (z x).fst ∈ RingHom.ker π := by simp [z0]
    simp [d, z0, t0, hl.add _ a _ b, hl.mul _ _ (z0 x), hl.mul _ _ (z0 y)]; ring
  · rw [val (c a) (z' := 0) (by simp [w, hc]) (by simp)]
    simp [l0]
  · rw [val x (z' := TrivSqZeroExt.inl x) (by simp [w, hx]) (by simpa using hx)]
    simp

end dual

section blocks
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}


theorem exists_off : ∃ v : WildPrime D.K, v ∉ DistinguishedWildPrimes D := by
  obtain ⟨g, hg⟩ := D.sgn_onto (fun _ => -1)
  refine ⟨⟨D.K.prime (D.B.place g), ?_⟩, fun m => ?_⟩
  · simp [Wild, ← D.K.mover_smul, D.B.place_mem]
  · have m : (D.K.prime (D.B.place g)).place ∈ D.V := m
    rw [← D.K.mover_smul, (D.isStable_V.mono D.K_le_F).smul_mem_iff (D.K.mover_mem _)] at m
    rw [D.place_mem_V, hg] at m
    simpa using congrFun m 0

theorem sh_zero {N : ℕ} (i : Fin (N + 1)) : sh (n := N) 0 i = i := Fin.ext (by simp [sh])

theorem toMat_tri {R : Type} [CommRing R] {N : ℕ} (t : Fin N → R) {y : Mat N R} (h : y ∈ Gal.tri N R true) : toMat t y = y := by
  ext i k
  by_cases o : Out true i k
  · rw [h i k o]; simp [toMat, h i k o]
  · simp only [toMat, Matrix.of_apply]
    rw [wt_of_le t (by simpa [Out, not_lt] using o)]; simp

theorem toMat_ones {R : Type} [CommRing R] {N : ℕ} (y : Mat N R) : toMat (fun _ => 1) y = y := by ext i k; simp [toMat, wt]

theorem block_c {R : Type} [CommRing R] (P : Loc D.K (2 * D.b) R) (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (h : (P.c v.1 g).y ∈ Gal.tri _ R (up v.1.1)) :
    (P.block D 0).c v g = (P.c v.1 g).y := by
  have e : (P.c v.1 g).y.submatrix (sh 0) (sh 0) = (P.c v.1 g).y := by ext; simp [sh_zero]
  simp only [Loc.block, e]
  split_ifs with u
  · exact toMat_tri _ (u ▸ h)
  · rw [toMat_tri, Matrix.transpose_transpose]
    intro i k o
    exact h k i (by simpa [Out, u] using o)

theorem block_δ {R : Type} [CommRing R] (P : Loc D.K (2 * D.b) R) (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i) : (P.block D 0).δ v g i = P.δ v.1 g i := by
  simp [Loc.block, sh_zero]

theorem block_entry {R : Type} [CommRing R] (P : Loc D.K (2 * D.b) R) (v : DistinguishedWildPrimes D) (g : Dec v.1.1) {i k : Fin (2 * D.b + 1)} (o : ¬ Out (up v.1.1) i k) :
    (P.block D 0).c v g i k = (P.c v.1 g).y i k := by
  simp only [Loc.block]
  split_ifs with u
  · simp [toMat, sh_zero, wt_of_le _ (show i ≤ k by simpa [Out, u] using o)]
  · simp [toMat, sh_zero, wt_of_le _ (show k ≤ i by simpa [Out, u] using o)]

theorem map_block {R R' Φ : Type} [CommRing R] [CommRing R'] [FunLike Φ R R'] [RingHomClass Φ R R'] (f : Φ) (P : Loc D.K (2 * D.b) R) :
    (P.map f).block D 0 = (P.block D 0).map f := by
  ext <;> simp [Loc.block] <;> split_ifs <;> simp [toMat, wt, map_prod, apply_ite f, blockParameter₂, sh_zero]

variable (O D) in
def bL : 𝔹 O D →ₐ[O] 𝕃 O D.K (2 * D.b) := ((uL O D.K (2 * D.b)).block D 0).hom O

theorem map_mem_maximalIdeal_of_isLocalHom {A B F : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) [IsLocalHom f] {a : A} (h : a ∈ maximalIdeal A) : f a ∈ maximalIdeal B := fun u => h (u.of_map f a)
theorem univLocal_coord_mem_maximalIdeal_two_mul (a) : (uL O D.K (2 * D.b)).co a ∈ maximalIdeal _ := by
  rw [uL, Rep.loc_co_of]; exact Ser.X_mem a

theorem block_coord_mem_maximalIdeal : ∀ a, ((uL O D.K (2 * D.b)).block D 0).co a ∈ maximalIdeal _ := Rep.block_mem D (univLocal_coord_mem_maximalIdeal_two_mul (O := O) (D := D)) (by omega)

theorem univBlock_map_eq_univLocal_block : (uB O D).map (bL O D) = (uL O D.K (2 * D.b)).block D 0 := Blk.map_hom block_coord_mem_maximalIdeal

instance : IsLocalHom (bL O D) := (Ser.isLocalHom_iff _).2 fun a => by
  rw [bL, Blk.hom, Ser.ev_X block_coord_mem_maximalIdeal]; exact block_coord_mem_maximalIdeal a

theorem toLoc_comp_eq_blockMap : (toLoc O D.K (2 * D.b)).comp (bL O D) = blockMap O D (2 * D.b) 0 := by
  refine Ser.hom_ext _ _ fun a => ?_
  have h : ((uB O D).map (bL O D)).map (toLoc O D.K (2 * D.b)) = (uB O D).map (blockMap O D (2 * D.b) 0) := by
    rw [univBlock_map_eq_univLocal_block, ← map_block, map_toLoc, map_blockMap (by omega)]
  have := congrArg (fun P => Blk.co P a) h
  simpa [uB, Rep.blk_co_map, Rep.blk_co_of] using this

variable {B : Type} [CommRing B] [Algebra O B] [IsCNL B]

theorem good_of (f : 𝔹 O D →ₐ[O] B) [IsLocalHom f] (l : ordinaryBlockIdeal O D ≤ RingHom.ker f)
    {δ' : ∀ v : WildPrime D.K, Dec v.1 → Fin (2 * D.b + 1) → B} {y' : ∀ v : WildPrime D.K, Dec v.1 → Mat (2 * D.b) B}
    (eδ : ∀ (v : DistinguishedWildPrimes D) g i, δ' v.1 g i = f ((uB O D).δ v g i)) (ey : ∀ (v : DistinguishedWildPrimes D) g, y' v.1 g = ((uB O D).c v g).map f) :
    Good {v : WildPrime D.K | v ∈ DistinguishedWildPrimes D} δ' y' := by
  have B0 : IsBlk O ((uB O D).map f) := (blks_le_ker_iff_isBlk f).1 (le_sup_left.trans l)
  have tri (v : DistinguishedWildPrimes D) g : ((uB O D).c v g).map f ∈ Gal.tri (2 * D.b) B (up v.1.1) := fun i k o =>
    l (Ideal.mem_sup_right (Ideal.subset_span (.inr ⟨v, g, i, k, .inl ⟨o, rfl⟩⟩)))
  have diag (v : DistinguishedWildPrimes D) g i : f (((uB O D).c v g) i i) = f ((uB O D).δ v g i) := sub_eq_zero.1 ((map_sub ..).symm.trans
    (l (Ideal.mem_sup_right (Ideal.subset_span (.inr ⟨v, g, i, i, .inr rfl⟩)))))
  refine ⟨fun v m i => ?_, fun v m g => ey ⟨v, m⟩ g ▸ tri ⟨v, m⟩ g, fun v m g i => ?_, fun v m => ?_, fun v m g h => ?_, fun v m i k => ?_⟩
  · simp only [eδ ⟨v, m⟩]; exact B0.chr ⟨v, m⟩ i
  · rw [ey ⟨v, m⟩, eδ ⟨v, m⟩]; exact diag ⟨v, m⟩ g i
  · have q := B0.mul ⟨v, m⟩ 1 1
    rw [mul_one] at q
    rw [ey ⟨v, m⟩]
    have d1 (i) : f ((uB O D).δ ⟨v, m⟩ 1 i) = 1 := by
      have sq := (B0.chr ⟨v, m⟩ i).mul 1 1
      rw [mul_one] at sq
      refine ((IsUnit.map f ?_).mul_eq_left).1 sq.symm
      rw [show (uB O D).δ ⟨v, m⟩ 1 i = 1 - -Ser.X O (BlockCoordinate.δ ⟨v, m⟩ 1 i) by simp [uB, Blk.of]]
      exact isUnit_one_sub_self_of_mem_nonunits _ ((mem_maximalIdeal _).1 (neg_mem (Ser.X_mem _)))
    have u : IsUnit (((uB O D).c ⟨v, m⟩ 1).map f) := (Matrix.isUnit_iff_isUnit_det _).2 (by
      rw [← toMat_ones ((((uB O D).c ⟨v, m⟩ 1).map f)), FlaggedLoci.det_tri _ (tri ⟨v, m⟩ 1)]; simp [diag, d1])
    exact u.mul_eq_left.1 q.symm
  · simp only [ey ⟨v, m⟩]; exact B0.mul ⟨v, m⟩ g h
  · simp only [ey ⟨v, m⟩]; exact B0.cont ⟨v, m⟩ i k

end blocks
end ArtinAllFieldsProofs.LocalDataOverBlocks
