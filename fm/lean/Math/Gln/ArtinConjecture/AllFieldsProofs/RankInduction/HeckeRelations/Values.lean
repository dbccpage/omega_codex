import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Pseudocharacters
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.HeckeRelations.PowerSum

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.PowerSumCharpoly
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Polynomial

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ}

theorem map_universalSolution_algHom {B : Type} [CommRing B] [Algebra O B] (φ : 𝒰 O F n →ₐ[O] B) :
    (uS O F n).map φ = Sol.of fun a => φ (Ser.X O a) := by rw [uS, Rep.sol_map_of]

theorem poly_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (a : Fin (n + 1) → R) :
    (poly a).map φ = poly (φ ∘ a) := by
  simp [poly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]

theorem Q_monic {R : Type} [CommRing R] (P : Dat F n R) (v : TamePrime F) : (P.Q v).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

theorem tr_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (P : Dat F n R) (μ : Mark F) :
    φ (μ.tr P) = μ.tr (P.map φ) := by
  cases μ with
  | tame v a b =>
    have hQ : (P.Q v).map φ = (P.map φ).Q v := by
      simp [Dat.Q, Dat.map, poly_map, Polynomial.map_add, Polynomial.map_pow]
    simp only [Mark.tr, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← coeff_map, map_modByMonic φ (Q_monic P v), hQ]
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, poly_map, Dat.map]
  | wild v g => simp [Mark.tr, Dat.map, Par.map]

theorem T_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (P : Dat F n R) (S : F.Lev) (g : F.G) :
    φ (P.T S g) = (P.map φ).T S g := by
  unfold Dat.T
  split_ifs
  · exact tr_map φ P _
  · exact map_zero φ

theorem trace_toMat {R : Type} [CommRing R] {m : ℕ} (t : Fin m → R) (y : Mat m R) :
    (toMat t y).trace = ∑ i, y i i := by simp [Matrix.trace, toMat_apply]

theorem map_trace_mat {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (P : Sol F n R) (g : F.G) :
    φ (P.mat g).trace = ((P.map φ).mat g).trace := by
  simp [Sol.mat, trace_toMat, map_sum, Sol.map, Loc.map, El.map]

theorem dat_Q {R : Type} [CommRing R] (P : Sol F n R) (v : TamePrime F) : P.dat.Q v = (P.mat (frob v.1) - 1).charpoly := by
  nontriviality R
  set χ := (P.mat (frob v.1) - 1).charpoly
  have hd : χ.natDegree = n + 1 := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  conv_rhs => rw [(show χ.Monic from Matrix.charpoly_monic _).as_sum, hd, ← Fin.sum_univ_eq_sum_range (fun i => C (χ.coeff i) * X ^ i)]
  simp [Dat.Q, poly, Sol.dat, χ]

section Point
variable {B : Type} [CommRing B] {P : Sol F n B} {S : F.Lev}

theorem mat_mul (hP : IsSol S P) (g h : F.G) : P.mat (g * h) = P.mat g * P.mat h := by
  simp [Sol.mat, hP.rep.mul, toMat_orderMul]

theorem mat_one (hP : IsSol S P) : P.mat 1 = 1 := by simp [Sol.mat, hP.rep.one]

def matHom (hP : IsSol S P) : F.G →* Mat n B where
  toFun := P.mat
  map_one' := mat_one hP
  map_mul' := mat_mul hP

theorem mat_pow (hP : IsSol S P) (g : F.G) (k : ℕ) : P.mat (g ^ k) = P.mat g ^ k := map_pow (matHom hP) g k

theorem tame_trace (hP : IsSol S P) (v : TamePrime F) (a b : ℕ) :
    (Mark.tame v a b).tr P.dat = (P.mat (Mark.tame v a b).el).trace := by
  set A := P.mat (frob v.1) - 1 with hA
  have h1 : aeval A (1 + X : B[X]) = P.mat (frob v.1) := by simp [hA]
  have h2 : aeval A (1 + poly (P.η v)) = P.mat (tau v.1) := by
    have hA' : Ot.mat P.t (Ot.of P.t ((P.x (frob v.1)).y - 1)) = A := by
      simp [hA, map_sub, Sol.mat]
    rw [Sol.mat, hP.chart v, ← Ot.mat_of, orderPolyShift]
    simp only [map_add, map_sum, map_smul, map_pow, Ot.of_one, map_one, Ot.of_opow, hA']
    simp [poly, map_sum, Algebra.smul_def]
  simp only [Mark.tr, dat_Q, ← hA, mul_assoc]
  rw [sum_coeff_charpoly A, map_mul, map_pow, map_pow, h1]
  change (P.mat (frob v.1) ^ (a + 1) * aeval A (1 + poly (P.η v)) ^ b).trace = _
  rw [h2, Mark.el, mat_mul hP, mat_pow hP, mat_pow hP]

theorem det_frame (hP : IsSol S P) [IsLocalRing B] (m : ∀ a, P.co a ∈ maximalIdeal B) (v : WildPrime F) :
    IsUnit (toMat P.t (P.j v).y).det := by
  rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, RingHom.map_det]
  have : (residue B).mapMatrix (toMat P.t (P.j v).y) = 1 := by
    ext i k
    have h : residue B ((P.j v).y i k) = residue B ((1 : Mat n B) i k) := by
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
      exact m (.j v (.y i k))
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, toMat_apply, map_mul, h]
    rcases eq_or_ne i k with rfl | hik <;> simp [*]
  rw [this, Matrix.det_one]
  exact one_ne_zero

theorem trace_frame (hP : IsSol S P) [IsLocalRing B] (m : ∀ a, P.co a ∈ maximalIdeal B) (v : WildPrime F) (g : Dec v.1) :
    (P.mat g).trace = (toMat P.t (P.c v g).y).trace := by
  set J := toMat P.t (P.j v).y
  have hJ : IsUnit J.det := det_frame hP m v
  have e : P.mat g * J = J * toMat P.t (P.c v g).y := by
    simpa [Sol.mat, toMat_orderMul, J] using congrArg (fun z : El n B => toMat P.t z.y) (hP.frame v g)
  calc (P.mat g).trace = (P.mat g * J * J⁻¹).trace := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJ, mul_one]
    _ = (J⁻¹ * (J * toMat P.t (P.c v g).y)).trace := by rw [Matrix.trace_mul_comm, e]
    _ = _ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hJ, one_mul]

theorem trace_is (hP : IsSol S P) [IsCNL B] (hp : (p : B) ∈ maximalIdeal B) (m : ∀ a, P.co a ∈ maximalIdeal B)
    {μ : Mark F} {g : F.G} (h : μ.IsConjugateAtLevel S g) : (P.mat μ.el).trace = (P.mat g).trace := by
  obtain ⟨x, hx⟩ := h
  have hk : P.mat (g⁻¹ * (x * μ.el * x⁻¹)) = 1 := by
    rw [Sol.mat, hP.pKer hp m hx]; simp
  have : P.mat (x * μ.el * x⁻¹) = P.mat g := by
    rw [← mul_inv_cancel_left g (x * μ.el * x⁻¹), mat_mul hP, hk, mul_one]
  rw [← this, mat_mul hP, Matrix.trace_mul_comm, mat_mul hP, ← Matrix.mul_assoc, ← mat_mul hP x⁻¹, inv_mul_cancel,
    mat_one hP, one_mul]

end Point

section Taut
variable {S : F.Lev}

theorem mem_sols {r : 𝒰 O F n}
    (H : ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] (φ : 𝒰 O F n →ₐ[O] B) [IsLocalHom φ],
      IsSol S ((uS O F n).map φ) → φ r = 0) : r ∈ sols O n S := by
  simp only [sols, Ser.cut, Ideal.mem_iInf]
  intro B _ _ _ φ _ hφ
  refine H B φ ?_
  rw [map_universalSolution_algHom]
  exact hφ

theorem point_mem {B : Type} [CommRing B] [Algebra O B] [IsCNL B] (φ : 𝒰 O F n →ₐ[O] B) [IsLocalHom φ] :
    (p : B) ∈ maximalIdeal B ∧ ∀ a, ((uS O F n).map φ).co a ∈ maximalIdeal B := by
  refine ⟨?_, fun a => ?_⟩
  · rw [mem_maximalIdeal, mem_nonunits_iff, ← map_natCast φ p]
    intro h
    have := (isUnit_of_map_unit φ _ h).map (Ser.const O)
    rw [map_natCast] at this
    exact (mem_maximalIdeal _).1 IsScal.p_mem this
  · rw [map_universalSolution_algHom, Rep.sol_co_of, mem_maximalIdeal, mem_nonunits_iff]
    intro h
    exact (mem_maximalIdeal _).1 (Ser.X_mem a) (isUnit_of_map_unit φ _ h)

theorem sub_mem_sols {r s : 𝒰 O F n}
    (H : ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] (φ : 𝒰 O F n →ₐ[O] B) [IsLocalHom φ],
      IsSol S ((uS O F n).map φ) → φ r = φ s) : r - s ∈ sols O n S :=
  mem_sols fun B _ _ _ φ _ h => by rw [map_sub, H B φ h, sub_self]

theorem data_tr {B : Type} [CommRing B] [Algebra O B] (φ : 𝒰 O F n →ₐ[O] B) (μ : Mark F) :
    φ (data O F n (μ.tr (uT O F n))) = μ.tr ((uS O F n).map φ).dat := by
  refine Eq.trans ?_ (congrArg (fun P : Dat F n B => μ.tr P) (Sol.dat_map (uS O F n) (φ : 𝒰 O F n →+* B))).symm
  rw [← map_data]
  exact (congrArg φ (tr_map (data O F n : 𝕋 O F n →+* 𝒰 O F n) _ μ)).trans
    (tr_map (φ : 𝒰 O F n →+* B) _ μ)

theorem data_δ (v : WildPrime F) (g : Dec v.1) (i : Fin (n + 1)) :
    data O F n ((uT O F n).δ v g i) = (uS O F n).δ v g i :=
  congrArg (fun P : Dat F n (𝒰 O F n) => P.δ v g i) map_data

theorem data_η (v : TamePrime F) (i : Fin (n + 1)) : data O F n ((uT O F n).η v i) = (uS O F n).η v i :=
  congrArg (fun P : Dat F n (𝒰 O F n) => P.η v i) map_data

theorem tame_sub (v : TamePrime F) (a b : ℕ) :
    data O F n ((Mark.tame v a b).tr (uT O F n)) - ((uS O F n).mat (Mark.tame v a b).el).trace ∈ sols O n S :=
  sub_mem_sols fun B _ _ _ φ _ h => by
    rw [data_tr, tame_trace h]; exact (map_trace_mat (φ : 𝒰 O F n →+* B) _ _).symm

theorem is_sub {μ : Mark F} {g : F.G} (h : μ.IsConjugateAtLevel S g) :
    ((uS O F n).mat μ.el).trace - ((uS O F n).mat g).trace ∈ sols O n S :=
  sub_mem_sols fun B _ _ _ φ _ hP => by
    obtain ⟨hp, m⟩ := point_mem φ
    exact (map_trace_mat (φ : 𝒰 O F n →+* B) _ _).trans
      ((trace_is hP hp m h).trans (map_trace_mat (φ : 𝒰 O F n →+* B) _ _).symm)

theorem frame_sub (v : WildPrime F) (g : Dec v.1) :
    ((uS O F n).mat g).trace - ∑ i, ((uS O F n).c v g).y i i ∈ sols O n S :=
  sub_mem_sols fun B _ _ _ φ _ hP => by
    refine (map_trace_mat (φ : 𝒰 O F n →+* B) _ _).trans ((trace_frame hP (point_mem φ).2 v g).trans ?_)
    rw [trace_toMat, map_sum]
    rfl

theorem T_sub {g : F.G} (h : ∃ v, (Mark.tame v 0 0).IsConjugateAtLevel S g) :
    data O F n ((uT O F n).T S g) - ((uS O F n).mat g).trace ∈ sols O n S := by
  unfold Dat.T
  rw [dif_pos h, ← sub_add_sub_cancel _ ((uS O F n).mat (Mark.tame h.choose 0 0).el).trace]
  exact add_mem (tame_sub _ _ _) (is_sub h.choose_spec)

theorem rel₀_sub : rel₀ O n S ≤ (sols O n S).comap (data O F n) := fun r hr => mem_sols fun B _ _ _ φ _ hP => by
  haveI : IsLocalHom (φ.comp (data O F n)) :=
    ⟨fun a ha => isUnit_of_map_unit (data O F n) a (isUnit_of_map_unit φ _ ha)⟩
  refine (rel₀_le_ker (S := S) (φ.comp (data O F n))).2 ⟨fun v i => ?_, fun v hv i => ?_⟩ hr
  · simp only [AlgHom.comp_apply, data_δ]
    exact hP.chr v i
  · rw [AlgHom.comp_apply, data_η]
    exact congrFun (hP.η_zero v hv) i

theorem rel₂_sub (hex : ∀ g : F.G, ∃ v, (Mark.tame v 0 0).IsConjugateAtLevel S g) :
    rel₂ O n S ≤ (sols O n S).comap (data O F n) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨g, rfl⟩
  refine mem_sols fun B _ _ _ φ _ hP => ?_
  let f : 𝕋 O F n →+* B := (φ.comp (data O F n) : 𝕋 O F n →ₐ[O] B)
  have hT : f ∘ (uT O F n).T S = fun x => (matHom hP x).trace := funext fun x => by
    have := (sols_le_ker (S := S) φ).2 hP (T_sub (hex x))
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
    exact this.trans (map_trace_mat (φ : 𝒰 O F n →+* B) _ _)
  show f (frobSum _ _ g) = 0
  rw [frobSum_map, hT, frobSum_trace (matHom hP) (by simp)]
  rfl

end Taut

section Block
variable {D : Setting p} {S : D.K.Lev} {b : ℕ}

theorem sols_le : sols O n S ≤ blockTriangularIdeal O D n b S := le_sup_left

theorem chr_sum (v : WildPrime D.K) (g : Dec v.1) (s : Finset (Fin (n + 1)))
    (hs : ∀ i ∈ s, (RankInduction₂.blk D b).wt v i = none) :
    ∑ i ∈ s, (((uS O D.K n).c v g).y i i - (uS O D.K n).δ v g i) ∈ blockTriangularIdeal O D n b S :=
  sum_mem fun i hi => le_sup_right (a := sols O n S) <| Ideal.subset_span <| BlockTri.chr v g i (hs i hi)

theorem mark_sub {μ : Mark D.K} (ok : μ.Ok D) :
    data O D.K n (μ.tr (uT O D.K n)) - ((uS O D.K n).mat μ.el).trace ∈ blockTriangularIdeal O D n b S := by
  cases μ with
  | tame v a c => exact sols_le (tame_sub v a c)
  | wild v g =>
    have h1 := chr_sum (O := O) (n := n) (S := S) (b := b) v g Finset.univ fun i _ => if_neg fun h => ok.1 h.1
    have h2 : ((uS O D.K n).mat g).trace - ∑ i, ((uS O D.K n).c v g).y i i ∈ blockTriangularIdeal O D n b S := sols_le (frame_sub v g)
    convert neg_mem (add_mem h1 h2) using 1
    simp only [Mark.tr, Mark.el, map_sum, data_δ, Finset.sum_sub_distrib]
    ring

theorem rel₁_sub : rel₁ O D n S ≤ (blockTriangularIdeal O D n b S).comap (data O D.K n) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨μ, ν, hμ, hν, hI, rfl⟩
  have h : ((uS O D.K n).mat μ.el).trace - ((uS O D.K n).mat ν.el).trace ∈ blockTriangularIdeal O D n b S := sols_le (is_sub hI)
  show data O D.K n _ ∈ blockTriangularIdeal O D n b S
  convert sub_mem (add_mem (mark_sub hμ) h) (mark_sub hν) using 1
  rw [map_sub]; ring

theorem rels_sub (hex : ∀ g : D.K.G, ∃ v, (Mark.tame v 0 0).IsConjugateAtLevel S g) :
    rels O D n S ≤ (blockTriangularIdeal O D n b S).comap (data O D.K n) :=
  sup_le (sup_le (rel₀_sub.trans (Ideal.comap_mono le_sup_left)) rel₁_sub)
    ((rel₂_sub hex).trans (Ideal.comap_mono le_sup_left))

theorem blk_f_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (P : Blk D R) (v : DistinguishedWildPrimes D) (g : Dec v.1.1) :
    φ (P.f v g) = (P.map φ).f v g := by
  simp [Blk.f, Blk.map, Matrix.trace, map_sum]

theorem f_sub (h : b + 2 * D.b ≤ n) (v : DistinguishedWildPrimes D) (g : Dec v.1.1)
    (hex : ∃ w, (Mark.tame w 0 0).IsConjugateAtLevel S (g : D.K.G)) :
    data O D.K n ((uT O D.K n).f S v g) - blockMap O D n b ((uB O D).f v g) ∈ blockTriangularIdeal O D n b S := by
  have hB : blockMap O D n b ((uB O D).f v g) =
      ∑ k : Fin D.N, (((uS O D.K n).c v g).y (sh b k) (sh b k) - (uS O D.K n).δ v g (sh b k)) := by
    refine (blk_f_map (blockMap O D n b : 𝔹 O D →+* 𝒰 O D.K n) _ v g).trans ?_
    refine (congrArg (fun P : Blk D (𝒰 O D.K n) => P.f v g) (map_blockMap h)).trans ?_
    rw [Finset.sum_sub_distrib]
    simp only [Blk.f, Loc.block]
    congr 1
    split_ifs <;> simp [Matrix.trace, toMat_apply]
  have hv (k : Fin D.N) : (sh b k : Fin (n + 1)).1 = b + k.1 := by
    have := k.2
    have : D.N = 2 * D.b + 1 := rfl
    simp only [sh, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have inj : Function.Injective fun k : Fin D.N => (sh b k : Fin (n + 1)) := fun k k' e => Fin.ext (by
    have := congrArg Fin.val e; rw [hv, hv] at this; omega)
  classical
  set s : Finset (Fin (n + 1)) := Finset.univ.image fun k : Fin D.N => sh b k
  have hs : ∀ i ∈ sᶜ, (RankInduction₂.blk D b).wt v.1 i = none := fun i hi => if_neg fun ⟨_, h1, h2⟩ =>
    Finset.mem_compl.1 hi (Finset.mem_image.2 ⟨⟨i - b, by omega⟩, Finset.mem_univ _, Fin.ext (by rw [hv]; dsimp only; omega)⟩)
  have h0 : data O D.K n ((uT O D.K n).T S g) - ∑ i, ((uS O D.K n).c v g).y i i ∈ blockTriangularIdeal O D n b S := by
    rw [← sub_add_sub_cancel _ ((uS O D.K n).mat g).trace]
    exact sols_le (add_mem (T_sub hex) (frame_sub v.1 g))
  convert add_mem h0 (chr_sum v.1 g sᶜ hs) using 1
  have e := Finset.sum_compl_add_sum s fun i => ((uS O D.K n).c v g).y i i - (uS O D.K n).δ v g i
  rw [show ∑ i ∈ s, (((uS O D.K n).c v g).y i i - (uS O D.K n).δ v g i) = _ from Finset.sum_image inj.injOn,
    ← hB, Finset.sum_sub_distrib (s := Finset.univ)] at e
  rw [Dat.f, map_sub, map_sum]
  simp only [data_δ]
  linear_combination -e

theorem btri_le_cond_all (𝔠 : Cond D.K) : blockTriangularIdeal O D n b S ≤ 𝔠.all O n S := by
  refine sup_le le_sup_left (Ideal.span_le.2 fun r hr => le_sup_right (a := sols O n S) (Ideal.subset_span ?_))
  cases hr with
  | tri v g i k ho _ => exact Cond.Eqn.tri v g i k ho
  | chr v g i _ => exact Cond.Eqn.chr v g i
  | tors v g j ht _ => exact Cond.Eqn.tors v g j ht

end Block

end ArtinAllFieldsProofs.PowerSumCharpoly
