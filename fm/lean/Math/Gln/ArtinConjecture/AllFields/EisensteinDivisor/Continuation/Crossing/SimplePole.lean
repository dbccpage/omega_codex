import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Crossing.TripleProduct
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Crossing.Units
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Crossing.Derivatives
import Gln.ArtinConjecture.AllFields.GaloisPoints.SingleCollision.TripleProductPoles
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)} {A B R R' : Type} [CommRing A] [IsCNL A] [CommRing B] [IsCNL B] [CommRing R] [CommRing R']

theorem above_charpoly {P : GPt F n R} {x : Pt O (S.Tor (n + 1)) R} (a : P.Above x) {v g} (hv : v ∈ S.primes) (w : ¬ Wild v) (hg : g ∈ Dec v) :
    (P.mat g).charpoly = ∏ i, (.X - .C (x.chr (S.emb i (S.loc v.place g))).1) := by
  obtain ⟨k, u, H⟩ := a.tame v hv w
  simp only [← (H g hg).2, ← charpoly_tri (t := P.t) (H g hg).1]
  simp only [unipotentConj, groupMul_y_eq_algebraMul]
  rw [toMat_orderMul, charpoly_mul_comm, ← toMat_orderMul, ← orderMul_assoc, show triangularAlgebraMul P.t k (uinv P.t k) = 1 from congrArg El.y (u.uinv (t := P.t)).2.2]
  simp [GPt.mat]

def block (y : Mat (m + 1) R) : Mat m R := InitialPoints₂.top y - y (.last _) (.last _) • 1

theorem toMat_block (t) (y : Mat (m + 1) R) : toMat t (block y) = toMat t (InitialPoints₂.top y) - y (.last _) (.last _) • 1 := by
  show toMatLin _ (_ - _) = _
  rw [map_sub, map_smul]; exact congrArg (_ - _ • ·) (toMat_one _)

theorem exists_notMem [IsLocalRing R] (hp : (p : R) = 0) {c : R →+* R'} (inj : Function.Injective c) {Q : GPt F (m + 1) A} (h : IsLocPt b S Q)
    (z : Q.t (.last m) = 0) (hS : S.IsDeep) {v : S.primes} (deep : Deep v.1) (hU : S.HasSplitArtinAndInjectiveUnits) (l1 : HomsTrivialOffAreMultiples S {v.1}) {f : A →+* R} {P} (eP : P = Q.map f)
    (t : ∀ l, ¬ IsUnit (P.t l)) (sep : ∀ w : S.primes, w ≠ v → Deep w.1 → P.Sep w) (un : ∀ w ∈ S.primes, Deep w → IsUnit ((P.map c).quot (frob w) - 1).det)
    {X i} (eX : X = (P.x (frob v.1)).y) (hX : ∀ a, residue R (block X a a) = 0 ↔ a = i) (hβ : Links (residue R) (block X) (X ·.castSucc (.last _)))
    (hγ : Links (residue R) (block X)ᵀ (X (.last _) ·.castSucc)) {d : S.U₀ → R} {a : S.U₀} (one : S.proj v a = 1)
    (cr : ∀ a' : S.U₀, c (d a) * (P.map c).lastTriple S a' = c (d a') * (P.map c).lastTriple S a) (dvd : d a ∣ (toMat (Fin.init P.t) (block X)).det)
    {y : Ideal R} [pr : y.IsPrime] (ty : ∀ l, Fin.init P.t l ∉ y) : ∃ a, d a ∉ y := by
  by_contra! H
  let _ := (c.comp f).toAlgebra
  obtain ⟨M, -, r, a1, a2, a3⟩ := exists_arrows h z hS (Q := P.map c) (by rw [eP]; rfl) un
  obtain ⟨T, eT, loc⟩ := Mx.triple_hom r a1 a2 a3
  simp only [GPt.lastTriple, eT] at cr
  have inv (g) : P.χ (.last _) g⁻¹ * P.χ (.last _) g = 1 := eP ▸ χ_inv h z f g
  have reg {a} (one : S.proj v a = 1) : (T a).toAdd ∈ c.range := by
    rw [← Mx.prod_locRep a, map_prod, toAdd_prod]
    refine sum_mem fun w _ => ?_
    obtain rfl | ne := eq_or_ne w v
    · rw [S.loc_place, Mx.cl_locRep, one, map_one, map_one]; exact zero_mem c.range
    exact ⟨_, ((loc _ w.2 _ (Mx.locRep_mem ..)).trans (ϑ_map P c (fun n => isUnit_quot t (inv _) (sep w ne (InitialPoints₂.deep_of_mem hS w.2 n))) _)).symm⟩
  let N := ((y.toAddSubgroup.map c.toAddMonoidHom).comap (.mulLeft (c (d a)))).toSubgroup.comap T
  have mem {x} : x ∈ N ↔ ∃ r ∈ y, c r = c (d a) * (T x).toAdd := .rfl
  obtain ⟨r, ry, er⟩ := (mem (x := S.incl v.1 (cl _ _ (frob v.1)))).1 <| frob_mem_of_units deep hU l1 (N.comap (S.incl v.1).toMonoidHom)
    (fun x => mem.2 ⟨0, y.zero_mem, by simp [show (p : R') = 0 by rw [← map_natCast c, hp, map_zero]]⟩) fun x m => by
      obtain ⟨r, e⟩ := reg (a := S.incl v.1 (S.proj v x) / x) (by simp)
      have := N.mul_mem (mem.2 ⟨d a * r, y.mul_mem_right _ (H a), (map_mul ..).trans (congrArg _ e)⟩) (mem.2 ⟨d ⟨x, m⟩ * (reg one).choose,
        y.mul_mem_right _ (H _), .trans (by rw [map_mul, (reg one).choose_spec]) (cr ⟨x, m⟩).symm⟩)
      rwa [div_mul_cancel] at this
  set s := (P.map c).colSplit v
  have iv := congrArg c (inv (frob v.1))
  rw [map_mul, map_one] at iv
  have hs : ((P.map c).quot (frob v.1) - 1) *ᵥ s = (P.map c).col (frob v.1) := by
    simp only [s, GPt.colSplit, if_neg deep.not_wild, mulVec_mulVec, mul_nonsing_inv _ (un v v.2 deep), one_mulVec]
  obtain ⟨Δ, u, w, dΔ, hu, e⟩ := pole (t := Fin.init P.t) (funext fun _ => (residue_eq_zero_iff _).2 (t _)) hX hβ hγ c (s := s) <| by
    have : toMat (Fin.init P.t) (block X) = P.χ (.last _) (frob v.1) • (P.quot (frob v.1) - 1) := by
      rw [toMat_block, smul_sub, GPt.quot, smul_smul, mul_comm, inv, one_smul, eX]; rfl
    rw [this, Matrix.map_smul' _ _ _ c.map_mul, smul_mulVec, ← RingHom.mapMatrix_apply, ← quot_map, hs, col_map]
    ext k
    simp only [Pi.smul_apply, Function.comp, GPt.col, GPt.entry, smul_eq_mul, map_mul, ← eX]
    linear_combination c (X k.castSucc (.last _)) * iv
  obtain ⟨k, rfl⟩ := dvd.trans dΔ
  have th : (T (S.loc v.1.place (frob v.1))).toAdd = c (P.corner (frob v.1)) -
      c (P.χ (.last _) (frob v.1)⁻¹) * ∑ a, c (wt (Fin.init P.t) (.last m) a * X (.last _) a.castSucc) * s a := by
    rw [loc _ v.2 _ (frob_mem _), thetaAt, up_deep deep, row_map]
    simp [GPt.corner, dotProduct, GPt.row, GPt.lastRow, Finset.mul_sum, mul_assoc, eX, s]
  rw [← S.loc_place, th] at er
  have : wt (Fin.init P.t) (.last m) i * u = d a * (k * (P.χ (.last _) (frob v.1) * P.corner (frob v.1) - w)) - r * (k * P.χ (.last _) (frob v.1)) := inj <| by
    generalize ∑ a, c (wt (Fin.init P.t) (.last m) a * X (.last _) a.castSucc) * s a = x at e er
    rw [← e]; simp only [map_mul, map_sub, er]
    linear_combination -(c (d a) * c k * x) * iv
  obtain ⟨l, -, m⟩ := Ideal.IsPrime.prod_mem_iff.1 <| show wt _ _ i ∈ y from (y.mul_unit_mem_iff_mem hu).1 <|
    this ▸ sub_mem (y.mul_mem_right _ (H a)) (y.mul_mem_right _ ry)
  split_ifs at m
  exacts [ty l m, pr.one_notMem m]

theorem family_iff {M : Type} [CommGroup M] (δ : S.Tor (n + 1) →* M) {a : S.H} (l : Fin n) (det : δ (fun _ => a) = 1)
    (h : ∀ k ≠ l, (δ fun i => if k.succ ≤ i then a else 1) = 1) (I : Fin (n + 1) → Prop) [DecidablePred I] (ne : ¬ (I l.castSucc ↔ I l.succ)) :
    (δ fun i => if I i then a else 1) = 1 ↔ (δ fun i => if l.succ ≤ i then a else 1) = 1 := by
  let T (k : ℕ) := δ fun i => if k ≤ i then a else 1
  have one (k : ℕ) (ne : k ≠ l + 1) : T k = 1 := by
    obtain _ | k := k; · simpa [T] using det
    by_cases lt : k < n; · exact h ⟨k, lt⟩ fun e => ne (e ▸ rfl)
    exact (congrArg δ (funext fun i => if_neg (by omega))).trans δ.map_one
  have : (δ fun i => if I i then a else 1) = ∏ i, if I i then T i / T (i + 1) else 1 := by
    rw [← Finset.univ_prod_mulSingle fun i => if I i then a else 1, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs; swap; simp
    rw [← map_div]; congr 1; funext k
    simp only [Pi.mulSingle_apply, Pi.div_apply]; split_ifs <;> first | omega | simp
  rw [this, Fintype.prod_eq_mul l.castSucc l.succ l.castSucc_lt_succ.ne fun i h => by
    rw [one _ (Fin.val_ne_of_ne h.2), one _ (by simpa using Fin.val_ne_of_ne h.1)]; simp]
  show _ ↔ T (l + 1) = 1
  by_cases a : I l.castSucc <;> by_cases c : I l.succ <;> simp [a, c, one l (by omega), one (l + 1 + 1) (by omega)] at ne ⊢

theorem div_le {ι : Type} [Fintype ι] {τ : ι → R} (co : IsCoord τ) {s : Set ι} {l} (hl : l ∉ s) {y} (d : ContinuationLifting.Div (.span (τ '' s)) y) {q} (m : q ∈ y)
    (h : ∀ (C : Type) [CommRing C] (g : R →+* C), (∀ i ≠ l, g (τ i) = 0) → (g q = 0 ↔ g (τ l) = 0)) : y ≤ ideal τ := by
  classical
  have iff (C : Type) [CommRing C] (g : R →+* C) : (∀ i, g (τ i) = 0) ↔ ∀ i, g (Function.update τ l q i) = 0 := by
    rw [Function.forall_update_iff τ fun _ x => g x = 0, ← and_forall_ne l]; exact and_congr_left fun z => (h C g z).symm
  have co' := FlagBlowupChart.coord_congr co rfl iff
  have prime (s : Set ι) : (Ideal.span (Function.update τ l q '' s)).IsPrime := by
    rw [Set.image_eq_range]; exact ConeAux.coord_prime (co'.comp Subtype.val_injective)
  rw [show τ '' s = Function.update τ l q '' s from Set.image_congr fun i m => (Function.update_of_ne (ne_of_mem_of_not_mem m hl) ..).symm] at d
  have := prime s
  have le : Ideal.span (Function.update τ l q '' insert l s) ≤ y := by simpa [Ideal.span_le, Set.insert_subset_iff, m] using d.le
  refine ((d.minimal (fun n => ?_) m).2 ⟨prime _, by rw [Set.image_insert_eq, Ideal.span_insert, Function.update_self, sup_comm]⟩ le).trans <| Ideal.span_le.2 ?_
  · obtain ⟨c, hc, e⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 n
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at e
    simp only [smul_eq_mul] at e
    exact co'.2.2 (Pi.single l 1 - ⇑c) (by simp [sub_mul, e, Pi.single_apply]) l (by simp [(Finsupp.mem_supported' _ _).1 hc l hl])
  rintro _ ⟨i, -, rfl⟩
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((iff _ (Ideal.Quotient.mk (ideal τ))).1 (fun i => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)) i)

theorem tripleAt_ne {y z : Point R} (e : y.ker = z.ker) {P : GPt F n R} {l a} (h : (P.map z.f).tripleAt S l a ≠ 0) : (P.map y.f).tripleAt S l a ≠ 0 := by
  have map {K L : Type} [Field K] [Field L] (f : K →+* L) (P : GPt F n K) : (P.map f).tripleAt S l a = f (P.tripleAt S l a) := by
    simp [GPt.tripleAt, apply_ite f, map_minor, GPt.entry, GPt.ratio]
  have key (y : Point R) (e : y.ker = z.ker) : (P.map y.f).tripleAt S l a ≠ 0 ↔ (P.map (algebraMap R z.ker.ResidueField)).tripleAt S l a ≠ 0 := by
    obtain ⟨g, hg⟩ : ∃ g : z.ker.ResidueField →+* y.k, ∀ x, g (algebraMap R _ x) = y.f x :=
      ⟨_, Ideal.ResidueField.lift_algebraMap z.ker y.f e.ge fun x n => isUnit_iff_ne_zero.2 fun m => n (e.le m)⟩
    rw [← map_ne_zero g, ← map]
    conv_lhs => rw [show y.f = g.comp (algebraMap _ _) from RingHom.ext fun _ => (hg _).symm]
    rfl
  exact (key y e).2 ((key z rfl).1 h)

theorem rat_eq [Nontrivial R] (hS : S.IsDeep) (hU : S.HasSplitArtinAndInjectiveUnits) {φ : Y n b S →+* A} (h : IsLocPt b S ((upt n b S).map φ)) {ι : O →+* A} {f : A →+* R} {x}
    (hx : ((upt n b S).map φ).ToTorus b S ι f x) (ho : ∀ w ∈ S.primes, Deep w → ∀ i, CollisionDescent.rt x w i = f (((upt n b S).map φ).χ i (frob w)))
    (z : ∀ a ∈ I0 n b S, f.comp φ a = 0) (t : ∀ l, f (((upt n b S).map φ).t l) = 0) (i l) :
    Sheet.rat x i l = (Ideal.Quotient.lift _ _ z).comp (Y0.ratio b S i l) := by
  have ch (i g) : (x.chr (S.glob i (S.toCl g))).1 = _ := CollisionDescent.chr_sum h hS t hx ho i (hU.artin_section (S.toCl g))
  obtain ⟨B, _, _, g, k, y, inj, _, _, rfl, rfl⟩ := exists_factor h hx
  have hp : (p : B) ∈ maximalIdeal B := (h.map k).2
  let u := (Ideal.Quotient.lift (I0 n b S) (k.comp φ) fun a m => inj ((z a m).trans g.map_zero.symm)).comp (Y0.ratio b S i l)
  have eu (t) : u (Iwasawa.of _ (S.toCl t)) = k (φ ((upt n b S).χ i t)) * k (φ ((upt n b S).χ l t⁻¹)) := by
    rw [RingHom.comp_apply, (Gap.ratio_spec b S i l).2]; exact (k.comp φ).map_mul ..
  have sm : Pt.Small p (Pt.chr u) := ⟨_, inferInstance, hp, (toCl_surjective _ _).forall.2 fun t => by
    rw [Pt.coe_chr, eu, ← one_mul (1 : B)]; exact Ideal.mul_sub_mul_mem _ (χ_sub_one (h.map k) i t) (χ_sub_one (h.map k) l _)⟩
  have := sm.pComplete
  have : Sheet.rat y i l = u := by
    refine (Pt.ofChr_eq _ sm (DFunLike.congr_fun ((padicIntHom_unique ((Sheet.rat y i l).comp (algebraMap _ _))).trans (padicIntHom_unique _).symm))
      ((toCl_surjective _ _).forall.2 fun t => inj ?_)).trans (Pt.ofChr_chr u sm)
    rw [← Pt.coe_chr, Sheet.rat, Pt.character_padicIntPoint, Pt.chr_pull, Pt.coe_chr u, eu, show (S.glob i / S.glob l) (S.toCl t) = S.glob i (S.toCl t) * S.glob l (S.toCl t⁻¹) by
      simp only [map_inv, div_eq_mul_inv]; rfl, map_mul, Units.val_mul, map_mul, map_mul]
    exact congrArg₂ _ (ch i t) (ch l _)
  refine RingHom.ext fun μ => (congrArg g (DFunLike.congr_fun this μ)).trans ?_
  obtain ⟨r, e⟩ := Ideal.Quotient.mk_surjective (Y0.ratio b S i l μ)
  rw [RingHom.comp_apply, RingHom.comp_apply, ← e]; rfl

end ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
