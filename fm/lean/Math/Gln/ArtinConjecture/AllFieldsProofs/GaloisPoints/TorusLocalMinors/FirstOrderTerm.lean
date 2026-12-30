import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TorusLocalMinors.LeadingTerm
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TorusLocalMinors.Blocks
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.YTorus2
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}

theorem wild_of_up {v : F.Prime} (h : up v = true) : Wild v := by
  have : v.place ∈ E.P := by simpa [up] using h
  obtain ⟨g, -, e⟩ := this
  show v.place ∈ pPlaces p
  rw [← e]
  exact Place.smul_mem_pPlaces.2 E.v_mem

theorem col_eq {R : Type} [CommRing R] (P : GPt F (n + 1) R) (g : F.G) :
    P.col g = P.χ (Fin.last _) g⁻¹ • lastColumnBlock (P.x g).y :=
  funext fun _ => mul_comm _ _

theorem lastRow_eq {R : Type} [CommRing R] (P : GPt F (n + 1) R) (y : Mat (n + 1) R) : P.lastRow y = lastRowBlock P.t y := rfl

theorem row_eq {R : Type} [CommRing R] (P : GPt F (n + 1) R) (g : F.G) :
    P.row g = P.χ (Fin.last _) g • lastRowBlock P.t (P.x g⁻¹).y := rfl

theorem quot_eq {R : Type} [CommRing R] (P : GPt F (n + 1) R) (g : F.G) :
    P.quot g = P.χ (Fin.last _) g⁻¹ • leadingBlock P.t (P.x g).y := rfl

section
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem quot_sub_one_det (Q : GPt F (n + 1) R) (ht : ∀ j, Q.t j ∈ maximalIdeal R) {φ : F.G}
    (hs : Pairwise fun i l => IsUnit (Q.χ i φ - Q.χ l φ))
    (hone : residue R (Q.χ (Fin.last _) φ⁻¹) * residue R (Q.χ (Fin.last _) φ) = 1) :
    IsUnit (Q.quot φ - 1).det := by
  apply isUnit_of_map_unit (residue R)
  rw [RingHom.map_det]
  have e : ∀ i l, (residue R).mapMatrix (Q.quot φ - 1) i l =
      residue R (Q.χ (Fin.last _) φ⁻¹) * (residue R (wt (Fin.init Q.t) i l) * residue R ((Q.x φ).y i.castSucc l.castSucc)) -
        (1 : Mat n (ResidueField R)) i l := fun i l => by
    rw [map_sub, map_one]
    simp [GPt.quot, toMat_apply]
  rw [Matrix.det_of_upperTriangular]
  · refine isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    rw [e, wt_self, map_one, one_mul, one_apply_eq, sub_ne_zero]
    intro h
    have h' : residue R ((Q.x φ).y i.castSucc i.castSucc) = residue R (Q.χ (Fin.last _) φ) := by
      linear_combination residue R (Q.χ (Fin.last _) φ) * h - residue R ((Q.x φ).y i.castSucc i.castSucc) * hone
    have := ((hs (Fin.castSucc_lt_last i).ne).map (residue R)).ne_zero
    rw [map_sub, sub_ne_zero] at this
    exact this h'
  · intro i l hil
    simp only [id_eq] at hil
    have : residue R (wt (Fin.init Q.t) i l) = 0 := by
      rw [map_wt, wt]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨l.1, by omega⟩) ?_
      rw [if_pos ⟨le_refl _, hil⟩]
      exact (residue_eq_zero_iff _).2 (ht _)
    rw [e, this, zero_mul, mul_zero, one_apply_ne hil.ne', sub_zero]

end

section
variable {R K : Type} [CommRing R] [CommRing K] (q : R →+* K) (Q : GPt F (n + 1) R)

theorem map_lastRowBlock (y : Mat (n + 1) R) : q ∘ lastRowBlock Q.t y = lastRowBlock (Q.map q).t (y.map q) := by
  funext m
  simp only [lastRowBlock, Function.comp, map_mul, map_wt, map_apply]
  rfl

theorem map_lastColumnBlock (y : Mat (n + 1) R) : q ∘ lastColumnBlock y = lastColumnBlock (y.map q) := rfl

theorem map_leadingBlock (y : Mat (n + 1) R) : (leadingBlock Q.t y).map q = leadingBlock (Q.map q).t (y.map q) := by
  rw [leadingBlock, map_toMat]; rfl

theorem theta_term (hT : (Q.map q).t (Fin.last n) = 0)
    (hmul : ∀ g h, (Q.map q).x (g * h) = groupLaw₂ (Q.map q).t ((Q.map q).x g) ((Q.map q).x h))
    (hone : (Q.map q).x 1 = 1) (v : F.Prime) (g : F.G) (u : Bool) (k : Mat (n + 1) R) (hk : IsUni (!u) k)
    (htri : (unipotentConj Q.t k (Q.x g)).y ∈ Gal.tri (n + 1) R u)
    (hcase : (Wild v ∧ k = Q.k v ∧ u = up v) ∨ (¬ Wild v ∧ ((k = 1 ∧ Q.x g = 1) ∨
      (u = true ∧ IsUnit (Q.quot (frob v) - 1).det ∧ g * frob v = frob v * g)))) (hup : ¬ Wild v → up v = false) :
    q (thetaAt Q.col Q.row Q.colSplit Q.rowSplit Q.corner v g) =
      q ((unipotentConj Q.t k (Q.x g)).e (Fin.last n)) * q (Q.χ (Fin.last _) g⁻¹) := by
  classical
  set t' := (Q.map q).t with ht'
  set y := ((Q.map q).x g).y with hy
  have he : q ((unipotentConj Q.t k (Q.x g)).e (Fin.last n)) = (unipotentConj t' (k.map q) ((Q.map q).x g)).e (Fin.last n) :=
    congrArg (fun z : El (n + 1) K => z.e (Fin.last n)) (map_uconj Q.t q k (Q.x g))
  have hk' : IsUni (!u) (k.map q) := isUni_map q hk
  obtain ⟨hU, hU1, -⟩ := IsUni.uinv t' hk'
  have hUk : triangularAlgebraMul t' (uinv t' (k.map q)) (k.map q) = 1 := congrArg El.y hU1
  have hE := uconj_e t' (hk'.2 _) (hU.2 _) ((Q.map q).x g)
  have hcor : q (Q.corner g) = ((Q.map q).x g).e (Fin.last n) * q (Q.χ (Fin.last _) g⁻¹) := map_mul q _ _
  rw [he, hE]
  simp only [thetaAt, map_sub, apply_ite q, RingHom.map_dotProduct, hcor, col_eq, row_eq, inv_inv]
  have hsm : ∀ (c : R) (w : Fin (n + 1) → R), q ∘ (c • w) = q c • (q ∘ w) := fun c w => funext fun i => map_mul q c (w i)
  rcases hcase with ⟨hw, rfl, rfl⟩ | ⟨hw, ⟨rfl, hx⟩ | ⟨rfl, hdet, hcomm⟩⟩
  · by_cases huv : up v = true
    · have hC : lastColumnBlock ((Q.k v).map q) = 0 := funext fun m => hk'.1 _ _ (by rw [huv]; exact Fin.castSucc_lt_last m)
      rw [if_pos huv, hsm, map_lastColumnBlock, hC, dotProduct_zero, add_zero, GPt.rowSplit, lastRow_eq,
        show q ∘ (-lastRowBlock Q.t (uinv Q.t (Q.k v))) = -(q ∘ lastRowBlock Q.t (uinv Q.t (Q.k v))) from funext fun i => map_neg q _,
        map_lastRowBlock, map_unipotentInverse, neg_dotProduct, dotProduct_smul, smul_eq_mul]
      show _ - -(_ * (lastRowBlock t' (uinv t' ((Q.k v).map q)) ⬝ᵥ lastColumnBlock y)) = _
      ring
    · have hW : lastRowBlock t' (uinv t' ((Q.k v).map q)) = 0 := funext fun m => by
        have : uinv t' ((Q.k v).map q) (Fin.last _) m.castSucc = 0 :=
          hU.1 _ _ (by rw [Bool.not_eq_true] at huv; rw [huv]; exact Fin.castSucc_lt_last m)
        simp [lastRowBlock, this]
      rw [if_neg huv, hsm, map_lastRowBlock, hW, zero_dotProduct, add_zero, zero_vecMul, zero_add, GPt.colSplit, if_pos hw,
        show q ∘ (fun m : Fin (n + 1) => -Q.k v m.castSucc (Fin.last _)) = -lastColumnBlock ((Q.k v).map q) from funext fun i => map_neg q _,
        smul_dotProduct, dotProduct_neg, smul_eq_mul]
      show _ - _ * -(lastRowBlock t' y ⬝ᵥ _) = _
      ring
  · have hy1 : (Q.map q).x g = 1 := by rw [GPt.map_x, hx, El.map_one]
    have h1 : (1 : Mat (n + 1) R).map q = 1 := Matrix.map_one _ (map_zero q) (map_one q)
    rw [if_neg (by rw [hup hw]; simp), hsm, map_lastRowBlock, h1, hy1]
    simp only [El.one_y, El.one_e, Pi.zero_apply, lastColumnBlock_one, dotProduct_zero, zero_mul, add_zero, zero_sub]
    rw [show ((Q.x g).y.map q) = (1 : Mat (n + 1) K) by rw [hx, El.one_y, h1], lastRowBlock_one, smul_zero, zero_dotProduct, neg_zero]
  · have hC : lastColumnBlock (k.map q) = 0 := funext fun m => hk'.1 _ _ (Fin.castSucc_lt_last m)
    rw [if_neg (by rw [hup hw]; simp), hsm, map_lastRowBlock, hC, dotProduct_zero, add_zero, GPt.colSplit, if_neg hw]
    set φ := frob v with hφ
    set s := q ∘ ((Q.quot φ - 1)⁻¹ *ᵥ Q.col φ) with hs
    set z := ((Q.map q).x φ).y with hz
    set W := lastRowBlock t' (uinv t' (k.map q)) with hW
    have hyN : q (Q.χ (Fin.last _) φ) * q (Q.χ (Fin.last _) φ⁻¹) = 1 := by
      have := congrArg (fun w : El (n + 1) K => w.y (Fin.last _) (Fin.last _)) (hmul φ φ⁻¹)
      simp only [mul_inv_cancel, hone, groupMul_y_eq_algebraMul, El.one_y, one_apply_eq] at this
      rw [twistedMul_last_last_of_eq_zero _ hT] at this
      exact this.symm
    have hMz : q.mapMatrix (Q.χ (Fin.last _) φ⁻¹ • leadingBlock Q.t (Q.x φ).y) = q (Q.χ (Fin.last _) φ⁻¹) • leadingBlock t' z := by
      rw [show leadingBlock t' z = (leadingBlock Q.t (Q.x φ).y).map q from (map_leadingBlock q Q _).symm]
      ext i l; simp
    have hsolve : (leadingBlock t' z - z (Fin.last _) (Fin.last _) • (1 : Mat n K)) *ᵥ s = lastColumnBlock z := by
      have h0 : (Q.quot φ - 1) *ᵥ ((Q.quot φ - 1)⁻¹ *ᵥ Q.col φ) = Q.col φ := by
        rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
      have h1 : (q.mapMatrix (Q.quot φ - 1)) *ᵥ s = q (Q.χ (Fin.last _) φ⁻¹) • lastColumnBlock z := by
        funext i
        have := congrArg q (congrFun h0 i)
        rw [RingHom.map_mulVec] at this
        refine this.trans ?_
        rw [col_eq, Pi.smul_apply, smul_eq_mul, map_mul]
        rfl
      rw [map_sub, map_one, quot_eq, hMz] at h1
      have h2 := congrArg (fun w => q (Q.χ (Fin.last _) φ) • w) h1
      simp only [smul_smul, hyN, one_smul, sub_mulVec, smul_sub, smul_mulVec, one_mulVec] at h2
      rw [sub_mulVec, smul_mulVec, one_mulVec]
      exact h2
    have hc1 : triangularAlgebraMul t' y z = triangularAlgebraMul t' z y := by
      simp only [hy, hz, ← groupMul_y_eq_algebraMul, ← hmul, hcomm]
    set Y := leadingBlock t' y - y (Fin.last _) (Fin.last _) • (1 : Mat n K) with hY
    set Z := leadingBlock t' z - z (Fin.last _) (Fin.last _) • (1 : Mat n K) with hZ
    have hYZ : Z * Y = Y * Z := by
      have := (blkM_twistedMul t' hT y z).symm.trans ((congrArg (leadingBlock t') hc1).trans (blkM_twistedMul t' hT z y))
      simp only [hY, hZ, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, this]
      module
    have hYC : Y *ᵥ lastColumnBlock z = Z *ᵥ lastColumnBlock y := by
      have := (blkC_twistedMul t' y z).symm.trans ((congrArg lastColumnBlock hc1).trans (blkC_twistedMul t' z y))
      simp only [hY, hZ, sub_mulVec, smul_mulVec, one_mulVec]
      linear_combination (norm := module) this
    have hZu : IsUnit Z.det := by
      have h1 : IsUnit (q.mapMatrix (Q.quot φ - 1)).det := by rw [← RingHom.map_det]; exact hdet.map q
      have h2 : Z = q (Q.χ (Fin.last _) φ) • q.mapMatrix (Q.quot φ - 1) := by
        rw [map_sub, map_one, quot_eq, smul_sub, hMz, smul_smul, hyN, one_smul]
        rfl
      rw [h2, det_smul]
      exact ((IsUnit.of_mul_eq_one _ hyN).pow _).mul h1
    have hYs : Y *ᵥ s = lastColumnBlock y := by
      have e1 : Z *ᵥ (Y *ᵥ s) = Z *ᵥ lastColumnBlock y := by
        rw [mulVec_mulVec, hYZ, ← mulVec_mulVec, hsolve, hYC]
      have := congrArg (fun w => Z⁻¹ *ᵥ w) e1
      simpa [mulVec_mulVec, ← mul_assoc, nonsing_inv_mul _ hZu] using this
    have hrow := row_of_tri t' hT hUk (hU.2 _) y (by
      have := tri_map q htri
      rw [show ((unipotentConj Q.t k (Q.x g)).y.map q) = (unipotentConj t' (k.map q) ((Q.map q).x g)).y from
        congrArg El.y (map_uconj Q.t q k (Q.x g))] at this
      exact this)
    show _ - (_ • lastRowBlock t' y) ⬝ᵥ s = _
    rw [hrow, smul_dotProduct, neg_dotProduct, ← hY, ← dotProduct_mulVec, hYs, smul_eq_mul]
    ring

end

variable {O A R : Type} [CommRing O] [PComplete p O] [CommRing A] [IsCNL A] [CommRing R] {ι : O →+* A} {f : A →+* R}

theorem last [IsLocalRing R] {P : GPt F (n + 1) A} {x : Pt O (S.Tor (n + 2)) R} (h : IsLocPt b S P) (hS : S.IsDeep)
    (hx : P.ToTorus b S ι f x) (ht : ∀ j, f (P.t j) ∈ maximalIdeal R) (ho : (P.map f).InOrder S x.chr (maximalIdeal R))
    {a : S.H} (ha : a ∈ S.U) (hs : ∀ w : S.primes, Deep w.1 → S.proj w a = 1 ∨ (P.map f).Sep w) :
    f (P.t (Fin.last n)) ^ 2 ∣ (x.chr (S.emb (Fin.last _) a)).1 - 1 - f (P.t (Fin.last n)) * (P.map f).lastTriple S a ∧
      residue R ((P.map f).lastTriple S a) = (P.map ((residue R).comp f)).tripleAt S (Fin.last n) a := by
  classical
  obtain ⟨γ, u, k, hv, e, hres, hq⟩ := cut_full h hS hx ht ho (Fin.last n) ha hs
  have hfun : (fun i => if (Fin.last n).succ ≤ i then a else 1 : S.Tor (n + 2)) = S.emb (Fin.last _) a := by
    funext i
    show _ = Pi.mulSingle (M := fun _ : Fin (n + 2) => S.H) (Fin.last _) a i
    simp [Pi.mulSingle_apply, Fin.succ_last, Fin.last_le_iff]
  rw [hfun] at e
  set I := Ideal.span {f (P.t (Fin.last n))} with hI
  let q := Ideal.Quotient.mk I
  set Q := P.map f with hQ
  have hT : (Q.map q).t (Fin.last n) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hmul : ∀ g g', (Q.map q).x (g * g') = groupLaw₂ (Q.map q).t ((Q.map q).x g) ((Q.map q).x g') := fun g g' => by
    show ((P.x (g * g')).map f).map q = _
    rw [h.mul, map_groupMul, map_groupMul]; rfl
  have hone : (Q.map q).x 1 = 1 := by
    show ((P.x 1).map f).map q = 1
    rw [h.one, El.map_one, El.map_one]
  have hinv : ∀ {K : Type} [CommRing K] (r : R →+* K), r (f (P.t (Fin.last n))) = 0 → ∀ g,
      r (Q.χ (Fin.last _) g⁻¹) * r (Q.χ (Fin.last _) g) = 1 := by
    intro K _ r hr g
    have := congrArg (fun c : A => r (f c)) (a_one P.t (Fin.last n))
    rw [← h.one, ← inv_mul_cancel g, h.mul, a_groupMul] at this
    simpa [El.a, minor_last, hr, GPt.χ, hQ] using this
  have hdvd : f (P.t (Fin.last n)) ∣ γ - Q.lastTriple S a := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    show q γ = q (Q.lastTriple S a)
    rw [hq q hT, GPt.lastTriple, triple, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨hk, htri, hcase⟩ := hv v
    have hd : ¬ Wild v.1 → Deep v.1 := fun hw => (hS _ (S.mem_primes.1 v.2)).resolve_left hw
    rw [theta_term q Q hT hmul hone v.1 _ (u v) (k v) hk htri ?_ fun hw => ?_, map_mul]
    · congr 1
      set z := (Q.x (locRep S a v)).a Q.t (Fin.last n) with hz
      have hzu : IsUnit z := by
        have : (P.x (locRep S a v)).a P.t (Fin.last n) * (P.x (locRep S a v)⁻¹).a P.t (Fin.last n) = 1 := by
          rw [← a_groupMul, ← h.mul, mul_inv_cancel, h.one, a_one]
        have hu := (IsUnit.of_mul_eq_one _ this).map f
        rw [El.a, map_sub, map_mul, map_minor] at hu
        exact hu
      have e1 : q z = q (Q.χ (Fin.last _) (locRep S a v)) := by
        rw [hz, El.a, map_sub, map_mul, show q (Q.t (Fin.last n)) = 0 from hT, zero_mul, sub_zero, minor_last]; rfl
      calc q (Ring.inverse z) = q (Ring.inverse z) * (q z * q (Q.χ (Fin.last _) (locRep S a v)⁻¹)) := by
            rw [e1, mul_comm (q (Q.χ _ _)), hinv q hT, mul_one]
        _ = _ := by rw [← mul_assoc, ← map_mul, Ring.inverse_mul_cancel _ hzu, map_one, one_mul]
    · rcases hcase with hw | ⟨hw, hc | ⟨hu, hsep⟩⟩
      · exact .inl hw
      · exact .inr ⟨hw, .inl hc⟩
      · refine .inr ⟨hw, .inr ⟨hu, quot_sub_one_det Q (fun j => ht j) hsep ?_,
          dec_commute (hd hw) (inclusion_mem v.1 _) (frob_mem v.1)⟩⟩
        exact hinv (residue R) ((residue_eq_zero_iff _).2 (ht _)) _
    · by_contra hu
      exact hw (wild_of_up (by simpa using hu))
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨⟨c, ?_⟩, ?_⟩
  · rw [e]; linear_combination f (P.t (Fin.last n)) * hc
  · rw [← hres, show γ = Q.lastTriple S a + f (P.t (Fin.last n)) * c by linear_combination hc, map_add, map_mul,
      (residue_eq_zero_iff _).2 (ht _), zero_mul, add_zero]

end ArtinAllFieldsProofs.YTorus2
