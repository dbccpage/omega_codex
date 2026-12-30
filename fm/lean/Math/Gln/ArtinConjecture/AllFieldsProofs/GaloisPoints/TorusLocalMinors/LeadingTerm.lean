import Mathlib
import Gln.ArtinConjecture.AllFields.GaloisPoints.ConeDefs
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TorusLocalMinors.MinorProduct
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.YTorus2
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}

theorem dec_commute {v : F.Prime} (hd : Deep v) {g g' : F.G} (hg : g ∈ Dec v) (hg' : g' ∈ Dec v) :
    g * g' = g' * g :=
  Subtype.ext (hd.commute ⟨hg, g.2⟩ ⟨hg', g'.2⟩)

section
variable {K : Type} [Field K]

theorem twistedMul_zero_apply_diag (x y : Mat n K) (i : Fin (n + 1)) : triangularAlgebraMul 0 x y i i = x i i * y i i := by
  rw [orderMul_apply, Finset.sum_eq_single i]
  · rw [cst_left, one_mul]
  · intro m _ hm
    have : cst (0 : Fin n → K) i m i = 0 := by
      rw [cst_zero, if_neg]
      simp only [Fin.le_def]
      have := Fin.val_ne_of_ne hm
      omega
    rw [this, zero_mul, zero_mul]
  · simp

theorem twistedMul_zero_adjacent (x y : Mat n K) (i l : Fin (n + 1)) (h : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) :
    triangularAlgebraMul 0 x y i l = x i i * y i l + x i l * y l l := by
  have hne : i ≠ l := fun e => by subst e; omega
  rw [orderMul_apply, ← Finset.sum_subset (Finset.subset_univ {i, l}), Finset.sum_pair hne, cst_left, cst_right, one_mul, one_mul]
  intro m _ hm
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  have : cst (0 : Fin n → K) i m l = 0 := by
    rw [cst_zero, if_neg]
    simp only [Fin.le_def]
    have := Fin.val_ne_of_ne hm.1
    have := Fin.val_ne_of_ne hm.2
    omega
  rw [this, zero_mul, zero_mul]

theorem sep_term (j : Fin n) (k : Mat n K) (hk : IsUni false k) (g φ : El n K)
    (hT : (unipotentConj 0 k g).y ∈ Gal.tri n K true) (hcomm : triangularAlgebraMul 0 g.y φ.y = triangularAlgebraMul 0 φ.y g.y)
    (hdiag : ∀ i, g.y i i ≠ 0) (hφ : φ.y j.castSucc j.castSucc ≠ φ.y j.succ j.succ) :
    (unipotentConj 0 k g).e j * (minor 0 j g.y)⁻¹ = g.e j / minor 0 j g.y -
      g.y j.succ j.castSucc / g.y j.succ j.succ *
        (φ.y j.castSucc j.succ / (φ.y j.castSucc j.castSucc - φ.y j.succ j.succ)) := by
  obtain ⟨hU, hU1, -⟩ := IsUni.uinv (0 : Fin n → K) hk
  set U := uinv (0 : Fin n → K) k with hUdef
  have hUk : triangularAlgebraMul 0 U k = 1 := congrArg El.y hU1
  have hc : (j.castSucc : Fin (n + 1)).1 + 1 = (j.succ : Fin (n + 1)).1 := by simp
  have hout : Out false j.castSucc j.succ := Fin.castSucc_lt_succ
  have hkm : minor 0 j k = 1 := by rw [minor_zero]; exact Finset.prod_eq_one fun i _ => hk.2 i
  have hUm : minor 0 j U = 1 := by rw [minor_zero]; exact Finset.prod_eq_one fun i _ => hU.2 i
  have hk0 : k j.castSucc j.succ = 0 := hk.1 _ _ hout
  have e1 : (unipotentConj 0 k g).e j = g.e j + defect 0 j U g.y := by
    simp [unipotentConj, groupLaw₂, ← hUdef, hkm, hUm, defect_zero, hk0]
    ring
  have sum0 : U j.succ j.castSucc + k j.succ j.castSucc = 0 := by
    have := congrFun (congrFun hUk j.succ) j.castSucc
    rw [twistedMul_zero_adjacent _ _ _ _ (.inr hc), hU.2, hk.2, one_mul, mul_one,
      Matrix.one_apply_ne (Fin.castSucc_lt_succ).ne'] at this
    rw [add_comm]; exact this
  have hY : g.y j.succ j.castSucc + U j.succ j.castSucc * (g.y j.castSucc j.castSucc - g.y j.succ j.succ) = 0 := by
    have : (unipotentConj 0 k g).y j.succ j.castSucc = 0 := hT _ _ (Fin.castSucc_lt_succ)
    have e2 : (unipotentConj 0 k g).y = triangularAlgebraMul 0 (triangularAlgebraMul 0 U g.y) k := rfl
    rw [e2, twistedMul_zero_adjacent _ _ _ _ (.inr hc), twistedMul_zero_apply_diag, hU.2, hk.2, twistedMul_zero_adjacent _ _ _ _ (.inr hc), hU.2] at this
    linear_combination this - g.y j.succ j.succ * sum0
  have hC := congrFun (congrFun hcomm j.castSucc) j.succ
  rw [twistedMul_zero_adjacent _ _ _ _ (.inl hc), twistedMul_zero_adjacent _ _ _ _ (.inl hc)] at hC
  have hM : minor 0 j g.y = g.y j.succ j.succ * ∏ i : Fin (n + 1) with j.1 + 1 < i.1, g.y i i := by
    rw [minor_zero]
    have : (Finset.univ.filter fun i : Fin (n + 1) => j.1 < i.1) =
        insert j.succ (Finset.univ.filter fun i : Fin (n + 1) => j.1 + 1 < i.1) := by
      ext i; simp [Fin.ext_iff]; omega
    rw [this, Finset.prod_insert (by simp)]
  have hprod : (∏ i : Fin (n + 1) with j.1 + 1 < i.1, g.y i i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hdiag i
  rw [e1, defect_zero, hM]
  simp only [hU.2, one_mul]
  have hd := sub_ne_zero.2 hφ
  have h2 := hdiag j.succ
  field_simp
  linear_combination (∏ i : Fin (n + 1) with j.1 + 1 < i.1, g.y i i) *
    ((φ.y j.castSucc j.succ) * hY - U j.succ j.castSucc * hC)

end

section
variable {O A R : Type} [CommRing O] [PComplete p O] [CommRing A] [IsCNL A] [CommRing R] {ι : O →+* A} {f : A →+* R}
  {P : GPt F n A} {x : Pt O (S.Tor (n + 1)) R}

theorem cut_full [IsLocalRing R] (h : IsLocPt b S P) (hS : S.IsDeep) (hx : P.ToTorus b S ι f x)
    (ht : ∀ j, f (P.t j) ∈ maximalIdeal R) (ho : (P.map f).InOrder S x.chr (maximalIdeal R)) (j : Fin n) {a : S.H}
    (ha : a ∈ S.U) (hs : ∀ w : S.primes, Deep w.1 → S.proj w a = 1 ∨ (P.map f).Sep w) :
    ∃ (γ : R) (u : S.primes → Bool) (k : S.primes → Mat n R),
      (∀ v : S.primes, IsUni (!u v) (k v) ∧
        (unipotentConj (P.map f).t (k v) ((P.map f).x (locRep S a v))).y ∈ Gal.tri n R (u v) ∧
        ((Wild v.1 ∧ k v = (P.map f).k v.1 ∧ u v = up v.1) ∨
          (¬ Wild v.1 ∧ ((k v = 1 ∧ (P.map f).x (locRep S a v) = 1) ∨ (u v = true ∧ (P.map f).Sep v.1))))) ∧
      (x.chr fun i => if j.succ ≤ i then a else 1).1 - 1 = f (P.t j) * γ ∧
      residue R γ = (P.map ((residue R).comp f)).tripleAt S j a ∧
      ∀ {T : Type} [CommRing T] (q : R →+* T), q (f (P.t j)) = 0 →
        q γ = ∑ v : S.primes, q ((unipotentConj (P.map f).t (k v) ((P.map f).x (locRep S a v))).e j *
          Ring.inverse (((P.map f).x (locRep S a v)).a (P.map f).t j)) := by
  classical
  choose u k hk htri hdiag hcase using fun v => local_data h hS hx ht ho hs v
  obtain ⟨γ, e, hq⟩ := cut_expand h j ha u k hk htri hdiag
  refine ⟨γ, u, k, fun v => ⟨hk v, htri v, hcase v⟩, e, ?_, hq⟩
  rw [hq (residue R) ((residue_eq_zero_iff _).2 (ht j)), GPt.tripleAt]
  refine Finset.sum_congr rfl fun v _ => ?_
  set g := locRep S a v with hg
  set Q := P.map ((residue R).comp f) with hQ
  have ht0 : (residue R) ∘ (P.map f).t = 0 := funext fun l => (residue_eq_zero_iff _).2 (ht l)
  have hQt : Q.t = 0 := ht0
  have hQx : ∀ g, Q.x g = ((P.map f).x g).map (residue R) := fun g => rfl
  have hQk : ((P.map f).k v.1).map (residue R) = Q.k v.1 := rfl
  have hk' : IsUni (!u v) ((k v).map (residue R)) := isUni_map _ (hk v)
  have he' : residue R ((unipotentConj (P.map f).t (k v) ((P.map f).x g)).e j) =
      (unipotentConj 0 ((k v).map (residue R)) (Q.x g)).e j := by
    have := congrArg (fun z : El n (ResidueField R) => z.e j)
      (map_uconj (P.map f).t (residue R) (k v) ((P.map f).x g))
    rw [ht0] at this
    exact this
  have ha' : residue R (((P.map f).x g).a (P.map f).t j) = minor 0 j (Q.x g).y := by
    rw [El.a, map_sub, map_mul, map_minor, ht0]
    rw [show residue R ((P.map f).t j) = 0 from congrFun ht0 j, zero_mul, sub_zero]
    rfl
  have hau : IsUnit (((P.map f).x g).a (P.map f).t j) := by
    have : (P.x g).a P.t j * (P.x g⁻¹).a P.t j = 1 := by rw [← a_groupMul, ← h.mul, mul_inv_cancel, h.one, a_one]
    have hu := (IsUnit.of_mul_eq_one _ this).map f
    rw [El.a, map_sub, map_mul, map_minor] at hu
    exact hu
  have hinv : residue R (Ring.inverse (((P.map f).x g).a (P.map f).t j)) = (minor 0 j (Q.x g).y)⁻¹ := by
    rw [← ha']
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, Ring.inverse_mul_cancel _ hau, map_one]
  have hloc : Q.loc v.1 g = unipotentConj 0 (Q.k v.1) (Q.x g) := by rw [GPt.loc, hQt]
  rw [map_mul, he', hinv]
  dsimp only
  rw [hloc]
  rcases hcase v with ⟨hw, hkv, -⟩ | ⟨hw, hc⟩
  · rw [if_pos hw, sub_zero, hkv, hQk, div_eq_mul_inv]
    congr 2
    have := congrFun (IsUni.a_unipotentConj (0 : Fin n → ResidueField R) (isUni_map ((residue R).comp f) (h.uni v.1)) (Q.x g)) j
    simp only [El.a, Pi.zero_apply, zero_mul, sub_zero] at this
    exact this.symm
  · rw [if_neg hw]
    have hk1 : Q.k v.1 = 1 := by
      show (P.k v.1).map _ = 1
      rw [h.k_tame v.1 hw, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [hk1, one_unipotentConj]
    rcases hc with ⟨hkv, hx1⟩ | ⟨hu, hsep⟩
    · have hx0 : Q.x g = 1 := by rw [hQx, hx1, El.map_one]
      rw [hkv, Matrix.map_one _ (map_zero _) (map_one _), one_unipotentConj, hx0]
      simp [Matrix.one_apply_ne (Fin.castSucc_lt_succ (i := j)).ne']
    · have hd : Deep v.1 := (hS _ (S.mem_primes.1 v.2)).resolve_left hw
      have hmul : ∀ g g', Q.x (g * g') = groupLaw₂ 0 (Q.x g) (Q.x g') := fun g g' => by
        show (P.x (g * g')).map _ = _
        rw [h.mul, map_groupMul]
        exact congrArg (fun t => groupLaw₂ t _ _) hQt
      have hinvd : ∀ g i, Q.χ i g * Q.χ i g⁻¹ = 1 := fun g i => by
        have := congrFun (congrFun (congrArg El.y (hmul g g⁻¹)) i) i
        rw [groupMul_y_eq_algebraMul, twistedMul_zero_apply_diag, mul_inv_cancel] at this
        show (Q.x g).y i i * (Q.x g⁻¹).y i i = 1
        rw [← this, hQx, show (P.map f).x 1 = 1 from (congrArg (El.map f) h.one).trans (El.map_one _), El.map_one]
        simp
      have hne : ∀ g i, Q.χ i g ≠ 0 := fun g i => left_ne_zero_of_mul_eq_one (hinvd g i)
      have hφ : Q.χ j.castSucc (frob v.1) ≠ Q.χ j.succ (frob v.1) := by
        have := (hsep (Fin.castSucc_lt_succ (i := j)).ne).map (residue R)
        simp only [map_sub] at this
        exact sub_ne_zero.1 this.ne_zero
      have hcomm : triangularAlgebraMul 0 (Q.x g).y (Q.x (frob v.1)).y = triangularAlgebraMul 0 (Q.x (frob v.1)).y (Q.x g).y := by
        simp only [← groupMul_y_eq_algebraMul]
        rw [← hmul, ← hmul]
        exact congrArg (fun z => (Q.x z).y) (dec_commute hd (inclusion_mem v.1 _) (frob_mem v.1))
      rw [hu] at hk'
      rw [sep_term j _ hk' (Q.x g) (Q.x (frob v.1)) ?_ hcomm (fun i => hne g i) hφ]
      swap
      · have := tri_map (residue R) (htri v)
        rw [hu] at this
        have e0 := congrArg El.y (map_uconj (P.map f).t (residue R) (k v) ((P.map f).x g))
        rw [ht0] at e0
        exact e0 ▸ this
      congr 1
      rw [mul_div_assoc]
      congr 1
      have e1 : Q.χ j.succ (frob v.1)⁻¹ = (Q.χ j.succ (frob v.1))⁻¹ :=
        (inv_eq_of_mul_eq_one_right (hinvd _ _)).symm
      have hd' := sub_ne_zero.2 hφ
      have h2 := hne (frob v.1) j.succ
      simp only [GPt.entry, GPt.ratio, e1]
      change _ = _ / _
      unfold GPt.χ at hd' h2 ⊢
      field_simp

end
end ArtinAllFieldsProofs.YTorus2
