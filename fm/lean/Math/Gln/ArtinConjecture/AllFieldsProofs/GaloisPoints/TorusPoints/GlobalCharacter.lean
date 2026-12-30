import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TorusPoints.UniversalPoint
import Gln.ArtinConjecture.AllFields.GaloisPoints.ConeDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YTorus1
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal Polynomial

section
variable {N : Type} [Fintype N] [DecidableEq N]

theorem det_eq_prod {R : Type} [CommRing R] (M : Matrix N N R) (r : N → R) (h : M.charpoly = ∏ i, (X - C (r i))) : M.det = ∏ i, r i := by
  have e : (Matrix.diagonal r).charpoly = M.charpoly := by rw [h, Matrix.charpoly_diagonal]
  rw [Matrix.det_eq_sign_charpoly_coeff, ← e, ← Matrix.det_eq_sign_charpoly_coeff, Matrix.det_diagonal]

theorem det_aeval_prod {R : Type} [CommRing R] (M : Matrix N N R) (r : N → R) (h : M.charpoly = ∏ i, (X - C (r i))) (m : Multiset R) :
    (aeval M (m.map fun x => X - C x).prod).det = ∏ i, (m.map fun x => X - C x).prod.eval (r i) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have e : (aeval M (X - C a)).det = ∏ i, (r i - a) := by
      have h1 : aeval M (X - C a) = -(Matrix.scalar N a - M) := by
        rw [map_sub, aeval_X, aeval_C, neg_sub]; rfl
      rw [h1, Matrix.det_neg, ← Matrix.eval_charpoly, h, eval_prod, ← Finset.card_univ, ← Finset.prod_neg]
      simp
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, Matrix.det_mul, e, ih, eval_mul, eval_sub, eval_X, eval_C,
      Finset.prod_mul_distrib]

theorem det_aeval {R : Type} [CommRing R] (M : Matrix N N R) (r : N → R) (h : M.charpoly = ∏ i, (X - C (r i))) (q : R[X]) :
    (aeval M q).det = ∏ i, q.eval (r i) := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  let D := q.natDegree + 1
  let Q : R[X][X] := X ^ D + C (X : R[X]) * q.map C
  have hQ : Q.Monic := monic_X_pow_add (lt_of_le_of_lt degree_le_natDegree (by
    exact_mod_cast Nat.lt_succ_of_le ((natDegree_C_mul_le _ _).trans (natDegree_map_le))))
  obtain ⟨S, _, _, _, _, _, hs⟩ := hQ.exists_splits_map
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset.1 hs
  rw [(hQ.map _).leadingCoeff, map_one, one_mul] at hm
  have key := det_aeval_prod (M.map ((algebraMap R[X] S).comp C)) (fun i => algebraMap R[X] S (C (r i)))
    (by rw [Matrix.charpoly_map, h, Polynomial.map_prod]; simp) m
  rw [← hm] at key
  have e1 : (aeval (M.map C) Q).det = ∏ i, Q.eval (C (r i)) := by
    refine FaithfulSMul.algebraMap_injective R[X] S ?_
    rw [map_prod, RingHom.map_det]
    have h2 : (algebraMap R[X] S).mapMatrix (aeval (M.map C) Q) =
        aeval (M.map ((algebraMap R[X] S).comp C)) (Q.map (algebraMap R[X] S)) := by
      rw [aeval_def, hom_eval₂, aeval_def, eval₂_map]
      congr 1
      refine RingHom.ext fun z => Matrix.ext fun a k => ?_
      simp [Matrix.algebraMap_matrix_apply, apply_ite (algebraMap R[X] S)]
    rw [h2, key]
    exact Finset.prod_congr rfl fun i _ => eval_map_apply (algebraMap R[X] S) (C (r i))
  have e2 : aeval (M.map C) Q = (X : R[X]) • (aeval M q).map C + (M ^ D).map C := by
    have h3 : aeval (M.map C) (q.map C) = (aeval M q).map C := by
      show _ = (C : R →+* R[X]).mapMatrix (aeval M q)
      rw [aeval_def, eval₂_map, aeval_def, hom_eval₂]
      congr 1
      refine RingHom.ext fun z => Matrix.ext fun a k => ?_
      simp [Matrix.algebraMap_matrix_apply, apply_ite (C : R →+* R[X])]
    rw [map_add, map_mul, map_pow, aeval_X, aeval_C, h3, ← Algebra.smul_def, add_comm]
    congr 1
    exact (map_pow (C : R →+* R[X]).mapMatrix M D).symm
  have c := congrArg (fun f : R[X] => f.coeff (Fintype.card N)) e1
  rw [e2] at c
  simp only [coeff_det_X_add_C_card] at c
  rw [c, ← Matrix.det_diagonal (d := fun i => q.eval (r i)),
    ← coeff_det_X_add_C_card (Matrix.diagonal fun i => q.eval (r i)) (Matrix.diagonal fun i => r i ^ D)]
  have h4 : (X : R[X]) • (Matrix.diagonal fun i => q.eval (r i)).map C + (Matrix.diagonal fun i => r i ^ D).map C =
      Matrix.diagonal fun i => Q.eval (C (r i)) := by
    ext i k : 2
    by_cases e : i = k
    · subst e
      simp [Q, eval_map_apply, add_comm]
    · simp [Matrix.diagonal_apply_ne _ e]
  rw [h4, Matrix.det_diagonal]

end

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
  {O A R R' : Type} [CommRing O] [PComplete p O] [CommRing A] [IsCNL A] [CommRing R] [CommRing R']
  {P : GPt F n A} {ι : O →+* A} {f : A →+* R} {x x' : Pt O (S.Tor (n + 1)) R}

theorem p_mem_map {B : Type} [CommRing B] [IsCNL B] (j : A →+* B) (hl : IsLocalHom j) (hp : (p : A) ∈ nonunits A) :
    (p : B) ∈ maximalIdeal B := by
  have := map_nonunit j (p : A) ((mem_maximalIdeal _).2 hp)
  rwa [map_natCast] at this

theorem chr_map_ofChr {B : Type} [CommRing B] [IsCNL B] (hp : (p : B) ∈ maximalIdeal B) (κ : O →+* B)
    (δ : S.Tor (n + 1) →* Bˣ) (m : ∀ a, (δ a : B) - 1 ∈ maximalIdeal B) (g : B →+* R) (a : S.Tor (n + 1)) :
    (((Pt.ofChr κ δ).map g).chr a : R) = g (δ a) := by
  rw [Pt.coe_chr_map, Pt.chr_ofChr κ (small hp δ m)]

theorem toTorus_map (hx : P.ToTorus b S ι f x) (g : R →+* R') : P.ToTorus b S ι (g.comp f) (x.map g) := by
  obtain ⟨B, _, _, j, g', δ, jfin, hg, hδ, m, rfl⟩ := hx
  exact ⟨B, _, inferInstance, j, g.comp g', δ, jfin, by rw [RingHom.comp_assoc, hg], hδ, m, Pt.map_map _ _ _⟩

theorem toTorus_chars (hp : (p : A) ∈ nonunits A) (hx : P.ToTorus b S ι f x) :
    (P.map f).HasChars b S x.chr ∧ x.comp (algebraMap O _) = f.comp ι := by
  obtain ⟨B, _, _, j, g, δ, jfin, rfl, hδ, m, rfl⟩ := hx
  have hp' := p_mem_map j (isLocalHom_of_integral jfin.to_isIntegral) hp
  have e : ((Pt.ofChr (j.comp ι) δ).map g).chr = (Units.map g.toMonoidHom).comp δ :=
    MonoidHom.ext fun a => Units.ext (chr_map_ofChr hp' _ δ m g a)
  refine ⟨?_, RingHom.ext fun o => ?_⟩
  · rw [e, ← galoisPoint_map_map]
    exact hasChars_map hδ g
  · show g (Pt.ofChr (j.comp ι) δ (algebraMap O _ o)) = _
    rw [Pt.ofChr_algebraMap]; rfl

theorem exists_param (h : IsLocPt b S P) (hS : S.IsDeep) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (j : A →+* B) (δ : S.Tor (n + 1) →* Bˣ),
      (∀ (R : Type) [CommRing R] (f : A →+* R) (r : F.Prime → Fin (n + 1) → R),
        (∀ w ∈ S.primes, Deep w → ((P.map f).mat (frob w)).charpoly = ∏ i, (X - C (r w i))) →
        ∃ g : B →+* R, g.comp j = f ∧ ∀ w ∈ S.primes, Deep w → ∀ i, g (δ (S.emb i (S.loc w.place (frob w)))) = r w i) ∧
      (∀ (R : Type) [CommRing R] (g g' : B →+* R), g.comp j = g'.comp j →
        (∀ w ∈ S.primes, Deep w → ∀ i, g (δ (S.emb i (S.loc w.place (frob w)))) = g' (δ (S.emb i (S.loc w.place (frob w))))) → g = g') ∧
      (∀ (O : Type) [CommRing O] [PComplete p O] (ι : O →+* A) (R : Type) [CommRing R] (g : B →+* R),
        P.ToTorus b S ι (g.comp j) ((Pt.ofChr (j.comp ι) δ).map g)) ∧
      (∀ (O : Type) [CommRing O] [PComplete p O] (ι : O →+* A) (R : Type) [CommRing R] (g : B →+* R) a,
        (((Pt.ofChr (j.comp ι) δ).map g).chr a : R) = g (δ a)) ∧
      ∀ (A' : Type) [CommRing A'] [IsCNL A'] (φ : A →+* A'), IsLocalHom φ →
        ∀ (O : Type) [CommRing O] [PComplete p O] (ι : O →+* A) (R : Type) [CommRing R] (f : A' →+* R) (x : Pt O (S.Tor (n + 1)) R),
          (P.map φ).ToTorus b S (φ.comp ι) f x → ∃ g : B →+* R, g.comp j = f.comp φ ∧ x = (Pt.ofChr (j.comp ι) δ).map g := by
  obtain ⟨B, _, _, j, δ, jfin, hjl, hδ, m, hp, up, ext', uniq⟩ := exists_univ h hS
  refine ⟨B, _, inferInstance, j, δ, up, ext',
    fun O _ _ ι R _ g => ⟨B, _, inferInstance, j, g, δ, jfin, rfl, hδ, m, rfl⟩,
    fun O _ _ ι R _ g a => chr_map_ofChr hp _ δ m g a, ?_⟩
  intro A' _ _ φ hφ O _ _ ι R _ f x hx
  obtain ⟨C', _, _, j', g', δ', jfin', rfl, hδ', m', rfl⟩ := hx
  have hl := isLocalHom_of_integral jfin'.to_isIntegral
  have hψ : IsLocalHom (j'.comp φ) := RingHom.isLocalHom_comp j' φ
  obtain ⟨γ, hγ, hr⟩ := up C' (j'.comp φ) (fun w i => (δ' (S.emb i (S.loc w.place (frob w))) : C')) hδ'.roots
  have e := uniq C' (j'.comp φ) γ δ' hψ hγ hδ' m' hr
  have hp' : (p : C') ∈ maximalIdeal C' := p_mem_map (j'.comp φ) hψ h.p_mem
  refine ⟨g'.comp γ, by rw [RingHom.comp_assoc, hγ]; rfl, ?_⟩
  rw [← Pt.map_map]
  congr 1
  rw [Pt.ofChr_map γ (j.comp ι) (small hp δ m) (e ▸ small hp' δ' m'), e, show γ.comp (j.comp ι) = (γ.comp j).comp ι from rfl, hγ]; rfl

theorem existsUnique_torus (h : IsLocPt b S P) (hS : S.IsDeep) (ι : O →+* A) (f : A →+* R) (r : F.Prime → Fin (n + 1) → R)
    (hr : ∀ w ∈ S.primes, Deep w → ((P.map f).mat (frob w)).charpoly = ∏ i, (X - Polynomial.C (r w i))) :
    ∃! x, P.ToTorus b S ι f x ∧ ∀ w ∈ S.primes, Deep w → ∀ i, x.chr (S.emb i (S.loc w.place (frob w))) = r w i := by
  obtain ⟨B, _, _, j, δ, up, ext', mkT, chr, fac⟩ := exists_param h hS
  obtain ⟨g, rfl, hg⟩ := up R f r hr
  refine ⟨_, ⟨mkT O ι R g, fun w hw hd i => by rw [chr]; exact hg w hw hd i⟩, ?_⟩
  rintro x ⟨hx, hxr⟩
  obtain ⟨g', e, rfl⟩ := fac A (.id A) ⟨fun _ h => h⟩ O ι R (g.comp j) x hx
  rw [RingHom.comp_id] at e
  rw [ext' R g' g e fun w hw hd i => by rw [hg w hw hd i, ← hxr w hw hd i, chr]]

theorem toTorus_comp (h : IsLocPt b S P) (hS : S.IsDeep) {A' : Type} [CommRing A'] [IsCNL A'] (φ : A →+* A') [IsLocalHom φ]
    (f : A' →+* R) : (P.map φ).ToTorus b S (φ.comp ι) f x ↔ P.ToTorus b S ι (f.comp φ) x := by
  obtain ⟨B, _, _, j, δ, up, ext', mkT, chr, fac⟩ := exists_param h hS
  constructor
  · intro hx
    obtain ⟨g, e, rfl⟩ := fac A' φ inferInstance O ι R f x hx
    exact e ▸ mkT O ι R g
  · intro hx
    have h1 := (toTorus_chars h.p_mem hx).1
    obtain ⟨g, e, rfl⟩ := fac A (.id A) ⟨fun _ h => h⟩ O ι R (f.comp φ) x hx
    rw [RingHom.comp_id] at e
    obtain ⟨x', ⟨hx', hr'⟩, -⟩ := existsUnique_torus (h.map φ) hS (φ.comp ι) f
      (fun w i => g (δ (S.emb i (S.loc w.place (frob w))))) fun w hw hd => by
        rw [galoisPoint_map_map, h1.roots w hw hd]
        simp only [chr]
    obtain ⟨g', e', rfl⟩ := fac A' φ inferInstance O ι R f x' hx'
    obtain rfl := ext' R g' g (e'.trans e.symm) fun w hw hd i => by rw [← hr' w hw hd i, chr]
    exact hx'

theorem existsUnique_inOrder (h : IsLocPt b S P) (hS : S.IsDeep) (ι : O →+* A) (f : A →+* R) (I : Ideal R) [HenselianRing R I]
    (ht : ∀ j, f (P.t j) ∈ I) (hd : ∀ w ∈ S.primes, Deep w → (P.map f).Sep w) :
    ∃! x, P.ToTorus b S ι f x ∧ (P.map f).InOrder S x.chr I := by
  classical
  let q := Ideal.Quotient.mk I
  have unitI : ∀ {a c : R}, IsUnit a → c - a ∈ I → IsUnit c := fun {a c} ha hc => by
    obtain ⟨u, rfl⟩ := ha
    have h1 : (↑u⁻¹ : R) * (c - u) ∈ Ideal.jacobson ⊥ := HenselianRing.jac (I.mul_mem_left _ hc)
    have h2 := Ideal.mem_jacobson_bot.1 h1 1
    rw [mul_one, mul_sub, Units.inv_mul, sub_add_cancel] at h2
    simpa using h2
  have ex : ∀ w ∈ S.primes, Deep w → ∃ r : Fin (n + 1) → R, (∀ i, r i - (P.map f).χ i (frob w) ∈ I) ∧
      ((P.map f).mat (frob w)).charpoly = ∏ i, (X - C (r i)) := by
    intro w hw hdw
    let χ : Fin (n + 1) → R := fun i => (P.map f).χ i (frob w)
    let c := ((P.map f).mat (frob w)).charpoly
    have hc : c.map q = (∏ i, (X - C (χ i))).map q := by
      show ((P.map f).mat (frob w)).charpoly.map q = _
      rw [← Matrix.charpoly_map, ← GPt.mat_map, charpoly_zero (funext fun k => Ideal.Quotient.eq_zero_iff_mem.2 (ht k))]
      simp [Polynomial.map_prod, χ]
    have hroot : ∀ i, ∃ a, c.IsRoot a ∧ a - χ i ∈ I := fun i => by
      refine HenselianRing.is_henselian c (Matrix.charpoly_monic _) (χ i) ?_ ?_
      · rw [← Ideal.Quotient.eq_zero_iff_mem]
        show q (c.eval (χ i)) = 0
        rw [← eval_map_apply, hc, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
      · show IsUnit (q (c.derivative.eval (χ i)))
        rw [← eval_map_apply, ← derivative_map, hc, derivative_map, eval_map_apply, derivative_prod_finset, eval_finsetSum,
          Finset.sum_eq_single i]
        · simp only [eval_mul, eval_prod, derivative_sub, derivative_X, derivative_C, sub_zero, eval_one, mul_one, eval_sub,
            eval_X, eval_C]
          exact IsUnit.map q (IsUnit.prod_iff.2 fun l hl => hd w hw hdw (Finset.ne_of_mem_erase hl).symm)
        · intro l _ hl
          rw [eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hl.symm, Finset.mem_univ i⟩) (by simp), zero_mul]
        · simp
    choose r hr hrI using hroot
    refine ⟨r, hrI, ?_⟩
    rcases subsingleton_or_nontrivial R with _ | _
    · exact Subsingleton.elim _ _
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _) (Matrix.charpoly_monic _)
      (Fintype.prod_dvd_of_coprime (fun i l hil => isCoprime_X_sub_C_of_isUnit_sub ?_) fun i => dvd_iff_isRoot.2 (hr i)) ?_
    · refine unitI (hd w hw hdw hil) ?_
      have := I.sub_mem (hrI i) (hrI l)
      convert this using 1
      simp only [χ]; ring
    · rw [Matrix.charpoly_natDegree_eq_dim, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
      simp
  choose r₀ hr0 hr1 using ex
  let r : F.Prime → Fin (n + 1) → R := fun w => if hw : w ∈ S.primes ∧ Deep w then r₀ w hw.1 hw.2 else fun _ => 1
  obtain ⟨x, ⟨hx, hxr⟩, uniq⟩ := existsUnique_torus h hS ι f r fun w hw hd => by simp only [r, dif_pos (And.intro hw hd)]; exact hr1 w hw hd
  refine ⟨x, ⟨hx, fun w hw hdw i => by rw [hxr w hw hdw i]; simp only [r, dif_pos (And.intro hw hdw)]; exact hr0 w hw hdw i⟩, ?_⟩
  rintro y ⟨hy, hyI⟩
  refine uniq y ⟨hy, fun w hw hdw i => ?_⟩
  let s : R := (y.chr (S.emb i (S.loc w.place (frob w))) : R)
  show s = r w i
  have e := congrArg (Polynomial.eval s) ((hr1 w hw hdw).symm.trans ((toTorus_chars h.p_mem hy).1.roots w hw hdw))
  simp only [eval_prod, eval_sub, eval_X, eval_C] at e
  have e0 := e.trans (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self s))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), IsUnit.mul_left_eq_zero, sub_eq_zero] at e0
  · simp only [r, dif_pos (And.intro hw hdw)]; exact e0
  refine IsUnit.prod_iff.2 fun l hl => unitI (hd w hw hdw (Finset.ne_of_mem_erase hl).symm) ?_
  have := I.sub_mem (hyI w hw hdw i) (hr0 w hw hdw l)
  convert this using 1
  simp [s]; ring

theorem twistedMul_zero_diag_eq_mul {m : ℕ} {B : Type} [CommRing B] (x y : Mat m B) (i : Fin (m + 1)) :
    triangularAlgebraMul (0 : Fin m → B) x y i i = x i i * y i i := by
  have hw : ∀ a : Fin (m + 1), a ≠ i → wt (0 : Fin m → B) i a * wt (0 : Fin m → B) a i = 0 := fun a ha => by
    rcases lt_or_gt_of_ne ha with h | h
    · rw [wt_zero h, zero_mul]
    · rw [wt_zero h, mul_zero]
  have e := congrFun (congrFun (toMat_orderMul (0 : Fin m → B) x y) i) i
  rw [toMat_apply, Matrix.mul_apply, Finset.sum_eq_single i] at e
  · simpa [toMat_apply, wt_of_le] using e
  · intro a _ ha
    rw [toMat_apply, toMat_apply, mul_mul_mul_comm, hw a ha, zero_mul]
  · simp

theorem opow_diag_zero {m : ℕ} {B : Type} [CommRing B] (y : Mat m B) (k : ℕ) (i : Fin (m + 1)) :
    opow (0 : Fin m → B) y k i i = y i i ^ k := by
  induction k with
  | zero => simp [opow]
  | succ k ih => rw [opow_succ, twistedMul_zero_diag_eq_mul, ih, pow_succ]

theorem orderPolyShift_diag_zero {m : ℕ} {B : Type} [CommRing B] (η : Fin (m + 1) → B) (y : Mat m B) (i : Fin (m + 1)) :
    orderPolyShift (0 : Fin m → B) η y i i = ∑ a, η a * (y i i - 1) ^ a.1 := by
  simp [orderPolyShift, Matrix.sum_apply, opow_diag_zero]

theorem toMat_opow {m : ℕ} {B : Type} [CommRing B] (t : Fin m → B) (y : Mat m B) (k : ℕ) :
    toMat t (opow t y k) = toMat t y ^ k := by
  induction k with
  | zero => simp [opow]
  | succ k ih => rw [opow_succ, toMat_orderMul, ih, pow_succ]

theorem toMat_one_add_orderPolyShift {m : ℕ} {B : Type} [CommRing B] (t : Fin m → B) (η : Fin (m + 1) → B) (y : Mat m B) :
    toMat t (1 + orderPolyShift t η y) = 1 + ∑ a, η a • (toMat t y - 1) ^ a.1 := by
  show toMatLin t (1 + orderPolyShift t η y) = 1 + ∑ a, η a • (toMatLin t y - 1) ^ a.1
  have h1 : toMatLin t (1 : Mat m B) = 1 := toMat_one t
  simp only [orderPolyShift, map_add, map_sum, map_smul, h1]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => congrArg _ ?_)
  show toMat t (opow t (y - 1) a.1) = _
  rw [toMat_opow]
  congr 1
  show toMatLin t (y - 1) = toMatLin t y - 1
  rw [map_sub, h1]

theorem δ_zero {P : GPt F n A} (h0 : P.t = 0) {v : F.Prime} (hu : IsUni (!up v) (P.k v)) (g : F.G) (i : Fin (n + 1)) :
    P.δ v i g = P.χ i g := by
  have e := congrArg (fun e : El n A => e.y i i) (hu.uconj_one P.t)
  simp only [GPt.δ, GPt.loc, GPt.χ, unipotentConj, groupMul_y_eq_algebraMul, h0, twistedMul_zero_diag_eq_mul, hu.2, mul_one, El.one_y, Matrix.one_apply_eq] at e ⊢
  rw [e, one_mul]

theorem det_mat_wild (h : IsLocPt b S P) {v : F.Prime} (hv : Wild v) {g : F.G} (hg : g ∈ Dec v) :
    (P.mat g).det = ∏ i, P.δ v i g := by
  have e := det_eq_prod _ _ (charpoly_tri P.t (h.tri v hv g hg))
  have e1 := congrArg (fun e : El n A => (toMat P.t e.y).det) ((h.uni v).uconj_one P.t)
  simp only [GPt.loc, GPt.δ, GPt.mat, unipotentConj, groupMul_y_eq_algebraMul, toMat_orderMul, Matrix.det_mul, El.one_y, toMat_one, Matrix.det_one, mul_one] at e e1 ⊢
  rw [← e, mul_right_comm, e1, one_mul]

theorem hom_ext_of_decomposition_groups {M : Type} [CommGroup M] (T : F.Lev) (u u' : T.H →* M)
    (h : ∀ v ∈ T.primes, ∀ g ∈ Dec v, u (T.loc v.place g) = u' (T.loc v.place g)) : u = u' := by
  ext a
  rw [prod_incl T a, map_prod, map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨y, hy⟩ := toCl_surjective _ _ (T.proj v a)
  have hg : (⟨(y : 𝔾 p), y.2.2⟩ : F.G) ∈ Dec v.1 := Subgroup.mem_subgroupOf.2 y.2.1
  have := h v.1 v.2 _ hg
  rw [loc_dec T v.1 hg, cl, dif_pos y.2, hy] at this
  exact this

theorem sum_emb {M : Type} [CommRing M] (χ : Fin (n + 1) → F.G →* Mˣ) (i : Fin (n + 1)) (a : S.H) :
    S.sum χ (S.emb i a) = S.desc (χ i) (S.art a) := by
  classical
  show (∏ l, _ : S.Tor (n + 1) →* Mˣ) _ = _
  rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single i]
  · show S.desc (χ i) (S.art ((Pi.mulSingle i a : Fin (n + 1) → S.H) i)) = _
    rw [Pi.mulSingle_eq_same]
  · intro l _ hl
    show S.desc (χ l) (S.art ((Pi.mulSingle i a : Fin (n + 1) → S.H) l)) = _
    rw [Pi.mulSingle_eq_of_ne hl, map_one, map_one]
  · simp

theorem ev_y (h : IsLocPt b S P) (k : ℕ) :
    ∀ᶠ g in nhds (1 : F.G), (((P.map (Ideal.Quotient.mk (maximalIdeal A ^ k))).x g).y) = 1 := by
  have ev : ∀ᶠ g in nhds (1 : F.G), ∀ a c, (P.x g).y a c - (P.x 1).y a c ∈ maximalIdeal A ^ k := by
    simp only [Filter.eventually_all]
    intro a c
    obtain ⟨N, -, -, H⟩ := h.cont_y a c
    filter_upwards [H k 1] with g hg
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at hg
    exact (Submodule.smul_le.2 fun u hu w _ => Ideal.mul_mem_right w _ hu) hg
  filter_upwards [ev] with g hg
  refine Matrix.ext fun a c => ?_
  have := Ideal.Quotient.eq.2 (hg a c)
  rw [h.one, El.one_y] at this
  simpa [Matrix.one_apply, apply_ite (Ideal.Quotient.mk (maximalIdeal A ^ k))] using this

theorem has_of_y (h : IsLocPt b S P) (χ : F.G →* Aˣ) (val : Mat n A → A) (hval : ∀ g, (χ g : A) = val (P.x g).y)
    (h1 : val 1 = 1) (hmap : ∀ (J : Ideal A) (y : Mat n A), y.map (Ideal.Quotient.mk J) = 1 → val y - 1 ∈ J) :
    S.Has χ ∧ ∀ g, (χ g : A) - 1 ∈ maximalIdeal A := by
  have m : ∀ g, (χ g : A) - 1 ∈ maximalIdeal A := fun g => by
    rw [hval]
    refine hmap _ _ (Matrix.ext fun a c => ?_)
    have := Ideal.Quotient.eq_zero_iff_mem.2 ((mem_maximalIdeal _).2 (h.mem (.y g a c)))
    simp [Frame.o, GPt.coord, sub_eq_zero] at this
    simpa [Matrix.one_apply, apply_ite (Ideal.Quotient.mk (maximalIdeal A))] using this
  have hopen : ∀ k, IsOpen (modKer χ (maximalIdeal A ^ k) : Set F.G) := fun k => by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    filter_upwards [ev_y h k] with g hg
    rw [SetLike.mem_coe, mem_modKer, hval]
    exact hmap _ _ hg
  refine ⟨fun g hg => kills_clKer (maximalIdeal A) ((mem_maximalIdeal _).2 h.p_mem) χ m hopen
    (fun w hw g hg => Units.ext ?_) hg, m⟩
  rw [hval, h.unr _ ⟨w, hw, hg⟩, El.one_y, h1]; rfl

theorem desc_art_loc {χ : F.G →* Aˣ} (hχ : S.Has χ) {v : F.Prime} (hv : v ∈ S.primes) {g : F.G} (hg : g ∈ Dec v) :
    S.desc χ (S.art (S.loc v.place g)) = χ g := by
  classical
  have e : S.art (S.loc v.place g) = cl F.G S.set (g : 𝔾 p) := by
    rw [loc_dec S v hg]
    simp only [Fld.Lev.art, Fld.Lev.lift]
    let z := S.incl v (cl v.D Set.univ (g : 𝔾 p))
    let ev : (S.H →ₜ* S.LevelClassGroup) →* S.LevelClassGroup := { toFun := fun f => f z, map_one' := rfl, map_mul' := fun _ _ => rfl }
    show ev (∏ u : S.primes, _) = _
    rw [map_prod, Finset.prod_eq_single (⟨v, hv⟩ : S.primes)]
    · have hz : S.proj (⟨v, hv⟩ : S.primes) z = cl v.D Set.univ (g : 𝔾 p) :=
        (proj_incl S ⟨v, hv⟩ ⟨v, hv⟩ _).trans (Pi.mulSingle_eq_same _ _)
      exact (congrArg _ hz).trans (Cl.map_cl inf_le_right (Set.subset_univ _) ⟨Subgroup.mem_subgroupOf.1 hg, g.2⟩)
    · intro u _ hu
      have hz : S.proj u z = 1 := (proj_incl S ⟨v, hv⟩ u _).trans (Pi.mulSingle_eq_of_ne hu _)
      exact (congrArg _ hz).trans (map_one _)
    · simp
  rw [e]
  refine (DFunLike.congr_fun (show S.desc χ = _ from dif_pos hχ) _).trans ?_
  rw [cl, dif_pos g.2]
  rfl

theorem χ_mul_zero (h : IsLocPt b S P) (h0 : P.t = 0) (i : Fin (n + 1)) (g g' : F.G) : P.χ i (g * g') = P.χ i g * P.χ i g' := by
  simp only [GPt.χ, h.mul, groupMul_y_eq_algebraMul, h0]
  exact twistedMul_zero_diag_eq_mul _ _ i

theorem toTorus_sum (h : IsLocPt b S P) (hS : S.IsDeep) (ι : O →+* A) (h0 : P.t = 0) (χ : Fin (n + 1) → F.G →* Aˣ)
    (hχ : ∀ i g, χ i g = P.χ i g) :
    (∀ i, S.Has (χ i)) ∧ P.ToTorus b S ι (.id A) (Pt.ofChr ι (S.sum χ)) ∧ P.InOrder S (S.sum χ) ⊥ := by
  classical
  have hh : ∀ i, S.Has (χ i) ∧ ∀ g, (χ i g : A) - 1 ∈ maximalIdeal A := fun i =>
    has_of_y h (χ i) (fun y => y i i) (hχ i) (Matrix.one_apply_eq i) fun J y e => by
      have := congrFun (congrFun e i) i
      rw [Matrix.map_apply, Matrix.one_apply_eq, ← map_one (Ideal.Quotient.mk J)] at this
      exact Ideal.Quotient.eq.1 this
  have val : ∀ {v : F.Prime}, v ∈ S.primes → ∀ {g}, g ∈ Dec v → ∀ i, S.sum χ (S.emb i (S.loc v.place g)) = χ i g := by
    intro v hv g hg i
    rw [sum_emb, desc_art_loc (hh i).1 hv hg]
  have m : ∀ a, (S.sum χ a : A) - 1 ∈ maximalIdeal A := fun a => by
    rw [← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
    show ((Units.map (residue A).toMonoidHom).comp (S.sum χ) a : ResidueField A) = 1
    suffices (Units.map (residue A).toMonoidHom).comp (S.sum χ) = 1 by rw [this]; rfl
    refine tor_ext S _ _ fun v hv g hg i => Units.ext ?_
    show residue A (S.sum χ (S.emb i (S.loc v.place g)) : A) = 1
    rw [val hv hg, ← sub_eq_zero, ← map_one (residue A), ← map_sub, residue_eq_zero_iff]
    exact (hh i).2 g
  have hc : P.HasChars b S (S.sum χ) := by
    refine ⟨fun v hv g hg i => ?_, fun w hw hd => ?_, fun w hw hd i => ?_⟩
    · rw [val (hv.mem S) hg, hχ]
      exact (δ_zero h0 (h.uni v) g i).symm
    · simp only [val hw frob_dec, hχ]
      exact charpoly_zero h0 _
    · rw [val hw (tau_mem hd.not_wild), val hw frob_dec, hχ, hχ]
      have e := congrFun (congrFun (h.chart w hd) i) i
      rw [Matrix.add_apply, Matrix.one_apply_eq, h0, orderPolyShift_diag_zero] at e
      refine e.trans (congrArg _ (Finset.sum_congr rfl fun a _ => ?_))
      have hpow : ∀ k : ℕ, P.χ i (frob w ^ k) = P.χ i (frob w) ^ k := fun k => by
        simp only [← hχ, map_pow, Units.val_pow_eq_pow_val]
      rw [← hpow]; rfl
  refine ⟨fun i => (hh i).1, ⟨A, _, inferInstance, .id A, .id A, S.sum χ, Module.Finite.self A, rfl, ?_, m, ?_⟩, fun w hw hd i => ?_⟩
  · exact hc
  · rw [RingHom.id_comp, Pt.map_id]
  · rw [val hw frob_dec, hχ, sub_self]; exact Ideal.zero_mem _

theorem torus_det (h : IsLocPt b S P) (hS : S.IsDeep) (hx : P.ToTorus b S ι f x) :
    ArtinAllFields.tors O _ ≤ RingHom.ker x ∧ ∀ a ∈ S.U, x.chr (fun _ => a) = 1 := by
  classical
  obtain ⟨B, _, _, j, g, δ, jfin, rfl, hδ, m, rfl⟩ := hx
  have hl := isLocalHom_of_integral jfin.to_isIntegral
  have h' : IsLocPt b S (P.map j) := h.map j
  have hp : (p : B) ∈ maximalIdeal B := (mem_maximalIdeal _).2 h'.p_mem
  suffices hh : (∀ a, IsOfFinOrder a → δ a = 1) ∧ ∀ a ∈ S.U, δ (fun _ => a) = 1 by
    refine ⟨(Pt.augIdeal_le_ker _).2 fun a ha => Units.ext ?_, fun a ha => Units.ext ?_⟩
    · rw [chr_map_ofChr hp _ δ m, hh.1 a ha]; simp
    · rw [chr_map_ofChr hp _ δ m, hh.2 a ha]; simp
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [prod_emb S a, map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    have hai : IsOfFinOrder (a i) := (Pi.evalMonoidHom (fun _ : Fin (n + 1) => S.H) i).isOfFinOrder ha
    rw [prod_incl S (a i), map_prod, map_prod]
    refine Finset.prod_eq_one fun v _ => ?_
    have hav : IsOfFinOrder (S.proj v (a i)) := (S.proj v).toMonoidHom.isOfFinOrder hai
    rcases wild_or_deep hS v.2 with hw | hd
    · obtain ⟨y, hy⟩ := toCl_surjective _ _ (S.proj v (a i))
      let g' : F.G := ⟨(y : 𝔾 p), y.2.2⟩
      have hg' : g' ∈ Dec v.1 := Subgroup.mem_subgroupOf.2 y.2.1
      have ec : cl v.1.D Set.univ (g' : 𝔾 p) = S.proj v (a i) := by rw [cl, dif_pos y.2, ← hy]
      refine Units.ext ?_
      rw [← ec, ← loc_dec S v.1 hg', hδ.wild v.1 hw g' hg' i]
      exact (h'.tors v.1 hw g' ⟨hg', ec.symm ▸ hav⟩).1 i
    · rw [torsionFree_deep hd _ hav, map_one, map_one, map_one]
  · let P' := P.map j
    have hdet : ∀ y : F.G, (P'.mat y).det - 1 ∈ maximalIdeal B := fun y => by
      rw [← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero, RingHom.map_det, RingHom.mapMatrix_apply, ← GPt.mat_map, GPt.mat,
        residue_x h', toMat_one, Matrix.det_one]
    have unit : ∀ y : F.G, IsUnit (P'.mat y).det := fun y => not_not.1 fun hn => by
      have := sub_mem ((mem_maximalIdeal _).2 hn) (hdet y)
      rw [sub_sub_cancel] at this
      exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).2 this)
    have mat_mul : ∀ y z, P'.mat (y * z) = P'.mat y * P'.mat z := fun y z => by
      rw [GPt.mat, show P'.x (y * z) = _ from h'.mul y z, groupMul_y_eq_algebraMul, toMat_orderMul]; rfl
    have mat_one : P'.mat 1 = 1 := by rw [GPt.mat, show P'.x 1 = 1 from h'.one, El.one_y, toMat_one]
    let ξ : F.G →* Bˣ := .mk' (fun y => (unit y).unit) fun y z => Units.ext (by
      show (P'.mat (y * z)).det = _; rw [mat_mul, Matrix.det_mul]; rfl)
    have hξ : S.Has ξ := (has_of_y h' ξ (fun y => (toMat P'.t y).det) (fun y => rfl) (by simp) fun J y e => by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero, RingHom.map_det, RingHom.mapMatrix_apply, map_toMat, e,
        toMat_one, Matrix.det_one]).1
    let η : S.H →* Bˣ := ∏ i, δ.comp (S.emb i).toMonoidHom
    have key : η = (S.desc ξ).comp S.art.toMonoidHom := by
      refine hom_ext_of_decomposition_groups S _ _ fun v hv y hy => ?_
      show η (S.loc v.place y) = S.desc ξ (S.art (S.loc v.place y))
      rw [desc_art_loc hξ hv hy]
      rcases wild_or_deep hS hv with hw | hd
      · refine Units.ext ?_
        show ((∏ i, δ.comp (S.emb i).toMonoidHom) (S.loc v.place y) : B) = (P'.mat y).det
        rw [MonoidHom.finsetProd_apply, Units.coe_prod, det_mat_wild h' hw hy]
        exact Finset.prod_congr rfl fun i _ => hδ.wild v hw y hy i
      · let κ : v.H →* Bˣ := η.comp (S.incl v).toMonoidHom
        let κ' : v.H →* Bˣ := ((S.desc ξ).comp S.art.toMonoidHom).comp (S.incl v).toMonoidHom
        have mη : ∀ z, (η z : B) - 1 ∈ maximalIdeal B := fun z => by
          rw [← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
          show residue B ((∏ i, δ.comp (S.emb i).toMonoidHom) z : Bˣ) = 1
          rw [MonoidHom.finsetProd_apply, Units.coe_prod, map_prod]
          refine Finset.prod_eq_one fun i _ => ?_
          rw [← sub_eq_zero, ← map_one (residue B), ← map_sub, residue_eq_zero_iff]
          exact m _
        have hroots := hδ.roots v hv hd
        have ef : η (S.loc v.place (frob v)) = ξ (frob v) := Units.ext (by
          show ((∏ i, δ.comp (S.emb i).toMonoidHom) (S.loc v.place (frob v)) : B) = (P'.mat (frob v)).det
          rw [MonoidHom.finsetProd_apply, Units.coe_prod, det_eq_prod _ _ hroots]; rfl)
        have et : η (S.loc v.place (tau v)) = ξ (tau v) := Units.ext (by
          show ((∏ i, δ.comp (S.emb i).toMonoidHom) (S.loc v.place (tau v)) : B) = (P'.mat (tau v)).det
          rw [MonoidHom.finsetProd_apply, Units.coe_prod]
          let qq : B[X] := 1 + ∑ a, C (P'.η v a) * (X ^ b.deg v - 1) ^ a.1
          have hτ : P'.mat (tau v) = aeval (P'.mat (frob v)) qq := by
            have hp : ∀ k : ℕ, P'.mat (frob v ^ k) = P'.mat (frob v) ^ k := fun k => by
              induction k with
              | zero => rw [pow_zero, pow_zero, mat_one]
              | succ k ih => rw [pow_succ, pow_succ, mat_mul, ih]
            rw [show P'.mat (tau v) = toMat P'.t (P'.x (tau v)).y from rfl, h'.chart v hd, toMat_one_add_orderPolyShift,
              show toMat P'.t (P'.x (frob v ^ b.deg v)).y = P'.mat (frob v) ^ b.deg v from hp _]
            simp [qq, map_sum, Algebra.smul_def]
            rfl
          rw [hτ, det_aeval _ _ hroots]
          refine Finset.prod_congr rfl fun i _ => ?_
          refine (hδ.chart v hv hd i).trans ?_
          simp [qq, eval_finsetSum]; rfl)
        have ext1 := hom_ext_deep hd (maximalIdeal B) hp κ κ' (fun _ => mη _)
          (fun z => by
            show (S.desc ξ (S.art (S.incl v z)) : B) - 1 ∈ _
            obtain ⟨z, rfl⟩ := toCl_surjective _ _ z
            have hz : (⟨(z : 𝔾 p), z.2.2⟩ : F.G) ∈ Dec v := Subgroup.mem_subgroupOf.2 z.2.1
            have := desc_art_loc hξ hv hz
            rw [loc_dec S v hz, cl, dif_pos z.2] at this
            rw [this]; exact hdet _)
          (by show η (S.incl v _) = S.desc ξ (S.art (S.incl v _))
              rw [← loc_dec S v (tau_mem hd.not_wild), desc_art_loc hξ hv (tau_mem hd.not_wild)]; exact et)
          (by show η (S.incl v _) = S.desc ξ (S.art (S.incl v _))
              rw [← loc_dec S v frob_dec, desc_art_loc hξ hv frob_dec]; exact ef)
        have := DFunLike.congr_fun ext1 (cl v.D Set.univ (y : 𝔾 p))
        rw [← desc_art_loc hξ hv hy, loc_dec S v hy]
        exact this
    have h1 : δ (fun _ => a) = η a := by
      show _ = (∏ i, δ.comp (S.emb i).toMonoidHom) a
      rw [prod_emb S (fun _ => a), map_prod, MonoidHom.finsetProd_apply]; rfl
    rw [h1, key]
    show S.desc ξ (S.art a) = 1
    rw [show S.art a = 1 from ha, map_one]

end ArtinAllFieldsProofs.YTorus1
