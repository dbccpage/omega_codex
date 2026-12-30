import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.PowerSeriesCriterion
section

open scoped TensorProduct Matrix Classical

namespace PadicHodge
noncomputable section
theorem tup_Dm_eq_pm_mul_diagonal {T : Type} [CommRing T] {n N : ℕ} (c : Equiv.Perm (Fin n)) (w : Fin N → Equiv.Perm (Fin n))
    (v : Fin n → T) (d : Fin N → T) (a : Fin N → ℕ) :
    tup (fun i => pm T ((Fin.cons c w : Fin (N + 1) → _) i)⁻¹ * pm T ((Fin.snoc w 1 : Fin (N + 1) → _) i) *
      if i = Fin.last N then Matrix.diagonal v else 1) (fun i => Dm n (d i) (a i)) =
    pm T c⁻¹ * Matrix.diagonal fun l => (∏ i, if ((w i)⁻¹ l).val < a i then d i else 1) * v l := by
  induction N generalizing c with
  | zero =>
    rw [tup_fin_one_eq_apply_zero, if_pos (show (0 : Fin (0 + 1)) = Fin.last 0 from rfl)]
    simp [Fin.snoc_zero, pm_one]
  | succ N ih =>
    rw [tupleProduct_succ]
    simp only [cons_succ', snoc_succ', ← Fin.succ_last, Fin.succ_inj]
    rw [ih, if_neg (Fin.succ_ne_zero _).symm, Fin.cons_zero,
      show (0 : Fin (N + 2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc, Matrix.mul_one, Dm,
      Matrix.mul_assoc (pm T c⁻¹), permMatrix_mul_diagonal]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (pm T (w 0)), ← permMatrix_map_mul₂, mul_inv_cancel, pm_one, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    simp only [Fin.prod_univ_succ, mul_assoc]

variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n N : ℕ}
theorem cc_xi : WittVector.constantCoeff (xi p) = -pb p := by
  rw [xi, map_sub, map_natCast, CharP.cast_eq_zero, zero_sub]; rfl
theorem φF_eq (X : XiGeneratorFamily E) (st : Fin N → Sg E × ℕ) (x : Cfl p) : (X.sf n st).φF x = x ^ p :=
  RingHom.congr_fun (IsFractionRing.ringHom_ext (A := Fl p) (f1 := (X.sf n st).φF)
    (f2 := frobenius (Cfl p) p) fun a => by simp [SpecialFibreDatum.φF, XiGeneratorFamily.sf, IsFractionRing.map, frobenius_def]) x
theorem eta_cmp (hC : T.Cmp p) (σ : Sg E) : 1 - eS E σ + eS E σ * xiD p _ =
    cmp E hC fun τ => if σ = τ then aD p (xi p) else 1 := by
  rw [← cmp_single hC, xiD, ← jD_aD_eq_rD_iR, ← cmp_const hC, ← map_mul, ← map_one (cmp E hC), ← map_sub, ← map_add]
  congr 1; funext τ
  by_cases h : σ = τ
  · simp [h]
  · simp [h, Pi.single_eq_of_ne' h]
theorem step_prod (hC : T.Cmp p) (X : XiGeneratorFamily E) (s : Fin N → Sg E) (Q : Sg E → Fin N → Prop) :
    Associated (coeffAinfToBdRPlus p _ (algebraMap _ _ (∏ i, if Q (s i) i then X.ξ (s i) else 1)))
      (cmp E hC fun τ => aD p (xi p) ^ (Finset.univ.filter fun i => s i = τ ∧ Q τ i).card) := by
  have : (fun τ => aD p (xi p) ^ (Finset.univ.filter fun i => s i = τ ∧ Q τ i).card) =
      ∏ i, fun τ => if s i = τ ∧ Q τ i then aD p (xi p) else 1 := by
    funext τ; rw [Finset.prod_apply, Finset.prod_ite]; simp
  rw [this, map_prod, map_prod, map_prod]
  refine Associated.prod _ _ _ fun i _ => ?_
  split_ifs with h
  · refine (X.dR _).trans (Associated.of_eq ?_)
    rw [eta_cmp hC]; congr 1; funext τ
    by_cases e : s i = τ
    · subst e; simp [h]
    · simp [e]
  · rw [map_one, map_one, ← map_one (cmp E hC)]
    refine Associated.of_eq (congrArg _ (funext fun τ => ?_))
    by_cases e : s i = τ
    · subst e; simp [h]
    · simp [e]

def PiU (hC : T.Cmp p) (w : Sg E → Equiv.Perm (Fin n)) : GL (Fin n) (BdRPlusWithCoefficients p (OE E)) :=
  Matrix.GeneralLinearGroup.map (cmp E hC).toRingHom
    ⟨Matrix.of fun i j σ => pm _ (w σ) i j, Matrix.of fun i j σ => pm _ (w σ)⁻¹ i j,
      by
        ext i j σ
        simpa [Matrix.mul_apply, Matrix.one_apply, ite_apply, pmU] using
          congrFun (congrFun (pmU (BdRPlus p) (w σ)).val_inv i) j,
      by
        ext i j σ
        simpa [Matrix.mul_apply, Matrix.one_apply, ite_apply, pmU] using
          congrFun (congrFun (pmU (BdRPlus p) (w σ)).inv_val i) j⟩
theorem diagonal_mul_perm_eq_perm_mul_xiDiagonal (hC : T.Cmp p) (w : Sg E → Equiv.Perm (Fin n)) (lam : Sg E → Fin n → ℕ) :
    (Matrix.diagonal fun l => Del (fun σ (_ : Fin 1) => lam σ ((w σ)⁻¹ l)) (AlgHom.id ℤ_[p] (OE E)) 0 0) *
      (PiU hC w).val = (PiU hC w).val * Del lam (AlgHom.id ℤ_[p] (OE E)) := by
  ext i j
  simp only [Del_cmp hC, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
  change _ * cmp E hC _ = cmp E hC _ * _
  rw [← map_mul, ← map_mul]
  congr 1; funext σ
  by_cases h : i = w σ j <;> simp [pm, h]
theorem map_gD_PiU_eq_self (hC : T.Cmp p) (w : Sg E → Equiv.Perm (Fin n)) (g : Γ p)
    (hg : ∀ (σ : Sg E) a, g (σ a) = σ a) : (PiU hC w).val.map (gD _ g) = (PiU hC w).val := by
  ext i j
  change gD _ g (cmp E hC _) = cmp E hC _
  rw [gD_cmp_eq_cmp_galois hC g hg]
  congr 1; funext σ
  simp [pm, apply_ite (σDp g)]
def u1 {T : Type} [CommRing T] (x : GL (Fin 1) T) : Tˣ := Matrix.GeneralLinearGroup.det x
theorem u1_val {T : Type} [CommRing T] (x : GL (Fin 1) T) : (u1 x).val = x.val 0 0 := by simp [u1]
theorem mul_apply_fin_one₂ {T : Type} [CommRing T] (x y : Matrix (Fin 1) (Fin 1) T) : (x * y) 0 0 = x 0 0 * y 0 0 := by
  simp [Matrix.mul_apply]

def Dat.diag (hC : T.Cmp p) (hD : T.DeRhamRingEmbedding p (OE E)) (w : Sg E → Equiv.Perm (Fin n))
    (lam : Sg E → Fin n → ℕ)
    (δ : ∀ l, Dat (fun σ (_ : Fin 1) => lam σ ((w σ)⁻¹ l)) (AlgHom.id ℤ_[p] (OE E))) :
    Dat lam (AlgHom.id ℤ_[p] (OE E)) where
  P := Matrix.diagonal fun l => (δ l).P 0 0
  Q := Matrix.diagonal fun l => (δ l).Q 0 0 * tB p _ ^ (∑ k, (δ k).c - (δ l).c)
  c := ∑ k, (δ k).c
  PQ := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 1; funext l
    rw [← mul_assoc, ← mul_apply_fin_one₂, (δ l).PQ]
    simp [← pow_add, Finset.single_le_sum (f := fun k => (δ k).c) (by simp) (Finset.mem_univ l)]
  A0 := dgU fun l => u1 (δ l).A0
  phi := by
    rw [Matrix.diagonal_map (map_zero _), dgU, Matrix.diagonal_mul_diagonal]
    congr 1; funext l
    rw [u1_val, ← mul_apply_fin_one₂, ← (δ l).phi]; rfl
  sm i j := by
    simp only [dgU, Matrix.diagonal_apply]
    split_ifs
    · rw [u1_val]; exact (δ i).sm 0 0
    · exact ⟨⊤, isOpen_univ, fun g _ => map_zero _⟩
  γ := dgU (fun l => u1 (δ l).γ) * PiU hC w
  M := dgU (fun l => u1 (δ l).M) * PiU hC w
  lat := by
    rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, ← diagonal_mul_perm_eq_perm_mul_xiDiagonal, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← ιH_eq hD, Matrix.diagonal_map (map_zero _), dgU, dgU, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 2; funext l
    rw [u1_val, u1_val, ← mul_apply_fin_one₂, ← (δ l).lat, mul_apply_fin_one₂, ιH_eq]; rfl

theorem rel_diag (B : Bas p) (hF : T.FundamentalExactSequenceAllCoeffs p) (w : Sg E → Equiv.Perm (Fin n)) (lam : Sg E → Fin n → ℕ)
    (δ : ∀ l, Dat (fun σ (_ : Fin 1) => lam σ ((w σ)⁻¹ l)) (AlgHom.id ℤ_[p] (OE E))) (hD) {ρ}
    (ha : IsAttachedToDatum (Dat.diag B.C hD w lam δ) ρ) : ∃ χ H, Crys H (dgL χ) ∧ IsIntegralRepOn H (dgL χ) ∧ Rel ρ (dgL χ) := by
  have hA := (B.N.fin E inferInstance).1
  obtain ⟨κ, m, hi⟩ := interp B (h := le_refl E) inferInstance (Dat.diag B.C hD w lam δ)
  let S := ab (B.M _ hA) hD (hF _ hA)
  obtain ⟨b, hb⟩ := Ab.exists_hasEntriesInLattice (S := S) κ (PiU B.C w).val
  choose δ' H r a1 n1 g1 using fun l => approx B hA (δ l) κ (m - b).toNat
  obtain ⟨U, u1', u2⟩ := exists_open_and (exists_open_fin (fun l g => g ∈ H l)
    fun l => ⟨H l, (g1 l).op, fun _ h => h⟩) (exists_open_subgroup_fix_embeddings E)
  let r' : Γ p → GL (Fin n) (OE E) := fun g => dgU fun l => u1 (r l g)
  have dv : ∀ (s : OE E) g, (∀ l, s ∣ ((r l g).val - 1) 0 0) → ∀ i j, s ∣ ((r' g).val - 1) i j :=
    fun s g h i j => by
      by_cases e : i = j
      · simpa [e, r', dgU, u1_val] using h j
      · simp [e, r', dgU]
  have gd : GalOn (Dat.diag B.C hD w lam δ') U r' := by
    refine ⟨u1', fun a ha b hb => ?_, fun g hg => dv _ g fun l => (g1 l).one g ((u2 g hg).1 l) 0 0,
      fun k => ?_, fun g hg => ?_, fun g hg => ?_, fun g hg => (u2 g hg).2⟩
    · rw [← diagonalUnit_mul]
      refine congrArg dgU (funext fun l => ?_)
      rw [(g1 l).hom a ((u2 a ha).1 l) b ((u2 b hb).1 l), u1, map_mul]; rfl
    · choose V v1 v2 using fun l => (g1 l).cont k
      obtain ⟨V', w1, w2⟩ := exists_open_fin (fun l g => g ∈ V l) fun l => ⟨V l, v1 l, fun _ h => h⟩
      exact ⟨V', w1, fun g a b => dv _ g fun l => v2 l g (w2 g a l) ((u2 g b).1 l) 0 0⟩
    · simp only [Dat.diag, r', dgU, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
      congr 1; funext l
      rw [u1_val]
      exact (mul_apply_fin_one₂ _ _).symm.trans (congrFun (congrFun ((g1 l).inv g ((u2 g hg).1 l)) 0) 0)
    · simp only [Dat.diag, Units.val_mul, Matrix.map_mul, map_gD_PiU_eq_self B.C w g (u2 g hg).2, dgU,
        Matrix.diagonal_map (map_zero _), u1_val]
      congr 2; funext l
      exact congrFun (congrFun ((g1 l).fixγ g ((u2 g hg).1 l)) 0) 0
  obtain ⟨δ₂, H₂, ρ₂, a2, n2, g2, r2⟩ := ha κ m
  have e : toL r' = dgL fun l g => Units.map (OE E).val.toRingHom.toMonoidHom (u1 (r l g)) := by
    funext g; ext i j
    by_cases e : i = j <;> simp [e, toL, r', dgU, dgL]
  refine ⟨_, U, e ▸ (B.R n E E le_rfl lam _ U r' inferInstance gd).1, e ▸ isIntegralRepOn_toAlgClosure _ _, e ▸ r2.trans
    (hi _ _ _ _ _ _ a2 (by simp only [Dat.diag, a1]) n2 (fun i j => ?_) g2 gd)⟩
  simp only [Dat.diag, Units.val_mul, ← Matrix.sub_mul, ← mem_GD_natCast_iff_SmD hD]
  refine (Ab.HasEntriesInLattice.mul (S := S) (a := (m - b).toNat) (fun i j => ?_) hb).mono le_rfl (by omega) i j
  by_cases e : i = j
  · simpa [e, dgU, u1_val, S, ab] using (mem_GD_natCast_iff_SmD hD _ _ _).2 (n1 j 0 0)
  · simpa [e, dgU] using zero_mem _

end
end PadicHodge
end
section

open scoped TensorProduct Matrix Classical
open Ideal

namespace PadicHodge
noncomputable section
section abs
variable {T V J : Type} [CommRing T] [CommRing V] {n : ℕ}
theorem GL_inv_mem (S : Subring T) (S3 : ∀ u : Tˣ, u.val ∈ S → u⁻¹.val ∈ S) (q : GL (Fin n) T)
    (hS : ∀ i j, q.val i j ∈ S) (i j) : q⁻¹.val i j ∈ S := by
  obtain ⟨d, hd⟩ := Matrix.isUnits_det_units q
  let q' : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => ⟨_, hS i j⟩
  have e5 : q.val = S.subtype.mapMatrix q' := rfl
  rw [Matrix.coe_units_inv, Matrix.inv_def, ← hd, Ring.inverse_unit, Matrix.smul_apply]
  refine mul_mem (S3 d ?_) ?_
  · rw [hd, e5, ← RingHom.map_det]; exact q'.det.2
  · rw [e5, ← RingHom.map_adjugate]; exact (q'.adjugate i j).2
theorem GL_of_red' (f : J → T →+* V) (hU : ∀ r, (∀ ψ, IsUnit (f ψ r)) → IsUnit r)
    (r : Matrix (Fin n) (Fin n) T) (z : J → GL (Fin n) V)
    (h : ∀ ψ i j, f ψ (r i j) = (z ψ).val i j) : ∃ g : GL (Fin n) T, g.val = r ∧
      ∀ ψ, Matrix.GeneralLinearGroup.map (f ψ) g = z ψ := by
  obtain ⟨q, hq⟩ : IsUnit r := (Matrix.isUnit_iff_isUnit_det _).2 (hU _
    fun ψ => by
      rw [RingHom.map_det, show (f ψ).mapMatrix r = (z ψ).val from Matrix.ext fun i j => h ψ i j]
      exact Matrix.isUnits_det_units _)
  exact ⟨q, hq, fun ψ => Units.ext (Matrix.ext fun i j => by rw [← h, ← hq]; rfl)⟩
theorem lift_par' [IsDomain V] (f : J → T →+* V) (hU : ∀ r, (∀ ψ, IsUnit (f ψ r)) → IsUnit r)
    (S : Subring T) (hs : ∀ b : J → V, ∃ r ∈ S, ∀ ψ, f ψ r = b ψ) (ξ : T) (h1 : ξ ∈ S)
    (h0 : ∀ ψ, f ψ ξ ≠ 0) (a : ℕ) (q q' : J → GL (Fin n) V)
    (h : ∀ ψ, (q' ψ).val * Dm n (f ψ ξ) a = Dm n (f ψ ξ) a * (q ψ).val) :
    ∃ Q Q' : GL (Fin n) T, (∀ i j, Q.val i j ∈ S) ∧ (∀ i j, Q'.val i j ∈ S) ∧
      (∀ ψ, Matrix.GeneralLinearGroup.map (f ψ) Q = q ψ) ∧
      (∀ ψ, Matrix.GeneralLinearGroup.map (f ψ) Q' = q' ψ) ∧
      Q'.val * Dm n ξ a = Dm n ξ a * Q.val := by
  choose y y1 y2 using fun i j : Fin n => hs fun ψ =>
    if ¬ i.val < a ∧ j.val < a then (q' ψ).val i j else (q ψ).val i j
  have h' : ∀ ψ i j, (q' ψ).val i j * (if j.val < a then f ψ ξ else 1) =
      (if i.val < a then f ψ ξ else 1) * (q ψ).val i j := fun ψ i j => by
    simpa only [Dm, Matrix.mul_diagonal, Matrix.diagonal_mul] using congrFun (congrFun (h ψ) i) j
  obtain ⟨Q, g1, g2⟩ := GL_of_red' f hU (Matrix.of fun i j =>
    if ¬ i.val < a ∧ j.val < a then ξ * y i j else y i j) q fun ψ i j => by
      have := h' ψ i j
      by_cases hi : i.val < a <;> by_cases hj : j.val < a <;> 
        simp only [hi, hj, y2, Matrix.of_apply, if_true, if_false, not_true, not_false_iff, and_true,
          and_false, map_mul, mul_one, one_mul, and_self] at this ⊢
      rw [← this, mul_comm]
  obtain ⟨Q', k1, k2⟩ := GL_of_red' f hU (Matrix.of fun i j =>
    if i.val < a ∧ ¬ j.val < a then ξ * y i j else y i j) q' fun ψ i j => by
      have := h' ψ i j
      by_cases hi : i.val < a <;> by_cases hj : j.val < a <;>
        simp only [hi, hj, y2, Matrix.of_apply, if_true, if_false, not_true, not_false_iff, and_true,
          and_false, map_mul, mul_one, one_mul, and_self] at this ⊢
      · exact (mul_left_cancel₀ (h0 ψ) (by rw [← this, mul_comm])).symm
      · exact this.symm
      · exact this.symm
  refine ⟨Q, Q', fun i j => ?_, fun i j => ?_, g2, k2, ?_⟩
  · rw [g1, Matrix.of_apply]; split_ifs; exacts [mul_mem h1 (y1 i j), y1 i j]
  · rw [k1, Matrix.of_apply]; split_ifs; exacts [mul_mem h1 (y1 i j), y1 i j]
  · rw [g1, k1]
    ext1 i j
    by_cases hi : i.val < a <;> by_cases hj : j.val < a <;> 
      simp only [Dm, hi, hj, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, if_true, if_false,
        not_true, not_false_iff, and_true, and_false, mul_one, and_self, mul_comm]
theorem exact_conj {D : Type} [CommRing D] (f : T →+* D) (c e : GL (Fin n) T) (𝒜 : Matrix (Fin n) (Fin n) T)
    (Δ : Matrix (Fin n) (Fin n) D) (h : ∃ H H' : GL (Fin n) D, 𝒜.map f = H.val * Δ * H'.val) :
    ∃ H H' : GL (Fin n) D, (c.val * 𝒜 * e.val).map f = H.val * Δ * H'.val := by
  obtain ⟨H, H', h⟩ := h
  refine ⟨Matrix.GeneralLinearGroup.map f c * H, H' * Matrix.GeneralLinearGroup.map f e, ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul, h]
  simp only [Units.val_mul, Matrix.mul_assoc]; rfl
end abs

variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n N : ℕ}

def DiagonalPointSubgroup (g : GL (Fin n) (IntegersTensorAinf E)) : Prop := ∀ a b, Nice (g.val a b)
theorem DiagonalPointSubgroup.mul (hT : T.CoeffAinfFacts p) {g h : GL (Fin n) (IntegersTensorAinf E)} (a : DiagonalPointSubgroup g) (b : DiagonalPointSubgroup h) : DiagonalPointSubgroup (g * h) := by
  obtain ⟨S, S1, -⟩ := hT.nice E inferInstance
  intro i j
  rw [← S1, Units.val_mul, Matrix.mul_apply]
  exact sum_mem fun l _ => mul_mem ((S1 _).2 (a i l)) ((S1 _).2 (b l j))
theorem DiagonalPointSubgroup.inv (hT : T.CoeffAinfFacts p) {q : GL (Fin n) (IntegersTensorAinf E)} (a : DiagonalPointSubgroup q) : DiagonalPointSubgroup q⁻¹ := by
  obtain ⟨S, S1, -, S3, -⟩ := hT.nice E inferInstance
  exact fun i j => (S1 _).1 (GL_inv_mem S.toSubring S3 q (fun i j => (S1 _).2 (a i j)) i j)
theorem GL_of_red (hT : T.CoeffAinfFacts p) (r : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (z : SpecialFibreComponents E → GL (Fin n) (Fl p))
    (h : ∀ (ψ : SpecialFibreComponents E) i j, red ψ (r i j) = (z ψ).val i j) : ∃ g : GL (Fin n) (IntegersTensorAinf E), g.val = r ∧
      ∀ ψ : SpecialFibreComponents E, Matrix.GeneralLinearGroup.map (red ψ).toRingHom g = z ψ :=
  GL_of_red' (fun ψ : SpecialFibreComponents E => (red ψ).toRingHom) (hT.unit E inferInstance) r z h
theorem niceGL_lift (hT : T.CoeffAinfFacts p) (z : SpecialFibreComponents E → GL (Fin n) (Fl p)) : ∃ g : GL (Fin n) (IntegersTensorAinf E), DiagonalPointSubgroup g ∧
    ∀ ψ : SpecialFibreComponents E, Matrix.GeneralLinearGroup.map (red ψ).toRingHom g = z ψ := by
  choose r r1 r2 using fun i j => hT.surj E inferInstance fun ψ => (z ψ).val i j
  obtain ⟨g, g1, g2⟩ := GL_of_red hT (Matrix.of r) z fun ψ i j => r2 i j ψ
  exact ⟨g, fun a b => by rw [g1]; exact r1 a b, g2⟩
theorem XiGeneratorFamily.red_ne (X : XiGeneratorFamily E) (σ : Sg E) (ψ : SpecialFibreComponents E) : red ψ (X.ξ σ) ≠ 0 := by
  by_cases h : ψ = X.j σ
  · rw [h]; exact (X.act σ).ne_zero_iff.2 X.u0
  · exact (X.inact σ ψ h).ne_zero
theorem lift_par (hT : T.CoeffAinfFacts p) (X : XiGeneratorFamily E) (σ : Sg E) (a : ℕ) (q q' : SpecialFibreComponents E → GL (Fin n) (Fl p))
    (h : ∀ ψ : SpecialFibreComponents E, (q' ψ).val * Dm n (red ψ (X.ξ σ)) a = Dm n (red ψ (X.ξ σ)) a * (q ψ).val) :
    ∃ Q Q' : GL (Fin n) (IntegersTensorAinf E), DiagonalPointSubgroup Q ∧ DiagonalPointSubgroup Q' ∧
      (∀ ψ : SpecialFibreComponents E, Matrix.GeneralLinearGroup.map (red ψ).toRingHom Q = q ψ) ∧
      (∀ ψ : SpecialFibreComponents E, Matrix.GeneralLinearGroup.map (red ψ).toRingHom Q' = q' ψ) ∧
      Q'.val * Dm n (X.ξ σ) a = Dm n (X.ξ σ) a * Q.val := by
  obtain ⟨S, S1, -⟩ := hT.nice E inferInstance
  obtain ⟨Q, Q', a1, a2, a3⟩ := lift_par' (fun ψ : SpecialFibreComponents E => (red ψ).toRingHom) (hT.unit E inferInstance)
    S.toSubring (fun b => (hT.surj E inferInstance b).imp fun r hr => ⟨(S1 _).2 hr.1, hr.2⟩) (X.ξ σ)
    ((S1 _).2 (X.nice σ)) (X.red_ne σ) a q q' h
  exact ⟨Q, Q', fun i j => (S1 _).1 (a1 i j), fun i j => (S1 _).1 (a2 i j), a3⟩

def cSp (hC : T.Cmp p) (σ : Sg E) : BdRPlusWithCoefficients p (OE E) →+* BdRPlus p :=
  (Pi.evalRingHom (fun _ => BdRPlus p) σ).comp (cmp E hC).symm.toRingHom
theorem cSp_cmp (hC : T.Cmp p) (σ : Sg E) (b) : cSp hC σ (cmp E hC b) = b σ := by simp [cSp]
def tensorAinfToDeRham : IntegersTensorAinf E →+* BdRPlusWithCoefficients p (OE E) := (coeffAinfToBdRPlus p _).comp (algebraMap _ _)
theorem exact_iff (lam : Sg E → Fin n → ℕ) (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) :
    Exact lam (AlgHom.id ℤ_[p] (OE E)) (𝒜.map (algebraMap _ _)) ↔
      ∃ H H' : GL (Fin n) (BdRPlusWithCoefficients p (OE E)), 𝒜.map tensorAinfToDeRham = H.val * Del lam (AlgHom.id _ _) * H'.val := Iff.rfl

theorem pts_eq (hT : T.CoeffAinfFacts p) (X : XiGeneratorFamily E) (st : Fin N → Sg E × ℕ)
    (h) (z : (X.sf n st).Tp (Fl p)) (h1 : X.Pt st h) (h2 : (X.sf n st).SameLatticeChain (tupleReduction X st h) z) :
    ∃ h' c, X.Pt st h' ∧ tupleReduction X st h' = z ∧ (∀ i j, Nice (c.val i j)) ∧
      X.mat st h' = (c⁻¹ : GL (Fin n) (IntegersTensorAinf E)).val * X.mat st h * c.val.map (coeffTensorMap _ φA) := by
  obtain ⟨c, q, q', a1, a2⟩ := h2
  obtain ⟨C, C1, C2⟩ := niceGL_lift hT c
  choose Q Q' b1 b2 b3 b4 b5 using fun i => lift_par hT X (st i).1 (st i).2 (fun ψ => q ψ i)
    (fun ψ => q' ψ i) fun ψ => a1 ψ i
  let C' : GL (Fin n) (IntegersTensorAinf E) := Matrix.GeneralLinearGroup.map (coeffTensorMap _ φA).toRingHom C
  have nC : DiagonalPointSubgroup C' := by
    obtain ⟨S, S1, S2, -⟩ := hT.nice E inferInstance
    exact fun i j => (S1 _).1 (S2 _ ((S1 _).2 (C1 i j)))
  let h' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E) := fun i =>
    ((Fin.cons C Q : Fin (N + 1) → _) i)⁻¹ * h i * (Fin.snoc Q' C' : Fin (N + 1) → _) i
  have em : X.mat st h' = C⁻¹.val * X.mat st h * C'.val := tupleProduct_conj (fun i => (h i).val) _ C C' Q Q' b5
  refine ⟨h', C, ⟨fun i => ?_, ?_⟩, ?_, C1, em⟩
  · refine DiagonalPointSubgroup.mul hT (DiagonalPointSubgroup.mul hT (DiagonalPointSubgroup.inv hT ?_) (h1.1 i)) ?_
    · induction i using Fin.cases
      exacts [C1, b1 _]
    · induction i using Fin.lastCases
      · rwa [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]; exact b2 _
  · rw [exact_iff, em]
    exact exact_conj _ _ _ _ _ ((exact_iff _ _).1 h1.2)
  · funext ψ i
    rw [a2]
    simp only [tupleReduction, h', map_mul, map_inv]
    congr 1
    · congr 2
      induction i using Fin.cases
      exacts [C2 _, b3 _ _]
    · induction i using Fin.lastCases
      · rw [Fin.snoc_last, Fin.snoc_last]
        exact Units.ext (Matrix.ext fun a b => (hT.red_φ E ψ _).trans
          (congrArg (fun g : GL (Fin n) (Fl p) => g.val a b ^ p) (C2 (frobeniusInvComponent ψ))))
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact b4 _ _
end
end PadicHodge
end
section

open scoped TensorProduct Matrix Classical
open Ideal Polynomial

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n N : ℕ}

theorem diagonalTuple_map {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (w : Fin N → Equiv.Perm (Fin n))
    (v : Fin n → T) (i) : (dgT w v i).map f = dgT w (fun l => f (v l)) i := by
  rw [dgT, dgT, Matrix.map_mul, Matrix.map_mul, permMatrix_map_ringHom, permMatrix_map_ringHom]
  split_ifs
  · rw [Matrix.diagonal_map (map_zero _)]
  · rw [Matrix.map_one _ (map_zero _) (map_one _)]

theorem diag_key {T D : Type} [CommRing T] [CommRing D] (f : T →+* D) (P v : Fin n → T) (v' : Fin n → Tˣ)
    (hv : ∀ l, (v' l).val = v l) (c : Fin n → D) (u : Fin n → Dˣ) (hu : ∀ l, c l * u l = f (P l)) :
    ∃ G : GL (Fin n) D, (Matrix.diagonal fun l => P l * v l).map f = G.val * Matrix.diagonal c := by
  refine ⟨dgU fun l => u l * Units.map f.toMonoidHom (v' l), ?_⟩
  rw [Matrix.diagonal_map (map_zero _), dgU, Matrix.diagonal_mul_diagonal]
  congr 1; funext l
  simp [← hu, ← hv, mul_comm, mul_assoc]

theorem xiDiagonal_fin_one_apply (hC : T.Cmp p) (m : Sg E → ℕ) : Del (fun σ (_ : Fin 1) => m σ) (AlgHom.id ℤ_[p] (OE E)) 0 0 =
    cmp E hC fun σ => aD p (xi p) ^ m σ :=
  (congrFun (congrFun (Del_cmp hC _) 0) 0).trans (Matrix.diagonal_apply_eq _ _)

omit [FiniteDimensional ℚ_[p] E] in
theorem tDp_apply (x : IntegersTensorAinf E) : tensorAinfToDeRham x = coeffAinfToBdRPlus p _ (algebraMap _ _ x) := rfl

theorem associated_prod_xi_deRham (hC : T.Cmp p) (X : XiGeneratorFamily E) (s : Fin N → Sg E) (Q : Sg E → Fin N → Prop)
    [I : ∀ σ i, Decidable (Q σ i)] : Associated (tensorAinfToDeRham (∏ i, if Q (s i) i then X.ξ (s i) else 1))
      (cmp E hC fun τ => aD p (xi p) ^ (Finset.univ.filter fun i => s i = τ ∧ Q τ i).card) := by
  obtain rfl : I = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  rw [tDp_apply]
  exact step_prod hC X s Q

theorem exists_diagonalTuple_lift (hT : T.CoeffAinfFacts p) (hC : T.Cmp p) (X : XiGeneratorFamily E) (st : Fin N → Sg E × ℕ)
    (w : Sg E → Equiv.Perm (Fin n)) (z : (X.sf n st).Tp (Fl p))
    (hz : (X.sf n st).IsDiagonalChain (fun _ i => w (st i).1) z) : ∃ h v, X.Pt st h ∧ tupleReduction X st h = z ∧
      ∀ i, (h i).val = dgT (fun i => w (st i).1) v i := by
  obtain ⟨v₀, hv⟩ := hz
  obtain ⟨S, S1, -⟩ := hT.nice E inferInstance
  choose v v1 v2 using fun l => hT.surj E inferInstance fun ψ => v₀ ψ l
  choose h h1 h2 using fun i => GL_of_red hT (dgT (fun i => w (st i).1) v i) (fun ψ => z ψ i)
    fun ψ a b => by
      have := congrFun (congrFun (diagonalTuple_map (red ψ).toRingHom (fun i => w (st i).1) v i) a) b
      refine this.trans (congrFun (congrFun (Eq.trans ?_ (hv ψ i).symm) a) b)
      exact congrArg (fun x => dgT _ x i) (funext fun l => v2 l ψ)
  refine ⟨h, v, ⟨fun i a b => ?_, ?_⟩, funext fun ψ => funext fun i => h2 i ψ, h1⟩
  · let v' : Fin n → S := fun l => ⟨v l, (S1 _).2 (v1 l)⟩
    have := congrFun (congrFun (diagonalTuple_map S.val.toRingHom (fun i => w (st i).1) v' i) a) b
    rw [h1, ← S1]
    erw [← this]
    exact Subtype.mem _
  · obtain ⟨v', hv'⟩ : ∃ v' : Fin n → (IntegersTensorAinf E)ˣ, ∀ l, (v' l).val = v l := by
      have h1 := h1 (Fin.last N)
      rw [dgT, if_pos rfl, ← permMatrix_map_mul₂] at h1
      generalize ((Fin.cons 1 fun i => w (st i).1 : Fin (N + 1) → _) (Fin.last N))⁻¹ *
        (Fin.snoc (fun i => w (st i).1) 1 : Fin (N + 1) → _) (Fin.last N) = s at h1
      have := ((pmU _ s)⁻¹ * h (Fin.last N)).isUnit
      rw [Units.val_mul, h1, show pm _ s = (pmU _ s).val from rfl, Units.inv_mul_cancel_left] at this
      choose v' hv using Pi.isUnit_iff.1 (Matrix.isUnit_diagonal.1 this)
      exact ⟨v', hv⟩
    have em : X.mat st h = Matrix.diagonal fun l =>
        (∏ i, if ((w (st i).1)⁻¹ l).val < (st i).2 then X.ξ (st i).1 else 1) * v l := by
      simp only [XiGeneratorFamily.mat, h1, dgT]
      rw [tup_Dm_eq_pm_mul_diagonal, inv_one, pm_one, Matrix.one_mul]
    have as : ∀ l, Associated (cmp E hC fun τ => aD p (xi p) ^ lamOf n st τ ((w τ)⁻¹ l))
        (tensorAinfToDeRham (∏ i, if ((w (st i).1)⁻¹ l).val < (st i).2 then X.ξ (st i).1 else 1)) := fun l =>
      (associated_prod_xi_deRham hC X (fun i => (st i).1) fun σ i => ((w σ)⁻¹ l).val < (st i).2).symm
    choose u hu using as
    obtain ⟨G, hG⟩ := diag_key (tensorAinfToDeRham (E := E))
      (fun l => ∏ i, if ((w (st i).1)⁻¹ l).val < (st i).2 then X.ξ (st i).1 else 1) v v' hv' 
      (fun l => Del (fun σ (_ : Fin 1) => lamOf n st σ ((w σ)⁻¹ l))
      (AlgHom.id ℤ_[p] (OE E)) 0 0) u fun l => (congrArg (· * (u l).val) (xiDiagonal_fin_one_apply hC _)).trans (hu l)
    refine (exact_iff _ _).2 ⟨G * PiU hC w, (PiU hC w)⁻¹, ?_⟩
    rw [Units.val_mul, Matrix.mul_assoc _ (PiU hC w).val, ← diagonal_mul_perm_eq_perm_mul_xiDiagonal, ← Matrix.mul_assoc,
      Units.mul_inv_cancel_right, em, hG]

theorem cS_ext (hC : T.Cmp p) {x y : BdRPlusWithCoefficients p (OE E)} (h : ∀ σ, cSp hC σ x = cSp hC σ y) : x = y :=
  (cmp E hC).symm.injective (funext h)
theorem GL_glue (hC : T.Cmp p) (H : Sg E → GL (Fin n) (BdRPlus p)) :
    ∃ G : GL (Fin n) (BdRPlusWithCoefficients p (OE E)), ∀ σ, G.val.map (cSp hC σ) = (H σ).val :=
  ⟨Matrix.GeneralLinearGroup.map (cmp E hC).toRingHom
    ⟨Matrix.of fun i j σ => (H σ).val i j, Matrix.of fun i j σ => (H σ)⁻¹.val i j,
      by ext i j σ; simpa [Matrix.mul_apply, Matrix.one_apply, ite_apply] using
        congrFun (congrFun (H σ).mul_inv i) j,
      by ext i j σ; simpa [Matrix.mul_apply, Matrix.one_apply, ite_apply] using
        congrFun (congrFun (H σ).inv_mul i) j⟩, fun σ => Matrix.ext fun i j => cSp_cmp hC σ _⟩
theorem exact_of_cS (hC : T.Cmp p) (lam : Sg E → Fin n → ℕ) (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E))
    (h : ∀ σ, ∃ H H' : GL (Fin n) (BdRPlus p), 𝒜.map ((cSp hC σ).comp tensorAinfToDeRham) =
      H.val * (Matrix.diagonal fun l => aD p (xi p) ^ lam σ l) * H'.val) :
    Exact lam (AlgHom.id ℤ_[p] (OE E)) (𝒜.map (algebraMap _ _)) := by
  choose H H' e using h
  obtain ⟨G, hG⟩ := GL_glue hC H
  obtain ⟨G', hG'⟩ := GL_glue hC H'
  refine (exact_iff _ _).2 ⟨G, G', Matrix.ext fun i j => cS_ext hC fun σ => ?_⟩
  refine congrFun (congrFun (show _ = (G.val * Del lam (AlgHom.id ℤ_[p] (OE E)) * G'.val).map (cSp hC σ)
    from (e σ).trans ?_) i) j
  rw [Matrix.map_mul, Matrix.map_mul, hG, hG', Del_cmp hC, Matrix.diagonal_map (map_zero _)]
  simp only [cSp_cmp]
theorem tupleProduct_one {T : Type} [CommRing T] (d : Fin N → T) (a : Fin N → ℕ) :
    tup (fun _ => 1) (fun i => Dm n (d i) (a i)) =
      Matrix.diagonal fun l => ∏ i, if l.val < a i then d i else 1 := by
  induction N with
  | zero => simp [tup_fin_one_eq_apply_zero]
  | succ N ih =>
    rw [tupleProduct_succ, ih, Matrix.one_mul, Dm, Matrix.diagonal_mul_diagonal]
    simp only [Fin.prod_univ_succ]
theorem cS_xi (hC : T.Cmp p) (X : XiGeneratorFamily E) (σ τ : Sg E) :
    Associated (cSp hC σ (tensorAinfToDeRham (X.ξ τ))) (if τ = σ then aD p (xi p) else 1) := by
  have := (X.dR τ).map (cSp hC σ)
  rwa [eta_cmp hC, cSp_cmp] at this

theorem line_exact (hS : T.SmithF) {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Algebra ℚ V] [Field K] [CharZero K] (th : V →+* K) (ξ : V) (hξ : Irreducible ξ)
    (hk : RingHom.ker th = span {ξ}) (d : Fin N → V) (a : Fin N → ℕ) (act : Fin N → Prop)
    (hd : ∀ i, Associated (d i) (if act i then ξ else 1)) (h : Fin (N + 1) → Matrix (Fin n) (Fin n) V)
    (lam : Fin n → ℕ) (hl : ∀ l, lam l = (Finset.univ.filter fun i => act i ∧ l.val < a i).card) :
    {s : ℕ | ¬ ∃ H H' : GL (Fin n) V, (tup (fun i => h i + (s : V) • (1 - h i)) fun i => Dm n (d i) (a i)) =
      H.val * (Matrix.diagonal fun l => ξ ^ lam l) * H'.val}.Finite := by
  let g : Fin (N + 1) → Matrix (Fin n) (Fin n) V[X] := fun i =>
    (h i).map C + (X : V[X]) • (1 - h i).map C
  have ev : ∀ s : V, (tup g fun i => Dm n (C (d i)) (a i)).map (evalRingHom s) =
      tup (fun i => h i + s • (1 - h i)) fun i => Dm n (d i) (a i) := fun s => by
    rw [tupleProduct_map]
    congr 1
    · funext i; ext a b; simp [g]
    · funext i; rw [partialDiagonal_map]; simp
  obtain ⟨F, F1, -, F2⟩ := hS V ξ n N d a act g lam 1 1 hξ (fun i => ⟨fun b => by simpa [b] using hd i,
    fun b => by simpa [b] using hd i⟩) hl (by
      intro s hs
      obtain rfl : s = 1 := by simpa using hs
      have : ∀ l, Associated (ξ ^ lam l) (∏ i, if l.val < a i then d i else 1) := fun l => by
        rw [hl, ← Finset.prod_const, Finset.prod_filter]
        refine Associated.prod _ _ _ fun i _ => ?_
        by_cases b : l.val < a i
        · simpa [b] using (hd i).symm
        · simp [b]
      choose u hu using this
      refine ⟨1, dgU u, (ev 1).trans ?_⟩
      simp only [one_smul, add_sub_cancel, tupleProduct_one, dgU, Units.val_one, Matrix.one_mul,
        Matrix.diagonal_mul_diagonal, hu])
  have F0 : F.map th ≠ 0 := fun e => by
    have := F1.map th
    rw [← eval_map_apply, e, eval_zero] at this
    exact not_isUnit_zero this
  refine ((F.map th).rootSet_finite K |>.preimage (Nat.cast_injective (R := K)).injOn).subset
    fun s hs => ?_
  by_contra hc
  refine hs ?_
  have hu : IsUnit (evalRingHom (s : V) F) := by
    by_contra hn
    refine hc (mem_rootSet.2 ⟨F0, ?_⟩)
    have : evalRingHom (s : V) F ∈ RingHom.ker th := by
      rw [hk, ← hξ.maximalIdeal_eq]; exact hn
    rw [coe_aeval_eq_eval, ← map_natCast th, eval_map_apply]
    exact this
  obtain ⟨H, H', e⟩ := F2 V (evalRingHom s) hu
  exact ⟨H, H', by rw [← ev, e]; simp⟩

theorem pts_ex (hT : T.CoeffAinfFacts p) (hS : T.SmithF) (hC : T.Cmp p) (hB : T.BdRPlusProperties p) (X : XiGeneratorFamily E)
    (st : Fin N → Sg E × ℕ) (z : (X.sf n st).Tp (Fl p)) : ∃ h, X.Pt st h ∧ tupleReduction X st h = z := by
  choose h h1 h2 using fun i => niceGL_lift hT fun ψ => z ψ i
  obtain ⟨S, S1, -⟩ := hT.nice E inferInstance
  obtain ⟨f, -⟩ := hB.alg
  obtain ⟨_, _, hξ⟩ := hB.dom
  let _inst : Algebra ℚ (BdRPlus p) := (f.comp (algebraMap ℚ _)).toAlgebra
  have fin := Set.finite_iUnion fun σ : Sg E => line_exact hS (thD p) _ hξ hB.ker
    (fun i => cSp hC σ (tensorAinfToDeRham (X.ξ (st i).1))) (fun i => (st i).2) (fun i => (st i).1 = σ)
    (fun i => by convert cS_xi hC X σ _) (fun i => (h i).val.map ((cSp hC σ).comp tensorAinfToDeRham)) (lamOf n st σ)
    fun l => by rw [lamOf]
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (Set.infinite_range_of_injective (f := fun k : ℕ => p * k)
    (mul_right_injective₀ (Fact.out : p.Prime).ne_zero)).exists_notMem_finite fin
  replace hk := fun σ => not_not.1 (mt (fun h => Set.mem_iUnion.2 ⟨σ, h⟩) hk)
  choose g g1 g2 using fun i => GL_of_red hT ((h i).val + ((p * k : ℕ) : IntegersTensorAinf E) • (1 - (h i).val))
    (fun ψ => z ψ i) fun ψ a b => by
      rw [← h2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_natCast,
        Nat.cast_mul, CharP.cast_eq_zero, zero_mul, zero_mul, add_zero]; rfl
  refine ⟨g, ⟨fun i a b => ?_, exact_of_cS hC _ _ fun σ => ?_⟩, funext fun ψ => funext fun i => g2 i ψ⟩
  · rw [g1, ← S1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply]
    refine add_mem ((S1 _).2 (h1 i a b)) (mul_mem (natCast_mem _ _) (sub_mem ?_ ((S1 _).2 (h1 i a b))))
    split_ifs
    exacts [one_mem _, zero_mem _]
  · obtain ⟨H, H', e⟩ := hk σ
    refine ⟨H, H', Eq.trans ?_ e⟩
    rw [XiGeneratorFamily.mat, tupleProduct_map]
    congr 1
    · funext i; rw [g1]; ext a b
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
        map_add, map_mul, map_natCast, map_sub, Matrix.one_apply, apply_ite ((cSp hC σ).comp tensorAinfToDeRham), map_one,
        map_zero]
    · funext i; rw [partialDiagonal_map]; rfl

theorem pts (hT : T.CoeffAinfFacts p) (hS : T.SmithF) (hC : T.Cmp p) (hB : T.BdRPlusProperties p) : T.Pts p :=
  ⟨fun _ _ X _ _ st z => pts_ex hT hS hC hB X st z, fun _ _ X _ _ st h z => pts_eq hT X st h z,
    fun _ _ X _ _ st w z => exists_diagonalTuple_lift hT hC X st w z⟩
end
end PadicHodge
end
section

open scoped TensorProduct Matrix Classical

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n N : ℕ}
theorem step_prod' (hC : T.Cmp p) (X : XiGeneratorFamily E) (st : Fin N → Sg E × ℕ) (w : Sg E → Equiv.Perm (Fin n))
    (l : Fin n) : Associated (coeffAinfToBdRPlus p _ (algebraMap _ _
      (∏ i, if ((w (st i).1)⁻¹ l).val < (st i).2 then X.ξ (st i).1 else 1)))
      (cmp E hC fun τ => aD p (xi p) ^ lamOf n st τ ((w τ)⁻¹ l)) := by
  have := step_prod hC X (fun i => (st i).1) fun σ i => ((w σ)⁻¹ l).val < (st i).2
  simp only [lamOf, card_filter_univ_eq_natCard] at this ⊢
  convert this

set_option maxHeartbeats 1000000 in
theorem endpoint_holds (B : Bas p) (hFl : T.TiltProperties p) (hAi : T.Ai p) (hF : T.FundamentalExactSequenceAllCoeffs p) (hT : T.CoeffAinfFacts p) (hZ : T.FrobeniusMatrixLifting p)
    (hMv : T.Mov p) : T.End p := by
  rintro E _ X n N st w h v ρ p1 ⟨g, hg⟩ e ⟨δ₀, d1, d2⟩
  have hA := (B.N.fin E inferInstance).1
  have hD := B.D _ hA
  have bk := hMv.ex E X n N st h p1 ⟨g, hg⟩
  let a : Fin n → IntegersTensorAinf E := fun l => (∏ i, if ((w (st i).1)⁻¹ l).val < (st i).2 then X.ξ (st i).1 else 1) * v l
  have em : X.mat st h = Matrix.diagonal a := by
    simp only [XiGeneratorFamily.mat, e, dgT]
    rw [tup_Dm_eq_pm_mul_diagonal, inv_one, pm_one, Matrix.one_mul]
  obtain ⟨v', hv⟩ : ∃ v' : Fin n → (IntegersTensorAinf E)ˣ, ∀ l, (v' l).val = v l := by
    have h1 := e (Fin.last N)
    rw [dgT, if_pos rfl, ← permMatrix_map_mul₂] at h1
    generalize ((Fin.cons 1 fun i => w (st i).1 : Fin (N + 1) → _) (Fin.last N))⁻¹ *
      (Fin.snoc (fun i => w (st i).1) 1 : Fin (N + 1) → _) (Fin.last N) = s at h1
    have := ((pmU _ s)⁻¹ * h (Fin.last N)).isUnit
    rw [Units.val_mul, h1, show pm _ s = (pmU _ s).val from rfl, Units.inv_mul_cancel_left] at this
    choose v' hv using Pi.isUnit_iff.1 (Matrix.isUnit_diagonal.1 this)
    exact ⟨v', hv⟩
  have rk : ∀ l, ∃ δ : Dat (fun σ (_ : Fin 1) => lamOf n st σ ((w σ)⁻¹ l)) (AlgHom.id ℤ_[p] (OE E)),
      IsDatOf (Matrix.of fun _ _ => algebraMap _ _ (a l)) δ := fun l => by
    obtain ⟨b, hb⟩ : a l ∣ (1 : OE E) ⊗ₜ[ℤ_[p]] (xi p ^ N) := by
      rw [← one_pow N, ← Algebra.TensorProduct.tmul_pow]
      simp only [a, ← hv, Units.mul_right_dvd]
      refine (Finset.prod_dvd_prod_of_dvd _ (fun _ => (1 : OE E) ⊗ₜ[ℤ_[p]] xi p) fun i _ => ?_).trans (by simp)
      split_ifs
      exacts [(Finset.dvd_prod_of_mem _ (Finset.mem_univ _)).trans X.prod.dvd, one_dvd _]
    have col : ∀ ψ k, (g (frobeniusInvComponent ψ)).val k l ^ p = (g ψ).val k l * algebraMap _ _ (red ψ (a l)) :=
      fun ψ k => by
        have := congrFun (congrFun (hg ψ) k) l
        erw [mat_red, em] at this
        rw [Matrix.map_apply, φF_eq, Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _),
          Matrix.mul_diagonal] at this
        exact this
    have a0 : ∀ ψ, algebraMap _ (Cfl p) (red ψ (a l)) ≠ 0 := fun ψ h0 => by
      have := congrArg (red ψ) hb
      rw [map_mul, (map_eq_zero_iff _ (IsFractionRing.injective (Fl p) (Cfl p))).1 h0, zero_mul] at this
      rw [← one_pow N, ← Algebra.TensorProduct.tmul_pow, map_pow] at this
      refine pb_ne_zero_of_Fl1 hFl (neg_eq_zero.1 ?_)
      rw [← cc_xi]
      simpa [red] using eq_zero_of_pow_eq_zero this
    have : Nonempty (Fin n) := ⟨l⟩
    let k : SpecialFibreComponents E → Fin n := fun ψ => Classical.epsilon fun k => (g ψ).val k l ≠ 0
    have k0 : ∀ ψ, (g ψ).val (k ψ) l ≠ 0 := fun ψ => Classical.epsilon_spec (p := fun k => (g ψ).val k l ≠ 0) (by
      by_contra hc
      push Not at hc
      have := congrFun (congrFun (g ψ).inv_mul l) l
      simp [Matrix.mul_apply, hc] at this)
    have k1 : ∀ ψ, k (frobeniusInvComponent ψ) = k ψ := fun ψ => congrArg Classical.epsilon (funext fun j => by
      rw [eq_iff_iff, ← pow_ne_zero_iff (Fact.out : p.Prime).ne_zero, col, mul_ne_zero_iff,
        and_iff_left (a0 ψ)])
    have eb : (Matrix.of fun _ _ => a l : Matrix (Fin 1) (Fin 1) _) * (Matrix.of fun _ _ => b) =
        ((1 : OE E) ⊗ₜ[ℤ_[p]] (xi p ^ N)) • (1 : Matrix _ _ _) := by
      ext1 i j; simp [Matrix.mul_apply, hb, Subsingleton.elim i j]
    obtain ⟨Z, Y, z1, z2⟩ := exists_frobenius_trivialization_matrix hFl B.N hT hZ _ _ eb
      (fun ψ => dgU fun _ => Units.mk0 _ (k0 ψ)) fun ψ i j => by
        simp [dgU, Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, k1, col]
    refine mkDat hFl hAi B.M B.D _ E 1 _ _ _ hA ⟨fun _ _ => by simpa [em] using bk.1 l l, Z, Y,
      Matrix.of fun _ _ => algebraMap _ _ b, N, z1, z2, ?_⟩ ?_
    · ext1 i j
      simp [Matrix.mul_apply, ← map_mul, ← hb, Subsingleton.elim i j, iR, ← map_pow]
    · obtain ⟨u, hu⟩ := (step_prod' B.C X st w l).symm
      refine ⟨1, dgU fun _ => u * Units.map ((coeffAinfToBdRPlus p _).comp (algebraMap _ _)).toMonoidHom (v' l), ?_⟩
      ext1 i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Units.val_one, Matrix.one_mul, mul_apply_fin_one₂, Del_cmp B.C]
      simp only [Matrix.map_apply, Matrix.of_apply, a, map_mul, ← hv, dgU, Matrix.diagonal_apply_eq,
        Units.val_mul, ← mul_assoc]
      exact congrArg (· * _) hu.symm
  choose δ hδ using rk
  refine rel_diag B hF w _ δ hD (att_of_isDatOf_of_isDatOf B (dwork hFl hAi B.M) (h := le_refl E) inferInstance bk d1 ?_ d2)
  choose X' H' x1 x2 x3 using hδ
  choose y y1 y2 using fun l => (x1 l).1
  obtain ⟨z, z1, z2⟩ := exists_common_divisor_nF_lt_one hFl y y1
  rw [em, Matrix.diagonal_map (map_zero _)]
  refine ⟨dgU fun l => u1 (X' l), dgU (fun l => u1 (H' l)) * PiU B.C w, ⟨⟨z, z1, fun i j => ?_⟩, ?_⟩, ?_, ?_⟩
  · by_cases e : i = j
    · simpa [e, dgU, u1_val] using (map_dvd _ (map_dvd _ (map_dvd (WittVector.teichmuller p) (z2 j)))).trans
        (y2 j 0 0)
    · simp [e, dgU]
  · simp only [dgU, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal, u1_val]
    congr 1; funext l
    exact (mul_apply_fin_one₂ _ _).symm.trans ((congrFun (congrFun (x1 l).2 0) 0).trans (mul_apply_fin_one₂ _ _))
  · simp only [Dat.diag, dgU, Matrix.diagonal_map (map_zero _), u1_val, x2]; rfl
  · simp only [Dat.diag, Units.val_mul]
    rw [Matrix.mul_assoc _ (PiU B.C w).val]
    erw [← diagonal_mul_perm_eq_perm_mul_xiDiagonal]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← ιH_eq hD]
    simp only [dgU, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal, u1_val]
    congr 2; funext l
    have := congrFun (congrFun (x3 l) 0) 0
    rw [mul_apply_fin_one₂, mul_apply_fin_one₂, mul_apply_fin_one₂] at this
    rw [ιH_eq]; exact this
end
end PadicHodge
end
section

open scoped TensorProduct Matrix Classical
open Ideal

namespace PadicHodge
noncomputable section
theorem iwasawa_exists_integral_GL_mul_lowerTriangular {O F : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field F] [Algebra O F]
    [IsFractionRing O F] {n : ℕ} (g : GL (Fin n) F) : ∃ k : GL (Fin n) O, ∀ i j, i < j →
      (k.val.map (algebraMap O F) * g.val) i j = 0 := by
  obtain ⟨k, hk⟩ := LiftingRingComputation.iwasawa (O := O)
    (Units.map (Matrix.reindexAlgEquiv F F Fin.revPerm).toRingEquiv.toMonoidHom g)
  refine ⟨Units.map (Matrix.reindexAlgEquiv O O Fin.revPerm).toRingEquiv.toMonoidHom k⁻¹,
    fun i j h => ?_⟩
  have := hk i.rev j.rev (Fin.rev_lt_rev.2 h)
  rw [← map_inv, Units.val_mul, Matrix.mul_apply] at this
  rw [Matrix.mul_apply, ← this, ← Equiv.sum_comp Fin.revPerm]
  generalize k⁻¹ = k'
  simp

variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ}
def cS (hC : T.Cmp p) (σ : Sg E) : BdRPlusWithCoefficients p (OE E) →+* BdRPlus p :=
  (Pi.evalRingHom (fun _ => BdRPlus p) σ).comp (cmp E hC).symm.toRingHom
theorem cS_cmp (hC : T.Cmp p) (σ : Sg E) (b) : cS hC σ (cmp E hC b) = b σ := by simp [cS]
def tD : IntegersTensorAinf E →+* BdRPlusWithCoefficients p (OE E) := (coeffAinfToBdRPlus p _).comp (algebraMap _ _)
theorem cS_tmul (hC : T.Cmp p) (σ : Sg E) (a : OE E) (x : Ainf p) :
    cS hC σ (tD (a ⊗ₜ x)) = algClosureToBdRPlus p (σ ⟨a, a.2.1⟩) * aD p x := by
  have : tD (a ⊗ₜ[ℤ_[p]] x) = coeffAinfToBdRPlus p _ (aR p _ a) * coeffAinfToBdRPlus p _ (iR p _ x) := by
    simp [tD, aR, iR, ← map_mul]
  rw [this, ← cmp_coef hC, ← jD_aD_eq_rD_iR, ← cmp_const hC, ← map_mul, cS_cmp]; rfl
theorem isTh_cS (hB : T.BdRPlusProperties p) (hC : T.Cmp p) (σ : Sg E) :
    IsTh σ ((thD p).comp ((cS hC σ).comp tD)) := fun a x => by
  obtain ⟨f, hf, e⟩ := hB.alg
  simp only [RingHom.comp_apply, cS_tmul, map_mul, hB.th_a, ← e, hf.1]
theorem norm_embedding_apply (σ : Sg E) (a : E) : ‖σ a‖ = ‖(a : Qp p)‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq, spectralNorm, spectralNorm,
    minpoly.algHom_eq σ σ.injective, ← minpoly.algHom_eq E.val E.val.injective a]; rfl
theorem IsTh.le {σ : Sg E} {f} (h : IsTh σ f) (r : IntegersTensorAinf E) : ‖f r‖ ≤ 1 := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    rw [h, norm_mul, PadicComplex.norm_extends, norm_embedding_apply]
    exact mul_le_one₀ a.2.2 (norm_nonneg _) ((mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p x).2)
  | add a b ha hb => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

theorem exists_th (hB : T.BdRPlusProperties p) (hC : T.Cmp p) (σ : Sg E) :
    ∃ (f : IntegersTensorAinf E →+* ℂ_[p]) (f' : BdRPlusWithCoefficients p (OE E) →+* ℂ_[p]), IsTh σ f ∧ (∀ r, f r = f' (tD r)) ∧
      ∀ b, f' (cmp E hC b) = thD p (b σ) :=
  ⟨_, (thD p).comp (cS hC σ), isTh_cS hB hC σ, fun _ => rfl, fun b => congrArg (thD p) (cS_cmp hC σ b)⟩

theorem chain_row (hB : T.BdRPlusProperties p) (hC : T.Cmp p) (hT : T.CoeffAinfFacts p) (X : XiGeneratorFamily E)
    (σ : Sg E) (a : ℕ) (lam : Sg E → Fin n → ℕ) (hl : ∀ l : Fin n, l.val < a → lam σ l ≠ 0)
    (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (H H' : GL (Fin n) (BdRPlusWithCoefficients p (OE E)))
    (e : 𝒜.map tD = H.val * Del lam (AlgHom.id _ _) * H'.val) :
    ∃ q : GL (Fin n) (IntegersTensorAinf E), (∀ i j, Nice (q.val i j)) ∧ ∀ i j, i.val < a → X.ξ σ ∣ (q.val * 𝒜) i j := by
  obtain ⟨f, f', th, hf, hf'⟩ := exists_th hB hC σ
  obtain ⟨k, hk⟩ := iwasawa_exists_integral_GL_mul_lowerTriangular (O := PadicComplexIntegers₃ p) (Matrix.GeneralLinearGroup.map f' H)
  choose r r1 r2 r3 using fun i j => hT.th_surj E X σ f th (k.val i j)
    fun _ => (1 : Matrix (Fin n) (Fin n) (Fl p)) i j
  have fr : (Matrix.of r).map f = k.val.map (algebraMap (PadicComplexIntegers₃ p) ℂ_[p]) := Matrix.ext r2
  obtain ⟨q, hq⟩ : IsUnit (Matrix.of r) := (Matrix.isUnit_iff_isUnit_det _).2 (hT.unit E inferInstance _
    fun ψ => by
      by_cases hψ : ψ = X.j σ
      · refine hψ ▸ hT.th_unit E X σ f _ th ?_
        rw [RingHom.map_det, RingHom.mapMatrix_apply, fr, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
        obtain ⟨u, hu⟩ := Matrix.isUnits_det_units k
        have h1 := congrArg (fun x : PadicComplexIntegers₃ p => ‖(x : ℂ_[p])‖) u.mul_inv
        simp only [MulMemClass.coe_mul, norm_mul, OneMemClass.coe_one, norm_one] at h1
        have h2 := (mem_padicComplexInt_iff_norm_le_one₃ _).1 u.val.2
        have h3 := (mem_padicComplexInt_iff_norm_le_one₃ _).1 u⁻¹.val.2
        rw [← hu]
        change ‖(u.val : ℂ_[p])‖ = 1
        nlinarith [norm_nonneg (u.val : ℂ_[p]), norm_nonneg (u⁻¹.val : ℂ_[p])]
      · rw [AlgHom.map_det, show (red ψ).mapMatrix (Matrix.of r) = 1 from
          Matrix.ext fun i j => r3 i j ψ hψ]
        simp)
  have xi0 : thD p (aD p (xi p)) = 0 := by rw [← RingHom.mem_ker, hB.ker]; exact mem_span_singleton_self _
  refine ⟨q, hq ▸ r1, fun i j hi => ?_⟩
  · skip
    rw [← mem_span_singleton, ← X.ker σ f th, RingHom.mem_ker, ← Matrix.map_apply (f := f),
      Matrix.map_mul, hq, fr, show 𝒜.map f = (𝒜.map tD).map f' from Matrix.ext fun _ _ => hf _, e,
      Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left ?_ _
    rw [Del_cmp hC, Matrix.diagonal_map (map_zero _), Matrix.mul_diagonal]
    by_cases h : l.val < a
    · simp [hf', xi0, hl l h]
    · exact mul_eq_zero_of_left (hk i l (by rw [Fin.lt_def]; omega)) _

theorem chain_alg {T : Type} [CommRing T] {η : T} (ηn : η ∈ nonZeroDivisors T) (v : Tˣ) (a : ℕ)
    (Q H' : GL (Fin n) T) (Y Δ : Matrix (Fin n) (Fin n) T)
    (e : Dm n (η * v) a * Y = Q.val * (Dm n η a * Δ) * H'.val)
    (dq : ∀ i j, i.val < a → ¬ j.val < a → η ∣ Q.val i j) : ∃ H₁ : GL (Fin n) T, Y = H₁.val * Δ * H'.val := by
  have Dn : ∀ {Y Y' : Matrix (Fin n) (Fin n) T}, Dm n η a * Y = Dm n η a * Y' → Y = Y' :=
    fun h => Matrix.ext fun i j => by
      have := congrFun (congrFun h i) j
      simp only [Dm, Matrix.diagonal_mul] at this
      split_ifs at this
      exacts [(mul_cancel_left_mem_nonZeroDivisors ηn).1 this, by simpa using this]
  choose! y hy using dq
  let Q' : Matrix (Fin n) (Fin n) T := Matrix.of fun i j =>
    if i.val < a then (if j.val < a then Q.val i j else y i j) else (if j.val < a then η * Q.val i j else Q.val i j)
  have e4 : Dm n η a * Q' = Q.val * Dm n η a := by
    ext1 i j
    by_cases h : i.val < a <;> by_cases h' : j.val < a <;> simp [Dm, Q', h, h', mul_comm, ← hy]
  obtain ⟨Q₁, hQ⟩ : IsUnit Q' := (Matrix.isUnit_iff_isUnit_det _).2 (by
    have := congrArg Matrix.det e4
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm Q.val.det, mul_cancel_left_mem_nonZeroDivisors (by
      rw [Dm, Matrix.det_diagonal]
      exact prod_mem fun l _ => by split_ifs; exacts [ηn, one_mem _])] at this
    exact this ▸ Matrix.isUnits_det_units Q)
  refine ⟨(dU n v a)⁻¹ * Q₁, ?_⟩
  rw [partialDiagonal_mul, ← Matrix.mul_assoc Q.val, ← e4, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc] at e
  rw [Units.val_mul, hQ, Matrix.mul_assoc, Matrix.mul_assoc, ← Dn e, ← partialDiagonalUnit_val, Units.inv_mul_cancel_left]

theorem inv_mem_sub {T : Type} [CommRing T] (S : Subring T) (S3 : ∀ u : Tˣ, u.val ∈ S → u⁻¹.val ∈ S)
    (q : GL (Fin n) T) (hS : ∀ i j, q.val i j ∈ S) (i j) : q⁻¹.val i j ∈ S := by
  obtain ⟨d, hd⟩ := Matrix.isUnits_det_units q
  let q' : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => ⟨_, hS i j⟩
  have e5 : q.val = S.subtype.mapMatrix q' := rfl
  rw [Matrix.coe_units_inv, Matrix.inv_def, ← hd, Ring.inverse_unit, Matrix.smul_apply]
  refine mul_mem (S3 d ?_) ?_
  · rw [hd, e5, ← RingHom.map_det]; exact q'.det.2
  · rw [e5, ← RingHom.map_adjugate]; exact (q'.adjugate i j).2

set_option maxHeartbeats 1000000 in
theorem chain_step (hB : T.BdRPlusProperties p) (hC : T.Cmp p) (hT : T.CoeffAinfFacts p) (hD : T.DeRhamRingEmbedding p (OE E)) (X : XiGeneratorFamily E)
    (σ : Sg E) (a : ℕ) (lam lam' : Sg E → Fin n → ℕ)
    (hl : ∀ τ l, lam τ l = lam' τ l + if σ = τ ∧ l.val < a then 1 else 0)
    (hz : ∀ l : Fin n, ¬ l.val < a → lam σ l = 0) (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E))
    (hn : ∀ i j, Nice (𝒜 i j)) (H H' : GL (Fin n) (BdRPlusWithCoefficients p (OE E)))
    (e : 𝒜.map tD = H.val * Del lam (AlgHom.id _ _) * H'.val) :
    ∃ (h : GL (Fin n) (IntegersTensorAinf E)) (𝒜' : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (H₁ : GL (Fin n) (BdRPlusWithCoefficients p (OE E))),
      (∀ i j, Nice (h.val i j)) ∧ (∀ i j, Nice (𝒜' i j)) ∧ 𝒜 = h.val * Dm n (X.ξ σ) a * 𝒜' ∧
      𝒜'.map tD = H₁.val * Del lam' (AlgHom.id _ _) * H'.val := by
  obtain ⟨S, S1, -, S3, -⟩ := hT.nice E inferInstance
  obtain ⟨q, r1, row⟩ := chain_row hB hC hT X σ a lam (fun l h => by simp [hl, h]) 𝒜 H H' e
  choose! w hw using row
  let 𝒜' : Matrix (Fin n) (Fin n) (IntegersTensorAinf E) := Matrix.of fun i j => if i.val < a then w i j else (q.val * 𝒜) i j
  have e1 : Dm n (X.ξ σ) a * 𝒜' = q.val * 𝒜 := by
    ext1 i j
    by_cases h : i.val < a <;> simp [Dm, 𝒜', h, hw]
  have nq : ∀ i j, Nice ((q.val * 𝒜) i j) := fun i j => by
    rw [← S1, Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem ((S1 _).2 (r1 i l)) ((S1 _).2 (hn l j))
  obtain ⟨v, hv⟩ := (X.dR σ).symm
  rw [eta_cmp hC] at hv
  obtain ⟨η, hη⟩ : ∃ η, η = cmp E hC fun τ => if σ = τ then aD p (xi p) else 1 := ⟨_, rfl⟩
  have hv' : η * v = tD (X.ξ σ) := hη ▸ hv
  have ηn : η ∈ nonZeroDivisors _ := by
    have : η * cmp E hC (fun τ => if σ = τ then 1 else aD p (xi p)) = xiD p _ := by
      rw [hη, ← map_mul, xiD, ← jD_aD_eq_rD_iR, ← cmp_const hC]
      congr 1; funext τ; by_cases h : σ = τ <;> simp [h]
    exact (mul_mem_nonZeroDivisors.1 (this ▸ hD.nzd)).1
  have eΔ : Del lam (AlgHom.id ℤ_[p] (OE E)) = Dm n η a * Del lam' (AlgHom.id _ _) := by
    rw [Del_cmp hC, Del_cmp hC, Dm, Matrix.diagonal_mul_diagonal]
    congr 1; funext l
    split_ifs with h
    · rw [hη, ← map_mul]; congr 1; funext τ
      by_cases h' : σ = τ <;> simp [hl, h, h', pow_succ']
    · simp [hl, h]
  obtain ⟨Q, hQ⟩ : ∃ Q : GL (Fin n) (BdRPlusWithCoefficients p (OE E)), Q.val = q.val.map tD * H.val :=
    ⟨Matrix.GeneralLinearGroup.map tD q * H, rfl⟩
  have e2 : Dm n (η * v) a * 𝒜'.map tD = Q.val * Del lam (AlgHom.id _ _) * H'.val := by
    rw [hv', ← partialDiagonal_map, ← Matrix.map_mul, e1, Matrix.map_mul, e, hQ]
    simp only [Matrix.mul_assoc]
  obtain ⟨H₁, hH⟩ := chain_alg ηn v a Q H' _ (Del lam' (AlgHom.id _ _)) (by rw [← eΔ]; exact e2) fun i j hi hj => by
    have e2' : Dm n (η * v) a * 𝒜'.map tD * H'⁻¹.val = Q.val * Del lam (AlgHom.id _ _) := by
      rw [e2, Units.mul_inv_cancel_right]
    have := congrFun (congrFun e2' i) j
    rw [Del_cmp hC, Matrix.mul_diagonal, Matrix.mul_assoc, Dm, Matrix.diagonal_mul, if_pos hi] at this
    have e3 : Q.val i j = Q.val i j * cmp E hC (fun τ => aD p (xi p) ^ lam τ j) *
        cmp E hC (Pi.single σ 1) + η * (Q.val i j * cmp E hC (1 - Pi.single σ 1)) := by
      rw [hη, mul_assoc, mul_left_comm (cmp E hC _), ← mul_add, ← map_mul, ← map_mul, ← map_add]
      conv_lhs => rw [← mul_one (Q.val i j), ← map_one (cmp E hC)]
      congr 2; funext τ
      by_cases h : σ = τ
      · simp [← h, hz j hj]
      · simp [h, Pi.single_eq_of_ne' h]
    rw [e3, ← this]
    exact dvd_add (((dvd_mul_right _ _).mul_right _).mul_right _) (dvd_mul_right _ _)
  refine ⟨q⁻¹, 𝒜', H₁, fun i j => ?_, fun i j => ?_, ?_, hH⟩
  · exact (S1 _).1 (inv_mem_sub S.toSubring S3 q (fun i j => (S1 _).2 (r1 i j)) i j)
  · simp only [𝒜', Matrix.of_apply]
    split_ifs with h
    exacts [hT.div E X σ _ (hw i j h ▸ nq i j), nq i j]
  · rw [Matrix.mul_assoc, e1, Units.inv_mul_cancel_left]
end
end PadicHodge
end
section

open scoped TensorProduct Matrix Classical
open Ideal

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ}
theorem unit_of_dvd_prod {T ι : Type} [CommRing T] [Fintype ι] (ξ : ι → T) (x : T)
    (hx : x ∈ nonZeroDivisors T) (h : Associated (∏ i, ξ i) x) (d : T) (M : ℕ) (hd : d ∣ x ^ M)
    (hp : ∀ i c, ξ i ∣ d * c → ξ i ∣ c) : IsUnit d := by
  have key : ∀ L : List ι, d ∣ (L.map ξ).prod → IsUnit d := fun L => by
    induction L with
    | nil => simpa using isUnit_of_dvd_one
    | cons σ L ihL =>
      rintro ⟨c, hc⟩
      obtain ⟨c', rfl⟩ := hp σ c (by rw [← hc]; simp)
      obtain ⟨z, hz⟩ := (Finset.dvd_prod_of_mem ξ (Finset.mem_univ σ)).trans h.dvd
      have hn : ξ σ * z ∈ nonZeroDivisors T := by rw [← hz]; exact hx
      refine ihL ⟨c', (mul_cancel_left_mem_nonZeroDivisors (mul_mem_nonZeroDivisors.1 hn).1).1 ?_⟩
      rw [mul_left_comm, ← hc, List.map_cons, List.prod_cons]
  exact key (List.replicate M Finset.univ.toList).flatten
    (hd.trans (by simpa [List.prod_flatten] using pow_dvd_pow_of_dvd h.symm.dvd M))

set_option maxHeartbeats 400000 in
theorem chain (hB : T.BdRPlusProperties p) (hC : T.Cmp p) (hT : T.CoeffAinfFacts p) (hD : T.DeRhamRingEmbedding p (OE E)) (X : XiGeneratorFamily E)
    (hx : ((1 : OE E) ⊗ₜ[ℤ_[p]] xi p) ∈ nonZeroDivisors (IntegersTensorAinf E)) (M s : ℕ) :
    ∀ (lam : Sg E → Fin n → ℕ), (∀ σ, Antitone (lam σ)) → ∑ σ, ∑ l, lam σ l = s →
    ∀ 𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E), (∀ i j, Nice (𝒜 i j)) → 𝒜.det ∣ ((1 : OE E) ⊗ₜ[ℤ_[p]] xi p) ^ M →
    ∀ H H' : GL (Fin n) (BdRPlusWithCoefficients p (OE E)), 𝒜.map tD = H.val * Del lam (AlgHom.id _ _) * H'.val →
    ∃ (N : ℕ) (st : Fin N → Sg E × ℕ) (t : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)), lamOf n st = lam ∧
      (∀ i a b, Nice ((t i).val a b)) ∧ X.mat st t = 𝒜 := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro lam ha hs 𝒜 hn hd H H' e
  by_cases h0 : ∀ σ l, lam σ l = 0
  · have u1 : IsUnit (tD 𝒜.det) := by
      have : Del lam (AlgHom.id ℤ_[p] (OE E)) = 1 := by
        simp only [Del_cmp hC, h0, pow_zero]
        rw [show (fun _ : Sg E => (1 : BdRPlus p)) = 1 from rfl, map_one, Matrix.diagonal_one]
      rw [RingHom.map_det, RingHom.mapMatrix_apply, e, this, Matrix.mul_one, ← Units.val_mul]
      exact Matrix.isUnits_det_units _
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (unit_of_dvd_prod X.ξ _ hx X.prod _ M hd
      fun σ c hc => by
        obtain ⟨f, f', th, hf, -⟩ := exists_th hB hC σ
        rw [← mem_span_singleton, ← X.ker σ _ th, RingHom.mem_ker] at hc ⊢
        rw [map_mul, hf] at hc
        exact (mul_eq_zero.1 hc).resolve_left (u1.map f').ne_zero)
    exact ⟨0, Fin.elim0, fun _ => u, by funext σ l; simp [lamOf, h0], fun _ => hu ▸ hn,
      by rw [XiGeneratorFamily.mat, tup_fin_one_eq_apply_zero, hu]⟩
  · push Not at h0
    obtain ⟨σ, l₀, h0⟩ := h0
    obtain ⟨a, ha'⟩ : ∃ a, ∀ l : Fin n, l.val < a ↔ lam σ l ≠ 0 := by
      obtain ⟨m, hm, hm'⟩ := Finset.exists_max_image (Finset.univ.filter fun l => lam σ l ≠ 0) id
        ⟨l₀, by simpa using h0⟩
      refine ⟨m + 1, fun l => ⟨fun h => ?_, fun h => Nat.lt_succ_of_le (hm' l (by simpa using h))⟩⟩
      have := ha σ (show l ≤ m from Nat.lt_succ_iff.1 h)
      have := (Finset.mem_filter.1 hm).2
      omega
    let lam' : Sg E → Fin n → ℕ := fun τ l => lam τ l - if σ = τ ∧ l.val < a then 1 else 0
    have hl : ∀ τ l, lam τ l = lam' τ l + if σ = τ ∧ l.val < a then 1 else 0 := fun τ l => by
      simp only [lam']
      split_ifs with h
      · have := (ha' l).1 h.2
        rw [h.1] at this; omega
      · rfl
    obtain ⟨h, 𝒜', H₁, k1, k2, k3, k4⟩ := chain_step hB hC hT hD X σ a lam lam' hl
      (fun l h => by simpa using mt (ha' l).2 h) 𝒜 hn H H' e
    obtain ⟨N, st, t, j1, j2, j3⟩ := ih _ (by
        rw [← hs]
        refine Finset.sum_lt_sum (fun τ _ => Finset.sum_le_sum fun l _ => Nat.sub_le _ _)
          ⟨σ, Finset.mem_univ _, Finset.sum_lt_sum (fun l _ => Nat.sub_le _ _) ⟨l₀, Finset.mem_univ _, ?_⟩⟩
        have := hl σ l₀
        rw [if_pos ⟨rfl, (ha' _).2 h0⟩] at this; omega) lam' (fun τ l l' hll => by
        have h1 := ha τ hll
        simp only [lam']
        by_cases hτ : σ = τ
        · subst hτ
          simp only [true_and, ha']
          split_ifs <;> omega
        · simpa [hτ] using h1) rfl 𝒜' k2
      (Dvd.dvd.trans (by rw [k3, Matrix.det_mul]; exact dvd_mul_left _ _) hd) H₁ H' k4
    refine ⟨N + 1, Fin.cons (σ, a) st, Fin.cons h t, ?_, fun i => ?_, ?_⟩
    · funext τ l
      rw [hl, ← j1, lamOf, lamOf, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, add_comm]
      rfl
    · induction i using Fin.cases
      exacts [k1, j2 _]
    · rw [k3, ← j3, XiGeneratorFamily.mat, tupleProduct_succ]; rfl
end
end PadicHodge
end
section

open scoped TensorProduct Matrix Classical
open Ideal

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {n : ℕ}

instance flat_coeffFieldIntegers : Module.Flat ℤ_[p] (OE E) := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  rintro x ⟨⟨a, ha⟩, h⟩
  have h1 : algebraMap ℤ_[p] (Qp p) a * x = 0 := by
    simpa [Algebra.smul_def] using congrArg Subtype.val h
  refine Subtype.ext ((mul_eq_zero.1 h1).resolve_left fun h0 => nonZeroDivisors.ne_zero ha ?_)
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), map_eq_zero] at h0
  exact Subtype.ext h0
theorem cmap_eq_lTensor {B B' : Type} [CommRing B] [Algebra ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B']
    (f : B →ₐ[ℤ_[p]] B') (y : OE E ⊗[ℤ_[p]] B) : coeffTensorMap _ f y = f.toLinearMap.lTensor (OE E) y := rfl
theorem ainfToWittTilt_inj : Function.Injective (coeffTensorMap (OE E) (ainfToWittTilt (p := p))) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := OE E) ainfToWittTilt.toLinearMap
    (WittVector.map_injective _ (IsFractionRing.injective (Fl p) (Cfl p)))
theorem exists_eq_algebraMap_of_frobenius_fixed (hA : T.Ai p) (y : OE E ⊗[ℤ_[p]] WittVectorsOfTilt p) (h : coeffTensorMap _ φW y = y) :
    ∃ a : OE E, y = algebraMap _ _ a := by
  have ex : Function.Exact (Algebra.linearMap ℤ_[p] (WittVectorsOfTilt p)) ((φW (p := p)).toLinearMap - LinearMap.id (R := ℤ_[p]) (M := WittVectorsOfTilt p)) :=
    fun x => by
      rw [LinearMap.sub_apply, sub_eq_zero]
      exact ⟨fun h => (hA.fixW x h).imp fun _ => Eq.symm, by rintro ⟨a, rfl⟩; exact φW.commutes a⟩
  obtain ⟨z, rfl⟩ := (Module.Flat.lTensor_exact (OE E) ex y).1 (by
    rw [LinearMap.lTensor_sub, LinearMap.sub_apply, ← cmap_eq_lTensor, h]; simp)
  refine ⟨TensorProduct.rid ℤ_[p] _ z, ?_⟩
  clear h
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.linearMap_apply,
      Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]
theorem cmap_cmap_eq_of_comm_sq {B B' B'' C : Type} [CommRing B] [Algebra ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B']
    [CommRing B''] [Algebra ℤ_[p] B''] [CommRing C] [Algebra ℤ_[p] C] (f : B →ₐ[ℤ_[p]] B')
    (g : B' →ₐ[ℤ_[p]] C) (f' : B →ₐ[ℤ_[p]] B'') (g' : B'' →ₐ[ℤ_[p]] C) (h : ∀ x, g (f x) = g' (f' x)) (y) :
    coeffTensorMap (OE E) g (coeffTensorMap _ f y) = coeffTensorMap _ g' (coeffTensorMap _ f' y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [coeffTensorMap, h]
  | add a b ha hb => simp only [map_add, ha, hb]
theorem φW_ainfToWittTilt (x : Ainf p) : φW (ainfToWittTilt x) = ainfToWittTilt (φA x) :=
  WittVector.ext fun _ => (map_pow (algebraMap (Fl p) (Cfl p)) _ _).symm
theorem σW_ainfToWittTilt (g : Γ p) (x : Ainf p) : σW g (ainfToWittTilt x) = ainfToWittTilt (σA g x) :=
  WittVector.ext fun _ => by simp [σW, ainfToWittTilt, σA, IsFractionRing.map]
def wittTensorReduction (ψ : SpecialFibreComponents E) : OE E ⊗[ℤ_[p]] WittVectorsOfTilt p →ₐ[ℤ_[p]] Cfl p :=
  Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom ℤ_[p] (Fl p) (Cfl p)).comp ψ)
    ⟨WittVector.constantCoeff, fun a =>
      congrArg (fun x : WittVectorsOfTilt p => x.coeff 0) (wittVector_map_padicInt (algebraMap (Fl p) (Cfl p)) a).symm⟩
theorem wittTensorReduction_ainfToWittTilt (ψ : SpecialFibreComponents E) (r : IntegersTensorAinf E) : wittTensorReduction ψ (coeffTensorMap _ ainfToWittTilt r) = algebraMap _ _ (red ψ r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [coeffTensorMap, wittTensorReduction, red, ainfToWittTilt]; exact .inl rfl
  | add a b ha hb => simp only [map_add, ha, hb]
theorem wittTensorReduction_frobenius (ψ : SpecialFibreComponents E) (y) : wittTensorReduction ψ (coeffTensorMap _ φW y) = wittTensorReduction (frobeniusInvComponent ψ) y ^ p := by
  induction y using TensorProduct.induction_on with
  | zero => simp [(Fact.out : p.Prime).ne_zero]
  | tmul a b =>
    have : (frobeniusEquiv (Fl p) p).symm (ψ a) ^ p = ψ a := (frobeniusEquiv (Fl p) p).apply_symm_apply _
    simp [coeffTensorMap, wittTensorReduction, φW, frobeniusInvComponent, mul_pow, ← map_pow, this, frobenius_def]
    exact .inl (by rw [map_pow]; rfl)
  | add a b ha hb => simp only [map_add, ha, hb, add_pow_char]
theorem unit_ainfToWittTilt {x : Ainf p} (h : x.coeff 0 ≠ 0) (k : ℕ) :
    IsUnit (coeffTensorMap (OE E) ainfToWittTilt ((1 : OE E) ⊗ₜ[ℤ_[p]] (x ^ k))) :=
  ((WittVector.isUnit_of_coeff_zero_ne_zero (ainfToWittTilt x)
    ((map_ne_zero_iff _ (IsFractionRing.injective (Fl p) (Cfl p))).2 h)).pow k).map
    (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := OE E)) |>.imp fun _ h => by simpa [coeffTensorMap] using h
theorem xi_coeff (hF : T.TiltProperties p) : (xi p).coeff 0 ≠ 0 := fun h => pb_ne_zero_of_Fl1 hF (neg_eq_zero.1 (cc_xi.symm.trans h))
theorem mu_coeff_zero_ne_zero (hF : T.TiltProperties p) : (mu1 p).coeff 0 ≠ 0 := fun h => hF.ep.2 (by
  have : WittVector.constantCoeff (mu1 p) = 0 := h
  rw [mu1, map_sub, map_one, sub_eq_zero] at this
  rw [show ep p = 1 from this, map_one])
theorem one_tmul_xi_mem_nonZeroDivisors (hF : T.TiltProperties p) : ((1 : OE E) ⊗ₜ[ℤ_[p]] xi p) ∈ nonZeroDivisors (IntegersTensorAinf E) :=
  mem_nonZeroDivisors_iff_left.2 fun x hx => ainfToWittTilt_inj (by
    have := congrArg (coeffTensorMap _ ainfToWittTilt) hx
    rw [map_mul, map_zero, ← pow_one (xi p)] at this
    rw [map_zero]
    exact (unit_ainfToWittTilt (xi_coeff hF) 1).mul_right_eq_zero.1 this)

theorem nice_Sfr (hF : T.TiltProperties p) (hT : T.CoeffAinfFacts p) (hE : FiniteDimensional ℚ_[p] E) {K : PadicCoeffField p}
    (hK : FiniteDimensional ℚ_[p] K) {u : Fl p} (hu : nF u < 1) {r : IntegersTensorAinf E} (h : r ∈ BreuilKisinCoeffSubmodule K E u) :
    Nice r := by
  obtain ⟨S, S1, -⟩ := hT.nice E hE
  rw [← S1]
  refine (Submodule.span_le (p := Subalgebra.toSubmodule S)).2 ?_ h
  rintro _ ⟨x, ⟨a, h1, h2⟩, rfl⟩
  obtain ⟨c, hc⟩ := h2 1
  simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hc
  have e : piA p x = a 0 := by
    rw [eq_add_of_sub_eq hc, map_add, map_mul, ainfProj_teichmuller_eq_zero hF hu, zero_mul, zero_add]
    exact WittVector.ext fun i => by
      obtain ⟨f, f1, f2⟩ := (h1 0 i).1
      exact (hF.pi0_fix _ f f1 f2).1
  refine (S1 _).2 ⟨⟨u, hu, 1 ⊗ₜ c, ?_⟩, K.fixingSubgroup, K.fixingSubgroup_isOpen, fun g hg => ?_⟩
  · simp [coeffTensorMap, e, ← hc, TensorProduct.tmul_sub]
  · have : σA g (a 0) = a 0 := WittVector.ext fun i => (h1 0 i).2 g hg
    simp [coeffTensorMap, e, this]

theorem descend {T W : Type} [CommRing T] [CommRing W] (w : T →+* W) (inj : Function.Injective w)
    (φ : T →+* T) (φ' : W →+* W) (cm : ∀ x, φ' (w x) = w (φ x))
    (fix : ∀ y, φ' y = y → ∃ c, w c = y ∧ φ c = c) (Y : GL (Fin n) W)
    (𝒜 ℬ Z Y' : Matrix (Fin n) (Fin n) T) (x μ : T) (hx : IsUnit (w x)) (hμ : IsUnit (w μ))
    (e2 : 𝒜 * ℬ = x • (1 : Matrix _ _ _)) (k2 : Z * Y' = μ • (1 : Matrix _ _ _)) (k1 : Z.map φ = Z * 𝒜)
    (e1 : Y.val.map φ' = Y.val * 𝒜.map w) : ∃ Z Y' : Matrix (Fin n) (Fin n) T, Z.map w = Y.val ∧
      Z.map φ = Z * 𝒜 ∧ Z * Y' = μ • (1 : Matrix _ _ _) := by
  have un : ∀ {x : T} {P Q : Matrix (Fin n) (Fin n) T}, IsUnit (w x) → P * Q = x • (1 : Matrix _ _ _) →
      IsUnit (P.map w) := fun {x P Q} hx e => by
    obtain ⟨u, hu⟩ := hx
    refine IsUnit.of_mul_eq_one (u⁻¹.val • Q.map w) ?_
    rw [Matrix.mul_smul, ← Matrix.map_mul, e, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _),
      smul_smul, ← hu, Units.inv_mul, one_smul]
  obtain ⟨z, hz⟩ := un hμ k2
  obtain ⟨a, ha⟩ := un hx e2
  let F : GL (Fin n) W →* GL (Fin n) W := Matrix.GeneralLinearGroup.map φ'
  have f1 : F Y = Y * a := Units.ext (by rw [Units.val_mul, ha]; exact e1)
  have f2 : F z = z * a := Units.ext (by
    rw [Units.val_mul, ha, hz, ← Matrix.map_mul, ← k1]
    change z.val.map _ = _
    rw [hz]; ext1 i j; exact cm _)
  have fx : ∀ c : GL (Fin n) W, F c = c →
      ∃ c' : Matrix (Fin n) (Fin n) T, c'.map w = c.val ∧ c'.map φ = c' := fun c hc => by
    choose x h1 h2 using fun i j => fix (c.val i j) (congrArg (fun y : GL (Fin n) W => y.val i j) hc)
    exact ⟨Matrix.of x, Matrix.ext h1, Matrix.ext h2⟩
  obtain ⟨c, c1, c2⟩ := fx (Y * z⁻¹) (by rw [map_mul, map_inv, f1, f2]; group)
  obtain ⟨c', c3, -⟩ := fx (z * Y⁻¹) (by rw [map_mul, map_inv, f1, f2]; group)
  have cc : c * c' = 1 := Matrix.map_injective (f := w) inj (by
    simp only [Matrix.map_mul, c1, c3, ← Units.val_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    simp)
  refine ⟨c * Z, Y' * c', ?_, ?_, ?_⟩
  · rw [Matrix.map_mul, c1, ← hz, ← Units.val_mul, inv_mul_cancel_right]
  · rw [Matrix.map_mul, Matrix.mul_assoc, ← k1, c2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Z, k2, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, cc]

set_option maxHeartbeats 800000 in
theorem int_basis [FiniteDimensional ℚ_[p] E] (hF : T.TiltProperties p) (hA : T.Ai p) (hN : T.Nat p) (hT : T.CoeffAinfFacts p)
    (hZ : T.FrobeniusMatrixLifting p) {h : ℕ} (Y : GL (Fin n) (OE E ⊗[ℤ_[p]] WittVectorsOfTilt p)) (𝒜 ℬ : Matrix (Fin n) (Fin n) (IntegersTensorAinf E))
    (e1 : Y.val.map (coeffTensorMap _ φW) = Y.val * 𝒜.map (coeffTensorMap _ ainfToWittTilt))
    (e2 : 𝒜 * ℬ = ((1 : OE E) ⊗ₜ[ℤ_[p]] (xi p ^ h)) • (1 : Matrix _ _ _)) :
    (∃ g : SpecialFibreComponents E → GL (Fin n) (Cfl p), ∀ ψ i j, (g (frobeniusInvComponent ψ)).val i j ^ p =
      ((g ψ).val * (𝒜.map (red ψ)).map (algebraMap (Fl p) (Cfl p))) i j) ∧
    ∃ Z Y' : Matrix (Fin n) (Fin n) (IntegersTensorAinf E), Z.map (coeffTensorMap _ ainfToWittTilt) = Y.val ∧ Z.map (coeffTensorMap _ φA) = Z * 𝒜 ∧
      Z * Y' = ((1 : OE E) ⊗ₜ[ℤ_[p]] (mu1 p ^ h)) • (1 : Matrix _ _ _) := by
  have hg : ∀ ψ i j, (Matrix.GeneralLinearGroup.map (wittTensorReduction (frobeniusInvComponent ψ)).toRingHom Y).val i j ^ p =
      ((Matrix.GeneralLinearGroup.map (wittTensorReduction ψ).toRingHom Y).val *
        (𝒜.map (red ψ)).map (algebraMap (Fl p) (Cfl p))) i j := fun ψ i j => by
    have := congrArg (wittTensorReduction ψ) (congrFun (congrFun e1 i) j)
    simpa [wittTensorReduction_frobenius, Matrix.mul_apply, wittTensorReduction_ainfToWittTilt] using this
  refine ⟨⟨fun ψ => Matrix.GeneralLinearGroup.map (wittTensorReduction ψ).toRingHom Y, hg⟩, ?_⟩
  obtain ⟨Z₁, Y₁, h1, h2⟩ := exists_frobenius_trivialization_matrix hF hN hT hZ 𝒜 ℬ e2
    (fun ψ => Matrix.GeneralLinearGroup.map (wittTensorReduction ψ).toRingHom Y) hg
  obtain ⟨inj, sur⟩ := (hN.fin E inferInstance).2.1
  choose s hs using sur
  obtain ⟨Z, rfl⟩ : ∃ Z : Matrix (Fin n) (Fin n) (IntegersTensorAinf E), Z₁ = Z.map (algebraMap _ _) :=
    ⟨Z₁.map s, Matrix.ext fun _ _ => (hs _).symm⟩
  obtain ⟨Y', rfl⟩ : ∃ Z : Matrix (Fin n) (Fin n) (IntegersTensorAinf E), Y₁ = Z.map (algebraMap _ _) :=
    ⟨Y₁.map s, Matrix.ext fun _ _ => (hs _).symm⟩
  have k1 : Z.map (coeffTensorMap _ φA) = Z * 𝒜 := Matrix.map_injective inj (by
    simp only [Matrix.map_mul, ← h1]
    ext1 i j; simp [← tensorAinfMap_id, tensorAinfMap_frobenius])
  have k2 : Z * Y' = ((1 : OE E) ⊗ₜ[ℤ_[p]] (mu1 p ^ h)) • (1 : Matrix _ _ _) := Matrix.map_injective inj (by
    simp only [Matrix.map_mul, h2, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _), ← map_pow]
    rfl)
  exact descend (coeffTensorMap (OE E) (ainfToWittTilt (p := p))).toRingHom ainfToWittTilt_inj (coeffTensorMap _ φA).toRingHom
    (coeffTensorMap _ φW).toRingHom (cmap_cmap_eq_of_comm_sq _ _ _ _ φW_ainfToWittTilt) (fun y hy => by
      obtain ⟨a, rfl⟩ := exists_eq_algebraMap_of_frobenius_fixed hA y hy
      exact ⟨algebraMap _ _ a, AlgHom.commutes _ a, AlgHom.commutes _ a⟩) Y 𝒜 ℬ Z Y' _ _
    (unit_ainfToWittTilt (xi_coeff hF) h) (unit_ainfToWittTilt (mu_coeff_zero_ne_zero hF) h) e2 k2 k1 e1

theorem mkP (hF : T.TiltProperties p) (hA : T.Ai p) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hM : T.AmaxCoefficientProperties p A)
    (hD : T.DeRhamRingEmbedding p A) {h : ℕ} {𝒜 ℬ Z Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} (hn : ∀ i j, IsNiceWithCoefficients (𝒜 i j))
    (e1 : Z.map (mφ p A).R = Z * 𝒜) (e2 : Z * Y = iR p A (mu1 p) ^ h • (1 : Matrix _ _ _))
    (e3 : 𝒜 * ℬ = iR p A (xi p) ^ h • (1 : Matrix _ _ _)) :
    ∃ (X b : GL (Fin n) (BmaxPlusWithCoefficients p A)) (P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)), IsFrobeniusGaugeMatrix 𝒜 X ∧
      b.val = 𝒜.map ((rB p A).comp ((mφ p A).R.comp (mπ p A).R)) ∧
      P = (Z.map (mφ p A).R).map (rB p A) * X.val ∧ P * Q = tB p A ^ h • (1 : Matrix _ _ _) ∧
      P.map (mφ p A).B = P * b.val ∧ (∀ i j, Smooth (fun g => (mσ A g).B) (b.val i j)) ∧ True ∧
      ∃ z : GL (Fin n) (BdRPlusWithCoefficients p A), P.map (iota p A) = z.val * (𝒜.map (coeffAinfToBdRPlus p A) * X.val.map (iota p A)) := by
  obtain ⟨⟨X, hX, -⟩, -⟩ := dworkA hF hA hM n h 𝒜 ℬ hn e3
  obtain ⟨-, b, hb⟩ := dwork_isUnit_frobenius hF hA hM e3
  obtain ⟨u, hu⟩ := hM.t_mu.symm
  obtain ⟨m, hm⟩ := hD.mu1.pow h
  have hZ : Z.map (coeffAinfToBdRPlus p A) * (m⁻¹.val • Y.map (coeffAinfToBdRPlus p A)) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.map_mul, e2, map_smul_one, map_pow, ← hm, smul_smul,
      Matrix.map_one _ (map_zero _) (map_one _)]
    simp
  refine ⟨X, b, _, u.val ^ h • (X⁻¹.val * (Y.map (mφ p A).R).map (rB p A)), hX, hb, rfl, ?_, ?_,
    fun i j => ?_, trivial, ⟨_, _, hZ, mul_eq_one_comm.1 hZ⟩, ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_assoc, Units.mul_inv_cancel_left, ← Matrix.map_mul,
      ← Matrix.map_mul, e2, map_smul_one, map_smul_one, smul_smul, ← hu, map_pow, map_pow, Mor.morphism_map_ainf,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _), ← mul_pow,
      mul_comm]
    congr 5
    change φA (tm _ - 1) = _
    rw [map_sub, frobenius_teichmuller_ainf, map_one]; rfl
  · rw [Matrix.mul_assoc, hb, hX.2, Matrix.map_mul, ← Matrix.mul_assoc]
    congr 1
    conv_lhs => rw [e1, Matrix.map_mul, Matrix.map_mul]
    congr 1 <;> (ext i j; simp [Mor.morphism_map_toBmax])
  · obtain ⟨U, h1, h2⟩ := (hn i j).2
    refine ⟨U, h1, fun g hg => ?_⟩
    simp only [hb, Matrix.map_apply, RingHom.comp_apply, Mor.morphism_map_toBmax, σR_φR]
    exact congrArg _ (congrArg _ (h2 g hg))
  · rw [e1, ← ιH_eq hD, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
    congr 1
    · ext i j; exact deRhamEmbedding_toBmax hD _
    · congr 1; ext i j; exact deRhamEmbedding_toBmax hD _
end
end PadicHodge
end
section

open scoped TensorProduct Matrix Classical
open Ideal

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {n : ℕ}

theorem hodgeTateSpace_congr' {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (h : ∀ g ∈ H, ρ' g = ρ g) (γ i) :
    HodgeTateSpace H ρ' γ i = HodgeTateSpace H ρ γ i := by
  ext x
  exact and_congr_left' (forall₂_congr fun g hg => by rw [h g hg])
theorem σR_alg (g : Γ p) (r : IntegersTensorAinf E) :
    (mσ _ g).R (algebraMap _ _ r) = algebraMap _ (AinfWithCoefficients p (OE E)) (coeffTensorMap _ (σA g) r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [coeffTensorMap, Mor.R_tmul, mσ]
  | add a b ha hb => simp only [map_add, ha, hb]
theorem teichmuller_dvd_galois_teichmuller (hF : T.TiltProperties p) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (g : Γ p) (x : Fl p) :
    tx A x ∣ (mσ A g).B (tx A x) := by
  rw [tx, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]
  refine map_dvd _ (map_dvd _ ?_)
  have : (mσ A g).f (tm x) = tm (σF g x) := by simp [mσ, σA, WittVector.map_teichmuller]
  rw [this]
  refine map_dvd (WittVector.teichmuller p) ((hF.dvd _ _).2 (le_of_eq ?_))
  rw [nF, untilt_σF]; exact norm_σC g _

theorem step_one (hF : T.TiltProperties p) (hA : T.Ai p) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hM : T.AmaxCoefficientProperties p A)
    {h : ℕ} {𝒜 ℬ : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} (hn : ∀ i j, IsNiceWithCoefficients (𝒜 i j))
    (e : 𝒜 * ℬ = iR p A (xi p) ^ h • (1 : Matrix _ _ _)) {lam : Sg E → Fin n → ℕ}
    (P Q Z r U : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (X b : GL (Fin n) (BmaxPlusWithCoefficients p A)) (c : ℕ) (g : Γ p)
    (hX : ∃ x, nF x < 1 ∧ ∀ i j, tx A x ∣ (X.val - 1) i j) (hP : P = Z * X.val)
    (hPQ : P * Q = tB p A ^ c • (1 : Matrix _ _ _))
    (hb : b.val = 𝒜.map ((rB p A).comp ((mφ p A).R.comp (mπ p A).R))) (phi : P.map (mφ p A).B = P * b.val)
    (gb : b.val.map (mσ A g).B = b.val) (hr : r.map (mφ p A).B = r)
    (hU : ∃ x, nF x < 1 ∧ ∀ i j, tx A x ∣ U i j) (hZ : r * Z.map (mσ A g).B = Z * (1 + U)) :
    r * P.map (mσ A g).B = P := by
  obtain ⟨x, x1, x2⟩ := hX
  obtain ⟨y, y1, y2⟩ := hU
  obtain ⟨w, w1, w2⟩ := exists_common_divisor_nF_lt_one hF ![x, y] (by simp [Fin.forall_fin_two, x1, y1])
  have t1 : ∀ k, tx A w ∣ tx A (![x, y] k) := fun k =>
    map_dvd _ (map_dvd _ (map_dvd (WittVector.teichmuller p) (w2 k)))
  let Y := X⁻¹.val * ((1 + U) * X.val.map (mσ A g).B)
  have e1 : r * P.map (mσ A g).B = P * Y := by
    rw [hP, Matrix.map_mul, ← Matrix.mul_assoc, hZ, Matrix.mul_assoc, Matrix.mul_assoc,
      Units.mul_inv_cancel_left]
  have e2 : Y * b.val = b.val * Y.map (mφ p A).B := by
    have h1 := congrArg (·.map (mφ p A).B) e1
    have h2 : (P.map (mσ A g).B).map (mφ p A).B = P.map (mσ A g).B * b.val := by
      rw [← gb, ← Matrix.map_mul, ← phi]; ext1 i j; exact (σB_φB g _).symm
    simp only [Matrix.map_mul, hr, h2, phi] at h1
    rw [← Matrix.mul_assoc, e1] at h1
    have h3 := congrArg (Q * ·) h1
    simp only [← Matrix.mul_assoc, mul_comm_of_smul (pow_mem hM.t_nzd c) hPQ, Matrix.smul_mul,
      Matrix.one_mul] at h3
    exact smul_cancel (pow_mem hM.t_nzd c) h3
  have := (dworkA hF hA hM n h 𝒜 ℬ hn e).2 (Y - 1) ⟨w, w1, fun i j => by
      have e3 : Y - 1 = X⁻¹.val * ((X.val - 1).map (mσ A g).B - (X.val - 1) + U * X.val.map (mσ A g).B) := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), ← X.inv_mul,
          ← Matrix.mul_sub]
        congr 1; simp only [X.inv_mul, Matrix.add_mul, Matrix.one_mul]; abel
      rw [e3, Matrix.mul_apply]
      refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (dvd_add (dvd_sub
        ((t1 0).trans ((teichmuller_dvd_galois_teichmuller hF g x).trans (map_dvd _ (x2 k j)))) ((t1 0).trans (x2 k j))) ?_) _
      rw [Matrix.mul_apply]
      exact Finset.dvd_sum fun l _ => ((t1 1).trans (y2 k l)).mul_right _⟩ (by
      rw [← hb, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.sub_mul,
        Matrix.mul_sub, e2, Matrix.one_mul, Matrix.mul_one])
  rw [e1, sub_eq_zero.1 this, Matrix.mul_one]

theorem step_two [FiniteDimensional ℚ_[p] E] (hB : T.BdRPlusProperties p) (hC : T.Cmp p) (hCo : T.Core p)
    (hD : T.DeRhamRingEmbedding p (OE E)) (H : Subgroup (Γ p)) (ho : IsOpen (H : Set (Γ p)))
    (hE : ∀ g ∈ H, ∀ (σ : Sg E) a, g (σ a) = σ a) (P Q : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E))) (c : ℕ)
    (e : P * Q = xiD p (OE E) ^ c • (1 : Matrix (Fin n) (Fin n) _))
    (hr : ∀ g ∈ H, ∃ r : GL (Fin n) (BdRPlusWithCoefficients p (OE E)), r.val * P.map (gD _ g) = P) :
    ∃ (lam : Sg E → Fin n → ℕ) (γ M : GL (Fin n) (BdRPlusWithCoefficients p (OE E))), (∀ σ, Antitone (lam σ)) ∧
      (∀ g ∈ H, γ.val.map (gD _ g) = γ.val) ∧ P * γ.val = M.val * Del lam (AlgHom.id _ _) := by
  obtain ⟨f, -, hf⟩ := hB.alg
  have cg : ∀ g ∈ H, ∀ σ y, cS hC σ (gD _ g y) = σDp g (cS hC σ y) := fun g hg σ y => by
    obtain ⟨b, rfl⟩ := (cmp E hC).surjective y
    rw [gD_cmp_eq_cmp_galois hC g (hE g hg), cS_cmp, cS_cmp]
  have ext : ∀ X Y : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E)), (∀ σ, X.map (cS hC σ) = Y.map (cS hC σ)) →
      X = Y := fun X Y h => Matrix.ext fun i j => (cmp E hC).symm.injective (funext fun σ =>
        congrFun (congrFun (h σ) i) j)
  have glue : ∀ x : Sg E → GL (Fin n) (BdRPlus p), ∃ y : GL (Fin n) (BdRPlusWithCoefficients p (OE E)),
      ∀ σ, y.val.map (cS hC σ) = (x σ).val := fun x => by
    have k : ∀ (x : Sg E → GL (Fin n) (BdRPlus p)) σ, (Matrix.of fun i j => cmp E hC fun σ =>
        (x σ).val i j).map (cS hC σ) = (x σ).val := fun x σ => Matrix.ext fun i j => cS_cmp hC σ _
    have := ext ((Matrix.of fun i j => cmp E hC fun σ => (x σ).val i j) *
        Matrix.of fun i j => cmp E hC fun σ => (x σ)⁻¹.val i j) 1 fun σ => by
      rw [Matrix.map_mul, k x, k fun σ => (x σ)⁻¹, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, k x⟩
  choose γ M lam h1 h2 h3 using fun σ => hCo n c H (P.map (cS hC σ)) (Q.map (cS hC σ)) ho
    (by rw [← Matrix.map_mul, e, map_smul_one, map_pow, xiD, ← jD_aD_eq_rD_iR, ← cmp_const hC, cS_cmp,
      Matrix.map_one _ (map_zero _) (map_one _)])
    fun g hg => by
      obtain ⟨r, hr⟩ := hr g hg
      refine ⟨Matrix.GeneralLinearGroup.map (cS hC σ) r, ?_⟩
      conv_rhs => rw [← hr, Matrix.map_mul]
      congr 1; ext1 i j; exact (cg g hg σ _).symm
  obtain ⟨γ', k1⟩ := glue fun σ => Matrix.GeneralLinearGroup.map f (γ σ)
  obtain ⟨M', k2⟩ := glue M
  refine ⟨lam, γ', M', h1, fun g hg => ext _ _ fun σ => ?_, ext _ _ fun σ => ?_⟩
  · ext1 i j
    have a1 := congrFun (congrFun (k1 σ) i) j
    have a2 := congrFun (congrFun (h2 σ g hg) i) j
    simp only [Matrix.map_apply, Matrix.GeneralLinearGroup.map_apply] at a1 a2 ⊢
    rw [cg g hg, a1, hf, hB.alg_σ, a2]
  · rw [Matrix.map_mul, Matrix.map_mul, k1, k2, Del_cmp hC, Matrix.diagonal_map (map_zero _)]
    simp only [cS_cmp, ← h3, ← hf]; rfl

set_option maxHeartbeats 800000 in
theorem start (B : Bas p) (hF : T.TiltProperties p) (hA : T.Ai p) (hB : T.BdRPlusProperties p) (hCo : T.Core p) (hT : T.CoeffAinfFacts p)
    (hZ : T.FrobeniusMatrixLifting p) (hTr : T.Trans p) (hEG : EmertonGeeBreuilKisinModules p) : T.Start p := by
  intro n h H ρ c1 c2 c3
  obtain ⟨K, hK, rfl⟩ := hTr.fixed H c1.1.1
  obtain ⟨π, hπ⟩ := (B.N.fin K hK).2.2
  obtain ⟨u, hu⟩ := hF.surj ⟨π, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rw [PadicComplex.norm_extends]; exact hπ.2.2.1.le)⟩
  have hu' : (u.untilt : ℂ_[p]) = π := by rw [hu]
  have u1 : nF u < 1 := by rw [nF, hu', PadicComplex.norm_extends]; exact hπ.2.2.1
  obtain ⟨E, ρ', hE0, hE, hρ⟩ := hTr.fld n _ ρ c1.1 c2 (IntermediateField.normalClosure ℚ_[p] K (Qp p))
    inferInstance
  obtain ⟨Y, 𝒜, ℬ, s1, s2, s3, s4⟩ := hEG n h K E ρ' π u (ep p) hK hE
    (fun γ a ha => hE0 ((γ.toAlgHom.comp K.val).fieldRange_le_normalClosure ⟨⟨a, ha⟩, rfl⟩))
    (crys_conj B.law 1 c1.1.1 le_rfl (fun g hg => by rw [one_mul, inv_one, mul_one]; exact hρ g hg) c1)
    (fun γ i hi => c3 γ i (by rwa [← hodgeTateSpace_congr' hρ])) hπ hu' hF.ep.1 hF.ep.2
  have hn : ∀ i j, Nice (𝒜 i j) := fun i j => nice_Sfr hF hT hE hK u1 (s1 i j)
  obtain ⟨⟨g₀, hg₀⟩, Z, Y', z1, z2, z3⟩ := int_basis hF hA B.N hT hZ Y 𝒜 ℬ s2 s3
  have hc := (B.N.fin E hE).1
  have hM := B.M _ hc
  have hD := B.D _ hc
  obtain ⟨X₀⟩ := hT.step E
  obtain ⟨S, S1, -, -, S4⟩ := hT.nice E hE
  let a := algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E))
  have hn' : ∀ i j, IsNiceWithCoefficients (𝒜.map a i j) := fun i j => by
    have := S4 _ ((S1 _).2 (hn i j)) _ (AlgHom.id _ _)
    rwa [tensorAinfMap_id] at this
  have mp : ∀ {x : Ainf p} {P Q : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)},
      P * Q = ((1 : OE E) ⊗ₜ[ℤ_[p]] (x ^ h)) • (1 : Matrix _ _ _) →
      P.map a * Q.map a = iR p _ x ^ h • (1 : Matrix _ _ _) := fun e => by
    rw [← Matrix.map_mul, e, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _), ← map_pow]; rfl
  have aφ : ∀ r, (mφ p _).R (a r) = a (coeffTensorMap _ φA r) := fun r => by simp [a, ← tensorAinfMap_id, tensorAinfMap_frobenius]
  have z2' : (Z.map a).map (mφ p _).R = Z.map a * 𝒜.map a := by
    rw [← Matrix.map_mul, ← z2]; ext1 i j; exact aφ _
  obtain ⟨X, b, P, Q, x1, x2, x3, x4, x5, x6, x7, z, x8⟩ := mkP hF hA hM hD hn' z2' (mp z3) (mp s3)
  obtain ⟨U₀, o1, o2⟩ := exists_open_and (smoothM _ _ x6) (exists_open_subgroup_fix_embeddings E)
  have ho := c1.1.1.inter o1
  have inv : ∀ g ∈ K.fixingSubgroup ⊓ U₀, (ρ' g).val.map ((rB p _).comp (aR p _)) * P.map (mσ _ g).B = P :=
    fun g hg => by
    obtain ⟨U, hU, -⟩ := s4 g hg.1
    have k1 : (ρ' g).val.map (algebraMap _ _) * Z.map (coeffTensorMap _ (σA g)) =
        Z * (1 + ((1 : OE E) ⊗ₜ[ℤ_[p]] ((tm (ep p) - 1) * tm u)) • U) :=
      Matrix.map_injective (f := (coeffTensorMap (OE E) (ainfToWittTilt (p := p))).toRingHom) ainfToWittTilt_inj (by
        simp only [Matrix.map_mul]
        erw [z1, ← hU, ← z1]
        congr 1
        · ext1 i j; exact (coeffTensorMap (OE E) ainfToWittTilt).commutes _
        · ext1 i j; exact (cmap_cmap_eq_of_comm_sq _ _ _ _ (σW_ainfToWittTilt g) _).symm)
    let f : IntegersTensorAinf E →+* BmaxPlusWithCoefficients p (OE E) := (rB p _).comp ((mφ p _).R.comp a)
    have k2 := congrArg (·.map f) k1
    simp only [Matrix.map_mul, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)] at k2
    refine step_one (E := E) (lam := fun _ _ => 0) hF hA hM hn' (mp s3) P Q (Z.map f) _ _ X b h g x1.1 x3 x4
      x2 x5 (o2 g hg.2).1 ?_ ⟨u, u1, fun i j => ?_⟩ (Eq.trans ?_ k2)
    · ext1 i j; simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mφ]
    · rw [map_smul_one]
      refine Dvd.dvd.mul_right ((frobenius_teichmuller_bmax (A := OE E) u ▸ dvd_pow_self _ (Fact.out : p.Prime).ne_zero).trans ?_) _
      rw [tx, Mor.morphism_map_toBmax]
      exact map_dvd _ (map_dvd _ (map_dvd a (show (1 : OE E) ⊗ₜ[ℤ_[p]] tm u ∣ _ from
        ⟨1 ⊗ₜ (tm (ep p) - 1), by simp [mul_comm]⟩)))
    · congr 1
      · ext1 i j; exact congrArg (rB p _) ((mφ p _).morphism_map_coeff _).symm
      · ext1 i j; simp [f, Mor.morphism_map_toBmax, σR_φR, a, σR_alg]
  obtain ⟨v, hv⟩ := hD.iota_t
  obtain ⟨lam, γ, M, l1, l2, l3⟩ := step_two hB B.C hCo hD (K.fixingSubgroup ⊓ U₀) ho (fun g hg => (o2 g hg.2).2)
    (P.map (ιH hD)) (v.val ^ h • Q.map (ιH hD)) h (by
      rw [Matrix.mul_smul, ← Matrix.map_mul, x4, map_smul_one, smul_smul, map_pow, ← mul_pow, mul_comm,
        ιH_eq, hv, ← ιH_eq hD, Matrix.map_one _ (map_zero _) (map_one _)])
    fun g hg => ⟨Matrix.GeneralLinearGroup.map ((ιH hD).comp ((rB p _).comp (aR p _))) (ρ' g), by
      conv_rhs => rw [← inv g hg, Matrix.map_mul]
      congr 1; ext1 i j
      simp only [Matrix.map_apply, ιH_eq, hD.iota_σ]⟩
  let δ : Dat lam (AlgHom.id ℤ_[p] (OE E)) := ⟨P, Q, h, x4, b, x5, x6, γ, M, ιH_eq hD ▸ l3⟩
  have d1 : (𝒜.map a).map (coeffAinfToBdRPlus p _) * X.val.map (iota p _) * γ.val = (z⁻¹ * M).val * Del lam (AlgHom.id _ _) := by
    rw [Units.val_mul, Matrix.mul_assoc (Units.val _), ← l3, ιH_eq, x8]
    simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
  obtain ⟨H₁, ρ₁, g1⟩ := (B.L _ E n lam _ δ hc).gal fun i j =>
    ⟨K.fixingSubgroup ⊓ U₀, ho, fun g hg => congrFun (congrFun (l2 g hg) i) j⟩
  have att : IsAttachedToMatrix lam 𝒜 ρ := ⟨δ, ⟨X, _, x1, x2, d1⟩, IsAttachedToDatum.left
    (fun _ _ => ⟨δ, H₁, ρ₁, rfl, fun _ _ => ⟨0, 0, by simp⟩, g1, .refl⟩)
    (.single (.inl ⟨K.fixingSubgroup ⊓ U₀ ⊓ H₁, 1, crys_conj B.law 1 (ho.inter g1.op)
      (inf_le_left.trans inf_le_left) (by simp) c1, fun g hg => c2 g hg.1.1, isIntegralRepOn_toAlgClosure _ _, fun g hg => by
        rw [one_mul, inv_one, mul_one, ← hρ g hg.1.1, toL, toL, show ρ₁ g = ρ' g from Units.ext
          (δ.galois_matrix_unique₂ (B.c _ hc) hM g ((g1.inv g hg.2).trans (inv g hg.1).symm))]⟩))⟩
  obtain ⟨H₂, H₃, ex⟩ := att.exact hD
  obtain ⟨N, st, t, rfl, t2, rfl⟩ := chain hB B.C hT hD X₀ (one_tmul_xi_mem_nonZeroDivisors hF) (h * n) _ lam l1 rfl 𝒜 hn
    ⟨ℬ.det, by rw [← Matrix.det_mul, s3]; simp [pow_mul]⟩ H₂ H₃ ex
  refine ⟨E, hE, X₀, N, st, t, ⟨t2, H₂, H₃, ex⟩, ⟨g₀, fun ψ => ?_⟩, att⟩
  erw [mat_red]
  ext1 i j
  exact (φF_eq X₀ st _).trans (hg₀ ψ i j)
end
end PadicHodge
end
