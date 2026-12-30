import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.ReesTaylor
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.CoefficientNorm

open MvPolynomial Matrix WittVector Fintype
noncomputable section
namespace MumfordTateTateForms.AW
open MumfordTateTateForms.AS (hd)
variable {q : ℕ} [hq : Fact q.Prime] {w : ℕ} {σ R S : Type} [Fintype σ] [DecidableEq σ] [CommRing R] [CommRing S]

theorem tr_iff {x y : WittVector q R} : WittVector.truncate w x = WittVector.truncate w y ↔ ∀ i < w, x.coeff i = y.coeff i :=
  (RingHom.sub_mem_ker_iff _).symm.trans sub_mem_verschiebungIdeal_iff
variable (w) in
def AffineWittVector (c : Matrix σ σ (WittVector q R)) (b : σ → WittVector q R) (e : σ) : WittVector q (Pu w σ R) :=
  ∑ e', .map C (c e e') * UU q w R e' + .map C (b e)
omit [DecidableEq σ] in
theorem tau_X (c : Matrix σ σ (WittVector q R)) (b : σ → WittVector q R) (x : σ × Fin w) :
    tau q w c b (X x) = (AffineWittVector w c b x.1).coeff x.2 := aeval_X _ _
omit hq [Fintype σ] [DecidableEq σ] in
theorem universalWitt_coeff (e : σ) {i : ℕ} (h : i < w) : (UU q w R e).coeff i = X (e, ⟨i, h⟩) := dif_pos h
omit [Fintype σ] [DecidableEq σ] in
theorem wittMap_algHom_map_C (φ : Pu w σ R →ₐ[R] Pu w σ R) (x : WittVector q R) :
    WittVector.map (φ : Pu w σ R →+* Pu w σ R) (WittVector.map C x) = WittVector.map C x :=
  WittVector.ext fun i => φ.commutes _
omit [DecidableEq σ] in
theorem truncate_map_wittAffine_universalWitt (c : Matrix σ σ (WittVector q R)) (b : σ → WittVector q R) (e : σ) :
    WittVector.truncate w (WittVector.map (tau q w c b : Pu w σ R →+* Pu w σ R) (UU q w R e)) = WittVector.truncate w (AffineWittVector w c b e) :=
  tr_iff.2 fun i hi => by rw [map_coeff, universalWitt_coeff e hi]; exact tau_X c b _
theorem affineUniversalWitt_one (b : σ → WittVector q R) (e : σ) : AffineWittVector w 1 b e = UU q w R e + .map C (b e) := by
  rw [AffineWittVector, Finset.sum_eq_single e, Matrix.one_apply_eq, map_one, one_mul]
  · intro e' _ h
    rw [Matrix.one_apply_ne h.symm, map_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
theorem tau_one : tau q w (1 : Matrix σ σ (WittVector q R)) 0 = AlgHom.id _ _ :=
  algHom_ext fun x => by rw [tau_X, affineUniversalWitt_one, Pi.zero_apply, map_zero, add_zero, universalWitt_coeff _ x.2.2]; rfl
omit [DecidableEq σ] in
theorem lin_aux {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (c c' : Matrix σ σ A) (b b' : σ → A) (u : σ → B) (e : σ) :
    ∑ e', f (c e e') * (∑ a, f (c' e' a) * u a + f (b' e')) + f (b e) = ∑ a, f ((c * c') e a) * u a + f ((c *ᵥ b' + b) e) := by
  simp only [Matrix.mul_apply, Pi.add_apply, mulVec, dotProduct, map_add, map_sum, map_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul, mul_assoc, add_assoc]
  rw [Finset.sum_comm]
omit [DecidableEq σ] in
theorem tau_comp (c c' : Matrix σ σ (WittVector q R)) (b b' : σ → WittVector q R) :
    (tau q w c' b').comp (tau q w c b) = tau q w (c * c') (c *ᵥ b' + b) := by
  refine algHom_ext fun x => ?_
  rw [AlgHom.comp_apply, tau_X, tau_X]
  refine (tr_iff (x := WittVector.map (tau q w c' b' : Pu w σ R →+* Pu w σ R) (AffineWittVector w c b x.1))).1 ?_ _ x.2.2
  rw [AffineWittVector, AffineWittVector, ← lin_aux (WittVector.map C) c c' b b']
  simp only [map_add, map_sum, map_mul, wittMap_algHom_map_C, truncate_map_wittAffine_universalWitt, AffineWittVector]
omit [DecidableEq σ] in
theorem tau_congr {c c' : Matrix σ σ (WittVector q R)} {b b' : σ → WittVector q R} (hc : ∀ x y, c x y - c' x y ∈ VI q R w)
    (hb : ∀ x, b x - b' x ∈ VI q R w) : tau q w c b = tau q w c' b' := by
  have h : ∀ {x y : WittVector q R}, x - y ∈ VI q R w →
      WittVector.truncate w (WittVector.map (C : R →+* Pu w σ R) x) = WittVector.truncate w (WittVector.map C y) :=
    fun h => tr_iff.2 fun i hi => by rw [map_coeff, map_coeff, sub_mem_verschiebungIdeal_iff.1 h i hi]
  refine algHom_ext fun x => ?_
  rw [tau_X, tau_X]
  refine tr_iff.1 ?_ _ x.2.2
  simp only [AffineWittVector, map_add, map_sum, map_mul]
  rw [h (hb _)]
  exact congrArg (· + _) (Finset.sum_congr rfl fun e _ => by rw [h (hc _ _)])
omit [DecidableEq σ] in
theorem tau_gam (c : Matrix σ σ (WittVector q R)) (b : σ → WittVector q R) : (tau q w c b).comp (gam q w σ R) =
    (gam q w σ R).comp (aff w (fun l => c.map (ghostComponent l)) fun l e => ghostComponent l (b e)) := by
  refine algHom_ext fun x => ?_
  have := gh_congr ((RingHom.sub_mem_ker_iff _).2 (truncate_map_wittAffine_universalWitt c b x.1)) x.2.2
  rw [gh_map, AffineWittVector] at this
  simp only [map_add, map_sum, map_mul, gh_map] at this
  simp only [AlgHom.comp_apply, gam, aff, aeval_X, map_add, map_sum, map_mul, algHom_C, algebraMap_eq, Matrix.map_apply]
  exact this
omit [Fintype σ] [DecidableEq σ] in
theorem map_universalWitt (f : R →+* S) (e : σ) : WittVector.map (MvPolynomial.map f) (UU q w R e) = UU q w S e :=
  WittVector.ext fun i => by
    rw [map_coeff, UU, UU, coeff_mk, coeff_mk]
    split_ifs <;> simp
omit [DecidableEq σ] in
theorem tau_map (c : Matrix σ σ (WittVector q R)) (b : σ → WittVector q R) (f : R →+* S) (p : Pu w σ R) :
    MvPolynomial.map f (tau q w c b p) = tau q w (c.map (WittVector.map f)) (fun e => .map f (b e)) (MvPolynomial.map f p) := by
  have h : ∀ x : WittVector q R, WittVector.map (MvPolynomial.map f : Pu w σ R →+* Pu w σ S) (WittVector.map C x) =
      WittVector.map C (WittVector.map f x) := fun x => WittVector.ext fun i => map_C _ _
  induction p using MvPolynomial.induction_on with
  | C a => rw [map_C, algHom_C, algHom_C, algebraMap_eq, algebraMap_eq, map_C]
  | add p p' h1 h2 => simp only [map_add, h1, h2]
  | mul_X p x h1 =>
    rw [map_mul, map_mul, map_mul, map_mul, h1, map_X, tau_X, tau_X, ← map_coeff]
    simp only [AffineWittVector, map_add, map_sum, map_mul, h, map_universalWitt, Matrix.map_apply]
theorem tr_unit (h : (q : R) = 0) (x : WittVector q R) (hx : IsUnit (x.coeff 0)) : IsUnit (WittVector.truncate w x) := by
  have h1 : x - teichmuller q (x.coeff 0) ∈ VI q R 1 := sub_mem_verschiebungIdeal_iff.2 fun i hi => by
    obtain rfl : i = 0 := by omega
    rfl
  have h2 : IsNilpotent (WittVector.truncate w (x - teichmuller q (x.coeff 0))) := ⟨w, by rw [← map_pow]; exact pow_mem_verschiebungIdeal h h1 w⟩
  have h3 := h2.isUnit_add_right_of_commute ((hx.map (teichmuller q)).map (WittVector.truncate w)) (Commute.all _ _)
  rwa [← map_add, sub_add_cancel] at h3
theorem inv_aux {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Surjective f) (c : Matrix σ σ A) (h : IsUnit (f c.det)) :
    ∃ c₁ : Matrix σ σ A, ∀ x y, (c * c₁ - 1) x y ∈ RingHom.ker f ∧ (c₁ * c - 1) x y ∈ RingHom.ker f := by
  obtain ⟨v, hv⟩ := h.exists_left_inv
  obtain ⟨u, rfl⟩ := hf v
  refine ⟨u • c.adjugate, fun x y => ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_adjugate, adjugate_mul, and_self, RingHom.mem_ker]
  simp [← mul_assoc, hv]
theorem tau_inv (c : Matrix σ σ (WittVector q R)) (h : (q : R) = 0) (hc : IsUnit (c.map (·.coeff 0))) :
    ∃ c₁ : Matrix σ σ (WittVector q R), ∀ x y, (c * c₁ - 1) x y ∈ VI q R w ∧ (c₁ * c - 1) x y ∈ VI q R w := by
  refine inv_aux _ (WittVector.truncate_surjective q w R) c (tr_unit h _ ?_)
  rw [← WittVector.constantCoeff_apply, RingHom.map_det]
  exact (isUnit_iff_isUnit_det _).1 hc

theorem Fil.mono {τ : Type} {D : ℕ → AddSubgroup S} (hD : Fil D) (z : τ → S) (v : τ → ℕ) (δ : ℕ) (hz : ∀ x, z x ∈ D (δ * v x)) (m : τ →₀ ℕ) :
    (m.prod fun i k => z i ^ k) ∈ D (δ * Finsupp.weight v m) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine hD.prod _ fun i _ => ?_
  rw [smul_eq_mul, mul_left_comm]
  exact hD.pow (hz i) _
omit [DecidableEq σ] in
theorem filtered_affineUniversalWitt {D : ℕ → AddSubgroup (Pu w σ R)} (hD : Fil D) (δ δ' : ℕ) (c : Matrix σ σ (WittVector q R)) (b : σ → WittVector q R)
    (hc : ∀ x y, FD q w D δ (.map C (c x y))) (hb : ∀ x, FD q w D δ (.map C (b x))) (hU : ∀ e, FD q w D δ' (UU q w R e)) (e : σ) :
    FD q w D (δ + δ') (AffineWittVector w c b e) :=
  FD.add hD (FD.sum hD _ fun _ _ => FD.mul hD (hc _ _) (hU _)) (FD.mono hD (Nat.le_add_right _ _) (hb _))
def coeffFiltrationSubgroup (τ : Type) (d : ℕ → AddSubgroup R) (n : ℕ) : AddSubgroup (MvPolynomial τ R) where
  carrier := {p | ∀ m, p.coeff m ∈ d n}
  add_mem' := fun {a b} ha hb m => by rw [MvPolynomial.coeff_add]; exact add_mem (ha m) (hb m)
  zero_mem' := fun _ => zero_mem _
  neg_mem' := fun {a} ha m => by rw [MvPolynomial.coeff_neg]; exact neg_mem (ha m)
theorem monomial_mem_coeffFiltrationSubgroup {τ : Type} {d : ℕ → AddSubgroup R} {n : ℕ} {a : R} (h : a ∈ d n) (m : τ →₀ ℕ) : monomial m a ∈ coeffFiltrationSubgroup τ d n := fun m' => by
  classical
  rw [coeff_monomial]
  split_ifs
  · exact h
  · exact zero_mem _
theorem isFiltration_coeffFiltrationSubgroup (τ : Type) {d : ℕ → AddSubgroup R} (hd : Fil d) : Fil (coeffFiltrationSubgroup τ d) := by
  classical
  refine ⟨fun _ _ h _ hp m => hd.1 h (hp m), monomial_mem_coeffFiltrationSubgroup hd.2.1 0, fun i j x hx y hy m => ?_⟩
  rw [coeff_mul]
  exact sum_mem fun c _ => hd.2.2 _ _ _ (hx _) _ (hy _)
omit [DecidableEq σ] in
theorem tau_fil (c : Matrix σ σ (WittVector q R)) (b : σ → WittVector q R) (d : ℕ → AddSubgroup R) (δ : ℕ) (hd : Fil d)
    (hc : ∀ x y, FD q w d δ (c x y)) (hb : ∀ x, FD q w d δ (b x)) (m m') :
    (tau q w c b (monomial m 1)).coeff m' ∈ d (δ * Finsupp.weight (wt q w) m) := by
  rw [tau, aeval_monomial, map_one, one_mul]
  refine (isFiltration_coeffFiltrationSubgroup _ hd).mono _ (wt q w) δ (fun x => ?_) m m'
  refine filtered_affineUniversalWitt (isFiltration_coeffFiltrationSubgroup _ hd) δ 0 c b (fun x y i hi => monomial_mem_coeffFiltrationSubgroup (hc x y i hi) 0) (fun x i hi => monomial_mem_coeffFiltrationSubgroup (hb x i hi) 0)
    (fun e i hi => ?_) x.1 x.2 x.2.2
  rw [universalWitt_coeff e hi, zero_mul]
  exact monomial_mem_coeffFiltrationSubgroup hd.2.1 _
def weightedDegreeSubgroup {τ : Type} (R : Type) [CommRing R] (v : τ → ℕ) (n : ℕ) : AddSubgroup (MvPolynomial τ R) where
  carrier := {p | ∀ m, n < Finsupp.weight v m → p.coeff m = 0}
  add_mem' := fun {a b} ha hb m h => by rw [MvPolynomial.coeff_add, ha m h, hb m h, add_zero]
  zero_mem' := fun _ _ => rfl
  neg_mem' := fun {a} ha m h => by rw [MvPolynomial.coeff_neg, ha m h, neg_zero]
theorem mem_weightedDegreeSubgroup {τ : Type} {v : τ → ℕ} {n : ℕ} {p : MvPolynomial τ R} : p ∈ weightedDegreeSubgroup R v n ↔ weightedTotalDegree v p ≤ n := by
  rw [weightedTotalDegree, Finset.sup_le_iff]
  refine forall_congr' fun m => ?_
  rw [mem_support_iff, ← not_le, not_imp_comm]
theorem monomial_mem_weightedDegreeSubgroup {τ : Type} (v : τ → ℕ) (m : τ →₀ ℕ) (a : R) : monomial m a ∈ weightedDegreeSubgroup R v (Finsupp.weight v m) := fun m' h => by
  classical
  rw [coeff_monomial, if_neg]
  rintro rfl
  exact lt_irrefl _ h
theorem C_mem_weightedDegreeSubgroup {τ : Type} (v : τ → ℕ) (a : R) : C a ∈ weightedDegreeSubgroup R v 0 := by
  have := monomial_mem_weightedDegreeSubgroup v 0 a
  rwa [map_zero] at this
theorem X_mem_weightedDegreeSubgroup {τ : Type} (v : τ → ℕ) (x : τ) : (X x : MvPolynomial τ R) ∈ weightedDegreeSubgroup R v (v x) := by
  have := monomial_mem_weightedDegreeSubgroup v (Finsupp.single x 1) (1 : R)
  rwa [Finsupp.weight_single, one_smul] at this
theorem isFiltration_weightedDegreeSubgroup {τ : Type} (v : τ → ℕ) : Fil (weightedDegreeSubgroup R v) := by
  classical
  refine ⟨fun _ _ h _ hp m hm => hp m (h.trans_lt hm), C_mem_weightedDegreeSubgroup v 1, fun i j x hx y hy m hm => ?_⟩
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hc, map_add] at hm
  by_cases h : i < Finsupp.weight v c.1
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by omega), mul_zero]
theorem weightedTotalDegree_aeval_le {τ : Type} (v : τ → ℕ) (z : τ → MvPolynomial τ R) (hz : ∀ x, z x ∈ weightedDegreeSubgroup R v (1 * v x)) (p : MvPolynomial τ R) :
    weightedTotalDegree v (aeval z p) ≤ weightedTotalDegree v p := by
  rw [← mem_weightedDegreeSubgroup, aeval_def, eval₂_eq]
  refine sum_mem fun m hm => (isFiltration_weightedDegreeSubgroup v).1 ?_ ((isFiltration_weightedDegreeSubgroup v).2.2 _ _ _ (C_mem_weightedDegreeSubgroup v _) _ ((isFiltration_weightedDegreeSubgroup v).mono z v 1 hz m))
  rw [zero_add, one_mul]
  exact le_weightedTotalDegree v hm
omit hq [Fintype σ] [DecidableEq σ] in
theorem filtered_weightedDegree_universalWitt (e : σ) : FD q w (weightedDegreeSubgroup R (wt q w)) 1 (UU q w R e) := fun i hi => by
  rw [universalWitt_coeff e hi, one_mul]
  exact X_mem_weightedDegreeSubgroup (wt q w) (e, ⟨i, hi⟩)
omit [DecidableEq σ] in
theorem tau_wt (c : Matrix σ σ (WittVector q R)) (b : σ → WittVector q R) (p : Pu w σ R) :
    weightedTotalDegree (wt q w) (tau q w c b p) ≤ weightedTotalDegree (wt q w) p := by
  have h : ∀ x : WittVector q R, FD q w (weightedDegreeSubgroup R (wt (σ := σ) q w)) 0 (.map C x) := fun x i _ => by
    rw [zero_mul, map_coeff]; exact C_mem_weightedDegreeSubgroup _ _
  have h2 := filtered_affineUniversalWitt (isFiltration_weightedDegreeSubgroup (wt (σ := σ) q w)) 0 1 c b (fun _ _ => h _) (fun _ => h _) filtered_weightedDegree_universalWitt
  rw [zero_add] at h2
  exact weightedTotalDegree_aeval_le (wt q w) (fun x => (AffineWittVector w c b x.1).coeff x.2) (fun x => h2 x.1 x.2 x.2.2) p
omit [Fintype σ] [DecidableEq σ] in
theorem coeffL1Seminorm_ghost_universalWitt_le (N : RingSeminorm R) (h1 : N 1 ≤ 1) (e : σ) (l : ℕ) : coeffL1Seminorm _ N (ghostComponent l (UU q w R e)) ≤ q ^ q ^ l := by
  refine seminorm_ghostComponent_le _ (by rwa [coeffL1Seminorm_one]) _ (fun j => ?_) l
  rw [UU, coeff_mk]
  split_ifs
  · rwa [coeffL1Seminorm_X]
  · rw [map_zero]; exact zero_le_one
omit [DecidableEq σ] in
theorem tau_norm (c : Matrix σ σ (WittVector q R)) (b : σ → WittVector q R) (N : RingSeminorm R) (H : ℝ) (h1 : N 1 ≤ 1)
    (h2 : ∀ y, N (q * y) = q * N y) (hH : 1 ≤ H)
    (h : ∀ l < w, ∀ x, N (ghostComponent l (b x)) ≤ H ^ q ^ l ∧ ∀ y, N (ghostComponent l (c x y)) ≤ H ^ q ^ l) (m) :
    n1 N (tau q w c b (monomial m 1)) ≤ ((card σ + 1) * q * H) ^ Finsupp.weight (wt q w) m := by
  have h1' : coeffL1Seminorm (σ × Fin w) N 1 ≤ 1 := by rwa [coeffL1Seminorm_one]
  rw [tau, aeval_monomial, map_one, one_mul]
  refine sn_mono (coeffL1Seminorm _ N) h1' _ (wt q w) _ (fun x => seminorm_coeff_le_of_ghostComponent_le (w := w) _ h1' (coeffL1Seminorm_natCast_mul N h2) _ _ (fun l hl => ?_) _ x.2.2) m
  simp only [map_add, map_sum, map_mul, gh_map]
  have a : coeffL1Seminorm _ N (∑ e, C (ghostComponent l (c x.1 e)) * ghostComponent l (UU q w R e)) ≤ card σ * (H ^ q ^ l * q ^ q ^ l) := by
    refine (coeffNorm_sum_le₂ _ _ _).trans ((Finset.sum_le_sum (g := fun _ => H ^ q ^ l * q ^ q ^ l) fun e _ =>
      coeffNorm_mul_le₂ _ (by rw [coeffL1Seminorm_C]; exact (h l hl _).2 e) (coeffL1Seminorm_ghost_universalWitt_le N h1 e l)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have b' := (h l hl x.1).1
  have e1 : (1 : ℝ) ≤ q ^ q ^ l := one_le_pow₀ (by exact_mod_cast hq.out.one_le)
  have e2 : (1 : ℝ) ≤ H ^ q ^ l := one_le_pow₀ hH
  have e3 : (card σ + 1 : ℝ) ≤ (card σ + 1) ^ q ^ l :=
    le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (card σ)]) (pow_ne_zero _ hq.out.ne_zero)
  refine (map_add_le_add _ _ _).trans ?_
  rw [coeffL1Seminorm_C, mul_pow, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right e3 (by positivity : (0 : ℝ) ≤ q ^ q ^ l * H ^ q ^ l), mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ H ^ q ^ l)]

theorem tauStatement_holds : TauStmt q w := fun _ _ _ _ _ c c' b b' =>
  ⟨tau_one, tau_comp c c' b b', tau_congr, tau_wt c b, tau_gam c b, fun _ _ => tau_map c b, tau_inv c, tau_fil c b, tau_norm c b⟩
end MumfordTateTateForms.AW
