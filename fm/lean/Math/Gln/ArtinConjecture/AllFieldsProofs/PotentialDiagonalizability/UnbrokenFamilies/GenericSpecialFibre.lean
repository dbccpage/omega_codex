import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenFamilies.Digits
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NilpotencyTransferInFamily
open PadicHodge Polynomial
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {S : Subring (Fl p)}

abbrev GenericPointField (S : Subring (Fl p)) : Type := AlgebraicClosure (FractionRing (Polynomial (R0 S)))

def kap (S : Subring (Fl p)) : Polynomial (R0 S) →+* GenericPointField S :=
  (algebraMap (FractionRing (Polynomial (R0 S))) (GenericPointField S)).comp
    (algebraMap (Polynomial (R0 S)) (FractionRing (Polynomial (R0 S))))

theorem kap_inj : Function.Injective (kap S) :=
  (algebraMap (FractionRing (Polynomial (R0 S))) (GenericPointField S)).injective.comp (IsFractionRing.injective _ _)

namespace SpecialFibreDVRData
variable (D : SpecialFibreDVRData S)

def iota : Polynomial S →+* PowerSeries (GenericPointField S) :=
  Polynomial.eval₂RingHom ((PowerSeries.map ((kap S).comp Polynomial.C)).comp (ser D))
    (PowerSeries.C (kap S Polynomial.X))

theorem iota_C (y : S) : D.iota (Polynomial.C y) = PowerSeries.map ((kap S).comp Polynomial.C) (ser D y) := by
  simp [iota]

theorem iota_X : D.iota Polynomial.X = PowerSeries.C (kap S Polynomial.X) := by
  simp [iota]

theorem iota_fr (φ : S →+* S) (hφ : ∀ y : S, ((φ y : S) : Fl p) = frobenius (Fl p) p (y : Fl p)) (f : ℕ)
    (hcst : ∀ y : Fl p, y ∈ S → pi0 p y = y → (frobenius (Fl p) p)^[f] y = y) (a : Polynomial S) :
    D.iota (a.map (φ ^ f)) = fr (p ^ f) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (D.iota a) := by
  have : D.iota.comp (mapRingHom (φ ^ f)) =
      (fr (p ^ f) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).comp D.iota := by
    apply Polynomial.ringHom_ext
    · intro y
      simp only [RingHom.comp_apply, coe_mapRingHom, map_C, iota_C]
      rw [D.ser_frob φ hφ f hcst, map_fr]
    · simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_X, iota_X, fr_C]
  exact RingHom.congr_fun this a

theorem constantCoeff_iota (a : Polynomial S) :
    PowerSeries.constantCoeff (D.iota a) = kap S (a.map D.constantTermHom) := by
  have : PowerSeries.constantCoeff.comp D.iota = (kap S).comp (mapRingHom D.constantTermHom) := by
    apply Polynomial.ringHom_ext
    · intro y
      simp only [RingHom.comp_apply, iota_C, coe_mapRingHom, map_C]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, D.constantCoeff_e]
      rfl
    · simp [iota_X]
  exact RingHom.congr_fun this a

theorem coeff_iota (a : Polynomial S) (j : ℕ) :
    PowerSeries.coeff j (D.iota a) =
      kap S (∑ i ∈ a.support, Polynomial.C (PowerSeries.coeff j (ser D (a.coeff i))) * Polynomial.X ^ i) := by
  rw [iota, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.comp_apply, ← map_pow, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, map_mul, map_pow]
  rfl

theorem iota_inj : Function.Injective D.iota := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  have h : ∀ j, (∑ i ∈ a.support, Polynomial.C (PowerSeries.coeff j (ser D (a.coeff i))) * Polynomial.X ^ i) = 0 :=
    fun j => kap_inj (by rw [← coeff_iota, ha, map_zero, map_zero])
  refine Polynomial.ext fun i => ?_
  rw [Polynomial.coeff_zero]
  by_contra hne
  have hi : i ∈ a.support := Polynomial.mem_support_iff.2 hne
  have : ser D (a.coeff i) = 0 := PowerSeries.ext fun j => by
    have := congrArg (fun P => Polynomial.coeff P i) (h j)
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
    rwa [Finset.sum_ite_eq, if_pos hi] at this
  exact hne (D.e_injective (this.trans (map_zero _).symm))

theorem lc_C_mul {k : Type} [Field k] (c : k) {F : PowerSeries k} (hc : c ≠ 0) (hF : F ≠ 0) :
    lc (PowerSeries.C c * F) = c * lc F := by
  have hC : PowerSeries.C c ≠ 0 := fun h => hc (by simpa using congrArg PowerSeries.constantCoeff h)
  rw [lc_mul hC hF]
  congr 1
  have : (PowerSeries.C c).order = ((0 : ℕ) : ℕ∞) :=
    PowerSeries.order_eq_nat.2 ⟨by simpa using hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [lc, this]
  simp

theorem smul_mulVec' {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R) (M : Matrix ι ι R) (v : ι → R) (a : ι) :
    ((c • M).mulVec v) a = c * (M.mulVec v) a := by
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem fr_ne {A : Type} [CommRing A] (q : ℕ) (hq : q ≠ 0) {F : PowerSeries A} (h : F ≠ 0) : fr q hq F ≠ 0 := by
  intro e
  have := order_fr q hq h
  rw [e, PowerSeries.order_zero] at this
  exact ENat.top_ne_coe _ this

theorem map_smul_mat {R T : Type} [CommRing R] [CommRing T] {ι : Type} (g : R →+* T) (c : R) (M : Matrix ι ι R) :
    (c • M).map g = g c • M.map g := by
  ext a b; simp

theorem root_inv (φ : S →+* S) (hφ : ∀ y : S, ((φ y : S) : Fl p) = frobenius (Fl p) p (y : Fl p)) (f : ℕ)
    (hf : 0 < f) (hcst : ∀ y : Fl p, y ∈ S → pi0 p y = y → (frobenius (Fl p) p)^[f] y = y)
    {ι : Type} [Fintype ι] [DecidableEq ι] (G' B : Matrix ι ι (Polynomial S)) (b κ : S) (hb : b ≠ 0) (hκ : κ ≠ 0)
    (hG : G'.det ≠ 0)
    (hstar : Polynomial.C b • G'.map (Polynomial.map (φ ^ f)) = Polynomial.C ((φ ^ f) b * κ) • (G' * B))
    (β : GenericPointField S) (hβ : β ≠ 0) (hr : ((B.map (mapRingHom D.constantTermHom)).map (kap S)).charpoly.IsRoot β) :
    β * lc (D.iota (Polynomial.C κ)) = 1 := by
  have hq : p ^ f ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hq2 : 2 ≤ p ^ f := by
    have := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  set Bi := B.map D.iota with hBi
  have hPk : Bi.map PowerSeries.constantCoeff = (B.map (mapRingHom D.constantTermHom)).map (kap S) := by
    ext a c; simp [Bi, constantCoeff_iota]
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hr
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hr
  have hv' : (Bi.map PowerSeries.constantCoeff).mulVec v = β • v := by
    rw [hPk]
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv
    rw [← hv]
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have hx := ext_eig (p ^ f) hq2 Bi β hβ v hv'
  set x : ι → PowerSeries (GenericPointField S) := fun c => PowerSeries.mk fun m => xs (p ^ f) hq2 Bi β v m c with hxdef
  have hx0 : x ≠ 0 := by
    intro h
    apply hv0
    funext c
    have := congrArg (fun z => PowerSeries.constantCoeff (z c)) h
    simp only [hxdef, Pi.zero_apply, map_zero] at this
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk] at this
    simpa [xs] using this
  set y := (G'.map D.iota).mulVec x with hy
  have hdet : (G'.map D.iota).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h => hG (D.iota_inj (h.trans (map_zero D.iota).symm))
  have hy0 : y ≠ 0 := fun h => hx0 (Matrix.eq_zero_of_mulVec_eq_zero hdet h)
  have hfrG : (G'.map (Polynomial.map (φ ^ f))).map D.iota =
      (G'.map D.iota).map (fr (p ^ f) hq) := by
    ext a c; simp [D.iota_fr φ hφ f hcst]
  have heq : ∀ a, D.iota (Polynomial.C b) * fr (p ^ f) hq (y a) =
      D.iota (Polynomial.C ((φ ^ f) b * κ)) * (PowerSeries.C β * y a) := by
    intro a
    have h1 := congrArg (fun M => (M.map D.iota).mulVec (fun c => fr (p ^ f) hq (x c)) a) hstar
    simp only [map_smul_mat, Matrix.map_mul, hfrG, smul_mulVec'] at h1
    have hx' : Bi.mulVec (fun c => fr (p ^ f) hq (x c)) = fun a => PowerSeries.C β * x a := hx
    rw [← Matrix.mulVec_mulVec, ← hBi, hx'] at h1
    have h2 : (G'.map D.iota).mulVec (fun a => PowerSeries.C β * x a) a =
        PowerSeries.C β * (G'.map D.iota).mulVec x a := by
      rw [show (fun a => PowerSeries.C β * x a) = PowerSeries.C β • x from rfl, Matrix.mulVec_smul]; rfl
    rw [hy, RingHom.map_mulVec, ← h2]
    exact h1
  obtain ⟨a, ha⟩ : ∃ a, y a ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext h)
  have hbi : D.iota (Polynomial.C b) ≠ 0 := fun h =>
    hb (Polynomial.C_eq_zero.1 (D.iota_inj (h.trans (map_zero D.iota).symm)))
  have hfb : D.iota (Polynomial.C ((φ ^ f) b)) = fr (p ^ f) hq (D.iota (Polynomial.C b)) := by
    rw [← D.iota_fr φ hφ f hcst, Polynomial.map_C]
  have hκi : D.iota (Polynomial.C κ) ≠ 0 := fun h =>
    hκ (Polynomial.C_eq_zero.1 (D.iota_inj (h.trans (map_zero D.iota).symm)))
  have hφb : (φ ^ f) b ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    rw [iter_coe φ hφ, iterate_frobenius] at this
    exact hb (Subtype.ext (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.1 this))
  have hφbi : D.iota (Polynomial.C ((φ ^ f) b)) ≠ 0 := fun h =>
    hφb (Polynomial.C_eq_zero.1 (D.iota_inj (h.trans (map_zero D.iota).symm)))
  have e := congrArg lc (heq a)
  rw [lc_mul hbi (fr_ne _ hq ha), lc_fr _ hq ha, Polynomial.C_mul, map_mul,
    lc_mul (mul_ne_zero hφbi hκi) (mul_ne_zero (fun h => hβ (by simpa using congrArg PowerSeries.constantCoeff h)) ha),
    lc_mul hφbi hκi, hfb, lc_fr _ hq hbi, lc_C_mul β hβ ha] at e
  have h0 : lc (D.iota (Polynomial.C b)) * lc (y a) * (β * lc (D.iota (Polynomial.C κ)) - 1) = 0 := by
    linear_combination (-1 : GenericPointField S) * e
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h (mul_ne_zero (lc_ne hbi) (lc_ne ha))
  · exact sub_eq_zero.1 h

theorem charpoly_const (φ : S →+* S) (hφ : ∀ y : S, ((φ y : S) : Fl p) = frobenius (Fl p) p (y : Fl p)) (f : ℕ)
    (hf : 0 < f) (hcst : ∀ y : Fl p, y ∈ S → pi0 p y = y → (frobenius (Fl p) p)^[f] y = y)
    {ι : Type} [Fintype ι] [DecidableEq ι] (G' B : Matrix ι ι (Polynomial S)) (b κ : S) (hb : b ≠ 0) (hκ : κ ≠ 0)
    (hG : G'.det ≠ 0)
    (hstar : Polynomial.C b • G'.map (Polynomial.map (φ ^ f)) = Polynomial.C ((φ ^ f) b * κ) • (G' * B)) :
    (B.map (mapRingHom D.constantTermHom)).charpoly.map (Polynomial.evalRingHom 0) =
      (B.map (mapRingHom D.constantTermHom)).charpoly.map (Polynomial.evalRingHom 1) := by
  set Q := (B.map (mapRingHom D.constantTermHom)).charpoly with hQdef
  set ℓ0 : R0 S := lc (ser D κ) with hℓ0def
  have hℓ : lc (D.iota (Polynomial.C κ)) = kap S (Polynomial.C ℓ0) := by
    rw [iota_C, lc_map ((kap S).comp Polynomial.C) (kap_inj.comp (Polynomial.C_injective (R := R0 S)))]; rfl
  have hℓ0 : ℓ0 ≠ 0 := lc_ne (fun h => hκ (D.e_injective (h.trans (map_zero _).symm)))
  set Pk := (B.map (mapRingHom D.constantTermHom)).map (kap S) with hPk
  have hQ : Q.map (kap S) = Pk.charpoly := (Matrix.charpoly_map _ _).symm
  have hsplit := Polynomial.Splits.eq_prod_roots_of_monic (IsAlgClosed.splits Pk.charpoly) (Matrix.charpoly_monic Pk)
  set M := Pk.charpoly.roots with hM
  let h : GenericPointField S → Polynomial (Polynomial (R0 S)) := fun β =>
    if β = 0 then Polynomial.C (Polynomial.C ℓ0) * Polynomial.X else Polynomial.C (Polynomial.C ℓ0) * Polynomial.X - 1
  have key : (Polynomial.C (Polynomial.C ℓ0)) ^ (Multiset.card M) * Q = (M.map h).prod := by
    apply Polynomial.map_injective (kap S) kap_inj
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, hQ, Polynomial.map_multiset_prod, Multiset.map_map]
    conv_lhs => rw [hsplit]
    rw [show (Polynomial.C (kap S (Polynomial.C ℓ0))) ^ Multiset.card M =
        (M.map fun _ => Polynomial.C (kap S (Polynomial.C ℓ0))).prod by
      rw [Multiset.map_const', Multiset.prod_replicate], ← Multiset.prod_map_mul]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun β hβ => ?_)
    simp only [Function.comp_apply, h]
    split_ifs with h0
    · subst h0; simp [Polynomial.map_mul]
    · have hr : Pk.charpoly.IsRoot β := (Polynomial.mem_roots (Matrix.charpoly_monic Pk).ne_zero).1 hβ
      have := D.root_inv φ hφ f hf hcst G' B b κ hb hκ hG hstar β h0 hr
      rw [hℓ] at this
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one]
      rw [mul_sub, ← Polynomial.C_mul, mul_comm (kap S (Polynomial.C ℓ0)) β, this, Polynomial.C_1]
  have ev : ∀ s : R0 S, Polynomial.C ℓ0 ^ Multiset.card M * Q.map (Polynomial.evalRingHom s) =
      (M.map fun β => if β = 0 then Polynomial.C ℓ0 * Polynomial.X else Polynomial.C ℓ0 * Polynomial.X - 1).prod := by
    intro s
    have := congrArg (Polynomial.map (Polynomial.evalRingHom s)) key
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_multiset_prod,
      Multiset.map_map] at this
    rw [show Polynomial.C ℓ0 = Polynomial.C (Polynomial.evalRingHom s (Polynomial.C ℓ0)) by simp, this]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun β _ => ?_)
    simp only [Function.comp_apply, h]
    split_ifs <;> simp
  exact mul_left_cancel₀ (pow_ne_zero _ (Polynomial.C_ne_zero.2 hℓ0)) ((ev 0).trans (ev 1).symm)
end SpecialFibreDVRData
end ArtinAllFieldsProofs.NilpotencyTransferInFamily
