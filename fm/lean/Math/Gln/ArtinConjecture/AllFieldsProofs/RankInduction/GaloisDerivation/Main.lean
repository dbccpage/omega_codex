import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Pseudocharacters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaloisDerivation.DualNumbers
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaloisDerivation.Span
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaloisDerivation.PseudocharacterDeformation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaloisDerivation.NewtonIdentities
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaloisDerivation.CommutantPolynomial
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaloisDerivation.Continuity
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaloisDerivation.TorsionDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaloisDerivation.GroupLift
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaloisDerivation.Frames
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.GaloisDeformationChart
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing TrivSqZeroExt Polynomial

theorem quot_isLocalHom {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    IsLocalHom (Ideal.Quotient.mk I) := ⟨fun a h => by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (h.unit⁻¹ : (R ⧸ I)ˣ).1
  have e : Ideal.Quotient.mk I (a * b) = 1 := by rw [map_mul, hb]; exact h.unit.mul_inv
  have m : a * b - 1 ∈ I := Ideal.Quotient.eq.1 (by rw [e, map_one])
  by_contra hna
  have ha : a ∈ maximalIdeal R := hna
  have hab : a * b ∈ maximalIdeal R := Ideal.mul_mem_right _ _ ha
  have h1 : (1 : R) ∈ maximalIdeal R := by
    have := sub_mem hab (le_maximalIdeal hI m)
    simpa using this
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h1)⟩

section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O]

theorem quot_charZero {R : Type} [CommRing R] [Algebra O R] (𝔭 : Ideal R) [𝔭.IsPrime] (h0 : (p : R) ∉ 𝔭) :
    CharZero (R ⧸ 𝔭) := by
  refine charZero_of_inj_zero fun m hm => ?_
  by_contra hne
  obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hne p (Fact.out : p.Prime).ne_one
  have hcop : Nat.Coprime p b := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hb
  have hbO : IsUnit (b : O) := by
    by_contra hnu
    obtain ⟨x, y, hxy⟩ := (Nat.isCoprime_iff_coprime.2 hcop).map (Int.castRingHom O)
    have hp : ((p : ℤ) : O) ∈ maximalIdeal O := by simpa using (IsScal.p_mem (p := p) (O := O))
    have hb' : ((b : ℤ) : O) ∈ maximalIdeal O := by simpa using hnu
    have h1 : (1 : O) ∈ maximalIdeal O := by
      rw [← hxy]; exact add_mem (Ideal.mul_mem_left _ _ hp) (Ideal.mul_mem_left _ _ hb')
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hbK : IsUnit ((b : ℕ) : R ⧸ 𝔭) := by simpa using hbO.map (algebraMap O (R ⧸ 𝔭))
  have hpK : ((p : ℕ) : R ⧸ 𝔭) ≠ 0 := by
    rwa [Ne, ← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem]
  push_cast at hm
  rcases mul_eq_zero.1 hm with h | h
  · exact hpK (pow_eq_zero_iff'.1 h).1
  · exact hbK.ne_zero h
end

section Main
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem mkₐ_isLocalHom {R : Type} [CommRing R] [IsLocalRing R] [Algebra O R] (I : Ideal R) (hI : I ≠ ⊤) :
    IsLocalHom (Ideal.Quotient.mkₐ O I) := ⟨fun a h => (quot_isLocalHom I hI).map_nonunit a h⟩

def dualHom {A K : Type} [CommRing A] [CommRing K] [Algebra O A] [Algebra O K] (f : A →ₐ[O] K) (d : A →ₗ[O] K)
    (hd : ∀ a b, d (a * b) = f a * d b + f b * d a) : A →ₐ[O] DualNumber K where
  toFun a := inl (f a) + inr (d a)
  map_one' := by
    have h1 : d 1 = 0 := by
      have := hd 1 1; simp only [mul_one, map_one, one_mul] at this
      have h2 : d 1 + d 1 = d 1 + 0 := by rw [add_zero]; exact this.symm
      exact add_left_cancel h2
    ext <;> simp [h1]
  map_mul' a b := by ext <;> simp [hd, mul_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  commutes' c := by
    have h1 : d 1 = 0 := by
      have := hd 1 1; simp only [mul_one, map_one, one_mul] at this
      have h2 : d 1 + d 1 = d 1 + 0 := by rw [add_zero]; exact this.symm
      exact add_left_cancel h2
    have : d (algebraMap O A c) = 0 := by rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    ext <;> simp [Algebra.algebraMap_eq_smul_one, h1]

@[simp] theorem dualHom_fst {A K : Type} [CommRing A] [CommRing K] [Algebra O A] [Algebra O K] (f : A →ₐ[O] K) (d : A →ₗ[O] K)
    (hd : ∀ a b, d (a * b) = f a * d b + f b * d a) (a : A) : (dualHom f d hd a).fst = f a := by simp [dualHom]
@[simp] theorem dualHom_snd {A K : Type} [CommRing A] [CommRing K] [Algebra O A] [Algebra O K] (f : A →ₐ[O] K) (d : A →ₗ[O] K)
    (hd : ∀ a b, d (a * b) = f a * d b + f b * d a) (a : A) : (dualHom f d hd a).snd = d a := by simp [dualHom]

end Main

section Marks
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

theorem T_congr {R : Type} [CommRing R] (P : Dat F n R) (S : F.Lev) {g g' : F.G}
    (H : ∀ v : TamePrime F, (Mark.tame v 0 0 : Mark F).IsConjugateAtLevel S g ↔ (Mark.tame v 0 0 : Mark F).IsConjugateAtLevel S g') : P.T S g = P.T S g' := by
  have e : (fun v : TamePrime F => (Mark.tame v 0 0 : Mark F).IsConjugateAtLevel S g) = fun v => (Mark.tame v 0 0 : Mark F).IsConjugateAtLevel S g' :=
    funext fun v => propext (H v)
  unfold Dat.T
  have key : ∀ (Φ Ψ : TamePrime F → Prop), Φ = Ψ → ∀ (h1 : ∃ v, Φ v) (h2 : ∃ v, Ψ v), h1.choose = h2.choose := by
    rintro Φ Ψ rfl h1 h2; rfl
  by_cases h1 : ∃ v, (Mark.tame v 0 0 : Mark F).IsConjugateAtLevel S g
  · have h2 : ∃ v, (Mark.tame v 0 0 : Mark F).IsConjugateAtLevel S g' := let ⟨v, hv⟩ := h1; ⟨v, (H v).1 hv⟩
    rw [dif_pos h1, dif_pos h2, key _ _ e h1 h2]
  · have h2 : ¬ ∃ v, (Mark.tame v 0 0 : Mark F).IsConjugateAtLevel S g' := fun ⟨v, hv⟩ => h1 ⟨v, (H v).2 hv⟩
    rw [dif_neg h1, dif_neg h2]

theorem is_mul_comm (μ : Mark F) (S : F.Lev) (g h : F.G) : μ.IsConjugateAtLevel S (g * h) → μ.IsConjugateAtLevel S (h * g) := by
  rintro ⟨x, hx⟩
  refine ⟨h * x, ?_⟩
  have e : (h * g)⁻¹ * (h * x * μ.el * (h * x)⁻¹) = h * ((g * h)⁻¹ * (x * μ.el * x⁻¹)) * h⁻¹ := by group
  rw [e]
  push_cast
  exact EisensteinLadder.conj_mem_pKer h.2 (by exact_mod_cast hx)

theorem is_mul_pKer (μ : Mark F) (S : F.Lev) (g k : F.G) (hk : (k : 𝔾 p) ∈ EisensteinLadder.pKer S) : μ.IsConjugateAtLevel S (g * k) ↔ μ.IsConjugateAtLevel S g := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have e : g⁻¹ * (x * μ.el * x⁻¹) = k * ((g * k)⁻¹ * (x * μ.el * x⁻¹)) := by group
    rw [e]; push_cast
    exact (EisensteinLadder.pKer S).mul_mem hk (by exact_mod_cast hx)
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have e : (g * k)⁻¹ * (x * μ.el * x⁻¹) = k⁻¹ * (g⁻¹ * (x * μ.el * x⁻¹)) := by group
    rw [e]; push_cast
    exact (EisensteinLadder.pKer S).mul_mem ((EisensteinLadder.pKer S).inv_mem hk) (by exact_mod_cast hx)

theorem is_self (μ : Mark F) (S : F.Lev) : μ.IsConjugateAtLevel S μ.el := ⟨1, by simp⟩

theorem poly_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : Fin (n + 1) → R) :
    poly (f ∘ a) = (poly a).map f := by
  simp [poly, Polynomial.map_sum]

theorem degree_poly_lt {R : Type} [CommRing R] (a : Fin (n + 1) → R) : (poly a).degree < (n + 1 : ℕ) := by
  unfold poly
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i _
  exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast i.2)

theorem Q_monic {R : Type} [CommRing R] (P : Dat F n R) (v : TamePrime F) : (P.Q v).Monic :=
  Polynomial.monic_X_pow_add (degree_poly_lt _)

theorem tr_tame_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P : Dat F n R) (v : TamePrime F) (a b : ℕ) :
    (Mark.tame v a b : Mark F).tr (P.map f) = f ((Mark.tame v a b : Mark F).tr P) := by
  have ha : poly ((P.map f).a v) = (poly (P.a v)).map f := poly_map f (P.a v)
  have hη : poly ((P.map f).η v) = (poly (P.η v)).map f := poly_map f (P.η v)
  have hQ : (P.map f).Q v = (P.Q v).map f := by
    simp only [Dat.Q, ha, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
  simp only [Mark.tr, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hQ, ← Polynomial.coeff_map, Polynomial.map_modByMonic f (Q_monic P v)]
  congr 2
  simp only [hη, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]

end Marks

section Main2
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem toMat_sub_one {R : Type} [CommRing R] (t : Fin n → R) (y : Mat n R) : toMat t y - 1 = toMat t (y - 1) := by
  ext i k; simp [toMat_apply, mul_sub, Matrix.one_apply]; split_ifs with h <;> simp [h]

theorem toMat_add {R : Type} [CommRing R] (t : Fin n → R) (y z : Mat n R) : toMat t (y + z) = toMat t y + toMat t z := by
  ext i k; simp [toMat_apply, mul_add]

theorem toMat_smul {R : Type} [CommRing R] (t : Fin n → R) (c : R) (y : Mat n R) : toMat t (c • y) = c • toMat t y := by
  ext i k; simp [toMat_apply]; ring

theorem toMat_opow {R : Type} [CommRing R] (t : Fin n → R) (y : Mat n R) (i : ℕ) : toMat t (opow t y i) = toMat t y ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [opow_succ, toMat_orderMul, ih, pow_succ]

theorem toMat_orderPolyShift {R : Type} [CommRing R] (t : Fin n → R) (η : Fin (n + 1) → R) (y : Mat n R) :
    toMat t (orderPolyShift t η y) = ∑ i, η i • (toMat t y - 1) ^ i.1 := by
  simp only [orderPolyShift]
  rw [show ∀ s : Finset (Fin (n + 1)), toMat t (∑ i ∈ s, η i • opow t (y - 1) i) = ∑ i ∈ s, η i • toMat t (opow t (y - 1) i) from
    fun s => by
      induction s using Finset.induction_on with
      | empty => ext; simp [toMat_apply]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toMat_add, toMat_smul, ih]]
  simp only [toMat_opow, toMat_sub_one]

theorem toMat_injective {R : Type} [CommRing R] (t : Fin n → R) (ht : ∀ j, t j ∈ nonZeroDivisors R) :
    Function.Injective (toMat t) := by
  intro y z e
  ext i k
  have hw : wt t i k ∈ nonZeroDivisors R := by
    unfold wt; exact prod_mem fun j _ => by split_ifs; exacts [ht j, one_mem _]
  have := congrFun (congrFun e i) k
  simp only [toMat_apply] at this
  have h2 : (y i k - z i k) * wt t i k = 0 := by rw [sub_mul, mul_comm, this, mul_comm]; ring
  exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 hw).2 _ h2)

theorem det_sub_one_mem' {R : Type} [CommRing R] {m : Type} [Fintype m] [DecidableEq m] (J : Ideal R)
    (M : Matrix m m R) (h : ∀ i k, (M - 1) i k ∈ J) : M.det - 1 ∈ J := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, map_one]
  have e : (Ideal.Quotient.mk J).mapMatrix M = 1 := by
    ext i k
    have := Ideal.Quotient.eq.2 (show M i k - (1 : Matrix m m R) i k ∈ J from by simpa using h i k)
    simpa [Matrix.one_apply, apply_ite (Ideal.Quotient.mk J)] using this
  rw [e, Matrix.det_one]

theorem det_ne_zero_of_sub_mem {R : Type} [CommRing R] [IsLocalRing R] {m : Type} [Fintype m] [DecidableEq m]
    (M : Matrix m m R) (h : ∀ i k, (M - 1) i k ∈ maximalIdeal R) : M.det ≠ 0 := fun e => by
  have := det_sub_one_mem' _ M h
  rw [e, zero_sub, neg_mem_iff] at this
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)

end Main2

section Main3
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem exists_galois_of {A : D.Cls} {S : D.K.Lev} {𝔶 𝔭 : Ideal (𝒰 O D.K n)} (h : IsBase A 𝔶) (hS : D.IsLevel A.set S)
    (N : Nice (Cond.all O n {} S) 𝔭 𝔶) (h0 : (p : 𝒰 O D.K n) ∉ 𝔭) (ht : ∀ j, (uS O D.K n).t j ∉ 𝔭)
    {d : 𝕋 O D.K n →ₗ[O] 𝒰 O D.K n ⧸ 𝔭} (hd : d ∈ Tan ((Ideal.Quotient.mkₐ O 𝔭).comp (data O _ n)) (rels O D n S))
    (hT : ∀ g, data O _ n ((uT O _ n).T S g) - ((uS O _ n).mat g).trace ∈ sols O n S)
    (hTtr : ∀ (μ : Mark D.K) g, μ.Ok D → μ.IsConjugateAtLevel S g → (uT O _ n).T S g - μ.tr (uT O _ n) ∈ rel₁ O D n S)
    (homologyRelations : rels O D n S ≤ hecke (Cond.all O n {} S)) :
    ∃ u ≠ 0, ∃ d' ∈ Tan (Ideal.Quotient.mkₐ O 𝔭) (sols O n S), (∀ j, d' ((uS O _ n).t j) = 0) ∧
      ∀ r, d' (data O _ n r) = u * d r := by
  classical
  have hpr : 𝔭.IsPrime := N.prime
  have hsols : sols O n S ≤ 𝔭 := le_sup_left.trans N.ge
  have hne : 𝔭 ≠ ⊤ := hpr.ne_top
  have : IsCNL (𝒰 O D.K n ⧸ 𝔭) := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.factor hsols) (Ideal.Quotient.factor_surjective hsols)
  have : CharZero (𝒰 O D.K n ⧸ 𝔭) := quot_charZero (O := O) 𝔭 h0
  have hmkl : IsLocalHom (Ideal.Quotient.mkₐ O 𝔭) := mkₐ_isLocalHom 𝔭 hne
  set K := 𝒰 O D.K n ⧸ 𝔭 with hKdef
  set mk := Ideal.Quotient.mkₐ O 𝔭 with hmkdef
  have hKL : IsLocalRing (𝒰 O D.K n ⧸ 𝔭) := ArtinSoluble.CA.IsCNL.isLocalRing
  have mkmax : ∀ a ∈ maximalIdeal (𝒰 O D.K n), mk a ∈ maximalIdeal K := fun a ha hu => ha (IsLocalHom.map_nonunit a hu)
  have hpK : (p : K) ∈ maximalIdeal K := by
    have h1 : (p : 𝒰 O D.K n) ∈ maximalIdeal (𝒰 O D.K n) := by
      rw [Ser.mem_max_iff]; simpa using (IsScal.p_mem (p := p) (O := O))
    have := mkmax _ h1; rwa [map_natCast] at this
  set P₀ : Sol D.K n K := (uS O D.K n).map mk with hP₀def
  have hP₀ : IsSol S P₀ := (sols_le_ker mk).1 (fun a ha => by
    simp [RingHom.mem_ker, hmkdef, Ideal.Quotient.eq_zero_iff_mem, hsols ha])
  have hm : ∀ a, P₀.co a ∈ maximalIdeal K := fun a => by
    rw [hP₀def, Rep.sol_co_map]; exact mkmax _ (Rep.universalSolution_coord_mem_maximalIdeal a)
  have ht0 : ∀ j, P₀.t j ≠ 0 := fun j => by
    show mk ((uS O D.K n).t j) ≠ 0
    rw [hmkdef, Ideal.Quotient.mkₐ_eq_mk, Ne, Ideal.Quotient.eq_zero_iff_mem]; exact ht j
  let ρ₀ : D.K.G →* Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    { toFun := fun g => toMat P₀.t (P₀.x g).y
      map_one' := by simp only [hP₀.rep.one, El.one_y, toMat_one]
      map_mul' := fun g g' => by simp only [hP₀.rep.mul, groupMul_y_eq_algebraMul, toMat_orderMul] }
  have hρ₀ : ∀ g, ρ₀ g = toMat P₀.t (P₀.x g).y := fun g => rfl
  have hsp : Submodule.span (FractionRing K) (Set.range fun g => (ρ₀ g).map (algebraMap K (FractionRing K))) = ⊤ := by
    have : 𝔶.IsPrime := h.prime
    have hy := span_frac (R := 𝒰 O D.K n) (𝔭 := 𝔭) (𝔶 := 𝔶) N.le
      (fun g : D.K.ε.ker => ((uS O D.K n).x g).y) h.spans
    set a := algebraMap K (FractionRing K)
    have ha : Function.Injective a := IsFractionRing.injective K (FractionRing K)
    set w : Fin (n + 1) → Fin (n + 1) → FractionRing K := fun i j => a (wt P₀.t i j)
    have hw : ∀ i j, w i j ≠ 0 := fun i j => by
      simp only [w, ne_eq, map_eq_zero_iff a ha]
      unfold wt; exact Finset.prod_ne_zero_iff.2 fun k _ => by split_ifs; exacts [ht0 k, one_ne_zero]
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) (FractionRing K) →ₗ[FractionRing K] Matrix (Fin (n + 1)) (Fin (n + 1)) (FractionRing K) :=
      { toFun := fun M => Matrix.of fun i j => w i j * M i j
        map_add' := fun M M' => by ext i j; simp [mul_add]
        map_smul' := fun c M => by ext i j; simp; ring }
    have hL : Function.Surjective L := fun M => ⟨Matrix.of fun i j => (w i j)⁻¹ * M i j, by
      ext i j; simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]; rw [← mul_assoc, mul_inv_cancel₀ (hw i j), one_mul]⟩
    have hLy : ∀ g : D.K.G, L (((uS O D.K n).x g).y.map (a ∘ Ideal.Quotient.mk 𝔭)) = (ρ₀ g).map a := fun g => by
      ext i j
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.map_apply, Function.comp_apply, hρ₀, toMat_apply,
        w, map_mul]
      rfl
    rw [eq_top_iff, ← LinearMap.range_eq_top.2 hL, LinearMap.range_eq_map, ← hy, ← Submodule.span_image]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨(g : D.K.G), (hLy g).symm⟩
  set τ : D.K.G → K := fun g => d ((uT O D.K n).T S g) with hτdef
  have hTc : ∀ g g', (uT O D.K n).T S (g * g') = (uT O D.K n).T S (g' * g) := fun g g' =>
    T_congr _ S fun v => ⟨is_mul_comm _ S g g', is_mul_comm _ S g' g⟩
  have hTN : ∀ g k : D.K.G, (k : 𝔾 p) ∈ EisensteinLadder.pKer S → (uT O D.K n).T S (g * k) = (uT O D.K n).T S g := fun g k hk =>
    T_congr _ S fun v => is_mul_pKer _ S g k hk
  have hρN : ∀ k ∈ {k : D.K.G | (k : 𝔾 p) ∈ EisensteinLadder.pKer S}, ρ₀ k = 1 := fun k hk => by
    rw [hρ₀, IsSol.pKer hP₀ hpK hm hk, El.one_y, toMat_one]
  have hdl : ∀ a b, d (a * b) = (mk.comp (data O D.K n)) a * d b + (mk.comp (data O D.K n)) b * d a := hd.1
  set Ψ₁ := dualHom (mk.comp (data O D.K n)) d hdl with hΨ₁def
  have hrelsP : ∀ r ∈ rels O D n S, data O D.K n r ∈ 𝔭 := fun r hr => N.ge (homologyRelations hr)
  have hΨ₁rels : ∀ r ∈ rels O D n S, Ψ₁ r = 0 := fun r hr => by
    ext
    · rw [hΨ₁def, dualHom_fst]; simp [hmkdef, Ideal.Quotient.eq_zero_iff_mem, hrelsP r hr]
    · rw [hΨ₁def, dualHom_snd]; exact hd.2 r hr
  have htrace : ∀ g, mk (data O D.K n ((uT O D.K n).T S g)) = (ρ₀ g).trace := fun g => by
    have e : mk (data O D.K n ((uT O D.K n).T S g)) = mk (((uS O D.K n).mat g).trace) := by
      rw [hmkdef]; simp only [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq.2 (hsols (hT g))
    rw [e, hρ₀, Sol.mat, Matrix.trace, Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag, toMat_apply]
    rw [map_mul]; exact congrArg₂ (· * ·) (map_wt (uS O D.K n).t (mk : 𝒰 O D.K n →+* K) i i) rfl
  have hΨ₁T : ∀ g, Ψ₁ ((uT O D.K n).T S g) = inl (ρ₀ g).trace + inr (τ g) := fun g => by
    ext
    · simp [hΨ₁def, htrace g]
    · simp [hΨ₁def, hτdef]
  have hfrob : frobSum (fun g => (inl (ρ₀ g).trace + inr (τ g) : DualNumber K)) (n + 2) = 0 := by
    funext x
    have e := frobSum_map (T := (uT O D.K n).T S) (m := n + 2) (Ψ₁ : 𝕋 O D.K n →+* DualNumber K) x
    simp only [AlgHom.coe_toRingHom] at e
    rw [hΨ₁rels _ (Ideal.mem_sup_right (Ideal.subset_span ⟨x, rfl⟩))] at e
    rw [Pi.zero_apply, e]
    congr 1; funext g; exact (hΨ₁T g).symm
  obtain ⟨u₁, hu₁, ρ₁, hρ₁f, hρ₁tr, hρ₁N⟩ := exists_deform ρ₀ hsp τ (fun g g' => by simp only [hτdef, hTc])
    hfrob {k : D.K.G | (k : 𝔾 p) ∈ EisensteinLadder.pKer S} hρN (fun g k hk => by simp only [hτdef, hTN g k hk])
  have res : ∀ g i k, ((ρ₁ g - 1) i k).fst ∈ maximalIdeal K := fun g i k => by
    have e : ((ρ₁ g - 1) i k).fst = (ρ₀ g - 1) i k := by
      rw [← hρ₁f g]; simp only [Matrix.sub_apply, fst_sub, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [e, hρ₀, toMat_sub_one, toMat_apply]
    exact Ideal.mul_mem_left _ _ (hm (.x g (.y i k)))
  have cont₁ := isCont_entries (S := S) hpK ρ₁ res (fun g hg => hρ₁N g hg)
  obtain ⟨c, hc0, X, hX, hXf, hXy, hXa, hX1⟩ := exists_dualNumber_group_lift P₀.t ht0 P₀.x hP₀.rep ρ₁
    (fun g => by rw [hρ₁f g, hρ₀]) cont₁
  set tD : Fin n → DualNumber K := fun j => inl (P₀.t j) with htD
  have hρX : ∀ g, toMat tD (X g).y = (ρ₁ g).map (scaleε c) := fun g => by
    refine Matrix.ext fun i k => ?_
    rw [hXy]; apply TrivSqZeroExt.ext <;> simp [scaleε]
  have hjdet : ∀ v : WildPrime D.K, (toMat P₀.t (P₀.j v).y).det ≠ 0 := fun v => by
    refine det_ne_zero_of_sub_mem _ fun i k => ?_
    rw [toMat_sub_one, toMat_apply]
    exact Ideal.mul_mem_left _ _ (hm (.j v (.y i k)))
  have hdet : ∀ (v : WildPrime D.K) (g : Dec v.1), ((g : D.K.G)) ∈ Tors v.1 → (toMat tD (X g).y).det = 1 := fun v g hg => by
    have h0 : ((ρ₁ g).map fst).det = 1 := by
      rw [hρ₁f, hρ₀]
      have fr := congrArg (fun e => toMat P₀.t (El.y e)) (hP₀.frame v g)
      simp only [groupMul_y_eq_algebraMul, toMat_orderMul] at fr
      have dd := congrArg Matrix.det fr
      rw [Matrix.det_mul, Matrix.det_mul, (hP₀.tors v g hg).1, mul_one, mul_comm] at dd
      exact mul_left_cancel₀ (hjdet v) (dd.trans (mul_one _).symm)
    have h1 := det_eq_one_of_tors hpK ρ₁ res cont₁ g hg h0
    rw [hρX]; show (((scaleε c).mapMatrix) (ρ₁ g)).det = 1
    rw [← RingHom.map_det, h1, map_one]
  obtain ⟨C, hCf, hCh, hCt, hCfr⟩ := exists_frames P₀ hP₀ hm ht0 X hX hXf hXa hdet
  set u : K := c * u₁ with hudef
  have hu : u ≠ 0 := mul_ne_zero hc0 hu₁
  have hdlu : ∀ a b, (u • d) (a * b) = (mk.comp (data O D.K n)) a * (u • d) b + (mk.comp (data O D.K n)) b * (u • d) a :=
    fun a b => by simp only [LinearMap.smul_apply, hdl, smul_eq_mul]; ring
  set Ψ := dualHom (mk.comp (data O D.K n)) (u • d) hdlu with hΨdef
  have hΨ : ∀ r, Ψ r = scaleε u (Ψ₁ r) := fun r => by
    apply TrivSqZeroExt.ext <;> simp [hΨdef, hΨ₁def, scaleε]
  have hΨrels : ∀ r ∈ rels O D n S, Ψ r = 0 := fun r hr => by rw [hΨ, hΨ₁rels r hr, map_zero]
  set Pd : Dat D.K n (DualNumber K) := (uT O D.K n).map Ψ with hPd
  let ρX : D.K.G →* Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber K) :=
    { toFun := fun g => toMat tD (X g).y
      map_one' := by simp only [hX.one, El.one_y, toMat_one]
      map_mul' := fun g g' => by simp only [hX.mul, groupMul_y_eq_algebraMul, toMat_orderMul] }
  have hρXd : ∀ g, ρX g = toMat tD (X g).y := fun g => rfl
  have htrX : ∀ g, (ρX g).trace = Ψ ((uT O D.K n).T S g) := fun g => by
    rw [hρXd, hρX, hΨ, hΨ₁T]
    rw [show ((ρ₁ g).map (scaleε c)).trace = scaleε c (ρ₁ g).trace by simp [Matrix.trace, map_sum], hρ₁tr g]
    apply TrivSqZeroExt.ext <;> simp [scaleε, hudef, mul_assoc]
  have hmark : ∀ (v : TamePrime D.K) (a b : ℕ), (ρX (frob v.1 ^ (a + 1) * tau v.1 ^ b)).trace = (Mark.tame v a b : Mark D.K).tr Pd :=
    fun v a b => by
      have e := tr_tame_map (Ψ : 𝕋 O D.K n →+* DualNumber K) (uT O D.K n) v a b
      simp only [AlgHom.coe_toRingHom] at e
      rw [htrX, hPd, e]
      have := hTtr (.tame v a b) (frob v.1 ^ (a + 1) * tau v.1 ^ b) trivial (is_self _ S)
      rw [← sub_eq_zero, ← map_sub]
      exact hΨrels _ (Ideal.mem_sup_left (Ideal.mem_sup_right this))
  have hz : ∀ k : ℕ, 0 < k → k ≤ n + 1 → ((k : ℕ) : DualNumber K) ∈ nonZeroDivisors (DualNumber K) := fun k hk _ => by
    rw [← map_natCast (TrivSqZeroExt.inlHom K K) k]
    exact inl_mem_nonZeroDivisors (Nat.cast_ne_zero.2 hk.ne')
  have hQ : ∀ (v : TamePrime D.K) (i : Fin (n + 1)), (ρX (frob v.1) - 1).charpoly.coeff i = Pd.a v i := fun v =>
    charpoly_coeff_eq hz (ρX (frob v.1)) (Pd.a v) fun k _ => by
      have := hmark v k 0
      rw [pow_zero, mul_one, map_pow] at this
      rw [this]; simp [Mark.tr, Dat.Q]
  have hDcnl : IsCNL (DualNumber K) := isCompleteNoetherianLocal_dualNumber₂
  have hOK : IsLocalHom (algebraMap O K) := ⟨fun a ha => by
    by_contra hna
    have h1 : algebraMap O (𝒰 O D.K n) a ∈ maximalIdeal (𝒰 O D.K n) := by
      rw [Ser.mem_max_iff, AlgHom.commutes]; exact hna
    exact mkmax _ h1 (by rw [AlgHom.commutes]; exact ha)⟩
  have hODL : IsLocalHom (algebraMap O (DualNumber K)) := ⟨fun a ha => by
    rw [dual_isUnit_iff] at ha
    have e : (algebraMap O (DualNumber K) a).fst = algebraMap O K a := rfl
    exact hOK.map_nonunit a (e ▸ ha)⟩
  have hΨl : IsLocalHom Ψ := (Ser.isLocalHom_iff Ψ).2 fun i => by
    rw [dual_mem_max, hΨdef, dualHom_fst]
    exact mkmax _ fun hu => Ser.X_mem (O := O) i (IsLocalHom.map_nonunit _ hu)
  obtain ⟨hchr, hηz⟩ := (rel₀_le_ker (S := S) Ψ).1 fun r hr => by
    rw [RingHom.mem_ker]; exact hΨrels r (Ideal.mem_sup_left (Ideal.mem_sup_left hr))
  have htD : ∀ j, tD j ∈ nonZeroDivisors (DualNumber K) := fun j => inl_mem_nonZeroDivisors (ht0 j)
  have htj : ∀ j, (uS O D.K n).t j ∈ 𝔶 := fun j => by
    obtain ⟨S', hS'⟩ := h.level
    exact hS' (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (Cond.Eqn.zero j (Set.mem_univ _)))))
  have comp_eq_chart : ∀ v : TamePrime D.K, (X (tau v.1)).y = 1 + orderPolyShift tD (Pd.η v) (X (frob v.1)).y := by
    intro v
    by_cases hv : v.1 ∈ S.primes
    · have hA : v.1.place ∈ A.set := (hS.mem _ (S.mem_primes.1 hv)).resolve_left v.2
      have hdeep : Deep v.1 := deep_of_mem hA
      have hcomm : Commute (frob v.1) (tau v.1) := by
        have h1 := frob_mem v.1
        have h2 := tau_mem v.2
        have := Place.IsDeep.commute hdeep ⟨Subgroup.mem_subgroupOf.1 h1, (frob v.1).2⟩ ⟨Subgroup.mem_subgroupOf.1 h2, (tau v.1).2⟩
        exact Subtype.ext this
      have hMN : Commute (ρX (frob v.1)) (ρX (tau v.1)) := hcomm.map ρX
      have hN : ∀ k : ℕ, k ≤ n → (ρX (frob v.1) ^ (k + 1) * ρX (tau v.1)).trace = ∑ i : Fin (n + 1),
          ((Polynomial.X ^ i.1 * (1 + Polynomial.X) ^ (k + 1) * (1 + poly (Pd.η v))) %ₘ (Polynomial.X ^ (n + 1) + poly (Pd.a v))).coeff i :=
        fun k _ => by
          have := hmark v k 1
          rw [pow_one, map_mul, map_pow] at this
          rw [this]; simp [Mark.tr, Dat.Q]
      have h𝔶 : 𝔶.IsPrime := h.prime
      let f : K →+* FractionRing (𝒰 O D.K n ⧸ 𝔶) := (algebraMap (𝒰 O D.K n ⧸ 𝔶) _).comp (Ideal.Quotient.factor N.le)
      have hf0 : ∀ a : 𝒰 O D.K n, f (mk a) = 0 ↔ a ∈ 𝔶 := fun a => by
        have : 𝔶.IsPrime := h.prime
        simp only [f, RingHom.comp_apply, hmkdef, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.factor_mk]
        rw [IsFractionRing.to_map_eq_zero_iff]
        rw [show Ideal.Quotient.factor N.le (Ideal.Quotient.mk 𝔭 a) = Ideal.Quotient.mk 𝔶 a from rfl, Ideal.Quotient.eq_zero_iff_mem]
      have hMfst : ∀ i k, (ρX (frob v.1) i k).fst = wt P₀.t i k * (P₀.x (frob v.1)).y i k := fun i k => by
        rw [hρXd, hρX, Matrix.map_apply, scaleε_fst]
        have := congrFun (congrFun (hρ₁f (frob v.1)) i) k
        rw [Matrix.map_apply] at this
        rw [this, hρ₀, toMat_apply]
      have htri : ∀ i k : Fin (n + 1), k < i → f (ρX (frob v.1) i k).fst = 0 := fun i k hki => by
        rw [hMfst, map_mul]
        refine mul_eq_zero_of_left ?_ _
        unfold wt; rw [map_prod]
        have hk : k.1 < n := lt_of_lt_of_le hki (Nat.lt_succ_iff.1 i.2)
        refine Finset.prod_eq_zero (i := ⟨k.1, hk⟩) (Finset.mem_univ _) ?_
        rw [if_pos ⟨le_rfl, hki⟩]
        exact (hf0 _).2 (htj _)
      have hunit : ∀ i, f (ρX (frob v.1) i i).fst ≠ 0 := fun i => by
        rw [hMfst, wt_self, one_mul]
        show f (mk _) ≠ 0
        rw [Ne, hf0]
        intro hy
        have h1 := Rep.universalSolution_coord_mem_maximalIdeal (O := O) (F := D.K) (n := n) (.x (frob v.1) (.y i i))
        have : 𝔶.IsPrime := h.prime
        have hyM := le_maximalIdeal this.ne_top hy
        have := sub_mem hyM h1
        simp [Rep.sol_co_of, uS, Sol.co, ElementCoordinate.val, ElementCoordinate.of, Sol.of] at this
      have hsep : Pairwise fun i k : Fin (n + 1) => f (ρX (frob v.1) i i).fst ≠ f (ρX (frob v.1) k k).fst := fun i k hik => by
        show f (ρX (frob v.1) i i).fst ≠ f (ρX (frob v.1) k k).fst
        rw [hMfst, hMfst, wt_self, wt_self, one_mul, one_mul]
        intro e
        have := h.sep hA hik
        apply this
        rw [← hf0, map_sub, map_sub]
        exact sub_eq_zero.2 e
      have key := eq_one_add_sum (ρX (frob v.1)) (ρX (tau v.1)) (Pd.a v) (Pd.η v) (hQ v) hN hMN f htri hunit hsep
      apply toMat_injective tD htD
      rw [← hρXd, key, toMat_add, toMat_one, toMat_orderPolyShift, ← hρXd]
    · have hηv : Pd.η v = 0 := funext (hηz v hv)
      have hI := (isTau_tau v.2).1.1.1
      have hnot : v.1.place ∉ S := fun m => hv (S.mem_primes.2 m)
      have hX1' : X (tau v.1) = 1 := hX1 _ (hρ₁N _ (EisensteinLadder.inertia_le_pKer hnot ⟨hI, (tau v.1).2⟩))
        (hP₀.unr _ ⟨v.1.place, hnot, hI⟩)
      rw [hX1', hηv]
      simp [orderPolyShift]
  set Pt : Sol D.K n (DualNumber K) := ⟨⟨Pd.toPar, tD, C⟩, X, Pd.η, fun v => (P₀.j v).map inl⟩ with hPt
  have hPtS : IsSol S Pt :=
    { chr := hchr
      comp := hCh
      tors := hCt
      rep := hX
      unr := fun g hg => by
        obtain ⟨w, hw, hI⟩ := hg
        exact hX1 g (hρ₁N g (EisensteinLadder.inertia_le_pKer hw ⟨hI, g.2⟩)) (hP₀.unr g ⟨w, hw, hI⟩)
      chart := comp_eq_chart
      η_zero := fun v hv => funext (hηz v hv)
      frame := hCfr }
  have hfΨ : (fun r => (Ψ r).fst) = fun r => mk (data O D.K n r) := funext fun r => by rw [hΨdef, dualHom_fst]; rfl
  have hPdfst : Pd.map fst = (uS O D.K n).dat.map mk := by
    rw [← map_data]
    show (uT O D.K n).map (fun r => (Ψ r).fst) = (uT O D.K n).map (fun r => mk (data O D.K n r))
    rw [hfΨ]
  have hPtfst : Pt.map fst = P₀ := by
    refine Sol.ext ?_ ?_ rfl ?_ ?_ ?_ ?_
    · exact congrArg (fun P : Dat D.K n K => P.w) hPdfst
    · exact congrArg (fun P : Dat D.K n K => P.δ) hPdfst
    · funext v g; exact hCf v g
    · funext g; exact hXf g
    · exact congrArg Dat.η hPdfst
    · funext v; exact El.ext (by ext; rfl) (by funext; rfl)
  have hPtmax : ∀ a, Pt.co a ∈ maximalIdeal (DualNumber K) := fun a => by
    rw [dual_mem_max]
    have e := Rep.sol_co_map (TrivSqZeroExt.fstHom K K K) Pt a
    change (Pt.map fst).co a = (Pt.co a).fst at e
    rw [hPtfst] at e
    rw [← e]; exact hm a
  set φ' := Sol.hom O Pt with hφ'def
  have hφ : (uS O D.K n).map φ' = Pt := Sol.map_hom hPtmax
  have huSco : ∀ a, (uS O D.K n).co a = Ser.X O a := fun a => by rw [uS, Rep.sol_co_of]
  have hφX : ∀ a, φ' (Ser.X O a) = Pt.co a := fun a => by rw [← hφ, Rep.sol_co_map, huSco]
  have hφl : IsLocalHom φ' := (Ser.isLocalHom_iff φ').2 fun a => by rw [hφX]; exact hPtmax a
  have hsolφ : sols O n S ≤ RingHom.ker φ' := (sols_le_ker φ').2 (by rw [hφ]; exact hPtS)
  let fstO : DualNumber K →ₐ[O] K := (TrivSqZeroExt.fstHom K K K).restrictScalars O
  have hfstφ : ∀ a, (φ' a).fst = mk a := fun a => by
    have e : mk = fstO.comp φ' := Ser.hom_ext _ _ fun i => by
      show mk (Ser.X O i) = (φ' (Ser.X O i)).fst
      rw [hφX, ← huSco]
      have e := Rep.sol_co_map (TrivSqZeroExt.fstHom K K K) Pt i
      change (Pt.map fst).co i = (Pt.co i).fst at e
      rw [← e, hPtfst, hP₀def, Rep.sol_co_map]
    exact (congrArg (fun F : 𝒰 O D.K n →ₐ[O] K => F a) e).symm
  let d' : 𝒰 O D.K n →ₗ[O] K :=
    { toFun := fun a => (φ' a).snd
      map_add' := fun a b => by rw [map_add, snd_add]
      map_smul' := fun c a => by rw [map_smul, snd_smul]; rfl }
  have hPtdat : Pt.dat = Pd := by
    refine Dat.ext rfl rfl rfl ?_
    funext v; funext i
    exact hQ v i
  have hcomp : Ψ = φ'.comp (data O D.K n) := Ser.hom_ext _ _ fun a => by
    have e1 : Ψ (Ser.X O a) = Pd.co a := by
      rw [hPd, Rep.dat_co_map]; congr 1; rw [uT, Rep.dat_co_of]
    have e2 : data O D.K n (Ser.X O a) = (uS O D.K n).dat.co a := by
      rw [← map_data, Rep.dat_co_map]; congr 1; rw [uT, Rep.dat_co_of]
    have e3 : (uS O D.K n).dat.map φ' = ((uS O D.K n).map φ').dat :=
      (Sol.dat_map (uS O D.K n) (φ' : 𝒰 O D.K n →+* DualNumber K)).symm
    rw [AlgHom.comp_apply, e2, ← Rep.dat_co_map, e3, hφ, hPtdat, e1]
  refine ⟨u, hu, d', ⟨fun a b => ?_, fun a ha => ?_⟩, fun j => ?_, fun r => ?_⟩
  · show (φ' (a * b)).snd = mk a * (φ' b).snd + mk b * (φ' a).snd
    rw [map_mul, snd_mul, hfstφ, hfstφ, smul_eq_mul, op_smul_eq_mul, mul_comm ((φ' a).snd)]
  · show (φ' a).snd = 0
    rw [(RingHom.mem_ker).1 (hsolφ ha), snd_zero]
  · show (φ' ((uS O D.K n).t j)).snd = 0
    have : φ' ((uS O D.K n).t j) = Pt.t j := by rw [← hφ]; rfl
    rw [this]; rfl
  · show (φ' (data O D.K n r)).snd = u * d r
    rw [← AlgHom.comp_apply, ← hcomp, hΨdef, dualHom_snd, LinearMap.smul_apply, smul_eq_mul]

end Main3
end ArtinAllFieldsProofs.GaloisDeformationChart
