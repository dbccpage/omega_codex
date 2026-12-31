import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section

section Aff
variable (K : Type) [CommRing K] (Q : Type) [AddCommGroup Q]

@[ext] structure groupRingAffineGroup where
  c : AddMonoidAlgebra K Q
  q : Q

variable {K Q}

instance instMulGroupRingAffineGroup : Mul (groupRingAffineGroup K Q) :=
  ⟨fun x y => ⟨x.c + AddMonoidAlgebra.single x.q 1 * y.c, x.q + y.q⟩⟩
instance instOneGroupRingAffineGroup : One (groupRingAffineGroup K Q) := ⟨⟨0, 0⟩⟩
instance instInvGroupRingAffineGroup : Inv (groupRingAffineGroup K Q) :=
  ⟨fun x => ⟨-(AddMonoidAlgebra.single (-x.q) 1 * x.c), -x.q⟩⟩

theorem r1s_mul_c (x y : groupRingAffineGroup K Q) :
    (x * y).c = x.c + AddMonoidAlgebra.single x.q 1 * y.c := rfl
theorem r1s_mul_q (x y : groupRingAffineGroup K Q) : (x * y).q = x.q + y.q := rfl
theorem r1s_one_c : (1 : groupRingAffineGroup K Q).c = 0 := rfl
theorem r1s_one_q : (1 : groupRingAffineGroup K Q).q = 0 := rfl
theorem r1s_inv_c (x : groupRingAffineGroup K Q) :
    x⁻¹.c = -(AddMonoidAlgebra.single (-x.q) 1 * x.c) := rfl
theorem r1s_inv_q (x : groupRingAffineGroup K Q) : x⁻¹.q = -x.q := rfl

theorem r1s_single_add (a b : Q) :
    (AddMonoidAlgebra.single (a + b) 1 : AddMonoidAlgebra K Q) =
      AddMonoidAlgebra.single a 1 * AddMonoidAlgebra.single b 1 := by
  rw [AddMonoidAlgebra.single_mul_single, one_mul]

theorem r1s_single_zero :
    (AddMonoidAlgebra.single (0 : Q) 1 : AddMonoidAlgebra K Q) = 1 :=
  (AddMonoidAlgebra.one_def).symm

theorem r1s_single_neg (a : Q) :
    (AddMonoidAlgebra.single a 1 : AddMonoidAlgebra K Q) * AddMonoidAlgebra.single (-a) 1 = 1 := by
  rw [← r1s_single_add, add_neg_cancel, r1s_single_zero]

instance instGroupGroupRingAffineGroup : Group (groupRingAffineGroup K Q) where
  mul_assoc x y z := by
    refine groupRingAffineGroup.ext ?_ ?_
    · simp only [r1s_mul_c, r1s_mul_q, r1s_single_add]
      ring
    · simp only [r1s_mul_q, add_assoc]
  one_mul x := by
    refine groupRingAffineGroup.ext ?_ ?_
    · simp only [r1s_mul_c, r1s_one_c, r1s_one_q, r1s_single_zero, one_mul, zero_add]
    · simp only [r1s_mul_q, r1s_one_q, zero_add]
  mul_one x := by
    refine groupRingAffineGroup.ext ?_ ?_
    · simp only [r1s_mul_c, r1s_one_c, mul_zero, add_zero]
    · simp only [r1s_mul_q, r1s_one_q, add_zero]
  inv_mul_cancel x := by
    refine groupRingAffineGroup.ext ?_ ?_
    · simp only [r1s_mul_c, r1s_inv_c, r1s_inv_q, r1s_one_c, neg_add_cancel]
    · simp only [r1s_mul_q, r1s_inv_q, r1s_one_q, neg_add_cancel]

theorem r1s_comm (x y : groupRingAffineGroup K Q) :
    x * y * x⁻¹ * y⁻¹ = ⟨(1 - AddMonoidAlgebra.single y.q 1) * x.c +
      (AddMonoidAlgebra.single x.q 1 - 1) * y.c, 0⟩ := by
  refine groupRingAffineGroup.ext ?_ ?_
  · have h3 : x.q + y.q + -x.q = y.q := by abel
    simp only [r1s_mul_c, r1s_mul_q, r1s_inv_c, r1s_inv_q, h3, r1s_single_add]
    have hA := r1s_single_neg (K := K) x.q
    have hB := r1s_single_neg (K := K) y.q
    linear_combination (-(AddMonoidAlgebra.single y.q 1 : AddMonoidAlgebra K Q) * x.c) * hA +
      (-y.c) * hB
  · simp only [r1s_mul_q, r1s_inv_q]
    abel

theorem r1s_prod : ∀ {g : ℕ} (f : Fin g → groupRingAffineGroup K Q), (∀ i, (f i).q = 0) →
    (List.ofFn f).prod = ⟨∑ i, (f i).c, 0⟩
  | 0, f, _ => by
    refine groupRingAffineGroup.ext ?_ ?_ <;> simp [r1s_one_c, r1s_one_q]
  | g + 1, f, hf => by
    rw [List.ofFn_succ, List.prod_cons, r1s_prod (fun i => f i.succ) (fun i => hf i.succ)]
    refine groupRingAffineGroup.ext ?_ ?_
    · simp only [r1s_mul_c, hf 0, r1s_single_zero, one_mul, Fin.sum_univ_succ]
    · simp only [r1s_mul_q, hf 0, add_zero]

def affineGroupMap {K' : Type} [CommRing K'] (f : K →+* K') : groupRingAffineGroup K Q →* groupRingAffineGroup K' Q where
  toFun x := ⟨AddMonoidAlgebra.mapRingHom Q f x.c, x.q⟩
  map_one' := by
    refine groupRingAffineGroup.ext ?_ rfl
    simp only [r1s_one_c, map_zero]
  map_mul' x y := by
    refine groupRingAffineGroup.ext ?_ rfl
    simp only [r1s_mul_c, map_add, map_mul]
    congr 2
    ext; simp

theorem r1s_map_c {K' : Type} [CommRing K'] (f : K →+* K') (x : groupRingAffineGroup K Q) :
    (affineGroupMap f x).c = AddMonoidAlgebra.mapRingHom Q f x.c := rfl
theorem r1s_map_q {K' : Type} [CommRing K'] (f : K →+* K') (x : groupRingAffineGroup K Q) :
    (affineGroupMap f x).q = x.q := rfl

theorem r1s_map_map {K' K'' : Type} [CommRing K'] [CommRing K''] (f : K' →+* K'')
    (f' : K →+* K') (x : groupRingAffineGroup K Q) :
    affineGroupMap f (affineGroupMap f' x) = affineGroupMap (f.comp f') x := by
  refine groupRingAffineGroup.ext ?_ rfl
  ext; simp [r1s_map_c]

def affineGroupToQuotient : groupRingAffineGroup K Q →* Multiplicative Q where
  toFun x := Multiplicative.ofAdd x.q
  map_one' := rfl
  map_mul' _ _ := rfl

def affineGroupEquivProd : groupRingAffineGroup K Q ≃ AddMonoidAlgebra K Q × Q where
  toFun x := (x.c, x.q)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteGroupRingAffineGroup [Finite K] [Finite Q] : Finite (groupRingAffineGroup K Q) := by
  have : Finite (Q →₀ K) := Finite.of_equiv _ Finsupp.equivFunOnFinite.symm
  have : Finite (AddMonoidAlgebra K Q) := Finite.of_equiv _ AddMonoidAlgebra.coeffEquiv.symm
  exact Finite.of_equiv _ affineGroupEquivProd.symm

theorem r1s_card [Finite K] [Finite Q] :
    Nat.card (groupRingAffineGroup K Q) = Nat.card K ^ Nat.card Q * Nat.card Q := by
  rw [Nat.card_congr affineGroupEquivProd, Nat.card_prod, Nat.card_congr AddMonoidAlgebra.coeffEquiv,
    Nat.card_congr Finsupp.equivFunOnFinite, Nat.card_fun]

end Aff

section Grp
variable (p : ℕ) [Fact p.Prime]

instance instNeZeroPrimePowSurfaceSystem (j : ℕ) : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem r1s_card_Q (h n : ℕ) : Nat.card (levelQuotientGroup₂ p h n) = p ^ (n * h) := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul]

theorem r1s_isP (h n j : ℕ) : IsPGroup p (groupRingAffineGroup (ZMod (p ^ j)) (levelQuotientGroup₂ p h n)) := by
  apply IsPGroup.of_card (n := j * p ^ (n * h) + n * h)
  rw [r1s_card, r1s_card_Q, Nat.card_zmod, ← pow_mul, ← pow_add]

theorem isPGroup_levelQuotientGroup (h n : ℕ) : IsPGroup p (Multiplicative (levelQuotientGroup₂ p h n)) := by
  apply IsPGroup.of_card (n := n * h)
  rw [show Nat.card (Multiplicative (levelQuotientGroup₂ p h n)) = Nat.card (levelQuotientGroup₂ p h n) from rfl,
    r1s_card_Q]

def affineGroupReduction (h n j : ℕ) :
    groupRingAffineGroup ℤ_[p] (levelQuotientGroup₂ p h n) →* groupRingAffineGroup (ZMod (p ^ j)) (levelQuotientGroup₂ p h n) :=
  affineGroupMap (PadicInt.toZModPow j)

theorem r1s_map_of {K' : Type} [CommRing K'] (f : ℤ_[p] →+* K') {h n : ℕ} (q : levelQuotientGroup₂ p h n) :
    AddMonoidAlgebra.mapRingHom (levelQuotientGroup₂ p h n) f (groupRingOf p q) = AddMonoidAlgebra.single q 1 := by
  ext q'
  by_cases hq : q = q' <;> simp [groupRingOf, AddMonoidAlgebra.coeff_single, hq]

theorem r1s_eq_of_red {h n : ℕ} (u w : levelGroupRing p h n)
    (huw : ∀ j, AddMonoidAlgebra.mapRingHom (levelQuotientGroup₂ p h n) (PadicInt.toZModPow j) u =
      AddMonoidAlgebra.mapRingHom (levelQuotientGroup₂ p h n) (PadicInt.toZModPow j) w) : u = w := by
  ext q
  apply PadicInt.ext_of_toZModPow.mp
  intro j
  have := congrArg (fun x => x.coeff q) (huw j)
  simpa using this

variable {F : Type} [Group F] [TopologicalSpace F]

theorem r1s_lim {V : Subgroup F} (f : (j : ℕ) → V → ZMod (p ^ j))
    (hlc : ∀ j, IsLocallyConstant (f j))
    (hcomp : ∀ j y, ((f (j + 1) y : ZMod (p ^ (j + 1))).cast : ZMod (p ^ j)) = f j y) :
    ∃ L : F → ℤ_[p], ContinuousOn L V ∧ ∀ j (y : V), PadicInt.toZModPow j (L y) = f j y := by
  classical
  have hdvd : ∀ (y : V) (m : ℕ), (p : ℤ) ^ m ∣
      ((f (m + 1) y).val : ℤ) - ((f m y).val : ℤ) := by
    intro y m
    have h1 := hcomp m y
    rw [ZMod.cast_eq_val] at h1
    have h2 : (((f m y).val : ℤ) : ZMod (p ^ m)) = (((f (m + 1) y).val : ℤ) : ZMod (p ^ m)) := by
      push_cast; rw [ZMod.natCast_zmod_val, h1]
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h2
    exact_mod_cast this
  let L : F → ℤ_[p] := fun x => if hx : x ∈ V then
      PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub
        (fun m => ((f m ⟨x, hx⟩).val : ℤ)) p (hdvd ⟨x, hx⟩)) else 0
  have hL : ∀ (y : V) (m : ℕ), PadicInt.toZModPow m (L y) = f m y := by
    intro y m
    simp only [L, dif_pos y.2]
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ p (hdvd ⟨(y : F), y.2⟩)]
    simp
  refine ⟨L, ?_, fun j y => hL y j⟩
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
  filter_upwards [(hlc m).eventually_eq y] with y' hy'
  rw [dist_eq_norm]
  have : PadicInt.toZModPow m (L y' - L y) = 0 := by
    rw [map_sub, hL y' m, hL y m, hy', sub_self]
  rw [MM.toZModPow_eq_zero_iff_norm_le] at this
  exact lt_of_le_of_lt this hm

theorem r1s_ext {V : Subgroup F} {g : ℕ} {a b : Fin g → V} (hS : SurfSys p V g a b)
    {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) {t t' : V →* P}
    (ht : IsLocallyConstant t) (ht' : IsLocallyConstant t') (ha : ∀ i, t (a i) = t' (a i))
    (hb : ∀ i, t (b i) = t' (b i)) : t = t' := by
  have h1 := congrArg t hS.2.1
  rw [map_list_prod, List.map_ofFn, map_one] at h1
  obtain ⟨t0, -, hu⟩ := hS.2.2 P hP (fun i => t (a i)) (fun i => t (b i))
    (by simpa [Function.comp_def, map_mul, map_inv] using h1)
  rw [hu t ⟨ht, fun i => rfl, fun i => rfl⟩, hu t' ⟨ht', fun i => (ha i).symm, fun i => (hb i).symm⟩]

variable {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]}

theorem r1s_bar_mul (hπ : ∀ i, IsHom p V (π i)) (n : ℕ) {x y : F} (hx : x ∈ V) (hy : y ∈ V) :
    levelClass₂ p π n (x * y) = levelClass₂ p π n x + levelClass₂ p π n y := by
  funext i
  simp only [levelClass₂, Pi.add_apply, (hπ i).2 x hx y hy, map_add]

theorem r1s_bar_one (hπ : ∀ i, IsHom p V (π i)) (n : ℕ) : levelClass₂ p π n 1 = 0 := by
  funext i
  have := (hπ i).2 1 V.one_mem 1 V.one_mem
  simp only [mul_one] at this
  have h0 : π i 1 = 0 := by linear_combination -this
  simp [levelClass₂, h0]

theorem map_one_eq_zero_of_crossed_identity (hπ : ∀ i, IsHom p V (π i)) {n : ℕ} {c : F → levelGroupRing p h n}
    (hc : ∀ x ∈ V, ∀ y ∈ V, c (x * y) = c x + groupRingOf p (levelClass₂ p π n x) * c y) : c 1 = 0 := by
  have := hc 1 V.one_mem 1 V.one_mem
  rw [mul_one, r1s_bar_one p hπ, groupRingOf, r1s_single_zero, one_mul] at this
  linear_combination -this

def crossedHomToAffineHom (hπ : ∀ i, IsHom p V (π i)) (n : ℕ) (c : F → levelGroupRing p h n)
    (hc : ∀ x ∈ V, ∀ y ∈ V, c (x * y) = c x + groupRingOf p (levelClass₂ p π n x) * c y) :
    V →* groupRingAffineGroup ℤ_[p] (levelQuotientGroup₂ p h n) where
  toFun x := ⟨c x, levelClass₂ p π n x⟩
  map_one' := groupRingAffineGroup.ext (map_one_eq_zero_of_crossed_identity p hπ hc) (r1s_bar_one p hπ n)
  map_mul' x y := groupRingAffineGroup.ext (hc x x.2 y y.2) (r1s_bar_mul p hπ n x.2 y.2)

theorem r1s_hom_apply (hπ : ∀ i, IsHom p V (π i)) (n : ℕ) (c : F → levelGroupRing p h n) hc (x : V) :
    crossedHomToAffineHom p hπ n c hc x = ⟨c x, levelClass₂ p π n x⟩ := rfl

theorem r1s_lc (hπ : ∀ i, IsHom p V (π i)) (n j : ℕ) (c : F → levelGroupRing p h n) hc
    (hcont : ∀ q, ContinuousOn (fun x => (c x).coeff q) (V : Set F)) :
    IsLocallyConstant ((affineGroupReduction p h n j).comp (crossedHomToAffineHom p hπ n c hc)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  have h1 : ∀ q, ∀ᶠ x : V in nhds y, PadicInt.toZModPow j ((c x).coeff q) =
      PadicInt.toZModPow j ((c y).coeff q) := fun q =>
    ((MM.isLocallyConstant_toZModPow₄ p j).comp_continuous
      (continuousOn_iff_continuous_domRestrict.mp (hcont q))).eventually_eq y
  have h2 : ∀ i, ∀ᶠ x : V in nhds y, PadicInt.toZModPow n (π i x) =
      PadicInt.toZModPow n (π i y) := fun i =>
    ((MM.isLocallyConstant_toZModPow₄ p n).comp_continuous
      (continuousOn_iff_continuous_domRestrict.mp (hπ i).1)).eventually_eq y
  filter_upwards [Filter.eventually_all.2 h1, Filter.eventually_all.2 h2] with x hx1 hx2
  refine groupRingAffineGroup.ext ?_ ?_
  · ext q
    simp only [MonoidHom.comp_apply, affineGroupReduction, r1s_map_c, r1s_hom_apply,
      AddMonoidAlgebra.coeff_mapRingHom]
    exact hx1 q
  · funext i
    exact hx2 i

end Grp

section Main
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]}

theorem r1s_dot {g n : ℕ} (a b : Fin g → V) (z : Fin (g + g) → levelGroupRing p h n) :
    groupRingDot₂ p (surfaceRelatorRow p π n a b) z = ∑ i, ((1 - groupRingOf p (levelClass₂ p π n (b i))) * z (Fin.castAdd g i) +
      (groupRingOf p (levelClass₂ p π n (a i)) - 1) * z (Fin.natAdd g i)) := by
  simp only [groupRingDot₂, surfaceRelatorRow, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Finset.sum_add_distrib]

theorem r1s_fwd (hπ : ∀ i, IsHom p V (π i)) {g : ℕ} {a b : Fin g → V}
    (hS : SurfSys p V g a b) (n : ℕ) (c : F → levelGroupRing p h n) (hcr : isContinuousCrossedHom p V π n c) :
    groupRingDot₂ p (surfaceRelatorRow p π n a b) (crossedHomCoords p (surfaceGenerators a b) c) = 0 := by
  have h1 := congrArg (crossedHomToAffineHom p hπ n c hcr.2) hS.2.1
  rw [map_list_prod, List.map_ofFn, map_one] at h1
  have h2 : (List.ofFn (⇑(crossedHomToAffineHom p hπ n c hcr.2) ∘ fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹)) =
      List.ofFn (fun i => (⟨(1 - groupRingOf p (levelClass₂ p π n (b i))) * c (a i) +
        (groupRingOf p (levelClass₂ p π n (a i)) - 1) * c (b i), 0⟩ : groupRingAffineGroup ℤ_[p] (levelQuotientGroup₂ p h n))) := by
    congr 1
    funext i
    simp only [Function.comp_apply, map_mul, map_inv, r1s_comm]
    rfl
  rw [h2, r1s_prod _ (fun i => rfl)] at h1
  have h3 := congrArg groupRingAffineGroup.c h1
  rw [r1s_dot]
  simp only [crossedHomCoords, surfaceGenerators, Fin.append_left, Fin.append_right]
  exact h3

theorem r1s_uniq (hπ : ∀ i, IsHom p V (π i)) {g : ℕ} {a b : Fin g → V}
    (hS : SurfSys p V g a b) (n : ℕ) (c c' : F → levelGroupRing p h n) (hc : isContinuousCrossedHom p V π n c)
    (hc' : isContinuousCrossedHom p V π n c') (he : crossedHomCoords p (surfaceGenerators a b) c = crossedHomCoords p (surfaceGenerators a b) c') :
    ∀ y ∈ V, c y = c' y := by
  intro y hy
  have ha : ∀ i, c (a i) = c' (a i) := fun i => by
    have := congrFun he (Fin.castAdd g i)
    simp only [crossedHomCoords, surfaceGenerators, Fin.append_left] at this
    exact this
  have hb : ∀ i, c (b i) = c' (b i) := fun i => by
    have := congrFun he (Fin.natAdd g i)
    simp only [crossedHomCoords, surfaceGenerators, Fin.append_right] at this
    exact this
  apply r1s_eq_of_red
  intro j
  have e := r1s_ext p hS (r1s_isP p h n j) (r1s_lc p hπ n j c hc.2 hc.1)
    (r1s_lc p hπ n j c' hc'.2 hc'.1)
    (fun i => by simp only [MonoidHom.comp_apply, r1s_hom_apply, ha i])
    (fun i => by simp only [MonoidHom.comp_apply, r1s_hom_apply, hb i])
  exact congrArg groupRingAffineGroup.c (DFunLike.congr_fun e ⟨y, hy⟩)

theorem r1s_exists (hc : isAbelianizationCoords p V h π) {g : ℕ} {a b : Fin g → V}
    (hS : SurfSys p V g a b) (n : ℕ) (z : Fin (g + g) → levelGroupRing p h n)
    (hz : groupRingDot₂ p (surfaceRelatorRow p π n a b) z = 0) :
    ∃ c, isContinuousCrossedHom p V π n c ∧ crossedHomCoords p (surfaceGenerators a b) c = z := by
  classical
  have hπ := hc.1
  let A : Fin g → groupRingAffineGroup ℤ_[p] (levelQuotientGroup₂ p h n) := fun i => ⟨z (Fin.castAdd g i), levelClass₂ p π n (a i)⟩
  let B : Fin g → groupRingAffineGroup ℤ_[p] (levelQuotientGroup₂ p h n) := fun i => ⟨z (Fin.natAdd g i), levelClass₂ p π n (b i)⟩
  have hrel0 : (List.ofFn fun i => A i * B i * (A i)⁻¹ * (B i)⁻¹).prod = 1 := by
    simp only [r1s_comm]
    rw [r1s_prod _ (fun i => rfl)]
    refine groupRingAffineGroup.ext ?_ rfl
    rw [r1s_one_c, ← hz, r1s_dot]
    rfl
  have hrel : ∀ j, (List.ofFn fun i => affineGroupReduction p h n j (A i) * affineGroupReduction p h n j (B i) *
      (affineGroupReduction p h n j (A i))⁻¹ * (affineGroupReduction p h n j (B i))⁻¹).prod = 1 := by
    intro j
    have := congrArg (affineGroupReduction p h n j) hrel0
    rw [map_list_prod, List.map_ofFn, map_one] at this
    simpa [Function.comp_def, map_mul, map_inv] using this
  choose t ht using fun j => (hS.2.2 _ (r1s_isP p h n j) _ _ (hrel j)).exists
  have h0 : ∀ x ∈ V, ∀ y ∈ V, (fun _ => (0 : levelGroupRing p h n)) (x * y) =
      (fun _ => (0 : levelGroupRing p h n)) x + groupRingOf p (levelClass₂ p π n x) * (fun _ => (0 : levelGroupRing p h n)) y :=
    fun _ _ _ _ => by simp
  have hq : ∀ j (y : V), (t j y).q = levelClass₂ p π n y := by
    intro j y
    have e := r1s_ext p hS (isPGroup_levelQuotientGroup p h n) (t := affineGroupToQuotient.comp (t j))
      (t' := affineGroupToQuotient.comp ((affineGroupReduction p h n 0).comp (crossedHomToAffineHom p hπ n _ h0)))
      (by rw [MonoidHom.coe_comp]; exact (ht j).1.comp _)
      (by rw [MonoidHom.coe_comp]
          exact (r1s_lc p hπ n 0 _ h0 (fun q => continuousOn_const)).comp _)
      (fun i => by simp only [MonoidHom.comp_apply, (ht j).2.1 i]; rfl)
      (fun i => by simp only [MonoidHom.comp_apply, (ht j).2.2 i]; rfl)
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun e y)
  have hcompat : ∀ j, (affineGroupMap (ZMod.castHom (pow_dvd_pow p (Nat.le_succ j))
      (ZMod (p ^ j)))).comp (t (j + 1)) = t j := by
    intro j
    apply r1s_ext p hS (r1s_isP p h n j)
    · rw [MonoidHom.coe_comp]; exact (ht (j + 1)).1.comp _
    · exact (ht j).1
    · intro i
      rw [MonoidHom.comp_apply, (ht (j + 1)).2.1 i, (ht j).2.1 i, affineGroupReduction, affineGroupReduction,
        r1s_map_map, PadicInt.zmod_cast_comp_toZModPow j (j + 1) (Nat.le_succ j)]
    · intro i
      rw [MonoidHom.comp_apply, (ht (j + 1)).2.2 i, (ht j).2.2 i, affineGroupReduction, affineGroupReduction,
        r1s_map_map, PadicInt.zmod_cast_comp_toZModPow j (j + 1) (Nat.le_succ j)]
  have hL : ∀ q : levelQuotientGroup₂ p h n, ∃ L : F → ℤ_[p], ContinuousOn L V ∧
      ∀ j (y : V), PadicInt.toZModPow j (L y) = (t j y).c.coeff q := by
    intro q
    apply r1s_lim p (fun j y => (t j y).c.coeff q)
    · intro j; exact (ht j).1.comp (fun x => x.c.coeff q)
    · intro j y
      have := congrArg (fun x => x.c.coeff q) (DFunLike.congr_fun (hcompat j) y)
      simpa [r1s_map_c, AddMonoidAlgebra.coeff_mapRingHom] using this
  choose L hLc hLv using hL
  let c : F → levelGroupRing p h n := fun x =>
    AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun q => L q x))
  have hcq : ∀ x q, (c x).coeff q = L q x := fun x q => by simp [c]
  have hkey : ∀ j (y : V), AddMonoidAlgebra.mapRingHom (levelQuotientGroup₂ p h n) (PadicInt.toZModPow j) (c y) =
      (t j y).c := by
    intro j y
    ext q
    rw [AddMonoidAlgebra.coeff_mapRingHom, hcq, hLv]
  refine ⟨c, ⟨fun q => ?_, fun x hx y hy => ?_⟩, ?_⟩
  · simp only [hcq]; exact hLc q
  · apply r1s_eq_of_red
    intro j
    have e2 := congrArg groupRingAffineGroup.c (map_mul (t j) ⟨x, hx⟩ ⟨y, hy⟩)
    rw [r1s_mul_c] at e2
    rw [map_add, map_mul, hkey j ⟨x, hx⟩, hkey j ⟨y, hy⟩, r1s_map_of,
      show x * y = ((⟨x, hx⟩ * ⟨y, hy⟩ : V) : F) from rfl, hkey j, e2, hq j ⟨x, hx⟩]
  · funext k
    apply r1s_eq_of_red
    intro j
    induction k using Fin.addCases with
    | left i =>
      simp only [crossedHomCoords, surfaceGenerators, Fin.append_left]
      rw [hkey j (a i), (ht j).2.1 i]; rfl
    | right i =>
      simp only [crossedHomCoords, surfaceGenerators, Fin.append_right]
      rw [hkey j (b i), (ht j).2.2 i]; rfl

theorem surfaceCoordsBijOnKer_holds : surfaceCoordsBijOnKer p := by
  intro F _ _ _ _ _ _ V h π g a b _ hc hS n
  refine ⟨fun z => ⟨fun hz => r1s_exists p hc hS n z hz, ?_⟩,
    fun c c' hcr hcr' he => r1s_uniq p hc.1 hS n c c' hcr hcr' he⟩
  rintro ⟨c, hcr, rfl⟩
  exact r1s_fwd p hc.1 hS n c hcr

end Main

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
