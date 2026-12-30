import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.IdentityCoefficient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def levelTranslationAction (h n j : ℕ) :
    Multiplicative (levelQuotientGroup₂ p h n) →* MulAut (Multiplicative (levelQuotientGroup₂ p h n → ZMod (p ^ j))) where
  toFun g :=
    { toFun := fun f => Multiplicative.ofAdd fun q =>
        Multiplicative.toAdd f (q - Multiplicative.toAdd g)
      invFun := fun f => Multiplicative.ofAdd fun q =>
        Multiplicative.toAdd f (q + Multiplicative.toAdd g)
      left_inv := fun f => by simp
      right_inv := fun f => by simp
      map_mul' := fun f f' => rfl }
  map_one' := by
    refine MulEquiv.ext fun f => ?_
    simp
  map_mul' := fun g g' => by
    refine MulEquiv.ext fun f => ?_
    simp [sub_sub]

abbrev levelWreathProduct (h n j : ℕ) : Type :=
  SemidirectProduct (Multiplicative (levelQuotientGroup₂ p h n → ZMod (p ^ j))) (Multiplicative (levelQuotientGroup₂ p h n))
    (levelTranslationAction p h n j)

instance instFiniteLevelWreathProduct (h n j : ℕ) : Finite (levelWreathProduct p h n j) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

theorem e_card_Q (h n : ℕ) : Nat.card (levelQuotientGroup₂ p h n) = p ^ (n * h) := by
  show Nat.card (Fin h → ZMod (p ^ n)) = _
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]

theorem e_pgP (h n j : ℕ) : IsPGroup p (levelWreathProduct p h n j) := by
  apply IsPGroup.of_card (n := j * p ^ (n * h) + n * h)
  rw [SemidirectProduct.card]
  show Nat.card (levelQuotientGroup₂ p h n → ZMod (p ^ j)) * Nat.card (levelQuotientGroup₂ p h n) = _
  rw [Nat.card_fun, Nat.card_zmod, e_card_Q, ← pow_mul, ← pow_add]

theorem e_pgG (h n : ℕ) : IsPGroup p (Multiplicative (levelQuotientGroup₂ p h n)) :=
  IsPGroup.of_card (n := n * h) (e_card_Q p h n)

def groupRingCoeffReduction {h n : ℕ} (j : ℕ) (r : levelGroupRing p h n) : levelQuotientGroup₂ p h n → ZMod (p ^ j) :=
  fun q => PadicInt.toZModPow j (r.coeff q)

theorem e_red_add {h n : ℕ} (j : ℕ) (r s : levelGroupRing p h n) :
    groupRingCoeffReduction p j (r + s) = groupRingCoeffReduction p j r + groupRingCoeffReduction p j s := by
  funext q
  simp [groupRingCoeffReduction, AddMonoidAlgebra.coeff_add]

theorem e_red_of_mul {h n : ℕ} (j : ℕ) (a : levelQuotientGroup₂ p h n) (r : levelGroupRing p h n) :
    groupRingCoeffReduction p j (groupRingOf p a * r) = fun q => groupRingCoeffReduction p j r (q - a) := by
  funext q
  simp only [groupRingCoeffReduction, sh_coeff_of_mul]
  rw [neg_add_eq_sub]

theorem e_red_zero {h n : ℕ} (j : ℕ) : groupRingCoeffReduction p j (0 : levelGroupRing p h n) = 0 := by
  funext q
  simp [groupRingCoeffReduction]

theorem isLocallyConstant_toZModPow_pi {X : Type} [TopologicalSpace X] {ι : Type} [Finite ι] (m : ℕ)
    (f : ι → X → ℤ_[p]) (hf : ∀ i, Continuous (f i)) :
    IsLocallyConstant (fun x i => PadicInt.toZModPow m (f i x)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hev := fun i => ((AbsoluteGrothendieck.SecondMomentDistributions.MM.isLocallyConstant_toZModPow₄ p m).comp_continuous (hf i)).eventually_eq x
  filter_upwards [Filter.eventually_all.2 hev] with y hy
  funext i
  exact hy i

section Group
variable {F : Type} [Group F] [TopologicalSpace F]
variable {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]}

def crossedHomToWreath (π : Fin h → F → ℤ_[p]) (n j : ℕ) (c : F → levelGroupRing p h n) (x : F) : levelWreathProduct p h n j :=
  ⟨Multiplicative.ofAdd (groupRingCoeffReduction p j (c x)), Multiplicative.ofAdd (levelClass₂ p π n x)⟩

theorem e_T_mul (hπ : ∀ i, IsHom p V (π i)) {n : ℕ} (j : ℕ) {c : F → levelGroupRing p h n}
    (hcr : isContinuousCrossedHom p V π n c) (x : F) (hx : x ∈ V) (y : F) (hy : y ∈ V) :
    crossedHomToWreath p π n j c (x * y) = crossedHomToWreath p π n j c x * crossedHomToWreath p π n j c y := by
  apply SemidirectProduct.ext
  · show Multiplicative.ofAdd (groupRingCoeffReduction p j (c (x * y))) =
      Multiplicative.ofAdd (groupRingCoeffReduction p j (c x)) *
        (levelTranslationAction p h n j (Multiplicative.ofAdd (levelClass₂ p π n x)))
          (Multiplicative.ofAdd (groupRingCoeffReduction p j (c y)))
    rw [hcr.2 x hx y hy, e_red_add, e_red_of_mul]
    rfl
  · show Multiplicative.ofAdd (levelClass₂ p π n (x * y)) =
      Multiplicative.ofAdd (levelClass₂ p π n x) * Multiplicative.ofAdd (levelClass₂ p π n y)
    rw [lev_bar_mul p hπ n x hx y hy]
    rfl

def crossedHomToWreathHom (hπ : ∀ i, IsHom p V (π i)) {n : ℕ} (j : ℕ) {c : F → levelGroupRing p h n}
    (hcr : isContinuousCrossedHom p V π n c) : V →* levelWreathProduct p h n j where
  toFun x := crossedHomToWreath p π n j c x
  map_one' := by
    apply SemidirectProduct.ext
    · show Multiplicative.ofAdd (groupRingCoeffReduction p j (c 1)) = 1
      rw [levelCrossedHom_apply_one p hπ hcr, e_red_zero]
      rfl
    · show Multiplicative.ofAdd (levelClass₂ p π n 1) = 1
      rw [lev_bar_one p hπ]
      rfl
  map_mul' x y := e_T_mul p hπ j hcr x x.2 y y.2

theorem e_hom_apply (hπ : ∀ i, IsHom p V (π i)) {n : ℕ} (j : ℕ) {c : F → levelGroupRing p h n}
    (hcr : isContinuousCrossedHom p V π n c) (x : V) : crossedHomToWreathHom p hπ j hcr x = crossedHomToWreath p π n j c x := rfl

theorem e_hom_lc (hπ : ∀ i, IsHom p V (π i)) {n : ℕ} (j : ℕ) {c : F → levelGroupRing p h n}
    (hcr : isContinuousCrossedHom p V π n c) : IsLocallyConstant (crossedHomToWreathHom p hπ j hcr) := by
  have h1 := isLocallyConstant_toZModPow_pi p j (fun q (x : V) => (c x).coeff q) fun q => (hcr.1 q).domRestrict
  have h2 := isLocallyConstant_toZModPow_pi p n (fun i (x : V) => π i x) fun i => (hπ i).1.domRestrict
  exact h1.comp₂ h2 fun a b => (⟨Multiplicative.ofAdd a, Multiplicative.ofAdd b⟩ : levelWreathProduct p h n j)

theorem crossedHom_eqOn_of_coords_eq (hπ : ∀ i, IsHom p V (π i)) {r : ℕ} {a : Fin r → V} (hF : FreeSys p V r a)
    {n : ℕ} (c c' : F → levelGroupRing p h n) (hcr : isContinuousCrossedHom p V π n c) (hcr' : isContinuousCrossedHom p V π n c')
    (he : crossedHomCoords p (fun i => (a i : F)) c = crossedHomCoords p (fun i => (a i : F)) c') :
    ∀ y ∈ V, c y = c' y := by
  intro y hy
  have key : ∀ j, groupRingCoeffReduction p j (c y) = groupRingCoeffReduction p j (c' y) := by
    intro j
    obtain ⟨t0, -, hu⟩ := hF (levelWreathProduct p h n j) (e_pgP p h n j)
      (fun i => crossedHomToWreath p π n j c (a i))
    have h1 := hu (crossedHomToWreathHom p hπ j hcr) ⟨e_hom_lc p hπ j hcr, fun i => rfl⟩
    have h2 := hu (crossedHomToWreathHom p hπ j hcr') ⟨e_hom_lc p hπ j hcr', fun i => by
      have hi : c (a i) = c' (a i) := congrFun he i
      rw [e_hom_apply]
      unfold crossedHomToWreath
      rw [hi]⟩
    have h3 := DFunLike.congr_fun (h1.trans h2.symm) ⟨y, hy⟩
    rw [e_hom_apply, e_hom_apply] at h3
    exact Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left h3)
  apply AddMonoidAlgebra.coeff_injective
  refine Finsupp.ext fun q => PadicInt.ext_of_toZModPow.mp fun j => ?_
  exact congrFun (key j) q

end Group


def functionReductionSucc (h n j : ℕ) : Multiplicative (levelQuotientGroup₂ p h n → ZMod (p ^ (j + 1))) →*
    Multiplicative (levelQuotientGroup₂ p h n → ZMod (p ^ j)) where
  toFun f := Multiplicative.ofAdd fun q =>
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ j)) (ZMod (p ^ j)) (Multiplicative.toAdd f q)
  map_one' := by
    show Multiplicative.ofAdd (fun q => ZMod.castHom (pow_dvd_pow p (Nat.le_succ j))
      (ZMod (p ^ j)) (0 : ZMod (p ^ (j + 1)))) = Multiplicative.ofAdd 0
    congr 1
    funext q
    exact map_zero _
  map_mul' f f' := by
    show Multiplicative.ofAdd (fun q => ZMod.castHom (pow_dvd_pow p (Nat.le_succ j))
      (ZMod (p ^ j)) (Multiplicative.toAdd f q + Multiplicative.toAdd f' q)) =
      Multiplicative.ofAdd (fun q => ZMod.castHom (pow_dvd_pow p (Nat.le_succ j))
      (ZMod (p ^ j)) (Multiplicative.toAdd f q) + ZMod.castHom (pow_dvd_pow p (Nat.le_succ j))
      (ZMod (p ^ j)) (Multiplicative.toAdd f' q))
    congr 1
    funext q
    exact map_add _ _ _

def wreathReductionSucc (h n j : ℕ) : levelWreathProduct p h n (j + 1) →* levelWreathProduct p h n j :=
  SemidirectProduct.map (functionReductionSucc p h n j) (MonoidHom.id _) fun _ => MonoidHom.ext fun _ => rfl

section Group
variable {F : Type} [Group F] [TopologicalSpace F]
variable {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]}

theorem exists_crossedHom_coords_eq (hc : isAbelianizationCoords p V h π) {r : ℕ} {a : Fin r → V} (hF : FreeSys p V r a)
    (n : ℕ) (z : Fin r → levelGroupRing p h n) :
    ∃ c, isContinuousCrossedHom p V π n c ∧ crossedHomCoords p (fun i => (a i : F)) c = z := by
  classical
  let α : ∀ j, Fin r → levelWreathProduct p h n j := fun j i =>
    ⟨Multiplicative.ofAdd (groupRingCoeffReduction p j (z i)), Multiplicative.ofAdd (levelClass₂ p π n (a i))⟩
  choose t ht hu using fun j => hF (levelWreathProduct p h n j) (e_pgP p h n j) (α j)
  obtain ⟨s0, -, hs⟩ := hF (Multiplicative (levelQuotientGroup₂ p h n)) (e_pgG p h n)
    (fun i => Multiplicative.ofAdd (levelClass₂ p π n (a i)))
  have hbarlc : IsLocallyConstant (levelClassHom p hc n) :=
    (isLocallyConstant_toZModPow_pi p n (fun i (x : V) => π i x) fun i => (hc.1 i).1.domRestrict).comp
      Multiplicative.ofAdd
  have hbar := hs (levelClassHom p hc n) ⟨hbarlc, fun i => rfl⟩
  have hright : ∀ j (x : V), (t j x).right = Multiplicative.ofAdd (levelClass₂ p π n x) := by
    intro j x
    have e := hs ((SemidirectProduct.rightHom).comp (t j)) ⟨by rw [MonoidHom.coe_comp]; exact (ht j).1.comp _, fun i => by
      rw [MonoidHom.comp_apply, (ht j).2 i]; rfl⟩
    exact DFunLike.congr_fun (e.trans hbar.symm) x
  have hcoc : ∀ m (x y : V) (q : levelQuotientGroup₂ p h n),
      Multiplicative.toAdd (t m (x * y)).left q = Multiplicative.toAdd (t m x).left q +
        Multiplicative.toAdd (t m y).left (q - levelClass₂ p π n x) := by
    intro m x y q
    have e := congrArg SemidirectProduct.left (map_mul (t m) x y)
    rw [SemidirectProduct.mul_left, hright m x] at e
    exact congrArg (fun f : Multiplicative (levelQuotientGroup₂ p h n → ZMod (p ^ m)) =>
      (Multiplicative.toAdd f : levelQuotientGroup₂ p h n → ZMod (p ^ m)) q) e
  have hcomp : ∀ m (x : V) (q : levelQuotientGroup₂ p h n),
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
        (Multiplicative.toAdd (t (m + 1) x).left q) = Multiplicative.toAdd (t m x).left q := by
    intro m x q
    have e := hu m ((wreathReductionSucc p h n m).comp (t (m + 1))) ⟨by
        rw [MonoidHom.coe_comp]; exact (ht (m + 1)).1.comp _, fun i => by
      rw [MonoidHom.comp_apply, (ht (m + 1)).2 i]
      apply SemidirectProduct.ext
      · show Multiplicative.ofAdd (fun q => ZMod.castHom (pow_dvd_pow p (Nat.le_succ m))
          (ZMod (p ^ m)) (PadicInt.toZModPow (m + 1) ((z i).coeff q))) =
          Multiplicative.ofAdd (fun q => PadicInt.toZModPow m ((z i).coeff q))
        congr 1
        funext q
        rw [ZMod.castHom_apply, PadicInt.cast_toZModPow _ _ (Nat.le_succ m)]
      · rfl⟩
    exact congrArg (fun w : levelWreathProduct p h n m =>
      (Multiplicative.toAdd (SemidirectProduct.left w) : levelQuotientGroup₂ p h n → ZMod (p ^ m)) q)
      (DFunLike.congr_fun e x)
  have hdvd : ∀ (y : V) (q : levelQuotientGroup₂ p h n) (m : ℕ), (p : ℤ) ^ m ∣
      ((Multiplicative.toAdd (t (m + 1) y).left q).val : ℤ) -
        ((Multiplicative.toAdd (t m y).left q).val : ℤ) := by
    intro y q m
    have h1 := hcomp m y q
    rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
    have h2 : (((Multiplicative.toAdd (t m y).left q).val : ℤ) : ZMod (p ^ m)) =
        (((Multiplicative.toAdd (t (m + 1) y).left q).val : ℤ) : ZMod (p ^ m)) := by
      push_cast; rw [ZMod.natCast_zmod_val, h1]
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h2
    exact_mod_cast this
  let L : V → levelQuotientGroup₂ p h n → ℤ_[p] := fun y q =>
    PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub
      (fun m => ((Multiplicative.toAdd (t m y).left q).val : ℤ)) p (hdvd y q))
  have hL : ∀ (y : V) (q : levelQuotientGroup₂ p h n) (m : ℕ),
      PadicInt.toZModPow m (L y q) = Multiplicative.toAdd (t m y).left q := by
    intro y q m
    simp only [L]
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ p (hdvd y q)]
    simp
  let c : F → levelGroupRing p h n := fun y => if hy : y ∈ V then
    AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun q => L ⟨y, hy⟩ q) else 0
  have hcoef : ∀ (y : F) (hy : y ∈ V) (q : levelQuotientGroup₂ p h n), (c y).coeff q = L ⟨y, hy⟩ q := by
    intro y hy q
    simp [c, hy]
  refine ⟨c, ⟨fun q => ?_, fun x hx y hy => ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro y
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
    filter_upwards [(ht m).1.eventually_eq y] with y' hy'
    rw [dist_eq_norm]
    show ‖(c y').coeff q - (c y).coeff q‖ < ε
    rw [hcoef _ y'.2, hcoef _ y.2]
    have h0 : PadicInt.toZModPow m (L y' q - L y q) = 0 := by
      rw [map_sub, hL, hL, hy', sub_self]
    rw [AbsoluteGrothendieck.SecondMomentDistributions.MM.toZModPow_eq_zero_iff_norm_le] at h0
    exact lt_of_le_of_lt h0 hm
  · apply AddMonoidAlgebra.coeff_injective
    refine Finsupp.ext fun q => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, sh_coeff_of_mul]
    refine PadicInt.ext_of_toZModPow.mp fun m => ?_
    rw [map_add, hcoef _ (V.mul_mem hx hy), hcoef _ hx, hcoef _ hy, hL, hL, hL, neg_add_eq_sub]
    exact hcoc m ⟨x, hx⟩ ⟨y, hy⟩ q
  · funext i
    apply AddMonoidAlgebra.coeff_injective
    refine Finsupp.ext fun q => ?_
    show (c (a i)).coeff q = (z i).coeff q
    rw [hcoef _ (a i).2]
    refine PadicInt.ext_of_toZModPow.mp fun m => ?_
    rw [hL]
    have e := (ht m).2 i
    rw [show (⟨(a i : F), (a i).2⟩ : V) = a i from rfl, e]
    rfl

end Group

theorem R1F_thm : freeCoordsBijective p := by
  intro F _ _ _ _ _ _ V h π r a _ hc hF n
  exact ⟨exists_crossedHom_coords_eq p hc hF n, fun c c' hcr hcr' he =>
    crossedHom_eqOn_of_coords_eq p hc.1 hF c c' hcr hcr' he⟩

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
