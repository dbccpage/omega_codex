import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.IndependentLetters
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InvariantForms
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinLadder.Low
variable {n : ℕ} {R S Γ ι J J' : Type} [CommRing R] [CommRing S] [Monoid Γ] [Fintype ι] [DecidableEq ι]
  [Fintype J] [Fintype J']

def Off (Q : Prop → Prop) (y : Cone n (0 : R)) : Prop := ∀ i k, Same i k ∨ Q (k = Fin.last n) → y.m i k = 0

theorem Off.mul_right {Q} {y : Cone n (0 : R)} (h : Off Q y) (u) : Off Q (y * u) := fun i k hik => by
  rw [Cone.mul_m]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h1 : Same i j
  · simp [h i j (.inl h1)]
  by_cases h2 : Same i k
  · simp [coneStructureConst, h1, h2]
  have : (j = Fin.last n) = (k = Fin.last n) := propext (by unfold Same at h1 h2; tauto)
  simp [h i j (.inr (this ▸ hik.resolve_left h2))]

theorem Off.mul_left {Q} {y : Cone n (0 : R)} (h : Off Q y) (u) : Off Q (u * y) := fun i k hik => by
  rw [Cone.mul_m]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h1 : Same j k
  · simp [h j k (.inl h1)]
  rcases hik with h2 | h2
  · have : ¬ Same i j := by unfold Same at *; tauto
    simp [coneStructureConst, this, h2]
  · simp [h j k (.inr h2)]

theorem Off.mul_eq_zero {Q Q'} {y y' : Cone n (0 : R)} (h : Off Q y) (h' : Off Q' y') : y * y' = 0 := by
  ext i k
  rw [Cone.mul_m]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h1 : Same i j
  · simp [h i j (.inl h1)]
  by_cases h2 : Same j k
  · simp [h' j k (.inl h2)]
  have : Same i k := by unfold Same at *; tauto
  simp [coneStructureConst, this, h1]

theorem cross_comm {t : R} (y y' : Cone n t) : y.cross y' = y'.cross y := by
  unfold Cone.cross
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => if_congr Iff.comm rfl (mul_comm _ _)

theorem Off.cross_mul {Q Q'} {y y' : Cone n (0 : R)} (h : Off Q y) (h' : Off Q' y') (u) :
    (y * u).cross y' = y.cross (u * y') := by
  have e1 : ∀ i k, (if Same i k then 0 else (y * u).m i k * y'.m k i) = ∑ j, y.m i j * u.m j k * y'.m k i := by
    intro i k
    split_ifs with h1
    · simp [h' k i (.inl (Iff.symm h1))]
    · simp [Cone.mul_m, coneStructureConst, h1, Finset.sum_mul]
  have e2 : ∀ i j, (if Same i j then 0 else y.m i j * (u * y').m j i) = ∑ k, y.m i j * u.m j k * y'.m k i := by
    intro i j
    split_ifs with h1
    · simp [h i j (.inl h1)]
    · have : ¬ Same j i := fun h => h1 (Iff.symm h)
      simp [Cone.mul_m, coneStructureConst, this, Finset.mul_sum, mul_assoc]
  simp only [Cone.cross, e1, e2]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

def crossL : Cone n (0 : R) →ₗ[R] Cone n (0 : R) →ₗ[R] R := by
  refine LinearMap.mk₂ R Cone.cross ?_ ?_ ?_ ?_ <;> intros <;>
    simp only [Cone.cross, ← Finset.sum_add_distrib, Finset.smul_sum] <;>
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_ <;>
    split_ifs <;> simp <;> ring

@[simp] theorem crossL_apply (y y' : Cone n (0 : R)) : crossL y y' = y.cross y' := rfl
@[simp] theorem zero_cross (y : Cone n (0 : R)) : Cone.cross 0 y = 0 := by simp [Cone.cross]
@[simp] theorem cross_zero (y : Cone n (0 : R)) : y.cross 0 = 0 := by simp [Cone.cross]

theorem sum_m (s : Finset J) (y : J → Cone n (0 : R)) (i k) : (∑ j ∈ s, y j).m i k = ∑ j ∈ s, (y j).m i k :=
  map_sum (⟨⟨fun y => y.m i k, rfl⟩, fun _ _ => rfl⟩ : Cone n (0 : R) →+ R) y s

def unit (c : Full n) : Cone n (0 : R) := ⟨Matrix.of fun i k => if (i, k) = c then 1 else 0⟩

theorem off_unit {c : Full n} (h : ¬ Same c.1 c.2) : Off (fun _ => False) (unit c : Cone n (0 : R)) := by
  rintro i k (hik | ⟨⟨⟩⟩)
  exact if_neg (by rintro rfl; exact h hik)

theorem unit_mul_m (c : Full n) (y : Cone n (0 : R)) (i k) :
    (unit c * y).m i k = if i = c.1 then coneStructureConst 0 i c.2 k * y.m c.2 k else 0 := by
  by_cases h : i = c.1 <;> simp [Cone.mul_m, unit, Prod.ext_iff, h]

theorem cross_unit (r s : Fin n) (y y' : Cone n (0 : R)) :
    (unit (r.castSucc, Fin.last n) * y).cross (unit (Fin.last n, s.castSucc) * y') =
      y.m (Fin.last n) (Fin.last n) * y'.m s.castSucc r.castSucc := by
  rw [Cone.cross, Finset.sum_eq_single r.castSucc, Finset.sum_eq_single (Fin.last n)]
  · simp [unit_mul_m, Same, coneStructureConst]
  · intro k _ hk; simp [unit_mul_m, hk]
  · simp
  · intro k _ hk; simp [unit_mul_m, hk]
  · simp

def IsRel (c : Γ → ι → R) (z : J → R) (γ : J → Γ) : Prop := ∀ a, ∑ j, z j * c (γ j) a = 0

def bil (b : Γ → Γ → R) (z : J → R) (γ : J → Γ) (z' : J' → R) (γ' : J' → Γ) : R :=
  ∑ i, ∑ j, z i * z' j * b (γ i) (γ' j)

theorem bil_eq (b : Γ → Γ → R) (z : J → R) (γ) (z' : J' → R) (γ') :
    bil b z γ z' γ' = ∑ i, z i * ∑ j, z' j * b (γ i) (γ' j) := by
  simp only [bil, Finset.mul_sum, mul_assoc]

theorem bil_swap (b : Γ → Γ → R) (z : J → R) (γ) (z' : J' → R) (γ') :
    bil b z γ z' γ' = bil (fun g h => b h g) z' γ' z γ := by
  unfold bil; rw [Finset.sum_comm]; simp only [mul_comm]

theorem bil_comb (s t : R) (b b' : Γ → Γ → R) (z : J → R) (γ) (z' : J' → R) (γ') :
    bil (fun g h => s * b g h - t * b' g h) z γ z' γ' = s * bil b z γ z' γ' - t * bil b' z γ z' γ' := by
  simp only [bil, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem bil_smul (s : R) (b : Γ → Γ → R) (z : J → R) (γ) (z' : J' → R) (γ') :
    bil (fun g h => s * b g h) z γ z' γ' = s * bil b z γ z' γ' := by
  simpa using bil_comb s 0 b b z γ z' γ'

theorem onRel_eq (c : Γ → ι → R) (b g h) : onRel c b g h = bil b (rel c g) g (rel c h) h := rfl

theorem isRel_rel (c : Γ → ι → R) (g) : IsRel c (rel c g) g := sum_rel_mul c g

theorem onRel_comm (c : Γ → ι → R) {b : Γ → Γ → R} (hb : ∀ g h, b g h = b h g) (g h) :
    onRel c b g h = onRel c b h g := by
  rw [onRel_eq, bil_swap, onRel_eq]; congr 1; ext; apply hb

variable {x : ConeRepresentation n Γ R}

theorem isRel_iff {z : J → R} {γ : J → Γ} : IsRel (levi x) z γ ↔ Off (fun _ => False) (∑ j, z j • x (γ j)) := by
  simp [IsRel, Off, sum_m, levi]

theorem IsRel.mul_right {z : J → R} {γ : J → Γ} (h : IsRel (levi x) z γ) (u : Γ) :
    IsRel (levi x) z fun j => γ j * u := by
  simpa [isRel_iff, Finset.sum_mul] using (isRel_iff.1 h).mul_right (x u)

theorem IsRel.mul_left {z : J → R} {γ : J → Γ} (h : IsRel (levi x) z γ) (u : Γ) :
    IsRel (levi x) z fun j => u * γ j := by
  simpa [isRel_iff, Finset.mul_sum] using (isRel_iff.1 h).mul_left (x u)

structure Inv (x : ConeRepresentation n Γ R) (b : Γ → Γ → R) : Prop where
  symm : ∀ g h, b g h = b h g
  inv : ∀ {J J' : Type} [Fintype J] [Fintype J'] {z : J → R} {γ} {z' : J' → R} {γ'}, IsRel (levi x) z γ →
    IsRel (levi x) z' γ' → ∀ u, bil b z (fun j => γ j * u) z' γ' = bil b z γ z' fun j => u * γ' j

theorem inv_iff {b : Γ → Γ → R} : IsInvForm x b ↔ Inv x b := by
  constructor
  · refine fun h => ⟨h.symm, fun {J J'} _ _ z γ z' γ' hz hz' u => ?_⟩
    have key : ∀ {J : Type} [Fintype J] (z : J → R) (γ : J → Γ) (F : Γ → R),
        (∑ j, Finsupp.single (γ j) (z j)).sum (fun g c => c * F g) = ∑ j, z j * F (γ j) := fun z γ F => by
      refine (Finsupp.linearCombination_apply R (v := F) _).symm.trans ?_
      simp
    have := h.inv (∑ j, .single (γ j) (z j)) (∑ j, .single (γ' j) (z' j))
      (fun a => (key _ _ _).trans (hz a)) (fun a => (key _ _ _).trans (hz' a)) u
    simp only [mul_assoc, ← Finsupp.mul_sum, key] at this
    simpa only [bil_eq, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using this
  · refine fun h => ⟨h.symm, fun z z' hz hz' u => ?_⟩
    have key : ∀ (z : Γ →₀ R) (F : Γ → R → R), z.sum F = ∑ j : z.support, F j (z j) := fun z F =>
      (Finset.sum_coe_sort _ _).symm
    simp only [key] at hz hz' ⊢
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    exact h.inv (z := fun j : z.support => z j) (γ := Subtype.val) (z' := fun j : z'.support => z' j)
      (γ' := Subtype.val) hz hz' u

theorem bil_cross (z : J → R) (γ) (z' : J' → R) (γ') : bil (fun g h => (x g).cross (x h)) z γ z' γ' =
    (∑ j, z j • x (γ j)).cross (∑ j, z' j • x (γ' j)) := by
  rw [← crossL_apply, LinearMap.map_sum₂, bil_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul₂, map_sum]
  simp only [map_smul, crossL_apply, smul_eq_mul]

theorem inv_cross (x : ConeRepresentation n Γ R) : Inv x fun g h => (x g).cross (x h) where
  symm _ _ := cross_comm _ _
  inv hz hz' u := by
    simpa [bil_cross, Finset.sum_mul, Finset.mul_sum] using (isRel_iff.1 hz).cross_mul (isRel_iff.1 hz') (x u)

theorem inv_trace (x : ConeRepresentation n Γ R) {e : Γ → R} (he : IsTrace e) : Inv x fun g h => e (g * h) :=
  ⟨he, fun _ _ u => by simp only [bil, mul_assoc]⟩

theorem Inv.comb {b b' : Γ → Γ → R} (h : Inv x b) (h' : Inv x b') (s t : R) :
    Inv x fun g h => s * b g h - t * b' g h :=
  ⟨fun g k => by rw [h.symm, h'.symm], fun hz hz' u => by rw [bil_comb, bil_comb, h.inv hz hz', h'.inv hz hz']⟩

theorem exists_levi_frame {K : Type} [Field K] (x : ConeRepresentation n Γ K) {f : Full n → Γ} (hf : frameDet (full x) f ≠ 0) :
    ∃ σ : Levi n → Full n, frameDet (levi x) (f ∘ σ) ≠ 0 := by
  have hs : Submodule.span K (Set.range fun a => levi x (f a)) = ⊤ := by
    refine eq_top_iff.2 fun v _ => (Submodule.mem_span_range_iff_exists_fun K).2 ?_
    obtain ⟨z, hz⟩ := Matrix.vecMul_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hf.isUnit)
      fun a => if h : Same a.1 a.2 then v ⟨a, h⟩ else 0
    refine ⟨z, funext fun a => ?_⟩
    simpa [Matrix.vecMul, dotProduct, a.2, levi, full] using congrFun hz a.1
  obtain ⟨κ, a, -, h1, h2⟩ := exists_linearIndependent' K fun a => levi x (f a)
  let B := Module.Basis.mk h2 (h1.trans hs).ge
  let e := (Pi.basisFun K (Levi n)).indexEquiv B
  refine ⟨a ∘ e, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 ?_)).ne_zero⟩
  exact h2.comp e e.injective

theorem map_frameDet (φ : R →+* S) (c : Γ → ι → R) (f) : φ (frameDet c f) = frameDet (fun g a => φ (c g a)) f :=
  φ.map_det _

def consts (ξ : Derivation ℤ R R) : Subring R where
  carrier := {a | ξ a = 0}
  mul_mem' := by intro a b ha hb; simp_all
  add_mem' := by intro a b ha hb; simp_all
  neg_mem' := by simp
  one_mem' := by simp
  zero_mem' := by simp

theorem det_mem (T : Subring R) (M : Matrix ι ι R) (h : ∀ i j, M i j ∈ T) : M.det ∈ T := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)

theorem rel_mem (T : Subring R) {c : Γ → ι → R} {g : Option ι → Γ} (h : ∀ j a, c (g j) a ∈ T) (i) :
    rel c g i ∈ T := det_mem _ _ fun j a => by
  cases a
  · simp only [Matrix.of_apply, Option.elim]; split_ifs <;> simp
  · exact h _ _

theorem d_onRel (ξ : Derivation ℤ R R) {c : Γ → ι → R} {g h : Option ι → Γ} (hg : ∀ j a, ξ (c (g j) a) = 0)
    (hh : ∀ j a, ξ (c (h j) a) = 0) (b) : ξ (onRel c b g h) = onRel c (fun g h => ξ (b g h)) g h := by
  have h1 : ∀ i, ξ (rel c g i) = 0 := rel_mem (consts ξ) hg
  have h2 : ∀ i, ξ (rel c h i) = 0 := rel_mem (consts ξ) hh
  simp only [onRel, map_sum, Derivation.leibniz, h1, h2, smul_eq_mul, mul_zero, add_zero]

def der (ξ : Derivation ℤ R R) (y : Cone n (0 : R)) : Cone n (0 : R) := ⟨y.m.map ξ⟩

@[simp] theorem der_m (ξ : Derivation ℤ R R) (y : Cone n (0 : R)) (i k) : (der ξ y).m i k = ξ (y.m i k) := rfl

theorem der_eq_iff {ξ : Derivation ℤ R R} {y y' : Cone n (0 : R)} : der ξ y = y' ↔ ∀ i k, ξ (y.m i k) = y'.m i k :=
  ⟨fun h _ _ => h ▸ rfl, fun h => by ext; apply h⟩

@[simp] theorem der_one (ξ : Derivation ℤ R R) : der ξ (1 : Cone n (0 : R)) = 0 := by
  ext i k; by_cases h : i = k <;> simp [Matrix.one_apply, h]

theorem der_mul (ξ : Derivation ℤ R R) (y y' : Cone n (0 : R)) : der ξ (y * y') = der ξ y * y' + y * der ξ y' := by
  ext i k
  simp only [der_m, Cone.add_m, Matrix.add_apply, Cone.mul_m, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold coneStructureConst; split_ifs <;> simp; ring

theorem d_cross (ξ : Derivation ℤ R R) (y y' : Cone n (0 : R)) :
    ξ (y.cross y') = (der ξ y).cross y' + y.cross (der ξ y') := by
  simp only [Cone.cross, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp; ring

def kill (x : ConeRepresentation n Γ R) (ξ : Derivation ℤ R R) : Submonoid Γ where
  carrier := {g | der ξ (x g) = 0}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb; simp_all [der_mul]

def along (x : ConeRepresentation n Γ R) (ξ : Derivation ℤ R R) : Submonoid Γ where
  carrier := {g | Off (fun _ => False) (der ξ (x g))}
  one_mem' i k _ := by rw [map_one, der_one]; rfl
  mul_mem' {a b} ha hb i k h := by
    rw [map_mul, der_mul, Cone.add_m, Matrix.add_apply, Off.mul_right (Q := fun _ => False) ha _ i k h,
      Off.mul_left (Q := fun _ => False) hb _ i k h, add_zero]

end ArtinAllFields.EisensteinLadder.Low
