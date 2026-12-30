import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.SelmerModules
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Specialisation
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.BundleSplitting
open Function Charts Matrix R.Divides
set_option linter.unusedSectionVars false
variable {ι G A k : Type} [Fintype ι] [DecidableEq ι] [Group G] [Fintype G] [DecidableEq G] [CommRing A] [Field k]

theorem exists_complementaryMinor {X : Matrix ι (ι ⊕ ι) A} {P : Matrix (ι ⊕ ι) ι A} (h : X * P = 0) {a} (u : IsUnit (pluckerVector₂ P a)) : ∃ c, ∀ b, complementaryMinor X b = c * pluckerVector₂ P b := by
  obtain ⟨I, e⟩ := ((P.submatrix a id).isUnit_iff_isUnit_det.2 u).exists_right_inv
  let E (a : ι → ι ⊕ ι) := (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) A).submatrix a id
  have hE (a) : E a * P = P.submatrix a id := one_submatrix_mul a (.refl _) P
  refine ⟨complementaryMinor X a * I.det, fun b => ?_⟩
  have : fromRows (E b) X = fromRows (E a) X * (1 + P * I * (E b - E a)) := by rw [fromRows_mul]; simp [Matrix.mul_add, ← Matrix.mul_assoc, h, hE, e]
  refine (congrArg det this).trans ?_
  rw [det_mul, det_one_add_mul_comm, ← Matrix.mul_assoc, Matrix.sub_mul, hE, hE, sub_mul, e, add_sub_cancel, det_mul, mul_assoc, mul_comm I.det]; rfl

def blk (η : G →* A) (F : Matrix (ι × G ⊕ ι × G) (ι × G) A) : Matrix (ι ⊕ ι) (ι × G) A := .of fun k j => ∑ g, η g⁻¹ * F (two (·, g) k) j

theorem conv (η : G →* A) (m v : ι × G ⊕ ι × G → A) (h : ∀ x : G, ∑ k, m k * v (two (Prod.map id (x * ·)) k) = 0) :
    ∑ k : ι ⊕ ι, (∑ g, m (two (·, g) k) * η g) * ∑ g, η g⁻¹ * v (two (·, g) k) = 0 := by
  refine Eq.trans ?_ (Fintype.sum_eq_zero _ fun x => mul_eq_zero_of_right (η x⁻¹) (h x))
  simp only [Finset.sum_mul]; simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Eq.trans ?_ Finset.sum_comm
  refine Fintype.sum_equiv (.sumProdDistrib _ _ _) _ _ fun ⟨k, g⟩ => (Fintype.sum_equiv (.mulRight g) _ _ fun x => ?_).symm
  rw [mul_assoc, ← mul_assoc (η g), ← map_mul, mul_left_comm]
  cases k <;> simp [-map_mul]

variable (A) in
def sg (ω : G →* ℤˣ) : G →* A := (Int.castRingHom A).toMonoidHom.comp ((Units.coeHom ℤ).comp ω)

theorem exists_minor (h2 : (2 : k) ≠ 0) {ω : G →* ℤˣ} (su : Surjective ω) {c : G → G} (hc : Involutive c) (ωc : ∀ g, ω (c g) = ω g) {J : Finset (ι × G)}
    (hJ : ∀ q g h, ω g = ω h → ((q, g) ∈ J ↔ (q, h) ∈ J)) {F : Matrix (ι × G ⊕ ι × G) (ι × G) k} (one : ∀ i j, F (sel J i) j = if i = j then 1 else 0)
    (iso : ∀ i j (x : G), ∑ z, F (two (Prod.map id c) (Sum.swap z)) i * F (two (Prod.map id (x * ·)) z) j = 0) (b : Bool) :
    ∃ (a : ι → ι ⊕ ι) (x : ι → ι × G), pluckerVector₂ ((blk (sg k (cond b ω 1)) F).submatrix id x) a ≠ 0 := by
  have le (ω : G →* ℤˣ) (ωc : ∀ g, ω (c g) = ω g) : (blk (sg k ω) F).rank ≤ Fintype.card ι := by
    have := rank_add_rank_le_card_of_mul_eq_zero (A := ((blk (sg k ω) F).submatrix (Equiv.sumComm ι ι) (Equiv.refl _))ᵀ) (B := blk (sg k ω) F) (by
      ext i j
      refine (Finset.sum_congr rfl fun z _ => congrArg₂ (· * ·) ?_ rfl).trans (conv (sg k ω) _ (F · j) (iso i j))
      exact Fintype.sum_bijective c hc.bijective _ _ fun g => by cases z <;> simp [sg, ωc, hc g, mul_comm])
    rw [rank_transpose, rank_submatrix, Fintype.card_sum] at this; omega
  have ge : Fintype.card (ι × ℤˣ) ≤ (blk (sg k 1) F).rank + (blk (sg k ω) F).rank := by
    choose s hs using su
    rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols, ← Module.finrank_prod]
    refine LinearIndependent.fintype_card_le_finrank (b := fun z : ι × ℤˣ => (⟨_, Submodule.subset_span ⟨(z.1, s z.2), rfl⟩⟩, ⟨_, Submodule.subset_span ⟨(z.1, s z.2), rfl⟩⟩))
      (Fintype.linearIndependent_iff.2 fun t z ⟨q, e⟩ => ?_)
    obtain ⟨a, ha⟩ : ∃ a : ι ⊕ ι, ∀ g, ω g = e → two (·, g) a = sel J (q, g) := ⟨if (q, s e) ∈ J then .inr q else .inl q, fun g h => by
      simp only [sel, hJ q g _ (h.trans (hs e).symm)]; split_ifs <;> rfl⟩
    have sn (x : ℤˣ) : (1 + (e : ℤ) * (x : ℤ) : k) = if x = e then 2 else 0 := by
      rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or e with rfl | rfl <;> simp [one_add_one_eq_two]
    have key (y : ι × ℤˣ) : blk (sg k 1) F a (y.1, s y.2) + (e : ℤ) * blk (sg k ω) F a (y.1, s y.2) = if y = (q, e) then 2 else 0 := by
      trans ∑ g, (1 + (e : ℤ) * (ω g : ℤ) : k) * F (two (·, g) a) (y.1, s y.2)
      · simp [blk, sg, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      simp +contextual only [sn, ite_mul, ha, one]
      rw [Fintype.sum_eq_single (s y.2) fun g n => by simp [n], hs]; grind
    have := congr(($z).1.1 a + (e : ℤ) * ($z).2.1 a)
    simpa [Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mul_left_comm ((e : ℤ) : k), ← mul_add, key, h2] using this
  have rk : Fintype.card ι = (blk (sg k (cond b ω 1)) F).rank := by
    have := le ω ωc
    have := le 1 fun _ => rfl
    rw [Fintype.card_prod, Fintype.card_units_int] at ge
    cases b <;> simp only [cond] <;> omega
  generalize blk (sg k (cond b ω 1)) F = P at rk
  obtain ⟨a, h⟩ := exists_coords (LinearMap.range P.mulVecLin) rk
  have su := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := LinearMap.funLeft k k a ∘ₗ (LinearMap.range P.mulVecLin).subtype)
    (rk.symm.trans (Module.finrank_pi k).symm)).1 ((injective_iff_map_eq_zero _).2 fun v z => Subtype.ext (h v v.2 z))
  choose t ht using fun j => su.comp P.mulVecLin.surjective_rangeRestrict ((1 : Matrix ι ι k) · j)
  by_contra! n
  refine one_ne_zero (Eq.trans ?_ ((TorusRestriction.pluck_sum t (fun x k => P k x) a).trans (Fintype.sum_eq_zero _ fun x => mul_eq_zero_of_right _ (n a x))))
  exact (det_one (n := ι)).symm.trans (congrArg det (Matrix.ext fun i j => (congrFun (ht j) i).symm.trans (dotProduct_comm _ _)))

end ArtinSoluble.L.LagrangianBundles.BundleSplitting
