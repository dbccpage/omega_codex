import Gln.Functoriality.SmallRank.NumberFields.RootsOfUnity.MannTheorem
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.LeadingTermUnits
section
open Equiv Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace TorusVietaDiscriminant
variable {n : ℕ}

theorem exists_t0 (α : Fin n → ℂˣ) (hα : ∀ i, ‖(α i : ℂ)‖ = 1) : ∃ t : T n, tc t = α := by
  have h : ∀ i, ∃ x : UnitAddCircle, Circle.toUnits (AddCircle.toCircle x) = α i := by
    intro i
    let c : Circle := ⟨(α i : ℂ), by simp [Submonoid.unitSphere, hα]⟩
    refine ⟨(AddCircle.homeomorphCircle one_ne_zero).symm c, ?_⟩
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]
    exact Units.ext (by rw [Circle.toUnits_apply]; rfl)
  choose t ht using h
  exact ⟨t, funext ht⟩

theorem tc_nsmul_eq_pow (t : T n) (j : ℕ) : tc (j • t) = tc t ^ j := by
  funext i
  simp [tc, AddCircle.toCircle_nsmul, map_pow]

theorem eval_pow_monomial (x : Fin n → ℂˣ) (j : ℕ) (w : W n) : evC (x ^ j) (laurentMonomial₃ w) = evC x (laurentMonomial₃ w) ^ j := by
  simp only [evalUnits_monomial, Pi.pow_apply]
  rw [← Units.val_pow_eq_pow_val, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

theorem torus_eval_nsmul_monomial (t : T n) (j : ℕ) (w : W n) : ev (j • t) (laurentMonomial₃ w) = ev t (laurentMonomial₃ w) ^ j := by
  rw [evalTorus_eq_evalUnits, evalTorus_eq_evalUnits, tc_nsmul_eq_pow, eval_pow_monomial]

theorem isOfFinOrder_torus_coord (t : T n) (h : IsOfFinAddOrder t) (i : Fin n) : IsOfFinOrder (tc t i) := by
  obtain ⟨m, hm, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, ?_⟩
  have h2 := congrFun (tc_nsmul_eq_pow t m) i
  rw [h0] at h2
  have h1 : tc (0 : T n) i = 1 := by simp [tc]
  rw [← Pi.pow_apply, ← h2, h1]

theorem nsmul_mem_generatedGroupCharacters {α : Fin n → ℂˣ} {t : T n} (h : t ∈ Ch α) (j : ℕ) : j • t ∈ Ch α := fun w hw => by
  rw [torus_eval_nsmul_monomial, h w hw, one_pow]

theorem eval_monomial_basisWeight_unit (u : Fin n → ℂˣ) (i : Fin n) : evC u (laurentMonomial₃ (er i)) = u i := by
  rw [evalUnits_monomial, Finset.prod_eq_single i]
  · simp [er]
  · intro b _ hb
    simp [er, Pi.single_apply, hb]
  · simp

theorem eval_monomial_root_eq_div (u : Fin n → ℂˣ) (i j : Fin n) : evC u (laurentMonomial₃ (er i - er j)) = ((u i / u j : ℂˣ) : ℂ) := by
  have h := congrArg (evC u) (laurentMonomial_neg_mul (er j))
  rw [map_mul, map_one, eval_monomial_basisWeight_unit] at h
  rw [sub_eq_add_neg, laurentMonomial_add, map_mul, eval_monomial_basisWeight_unit, Units.val_div_eq_div_val, div_eq_mul_inv]
  congr 1
  exact eq_inv_of_mul_eq_one_left h

theorem eval_monomial_nsmul_root_eq_div_pow (u : Fin n → ℂˣ) (m : ℕ) (i j : Fin n) :
    evC u (laurentMonomial₃ (m • (er i - er j))) = (((u i / u j) ^ m : ℂˣ) : ℂ) := by
  rw [LaurentMonomialExponents.laurent_monomial_nsmul, map_pow, eval_monomial_root_eq_div, Units.val_pow_eq_pow_val]

theorem eval_first_esymm_eq_sum (u : Fin n → ℂˣ) : evC u (e1 n) = ∑ i, (u i : ℂ) := by
  simp [e1, map_sum, eval_monomial_basisWeight_unit]

theorem eval_esymm_eq_multiset_esymm (u : Fin n → ℂˣ) (r : ℕ) :
    evC u (es n r) = (Finset.univ.val.map fun i => (u i : ℂ)).esymm r := by
  rw [Finset.esymm_map_val]
  simp only [es, map_sum, LaurentMonomialExponents.laurent_monomial_sum, map_prod, eval_monomial_basisWeight_unit]

def PolynomialOfRoots (u : Fin n → ℂˣ) : ℂ[X] := ((Finset.univ.val.map fun i => (u i : ℂ)).map fun a => X - C a).prod

theorem PV_eq_sum_esymm (u : Fin n → ℂˣ) :
    PolynomialOfRoots u = ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (C (evC u (es n j)) * X ^ (n - j)) := by
  have h := Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map fun i => (u i : ℂ))
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at h
  rw [PolynomialOfRoots, h]
  exact Finset.sum_congr rfl fun j _ => by rw [eval_esymm_eq_multiset_esymm]

theorem exists_eq_of_eval_polynomialOfRoots_eq_zero (u : Fin n → ℂˣ) (η : ℂ) : (PolynomialOfRoots u).eval η = 0 → ∃ i, η = u i := by
  intro h
  rw [PolynomialOfRoots, Multiset.map_map, eval_multiset_prod, Multiset.prod_eq_zero_iff] at h
  simp only [Multiset.mem_map, Function.comp] at h
  obtain ⟨_, ⟨i, _, rfl⟩, h0⟩ := h
  rw [eval_sub, eval_X, eval_C] at h0
  exact ⟨i, sub_eq_zero.1 h0⟩

theorem perm_of_map {f g : Fin n → ℂ} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ s : Perm (Fin n), f = g ∘ s := by
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := by
    intro c
    have h1 := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at h1
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter_val, eq_comm] using h1
  let e : ∀ c, {a // f a = c} ≃ {b // g b = c} := fun c => Fintype.equivOfCardEq (hc c)
  exact ⟨Equiv.ofFiberEquiv e, funext fun a => (Equiv.ofFiberEquiv_map e a).symm⟩

theorem vieta_iff (z x : Fin n → ℂˣ) :
    (∀ r, r ≤ n → evC z (es n r) = evC x (es n r)) ↔ ∃ s : Perm (Fin n), z = x ∘ s := by
  constructor
  · intro h
    have h1 : PolynomialOfRoots z = PolynomialOfRoots x := by
      rw [PV_eq_sum_esymm, PV_eq_sum_esymm]
      exact Finset.sum_congr rfl fun j hj => by
        rw [h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
    have h2 := congrArg Polynomial.roots h1
    rw [PolynomialOfRoots, PolynomialOfRoots, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at h2
    obtain ⟨s, hs⟩ := perm_of_map h2
    exact ⟨s, funext fun i => Units.ext (congrFun hs i)⟩
  · rintro ⟨s, rfl⟩ r _
    rw [eval_esymm_eq_multiset_esymm, eval_esymm_eq_multiset_esymm]
    congr 1
    have h := Multiset.map_univ_val_equiv s
    conv_rhs => rw [← h, Multiset.map_map]
    rfl

def PowerDiscriminant (n : ℕ) : IntLaurentPolynomialRing n :=
  ∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (laurentMonomial₃ (M0 n • er p.1) - laurentMonomial₃ (M0 n • er p.2))

theorem act_zz' (s : Perm (Fin n)) (w : W n) : act s (laurentMonomial₃ w) = laurentMonomial₃ (pw s w) := by
  simp [act, laurentMonomial₃, AddMonoidAlgebra.mapDomainRingHom]

theorem perm_basisWeight (s : Perm (Fin n)) (i : Fin n) : pw s (er i) = er (s i) := by
  funext j
  simp [pw, er, Pi.single_apply, Equiv.symm_apply_eq]

theorem symm_powerDiscriminant : Symm (PowerDiscriminant n) := by
  intro s
  rw [PowerDiscriminant, map_prod]
  refine Finset.prod_equiv (Equiv.prodCongr s s) ?_ ?_
  · rintro ⟨a, b⟩
    simp
  · rintro ⟨a, b⟩ _
    simp only [map_sub, act_zz', map_nsmul, perm_basisWeight, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]

theorem eval_powerDiscriminant_eq_zero_iff (u : Fin n → ℂˣ) : evC u (PowerDiscriminant n) = 0 ↔ ∃ i j, i ≠ j ∧ (u i / u j) ^ M0 n = 1 := by
  rw [PowerDiscriminant, map_prod, Finset.prod_eq_zero_iff]
  have key : ∀ i j : Fin n, evC u (laurentMonomial₃ (M0 n • er i) - laurentMonomial₃ (M0 n • er j)) = 0 ↔ (u i / u j) ^ M0 n = 1 := by
    intro i j
    rw [map_sub, LaurentMonomialExponents.laurent_monomial_nsmul, LaurentMonomialExponents.laurent_monomial_nsmul, map_pow, map_pow, eval_monomial_basisWeight_unit, eval_monomial_basisWeight_unit, sub_eq_zero, div_pow,
      div_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  constructor
  · rintro ⟨⟨i, j⟩, hp, h⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
    exact ⟨i, j, hp, (key i j).1 h⟩
  · rintro ⟨i, j, hij, h⟩
    exact ⟨(i, j), by simpa using hij, (key i j).2 h⟩

theorem mass_esymm_eq_choose (r : ℕ) : mass (es n r) = n.choose r := by
  have h : ∀ w : W n, massHom (laurentMonomial₃ w) = 1 := fun w => by simp [massHom, laurentMonomial₃]
  rw [mass_eq, es, map_sum]
  simp [h]

theorem hasNonnegCoeffs_esymm (r : ℕ) : HasNonnegCoeffs (es n r) := HasNonnegCoeffs.sum _ _ fun _ _ => HasNonnegCoeffs.monomial_hasNonnegCoeffs _

theorem sum_weights_pow_eq_evC_pow {f : IntLaurentPolynomialRing n} (h : HasNonnegCoeffs f) (α : Fin n → ℂˣ) (j : ℕ) :
    (((weightMultiset₂ f).map fun w => evC α (laurentMonomial₃ w)).map (· ^ j)).sum = evC (α ^ j) f := by
  conv_rhs => rw [eq_sum_monomial_weights h]
  rw [map_multiset_sum, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun w _ => ?_
  simp [eval_pow_monomial]

theorem exists_lift {A C : Type*} (f : A → C) (s : Multiset C) (h : ∀ y ∈ s, ∃ w, y = f w) :
    ∃ S : Multiset A, S.map f = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons a s ih =>
    obtain ⟨S, hS⟩ := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    obtain ⟨w, hw⟩ := h a (Multiset.mem_cons_self a s)
    exact ⟨w ::ₘ S, by simp [hS, hw]⟩

end TorusVietaDiscriminant
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace TorusVietaDiscriminant
variable {n : ℕ} {R B : Type} [CommRing R]

def gt (α : Fin n → ℂˣ) (t : T n) (y : ℂ) : ℂ :=
  if h : ∃ w, y = evC α (laurentMonomial₃ w) then ev t (laurentMonomial₃ h.choose) else 0

theorem eval_monomial_ne_zero_on_units (α : Fin n → ℂˣ) (w : W n) : evC α (laurentMonomial₃ w) ≠ 0 := by
  rw [evalUnits_monomial]
  exact Units.ne_zero _

theorem gt_eq {α : Fin n → ℂˣ} {t : T n} (ht : t ∈ Ch α) (w : W n) :
    gt α t (evC α (laurentMonomial₃ w)) = ev t (laurentMonomial₃ w) := by
  have h : ∃ w', evC α (laurentMonomial₃ w) = evC α (laurentMonomial₃ w') := ⟨w, rfl⟩
  rw [gt, dif_pos h]
  have h1 := h.choose_spec
  generalize h.choose = v at h1 ⊢
  have hz : laurentMonomial₃ v = laurentMonomial₃ (v - w) * laurentMonomial₃ w := by rw [← laurentMonomial_add, sub_add_cancel]
  have h2 : evC α (laurentMonomial₃ (v - w)) = 1 := by
    rw [hz, map_mul] at h1
    exact mul_right_cancel₀ (eval_monomial_ne_zero_on_units α w) (by rw [one_mul]; exact h1.symm)
  rw [hz, map_mul, ht _ h2, one_mul]

theorem gt_nsmul {α : Fin n → ℂˣ} {t : T n} (h0 : tc t = α) (j : ℕ) (w : W n) :
    gt α (j • t) (evC α (laurentMonomial₃ w)) = evC α (laurentMonomial₃ w) ^ j := by
  have ht : t ∈ Ch α := fun w hw => by rw [evalTorus_eq_evalUnits, h0, hw]
  rw [gt_eq (nsmul_mem_generatedGroupCharacters ht j), torus_eval_nsmul_monomial, evalTorus_eq_evalUnits, h0]

def BasisAdditiveFunctional (D : Dat R B) (ψ : B → Multiset ℂ) (g : ℂ → ℂ) : R →ₗ[ℤ] ℂ :=
  D.b.constr ℤ fun ρ => ((ψ ρ).map g).sum

theorem Lg_basis_eq_sum_map (D : Dat R B) (ψ : B → Multiset ℂ) (g : ℂ → ℂ) (ρ : B) :
    BasisAdditiveFunctional D ψ g (D.b ρ) = ((ψ ρ).map g).sum := D.b.constr_basis ℤ _ ρ

theorem Lg_basis_mul_basis (D : Dat R B) (ψ : B → Multiset ℂ) (g : ℂ → ℂ) (G : Set ℂ)
    (hG : ∀ ρ, ∀ y ∈ ψ ρ, y ∈ G) (hg : ∀ x ∈ G, ∀ y ∈ G, g (x * y) = g x * g y)
    (hmul : ∀ a c, ((ψ a).bind fun y => (ψ c).map (y * ·)) =
      (D.b.repr (D.b a * D.b c)).sum fun e m => m.toNat • ψ e) (a c : B) :
    BasisAdditiveFunctional D ψ g (D.b a * D.b c) = BasisAdditiveFunctional D ψ g (D.b a) * BasisAdditiveFunctional D ψ g (D.b c) := by
  let Φ : Multiset ℂ →+ ℂ := (Multiset.sumAddMonoidHom).comp (Multiset.mapAddMonoidHom g)
  have hΦ : ∀ s, Φ s = (s.map g).sum := fun s => rfl
  have h1 : Φ ((ψ a).bind fun y => (ψ c).map (y * ·)) = ((ψ a).map g).sum * ((ψ c).map g).sum := by
    rw [hΦ, Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_right]
    congr 1
    refine Multiset.map_congr rfl fun y hy => ?_
    rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
    congr 1
    exact Multiset.map_congr rfl fun y' hy' => hg _ (hG a y hy) _ (hG c y' hy')
  rw [Lg_basis_eq_sum_map, Lg_basis_eq_sum_map, ← h1, hmul, Finsupp.sum, map_sum, BasisAdditiveFunctional, Module.Basis.constr_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_nsmul, hΦ, ← natCast_zsmul, Int.toNat_of_nonneg (D.pos a c e)]

theorem map_mul_of_map_basis_mul (D : Dat R B) (ψ : B → Multiset ℂ) (g : ℂ → ℂ)
    (h : ∀ a c, BasisAdditiveFunctional D ψ g (D.b a * D.b c) = BasisAdditiveFunctional D ψ g (D.b a) * BasisAdditiveFunctional D ψ g (D.b c)) (x y : R) :
    BasisAdditiveFunctional D ψ g (x * y) = BasisAdditiveFunctional D ψ g x * BasisAdditiveFunctional D ψ g y := by
  have h1 : ∀ a y, BasisAdditiveFunctional D ψ g (D.b a * y) = BasisAdditiveFunctional D ψ g (D.b a) * BasisAdditiveFunctional D ψ g y := by
    intro a y
    have h2 : BasisAdditiveFunctional D ψ g ∘ₗ LinearMap.mulLeft ℤ (D.b a) =
        LinearMap.mulLeft ℤ (BasisAdditiveFunctional D ψ g (D.b a)) ∘ₗ BasisAdditiveFunctional D ψ g :=
      D.b.ext fun c => by simpa using h a c
    exact LinearMap.congr_fun h2 y
  have h2 : BasisAdditiveFunctional D ψ g ∘ₗ LinearMap.mulRight ℤ y = LinearMap.mulRight ℤ (BasisAdditiveFunctional D ψ g y) ∘ₗ BasisAdditiveFunctional D ψ g :=
    D.b.ext fun a => by simpa using h1 a y
  exact LinearMap.congr_fun h2 x

theorem exists_ring (D : Dat R B) (ψ : B → Multiset ℂ) (g : ℂ → ℂ) (G : Set ℂ) (hone : g 1 = 1)
    (ho : ψ D.o = {1}) (hG : ∀ ρ, ∀ y ∈ ψ ρ, y ∈ G) (hg : ∀ x ∈ G, ∀ y ∈ G, g (x * y) = g x * g y)
    (hmul : ∀ a c, ((ψ a).bind fun y => (ψ c).map (y * ·)) =
      (D.b.repr (D.b a * D.b c)).sum fun e m => m.toNat • ψ e) :
    ∃ χ : R →+* ℂ, ∀ x, χ x = BasisAdditiveFunctional D ψ g x :=
  ⟨{ toFun := BasisAdditiveFunctional D ψ g
     map_one' := by rw [← D.bo, Lg_basis_eq_sum_map, ho]; simp [hone]
     map_mul' := map_mul_of_map_basis_mul D ψ g (Lg_basis_mul_basis D ψ g G hG hg hmul)
     map_zero' := map_zero _
     map_add' := map_add _ }, fun _ => rfl⟩

theorem exists_Psi (D : Dat R B) (k : R →+* IntLaurentPolynomialRing n) (α : Fin n → ℂˣ) (ψ : B → Multiset ℂ)
    (hG : ∀ ρ, ∀ y ∈ ψ ρ, ∃ w, y = evC α (laurentMonomial₃ w)) (hc : ∀ ρ, ((ψ ρ).card : ℤ) = mass (k (D.b ρ)))
    (ho : ψ D.o = {1})
    (hmul : ∀ a c, ((ψ a).bind fun y => (ψ c).map (y * ·)) =
      (D.b.repr (D.b a * D.b c)).sum fun e m => m.toNat • ψ e) :
    ∃ Ψ : R → IntLaurentPolynomialRing n,
      (∀ t ∈ Ch α, ∃ χ : R →+* ℂ, (∀ y, χ y = ev t (Ψ y)) ∧ ∀ ρ, ‖χ (D.b ρ)‖ ≤ mass (k (D.b ρ))) ∧
      ∀ t ∈ Ch α, ∀ ρ, ev t (Ψ (D.b ρ)) = ((ψ ρ).map (gt α t)).sum := by
  choose Wl hW using fun ρ => exists_lift (fun w => evC α (laurentMonomial₃ w)) (ψ ρ) (hG ρ)
  let Ψ : R →ₗ[ℤ] IntLaurentPolynomialRing n := D.b.constr ℤ fun ρ => ms (Wl ρ)
  have hΨ : ∀ ρ, Ψ (D.b ρ) = ms (Wl ρ) := fun ρ => D.b.constr_basis ℤ _ ρ
  have hb : ∀ t ∈ Ch α, ∀ ρ, ev t (Ψ (D.b ρ)) = ((ψ ρ).map (gt α t)).sum := by
    intro t ht ρ
    rw [hΨ, ← hW ρ, Multiset.map_map, ms, map_multiset_sum, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun w _ => (gt_eq ht w).symm
  refine ⟨Ψ, fun t ht => ?_, hb⟩
  have hone : gt α t 1 = 1 := by
    have h := gt_eq ht 0
    have h0 : laurentMonomial₃ (0 : W n) = 1 := rfl
    rwa [h0, map_one, map_one] at h
  have hgm : ∀ x ∈ {y | ∃ w, y = evC α (laurentMonomial₃ w)}, ∀ y ∈ {y | ∃ w, y = evC α (laurentMonomial₃ w)},
      gt α t (x * y) = gt α t x * gt α t y := by
    rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩
    rw [← map_mul, ← laurentMonomial_add, gt_eq ht, gt_eq ht, gt_eq ht, laurentMonomial_add, map_mul]
  obtain ⟨χ, hχ⟩ := exists_ring D ψ (gt α t) {y | ∃ w, y = evC α (laurentMonomial₃ w)} hone ho hG hgm hmul
  refine ⟨χ, fun y => ?_, fun ρ => ?_⟩
  · rw [hχ]
    have h : BasisAdditiveFunctional D ψ (gt α t) = ((ev t).toAddMonoidHom.toIntLinearMap) ∘ₗ Ψ :=
      D.b.ext fun ρ => by simp [Lg_basis_eq_sum_map, hb t ht ρ]
    exact LinearMap.congr_fun h y
  · rw [hχ, Lg_basis_eq_sum_map, ← hb t ht ρ, hΨ, ← hc, ← hW ρ, Multiset.card_map]
    simpa using norm_evalTorus_monomialSum_le t (Wl ρ)

end TorusVietaDiscriminant
end SchurFunctorLifts
end
end
section
open Equiv Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace TorusVietaDiscriminant
variable {n : ℕ} {R : Type} [CommRing R]

def IsUnitaryPoint (Ψ : R → IntLaurentPolynomialRing n) (k : R →+* IntLaurentPolynomialRing n) (t : T n) (z : Fin n → ℂˣ) : Prop :=
  (∀ i, ‖(z i : ℂ)‖ = 1) ∧ ∀ y, ev t (Ψ y) = evC z (k y)

def Good (Ψ : R → IntLaurentPolynomialRing n) (E : ℕ → R) (t : T n) : Prop :=
  ∀ r, r ≤ n → ev t (Ψ (E r)) = ev t (es n r)

structure Hy (Ψ : R → IntLaurentPolynomialRing n) (k : R →+* IntLaurentPolynomialRing n) (E : ℕ → R) (α : Fin n → ℂˣ) (p : R) : Prop where
  hz : ∀ t ∈ Ch α, ∃ z, IsUnitaryPoint Ψ k t z
  hE : ∀ r, r ≤ n → k (E r) = es n r
  hp : k p = e1 n
  hp' : ∀ t ∈ Ch α, ev t (Ψ p) = ev t (e1 n)

variable {Ψ : R → IntLaurentPolynomialRing n} {k : R →+* IntLaurentPolynomialRing n} {E : ℕ → R} {α : Fin n → ℂˣ} {p : R}

theorem isOfFinOrder_complex_unit_iff (u : ℂˣ) : IsOfFinOrder (u : ℂ) ↔ IsOfFinOrder u := by
  rw [isOfFinOrder_iff_pow_eq_one, isOfFinOrder_iff_pow_eq_one]
  refine exists_congr fun m => and_congr_right fun _ => ?_
  rw [Units.ext_iff]
  simp

theorem M0_ne : M0 n ≠ 0 := by
  have := primorial_pos (2 * n)
  rw [M0]
  omega

theorem good_iff (hE : ∀ r, r ≤ n → k (E r) = es n r) {t : T n} {z : Fin n → ℂˣ}
    (hz : IsUnitaryPoint Ψ k t z) : Good Ψ E t ↔ ∃ s : Perm (Fin n), z = tc t ∘ s := by
  rw [← vieta_iff]
  refine forall₂_congr fun r hr => ?_
  rw [hz.2, hE r hr, evalTorus_eq_evalUnits]

theorem isClosed_good (Ψ : R → IntLaurentPolynomialRing n) (E : ℕ → R) : IsClosed {t : T n | Good Ψ E t} := by
  simp only [Good, Set.ofPred_forall]
  exact isClosed_iInter fun r => isClosed_iInter fun _ =>
    isClosed_eq (continuous_ev _) (continuous_ev _)

def kroneckerPolynomialCoeff (Ψ : R → IntLaurentPolynomialRing n) (E : ℕ → R) (j : ℕ) : IntLaurentPolynomialRing n := if j = 0 then 1 else Ψ (E j)

def PP (Ψ : R → IntLaurentPolynomialRing n) (E : ℕ → R) : (IntLaurentPolynomialRing n)[X] :=
  ∑ j ∈ Finset.range (n + 1), C ((-1) ^ j * kroneckerPolynomialCoeff Ψ E j) * X ^ (n - j)

theorem monic_kroneckerPolynomial : (PP Ψ E).Monic := by
  rw [PP, Finset.sum_range_succ', add_comm]
  have h0 : C ((-1) ^ 0 * kroneckerPolynomialCoeff Ψ E 0) * X ^ (n - 0) = (X ^ n : (IntLaurentPolynomialRing n)[X]) := by simp [kroneckerPolynomialCoeff]
  rw [h0]
  apply monic_X_pow_add
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  have := Finset.mem_range.1 hj
  rw [coeff_C_mul_X_pow, if_neg (by omega)]

theorem laurent_esymm_zero : es n 0 = 1 := by
  simp [es]

theorem eval_kroneckerPolynomial_eq_eval_polynomialOfRoots (hE : ∀ r, r ≤ n → k (E r) = es n r) {t : T n} {z : Fin n → ℂˣ}
    (hz : IsUnitaryPoint Ψ k t z) (η : ℂ) : (PP Ψ E).eval₂ (ev t) η = (PolynomialOfRoots z).eval η := by
  rw [PV_eq_sum_esymm, PP, eval₂_finsetSum, eval_finsetSum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have ha : ev t (kroneckerPolynomialCoeff Ψ E j) = evC z (es n j) := by
    by_cases h : j = 0
    · subst h
      simp [kroneckerPolynomialCoeff, laurent_esymm_zero]
    · simp only [kroneckerPolynomialCoeff, if_neg h]
      rw [hz.2, hE j hj']
  rw [eval₂_mul, eval₂_C, eval₂_X_pow]
  simp [ha, mul_assoc]

theorem eval_polynomialOfRoots_self (u : Fin n → ℂˣ) (i : Fin n) : (PolynomialOfRoots u).eval (u i : ℂ) = 0 := by
  rw [PolynomialOfRoots, Multiset.map_map, eval_multiset_prod]
  exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨X - C (u i : ℂ),
    Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩, by simp⟩)

theorem tors (KR : KroneckerTorsionPoints) (H : Hy Ψ k E α p) {t : T n} (ht : t ∈ Ch α) (ht' : IsOfFinAddOrder t)
    {z : Fin n → ℂˣ} (h : IsUnitaryPoint Ψ k t z) (i : Fin n) : IsOfFinOrder (z i) := by
  have hn : ∀ t ∈ Ch α, ∀ η : ℂ, (PP Ψ E).eval₂ (ev t) η = 0 → ‖η‖ ≤ 1 := by
    intro t ht η h0
    obtain ⟨z, hz'⟩ := H.hz t ht
    rw [eval_kroneckerPolynomial_eq_eval_polynomialOfRoots H.hE hz'] at h0
    obtain ⟨i, rfl⟩ := exists_eq_of_eval_polynomialOfRoots_eq_zero z η h0
    exact (hz'.1 i).le
  have h1 := KR n (PP Ψ E) (Ch α) monic_kroneckerPolynomial (fun t ht j => nsmul_mem_generatedGroupCharacters ht j) hn t ht ht' (z i)
    (Units.ne_zero _) (by rw [eval_kroneckerPolynomial_eq_eval_polynomialOfRoots H.hE h, eval_polynomialOfRoots_self])
  exact (isOfFinOrder_complex_unit_iff _).1 h1

theorem sum_eq (H : Hy Ψ k E α p) {t : T n} (ht : t ∈ Ch α) {z : Fin n → ℂˣ} (h : IsUnitaryPoint Ψ k t z) :
    ∑ i, (z i : ℂ) = ∑ i, (tc t i : ℂ) := by
  have h1 : ∑ i, (z i : ℂ) = evC z (k p) := by rw [H.hp, eval_first_esymm_eq_sum]
  rw [h1, ← h.2, H.hp' t ht, evalTorus_eq_evalUnits, eval_first_esymm_eq_sum]

theorem mann_at_torus_point (MZ : MannTwoSumsRootsOfUnity) (KR : KroneckerTorsionPoints) (H : Hy Ψ k E α p) {t : T n} (ht : t ∈ Ch α)
    (ht' : IsOfFinAddOrder t) {z : Fin n → ℂˣ} (h : IsUnitaryPoint Ψ k t z) :
    ((∃ s : Perm (Fin n), z = tc t ∘ s) ∨ ((∃ i j, i ≠ j ∧ (tc t i / tc t j) ^ M0 n = 1) ∧
      ∃ i j, i ≠ j ∧ (z i / z j) ^ M0 n = 1)) ∧
    ((∀ i j, (tc t i / tc t j) ^ M0 n = 1 → tc t i = tc t j) → ∃ s : Perm (Fin n), z = tc t ∘ s) :=
  MZ n z (tc t) (tors KR H ht ht' h) (isOfFinOrder_torus_coord t ht') (sum_eq H ht h)

theorem key (MZ : MannTwoSumsRootsOfUnity) (KR : KroneckerTorsionPoints) (DTh : TorsionCharactersDense) (H : Hy Ψ k E α p) (hα : ∀ i, ‖(α i : ℂ)‖ = 1)
    {y : R} (hy : k y = PowerDiscriminant n) {t : T n} (ht : t ∈ Ch α) (hg : ¬ Good Ψ E t) :
    ev t (PowerDiscriminant n) = 0 ∧ ev t (Ψ y) = 0 := by
  have hU : IsOpen {t : T n | Good Ψ E t}ᶜ := (isClosed_good Ψ E).isOpen_compl
  have hcl := DTh n α hα ∅ (by simp) ht
  have h1 := hU.inter_closure ⟨hg, hcl⟩
  have hF : IsClosed {t : T n | ev t (PowerDiscriminant n) = 0 ∧ ev t (Ψ y) = 0} :=
    (isClosed_eq (continuous_ev _) continuous_const).inter
      (isClosed_eq (continuous_ev _) continuous_const)
  refine closure_minimal ?_ hF h1
  rintro t' ⟨hb, hc, hd, -⟩
  obtain ⟨z, hz⟩ := H.hz t' hc
  rcases (mann_at_torus_point MZ KR H hc hd hz).1 with h | ⟨⟨i, j, hij, h⟩, ⟨i', j', hij', h'⟩⟩
  · exact absurd ((good_iff H.hE hz).2 h) hb
  · refine ⟨?_, ?_⟩
    · rw [evalTorus_eq_evalUnits]
      exact (eval_powerDiscriminant_eq_zero_iff _).2 ⟨i, j, hij, h⟩
    · rw [hz.2, hy]
      exact (eval_powerDiscriminant_eq_zero_iff _).2 ⟨i', j', hij', h'⟩

theorem part2 (MZ : MannTwoSumsRootsOfUnity) (KR : KroneckerTorsionPoints) (DTh : TorsionCharactersDense) (H : Hy Ψ k E α p) (hα : ∀ i, ‖(α i : ℂ)‖ = 1)
    (hno : ∀ i j, α i ≠ α j → ¬ IsOfFinOrder (α i / α j)) {t : T n} (ht : t ∈ Ch α) :
    Good Ψ E t := by
  let S : Finset (W n) := ((Finset.univ : Finset (Fin n × Fin n)).filter
    fun q => α q.1 ≠ α q.2).image fun q => M0 n • (er q.1 - er q.2)
  have hS : ∀ w ∈ S, ¬ IsOfFinOrder (evC α (laurentMonomial₃ w)) := by
    intro w hw h
    obtain ⟨⟨i, j⟩, hq, rfl⟩ := Finset.mem_image.1 hw
    have hij : α i ≠ α j := (Finset.mem_filter.1 hq).2
    rw [eval_monomial_nsmul_root_eq_div_pow, isOfFinOrder_complex_unit_iff] at h
    exact hno i j hij (h.of_pow M0_ne)
  have hcl := DTh n α hα S hS ht
  refine closure_minimal ?_ (isClosed_good Ψ E) hcl
  rintro t' ⟨hc, hd, he⟩
  obtain ⟨z, hz⟩ := H.hz t' hc
  refine (good_iff H.hE hz).2 ((mann_at_torus_point MZ KR H hc hd hz).2 fun i j h => ?_)
  by_cases hij : α i = α j
  · have h1 : evC α (laurentMonomial₃ (er i - er j)) = 1 := by
      rw [eval_monomial_root_eq_div, hij]
      simp
    have h2 := hc _ h1
    rw [evalTorus_eq_evalUnits, eval_monomial_root_eq_div] at h2
    exact div_eq_one.1 (Units.ext (by simpa using h2))
  · exfalso
    refine he (M0 n • (er i - er j)) (Finset.mem_image.2 ⟨(i, j), by simp [hij], rfl⟩) ?_
    rw [evalTorus_eq_evalUnits, eval_monomial_nsmul_root_eq_div_pow, h]
    simp

end TorusVietaDiscriminant
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace TorusVietaDiscriminant
variable {n : ℕ} {R B : Type} [CommRing R]

theorem caseA (D : Dat R B) (k : R →+* IntLaurentPolynomialRing n) (Ψ : R → IntLaurentPolynomialRing n) (α : Fin n → ℂˣ) (ψ : B → Multiset ℂ)
    (t0 : T n) (ρE : ℕ → B) (PSh : PS) (hinj : Function.Injective k)
    (hNn : ∀ ρ, HasNonnegCoeffs (k (D.b ρ))) (ht0 : tc t0 = α)
    (hc : ∀ ρ, ((ψ ρ).card : ℤ) = mass (k (D.b ρ)))
    (hρE : ∀ r, r ≤ n → k (D.b (ρE r)) = es n r)
    (hext : ∀ χ χ' : R →+* ℂ, (∀ y r, r ≤ n → k y = es n r → χ y = χ' y) → χ = χ')
    (hχ : ∀ j : ℕ, ∃ χ : R →+* ℂ, ∀ y, χ y = ev (j • t0) (Ψ y))
    (hpow : ∀ (j : ℕ) ρ, ev (j • t0) (Ψ (D.b ρ)) = ((ψ ρ).map (· ^ j)).sum)
    (hA : ∀ j, 1 ≤ j → j ≤ n.choose (n / 2) → ∀ r, r ≤ n →
      ev (j • t0) (Ψ (D.b (ρE r))) = ev (j • t0) (es n r)) :
    ∀ ρ, ψ ρ = (weightMultiset₂ (k (D.b ρ))).map fun w => evC α (laurentMonomial₃ w) := by
  have hevj : ∀ (j : ℕ) f, ev (j • t0) f = evC (α ^ j) f := fun j f => by
    rw [evalTorus_eq_evalUnits, tc_nsmul_eq_pow, ht0]
  have hcardw : ∀ ρ, ((weightMultiset₂ (k (D.b ρ))).map fun w => evC α (laurentMonomial₃ w)).card = (ψ ρ).card := by
    intro ρ
    rw [Multiset.card_map]
    have h := card_weights_eq_mass (hNn ρ)
    rw [← hc ρ] at h
    exact_mod_cast h
  have hE : ∀ r, r ≤ n → ψ (ρE r) = (weightMultiset₂ (k (D.b (ρE r)))).map fun w => evC α (laurentMonomial₃ w) := by
    intro r hr
    refine PSh _ _ (hcardw _).symm fun j h1 h2 => ?_
    have hcr : (ψ (ρE r)).card ≤ n.choose (n / 2) := by
      have h3 := hc (ρE r)
      rw [hρE r hr, mass_esymm_eq_choose] at h3
      have h4 : (ψ (ρE r)).card = n.choose r := by exact_mod_cast h3
      rw [h4]
      exact Nat.choose_le_middle r n
    rw [← hpow, hA j h1 (h2.trans hcr) r hr, sum_weights_pow_eq_evC_pow (hNn _), hρE r hr, hevj]
  have hall : ∀ (j : ℕ) ρ, ev (j • t0) (Ψ (D.b ρ)) = evC (α ^ j) (k (D.b ρ)) := by
    intro j ρ
    obtain ⟨χ, hχ'⟩ := hχ j
    have h : χ = (evC (α ^ j)).comp k := hext _ _ fun y r hr hy => by
      have hy' : y = D.b (ρE r) := hinj (by rw [hy, hρE r hr])
      subst hy'
      rw [hχ', hpow, hE r hr, sum_weights_pow_eq_evC_pow (hNn _)]
      rfl
    rw [← hχ', h]
    rfl
  intro ρ
  refine PSh _ _ (hcardw _).symm fun j _ _ => ?_
  rw [← hpow, hall, sum_weights_pow_eq_evC_pow (hNn _)]

end TorusVietaDiscriminant
open TorusVietaDiscriminant in
theorem discriminant_point_of_mann_kronecker : MannTwoSumsRootsOfUnity → KroneckerTorsionPoints → TorsionCharactersDense → PS → SchurBasisProperties → BoundedCharacterIsUnitaryPoint → N9 := by
  intro MZ KR DTh PSh SF PT n R B _ D hn k lam π hS hπ α ψ hα hG hc ho hmul hψπ
  obtain ⟨-, hsurj, -, hes, -, -, hext, -⟩ := SF n R B D hn k lam hS
  have hNn : ∀ ρ, HasNonnegCoeffs (k (D.b ρ)) := fun ρ => (hS.2.1.1 ρ).1
  have hkπ : k (D.b π) = e1 n := by
    rw [← hπ]
    exact hS.2.1.2.1
  obtain ⟨Ψ, hχ, hb⟩ := exists_Psi D k α ψ hG hc ho hmul
  obtain ⟨t0, ht0⟩ := exists_t0 α hα
  have ht0C : t0 ∈ Ch α := fun w hw => by rw [evalTorus_eq_evalUnits, ht0, hw]
  have hpt : ∀ t ∈ Ch α, ∃ z, IsUnitaryPoint Ψ k t z := by
    intro t ht
    obtain ⟨χ, h1, h2⟩ := hχ t ht
    obtain ⟨z, hz, hz'⟩ := PT n R B D hn k lam hS χ h2
    exact ⟨z, hz, fun y => by rw [← h1, hz']⟩
  have hex : ∀ r, ∃ ρ, r ≤ n → k (D.b ρ) = es n r := fun r => by
    by_cases h : r ≤ n
    · obtain ⟨ρ, h1, -⟩ := hes r h
      exact ⟨ρ, fun _ => h1⟩
    · exact ⟨D.o, fun h' => absurd h' h⟩
  choose ρE hρE using hex
  have hp' : ∀ t ∈ Ch α, ev t (Ψ (D.b π)) = ev t (e1 n) := by
    intro t ht
    have h1 : ∀ i, gt α t (α i) = ev t (laurentMonomial₃ (er i)) := fun i => by rw [← gt_eq ht, eval_monomial_basisWeight_unit]
    rw [hb t ht, hψπ, Multiset.map_map]
    simp only [e1, map_sum]
    exact Finset.sum_congr rfl fun i _ => h1 i
  have H : Hy Ψ k (fun r => D.b (ρE r)) α (D.b π) := ⟨hpt, hρE, hkπ, hp'⟩
  obtain ⟨yD, hyD⟩ := hsurj (PowerDiscriminant n) symm_powerDiscriminant
  obtain ⟨z, hz⟩ := hpt t0 ht0C
  have hpow : ∀ (j : ℕ) ρ, ev (j • t0) (Ψ (D.b ρ)) = ((ψ ρ).map (· ^ j)).sum := by
    intro j ρ
    rw [hb _ (nsmul_mem_generatedGroupCharacters ht0C j)]
    congr 1
    refine Multiset.map_congr rfl fun y hy => ?_
    obtain ⟨w, rfl⟩ := hG ρ y hy
    exact gt_nsmul ht0 j w
  refine ⟨z, hz.1, fun ρ => ?_, ?_, ?_⟩
  · have h := hpow 1 ρ
    rw [one_smul, hz.2] at h
    simpa using h.symm
  · by_cases hg : Good Ψ (fun r => D.b (ρE r)) t0
    · left
      rw [← ht0]
      exact (good_iff H.hE hz).1 hg
    · right
      have h := (key MZ KR DTh H hα hyD ht0C hg).2
      rw [hz.2, hyD] at h
      exact (eval_powerDiscriminant_eq_zero_iff z).1 h
  · by_cases hA : ∀ j, 1 ≤ j → j ≤ n.choose (n / 2) → Good Ψ (fun r => D.b (ρE r)) (j • t0)
    · left
      exact caseA D k Ψ α ψ t0 ρE PSh hS.1 hNn ht0 hc hρE hext
        (fun j => let ⟨χ, h1, _⟩ := hχ _ (nsmul_mem_generatedGroupCharacters ht0C j); ⟨χ, h1⟩) hpow hA
    · right
      push_neg at hA
      obtain ⟨j, h1, h2, hj⟩ := hA
      have h := (key MZ KR DTh H hα hyD (nsmul_mem_generatedGroupCharacters ht0C j) hj).1
      rw [evalTorus_eq_evalUnits, eval_powerDiscriminant_eq_zero_iff] at h
      obtain ⟨i, i', hii, h⟩ := h
      rw [tc_nsmul_eq_pow, ht0] at h
      refine ⟨⟨i, i', hii, ?_⟩, ?_⟩
      · obtain ⟨c, hc'⟩ := Nat.dvd_factorial h1 h2
        have h3 : (α i / α i') ^ (j * M0 n) = 1 := by
          simp only [Pi.pow_apply] at h
          rw [← div_pow, ← pow_mul] at h
          exact h
        rw [MM, hc', show M0 n * (j * c) = (j * M0 n) * c by ring, pow_mul, h3, one_pow]
      · by_contra hno
        push_neg at hno
        exact hj (part2 MZ KR DTh H hα (fun a b hab => hno a b hab) (nsmul_mem_generatedGroupCharacters ht0C j))

theorem discriminantPointReduction_holds : DiscriminantPointReduction := discriminant_point_of_mann_kronecker
end SchurFunctorLifts
end
end
