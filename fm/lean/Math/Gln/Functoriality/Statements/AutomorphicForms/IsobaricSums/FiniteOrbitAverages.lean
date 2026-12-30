import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.HeckeSumIntegral
section
open Finset
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.HeckeOrbitAverages
section act
variable {U A B : Type} [Group U] [MulAction U A] [MulAction U B]

theorem avg_map (X : Finset A) (Y : Finset B) (x0 : A) (y0 : B) (hX : ∀ x, x ∈ X ↔ ∃ u : U, u • x0 = x)
    (hY : ∀ y, y ∈ Y ↔ ∃ u : U, u • y0 = y) (f : A → B) (hf : ∀ (u : U) x, f (u • x) = u • f x) (h0 : f x0 = y0)
    (F : B → ℂ) : (∑ x ∈ X, F (f x)) / X.card = (∑ y ∈ Y, F y) / Y.card := by
  have mp : ∀ x ∈ X, f x ∈ Y := fun x hx => by
    obtain ⟨u, rfl⟩ := (hX x).1 hx
    exact (hY _).2 ⟨u, by rw [hf, h0]⟩
  have st : ∀ (u : U), ∀ x ∈ X, u • x ∈ X := fun u x hx => by
    obtain ⟨w, rfl⟩ := (hX x).1 hx
    exact (hX _).2 ⟨u * w, mul_smul _ _ _⟩
  have c : ∀ y ∈ Y, (X.filter fun x => f x = y).card = (X.filter fun x => f x = y0).card := fun y hy => by
    obtain ⟨u, rfl⟩ := (hY y).1 hy
    refine card_bij' (fun x _ => u⁻¹ • x) (fun x _ => u • x) (fun x hx => ?_) (fun x hx => ?_) (by simp) (by simp)
    · rw [mem_filter] at hx ⊢; exact ⟨st _ _ hx.1, by rw [hf, hx.2, inv_smul_smul]⟩
    · rw [mem_filter] at hx ⊢; exact ⟨st _ _ hx.1, by rw [hf, hx.2]⟩
  have e : ∀ F : B → ℂ, ∑ x ∈ X, F (f x) = ((X.filter fun x => f x = y0).card : ℂ) * ∑ y ∈ Y, F y := fun F => by
    rw [← sum_fiberwise_of_maps_to mp, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [sum_congr rfl (g := fun _ => F y) fun x hx => by rw [(mem_filter.1 hx).2], sum_const, c y hy, nsmul_eq_mul]
  have e1 := e fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at e1
  have p : ((X.filter fun x => f x = y0).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨x0, mem_filter.2 ⟨(hX _).2 ⟨1, one_smul _ _⟩, h0⟩⟩)
  rw [e, e1, mul_div_mul_left _ _ p]

theorem avg_two (X : Finset A) (Y : Finset B) (x0 : A) (y0 : B) (hX : ∀ x, x ∈ X ↔ ∃ u : U, u • x0 = x)
    (hY : ∀ y, y ∈ Y ↔ ∃ u : U, u • y0 = y) (F : A → ℂ) (F' : B → ℂ) (h : ∀ u : U, F (u • x0) = F' (u • y0)) :
    (∑ x ∈ X, F x) / X.card = (∑ y ∈ Y, F' y) / Y.card := by
  let Z : Finset (A × B) := (X ×ˢ Y).filter fun z => ∃ u : U, u • (x0, y0) = z
  have hZ : ∀ z, z ∈ Z ↔ ∃ u : U, u • (x0, y0) = z := fun z => by
    rw [mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨u, rfl⟩ := h
    exact mem_product.2 ⟨(hX _).2 ⟨u, rfl⟩, (hY _).2 ⟨u, rfl⟩⟩
  rw [← avg_map Z X (x0, y0) x0 hZ hX Prod.fst (fun _ _ => rfl) rfl F,
    ← avg_map Z Y (x0, y0) y0 hZ hY Prod.snd (fun _ _ => rfl) rfl F']
  congr 1
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨u, rfl⟩ := (hZ z).1 hz
  exact h u

theorem avg_hom {U' B' : Type} [Group U'] [MulAction U' B'] (π : U →* U') (hπ : Function.Surjective π)
    (X : Finset A) (Y : Finset B') (x0 : A) (y0 : B') (hX : ∀ x, x ∈ X ↔ ∃ u : U, u • x0 = x)
    (hY : ∀ y, y ∈ Y ↔ ∃ u : U', u • y0 = y) (F : A → ℂ) (F' : B' → ℂ) (h : ∀ u : U, F (u • x0) = F' (π u • y0)) :
    (∑ x ∈ X, F x) / X.card = (∑ y ∈ Y, F' y) / Y.card := by
  let : MulAction U B' := MulAction.compHom B' π
  refine avg_two (U := U) X Y x0 y0 hX (fun y => (hY y).trans ⟨fun ⟨u, e⟩ => ?_, fun ⟨u, e⟩ => ⟨π u, e⟩⟩) F F' h
  obtain ⟨w, rfl⟩ := hπ u
  exact ⟨w, e⟩

variable (U) in
def orbitFilter (X : Finset A) (x : A) : Finset A := X.filter fun y => ∃ u : U, u • x = y

theorem orbitFilter_smul (X : Finset A) (u : U) (x : A) : orbitFilter U X (u • x) = orbitFilter U X x := by
  refine filter_congr fun y _ => ⟨fun ⟨w, e⟩ => ⟨w * u, by rw [mul_smul, e]⟩, fun ⟨w, e⟩ => ⟨w * u⁻¹, by
    rw [mul_smul, inv_smul_smul, e]⟩⟩

theorem sum_avg (X : Finset A) (F : A → ℂ) :
    ∑ x ∈ X, (∑ y ∈ orbitFilter U X x, F y) / (orbitFilter U X x).card = ∑ x ∈ X, F x := by
  simp only [sum_div]
  rw [sum_comm' (t' := X) (s' := fun y => orbitFilter U X y) fun x y => by
    simp only [orbitFilter, mem_filter]
    exact ⟨fun ⟨a, b, u, e⟩ => ⟨⟨a, u⁻¹, by rw [← e, inv_smul_smul]⟩, b⟩,
      fun ⟨⟨a, u, e⟩, b⟩ => ⟨a, b, u⁻¹, by rw [← e, inv_smul_smul]⟩⟩]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_congr rfl (g := fun _ => F y / (orbitFilter U X y).card) fun x hx => by
    obtain ⟨u, rfl⟩ := (mem_filter.1 hx).2
    rw [orbitFilter_smul], sum_const, nsmul_eq_mul, mul_div_cancel₀]
  exact Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨y, mem_filter.2 ⟨hy, 1, one_smul _ _⟩⟩)
end act

theorem prod_sum {R : Type} [CommRing R] : ∀ (r : ℕ) (G β : Fin r → Type) [∀ j, Group (G j)] (Y : ∀ j, Finset (β j))
    (g : ∀ j, β j → G j) (w : ∀ j, β j → R) (E : Fin r → R) (φ : (∀ j, G j) → R),
    (∀ j l, ∑ y ∈ Y j, w j y * φ (l * Pi.mulSingle j (g j y)) = E j * φ l) →
    ∀ l, ∑ y ∈ Fintype.piFinset Y, (∏ j, w j (y j)) * φ (l * fun j => g j (y j)) = (∏ j, E j) * φ l := by
  intro r
  induction r with
  | zero =>
    intro G β _ Y g w E φ h l
    simp only [Fintype.piFinset_of_isEmpty, univ_unique, sum_singleton, univ_eq_empty, prod_empty]
    rw [Subsingleton.elim (l * _) l]
  | succ r ih =>
    intro G β _ Y g w E φ h l
    have e1 : ∀ (F : (∀ j, β j) → R), ∑ y ∈ Fintype.piFinset Y, F y =
        ∑ a ∈ Y 0, ∑ y ∈ Fintype.piFinset (fun j : Fin r => Y j.succ), F (Fin.cons a y) := fun F => by
      rw [← sum_product']
      refine sum_bij' (fun y _ => (y 0, Fin.tail y)) (fun z _ => Fin.cons z.1 z.2) (fun y hy => ?_) (fun z hz => ?_)
        (by simp) (by simp) (by simp)
      · simp only [Fintype.mem_piFinset, mem_product] at hy ⊢; exact ⟨hy 0, fun j => hy _⟩
      · simp only [Fintype.mem_piFinset, mem_product] at hz ⊢
        intro j; refine Fin.cases ?_ (fun j => ?_) j
        · simpa using hz.1
        · simpa using hz.2 j
    rw [e1, Fin.prod_univ_succ, mul_comm (E 0), mul_assoc, ← h 0 l, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have := ih (fun j => G j.succ) (fun j => β j.succ) (fun j => Y j.succ) (fun j => g j.succ) (fun j => w j.succ)
      (fun j => E j.succ) (fun x => φ (Fin.cons (l 0 * g 0 a) x)) (fun j l' => by
        rw [← h j.succ]
        refine sum_congr rfl fun y _ => ?_
        congr 2; funext k; refine Fin.cases ?_ (fun k => ?_) k
        · simp [Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero j).symm]
        · by_cases z : k = j
          · subst z; simp
          · simp [Pi.mulSingle_eq_of_ne z, Pi.mulSingle_eq_of_ne ((Fin.succ_injective _).ne z)]) (Fin.tail l)
    have e2 : (Fin.cons (l 0 * g 0 a) (Fin.tail l) : ∀ j, G j) = l * Pi.mulSingle 0 (g 0 a) := by
      funext k; refine Fin.cases ?_ (fun k => ?_) k
      · simp
      · simp [Fin.tail, Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero k)]
    beta_reduce at this
    rw [e2] at this
    rw [mul_left_comm, ← this, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [Fin.prod_univ_succ, mul_assoc]
    simp only [Fin.cons_zero, Fin.cons_succ]
    congr 3; funext k; refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · simp [Fin.tail]

open Polynomial in
theorem comb (r : ℕ) (m : Fin r → ℕ) (G α : Fin r → Type) [∀ j, Group (G j)]
    (O : ∀ j, Finset (Fin (m j)) → Finset (α j)) (g : ∀ j, α j → G j) (w : ∀ j, Finset (Fin (m j)) → ℂ)
    (a : Fin r → Multiset ℂ) (ha : ∀ j, (a j).card = m j) (φ : (∀ j, G j) → ℂ)
    (h : ∀ j l, ∀ i ≤ m j, ∑ S ∈ powersetCard i univ, w j S * ∑ y ∈ O j S, φ (l * Pi.mulSingle j (g j y)) =
      (a j).esymm i * φ l) (i : ℕ) (hi : i ≤ ∑ j, m j) (l : ∀ j, G j) :
    ∑ T : (∀ j, Finset (Fin (m j))) with ∑ j, (T j).card = i,
      (∏ j, w j (T j)) * ∑ y ∈ Fintype.piFinset (fun j => O j (T j)), φ (l * fun j => g j (y j)) =
      (∑ j, a j).esymm i * φ l := by
  have key := prod_sum (R := ℂ[X]) r G (fun j => (_ : Finset (Fin (m j))) × α j) (fun j => univ.sigma (O j))
    (fun j z => g j z.2) (fun j z => C (w j z.1) * X ^ (m j - z.1.card))
    (fun j => ((a j).map fun x => X + C x).prod) (fun l => C (φ l)) (fun j l => by
      rw [sum_sigma, Multiset.prod_X_add_C_eq_sum_esymm, ha, sum_mul, ← powerset_univ, sum_powerset, card_fin]
      refine sum_congr rfl fun k hk => ?_
      rw [mul_right_comm, ← C_mul, ← h j l k (by simpa [Nat.lt_succ_iff] using hk), map_sum, sum_mul]
      refine sum_congr rfl fun S hS => ?_
      dsimp only
      rw [← mul_sum, (mem_powersetCard.1 hS).2, C_mul, map_sum]; ring) l
  have e1 : ∏ j, ((a j).map fun x => X + C x).prod = ((∑ j, a j).map fun x => X + C x).prod := by
    induction (univ : Finset (Fin r)) using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [prod_insert hx, sum_insert hx, Multiset.map_add, Multiset.prod_add, ih]
  have cd : (∑ j, a j).card = ∑ j, m j := by rw [Multiset.card_sum]; exact sum_congr rfl fun j _ => ha j
  have e2 : ∀ F : (∀ j, (_ : Finset (Fin (m j))) × α j) → ℂ[X],
      ∑ z ∈ Fintype.piFinset (fun j => univ.sigma (O j)), F z =
      ∑ T : (∀ j, Finset (Fin (m j))), ∑ y ∈ Fintype.piFinset (fun j => O j (T j)), F fun j => ⟨T j, y j⟩ := fun F => by
    rw [sum_sigma']
    exact sum_bij' (fun z _ => ⟨fun j => (z j).1, fun j => (z j).2⟩) (fun x _ => fun j => ⟨x.1 j, x.2 j⟩)
      (by simp) (by simp) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [e1, e2] at key
  have := congrArg (fun p => p.coeff (∑ j, m j - i)) key
  simp only [coeff_mul_C] at this
  rw [Multiset.prod_X_add_C_coeff _ (by omega), cd, Nat.sub_sub_self hi] at this
  rw [← this, finset_sum_coeff, sum_filter]
  refine sum_congr rfl fun T _ => ?_
  have le : ∀ j, (T j).card ≤ m j := fun j => by simpa using card_le_univ (T j)
  have le' : ∑ j, (T j).card ≤ ∑ j, m j := sum_le_sum fun j _ => le j
  rw [← mul_sum, prod_mul_distrib, prod_pow_eq_pow_sum, ← map_prod, ← map_sum, mul_right_comm, ← C_mul, coeff_C_mul,
    coeff_X_pow, sum_tsub_distrib _ fun j _ => le j]
  by_cases z : ∑ j, (T j).card = i
  · rw [if_pos z, if_pos (by rw [z]), mul_one]
  · rw [if_neg z, if_neg (by omega), mul_zero]
end IsobaricSumTheory.HeckeOrbitAverages
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.HeckeOrbitAverages
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Sph UnitarySimilitudeShimura.HeckePolynomialTransfer
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : RamanujanSelberg.Pl F}

theorem sum_heckeCosets_eq_satake_sum {j : ℕ} (hj : j ≤ n) {J : Finset (GL (Fin n) (Fv F v))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) (tμ n v (ind (Lj n j))) J) (ψ : GL (Fin n) (Fv F v) → ℂ)
    (h1 : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), ψ (g * k) = ψ g) (h2 : ∀ u ∈ SphericalWhittakerSubgroup n v, ∀ g, ψ (u * g) = ψ g) :
    ∑ x ∈ J, ψ x = (δnh v (ind (Lj n j)) : ℂ) *
      ∑ S ∈ powersetCard j univ, ((δnh v (ind S))⁻¹ : ℝ) * ψ (tμ n v (ind S)) := by
  obtain ⟨C, C0, hC⟩ := hecke (v := v) (n := n) (Lj n j)
  rw [card_Lj hj] at hC
  have a := hC ψ (fun k hk g => h1 g k hk) (fun u hu S => h2 u hu _)
  have b := hC (integralCosetIndicator (tμ n v (ind (Lj n j)))) (fun k hk g => integralCosetIndicator_mul_right _ g hk) (fun u hu S => integralCosetIndicator_unipotent_mul hu S)
  have fa := fib hJ ψ h1
  have fb := fib hJ _ fun g k hk => integralCosetIndicator_mul_right (tμ n v (ind (Lj n j))) g hk
  rw [sum_integralCosetIndicator hJ, b, sum_eq_single (Lj n j) (fun S hS ne => by
      simp only [integralCosetIndicator]; rw [if_neg fun h => ne (eq_lastIndices_of_mem_integralGL (v := v) (u := 1) unitriangular_one (by simpa using h)), mul_zero])
    (fun h => (h (mem_powersetCard.2 ⟨subset_univ _, card_Lj hj⟩)).elim)] at fb
  simp only [integralCosetIndicator, inv_mul_cancel, one_mem, if_true, mul_one] at fb
  rw [fa, a, ← mul_assoc]
  congr 1
  have d0 : (δnh v (ind (Lj n j)) : ℂ) ≠ 0 := by exact_mod_cast (δnh_pos _).ne'
  push_cast at fb
  field_simp at fb
  linear_combination -fb

theorem out_mk {H : Type} [Group H] {U : Subgroup H} {ψ : H → ℂ} (h : ∀ g, ∀ k ∈ U, ψ (g * k) = ψ g) (x : H) :
    ψ (x : H ⧸ U).out = ψ x := by
  have : x⁻¹ * (x : H ⧸ U).out ∈ U := QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
  rw [show (x : H ⧸ U).out = x * (x⁻¹ * (x : H ⧸ U).out) by group, h _ _ this]

theorem left_inv {H : Type} [Group H] {U : Subgroup H} {ψ : H → ℂ} (h : ∀ g, ∀ k ∈ U, ψ (g * k) = ψ g) (t : H ⧸ U)
    {k : H} (hk : k ∈ U) :
    ∑ᶠ x ∈ MulAction.orbit U t, ψ (k * x.out) = ∑ᶠ x ∈ MulAction.orbit U t, ψ x.out := by
  refine finsum_mem_eq_of_bijOn (fun x => (⟨k, hk⟩ : U) • x) ⟨MulAction.mapsTo_smul_orbit _ _,
    (MulAction.injective _).injOn, fun x hx => ⟨(⟨k, hk⟩ : U)⁻¹ • x, MulAction.mapsTo_smul_orbit _ _ hx, by simp⟩⟩
    fun x _ => ?_
  conv_rhs => rw [← QuotientGroup.out_eq' x]
  exact (out_mk h (k * x.out)).symm

theorem hecke_sum_eq_orbit_averages (n : ℕ) {ϖ : (Fv F v)ˣ} (hϖ : RamanujanSelberg.Unif v ϖ) :
    ∃ O : Finset (Fin n) → Finset (GL (Fin n) (Fv F v) ⧸ RamanujanSelberg.KO v n),
    (∀ S x, x ∈ O S ↔ ∃ u : SphericalWhittakerSubgroup n v, u • (tμ n v (ind S) : GL (Fin n) (Fv F v) ⧸ RamanujanSelberg.KO v n) = x) ∧
    ∀ ψ : GL (Fin n) (Fv F v) → ℂ, (∀ g, ∀ k ∈ RamanujanSelberg.KO v n, ψ (g * k) = ψ g) → ∀ i ≤ n,
      ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v n) ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin n) (Fv F v)) : _ ⧸ RamanujanSelberg.KO v n), ψ h.out =
      (√(RamanujanSelberg.q v) : ℂ) ^ (i * (n - i)) *
        ∑ S ∈ powersetCard i univ, ((δnh v (ind S))⁻¹ : ℝ) * ((∑ y ∈ O S, ψ y.out) / (O S).card) := by
  have hko : RamanujanSelberg.KO v n = IntegralGLSubgroup v (Fin n) := RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL
  have key : ∀ i ≤ n, ∃ X : Finset (GL (Fin n) (Fv F v) ⧸ RamanujanSelberg.KO v n),
      (∀ S : Finset (Fin n), S.card = i → ∀ x, x ∈ orbitFilter (SphericalWhittakerSubgroup n v) X (tμ n v (ind S)) ↔
        ∃ u : SphericalWhittakerSubgroup n v, u • (tμ n v (ind S) : GL (Fin n) (Fv F v) ⧸ RamanujanSelberg.KO v n) = x) ∧
      ∀ ψ : GL (Fin n) (Fv F v) → ℂ, (∀ g, ∀ k ∈ RamanujanSelberg.KO v n, ψ (g * k) = ψ g) →
      ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v n) ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin n) (Fv F v)) : _ ⧸ RamanujanSelberg.KO v n), ψ h.out =
      (√(RamanujanSelberg.q v) : ℂ) ^ (i * (n - i)) * ∑ S ∈ powersetCard i univ, ((δnh v (ind S))⁻¹ : ℝ) *
        ((∑ y ∈ orbitFilter (SphericalWhittakerSubgroup n v) X (tμ n v (ind S)), ψ y.out) / (orbitFilter (SphericalWhittakerSubgroup n v) X (tμ n v (ind S))).card) := fun i hi => by
    obtain ⟨k1, k2, J, h1, h2, e, hJ⟩ := RamanujanSelberg.HeckeCosetSatake.exists_heckeDoubleCoset_reps (n := n) ϖ hϖ i hi
    have eo := RamanujanSelberg.HeckeCosetSatake.orbit_eq h1 h2 e hJ
    have eo' := RamanujanSelberg.HeckeCosetSatake.orbit_eq (one_mem _) (one_mem _) (by rw [one_mul, mul_one]) hJ
    generalize hX : (J.image fun x : GL (Fin n) (Fv F v) => (QuotientGroup.mk x : _ ⧸ RamanujanSelberg.KO v n)) = X at eo eo'
    refine ⟨X, fun S hS x => ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨?_, h⟩⟩, fun ψ hψ => ?_⟩
    · obtain ⟨u, rfl⟩ := h
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S (Lj n i) (by rw [hS, card_Lj hi])
      have e1 : ind (Lj n i) ∘ σ = ind S := funext fun i => by simp [ind, ← hσ]
      have w := permGL_mem (v := v) σ
      have u2 : u.1 ∈ IntegralGLSubgroup v (Fin n) := u.2.2
      rw [← hko] at w u2
      rw [← mem_coe, ← eo']
      refine ⟨⟨u.1 * (permGL _ σ)⁻¹, mul_mem u2 (inv_mem w)⟩, ?_⟩
      refine QuotientGroup.eq.2 (?_ : (u.1 * (permGL _ σ)⁻¹ * tμ n v (ind (Lj n i)))⁻¹ * (u.1 * tμ n v (ind S)) ∈ _)
      rw [← e1, ← tμ_perm]
      convert w using 1; group
    · rw [eo, finsum_mem_coe_finset, ← sum_avg (U := SphericalWhittakerSubgroup n v), ← hX, sum_image (RamanujanSelberg.HeckeCosetSatake.inj_on hJ), hX]
      have := sum_heckeCosets_eq_satake_sum hi (hko ▸ hJ) (fun g => (∑ y ∈ orbitFilter (SphericalWhittakerSubgroup n v) X (g : _ ⧸ RamanujanSelberg.KO v n), ψ y.out) /
        (orbitFilter (SphericalWhittakerSubgroup n v) X (g : _ ⧸ RamanujanSelberg.KO v n)).card)
        (fun g k hk => by rw [QuotientGroup.mk_mul_of_mem g (hko ▸ hk)])
        (fun u hu g => by
          have : ((u * g : GL (Fin n) (Fv F v)) : _ ⧸ RamanujanSelberg.KO v n) = (⟨u, hu⟩ : SphericalWhittakerSubgroup n v) • (g : _ ⧸ RamanujanSelberg.KO v n) := rfl
          rw [this, orbitFilter_smul])
      rw [this, RamanujanSelberg.HeckeCosetSatake.delta i hi]; push_cast; rfl
  choose X hX1 hX2 using key
  have le : ∀ S : Finset (Fin n), S.card ≤ n := fun S => by simpa using card_le_univ S
  refine ⟨fun S => orbitFilter (SphericalWhittakerSubgroup n v) (X S.card (le S)) (tμ n v (ind S)), fun S => hX1 _ _ S rfl, fun ψ hψ i hi => ?_⟩
  rw [hX2 i hi ψ hψ]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  obtain rfl := (mem_powersetCard.1 hS).2
  rfl
end IsobaricSumTheory.HeckeOrbitAverages
end
end
section
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.HeckeOrbitAverages
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Sph
open AutomorphicRepresentation (HasLeviBlocks rho)
variable {r : ℕ} {m : Fin r → ℕ}
theorem sig_val (i : Fin r) (a : Fin (m i)) : (finSigmaFinEquiv (⟨i, a⟩ : Σ i, Fin (m i)) : ℕ) =
    ∑ j with j < i, m j + a := by
  rw [finSigmaFinEquiv_apply]
  congr 1
  refine sum_bij (fun x _ => Fin.castLE i.2.le x) (fun x _ => mem_filter.2 ⟨mem_univ _, x.2⟩) (fun x _ y _ e => by simpa using e)
    (fun j hj => ⟨⟨j, by simpa using hj⟩, mem_univ _, rfl⟩) fun _ _ => rfl
theorem sig_lt {i j : Fin r} (h : i < j) (a : Fin (m i)) (b : Fin (m j)) :
    finSigmaFinEquiv (⟨i, a⟩ : Σ i, Fin (m i)) < finSigmaFinEquiv ⟨j, b⟩ := by
  rw [Fin.lt_def, sig_val, sig_val]
  have h1 : ∑ x ∈ insert i (univ.filter (· < i)), m x ≤ ∑ x with x < j, m x :=
    sum_le_sum_of_subset fun x hx => by
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hx ⊢
      rcases hx with rfl | hx
      exacts [h, hx.trans h]
  rw [sum_insert (by simp)] at h1
  have := a.2
  omega
theorem sig_le_same {i : Fin r} (a b : Fin (m i)) :
    finSigmaFinEquiv (⟨i, a⟩ : Σ i, Fin (m i)) ≤ finSigmaFinEquiv ⟨i, b⟩ ↔ a ≤ b := by
  rw [Fin.le_def, sig_val, sig_val, Fin.le_def]; omega
theorem sum_split (i : Fin r) : ∑ j, m j = ∑ j with j < i, m j + m i + ∑ j with i < j, m j := by
  rw [sum_filter, sum_filter, show m i = ∑ j, if j = i then m j else 0 by simp, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with h | rfl | h
  · simp [h, h.ne, h.not_gt]
  · simp
  · simp [h, h.ne', h.not_gt]
section ring
variable {A : Type} [CommRing A] {p p' : GL (Fin (∑ i, m i)) A} {y y' : ∀ i, GL (Fin (m i)) A}
theorem one_sig (i : Fin r) (a b : Fin (m i)) : (1 : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A)
    (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨i, b⟩) = (1 : Matrix _ _ A) a b := by
  simp [one_apply]
theorem levi_mul (h : HasLeviBlocks p y) (h' : HasLeviBlocks p' y') : HasLeviBlocks (p * p') (y * y') := by
  refine ⟨h.1.mul h'.1, fun i a c => ?_⟩
  simp only [Units.val_mul, Pi.mul_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [h.2, h'.2]
  · intro j _ hj
    refine Finset.sum_eq_zero fun b _ => ?_
    rcases lt_or_gt_of_ne hj with hl | hl
    · rw [h.1 (by simpa using hl), zero_mul]
    · rw [h'.1 (by simpa using hl), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi
theorem levi_uniq (h : HasLeviBlocks p y) (h' : HasLeviBlocks p y') : y = y' :=
  funext fun i => Units.ext (Matrix.ext fun a b => (h.2 i a b).symm.trans (h'.2 i a b))
theorem val_blockDiagonalGL (y : ∀ i, GL (Fin (m i)) A) (x z) : (blockDiagonalGL₄ y).val (finSigmaFinEquiv x) (finSigmaFinEquiv z) =
    Matrix.blockDiagonal' (fun i => (y i).val) x z := by
  show Matrix.blockDiagonal' (fun i => (y i).val) (finSigmaFinEquiv.symm (finSigmaFinEquiv x))
    (finSigmaFinEquiv.symm (finSigmaFinEquiv z)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
theorem levi_blockDiagonalGL_self (y : ∀ i, GL (Fin (m i)) A) : HasLeviBlocks (blockDiagonalGL₄ y) y := by
  refine ⟨fun x z h => ?_, fun i a b => by rw [val_blockDiagonalGL, Matrix.blockDiagonal'_apply_eq]⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  obtain ⟨⟨j, c⟩, rfl⟩ := finSigmaFinEquiv.surjective z
  have : j < i := by simpa using h
  rw [val_blockDiagonalGL, Matrix.blockDiagonal'_apply_ne _ _ _ this.ne']
theorem unitriangular_blockDiagonalGL (h : ∀ i, UniT (y i)) : UniT (blockDiagonalGL₄ y) := fun x z l => by
  obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  obtain ⟨⟨j, c⟩, rfl⟩ := finSigmaFinEquiv.surjective z
  by_cases e : i = j
  · subst e
    rw [(levi_blockDiagonalGL_self y).2, one_sig, h i a c ((sig_le_same _ _).1 l)]
  · rw [val_blockDiagonalGL, Matrix.blockDiagonal'_apply_ne _ _ _ e, one_apply_ne fun z => e (by
      simpa using congrArg Sigma.fst (finSigmaFinEquiv.injective z))]
end ring
variable {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F}
theorem integral_blockDiagonalGL {y : ∀ i, GL (Fin (m i)) (Fv F v)} (h : ∀ i, IsIntegralMatrix₃ v (y i).val) : IsIntegralMatrix₃ v (blockDiagonalGL₄ y).val := fun x z => by
  obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  obtain ⟨⟨j, c⟩, rfl⟩ := finSigmaFinEquiv.surjective z
  by_cases e : i = j
  · subst e
    rw [(levi_blockDiagonalGL_self y).2]; exact h i a c
  · rw [val_blockDiagonalGL, Matrix.blockDiagonal'_apply_ne _ _ _ e, norm_zero]; exact zero_le_one
theorem blockDiagonalGL_mem_integralGL {y : ∀ i, GL (Fin (m i)) (Fv F v)} (h : ∀ i, y i ∈ IntegralGLSubgroup v (Fin (m i))) : blockDiagonalGL₄ y ∈ IntegralGLSubgroup v _ :=
  mem_integralGLSubgroup.2 ⟨integral_blockDiagonalGL fun i => (mem_integralGLSubgroup.1 (h i)).1, by
    rw [← map_inv]; exact integral_blockDiagonalGL fun i => (mem_integralGLSubgroup.1 (h i)).2⟩
theorem levi_uni {u : GL (Fin (∑ i, m i)) (Fv F v)} (h : UniT u) : ∃ l, HasLeviBlocks u l ∧ ∀ j, UniT (l j) := by
  choose l e hl using fun j : Fin r => exU (of fun a b : Fin (m j) =>
    u.val (finSigmaFinEquiv ⟨j, a⟩) (finSigmaFinEquiv ⟨j, b⟩)) fun a b l => by
      rw [of_apply, h _ _ ((sig_le_same _ _).2 l), one_sig]
  refine ⟨l, ⟨fun x z q => ?_, fun i a b => by rw [e, of_apply]⟩, hl⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  obtain ⟨⟨j, c⟩, rfl⟩ := finSigmaFinEquiv.surjective z
  have := sig_lt (show j < i by simpa using q) c a
  rw [h _ _ this.le, one_apply_ne this.ne']
theorem levi_t (μ : Fin (∑ i, m i) → ℤ) :
    HasLeviBlocks (tμ _ v μ) fun j => tμ (m j) v fun a => μ (finSigmaFinEquiv ⟨j, a⟩) := by
  refine ⟨fun x z q => ?_, fun i a b => ?_⟩
  · rw [tμ, diagonalGL_val, diagonal_apply_ne _ (by rintro rfl; exact lt_irrefl _ q)]
  · simp only [tμ, diagonalGL_val, diagonal_apply]
    simp
theorem levi_ex (g : GL (Fin (∑ i, m i)) (Fv F v)) : ∃ p l, ∃ k ∈ IntegralGLSubgroup v _, HasLeviBlocks p l ∧ g = p * k := by
  obtain ⟨u, μ, k, hk, hu, e⟩ := iwasawa_GL g
  obtain ⟨l, hl, -⟩ := levi_uni hu
  exact ⟨_, _, k, hk, levi_mul hl (levi_t μ), e⟩
variable (m v) in
theorem exists_pi : ∃ π : SphericalWhittakerSubgroup (∑ i, m i) v →* (∀ j, SphericalWhittakerSubgroup (m j) v), Function.Surjective π ∧
    ∀ u, HasLeviBlocks u.1 fun j => (π u j).1 := by
  have : ∀ u : SphericalWhittakerSubgroup (∑ i, m i) v, ∃ l : ∀ j, SphericalWhittakerSubgroup (m j) v, HasLeviBlocks u.1 fun j => (l j).1 := fun u => by
    obtain ⟨l, hl, h⟩ := levi_uni (u := u.1) u.2.1
    exact ⟨fun j => ⟨l j, mem_sphericalWhittakerSubgroup (h j) fun a b => by rw [← hl.2]; exact (mem_integralGLSubgroup.1 u.2.2).1 _ _⟩, hl⟩
  choose f hf using this
  have uq : ∀ (u : SphericalWhittakerSubgroup (∑ i, m i) v) (l : ∀ j, SphericalWhittakerSubgroup (m j) v), (HasLeviBlocks u.1 fun j => (l j).1) → f u = l := fun u l h =>
    funext fun j => Subtype.ext (congrFun (levi_uniq (hf u) h) j)
  refine ⟨MonoidHom.mk' f fun a b => uq _ _ (levi_mul (hf a) (hf b)), fun l => ?_, hf⟩
  exact ⟨⟨blockDiagonalGL₄ fun j => (l j).1, unitriangular_blockDiagonalGL fun j => (l j).2.1, blockDiagonalGL_mem_integralGL fun j => (l j).2.2⟩, uq _ _ (levi_blockDiagonalGL_self _)⟩
def sqrtModulusParabolic (l : ∀ i, GL (Fin (m i)) (Fv F v)) : ℝ := ∏ i, ‖(l i).val.det‖ ^ rho m i
theorem sqrtModulusParabolic_mul (l l' : ∀ i, GL (Fin (m i)) (Fv F v)) : sqrtModulusParabolic (l * l') = sqrtModulusParabolic l * sqrtModulusParabolic l' := by
  simp only [sqrtModulusParabolic, Pi.mul_apply, Units.val_mul, det_mul, norm_mul, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
theorem sqrtModulusParabolic_pos (l : ∀ i, GL (Fin (m i)) (Fv F v)) : 0 < sqrtModulusParabolic l :=
  prod_pos fun i _ => Real.rpow_pos_of_pos (norm_pos_iff.2 (l i).det_ne_zero) _
theorem sqrtModulus_eq_one_of_mem_maxCompact {l : ∀ i, GL (Fin (m i)) (Fv F v)} (h : ∀ i, l i ∈ IntegralGLSubgroup v _) : sqrtModulusParabolic l = 1 :=
  prod_eq_one fun i _ => by rw [norm_det_K (h i), Real.one_rpow]
theorem sqrtModulus_torus_factor (μ : Fin (∑ i, m i) → ℤ) : δnh v μ = sqrtModulusParabolic (fun j => tμ (m j) v fun a => μ (finSigmaFinEquiv ⟨j, a⟩)) *
    ∏ j, δnh v fun a => μ (finSigmaFinEquiv ⟨j, a⟩) := by
  rw [δnh, ← Equiv.prod_comp finSigmaFinEquiv, Fintype.prod_sigma, sqrtModulusParabolic, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [norm_det_tμ, δnh, ← Real.rpow_sum_of_pos (residueCard_pos₃ v), ← Real.rpow_sum_of_pos (residueCard_pos₃ v), ← Real.rpow_intCast,
    ← Real.rpow_mul (residueCard_pos₃ v).le, ← Real.rpow_add (residueCard_pos₃ v)]
  congr 1
  push_cast
  rw [neg_mul, sum_mul, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have := congrArg (Nat.cast : ℕ → ℝ) (sum_split (m := m) j)
  rw [sig_val, rho]
  push_cast at this ⊢
  rw [this]; ring
def parts (S : Finset (Fin (∑ i, m i))) (j : Fin r) : Finset (Fin (m j)) :=
  univ.filter fun a => finSigmaFinEquiv ⟨j, a⟩ ∈ S
theorem ind_parts (S : Finset (Fin (∑ i, m i))) (j : Fin r) :
    (fun a => ind S (finSigmaFinEquiv ⟨j, a⟩)) = ind (parts S j) := funext fun a => by simp [ind, parts]
theorem parts_card (S : Finset (Fin (∑ i, m i))) : ∑ j, (parts S j).card = S.card := by
  have := ind_sum S
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma] at this
  have e : ∀ j, ∑ a, ind S (finSigmaFinEquiv ⟨j, a⟩) = (parts S j).card := fun j => by
    rw [← ind_sum, ← ind_parts]
  simp only [e] at this
  exact_mod_cast this
theorem parts_bij : Function.Bijective (parts (m := m)) := by
  refine ⟨fun S T e => ?_, fun T => ⟨univ.filter fun x => (finSigmaFinEquiv.symm x).2 ∈ T _, ?_⟩⟩
  · ext x
    obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    simpa [parts] using congrArg (a ∈ · i) e
  · funext j; ext a
    simp only [parts, mem_filter, mem_univ, true_and]
    rw [Equiv.symm_apply_apply]
end IsobaricSumTheory.HeckeOrbitAverages
end
end
section
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
namespace HeckeOrbitAverages
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Sph
open AutomorphicRepresentation (HasLeviBlocks rho)
variable {r : ℕ} {m : Fin r → ℕ} {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F}
  {Φ : GL (Fin (∑ i, m i)) (Fv F v) → ℂ} {φ : (∀ i, GL (Fin (m i)) (Fv F v)) → ℂ}

theorem phi_K (h1 : ∀ g, ∀ k ∈ RamanujanSelberg.KO v _, Φ (g * k) = Φ g) (h2 : ∀ p l, HasLeviBlocks p l → Φ p = (sqrtModulusParabolic l : ℝ) * φ l)
    (l k : ∀ i, GL (Fin (m i)) (Fv F v)) (hk : ∀ i, k i ∈ RamanujanSelberg.KO v (m i)) : φ (l * k) = φ l := by
  simp only [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at h1 hk
  have a := h2 _ _ (levi_blockDiagonalGL_self (l * k))
  rw [map_mul, h1 _ _ (blockDiagonalGL_mem_integralGL hk), h2 _ _ (levi_blockDiagonalGL_self l), sqrtModulusParabolic_mul, sqrtModulus_eq_one_of_mem_maxCompact hk, mul_one] at a
  exact (mul_left_cancel₀ (by exact_mod_cast (sqrtModulusParabolic_pos l).ne') a).symm

theorem transfer (h1 : ∀ g, ∀ k ∈ RamanujanSelberg.KO v _, Φ (g * k) = Φ g) (h2 : ∀ p l, HasLeviBlocks p l → Φ p = (sqrtModulusParabolic l : ℝ) * φ l)
    {p l} (hp : HasLeviBlocks p l) (S : Finset (Fin (∑ i, m i))) (X : Finset (GL (Fin (∑ i, m i)) (Fv F v) ⧸ RamanujanSelberg.KO v _))
    (Y : ∀ j, Finset (GL (Fin (m j)) (Fv F v) ⧸ RamanujanSelberg.KO v (m j)))
    (hX : ∀ x, x ∈ X ↔ ∃ u : SphericalWhittakerSubgroup (∑ i, m i) v,
      u • (tμ (∑ i, m i) v (ind S) : GL (Fin (∑ i, m i)) (Fv F v) ⧸ RamanujanSelberg.KO v (∑ i, m i)) = x)
    (hY : ∀ j x, x ∈ Y j ↔ ∃ u : SphericalWhittakerSubgroup (m j) v,
      u • (tμ (m j) v (ind (parts S j)) : GL (Fin (m j)) (Fv F v) ⧸ RamanujanSelberg.KO v (m j)) = x) :
    (((δnh v (ind S))⁻¹ : ℝ) : ℂ) * ((∑ x ∈ X, Φ (p * x.out)) / (X.card : ℂ)) =
      ((sqrtModulusParabolic l : ℝ) : ℂ) * ((∏ j, ((((δnh v (ind (parts S j)))⁻¹ : ℝ) : ℂ) / ((Y j).card : ℂ))) *
        ∑ y ∈ Fintype.piFinset Y, φ (l * fun j => (y j).out)) := by
  obtain ⟨π, hs, hπ⟩ := exists_pi m v
  have lt := levi_t (v := v) (ind S)
  have dt := sqrtModulus_torus_factor (v := v) (ind S)
  simp only [ind_parts] at lt dt
  generalize hd : sqrtModulusParabolic (fun j => tμ (m j) v (ind (parts S j))) = d at dt
  have d0 : 0 < d := hd ▸ sqrtModulusParabolic_pos _
  have := avg_hom π hs X (Fintype.piFinset Y) _ (fun j => (tμ _ v (ind (parts S j)) : _ ⧸ RamanujanSelberg.KO v (m j))) hX
    (fun y => by
      simp only [Fintype.mem_piFinset, hY, funext_iff]
      exact ⟨fun h => by choose u hu using h; exact ⟨u, hu⟩, fun ⟨u, hu⟩ j => ⟨u j, hu j⟩⟩)
    (fun x => Φ (p * x.out)) (fun y => (sqrtModulusParabolic l : ℝ) * (d * φ (l * fun j => (y j).out))) fun u => by
      have e1 : Φ (p * (u • (tμ _ v (ind S) : GL (Fin (∑ i, m i)) (Fv F v) ⧸ RamanujanSelberg.KO v _)).out) =
          Φ (p * (u.1 * tμ _ v (ind S))) :=
        out_mk (ψ := fun g => Φ (p * g)) (fun g k hk => by rw [← mul_assoc, h1 _ _ hk]) (u.1 * tμ _ v (ind S))
      beta_reduce
      rw [e1, h2 _ _ (levi_mul hp (levi_mul (hπ u) lt)), sqrtModulusParabolic_mul, sqrtModulusParabolic_mul, hd,
        sqrtModulus_eq_one_of_mem_maxCompact fun j => (π u j).2.2, one_mul, Complex.ofReal_mul, mul_assoc]
      congr 2
      have : ∀ j, ∃ k ∈ RamanujanSelberg.KO v (m j), (((π u j).1 * tμ _ v (ind (parts S j)) : GL (Fin (m j)) (Fv F v)) :
          _ ⧸ RamanujanSelberg.KO v (m j)).out = (π u j).1 * tμ _ v (ind (parts S j)) * k := fun j => by
        obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v (m j)) ((π u j).1 * tμ _ v (ind (parts S j)))
        exact ⟨k, k.2, e⟩
      choose k hk e using this
      rw [← phi_K h1 h2 _ k hk, mul_assoc]
      congr 2
      funext j
      exact (e j).symm
  rw [this, ← mul_sum, ← mul_sum, Fintype.card_piFinset, dt, prod_div_distrib]
  have : (d : ℂ) ≠ 0 := by exact_mod_cast d0.ne'
  push_cast
  rw [prod_inv_distrib]
  field_simp
end HeckeOrbitAverages

open HeckeOrbitAverages SymplecticTransfer LocalHarmonicAnalysis.Sph in
theorem hecke_local_holds : LocalHeckeAction₂ := by
  intro K _ _ r m hm v ϖ a Φ φ hϖ ha h1 h2 h3 i hi g
  obtain ⟨p, l, k, hk, hp, rfl⟩ := levi_ex g
  rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hk
  have r1 : ∀ g, ∀ k ∈ RamanujanSelberg.KO v (∑ i, m i), Φ (p * (g * k)) = Φ (p * g) := fun g k hk => by rw [← mul_assoc, h1 _ _ hk]
  simp only [mul_assoc p k]
  rw [left_inv (ψ := fun g => Φ (p * g)) r1 _ hk, h1 _ _ hk]
  obtain ⟨X, hX, sX⟩ := hecke_sum_eq_orbit_averages (∑ i, m i) hϖ
  choose Y hY sY using fun j => hecke_sum_eq_orbit_averages (m j) hϖ
  have q0 : (√(RamanujanSelberg.q v) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (residueCard_pos₃ v)).ne'
  have c := comb r m _ _ Y (fun j y => y.out) (fun j S => (((δnh v (ind S))⁻¹ : ℝ) / (Y j S).card : ℂ)) a ha φ
    (fun j l i hi => by
      have e := h3 j l i hi
      rw [sY j (fun g : GL (Fin (m j)) (AdelicSymplecticBasics.Fv K v) =>
          φ (l * Pi.mulSingle (M := fun i => GL (Fin (m i)) (AdelicSymplecticBasics.Fv K v)) j g)) (fun g k hk => by
        rw [Pi.mulSingle_mul, ← mul_assoc]
        refine phi_K h1 h2 _ _ fun x => ?_
        by_cases z : x = j
        · subst z; simpa using hk
        · rw [Pi.mulSingle_eq_of_ne z]; exact one_mem _) i hi, mul_assoc] at e
      rw [← mul_left_cancel₀ (pow_ne_zero _ q0) e]
      exact sum_congr rfl fun S _ => by ring) i hi l
  rw [sX (fun g => Φ (p * g)) r1 i hi, mul_assoc, h2 p l hp, mul_left_comm ((∑ j, a j).esymm i), ← c]
  congr 1
  rw [mul_sum]
  refine sum_bij (fun S _ => parts S) (fun S hS => ?_) (fun S _ T _ e => parts_bij.1 e) (fun T hT => ?_) fun S _ => ?_
  · simpa [parts_card] using hS
  · obtain ⟨S, rfl⟩ := parts_bij.2 T
    exact ⟨S, by simpa [parts_card] using hT, rfl⟩
  · exact transfer h1 h2 hp S _ _ (hX S) fun j => hY j _
end IsobaricSumTheory
end
end
