import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMeasure.BoxDensity
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.BiasLengthSymmetrySize
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.ConfigMeasureFubini

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

def cj (ξ : Ptc B) : Ptc B := (B.star ξ.1, conj ξ.2)

theorem J_nil (p : B.P) : W.J [] p = 0 := rfl

theorem J_cons (ξ : Ptc B) (l : List (Ptc B)) (p : B.P) : W.J (ξ :: l) p = W.chg ξ p + W.J l p := rfl

theorem J_map (l : List (Ptc B)) (p : B.P) : W.J l p = (l.map fun ξ => W.chg ξ p).sum := by
  induction l with
  | nil => rfl
  | cons ξ l ih => rw [J_cons, ih, List.map_cons, List.sum_cons]

theorem J_S (l : List (Ptc B)) (p : B.P) (hp : pl p ∈ W.S) : W.J l p = 0 := by
  induction l with
  | nil => rfl
  | cons ξ l ih => simp [J_cons, ih, TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, sh, TowerWithFamilies.dat, off, hp]

theorem conj_placeNorm_cpow (p : B.P) (z : ℂ) : conj ((nm p : ℂ) ^ z) = (nm p : ℂ) ^ conj z := by
  rw [cpow_conj _ _ (by simp [Complex.natCast_arg, Real.pi_ne_zero.symm]), Complex.conj_natCast]

theorem dat_star (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (π : B.Form) (p : B.P) :
    W.dat (B.star π) p = conj (W.dat π (bar p)) := by
  simp only [TowerWithFamilies.dat, off, (ax.a4.star π).2.2.2, st, ((hM B.toPlaces ax.pl).1 p).2.2.1]
  split <;> simp

theorem J_map_conj (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (l : List (Ptc B)) (p : B.P) :
    W.J (l.map cj) p = conj (W.J l (bar p)) := by
  induction l with
  | nil => simp [J_nil]
  | cons ξ l ih =>
    simp only [List.map_cons, J_cons, ih, map_add]
    congr 1
    simp only [TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, cj, Pi.sub_apply, sh, map_sub, map_mul, map_neg, conj_placeNorm_cpow,
      dat_star hM ax, ((hM B.toPlaces ax.pl).1 p).2.1, ((hM B.toPlaces ax.pl).1 p).1, (ax.a4.star ξ.1).1, Complex.conj_conj]

theorem chg_cont (ξ : B.Form) (p : B.P) (hp : (nm p : ℂ) ≠ 0) (σ : ℝ) {X : Type} [TopologicalSpace X] (f : X → ℝ)
    (hf : Continuous f) : Continuous fun x => W.chg (ξ, σ + f x * I) p := by
  simp only [TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, Pi.sub_apply, sh]
  exact (continuous_const.mul ((by fun_prop : Continuous fun x => - -((σ : ℂ) + f x * I)).const_cpow (Or.inl hp))).sub
    (continuous_const.mul ((by fun_prop : Continuous fun x => -((σ : ℂ) + f x * I)).const_cpow (Or.inl hp)))

theorem J_line (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (i : W.Fam) (σ : ℝ) (p : B.P) :
    ArtinGalois.MeanValueSeriesProperties.ContinuousOnLine W c i σ fun cf => W.J cf p := by
  intro k π _
  have hp : (nm p : ℂ) ≠ 0 := by
    have := ((hM B.toPlaces ax.pl).1 p).2.2.2
    exact_mod_cast (show nm p ≠ 0 by omega)
  simp only [J_map, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  exact continuous_finsetSum _ fun a _ => chg_cont (π a) p hp σ _ (continuous_apply a)

theorem DL_star_conj (hS : ArtinGalois.A6.Symm) (ax : W.Ax c) {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R)
    {z : ℂ} (hz : -c.ϑ ≤ z.re) : W.DL (B.star π) (B.star π') (conj z) = conj (W.DL π π' z) := by
  have e : W.DD (B.star π) (B.star π') (conj z) = conj (W.DD π π' z) :=
    ((hS B c W ax.a4 π π' h h' (conj z) (by simpa using hz)).2).trans (hS B c W ax.a4 π π' h h' z hz).1
  have hi : B.star π = B.star π' ↔ π = π' :=
    ⟨fun he => by rw [← (ax.a4.star π).1, he, (ax.a4.star π').1], fun he => by rw [he]⟩
  simp only [TowerWithFamilies.DL, hi, e]
  split <;> simp

theorem pairFactor_cj (hS : ArtinGalois.A6.Symm) (ax : W.Ax c) {ξ ξ₁ : Ptc B} (h : B.rank ξ.1 ≤ c.R) (h₁ : B.rank ξ₁.1 ≤ c.R)
    {σ : ℝ} (e : ξ.2.re = σ) (e₁ : ξ₁.2.re = σ) (hσ : 0 ≤ σ) (hσ' : 2 * σ ≤ c.ϑ) :
    W.pf 0 (cj ξ) (cj ξ₁) = conj (W.pf 0 ξ ξ₁) := by
  have hs : B.rank (B.star ξ.1) ≤ c.R := (ax.a4.star ξ.1).2.1.le.trans h
  have hs₁ : B.rank (B.star ξ₁.1) ≤ c.R := (ax.a4.star ξ₁.1).2.1.le.trans h₁
  have hθ := theta_pos c
  simp only [TowerWithFamilies.pf, cj, map_mul, map_inv₀]
  rw [← DL_star_conj hS ax hs h₁ (z := 0 - ξ.2 - ξ₁.2), ← DL_star_conj hS ax h hs₁ (z := 0 + ξ.2 + ξ₁.2),
    ← DL_star_conj hS ax h h₁ (z := 0 + ξ.2 - ξ₁.2), ← DL_star_conj hS ax h₁ h (z := 0 + ξ₁.2 - ξ.2)]
  · simp only [map_add, map_sub, map_zero]
  all_goals simp [e, e₁]
  all_goals linarith

theorem star_mem_tup (ax : W.Ax c) (i : W.Fam) (k : ℕ) (π : Fin k → B.Form) (h : π ∈ tup W c i k) :
    (fun a => B.star (π a)) ∈ tup W c i k := by
  refine ⟨fun a => ⟨(ax.a4.star _).2.1.le.trans (h.1 a).1, (ax.a4.star _).2.2.1.le.trans (h.1 a).2⟩, ?_⟩
  simp only [(ax.a4.star _).2.1]
  exact h.2

theorem conj_dens (hS : ArtinGalois.A6.Symm) (ax : W.Ax c) (i : W.Fam) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 2 * c.y) {k : ℕ}
    (π : Fin k → B.Form) (h : π ∈ tup W c i k) (t : Fin k → ℝ) :
    conj (dens W c i σ π t) = dens W c i σ (fun a => B.star (π a)) (-t) := by
  have hθ : 2 * σ ≤ c.ϑ := by
    unfold Consts.y at hσ'
    linarith [theta_pos c]
  have h2 : |σ| ≤ 1 / 2 := by
    have : c.ϑ ≤ 1 := by
      unfold Consts.ϑ
      exact (div_le_one (by positivity)).2 (by nlinarith)
    rw [abs_of_pos hσ]; linarith
  have e : ∀ a, ((σ : ℂ) + ((-t) a : ℝ) * I) = conj ((σ : ℂ) + t a * I) := fun a => by simp
  simp only [dens, map_mul, map_prod, e]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    split
    · exact (pairFactor_cj hS ax (ξ := (π a, σ + t a * I)) (ξ₁ := (π b, σ + t b * I)) (h.1 a).1 (h.1 b).1
        (σ := σ) (by simp) (by simp) hσ.le hθ).symm
    · exact map_one _
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [ax.a5.ωcj i (π a) _ (h.1 a).1 (by simp [hσ]) (by simpa using hσ'), chi_conj]

theorem box_neg (i : W.Fam) (k : ℕ) : (fun t : Fin k → ℝ => -t) ⁻¹' box W c i k = box W c i k := by
  ext t
  simp only [box, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, Pi.neg_apply]
  exact forall_congr' fun a => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩

theorem conj_nu (hS : ArtinGalois.A6.Symm) (ax : W.Ax c) (i : W.Fam) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 2 * c.y)
    (Φ : List (Ptc B) → ℂ) : conj (W.nu c i σ Φ) = W.nu c i σ fun cf => conj (Φ (cf.map cj)) := by
  simp only [nu_eq ax, map_sum, map_mul, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal, map_ofNat]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_nbij' (fun π a => B.star (π a)) (fun π a => B.star (π a)) ?_ ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Set.Finite.coe_toFinset, Set.Finite.mem_toFinset, Finset.mem_coe] at hπ ⊢
    exact star_mem_tup ax i k π hπ
  · intro π hπ
    simp only [Set.Finite.coe_toFinset, Set.Finite.mem_toFinset, Finset.mem_coe] at hπ ⊢
    exact star_mem_tup ax i k π hπ
  · intro π _; funext a; exact (ax.a4.star _).1
  · intro π _; funext a; exact (ax.a4.star _).1
  · intro π hπ
    rw [Set.Finite.mem_toFinset] at hπ
    rw [← integral_conj]
    simp only [map_mul, conj_dens hS ax i hσ hσ' π hπ]
    rw [← (Measure.measurePreserving_neg (volume : Measure (Fin k → ℝ))).setIntegral_preimage_emb
      (Homeomorph.neg (Fin k → ℝ)).measurableEmbedding
      (fun t => dens W c i σ (fun a => B.star (π a)) t *
        conj (Φ ((List.ofFn fun a => (B.star (π a), (σ : ℂ) + t a * I)).map cj)))]
    rw [box_neg]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have e : (List.ofFn fun a => (B.star (π a), (σ : ℂ) + ((-t) a : ℝ) * I)).map cj =
        List.ofFn fun a => (π a, (σ : ℂ) + t a * I) := by
      rw [List.map_ofFn]
      congr 1
      funext a
      simp [cj, (ax.a4.star _).1]
    simp only [e]

theorem nu_congr (ax : W.Ax c) (i : W.Fam) (σ : ℝ) (Φ Ψ : List (Ptc B) → ℂ)
    (h : ∀ (k : ℕ) (π : Fin k → B.Form) (t : Fin k → ℝ), k ≤ c.R →
      Φ (List.ofFn fun a => (π a, (σ : ℂ) + t a * I)) = Ψ (List.ofFn fun a => (π a, (σ : ℂ) + t a * I))) :
    W.nu c i σ Φ = W.nu c i σ Ψ := by
  simp only [nu_eq ax]
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [h k π _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

theorem nu_sum (ax : W.Ax c) (i : W.Fam) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 2 * c.y) {J : Type} (s : Finset J)
    (a : J → ℂ) (Φ : J → List (Ptc B) → ℂ) (h : ∀ j ∈ s, ArtinGalois.MeanValueSeriesProperties.ContinuousOnLine W c i σ (Φ j)) :
    W.nu c i σ (fun cf => ∑ j ∈ s, a j * Φ j cf) = ∑ j ∈ s, a j * W.nu c i σ (Φ j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, nu_eq ax]
    simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [nu_lin ax i hσ hσ' _ _ _ (h j (Finset.mem_insert_self j s)), ih fun m hm => h m (Finset.mem_insert_of_mem hm)]
    intro k π hπ
    exact continuous_finsetSum _ fun m hm => continuous_const.mul (h m (Finset.mem_insert_of_mem hm) k π hπ)

end ArtinGaloisProofs.BiasLengthSymmetrySize
