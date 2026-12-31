import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.Defs

open Filter Topology Matrix Fintype MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {k S G ι κ σ σ' ν ν' μ τ : Type} [CommRing k] [CommRing S] [Group G] [Fintype ι] [Fintype κ] [Fintype σ] [Fintype σ'] [Fintype μ] [Fintype τ]
  [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν'] [DecidableEq ι] [DecidableEq κ] [DecidableEq σ] [DecidableEq σ'] [DecidableEq μ] [DecidableEq τ]
  {M : FiniteLengthSystem.{0} k} {o : k →+* S} {ψ : FiniteRankModule o ν} {ψ' : FiniteRankModule o ν'} {x y : M.Sub σ} {θ : Matrix κ σ S} {r r' : ℝ}
theorem evalOnModule_mul (θ' : Matrix ι κ S) (θ : Matrix κ σ S) : atS ψ (θ' * θ) = atS ψ θ' * atS ψ θ := by
  ext y x; simp [atS, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
theorem evalOnModule_intertwine_kronecker {c : Matrix ν' ν k} (h : ∀ p, c * ψ.1 p = ψ'.1 p * c) (θ : Matrix κ ι S) : oneKronecker κ c * atS ψ θ = atS ψ' θ * oneKronecker ι c := by
  ext ⟨i, q⟩ ⟨i', q'⟩
  simpa [atS, Matrix.mul_apply, Fintype.sum_prod_type, one_apply] using congrFun (congrFun (h (θ i i')) q) q'
theorem evalOnModule_map_const_eq_kronecker_one (t : Matrix κ ι k) : atS ψ (t.map o) = t ⊗ₖ (1 : Matrix ν ν k) := by ext y x; simp [atS, ψ.2]
theorem evalOnModule_mul_kronecker_apply (w : Matrix ν μ k) (y x) : (atS ψ θ * oneKronecker σ w) y x = (ψ.1 (θ y.1 x.1) * w) y.2 x.2 := by
  simp [atS, Matrix.mul_apply, Fintype.sum_prod_type, one_apply]
theorem evalOnModule_diagonal_eq_kronecker (p) : atS ψ (diagonal fun _ : ι => p) = oneKronecker ι (ψ.1 p) := by
  ext ⟨i, q⟩ ⟨i', q'⟩; by_cases h : i = i' <;> simp [atS, h]
theorem map_le_map_of_le_vanishingOnSubmodule₂ {B : σ → Prop} {t t' : Matrix κ σ k} (h : x ≤ vanishingOnSubmodule M B) (h' : ∀ i s, ¬B s → t i s = t' i s) : x.map t ≤ x.map t' := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, hz, _root_.funext fun y => Finset.sum_congr rfl fun s _ => ?_⟩
  by_cases u : B s
  · rw [show z s = 0 from mem_vanishingOnSubmodule.1 (h hz) _ u, _root_.smul_zero, _root_.smul_zero]
  · rw [h' _ _ u]
theorem length_map_sub_length_map_le (h : x ≤ y) (t : Matrix κ σ k) : lg (y.map t : M.Sub κ) - lg (x.map t : M.Sub κ) ≤ lg y - lg x := by
  linarith [length_eq_map_add_ker t x, length_eq_map_add_ker t y, sub_length_mono (inf_le_inf_right (Sub.comap t ⊥) h)]
theorem valueSubmodule_mono (h : x ≤ y) : ValueSubmodule θ x ψ ≤ ValueSubmodule θ y ψ := Sub.map_mono _ (Sub.pi_mono fun _ => h)
theorem valueSubmodule_sup : ValueSubmodule θ (x ⊔ y) ψ = ValueSubmodule θ x ψ ⊔ ValueSubmodule θ y ψ := by rw [ValueSubmodule, cpS, Sub.pi_sup, Sub.map_sup]
theorem map_copies_le_valueSubmodule (w : Matrix ν μ k) : (cpS μ x).map (atS ψ θ * oneKronecker σ w) ≤ ValueSubmodule θ x ψ := by rw [← Sub.map_map]; exact Sub.map_mono _ (copy_map_oneKronecker_le w)
namespace FamilyByValues
variable (o) in
def cst (x : M.Sub ι) : FamilyByValues ι M o := ⟨fun _ => cpS _ x, fun _ _ c _ => copy_map_oneKronecker_le c, fun _ _ _ _ _ => le_gradedPiece (copy_map_oneKronecker_le _) (by rw [kronecker_coordProjection]; exact map_coordProjection_le_vanishingOnSubmodule _)⟩
variable (F : FamilyByValues ι M o)
def map (θ : Matrix κ ι S) : FamilyByValues κ M o where
  Φ ψ := (F.Φ ψ).map (atS ψ θ)
  hom ψ ψ' c h := by rw [Sub.map_map, evalOnModule_intertwine_kronecker h, ← Sub.map_map]; exact Sub.map_mono _ (F.hom _ _ c h)
  tri ψ ψ₀ d c h := by
    rw [Sub.map_map, evalOnModule_intertwine_kronecker fun p => projection_comm_of_triangular (h p) c, ← Sub.map_map]
    exact (Sub.map_mono _ (F.tri _ _ d c h)).trans (map_gradedPiece_le_of_triangular fun _ _ => h _ _ _)
def rn (α : FiniteLengthSystem.Act G M) (g : G) : FamilyByValues ι M o where
  Φ ψ := rnR α g (F.Φ ψ)
  hom ψ ψ' c h := by rw [← Hom.app_map]; exact Hom.mono _ (F.hom _ _ c h)
  tri ψ ψ₀ d c h := by rw [← Hom.app_map, ← translate_gradedPiece]; exact Hom.mono _ (F.tri _ _ d c h)
variable (o) in
abbrev of (θ : Matrix κ σ S) (x : M.Sub σ) : FamilyByValues κ M o := (cst o x).map θ
def sup (F : μ → FamilyByValues ι M o) : FamilyByValues ι M o where
  Φ ψ := ⨆ m, (F m).Φ ψ
  hom _ _ c h := Sub.map_le_iff.2 (iSup_le fun m => Sub.map_le_iff.1 (le_iSup_of_le m ((F m).hom _ _ c h)))
  tri ψ _ d c h := Sub.map_le_iff.2 (iSup_le fun m => Sub.map_le_iff.1 (((F m).tri _ _ d c h).trans (gradedPiece_mono₂ (le_iSup (fun m => (F m).Φ ψ) m))))
def two (F' : FamilyByValues ι M o) : FamilyByValues ι M o where
  Φ ψ := F.Φ ψ ⊔ F'.Φ ψ
  hom _ _ c h := (Sub.map_sup _ _ _).trans_le (sup_le_sup (F.hom _ _ c h) (F'.hom _ _ c h))
  tri _ _ d c h := (Sub.map_sup _ _ _).trans_le (sup_le ((F.tri _ _ d c h).trans (gradedPiece_mono₂ le_sup_left)) ((F'.tri _ _ d c h).trans (gradedPiece_mono₂ le_sup_right)))
theorem le_gr (α : FiniteLengthSystem.Act G M) {ψ₀ : FiniteRankModule o ν} {d : ν → ℕ} (h : ∀ p, Tri d d (ψ.1 p) (ψ₀.1 p)) : F.Φ ψ₀ ≤ gradedTranslateSubmodule α (fun y => d y.2) (fun _ => 1) (F.Φ ψ) := by
  have a : ∀ c, pcR (fun y => d y.2) c (F.Φ ψ₀) ≤ (F.Φ ψ₀).map (oneKronecker ι (pjR k (d · = c))) := fun c => by rw [kronecker_coordProjection]; exact Sub.map_mono _ inf_le_left
  have l : gradedTranslateSubmodule α (fun y => d y.2) (fun _ => 1) (F.Φ ψ₀) ≤ F.Φ ψ₀ := iSup_le fun y => (α.one _ _).trans_le ((a (d y.2)).trans
    (F.hom ψ₀ ψ₀ _ fun p => projection_comm_of_triangular (h p) (d y.2)))
  rw [← ValLat.eq_of_le_of_val_le l (length_graded_over_ring fun _ _ _ => rfl).ge]
  exact iSup_mono fun y => Hom.mono _ ((a (d y.2)).trans (F.tri ψ ψ₀ d (d y.2) h))
theorem dup (f : ν → μ → ν') (h : ∀ m p, mx k (f · m) * ψ.1 p = ψ'.1 p * mx k (f · m)) :
    (cpS μ (F.Φ ψ)).map (mx k fun a => (a.1.1, f a.1.2 a.2)) ≤ F.Φ ψ' := pi_map_le fun m => le_trans (by rw [kronecker_one_functionMatrix]; rfl) (F.hom _ _ _ (h m))
theorem self (p) : (F.Φ ψ).map (oneKronecker ι (ψ.1 p)) ≤ F.Φ ψ := F.hom _ _ _ fun _ => by rw [← map_mul, ← map_mul, mul_comm]
theorem dom (α : FiniteLengthSystem.Act G M) {n : ℕ} {ψ' : FiniteRankModule o (Fin n × ν)} (h : ∀ f, Tri (fun y => y.1) (fun y => y.1) (ψ'.1 f) ((ψ.cp _).1 f)) :
    n * lg (F.Φ ψ) ≤ lg (F.Φ ψ') := by
  have a := sub_length_mono ((F.dup (ψ := ψ) (ψ' := ψ.cp (Fin n)) (fun q m => (m, q)) fun m p => by
    ext ⟨c', q'⟩ q; rw [mul_functionMatrix]; by_cases h : c' = m <;> simp [Matrix.mul_apply, mx, FiniteRankModule.cp, h]).trans (F.le_gr α h))
  rwa [length_graded_over_ring fun _ _ _ => rfl, length_map_of_leftInverse (transpose_indexMatrix_mul_self fun a c h => by simp only [Prod.ext_iff] at h ⊢; tauto), length_copies_eq_card_mul, Fintype.card_fin] at a
end FamilyByValues
theorem low {t : τ → S} {w : Matrix ν μ k} {L : Matrix (τ × μ) ν k} (h : L * (Matrix.of fun y (x : τ × μ) => (ψ.1 (t x.1) * w) y x.2) = 1)
    {p : σ → κ} {q : σ → τ} (i : Function.Injective fun s => (p s, q s)) : card μ * lg x ≤ lg (ValueSubmodule (rowS κ p fun s => t (q s)) x ψ) := by
  refine le_trans (le_of_eq ?_) (sub_length_mono (map_copies_le_valueSubmodule w))
  have e : atS ψ (rowS κ p fun s => t (q s)) * oneKronecker σ w = oneKronecker κ (Matrix.of fun y (x : τ × μ) => (ψ.1 (t x.1) * w) y x.2) *
      mx k fun a : σ × μ => (p a.1, q a.1, a.2) := by
    ext y a; rw [evalOnModule_mul_kronecker_apply, mul_functionMatrix]; by_cases u : y.1 = p a.1 <;> simp [rowS, u, one_apply]
  rw [e, ← Sub.map_map, length_map_of_leftInverse (s := oneKronecker κ L) (by rw [← mul_kronecker_mul, h, Matrix.one_mul, one_kronecker_one]), length_map_of_leftInverse (transpose_indexMatrix_mul_self fun a c h =>
    Prod.ext (i (Prod.ext (congrArg (·.1) h) (congrArg (·.2.1) h))) (congrArg (·.2.2) h)), length_copies_eq_card_mul]
theorem le_eps {a : ℝ} {f : ℝ → ℝ} (c : ContinuousAt f 0) (h : ∀ ε > 0, a ≤ f ε) : a ≤ f 0 :=
  ge_of_tendsto (x := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds c) (eventually_nhdsWithin_of_forall h)
theorem Dom.rk (D : Dom o) (α : FiniteLengthSystem.Act G M) [Nonempty τ] {t : τ → S} (I : Ind o t) {p : σ → κ} {q : σ → τ} (i : Function.Injective fun s => (p s, q s))
    {F : FamilyByValues ι M o} (h : ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (ψ : FiniteRankModule o ν), lg (F.Φ ψ) + lg (ValueSubmodule (rowS κ p fun s => t (q s)) x ψ) ≤ r * card ν) :
    F.Rk (r - lg x / card τ) := fun ν _ _ ψ => by
  have T : (0 : ℝ) < card τ := Nat.cast_pos.2 card_pos
  have X := sub_length_nonneg x
  refine (le_eps (f := fun ε : ℝ => (r - lg x / card τ / (1 + ε)) * card ν) (by fun_prop (disch := norm_num)) fun ε z => ?_).trans_eq (by simp)
  obtain ⟨n, m, ψ', w, L, a, l, c⟩ := D τ ν t ψ ε I z
  have A := F.dom α a
  have B := low (x := x) l i
  have E := h _ ψ'
  simp only [card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at A B E
  have H : (n + 1) * (lg x / card τ / (1 + ε) * card ν) ≤ m * lg x := by
    rw [div_div, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left c X]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < n + 1)
  linarith
theorem independentMultiplesContained_holds : IndependentMultiplesContained := fun {k S G κ σ σ' τ ν} _ _ _ _ _ _ _ _ _ {M} α {o} t θ θ' x Y B ψ ms D I z h => by
  classical
  have X := sub_length_nonneg x
  have Z := sub_length_nonneg Y
  rcases isEmpty_or_nonempty τ with _ | _
  · simp; positivity
  choose g hg e using h
  refine (le_eps (f := fun ε : ℝ => card ν * lg Y + ε * (card τ * (card ν * lg x))) (by fun_prop) fun ε p => ?_).trans_eq (by simp)
  obtain ⟨n, m, ψ', w, L, a, l, c⟩ := D τ ν t ψ ε I p
  have A : _ * lg (ValueSubmodule θ x ψ) ≤ lg (ValueSubmodule θ x ψ') := (FamilyByValues.of o θ x).dom α a
  have N := sub_length_le_card ms ((⊤ : M.Sub _).map (Matrix.of fun y (x : τ × Fin m) => (ψ'.1 (t x.1) * w) y x.2))
  rw [length_map_of_leftInverse l, length_top_eq, ms] at N
  have E := length_map_sub_length_map_le (copy_map_oneKronecker_le (x := x) (Matrix.of fun y (x : τ × Fin m) => (ψ'.1 (t x.1) * w) y x.2)) (atS ψ' θ)
  rw [length_map_of_leftInverse (s := oneKronecker σ L) (by rw [← mul_kronecker_mul, l, Matrix.one_mul, one_kronecker_one]), length_copies_eq_card_mul, length_copies_eq_card_mul, Sub.map_map] at E
  have U := (sub_length_mono (pi_map_le (t := atS ψ' θ * oneKronecker σ (Matrix.of fun y (x : τ × Fin m) => (ψ'.1 (t x.1) * w) y x.2)) (S := fun _ => x) fun s =>
    ((map_le_map_of_le_vanishingOnSubmodule₂ z fun y a u => by
      rw [of_apply, evalOnModule_mul_kronecker_apply, Matrix.mul_apply (N := g s.1)]
      have := congrArg (fun f => (ψ'.1 f * w) y.2 s.2) (e s.1 y.1 a u)
      simp only [Matrix.mul_apply (N := (g s.1).map o), map_sum, map_mul, map_apply, ψ'.2, Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_comm (t _), Matrix.mul_assoc] at this
      simp only [of_apply, evalOnModule_mul_kronecker_apply, mul_comm _ (g _ _ _), this]
      rfl).trans ((Sub.map_map _ _ _).ge.trans (Sub.map_mono _ (hg s.1)))).trans
      (le_pi_map (S := fun _ => Y) (atS ψ' θ' * oneKronecker σ' w) s.2))).trans ((length_map_le₆ _ _).trans_eq length_copies_eq_card_mul)
  simp only [card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_one] at A N E U
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < n + 1)
  have T : (0 : ℝ) ≤ card τ := Nat.cast_nonneg _
  have H : (n + 1) * lg (ValueSubmodule θ x ψ) ≤ m * lg Y + ε * ((n + 1) * card ν) * lg x := by
    nlinarith [mul_le_mul_of_nonneg_right c X, mul_le_mul_of_nonneg_right N (mul_nonneg p.le X)]
  nlinarith [mul_le_mul_of_nonneg_left H T, mul_le_mul_of_nonneg_right N Z]
theorem FamilyByValues.part {k : Type} [Field k] [CharZero k] {M : FiniteLengthSystem.{0} k} {o : k →+* S} {ψ : FiniteRankModule o ν} {ψ' : FiniteRankModule o ν'} {F : FamilyByValues ι M o} (R : F.Rk r) {s : Matrix ν' ν k} {s' : Matrix ν ν' k}
    (h : ∀ p, s * ψ.1 p = ψ'.1 p * s) (h' : ∀ p, s' * ψ'.1 p = ψ.1 p * s') (e : s * s' = 1) : r * card ν' - lg (F.Φ ψ') ≤ r * card ν - lg (F.Φ ψ) := by
  have i : (1 - s' * s) * (1 - s' * s) = 1 - s' * s := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc s, e, Matrix.one_mul, sub_self, sub_zero]
  have c : ∀ p, (1 - s' * s) * ψ.1 p = ψ.1 p * (1 - s' * s) := fun p => by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
  obtain ⟨d, a, b, ab, ba⟩ : ∃ (d : ℕ) (a : Matrix ν (Fin d) k) (b : Matrix (Fin d) ν k), a * b = 1 - s' * s ∧ b * a = 1 := by
    generalize 1 - s' * s = E at i
    let B := Module.finBasis k (LinearMap.range (toLin' E))
    refine ⟨_, LinearMap.toMatrix B (Pi.basisFun k ν) (Submodule.subtype _), LinearMap.toMatrix (Pi.basisFun k ν) B (toLin' E).rangeRestrict, ?_, ?_⟩
    · rw [← LinearMap.toMatrix_comp, LinearMap.toMatrix_eq_toMatrix']; exact LinearMap.toMatrix'_toLin' E
    · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id B]
      refine congrArg _ (LinearMap.ext fun ⟨_, v, rfl⟩ => Subtype.ext ?_)
      change toLin' E (toLin' E v) = toLin' E v
      rw [← toLin'_mul_apply, i]
  have H : ∀ p, b * ψ.1 p = b * ψ.1 p * a * b := fun p => by
    rw [Matrix.mul_assoc, ab, Matrix.mul_assoc, ← c, ← ab, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ba, Matrix.one_mul]
  let χ : FiniteRankModule o (Fin d) := ⟨{ toFun := fun p => b * ψ.1 p * a, map_one' := by simp [ba]
                                           map_mul' := fun p q => by rw [map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← H]
                                           map_zero' := by simp, map_add' := fun p q => by simp [Matrix.mul_add, Matrix.add_mul] }, fun r => by simp [ψ.2, ba]⟩
  have n : (d : ℝ) + card ν' = card ν := by
    have := congrArg trace ab
    rw [trace_mul_comm, ba, trace_sub, trace_mul_comm, e, trace_one, trace_one, trace_one, Fintype.card_fin, eq_sub_iff_add_eq] at this
    exact_mod_cast this
  have l := sub_length_mono (sub_map_add_le_sup (oneKronecker ι a * oneKronecker ι b) (oneKronecker ι s' * oneKronecker ι s) (F.Φ ψ))
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← kronecker_add, ab, sub_add_cancel, Matrix.one_mul, one_kronecker_one, Sub.map_one, ← ab,
    ← Matrix.one_mul (1 : Matrix ι ι k), mul_kronecker_mul, mul_kronecker_mul, ← Sub.map_map, ← Sub.map_map] at l
  have u := (l.trans (sub_length_sup_le _ _)).trans (add_le_add ((length_map_le₆ _ _).trans ((sub_length_mono (F.hom ψ χ b H)).trans (R _ χ)))
    ((length_map_le₆ _ _).trans (sub_length_mono (F.hom _ _ s h))))
  rw [Fintype.card_fin] at u
  rw [← n]; linarith

end TranscendenceDegreeOne.E
