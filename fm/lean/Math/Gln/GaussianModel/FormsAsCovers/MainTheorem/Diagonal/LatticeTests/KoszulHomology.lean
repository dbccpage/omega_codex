import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.LatticeRounding
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Inverse.KoszulHomology.FreeComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Infinity.True.Inverse.Down Finset
open CochainComplex (mappingCone)
open scoped ENNReal NNReal

variable {R : Type} [Ring R] [BigLength R] {r : ℕ} {K L T : GradedComplex (spaceDeg r) R} {M N : GrMod (spaceDeg r) (ModuleCat.{0} R)} {a j : ℤ} {c : ℝ≥0∞}
  {l : List (Subring.center (MvPolynomial (Fin (r + 1)) ℤ))}

attribute [local instance] HasDerivedCategory.standard

local notation "𝐃" => Functor.obj DerivedCategory.Q
local notation "𝐱" => all (plain r)

abbrev one {C : Type*} [Category C] [Abelian C] := HomologicalComplex.single C (.up ℤ) 0

theorem kl_quasiIso (f : K ⟶ L) [QuasiIso f] : kl l K = kl l L := funext₂ fun _ _ => (tri_cone f).kl_eq fun _ => kl_eq_zero fun _ _ _ _ _ _ => gradedHomologyLength_cone_eq_zero inferInstance

theorem kl_derived (e : 𝐃 K ≅ 𝐃 L) : kl l K = kl l L := by
  obtain ⟨X, s, i, g, h⟩ := DerivedCategory.right_fac e.hom
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).1 i
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ g).1 ((IsIso.eq_inv_comp _).1 h ▸ inferInstance)
  exact (kl_quasiIso s).symm.trans (kl_quasiIso g)

theorem exists_strict_cone (t : IsExt (𝐃 K) (𝐃 L) (𝐃 T)) : ∃ (X : _) (g : X ⟶ L), ∀ l, kl l X = kl l K ∧ kl l (mappingCone g) = kl l T := by
  obtain ⟨f, _, t⟩ := t
  obtain ⟨X, s, i, g, rfl⟩ := DerivedCategory.right_fac f
  exact ⟨X, g, fun _ => ⟨kl_derived (asIso (DerivedCategory.Q.map s)), kl_derived ((Serre.isTri_cone g).coneIso.symm ≪≫
    Descent.coneCongr (asIso (DerivedCategory.Q.map s)).symm (.refl _) (by simp) ≪≫ t.coneIso)⟩⟩

theorem kl_ext (t : IsExt (𝐃 K) (𝐃 L) (𝐃 T)) (l a j) :
    kl l L a j ≤ kl l K a j + kl l T a j ∧ kl l T a j ≤ kl l L a j + kl l K a (j + 1) ∧ kl l K a (j + 1) ≤ kl l T a j + kl l L a (j + 1) := by
  obtain ⟨X, g, e⟩ := exists_strict_cone t
  simpa only [e] using (tri_cone g).le l a j

variable (l) in
def total (K : GradedComplex (spaceDeg r) R) (a : ℤ) : ℝ≥0∞ := ∑' j, kl l K a j

theorem le_total (j) : kl l K a j ≤ total l K a := ENNReal.le_tsum j

theorem total_succ : ∑' j, kl l K a (j + 1) = total l K a := (Equiv.addRight 1).tsum_eq _

theorem total_ext (t : IsExt (𝐃 K) (𝐃 L) (𝐃 T)) (l a) :
    total l L a ≤ total l K a + total l T a ∧ total l T a ≤ total l L a + total l K a ∧ total l K a ≤ total l T a + total l L a := by
  have h := kl_ext t l a
  simpa only [ENNReal.tsum_add, total_succ] using! And.intro (ENNReal.tsum_le_tsum (h · |>.1)) (And.intro (ENNReal.tsum_le_tsum (h · |>.2.1)) (ENNReal.tsum_le_tsum (h · |>.2.2)))

theorem total_le (h : ∀ b, a - l.length ≤ b → b ≤ a → total [] K b ≤ c) : total l K a ≤ 2 ^ l.length * c := by
  induction l generalizing K c with
  | nil => simpa using h a
  | cons y l ih =>
    simp only [List.length_cons] at h ⊢
    refine (ih (K := koszul y K) (c := c + c) fun b p q => ?_).trans_eq (by ring)
    refine (ENNReal.tsum_le_tsum fun j => (gradedHomologyLength_koszul_le y K b j).2).trans ?_
    rw [ENNReal.tsum_add]; exact add_le_add (h b (by omega) q) ((total_succ (l := [])).trans_le (h _ (by omega) (by omega)))

theorem rl_add_le_kl_add (h : ∀ b, a < b → ∀ k, rl K b k ≤ c) : rl K a j + c ≤ kl l K (a + l.length) (j - l.length) + 2 ^ l.length * c := by
  induction l generalizing K c a j with
  | nil => simp [kl]
  | cons y l ih =>
    have step : rl _ _ _ ≤ rl (koszul y K) _ _ + rl _ _ _ := (tri_cone (twistMulComplexHom y K)).le_left [] (a + 1) j
    rw [gradedHomologyLength_twist, add_sub_cancel_right] at step
    grw [step, h (a + 1) (by simp), add_assoc, ih (K := koszul y K) (c := c + c) fun b p k => (gradedHomologyLength_koszul_le y K b k).2.trans (add_le_add (h _ (by omega) _) (h _ (by omega) _))]
    exact le_of_eq (by simp only [kl, List.length_cons]; push_cast; ring_nf)

theorem rl_one_obj_eq_ite : rl (one.obj M) a j = if j = 0 then elen (M.obj a) else 0 := by
  rw [gradedHomologyLength_eq_elength_part]
  split_ifs with h
  exacts [h ▸ objectLength_congr ((singleIso _ R a).app M), elength_zero (isZero_HP_single h)]

theorem total_one : total [] (one.obj M) a = elen (M.obj a) := by simp [total, kl, rl_one_obj_eq_ite]

theorem length_all : (𝐱).length = r + 1 := List.length_ofFn

theorem kl_one (h : 0 < j ∨ j + (r + 1) < 0) : kl 𝐱 (one.obj M) a j = 0 := kl_eq_zero fun _ _ _ _ _ l => by
  rw [length_all] at l; exact rl_one_obj_eq_ite.trans (ite_eq_right (by omega))

theorem ext_one {S : ShortComplex (GrMod (spaceDeg r) (ModuleCat.{0} R))} (h : S.ShortExact) : IsExt (𝐃 (one.obj S.X₁)) (𝐃 (one.obj S.X₂)) (𝐃 (one.obj S.X₃)) :=
  (Serre.isTri_Q (h.map_of_exact one)).isExt

theorem exists_quotient (f : M ⟶ N) (i : ∀ a, Function.Injective (f.app a)) :
    ∃ C, IsExt (𝐃 (one.obj M)) (𝐃 (one.obj N)) (𝐃 (one.obj C)) ∧ ∀ a, elen (C.obj a) = Grand.ParametrisedFamilies.gauge R ⊤ (f.app a).hom.range := by
  have : Mono f := (GrMod.mono_iff f).2 fun a => (ModuleCat.mono_iff_injective _).2 (i a)
  refine ⟨_, ext_one (S := .mk f (cokernel.π f) (by simp)) { exact := ShortComplex.exact_cokernel _ }, fun a => ?_⟩
  rw [← QuaternionForms.Gauge.top_bot_quotient, Grand.ParametrisedFamilies.gauge_bot]
  exact objectLength_congr (PreservesCokernel.iso (GrMod.eval _ _ a) f ≪≫ ModuleCat.cokernelIsoRangeQuotient _ ≪≫ Submodule.topEquiv.toModuleIso.symm)

theorem exists_first (low : ∀ a < 0, ∀ j, rl L a j = 0) (k : ℕ) :
    ∃ K T, IsExt (𝐃 K) (𝐃 L) (𝐃 T) ∧ (∀ a ≥ (k : ℤ), ∀ j, kl 𝐱 K a j = 0) ∧ ∀ a < (k : ℤ), ∀ j, rl T a j = 0 := by
  have step {T F T' : GradedComplex (spaceDeg r) R} : Tri F T T' → IsExt (𝐃 F) (𝐃 T) (𝐃 T')
    | ⟨f, ⟨e⟩⟩ => (Serre.isTri_cone f).isExt.of_iso (.refl _) (.refl _) (Functor.mapIso _ e.symm)
  induction k with
  | zero =>
    obtain ⟨F, T, t, x, y, z⟩ := exists_free (-1) L
    refine ⟨F, T, step t, fun a l => z a (by omega), fun a l j => ?_⟩
    obtain rfl | l : a = -1 ∨ a < -1 := by omega
    exacts [x j, by simpa [kl, y a l, low a (by omega)] using (t.le [] a j).2.1]
  | succ k ih =>
    obtain ⟨K, T, e, u, v⟩ := ih
    obtain ⟨F, T', t, x, y, z⟩ := exists_free k T
    obtain ⟨W, p, q⟩ := e.assoc' (step t)
    have i := (DerivedCategory.Q.objObjPreimageIso W).symm
    refine ⟨_, T', q.of_iso i (.refl _) (.refl _), fun a l j => ?_, fun a l j => ?_⟩
    · simpa [u a (by omega), z a (by omega)] using (kl_ext (p.of_iso (.refl _) i (.refl _)) 𝐱 a j).1
    obtain rfl | l : a = k ∨ a < k := by omega
    exacts [x j, by simpa [kl, y a l, v a l] using (t.le [] a j).2.1]

theorem exists_finite {b : ℕ} (low : ∀ a < 0, elen (M.obj a) = 0) (fin : ∀ a ≤ (r : ℤ), elen (M.obj a) ≠ ∞) (h : ∀ a : ℤ, r < a → a ≤ b → total 𝐱 (one.obj M) a ≤ c) :
    ∃ (K : _) (u : K ⟶ one.obj M), isFin _ (((space r).Q R).obj K) ∧ ∀ n ≤ b, (∀ j, (((space r).Q R).obj K).hl n j = rl K n j) ∧
      total [] (mappingCone u) n ≤ (b + 1) ^ (r + 2) * c := by
  have low a (l : a < 0) j : rl (one.obj M) a j = 0 := by simp [rl_one_obj_eq_ite, low a l]
  obtain ⟨K, T, t, x, y⟩ := exists_first low (r + 1)
  obtain ⟨K, u, e⟩ := exists_strict_cone t
  rw [← (e _).1] at x
  rw [← show rl _ = rl T from (e []).2] at y
  have same (n : ℕ) j : (((space r).Q R).obj K).hl n j = rl K n j := cohomologyLength_eq_gradedHomologyLength_of_koszul (plain r) fun _ l _ _ => x _ (by omega) _
  refine ⟨K, u, Grand.GradedComplexes.isFin_of_homologyLength_lt_top fun n l => ?_, fun n l => ⟨same n, ?_⟩⟩
  · have : (((space r).Q R).obj K).hl (n • (space r).h) = fun j => if j = 0 then elen (M.obj n) else 0 := funext fun j => by
      rw [show n • (space r).h = n from nsmul_one n, same, ← rl_one_obj_eq_ite]; exact (tri_cone u).kl_eq (l := []) (y n (by omega))
    rw [this, finiteSupportSum, ite_eq_left ⟨0, by simp +contextual⟩]; simpa using (fin n (by omega)).lt_top
  have zero {a : ℤ} (l : a ≤ r) j : kl 𝐱 (mappingCone u) a j = 0 := kl_eq_zero fun _ _ _ _ _ _ => y _ (by omega) _
  have le j := gradedHomologyLength_le_pow_mul (l := 𝐱) (K := mappingCone u) (b := b) (a := n) (j := j) (c := ∑ a ∈ range (b + 1), kl 𝐱 (mappingCone u) a j) (fun a l => y a (by omega))
    (fun a k => by
      obtain p | p := lt_or_ge a 0
      · simp [zero (show a ≤ r by omega)]
      lift a to ℕ using p
      exact single_le_sum (f := fun a : ℕ => kl 𝐱 (mappingCone u) a j) (by simp) (mem_range.2 (by omega))) (by omega)
  refine (ENNReal.tsum_le_tsum le).trans ?_
  grw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (by simp), sum_le_card_nsmul _ _ c fun a m => ?_]
  · simp [length_all, pow_succ, mul_assoc]
  obtain p | p := le_or_gt (a : ℤ) r
  · simp [zero p]
  exact (tsum_congr fun j => (tri_cone u).kl_cone (x a (by omega))).trans_le (h a p (by grind))

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
