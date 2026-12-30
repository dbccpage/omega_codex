import Gln.GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.NearlyExactCohomology
import Gln.GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.Defs
import Gln.GaussianModel.FormsAsCovers.GenericFibre.Band.OrdinaryCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Test
open CategoryTheory Limits Filter Topology Finset RamanujanBound Rational Bands
open FormsAsCovers.Shear.Good (Short)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} {g : G}
  {C : Type*} [Category C] [Abelian C] {T : Set G} {M N X Y : GrMod 𝒜 C} {b m n : ℕ} {L : ℝ} {t : GrMod 𝒜 C → ℝ}

attribute [local instance] Abelian.hasFiniteBiproducts

variable (T N) in
inductive Twisted : GrMod 𝒜 C → Prop
  | self : Twisted N
  | twist {M a} : Twisted M → a ∈ T → Twisted (M.twist a)

variable (T N) in
inductive Copies : ℕ → GrMod 𝒜 C → Prop
  | zero {M : GrMod 𝒜 C} : IsZero M → Copies 0 M
  | one {M : GrMod 𝒜 C} : Twisted T N M → Copies 1 M
  | sum {m n : ℕ} {X Y : GrMod 𝒜 C} : Copies m X → Copies n Y → Copies (m + n) (X ⊞ Y)
  | iso {n : ℕ} {X Y : GrMod 𝒜 C} : Copies n X → (Y ≅ X) → Copies n Y

theorem Copies.twist (h : Copies T N n M) {a} (mem : a ∈ T) : Copies T N n ((GrMod.twistF 𝒜 C a).obj M) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (GrMod.twistF 𝒜 C a)
  induction h with
  | zero z => exact .zero (Functor.map_isZero _ z)
  | one h => exact .one (h.twist mem)
  | sum _ _ x y => exact (x.sum y).iso (Functor.mapBiprod ..)
  | iso _ e x => exact x.iso (Functor.mapIso _ e)

def finIso {D : Type*} [Category D] [Preadditive D] [HasFiniteBiproducts D] [HasBinaryBiproducts D] (f : Fin (m + 1) → D) : ⨁ f ≅ (⨁ fun i : Fin m => f i.succ) ⊞ f 0 :=
  ⟨biprod.lift (biproduct.lift (biproduct.π f ·.succ)) (biproduct.π f 0), biprod.desc (biproduct.desc (biproduct.ι f ·.succ)) (biproduct.ι f 0),
    by rw [← biproduct.total, Fin.sum_univ_succ, biprod.lift_desc, biproduct.lift_desc]; exact add_comm .., by
      refine biprod.hom_ext' _ _ (biproduct.hom_ext' _ _ fun i => ?_) ?_ <;> refine biprod.hom_ext _ _ (biproduct.hom_ext _ _ fun j => ?_) ?_ <;>
        simp [biproduct.ι_π, eq_comm (a := (0 : Fin _))]⟩

theorem Copies.biproduct {ι : Type} [Fintype ι] {f : ι → GrMod 𝒜 C} (h : ∀ i, Copies T N n (f i)) : Copies T N (n * Fintype.card ι) (⨁ f) := by
  suffices ∀ m (f : Fin m → GrMod 𝒜 C), (∀ i, Copies T N n (f i)) → Copies T N (n * m) (⨁ f) from
    (this _ (f ∘ (Fintype.equivFin ι).symm) fun _ => h _).iso (biproduct.reindex _ f).symm
  intro m f h
  induction m with
  | zero => exact .zero ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ nofun))
  | succ m ih =>
    exact ((ih (f ·.succ) fun _ => h _).sum (h 0)).iso (finIso f)

def count : Ordinary 𝒜 → (ℤ → ℕ) → ℤ → ℕ
  | [], n => n
  | x :: V, n => count V fun j => n (j + 1) * Fintype.card x.left.ι + n j * Fintype.card x.right.ι

def euler (V : Ordinary 𝒜) (o : ℤ) : ℝ := (-1) ^ o * altSum fun j => count V (Pi.single 0 1) j

theorem finite_count (V : Ordinary 𝒜) {n : ℤ → ℕ} (h : n.support.Finite) : (count V n).support.Finite := by
  induction V generalizing n with
  | nil => exact h
  | cons x V ih => exact ih (((h.preimage (add_left_injective 1).injOn).union h).subset fun j => by contrapose; simp +contextual)

theorem copies_product {V : Ordinary 𝒜} (mem : ∀ x ∈ V, (∀ i, (x.left.X i).g ∈ T) ∧ ∀ i, (x.right.X i).g ∈ T) {K : CochainComplex (GrMod 𝒜 C) ℤ}
    {n : ℤ → ℕ} (h : ∀ j, Copies T N (n j) (K.X j)) : ∀ j, Copies T N (count V n j) (((product C V).obj K).X j) := by
  induction V generalizing K n with
  | nil => exact h
  | cons x V ih =>
    rw [List.forall_mem_cons] at mem
    have k (A : Mat_ (Deg 𝒜)) (m : ∀ i, (A.X i).g ∈ T) (j) : Copies T N (n j * Fintype.card A.ι) (((onValues 𝒜 C).obj A).obj (K.X j)) :=
      (Copies.biproduct fun i => (h j).twist (m i)).iso (((evaluation _ _).obj (K.X j)).mapBiproduct fun i => (twisting 𝒜 C).obj (A.X i))
    exact ih mem.2 fun j => ((k _ mem.1.1 (j + 1)).sum (k _ mem.1.2 j)).iso
      (HomologicalComplex.homotopyCofiber.XIsoBiprod ((((onValues 𝒜 C).map x.hom).mapHomologicalComplex _).app K) j (j + 1) rfl)

variable [SemiLength C] {R : Type} [Ring R] [BigLength R] {U : C ⥤ ModuleCat.{0} R} [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  (hU : ∀ X, elen (U.obj X) = .ofReal (len X))
include hU

theorem Copies.defect {a} (h : Copies T N n M) (z : ∀ M, Twisted T N M → koszulHomologyLength 𝔸 g M a = 0) :
    Sheaf.defect 𝔸 (M.map U) (deg 𝔸 g a) (deg 𝔸 g (a + 1)) (deg 𝔸 g (a + 1 + 1)) = 0 := by
  induction h with
  | zero z => simpa using defect_le_part (X := GrMod.map _ U) (ε := 0) fun _ => part_le_two_pow_mul_elength.trans (mul_eq_zero_of_right _
      ((hU _).trans (ENNReal.ofReal_eq_zero.2 (len_of_isZero ((GrMod.eval 𝒜 C (deg 𝔸 g (a + 1))).map_isZero z)).le))).le
  | one h => rw [defect_map hU, z _ h, ENNReal.ofReal_zero]
  | @sum _ _ X Y _ _ x y => simpa using defect_le_part fun _ =>
      (part_mid ((Short.biprod X Y).map (GrMod.mapCoefficientsFunctor 𝒜 U))).trans (add_le_add (part_le_defect.trans y.le) (part_le_defect.trans x.le))
  | iso _ e x => rwa [defect_map hU, koszulHomologyLength_congr e.hom fun _ _ => (GrMod.eval 𝒜 C _).map_isIso e.hom, ← defect_map hU]

omit hU

variable (𝔸 g) in
def size (n : ℕ) (M : GrMod 𝒜 C) : ℝ := ∑ a ∈ Icc (-n : ℤ) n, len (M.obj (deg 𝔸 g a))

namespace IsRowTest
variable (h : IsRowTest 𝔸 g b L t)
include h

theorem copies (c : Copies T N n M) (e : ∀ M, Twisted T N M → t M = t N) : t M = n * t N ∧ (n = 0 → IsZero M) := by
  let := rowLength 𝔸 g C b
  induction c with
  | zero z => simp [h.wild.zero z, z]
  | one k => simp [e _ k]
  | sum _ _ x y => simp +contextual [h.sum, x.1, y.1, x.2, y.2, add_mul]
  | iso _ e x => exact ⟨(h.wild.congr e).trans x.1, fun z => (x.2 z).of_iso e⟩

include hU

theorem abs_euler_le (K : CochainComplex (GrMod 𝒜 C) ℤ) (o : ℤ) (fin : {j | ¬ IsZero (K.X j)}.Finite) {η : ℝ}
    (reg : ∀ j, ∀ a : ℤ, |a| ≤ b + r + 4 → Sheaf.defect 𝔸 ((K.X j).map U) (deg 𝔸 g a) (deg 𝔸 g (a + 1)) (deg 𝔸 g (a + 1 + 1)) = 0)
    (small : ∀ s : Finset ℤ, o ∉ s → ∑ j ∈ s, size 𝔸 g (b + r + 5) (K.homology j) ≤ η) :
    |altSum (t <| K.X ·) - (-1) ^ o * t (K.homology o)| ≤ L * (4 * #(Icc (-b : ℤ) b) * loss r * #(Icc (-(r + 3) : ℤ) (r + 3)) + 1) * η := by
  let := rowLength 𝔸 g C b
  have := h.1
  choose I first second using exists_boundaries K
  let s (j) := if j ≠ o then size 𝔸 g (b + r + 5) (K.homology j) else 0
  have pos (j) : 0 ≤ s j := ite_nonneg (sum_nonneg fun _ _ => len_nonneg _) le_rfl
  have total (F : Finset ℤ) (m) : ∑ j ∈ F, s (j + m) ≤ η := by
    rw [← sum_image (add_left_injective m).injOn, ← sum_filter]; exact small _ (by simp)
  let e (j) := #(Icc (-b : ℤ) b) * (loss r * ∑ m ∈ Icc (-(r + 3) : ℤ) (r + 3), s (j + m))
  have flaws (j X) (k : X = K.cycles j ∨ X = I j ∨ X = K.homology j) : ∑ a ∈ Icc (-b : ℤ) b, koszulHomologyLength 𝔸 g X a ≤ e j := by
    refine (sum_le_card_nsmul _ _ _ fun a m => ?_).trans_eq (nsmul_eq_mul ..)
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (sum_nonneg fun _ _ => pos _)), ← defect_map hU, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
    rw [mem_Icc] at m
    refine defect_le (o := o) (j := j) (Z := fun j => (K.cycles j).map U) (H := fun j => (K.homology j).map U) (fun j => (first j).map (GrMod.mapCoefficientsFunctor 𝒜 U))
      (fun j => (second j).map (GrMod.mapCoefficientsFunctor 𝒜 U)) (fun j n ⟨_, _⟩ => reg j n (abs_le.2 (by omega))) (fun i ⟨_, _⟩ z n ⟨_, _⟩ => (hU _).trans_le ?_)
      (by obtain rfl | rfl | rfl := k; exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)])
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (single_le_sum (a := i - j) (fun _ _ => pos _) (mem_Icc.2 (by omega))))
    rw [add_sub_cancel, show s i = _ from ite_eq_left z]
    exact single_le_sum (f := fun a => len ((K.homology i).obj (deg 𝔸 g a))) (fun _ _ => len_nonneg _) (mem_Icc.2 (by omega))
  have sums (F : Finset ℤ) (n) : ∑ j ∈ F, e (j + n) ≤ #(Icc (-b : ℤ) b) * (loss r * (#(Icc (-(r + 3) : ℤ) (r + 3)) * η)) := by
    simp only [e, ← mul_sum, add_assoc]; gcongr
    rw [sum_comm]; exact (sum_le_card_nsmul _ _ _ fun _ _ => total ..).trans_eq (nsmul_eq_mul ..)
  have rest (j) : |t (K.homology j) - if j = o then t (K.homology o) else 0| ≤ L * s j := by
    obtain rfl | z := eq_or_ne j o
    · simp [s]
    have := h.wild.near (0 : K.homology j ⟶ ⊥_ _)
    rw [h.wild.zero initialIsInitial.isZero, isoError_eq, len_of_isZero initialIsInitial.isZero, RamanujanBound.rank_zero] at this
    simp only [s, z, ite_false, ite_eq_left z, add_zero, mul_zero, sub_zero] at this ⊢
    exact this.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) (by omega)) fun _ _ _ => len_nonneg _) h.1)
  let err (j) := t (K.X j) - (if j = o then t (K.homology o) else 0) - t (I j) - t (I (j + -1))
  have le (j) : |err j| ≤ L * (3 * e (j + 0) + e (j + -1) + s (j + 0)) := by
    have s : Short (I (j + -1)) (K.cycles j) (K.homology j) := by simpa using second (j + -1)
    have x := h.sub (first j); have y := h.sub s; have z := abs_le.1 (rest j)
    have p (j) : 0 ≤ e j := (sum_nonneg fun _ _ => koszulHomologyLength_nonneg).trans (flaws j _ (.inl rfl))
    simp only [sum_add_distrib, add_zero, err] at x y ⊢
    exact abs_le.2 ⟨by linear_combination h.super (first j) + h.super s + z.1 + L * (3 * p j + p (j + -1)), by
      linear_combination x + y + z.2 + L * (flaws j _ (.inl rfl) + flaws j _ (.inr (.inl rfl)) + flaws j _ (.inr (.inr rfl)) +
        flaws (j + -1) _ (.inr (.inl rfl)))⟩
  have zero (j) (z : IsZero (K.X j)) : t (I j) = 0 := have ⟨_, p, _, s⟩ := first j; have := s.epi_g; h.wild.zero (z.of_epi p)
  obtain ⟨F, mem, out⟩ : ∃ F : Finset ℤ, o ∈ F ∧ ∀ j ∉ F, IsZero (K.X j) ∧ IsZero (K.X (j + -1)) :=
    ⟨insert o (fin.union (fin.preimage (add_left_injective (-1)).injOn)).toFinset, by simp +contextual⟩
  have shift := altSum_shift (t <| I ·) (-1)
  rw [altSum_eq_sum fun j m => zero _ (out j m).2, altSum_eq_sum fun j m => zero _ (out j m).1] at shift
  rw [show altSum _ - _ = ∑ j ∈ F, (-1) ^ j * err j by
    simp [altSum_eq_sum fun j m => h.wild.zero (out j m).1, err, mul_sub, mem, shift]]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _ => le_of_eq_of_le (by simp) (le j)).trans ?_)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum]
  linear_combination L * (3 * sums F 0 + sums F (-1) + total F 0)

theorem tendsto_plain {I : Type*} {l : Filter I} {V : I → Ordinary 𝒜} {w η : I → ℝ} {o : ℤ} {c : ℝ}
    (mem : ∀ i, ∀ x ∈ V i, (∀ i, (x.left.X i).g ∈ T) ∧ ∀ i, (x.right.X i).g ∈ T) (pos : ∀ i, 0 ≤ w i)
    (same : ∀ M, Twisted T N M → t M = t N) (reg : ∀ a : ℤ, |a| ≤ b + r + 4 → ∀ M, Twisted T N M → koszulHomologyLength 𝔸 g M a = 0)
    (small : ∀ i (s : Finset ℤ), o ∉ s → w i * ∑ j ∈ s, size 𝔸 g (b + r + 5) ((plain C (V i) j).obj N) ≤ η i) (pure : Tendsto η l (𝓝 0))
    (rank : Tendsto (fun i => w i * euler (V i) o) l (𝓝 c)) : Tendsto (fun i => w i * t ((plain C (V i) o).obj N)) l (𝓝 (c * t N)) := by
  refine (rank.mul_const (t N)).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    ((pure.const_mul (L * (4 * #(Icc (-b : ℤ) b) * loss r * #(Icc (-(r + 3) : ℤ) (r + 3)) + 1))).trans_eq (by rw [mul_zero])))
  obtain z | p := (pos i).eq_or_lt
  · have := h.1; have : 0 ≤ η i := by simpa using small i ∅
    rw [← z, zero_mul, zero_mul, zero_mul, dist_self]; positivity
  have k := copies_product (N := N) (mem i) (K := (HomologicalComplex.single _ (.up ℤ) 0).obj N) (n := Pi.single 0 1) fun j => by
    obtain rfl | z := eq_or_ne j 0
    · exact (Copies.one .self).iso (HomologicalComplex.singleObjXSelf ..)
    rw [Pi.single_eq_of_ne z]; exact .zero (HomologicalComplex.isZero_single_obj_X _ _ _ _ z)
  have le := h.abs_euler_le hU _ o ((finite_count (V i) ((Set.finite_singleton 0).subset Pi.support_single_subset)).subset
    fun j => mt (h.copies (k j) same).2) (fun j a m => (k j).defect hU (reg a m)) fun s m => (le_div_iff₀' p).2 (small i s m)
  simp only [fun j => (h.copies (k j) same).1, mul_comm _ (t N), altSum_const_mul] at le
  rw [Real.dist_eq, mul_assoc, ← mul_sub, abs_mul, abs_of_pos p, ← le_div_iff₀' p, mul_div_assoc, euler]
  refine le_of_eq_of_le ?_ le
  change |_ - t (((product C (V i)).obj ((HomologicalComplex.single _ (.up ℤ) 0).obj N)).homology o)| = _
  obtain e | e := o.even_or_odd <;> rw [e.neg_one_zpow, abs_eq_abs]
  exacts [.inl (by ring), .inr (by ring)]

end IsRowTest
end FormsAsCovers.GenericFibreTheory.Test
