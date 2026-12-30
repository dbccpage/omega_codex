import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.CharacteristicClass.ClassifyingMap
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.CharacteristicClass.StepFunctionMoments
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.CharacteristicClass.GeneratingSections
noncomputable section
namespace ArtinAllFields.ComplexKTheory.Flat
open CategoryTheory Simplicial ArtinAllFields.Tr RealisationPoints Bary Moment Frame ComplexConjugate

variable {Γ : Type} [Group Γ] (χ : Γ →* ℂ)

theorem exists_sec : ∃ m : ℕ → SSet.toTop.obj (B Γ) → ℂ,
    ∀ n (x : (B Γ) _⦋n⦌) t, ∃ γ, ∀ k, m k (pt x t) = χ γ * stepFunctionMoment k (fun i => χ (edge x i)) t := by
  let S : Setoid (ℕ → ℂ) := ⟨fun a b => ∃ γ, ∀ k, a k = χ γ * b k, fun _ => ⟨1, by simp⟩,
    fun ⟨γ, h⟩ => ⟨γ⁻¹, fun k => by rw [h, ← mul_assoc, ← map_mul]; simp⟩,
    fun ⟨γ, h⟩ ⟨δ, h'⟩ => ⟨γ * δ, fun k => by rw [h, h', map_mul, mul_assoc]⟩⟩
  obtain ⟨g, hg⟩ := exists_desc (X := B Γ) (T := _root_.Quotient S) (fun n x t => Quotient.mk S fun k => stepFunctionMoment k (fun i => χ (edge x i)) t)
    (fun n x => by exact continuous_quot_mk.comp (continuous_pi fun k => continuous_moment₂ k _))
    fun m n f x t => Eq.symm (_root_.Quotient.sound ⟨edge x (f 0), fun k => stepFunctionMoment_map t k f fun i => by rw [← map_mul, edge_res]⟩)
  exact ⟨fun k q => (g q).out k, fun n x t => Quotient.exact ((Quotient.out_eq _).trans (hg n x t))⟩

def sec : ℕ → SSet.toTop.obj (B Γ) → ℂ := (exists_sec χ).choose

theorem sec_pt {n} (x : (B Γ) _⦋n⦌) (t) : ∃ γ, ∀ k, sec χ k (pt x t) = χ γ * stepFunctionMoment k (fun i => χ (edge x i)) t :=
  (exists_sec χ).choose_spec ..

theorem char_ne (γ : Γ) : χ γ ≠ 0 := ((Group.isUnit γ).map χ).ne_zero

theorem sec_bary {ι : Type} [Fintype ι] [LinearOrder ι] (δ : ι → Γ) (t) :
    ∃ γ, ∀ k, sec χ k (bary δ t) = χ γ * stepFunctionMoment k (fun i => χ (δ i)) t := by
  obtain ⟨n, e, s, -, -, rfl⟩ := exists_interior t
  obtain ⟨γ, h⟩ := sec_pt χ (homogeneousSimplex (δ ∘ e)) s
  refine ⟨γ * (δ (e 0))⁻¹, fun k => ?_⟩
  rw [bary_eq, h, stepFunctionMoment_map s k e (v := fun i => χ (edge (homogeneousSimplex (δ ∘ e)) i)) (c := χ (δ (e 0))), ← mul_assoc, ← map_mul,
    inv_mul_cancel_right]
  intro i; rw [← map_mul, edge, arrow_smp_eq_mul_inv]; simp

theorem sec_ne (q) : ∃ k, sec χ k q ≠ 0 := by
  obtain ⟨n, x, t, rfl⟩ := exists_pt q
  obtain ⟨γ, h⟩ := sec_pt χ x t
  obtain ⟨k, -, hk⟩ := exists_moment_ne_zero t _ fun i => char_ne χ (edge x i)
  exact ⟨k, h k ▸ mul_ne_zero (char_ne χ γ) hk⟩

theorem sec_ne_of_skeleton {G G' : Type} [Group G] [Group G'] (s : G →* Γ) (r : G →* G') (hr : ∀ g, r g = 1 → χ (s g) = 1) {n d : ℕ}
    (x : (B G) _⦋n⦌) (hx : (ClassifyingSpaceMap r).app _ x ∈ ((B G').skeleton d).obj _) (t) : ∃ k ≤ d, sec χ k (pt ((ClassifyingSpaceMap s).app _ x) t) ≠ 0 := by
  obtain ⟨m, hm, y, f, hf⟩ : ∃ m < d, ∃ (y : (B G') _⦋m⦌) (f : Fin (n + 1) →o _), res f y = (ClassifyingSpaceMap r).app _ x := by
    have hx : (ClassifyingSpaceMap r).app _ x ∈ (⨆ (i : Fin d) (x : (B G').nonDegenerate i), SSet.Subcomplex.ofSimplex x.1).obj _ := hx
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    obtain ⟨m, y, f, hf⟩ := hx
    exact ⟨m, m.2, y.1, f.unop.toOrderHom, hf⟩
  have h1 (i j) (h : f i = f j) : χ (s (edge x i)) = χ (s (edge x j)) := by
    have := edge_res f y i
    rw [h, ← edge_res f y j, mul_left_inj, hf, edge_map, edge_map] at this
    rw [← div_mul_cancel (edge x i) (edge x j), map_mul, map_mul, hr _ (by simp [this]), one_mul]
  obtain ⟨k, hk, h2⟩ := exists_moment_ne_zero (stdSimplex.map f t) _ fun j => char_ne χ (s (edge x (Function.invFun f j)))
  rw [stepFunctionMoment_map t k f (v := fun i => χ (s (edge x i))) (c := 1) fun i =>
    (mul_one _).trans (h1 _ _ (Function.invFun_eq ⟨i, rfl⟩).symm), one_mul] at h2
  obtain ⟨γ, h⟩ := sec_pt χ ((ClassifyingSpaceMap s).app _ x) t
  exact ⟨k, by simp at hk; omega, h k ▸ mul_ne_zero (char_ne χ γ) h2⟩

variable {χ} {p : ℕ} [NeZero p] (hχ : ∀ γ, χ γ ^ p = 1)
include hχ

theorem phase (γ : Γ) (a b : ℂ) : χ γ * a * conj (χ γ * b) = a * conj b := by
  rw [map_mul, mul_mul_mul_comm, Complex.mul_conj', Complex.norm_eq_one_of_pow_eq_one (hχ γ) (NeZero.ne p)]; simp

theorem sec_good : Good (sec χ) := by
  refine ⟨sec_ne χ, fun k l => continuous_of_pt fun n x => ?_⟩
  refine ((continuous_moment₂ k fun i => χ (edge x i)).mul (continuous_moment₂ l fun i => χ (edge x i)).star).congr fun t => ?_
  obtain ⟨γ, h⟩ := sec_pt χ x t
  rw [h, h, phase hχ]; rfl

theorem sec_pow (k) : Continuous fun q => sec χ k q ^ p := by
  refine continuous_of_pt fun n x => ((continuous_moment₂ k fun i => χ (edge x i)).pow p).congr fun t => ?_
  obtain ⟨γ, h⟩ := sec_pt χ x t
  simp [h, mul_pow, hχ]

variable {Y Y' : Type} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace Y'] [CompactSpace Y'] (g : C(Y, SSet.toTop.obj (B Γ)))

theorem exists_good : ∃ S : Finset ℕ, Good fun (k : S) y => sec χ k (g y) := by
  have h := (sec_good hχ).comp g
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun k => {y | sec χ k (g y) ≠ 0})
    (fun k => by simpa using isOpen_ne_fun (h.cont k k) (continuous_const (y := 0))) fun y _ => Set.mem_iUnion.2 (h.ne y)
  exact ⟨S, fun y => by simpa using hS (Set.mem_univ y), fun k l => h.cont k l⟩

def flat : K Y := lb (exists_good hχ g).choose_spec

theorem flat_eq {S : Finset ℕ} (h : Good fun (k : S) y => sec χ k (g y)) : flat hχ g = lb h :=
  lb_eq _ _ fun k l => ((sec_good hχ).comp g).cont k l

theorem pull_flat (f : C(Y', Y)) : pull f (flat hχ g) = flat hχ (g.comp f) := (pull_lb _ f).trans (flat_eq hχ (g.comp f) _).symm

theorem flat_torsion [T2Space Y] {d : ℕ} (h : ∀ y, ∃ k ≤ d, sec χ k (g y) ≠ 0) : p ^ (d + 1) • (flat hχ g - 1) = 0 := by
  have hg : Good fun (k : Finset.Iic d) y => sec χ k (g y) := ⟨fun y => by simpa using h y, fun k l => ((sec_good hχ).comp g).cont k l⟩
  have := lb_torsion hg fun k => (sec_pow hχ k).comp g.2
  rwa [Fintype.card_coe, Nat.card_Iic, ← flat_eq hχ] at this

theorem flat_cmap_eq_line (c : Cocycle Γ Y) : flat hχ (classifyingMap c) = c.line χ := by
  choose γ hγ using fun y => sec_bary χ (fun i => c.z i (base c y)) (weight c y)
  let w (j : c.ι) (y : Y) : ℂ := χ (γ y) * (χ (c.z j (base c y)) * c.φ j y)
  have key (y i j) (a : ℂ) (ha : c.φ i y = 0 → a = 0) :
      χ (γ y) * (χ (c.z i (base c y)) * a) * conj (w j y) = a * c.φ j y * χ (c.z i j) := by
    by_cases hi : c.φ i y = 0; · simp [ha hi]
    by_cases hj : c.φ j y = 0; · simp [w, hj]
    rw [phase hχ, ← c.mul y i j _ hi hj (base_ne c y), map_mul χ, mul_comm (χ _) (χ _), mul_assoc (χ _), phase hχ, Complex.conj_ofReal]
    ring
  have h1 (i j y) : w i y * conj (w j y) = c.matrix χ i j y := key y i j _ (by simp)
  have hw : Good w := ⟨fun y => ⟨base c y, by simp [w, char_ne, base_ne]⟩, fun i j => by simp only [h1]; fun_prop⟩
  refine (lb_eq _ hw fun k j => ?_).trans (Frame.cls_congr ?_)
  · refine Continuous.congr (f := fun y => ∑ i, dl (fun x => (x : ℂ) ^ k.1) (weight c y) i * c.φ j y * χ (c.z i j))
      (continuous_finset_sum _ fun i _ => (((continuous_dl_pow k i).comp (weight c).2).mul (by fun_prop)).mul continuous_const) fun y => ?_
    refine .trans ?_ (congrArg (· * conj (w j y)) (hγ y k)).symm
    simp only [stepFunctionMoment, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (key y i j _ fun h => dl_eq_zero_of_apply_eq_zero _ _ (by_contra fun h0 => weight_ne c h0 h)).symm
  · ext i j y
    have : den w y = 1 := by
      simp only [den, w, phase hχ, Complex.conj_ofReal, ← sq]; exact_mod_cast c.sum_sq y
    rw [mat_apply, h1, this, div_one]

end ArtinAllFields.ComplexKTheory.Flat
