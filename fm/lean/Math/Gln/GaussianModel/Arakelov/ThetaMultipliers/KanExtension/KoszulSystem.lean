import Gln.GaussianModel.Arakelov.ThetaMultipliers.KanExtension.ToricExtension
import Gln.GaussianModel.Arakelov.ThetaMultipliers.Vanishing.ModuleCohomology

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Core
open CategoryTheory Finset Matrix Pres
open RamanujanBound.Koszul (sign)

variable {G B κ : Type} [AddCommGroup G] [Ring B] {𝒯 : Graded G B} {r : ℕ} {ξ : 𝒯.Axes r} [Fintype κ] [DecidableEq κ] (X : Pres ξ) {F : Pres ξ}

section
variable (a : κ → G)

abbrev family : Pres ξ := Pres.mk (ι := .of (κ × X.ι)) (κ := .of (κ × X.κ)) (fun i => a i.1 + X.src i.2) (fun j => a j.1 + X.tgt j.2)
  (.of fun i j => if i.1 = j.1 then X.rel i.2 j.2 else 0) fun i j => ite_mem.2 ⟨fun e => Graded.cast (X.maps _ _) (by simp [e]), fun _ => zero_mem _⟩

def inj (k : κ) : X.twist (a k) ⟶ family X a := homMk (.submatrix (1 : Matrix (κ × X.ι) (κ × X.ι) B) (k, ·) id) (fun i => Maps.one (a := (family X a).src) (k, i)) <|
  mem_null (h := .submatrix (1 : Matrix (κ × X.κ) (κ × X.κ) B) (k, ·) id) (fun i => Maps.one (a := (family X a).tgt) (k, i)) <| by
    ext i ⟨l, j⟩; simp [mul_apply, one_apply, ite_and, -mul_ite]; simp

def prj (k : κ) : family X a ⟶ X.twist (a k) := homMk (.submatrix (1 : Matrix (κ × X.ι) (κ × X.ι) B) id (k, ·)) (fun i j => Maps.one (a := (family X a).src) i (k, j)) <|
  mem_null (h := .submatrix (1 : Matrix (κ × X.κ) (κ × X.κ) B) id (k, ·)) (fun i j => Maps.one (a := (family X a).tgt) i (k, j)) <| by
    ext ⟨l, i⟩ j; simp [mul_apply, one_apply, ite_and]

theorem sum_prj : ∑ k, prj X a k ≫ inj X a k = 𝟙 _ := by
  ext i j; simp only [val_sum, Matrix.sum_apply]; exact (Fintype.sum_prod_type fun l => (1 : Matrix _ _ B) i l * (1 : Matrix _ _ B) l j).symm.trans
    congr($(Matrix.one_mul (1 : Matrix (κ × X.ι) (κ × X.ι) B)) i j)

theorem val_inj_prj (k l i j) : val (inj X a k ≫ prj X a l) i j = if k = l ∧ i = j then 1 else 0 := by simp [inj, prj, mul_apply, one_apply]

variable {X} in
def spread (e : F ⟶ X) : family F a ⟶ family X a := ∑ k, prj F a k ≫ twistMap e _ ≫ inj X a k

variable {X} in
theorem spread_mulVec (e : F ⟶ X) (h i) : (val (spread a e) *ᵥ h) i = (val e *ᵥ fun j => h (i.1, j)) i.2 := by
  obtain ⟨k, i⟩ := i
  simp [spread, Matrix.sum_apply, inj, prj, mulVec, dotProduct, mul_apply, one_apply, ite_and, Fintype.sum_prod_type]
end

variable (ξ) in
def scale : GaussianVarieties.Jets.Scale B (Fin (r + 1)) :=
  ⟨fun g => 𝒯.deg (g • ξ.unit), Graded.cast 𝒯.one_mem, (Graded.mul_mem · ·), ξ.form, fun j => Graded.cast (ξ.mem j), ξ.central⟩

theorem koszul_mul {σ : Type} [Fintype σ] [LinearOrder σ] (s : GaussianVarieties.Jets.Scale B σ) : koszul s * koszul s = 0 := by
  let S : Right s B := ⟨Module.toModuleEnd ℤ B, ⊤, fun _ => id⟩
  ext U V
  have := S.mat_mat (m := koszul s) (n := koszul s) (Pi.single U 1)
  rw [S.mat_koszul, kos_sq] at this
  simpa [Right.mat_apply, S, Pi.single_apply] using congr($this V).symm

variable (a : G)

theorem form_mem {V : Finset (Fin (r + 1))} {j} (h : j ∈ V) : ξ.form j ∈ 𝒯.deg (ξ.from a V - ξ.from a (V.erase j)) :=
  Graded.cast (ξ.mem j) (by simp only [Graded.Axes.from, ← card_erase_add_one h]; module)

def total : family X (ξ.from a) ⟶ family X (ξ.from a) :=
  have this {ι : Type} [DecidableEq ι] (b : ι → G) : Maps 𝒯 (fun i : _ × ι => ξ.from a i.1 + b i.2) (fun i : _ × ι => ξ.from a i.1 + b i.2)
      (.of fun i j => if i.2 = j.2 then koszul (scale ξ) i.1 j.1 else 0) := fun _ _ =>
    ite_mem.2 ⟨fun e => sum_mem fun _ h => ite_mem.2 ⟨fun k => zsmul_mem (Graded.cast (form_mem (ξ := ξ) a h) (by simp [e, k])) _, fun _ => zero_mem _⟩, fun _ => zero_mem _⟩
  homMk _ (this X.src) <| mem_null (this X.tgt) <| by
    ext i j
    have : Commute (X.rel i.2 j.2) (koszul (scale ξ) i.1 j.1) := .sum_right _ _ _ fun l _ => by split_ifs; exacts [(ξ.central l _).symm.smul_right _, .zero_right _]
    simpa [mul_apply, Fintype.sum_prod_type] using this.eq

theorem total_mulVec (h i) : (val (total X a) *ᵥ h) i = (koszul (scale ξ) *ᵥ fun V => h (V, i.2)) i.1 := by
  simp [total, mulVec, dotProduct, Fintype.sum_prod_type]

theorem total_total : total X a ≫ total X a = 0 := hom_ext <| Matrix.ext_iff_mulVec.2 fun h => funext fun i => by
  rw [val_comp, ← mulVec_mulVec]
  refine (total_mulVec ..).trans ?_
  rw [funext fun V => total_mulVec X a h (V, i.2)]; dsimp only
  rw [mulVec_mulVec, koszul_mul]; simp

variable {C D Λ : Type} [Ring C] [Ring D] [Ring Λ] {𝒞 : Graded G C} {𝒟 : Graded G D} {θ : 𝒯 →ᵍ 𝒟} {E : 𝒟.Mod Λ} (Φ : Steps ξ θ E) {𝒢 : Probes ξ}

theorem koszulExact (h : (Φ.push 𝒢 (total X a)).ker ≤ (Φ.push 𝒢 (total X a)).range) (η : Monomials 𝒯 𝒞) (y : Fin (r + 1) → C)
    (k : ∀ j, y j ∈ 𝒞.deg ξ.unit ∧ η.ring (y j) = ξ.form j) : (Φ.toric 𝒢 X η).KoszulExact y (ξ.from a) := by
  have comm (M V) : (Φ.toric 𝒢 X η).koszul y (ξ.from a) (fun U => Φ.push 𝒢 (prj X _ U) M) V = Φ.push 𝒢 (total X a ≫ prj X _ V) M := by
    have m (j : V) : y j ∈ 𝒞.deg (ξ.from a V - ξ.from a (V.erase j)) := Graded.cast (k j).1 (by simp only [Graded.Axes.from, ← card_erase_add_one j.2]; module)
    have : total X a ≫ prj X _ V = ∑ j : V, sign j.1 V • prj X _ (V.erase j) ≫ X.scalar _ _ _ (η.mem (m j)) := by
      ext ⟨U, i⟩ l
      simp only [val_sum, Matrix.sum_apply, val_zsmul, val_comp, val_scalar, Matrix.smul_apply, mul_diagonal, (k _).2]
      by_cases e : i = l <;> simp [total, prj, mul_apply, one_apply, e, koszul, scale, eq_comm (a := U), ← sum_attach V]
    rw [Graded.Mod.koszul_apply, ← sum_coe_sort, this, ← Steps.pushHom_apply, map_sum]
    exact sum_congr rfl fun j _ => by simp only [map_zsmul, dite_eq_left (m j), Steps.push_push, Steps.pushHom_apply]
  intro m z
  obtain ⟨M, rfl⟩ : ∃ M, (fun U => Φ.push 𝒢 (prj X (ξ.from a) U) M) = m := ⟨∑ U, Φ.push 𝒢 (inj X _ U) (m U), funext fun V => by
    rw [map_sum, Fintype.sum_eq_single V fun U n => ?_, Steps.push_push, show inj X (ξ.from a) V ≫ prj X _ V = 𝟙 _ by ext; rw [val_inj_prj]; simp [one_apply], Steps.push_id]
    rw [Steps.push_push, show inj X (ξ.from a) U ≫ prj X _ V = 0 by ext; rw [val_inj_prj]; simp [n], ← Steps.pushHom_apply, map_zero]⟩
  obtain ⟨N, rfl⟩ := h (x := M) <| by
    rw [LinearMap.mem_ker, ← Category.comp_id (total X a), ← sum_prj, Preadditive.comp_sum, ← Steps.pushHom_apply, map_sum]
    exact sum_eq_zero fun V _ => by rw [Steps.pushHom_apply, ← Category.assoc, ← Steps.push_push, ← comm, z]; exact map_zero _
  exact ⟨_, funext fun V => (comm N V).trans (Φ.push_push ..).symm⟩

theorem sign_sq {σ : Type} [LinearOrder σ] (j : σ) (U) : sign j U * sign j U = 1 := prod_mul_distrib.symm.trans (prod_eq_one fun _ _ => by split_ifs <;> rfl)

def turn {σ M : Type} [Fintype σ] [LinearOrder σ] [AddCommGroup M] : (Finset σ → M) ≃+ (Finset σ → M) :=
  have this (U : Finset σ) : (∏ j ∈ U, sign j univ) * ∏ j ∈ U, sign j univ = 1 := 
    prod_mul_distrib.symm.trans (prod_eq_one fun _ _ => sign_sq ..)
  ⟨⟨fun v U => (∏ j ∈ U, sign j univ) • v Uᶜ, fun v U => (∏ j ∈ Uᶜ, sign j univ) • v Uᶜ, fun _ => by simp [smul_smul, this], fun _ => by simp [smul_smul, this]⟩,
    fun _ _ => funext fun _ => smul_add ..⟩

theorem turn_mulVec (h U) : turn (koszul (scale ξ) *ᵥ h) U = ∑ j ∈ U, sign j U • (ξ.form j * turn h (U.erase j)) := by
  have : (koszul (scale ξ) *ᵥ h) Uᶜ = ∑ j ∈ U, sign j (insert j Uᶜ) • (ξ.form j * h (insert j Uᶜ)) := by
    simp only [mulVec, dotProduct, koszul, of_apply, Finset.sum_mul, ← sum_filter]
    refine (sum_comm' (t' := U) (s' := fun j => {insert j Uᶜ}) fun V j => ?_).trans (by simp [scale, mul_assoc])
    simp [Finset.ext_iff]; grind
  simp only [turn, AddEquiv.coe_mk, Equiv.coe_fn_mk, this, Finset.smul_sum]
  refine sum_congr rfl fun j m => ?_
  rw [mul_smul_comm, smul_smul, smul_smul, compl_erase, ← mul_prod_erase _ _ m, mul_right_comm]
  congr 2
  simp only [RamanujanBound.Koszul.sign]
  rw [prod_insert (by simpa), ← prod_mul_prod_compl U, ite_eq_right (lt_irrefl j), one_mul, mul_assoc]
  exact (congrArg _ (sign_sq j Uᶜ)).trans (mul_one _)

end Arakelov.Theta.Core
