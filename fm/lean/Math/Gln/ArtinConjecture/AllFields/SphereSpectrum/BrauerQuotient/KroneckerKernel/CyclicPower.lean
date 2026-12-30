import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Action
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Distributions
noncomputable section
open scoped Classical
open Function Matrix
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.K
open Kron
open ArtinSoluble.Z.K (Af Pl idem cob prism)
variable {p : ℕ} [Fact p.Prime] {E J J₀ R : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Fintype J₀] [DecidableEq J₀] [CommRing R]
  {A : Type} {P : Set (Pl E)} (e : J₀ × ZMod p ≃ J)

def sl (k : ZMod p) (v : J → A) (i : J₀) : A := v (e (i, k))

def dl (v : J₀ → A) (j : J) : A := v (e.symm j).1

@[simp] theorem slice_diagonal (k) (v : J₀ → A) : sl e k (dl e v) = v := by ext; simp [sl, dl]

theorem sl_ext {v w : J → A} (h : ∀ k, sl e k v = sl e k w) : v = w := funext (e.surjective.forall.2 fun a => congrFun (h a.2) a.1)

def dg : GL J₀ E →* GL J E :=
  Units.map ((reindexAlgEquiv E E e).toMonoidHom.comp ((blockDiagonalRingHom J₀ (ZMod p) E).comp (Pi.constRingHom _ _)).toMonoidHom)

theorem diagonalGL_val₉ (γ : GL J₀ E) : (dg e γ).val = reindex e e (blockDiagonal fun _ => γ.val) := rfl

theorem det_diagonalGL₅ (γ : GL J₀ E) : (dg e γ).det = γ.det ^ p := by ext; simp [diagonalGL_val₉]

theorem sl_mulVec (k) (γ : GL J₀ E) (v) : sl e k ((dg e γ).val *ᵥ v) = γ.val *ᵥ sl e k v := by
  ext; simp [sl, mulVec, dotProduct, ← e.sum_comp, Fintype.sum_prod_type, diagonalGL_val₉, blockDiagonal_apply]

theorem sl_act (k) (γ : GL J₀ E) (y) : sl e k (act P (dg e γ) y) = act P γ (sl e k y) := by
  funext i
  simp only [act, ← map_inv]
  simp [-map_inv, sl, mulVec, vecMul, dotProduct, ← e.sum_comp, Fintype.sum_prod_type, diagonalGL_val₉, blockDiagonal_apply, apply_ite (algebraMap E (Af E))]

theorem action_diagonalGL_diagonal (γ : GL J₀ E) (y) : act P (dg e γ) (dl e y) = dl e (act P γ y) := sl_ext e (by simp [sl_act])

def rot : Equiv.Perm J := e.permCongr (.prodCongr (.refl _) (.addRight 1))

@[simp] theorem rot_apply (i k) : rot e (e (i, k)) = e (i, k + 1) := by simp [rot]

theorem rot_pow (j : ℕ) (i k) : (rot e ^ j) (e (i, k)) = e (i, k + j) := by induction j <;> simp [pow_succ', *, add_assoc]

theorem rot_order : rot e ^ p = 1 := by ext j; obtain ⟨⟨i, k⟩, rfl⟩ := e.surjective j; simp [rot_pow]

variable (E) in
def tau : GL J E := permMatrixHom.toHomUnits (rot e)

theorem tau_order : tau E e ^ p = 1 := by rw [tau, ← map_pow, rot_order, map_one]

theorem tau_val : (tau E e).val = (rot e)⁻¹.permMatrix E := rfl
theorem tau_inv_val : (tau E e)⁻¹.val = (rot e).permMatrix E := rfl

theorem det_tau (odd : Odd p) : (tau E e).det = 1 := by
  have := congrArg Equiv.Perm.sign (rot_order e)
  rw [map_pow, Int.units_pow_eq_pow_mod_two, Nat.odd_iff.1 odd, pow_one, map_one] at this
  ext; simp [tau_val, this]

theorem sl_tau (k) (v : J → E) : sl e k ((tau E e)⁻¹.val *ᵥ v) = sl e (k + 1) v := by rw [tau_inv_val, permMatrix_mulVec]; ext; simp [sl]

theorem sl_act_tau (k y) : sl e k (act P (tau E e)⁻¹ y) = sl e (k + 1) y := by
  have (ς : Equiv.Perm J) : (ς.permMatrix E).map (algebraMap E (Af E)) = ς.permMatrix _ := PEquiv.map_toMatrix ..
  rw [act, inv_inv, tau_inv_val, tau_val, this, this, permMatrix_mulVec, vecMul_permMatrix]
  funext; simp [sl, Equiv.Perm.inv_def, ← add_mul]

theorem gl_ext {γ δ : GL J E} (h : ∀ v, γ.val *ᵥ v = δ.val *ᵥ v) : γ = δ := Units.ext (ext_iff_mulVec.2 h)

theorem tau_comm (γ : GL J₀ E) : Commute (tau E e) (dg e γ) :=
  Commute.inv_left_iff.1 (gl_ext fun v => sl_ext e fun k => by simp only [Units.val_mul, ← mulVec_mulVec, sl_tau, sl_mulVec])

theorem fixed_iff {y} : act P (tau E e)⁻¹ y = y ↔ y ∈ Set.range (dl e) := by
  refine ⟨fun h => ⟨sl e 0 y, sl_ext e fun k => ?_⟩, by rintro ⟨y, rfl⟩; exact sl_ext e (by simp [sl_act_tau])⟩
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective k
  rw [slice_diagonal]
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, ← sl_act_tau (P := P), h, ih]

def dgF (F : Submodule E (J₀ → E)) : Submodule E (J → E) := ⨅ k, F.comap (LinearMap.funLeft E E fun i => e (i, k))

theorem mem_diagonalSubmodule {F : Submodule E (J₀ → E)} {v} : v ∈ dgF e F ↔ ∀ k, sl e k v ∈ F := Submodule.mem_iInf _

theorem diagonalSubmodule_map (γ : GL J₀ E) (F : Submodule E _) : dgF e (F.map γ.val.mulVecLin) = (dgF e F).map (dg e γ).val.mulVecLin := by
  ext; simp only [mem_diagonalSubmodule, mem_map_gl, ← map_inv, sl_mulVec]

theorem diagonalSubmodule_map_rotation (F : Submodule E _) : (dgF e F).map (tau E e).val.mulVecLin = dgF e F := by
  ext v; simp only [mem_diagonalSubmodule, mem_map_gl, sl_tau]; exact ⟨fun h k => by simpa using h (k - 1), fun h _ => h _⟩

theorem pair_sl (f : J → E) (y) : pair f y = ∑ k, pair (sl e k f) (sl e k y) := by simp only [pair, ← e.sum_comp, Fintype.sum_prod_type_right, sl]
theorem dot_sl (f v : J → E) : f ⬝ᵥ v = ∑ k, sl e k f ⬝ᵥ sl e k v := by simp only [dotProduct, ← e.sum_comp, Fintype.sum_prod_type_right, sl]

theorem mem_stable_diagonalSubmodule {𝓕 y} : y ∈ stable P (List.map (dgF e) 𝓕) ↔ ∀ k, sl e k y ∈ stable P 𝓕 := by
  have ex (k) (f : J₀ → E) : ∃ g, (∀ F, f ∈ F → g ∈ dgF e F) ∧ pair g y = pair f (sl e k y) ∧ ∀ v, g ⬝ᵥ v = f ⬝ᵥ sl e k v := by
    obtain ⟨g, h⟩ : ∃ g, ∀ l, sl e l g = if l = k then f else 0 :=
      ⟨fun j => (if (e.symm j).2 = k then f else 0) (e.symm j).1, fun l => by ext; simp [sl]⟩
    refine ⟨g, fun F m => (mem_diagonalSubmodule e).2 fun l => by rw [h]; split <;> simp [m], ?_, fun v => ?_⟩
    · rw [pair_sl e, Fintype.sum_eq_single k] <;> simp +contextual [h]
    · rw [dot_sl e, Fintype.sum_eq_single k] <;> simp +contextual [h]
  choose g gm gp gd using ex
  simp only [stable, Set.mem_setOf, List.forall_mem_map]
  refine ⟨fun h k => ⟨fun f m => gp k f ▸ h.1 _ fun F l => gm _ _ _ (m F l), fun f m => gp k f ▸ h.2 _ fun F l v a => (gd ..).trans (m F l _ ((mem_diagonalSubmodule e).1 a k))⟩,
    fun h => ⟨fun f m => ?_, fun f m => ?_⟩⟩ <;> rw [pair_sl e, Finset.mul_sum] <;> refine Finset.sum_eq_zero fun k _ => ?_
  · exact (h k).1 _ fun F l => (mem_diagonalSubmodule e).1 (m F l) k
  · exact (h k).2 _ fun F l v a => by rw [dotProduct_comm, ← gd, dotProduct_comm, m F l _ (gm _ _ _ a)]

def pw (U : Set (J₀ → A)) : Set (J → A) := {y | ∀ k, sl e k y ∈ U}

@[simp] theorem diagonal_preimage_power (U : Set (J₀ → A)) : dl e ⁻¹' pw e U = U := by simp [pw]

theorem isTest_power {U : Set (J₀ → Af E)} (t : IsTest (punct P) U) : IsTest (punct P) (pw e U) := by
  let h : (J → Af E) ≃ₜ (ZMod p → J₀ → Af E) :=
    ⟨⟨fun y k i => y (e (i, k)), fun z j => z (e.symm j).2 (e.symm j).1, fun _ => by simp, fun _ => by simp⟩, by dsimp only; fun_prop, by dsimp only; fun_prop⟩
  have a := IsTest.pi fun _ : ZMod p => t
  have b : pw e U = h ⁻¹' Set.univ.pi fun _ => U := Set.ext fun y => Set.mem_univ_pi.symm
  exact ⟨b ▸ h.isCompact_preimage.2 a.1, b ▸ h.isOpen_preimage.2 a.2, fun y m => (t.sub (m 0)).imp (mt (congrArg (sl e 0))) (mt (congrArg (sl e 0)))⟩

theorem isTest_diagonal_preimage {U : Set (J → Af E)} (t : IsTest (punct P) U) : IsTest (punct P) (dl e ⁻¹' U) := by
  have c : Topology.IsClosedEmbedding (dl (A := Af E) e) := LeftInverse.isClosedEmbedding (slice_diagonal e 0) (by unfold sl; fun_prop) (by unfold dl; fun_prop)
  exact ⟨c.isCompact_preimage t.1, t.2.preimage c.continuous, fun y m => (t.sub m).imp (mt (congrArg (dl e))) (mt (congrArg (dl e)))⟩

end ArtinAllFields.SphereSpectrum.BrauerQuotient.K
