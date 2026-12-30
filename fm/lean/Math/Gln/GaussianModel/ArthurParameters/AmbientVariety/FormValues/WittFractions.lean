import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.Gauge
import Gln.GaussianModel.Ramanujan.Lattice.Defs

noncomputable section

namespace ArthurParameters.Ambient.Legs

open RamanujanBound RamanujanBound.Witt Matrix TensorProduct Filter

variable (𝔖 : Legs) (S : Type) [CommRing S] [Algebra 𝔖.k S] {S' S'' : Type} [CommRing S'] [Algebra 𝔖.k S'] [CommRing S''] [Algebra 𝔖.k S'']

def Frac : Type := 𝔖.F.K ⊗[𝔖.F.O] 𝔖.W₀ S

instance : CommRing (𝔖.Frac S) := inferInstanceAs (CommRing (_ ⊗[_] _))
instance : Algebra 𝔖.F.K (𝔖.Frac S) := inferInstanceAs (Algebra 𝔖.F.K (_ ⊗[_] _))
instance : Algebra 𝔖.F.O (𝔖.Frac S) := inferInstanceAs (Algebra 𝔖.F.O (_ ⊗[_] _))
instance : IsScalarTower 𝔖.F.O 𝔖.F.K (𝔖.Frac S) := inferInstanceAs (IsScalarTower 𝔖.F.O 𝔖.F.K (𝔖.F.K ⊗[𝔖.F.O] 𝔖.W₀ S))

abbrev Mat (R : Type) : Type := Matrix (Fin 𝔖.N) (Fin 𝔖.N) R

def ϖK : 𝔖.F.K := algebraMap _ _ 𝔖.F.ϖ

variable {𝔖 S}

@[simp] theorem ϖK_ne_zero : 𝔖.ϖK ≠ 0 := by simpa [ϖK] using (irreducible_unif 𝔖.F.O).ne_zero

def rat : 𝔖.W₀ S →ₐ[𝔖.F.O] 𝔖.Frac S := Algebra.TensorProduct.includeRight

theorem rat_ϖ : rat (ϖ (𝔖.ι₀ S)) = algebraMap _ _ 𝔖.ϖK := (rat.commutes _).trans (IsScalarTower.algebraMap_apply ..)

theorem rat_ϖ_mul (n : ℕ) (w : 𝔖.W₀ S) : rat (ϖ _ ^ n * w) = 𝔖.ϖK ^ n • rat w := by simp [rat_ϖ, Algebra.smul_def]

theorem eventually_dvd (c : nonZeroDivisors 𝔖.F.O) : ∀ᶠ n : ℕ in atTop, c.1 ∣ 𝔖.F.ϖ ^ n :=
  let ⟨n, a⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.coe_ne_zero c) (irreducible_unif 𝔖.F.O)
  (eventually_ge_atTop n).mono fun _ l => a.dvd.trans (pow_dvd_pow _ l)

theorem rat_eq {z w : 𝔖.W₀ S} : rat z = rat w ↔ ∀ᶠ n : ℕ in atTop, ϖ _ ^ n * z = ϖ _ ^ n * w := by
  refine ⟨fun e => ?_, fun h => ?_⟩
  · obtain ⟨c, e : c.1 • z = c.1 • w⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors 𝔖.F.O) (f := TensorProduct.mk _ 𝔖.F.K (𝔖.W₀ S) 1) e
    filter_upwards [eventually_dvd c] with n ⟨d, h⟩
    simp only [← algebraMap_ϖ, ← map_pow, ← Algebra.smul_def, h, mul_comm c.1, mul_smul, e]
  · obtain ⟨n, e⟩ := h.exists
    exact smul_right_injective _ (pow_ne_zero n (ϖK_ne_zero (𝔖 := 𝔖))) (by simp only [← rat_ϖ_mul, e])

theorem rat_eq_of_mem {J : Ideal S} {l : ℕ} (nil : J ^ l = ⊥) {z w : 𝔖.W₀ S} (m : z - w ∈ Witt.ideal _ J) : rat z = rat w :=
  rat_eq.2 <| (eventually_ge_atTop l).mono fun n le => by
    have (i : ℕ) := pow_eq_zero_of_le (le.trans (Nat.lt_pow_self 𝔖.F.p_prime.one_lt).le) (nil.le (Ideal.pow_mem_pow (mem_ideal.1 m i) l))
    rw [← sub_eq_zero, ← mul_sub]; ext i; simp [coeff_ϖ_pow_mul, this]

namespace Frac

theorem eventually_rat (z : 𝔖.Frac S) : ∀ᶠ n : ℕ in atTop, ∃ w, rat w = 𝔖.ϖK ^ n • z := by
  obtain ⟨⟨w, c⟩, e : c.1 • z = rat w⟩ := IsLocalizedModule.surj (nonZeroDivisors 𝔖.F.O) (TensorProduct.mk _ 𝔖.F.K (𝔖.W₀ S) 1) z
  filter_upwards [eventually_dvd c] with n ⟨d, h⟩
  exact ⟨d • w, by rw [ϖK, ← map_pow, algebraMap_smul, h, mul_comm, mul_smul, e, _root_.map_smul]⟩

theorem exists_eq (z : 𝔖.Frac S) : ∃ (c : 𝔖.F.K) (w : _), z = algebraMap _ _ c * rat w :=
  let ⟨n, w, e⟩ := z.eventually_rat.exists; ⟨(𝔖.ϖK ^ n)⁻¹, w, by rw [← Algebra.smul_def]; simp [e]⟩

theorem eventually_matrix (g : 𝔖.Mat (𝔖.Frac S)) : ∀ᶠ n : ℕ in atTop, ∃ G : 𝔖.Mat _, G.map rat = 𝔖.ϖK ^ n • g := by
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (g i j).eventually_rat] with n h
  choose G e using h
  exact ⟨G, Matrix.ext e⟩

def lift (f : 𝔖.W₀ S →ₐ[𝔖.F.O] 𝔖.W₀ S') : 𝔖.Frac S →ₐ[𝔖.F.K] 𝔖.Frac S' := Algebra.TensorProduct.map (.id _ _) f

def map (a : S →ₐ[𝔖.k] S') : 𝔖.Frac S →ₐ[𝔖.F.K] 𝔖.Frac S' := lift (𝔖.map₀ a)

def frob : 𝔖.Frac S →ₐ[𝔖.F.K] 𝔖.Frac S := lift σ

def val (s : S →ₐ[𝔖.k] 𝔖.k) : 𝔖.Frac S →ₐ[𝔖.F.O] 𝔖.L :=
  Algebra.TensorProduct.productMap ⟨𝔖.F.ofK 𝔖.k, fun c => (𝔖.F.ofK_algebraMap 𝔖.k c).trans (IsScalarTower.algebraMap_apply ..).symm⟩ (𝔖.val s)

variable (a : S →ₐ[𝔖.k] S') (b : S' →ₐ[𝔖.k] S'') (w : 𝔖.W₀ S) (z : 𝔖.Frac S)

@[simp] theorem map_rat : map a (rat w) = rat (𝔖.map₀ a w) := rfl
@[simp] theorem frob_rat : frob (rat w) = rat (σ w) := rfl
@[simp] theorem val_rat (s) : val s (rat w) = 𝔖.val s w := Algebra.TensorProduct.productMap_right_apply ..
@[simp] theorem val_algebraMap (s : S →ₐ[𝔖.k] 𝔖.k) (c) : val s (algebraMap 𝔖.F.K _ c) = 𝔖.F.ofK 𝔖.k c := Algebra.TensorProduct.productMap_left_apply ..

theorem map_injective {a : S →ₐ[𝔖.k] S'} (h : Function.Injective a) : Function.Injective (map a) :=
  have := IsLocalization.flat 𝔖.F.K (nonZeroDivisors 𝔖.F.O)
  Module.Flat.lTensor_preserves_injective_linearMap (M := 𝔖.F.K) (𝔖.map₀ a).toLinearMap (Witt.map_injective (𝔖.map_ι₀ a) h)

attribute [irreducible] map frob val

@[simp] theorem map_id : map (.id _ _) z = z := by obtain ⟨c, w, rfl⟩ := z.exists_eq; simp; rfl
@[simp] theorem map_map : map b (map a z) = map (b.comp a) z := by obtain ⟨c, w, rfl⟩ := z.exists_eq; simp; rfl
@[simp] theorem val_map (s) : val s (map a z) = val (s.comp a) z := by obtain ⟨c, w, rfl⟩ := z.exists_eq; simp
theorem map_frob : map a (frob z) = frob (map a z) := by obtain ⟨c, w, rfl⟩ := z.exists_eq; simp [map₀, map_σ]

theorem val_frob (s) : val s (frob z) = 𝔖.σL (val s z) := by
  obtain ⟨c, w, rfl⟩ := z.exists_eq
  simp [val_σ, show 𝔖.σL _ = _ from Local.σK_ofK c]

theorem val_smul (s) (n : ℕ) : val s (𝔖.ϖK ^ n • z) = 𝔖.ϖL ^ n * val s z := by simp [Algebra.smul_def, ← rat_ϖ]

theorem rat_eq_zero (m : w ∈ Witt.ideal _ (nilradical S)) (e : frob (rat w) = rat w) : rat w = 0 := by
  obtain ⟨n, e⟩ := (rat_eq.1 (frob_rat w ▸ e)).exists
  suffices ϖ _ ^ n * w = 0 by simpa [-map_mul, rat_ϖ_mul] using congr(rat $this)
  ext i
  obtain ⟨l, z⟩ := mem_ideal.1 (Ideal.mul_mem_left _ (ϖ _ ^ n) m) i
  have : (ϖ _ ^ n * w).coeff i ^ 𝔖.F.q = (ϖ _ ^ n * w).coeff i := by rw [← coeff_σ, map_mul, map_pow, map_ϖ, e]
  rw [← Function.iterate_fixed (f := (· ^ 𝔖.F.q)) this l, pow_iterate]
  exact pow_eq_zero_of_le (Nat.lt_pow_self 𝔖.F.one_lt_q).le z

end Frac

attribute [irreducible] rat

end ArthurParameters.Ambient.Legs
