import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.TailFunctor.Inclusion

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.AdicTailFunctor

open ArtinAllFields.EF.BlockStep₂ MvPowerSeries

open CategoryTheory

variable (𝔒 : Type) [CommRing 𝔒]

variable {𝔒}

abbrev discConstantsAlgebra : Algebra 𝔒 (DiscRing₂ 𝔒) := (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒).toAlgebra
abbrev discConstantsModule : Module 𝔒 (DiscRing₂ 𝔒) := @Algebra.toModule 𝔒 (DiscRing₂ 𝔒) _ _ discConstantsAlgebra

attribute [local instance 2000] discConstantsAlgebra discConstantsModule

abbrev ConstantModule (N₀ : ModuleCat.{0} 𝔒) : ModuleCat.{0} (DiscRing₂ 𝔒) :=
  (ArtinAllFields.OperatorCalculus.tens (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)).F.obj N₀

abbrev DiscTensorProduct (N₀ : ModuleCat.{0} 𝔒) : Type := TensorProduct 𝔒 (DiscRing₂ 𝔒) N₀

theorem smul_def' (c : 𝔒) (x : DiscRing₂ 𝔒) : c • x = MvPowerSeries.C c * x := Algebra.smul_def c x

def ShiftLinearMap₂ (a : ℕ) : DiscRing₂ 𝔒 →ₗ[𝔒] DiscRing₂ 𝔒 where
  toFun := T a
  map_add' := T_add a
  map_smul' c x := by rw [RingHom.id_apply, smul_def', smul_def']; exact T_C_mul a c x

def Γl : DiscRing₂ 𝔒 →ₗ[𝔒] DiscRing₂ 𝔒 where
  toFun := Γ
  map_add' := Γ_add
  map_smul' c x := by rw [RingHom.id_apply, smul_def', smul_def']; exact Γ_C_mul c x

section X
variable (N₀ : ModuleCat.{0} 𝔒)

theorem discTensorProduct_smul_tmul (r x : DiscRing₂ 𝔒) (n : N₀) : r • (x ⊗ₜ[𝔒] n : DiscTensorProduct N₀) = (r * x) ⊗ₜ[𝔒] n :=
  TensorProduct.smul_tmul' r x n

theorem discTensorProduct_tmul_eq_smul_one_tmul (x : DiscRing₂ 𝔒) (n : N₀) : (x ⊗ₜ[𝔒] n : DiscTensorProduct N₀) = x • ((1 : DiscRing₂ 𝔒) ⊗ₜ[𝔒] n) := by
  rw [discTensorProduct_smul_tmul, mul_one]

variable {N₀}

theorem rTensor_mem_smul_top_discTensorProduct (g : DiscRing₂ 𝔒 →ₗ[𝔒] DiscRing₂ 𝔒) {K K' : Ideal (DiscRing₂ 𝔒)} (hg : ∀ x ∈ K, g x ∈ K') {n : DiscTensorProduct N₀}
    (hn : n ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) (DiscTensorProduct N₀))) :
    LinearMap.rTensor N₀ g n ∈ K' • (⊤ : Submodule (DiscRing₂ 𝔒) (DiscTensorProduct N₀)) := by
  refine Submodule.smul_induction_on (p := fun n => LinearMap.rTensor N₀ g n ∈ K' • (⊤ : Submodule (DiscRing₂ 𝔒) (DiscTensorProduct N₀))) hn
    (fun r hr n _ => ?_) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
  induction n using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero]; exact zero_mem _
  | tmul x y =>
    rw [discTensorProduct_smul_tmul, LinearMap.rTensor_tmul, discTensorProduct_tmul_eq_smul_one_tmul]
    exact Submodule.smul_mem_smul (hg _ (Ideal.mul_mem_right x K hr)) Submodule.mem_top
  | add x y hx hy => rw [smul_add, map_add]; exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)

theorem subX (g : DiscRing₂ 𝔒 →ₗ[𝔒] DiscRing₂ 𝔒) {K : Ideal (DiscRing₂ 𝔒)} (hg : ∀ x, g x - x ∈ K) (n : DiscTensorProduct N₀) :
    LinearMap.rTensor N₀ g n - n ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) (DiscTensorProduct N₀)) := by
  induction n using TensorProduct.induction_on with
  | zero => rw [map_zero, sub_zero]; exact zero_mem _
  | tmul x y =>
    rw [LinearMap.rTensor_tmul, ← TensorProduct.sub_tmul, discTensorProduct_tmul_eq_smul_one_tmul]
    exact Submodule.smul_mem_smul (hg x) Submodule.mem_top
  | add x y hx hy =>
    rw [map_add, add_sub_add_comm]; exact add_mem hx hy

theorem commX (g h : DiscRing₂ 𝔒 →ₗ[𝔒] DiscRing₂ 𝔒) (r r' : DiscRing₂ 𝔒) (hg : ∀ x, g (r * x) = r' * h x) (n : DiscTensorProduct N₀) :
    LinearMap.rTensor N₀ g (r • n) = r' • LinearMap.rTensor N₀ h n := by
  induction n using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, map_zero, smul_zero]
  | tmul x y => rw [discTensorProduct_smul_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, discTensorProduct_smul_tmul, hg]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

theorem rTensor_rTensor_comm_discTensorProduct (g h : DiscRing₂ 𝔒 →ₗ[𝔒] DiscRing₂ 𝔒) (hg : ∀ x, g (h x) = h (g x)) (n : DiscTensorProduct N₀) :
    LinearMap.rTensor N₀ g (LinearMap.rTensor N₀ h n) = LinearMap.rTensor N₀ h (LinearMap.rTensor N₀ g n) := by
  induction n using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y => rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, hg]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem natX {N₁ : ModuleCat.{0} 𝔒} (g : DiscRing₂ 𝔒 →ₗ[𝔒] DiscRing₂ 𝔒) (f : N₀ →ₗ[𝔒] N₁) (n : DiscTensorProduct N₀) :
    LinearMap.rTensor N₁ g (f.baseChange (DiscRing₂ 𝔒) n) = f.baseChange (DiscRing₂ 𝔒) (LinearMap.rTensor N₀ g n) := by
  induction n using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y => rw [LinearMap.baseChange_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.baseChange_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end X

def ShiftTensorMap (a : ℕ) (N₀ : ModuleCat.{0} 𝔒) : ↑(ConstantModule N₀) →+ ↑(ConstantModule N₀) :=
  (LinearMap.rTensor N₀ (ShiftLinearMap₂ a)).toAddMonoidHom

def Γt (N₀ : ModuleCat.{0} 𝔒) : ↑(ConstantModule N₀) →+ ↑(ConstantModule N₀) :=
  (LinearMap.rTensor N₀ Γl).toAddMonoidHom

section TC
variable {N₀ : ModuleCat.{0} 𝔒}

theorem Tt_γ (a : ℕ) (n : ↑(ConstantModule N₀)) : ShiftTensorMap a N₀ (DiscRing₂.γ 𝔒 • n) = DiscRing₂.γ 𝔒 • ShiftTensorMap a N₀ n :=
  commX (N₀ := N₀) (ShiftLinearMap₂ a) (ShiftLinearMap₂ a) _ _ (T_γ a) n

theorem Tt_mem {a b : ℕ} {n : ↑(ConstantModule N₀)} (hn : n ∈ J 𝔒 a b • (⊤ : Submodule (DiscRing₂ 𝔒) ↑(ConstantModule N₀))) :
    ShiftTensorMap a N₀ n ∈ J 𝔒 (a + 1) b • (⊤ : Submodule (DiscRing₂ 𝔒) ↑(ConstantModule N₀)) :=
  rTensor_mem_smul_top_discTensorProduct (N₀ := N₀) (ShiftLinearMap₂ a) (fun _ hx => T_mem hx) hn

theorem Tt_sub (a b : ℕ) (n : ↑(ConstantModule N₀)) : ShiftTensorMap a N₀ n - n ∈ J 𝔒 a b • (⊤ : Submodule (DiscRing₂ 𝔒) ↑(ConstantModule N₀)) :=
  subX (N₀ := N₀) (ShiftLinearMap₂ a) (fun x => T_sub_mem a b x) n

theorem Tt_s_pow (a k : ℕ) (n : ↑(ConstantModule N₀)) :
    ShiftTensorMap (a + k) N₀ (DiscRing₂.s 𝔒 ^ k • n) = DiscRing₂.s 𝔒 ^ k • ShiftTensorMap a N₀ n :=
  commX (N₀ := N₀) (ShiftLinearMap₂ (a + k)) (ShiftLinearMap₂ a) _ _ (T_s_pow a k) n

theorem Γt_mem {a b : ℕ} {n : ↑(ConstantModule N₀)} (hn : n ∈ J 𝔒 a (b + 1) • (⊤ : Submodule (DiscRing₂ 𝔒) ↑(ConstantModule N₀))) :
    Γt N₀ n ∈ J 𝔒 a b • (⊤ : Submodule (DiscRing₂ 𝔒) ↑(ConstantModule N₀)) :=
  rTensor_mem_smul_top_discTensorProduct (N₀ := N₀) Γl (fun _ hx => Γ_mem hx) hn

theorem Γt_γ (n : ↑(ConstantModule N₀)) : Γt N₀ (DiscRing₂.γ 𝔒 • n) = n := by
  have := commX (N₀ := N₀) Γl LinearMap.id (DiscRing₂.γ 𝔒) 1
    (fun x => by show Γ (DiscRing₂.γ 𝔒 * x) = 1 * x; rw [Γ_γ, one_mul]) n
  rw [one_smul, LinearMap.rTensor_id] at this
  exact this

theorem Γt_s_pow (k : ℕ) (n : ↑(ConstantModule N₀)) : Γt N₀ (DiscRing₂.s 𝔒 ^ k • n) = DiscRing₂.s 𝔒 ^ k • Γt N₀ n :=
  commX (N₀ := N₀) Γl Γl _ _ (Γ_s_pow k) n

theorem Tt_Γt (a : ℕ) (n : ↑(ConstantModule N₀)) : ShiftTensorMap a N₀ (Γt N₀ n) = Γt N₀ (ShiftTensorMap a N₀ n) :=
  rTensor_rTensor_comm_discTensorProduct (N₀ := N₀) (ShiftLinearMap₂ a) Γl (T_Γ a) n

theorem Tt_nat {N₁ : ModuleCat.{0} 𝔒} (f : N₀ ⟶ N₁) (a : ℕ) (n : ↑(ConstantModule N₀)) :
    ShiftTensorMap a N₁ (((ArtinAllFields.OperatorCalculus.tens (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)).F.map f).hom n) =
      ((ArtinAllFields.OperatorCalculus.tens (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)).F.map f).hom (ShiftTensorMap a N₀ n) :=
  natX (N₀ := N₀) (ShiftLinearMap₂ a) f.hom n

theorem Γt_nat {N₁ : ModuleCat.{0} 𝔒} (f : N₀ ⟶ N₁) (n : ↑(ConstantModule N₀)) :
    Γt N₁ (((ArtinAllFields.OperatorCalculus.tens (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)).F.map f).hom n) =
      ((ArtinAllFields.OperatorCalculus.tens (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)).F.map f).hom (Γt N₀ n) :=
  natX (N₀ := N₀) Γl f.hom n

end TC

section LiftA
variable {N : Type} [AddCommGroup N] [Module (DiscRing₂ 𝔒) N] {P : Type} [AddCommGroup P]

theorem τ_τ {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : C 𝔒 N i) :
    τ 𝔒 N j k hjk (τ 𝔒 N i j hij x) = τ 𝔒 N i k (hij.trans hjk) x :=
  DirectedSystem.map_map (f := fun i j h => ⇑(τ 𝔒 N i j h)) hij hjk x

theorem compatible_eq_of_toDirectLimit_eq (g : ∀ a, C 𝔒 N a →+ P) (hg : ∀ i j (h : i ≤ j) x, g j (τ 𝔒 N i j h x) = g i x)
    {i j : ℕ} {x : C 𝔒 N i} {y : C 𝔒 N j} (hxy : ofG 𝔒 N i x = ofG 𝔒 N j y) : g i x = g j y := by
  have hk1 : i ≤ max i j := le_max_left _ _
  have hk2 : j ≤ max i j := le_max_right _ _
  rw [← toDirectLimit_transition hk1, ← toDirectLimit_transition hk2, ← sub_eq_zero, ← map_sub] at hxy
  obtain ⟨l, hl, hz⟩ := exists_transition_eq_zero_of_toDirectLimit_eq_zero hxy
  rw [map_sub, sub_eq_zero, τ_τ, τ_τ] at hz
  rw [← hg i l (hk1.trans hl) x, ← hg j l (hk2.trans hl) y, hz]

def directLimitLiftFun (g : ∀ a, C 𝔒 N a →+ P) (z : TailModule 𝔒 N) : P :=
  g (exists_toDirectLimit_eq z).choose (exists_toDirectLimit_eq z).choose_spec.choose

theorem directLimitLiftFun_of (g : ∀ a, C 𝔒 N a →+ P) (hg : ∀ i j (h : i ≤ j) x, g j (τ 𝔒 N i j h x) = g i x)
    (a : ℕ) (x : C 𝔒 N a) : directLimitLiftFun g (ofG 𝔒 N a x) = g a x :=
  compatible_eq_of_toDirectLimit_eq g hg (exists_toDirectLimit_eq (ofG 𝔒 N a x)).choose_spec.choose_spec

def directLimitLiftAddHom (g : ∀ a, C 𝔒 N a →+ P) (hg : ∀ i j (h : i ≤ j) x, g j (τ 𝔒 N i j h x) = g i x) :
    TailModule 𝔒 N →+ P where
  toFun := directLimitLiftFun g
  map_zero' := by rw [← map_zero (ofG 𝔒 N 0), directLimitLiftFun_of g hg, map_zero]
  map_add' z₁ z₂ := by
    obtain ⟨i, x, rfl⟩ := exists_toDirectLimit_eq z₁
    obtain ⟨j, y, rfl⟩ := exists_toDirectLimit_eq z₂
    rw [← toDirectLimit_transition (le_max_left i j) x, ← toDirectLimit_transition (le_max_right i j) y, ← map_add, directLimitLiftFun_of g hg,
      directLimitLiftFun_of g hg, directLimitLiftFun_of g hg, map_add]

theorem directLimitLiftAddHom_of (g : ∀ a, C 𝔒 N a →+ P) (hg : ∀ i j (h : i ≤ j) x, g j (τ 𝔒 N i j h x) = g i x)
    (a : ℕ) (x : C 𝔒 N a) : directLimitLiftAddHom g hg (ofG 𝔒 N a x) = g a x := directLimitLiftFun_of g hg a x

end LiftA

section Shifts
variable {N₀ : ModuleCat.{0} 𝔒}

variable (N₀) in
def σlev (a : ℕ) : C 𝔒 ↑(ConstantModule N₀) a →+ C 𝔒 ↑(ConstantModule N₀) (a + 1) :=
  levelAddHom₂ a (a + 1) (ShiftTensorMap a N₀) (fun _ _ hm => Tt_mem hm)

variable (N₀) in
def Γlev (a : ℕ) : C 𝔒 ↑(ConstantModule N₀) a →+ C 𝔒 ↑(ConstantModule N₀) a :=
  levelAddHomSucc a a (Γt N₀) (fun _ _ hm => Γt_mem hm)

theorem σlev_mk {a : ℕ} (x : C 𝔒 ↑(ConstantModule N₀) a) (b : ℕ) {n : ↑(ConstantModule N₀)}
    (hn : x.1 b = Submodule.Quotient.mk n) : (σlev N₀ a x).1 b = Submodule.Quotient.mk (ShiftTensorMap a N₀ n) := by
  rw [σlev, levelAddHom_apply, hn]; rfl

theorem Γlev_mk {a : ℕ} (x : C 𝔒 ↑(ConstantModule N₀) a) (b : ℕ) {n : ↑(ConstantModule N₀)}
    (hn : x.1 (b + 1) = Submodule.Quotient.mk n) : (Γlev N₀ a x).1 b = Submodule.Quotient.mk (Γt N₀ n) := by
  rw [Γlev, levelAddHomSucc_apply, hn]; rfl

theorem σlev_τ {i j : ℕ} (h : i ≤ j) (x : C 𝔒 ↑(ConstantModule N₀) i) :
    σlev N₀ j (τ 𝔒 _ i j h x) = τ 𝔒 _ (i + 1) (j + 1) (Nat.succ_le_succ h) (σlev N₀ i x) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
  apply C_ext
  intro b
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (x.1 b)
  rw [σlev_mk _ b (τ_mk h x b hn.symm), τ_mk _ _ b (σlev_mk x b hn.symm),
    show i + k - i = k by omega, show i + k + 1 - (i + 1) = k by omega, Tt_s_pow]

theorem Γlev_τ {i j : ℕ} (h : i ≤ j) (x : C 𝔒 ↑(ConstantModule N₀) i) :
    Γlev N₀ j (τ 𝔒 _ i j h x) = τ 𝔒 _ i j h (Γlev N₀ i x) := by
  apply C_ext
  intro b
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (x.1 (b + 1))
  rw [Γlev_mk _ b (τ_mk h x (b + 1) hn.symm), τ_mk _ _ b (Γlev_mk x b hn.symm), Γt_s_pow]

variable (N₀) in
def sh0 : TailModule 𝔒 ↑(ConstantModule N₀) →+ TailModule 𝔒 ↑(ConstantModule N₀) :=
  directLimitLiftAddHom (fun a => (ofG 𝔒 _ (a + 1)).toAddMonoidHom.comp (σlev N₀ a)) (fun i j h x => by
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    rw [σlev_τ h x, toDirectLimit_transition])

variable (N₀) in
def sh1 : TailModule 𝔒 ↑(ConstantModule N₀) →+ TailModule 𝔒 ↑(ConstantModule N₀) :=
  directLimitLiftAddHom (fun a => (ofG 𝔒 _ a).toAddMonoidHom.comp (Γlev N₀ a)) (fun i j h x => by
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    rw [Γlev_τ h x, toDirectLimit_transition])

theorem shiftSInv_toDirectLimit (a : ℕ) (x : C 𝔒 ↑(ConstantModule N₀) a) : sh0 N₀ (ofG 𝔒 _ a x) = ofG 𝔒 _ (a + 1) (σlev N₀ a x) :=
  directLimitLiftAddHom_of _ _ a x

theorem shiftGammaInv_toDirectLimit (a : ℕ) (x : C 𝔒 ↑(ConstantModule N₀) a) : sh1 N₀ (ofG 𝔒 _ a x) = ofG 𝔒 _ a (Γlev N₀ a x) :=
  directLimitLiftAddHom_of _ _ a x

end Shifts

section Props
variable {N₀ : ModuleCat.{0} 𝔒}

theorem C_smul_mk {N : Type} [AddCommGroup N] [Module (DiscRing₂ 𝔒) N] {a : ℕ} (r : DiscRing₂ 𝔒) (x : C 𝔒 N a) (b : ℕ)
    {n : N} (hn : x.1 b = Submodule.Quotient.mk n) : (r • x).1 b = Submodule.Quotient.mk (r • n) := by
  show r • x.1 b = _
  rw [hn]
  rfl

theorem levelShiftSInv_levelLinearMap {N₁ : ModuleCat.{0} 𝔒} (f : N₀ ⟶ N₁) (c : ℕ) (x : C 𝔒 ↑(ConstantModule N₀) c) :
    σlev N₁ c (levelLinearMap c ((ArtinAllFields.OperatorCalculus.tens (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)).F.map f).hom x) =
      levelLinearMap (c + 1) ((ArtinAllFields.OperatorCalculus.tens (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)).F.map f).hom (σlev N₀ c x) := by
  apply C_ext
  intro b
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (x.1 b)
  rw [σlev_mk _ b (levelLinearMap_mk _ _ x b hn.symm), levelLinearMap_mk _ _ _ b (σlev_mk x b hn.symm), Tt_nat]

theorem levelShiftGammaInv_levelLinearMap {N₁ : ModuleCat.{0} 𝔒} (f : N₀ ⟶ N₁) (c : ℕ) (x : C 𝔒 ↑(ConstantModule N₀) c) :
    Γlev N₁ c (levelLinearMap c ((ArtinAllFields.OperatorCalculus.tens (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)).F.map f).hom x) =
      levelLinearMap c ((ArtinAllFields.OperatorCalculus.tens (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)).F.map f).hom (Γlev N₀ c x) := by
  apply C_ext
  intro b
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (x.1 (b + 1))
  rw [Γlev_mk _ b (levelLinearMap_mk _ _ x (b + 1) hn.symm), levelLinearMap_mk _ _ _ b (Γlev_mk x b hn.symm), Γt_nat]

theorem s_σlev (a : ℕ) (x : C 𝔒 ↑(ConstantModule N₀) a) :
    DiscRing₂.s 𝔒 • σlev N₀ a x = τ 𝔒 _ a (a + 1) (Nat.le_succ a) x := by
  apply C_ext
  intro b
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (x.1 b)
  rw [C_smul_mk _ _ b (σlev_mk x b hn.symm), τ_mk _ x b hn.symm, Submodule.Quotient.eq,
    show a + 1 - a = 1 by omega, pow_one, ← smul_sub]
  exact smul_mem_of_mul_mem (DiscRing₂.s 𝔒) (K := J 𝔒 a b) (K' := J 𝔒 (a + 1) b)
    (fun y hy => by simpa using s_pow_mul_mem (k := 1) hy) (Tt_sub a b n)

theorem Γlev_γ (a : ℕ) (x : C 𝔒 ↑(ConstantModule N₀) a) : Γlev N₀ a (DiscRing₂.γ 𝔒 • x) = x := by
  apply C_ext
  intro b
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (x.1 (b + 1))
  rw [Γlev_mk _ b (C_smul_mk _ x (b + 1) hn.symm), Γt_γ, ← level_compat_succ x b, ← hn, πQ_mk]

theorem σlev_Γlev (a : ℕ) (x : C 𝔒 ↑(ConstantModule N₀) a) :
    σlev N₀ a (Γlev N₀ a x) = Γlev N₀ (a + 1) (σlev N₀ a x) := by
  apply C_ext
  intro b
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (x.1 (b + 1))
  rw [σlev_mk _ b (Γlev_mk x b hn.symm), Γlev_mk _ b (σlev_mk x (b + 1) hn.symm), Tt_Γt]

theorem σlev_γ (a : ℕ) (x : C 𝔒 ↑(ConstantModule N₀) a) :
    σlev N₀ a (DiscRing₂.γ 𝔒 • x) = DiscRing₂.γ 𝔒 • σlev N₀ a x := by
  apply C_ext
  intro b
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (x.1 b)
  rw [σlev_mk _ b (C_smul_mk _ x b hn.symm), C_smul_mk _ _ b (σlev_mk x b hn.symm), Tt_γ]

theorem Γlev_s (a : ℕ) (x : C 𝔒 ↑(ConstantModule N₀) a) :
    Γlev N₀ a (DiscRing₂.s 𝔒 • x) = DiscRing₂.s 𝔒 • Γlev N₀ a x := by
  apply C_ext
  intro b
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (x.1 (b + 1))
  have e := Γt_s_pow (N₀ := N₀) 1 n
  rw [pow_one] at e
  rw [Γlev_mk _ b (C_smul_mk _ x (b + 1) hn.symm), C_smul_mk _ _ b (Γlev_mk x b hn.symm), e]

end Props

variable (𝔒) in
theorem G_shift : ∃ shift : Fin 2 → ∀ N : ModuleCat.{0} 𝔒,
      AddMonoid.End ((TailFunctor 𝔒).obj ((ArtinAllFields.OperatorCalculus.tens (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)).F.obj N)),
    (∀ a N N' (f : N ⟶ N') v, shift a N' (((TailFunctor 𝔒).map ((ArtinAllFields.OperatorCalculus.tens (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)).F.map f)).hom v)
        = ((TailFunctor 𝔒).map ((ArtinAllFields.OperatorCalculus.tens (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)).F.map f)).hom (shift a N v)) ∧
    (∀ N v, DiscRing₂.s 𝔒 • shift 0 N v = v) ∧
    (∀ N v, shift 1 N (DiscRing₂.γ 𝔒 • v) = v) ∧
    (∀ N v, shift 0 N (shift 1 N v) = shift 1 N (shift 0 N v) ∧
      shift 0 N (DiscRing₂.γ 𝔒 • v) = DiscRing₂.γ 𝔒 • shift 0 N v ∧ shift 1 N (DiscRing₂.s 𝔒 • v) = DiscRing₂.s 𝔒 • shift 1 N v) := by
  refine ⟨fun i N => if i = 0 then sh0 N else sh1 N, ?_, ?_, ?_, ?_⟩
  · intro a N N' f v
    obtain ⟨c, x, hx⟩ := exists_toDirectLimit_eq (v : TailModule 𝔒 ↑(ConstantModule N))
    subst hx
    fin_cases a
    · show sh0 N' (Gmap _ (ofG 𝔒 _ c x)) = Gmap _ (sh0 N (ofG 𝔒 _ c x))
      rw [tailMap_of, shiftSInv_toDirectLimit, shiftSInv_toDirectLimit, tailMap_of, levelShiftSInv_levelLinearMap]
    · show sh1 N' (Gmap _ (ofG 𝔒 _ c x)) = Gmap _ (sh1 N (ofG 𝔒 _ c x))
      rw [tailMap_of, shiftGammaInv_toDirectLimit, shiftGammaInv_toDirectLimit, tailMap_of, levelShiftGammaInv_levelLinearMap]
  · intro N v
    obtain ⟨a, x, hx⟩ := exists_toDirectLimit_eq (v : TailModule 𝔒 ↑(ConstantModule N))
    subst hx
    show DiscRing₂.s 𝔒 • sh0 N (ofG 𝔒 _ a x) = ofG 𝔒 _ a x
    rw [shiftSInv_toDirectLimit, smul_toDirectLimit, s_σlev, toDirectLimit_transition]
  · intro N v
    obtain ⟨a, x, hx⟩ := exists_toDirectLimit_eq (v : TailModule 𝔒 ↑(ConstantModule N))
    subst hx
    show sh1 N (DiscRing₂.γ 𝔒 • ofG 𝔒 _ a x) = ofG 𝔒 _ a x
    rw [smul_toDirectLimit, shiftGammaInv_toDirectLimit, Γlev_γ]
  · intro N v
    obtain ⟨a, x, hx⟩ := exists_toDirectLimit_eq (v : TailModule 𝔒 ↑(ConstantModule N))
    subst hx
    refine ⟨?_, ?_, ?_⟩
    · show sh0 N (sh1 N (ofG 𝔒 _ a x)) = sh1 N (sh0 N (ofG 𝔒 _ a x))
      rw [shiftGammaInv_toDirectLimit, shiftSInv_toDirectLimit, shiftSInv_toDirectLimit, shiftGammaInv_toDirectLimit, σlev_Γlev]
    · show sh0 N (DiscRing₂.γ 𝔒 • ofG 𝔒 _ a x) = DiscRing₂.γ 𝔒 • sh0 N (ofG 𝔒 _ a x)
      rw [smul_toDirectLimit, shiftSInv_toDirectLimit, shiftSInv_toDirectLimit, smul_toDirectLimit, σlev_γ]
    · show sh1 N (DiscRing₂.s 𝔒 • ofG 𝔒 _ a x) = DiscRing₂.s 𝔒 • sh1 N (ofG 𝔒 _ a x)
      rw [smul_toDirectLimit, shiftGammaInv_toDirectLimit, shiftGammaInv_toDirectLimit, smul_toDirectLimit, Γlev_s]

end ArtinAllFieldsProofs.AdicTailFunctor
