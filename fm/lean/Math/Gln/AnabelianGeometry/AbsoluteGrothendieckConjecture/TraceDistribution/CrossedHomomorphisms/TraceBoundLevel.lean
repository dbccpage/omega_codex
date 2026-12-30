import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.GroupRingTrace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.RationalHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.LargerPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PadicAlgebra.BinomialEstimate

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem levelCrossedHom_add {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]} {n : ℕ}
    {c c' : F → levelGroupRing p h n} (hc : isContinuousCrossedHom p V π n c) (hc' : isContinuousCrossedHom p V π n c') :
    isContinuousCrossedHom p V π n (fun y => c y + c' y) := by
  refine ⟨fun q => (hc.1 q).add (hc'.1 q), fun x hx y hy => ?_⟩
  beta_reduce
  rw [hc.2 x hx y hy, hc'.2 x hx y hy, mul_add]
  abel

theorem levelCrossedHom_sub {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]} {n : ℕ}
    {c c' : F → levelGroupRing p h n} (hc : isContinuousCrossedHom p V π n c) (hc' : isContinuousCrossedHom p V π n c') :
    isContinuousCrossedHom p V π n (fun y => c y - c' y) := by
  refine ⟨fun q => (hc.1 q).sub (hc'.1 q), fun x hx y hy => ?_⟩
  beta_reduce
  rw [hc.2 x hx y hy, hc'.2 x hx y hy, mul_sub]
  abel

theorem levelCrossedHom_smul {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]} {n : ℕ}
    {c : F → levelGroupRing p h n} (t : ℤ_[p]) (hc : isContinuousCrossedHom p V π n c) :
    isContinuousCrossedHom p V π n (fun y => t • c y) := by
  refine ⟨fun q => continuousOn_const.mul (hc.1 q), fun x hx y hy => ?_⟩
  beta_reduce
  rw [hc.2 x hx y hy, smul_add, mul_smul_comm]

theorem levelCrossedHom_of_mul {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]} {n : ℕ}
    {c : F → levelGroupRing p h n} (g : levelQuotientGroup₂ p h n) (hc : isContinuousCrossedHom p V π n c) :
    isContinuousCrossedHom p V π n (fun y => groupRingOf p g * c y) := by
  refine ⟨fun q => ?_, fun x hx y hy => ?_⟩
  · have e : (fun y => (groupRingOf p g * c y).coeff q) = fun y => (c y).coeff (-g + q) := by
      funext y
      simp only [groupRingOf, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
    rw [e]
    exact hc.1 _
  · beta_reduce
    rw [hc.2 x hx y hy, mul_add, mul_left_comm]

theorem levelCrossedHom_comp_pow {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]} {n : ℕ} (T : MulAut F)
    (hT : ∀ c, isContinuousCrossedHom p V π n c → isContinuousCrossedHom p V π n (fun y => c (T y))) (a : ℕ) :
    ∀ c, isContinuousCrossedHom p V π n c → isContinuousCrossedHom p V π n (fun y => c ((T ^ a : MulAut F) y)) := by
  induction a with
  | zero => intro c hc; simpa using hc
  | succ a ih =>
    intro c hc
    have := ih _ (hT c hc)
    simpa only [pow_succ', MulAut.mul_apply] using this

theorem pow_crossedHomCoords_eq_comp_pow {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]} {n r : ℕ} (x : Fin r → F)
    (T : MulAut F) (Ψ : (Fin r → levelGroupRing p h n) →ₗ[levelGroupRing p h n] (Fin r → levelGroupRing p h n))
    (hT : ∀ c, isContinuousCrossedHom p V π n c → isContinuousCrossedHom p V π n (fun y => c (T y)))
    (hΨ : ∀ c, isContinuousCrossedHom p V π n c → Ψ (crossedHomCoords p x c) = crossedHomCoords p x (fun y => c (T y))) (a : ℕ) :
    ∀ c, isContinuousCrossedHom p V π n c →
      (Ψ ^ a) (crossedHomCoords p x c) = crossedHomCoords p x (fun y => c ((T ^ a : MulAut F) y)) := by
  induction a with
  | zero => intro c hc; simp
  | succ a ih =>
    intro c hc
    rw [pow_succ, Module.End.mul_apply, hΨ c hc, ih _ (hT c hc)]
    simp only [pow_succ', MulAut.mul_apply]

def padicHomToRationalHom (N : Subgroup F) (g : F → ℤ_[p]) (hg : IsHom p N g) : ContinuousPadicHoms p N :=
  ⟨fun y => ((g y : ℤ_[p]) : ℚ_[p]),
    continuous_subtype_val.comp hg.1.domRestrict,
    fun a b => by
      show ((g ((a : F) * b) : ℤ_[p]) : ℚ_[p]) = (g a : ℚ_[p]) + (g b : ℚ_[p])
      rw [hg.2 _ a.2 _ b.2, PadicInt.coe_add]⟩

theorem padicHomToRationalHom_apply (N : Subgroup F) (g : F → ℤ_[p]) (hg : IsHom p N g) (y : N) :
    (padicHomToRationalHom p N g hg : N → ℚ_[p]) y = ((g y : ℤ_[p]) : ℚ_[p]) := rfl


theorem ap_bar_mul {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]}
    (hπ : ∀ i, IsHom p V (π i)) (n : ℕ) {x y : F} (hx : x ∈ V) (hy : y ∈ V) :
    levelClass₂ p π n (x * y) = levelClass₂ p π n x + levelClass₂ p π n y := by
  funext i
  simp only [levelClass₂, Pi.add_apply, (hπ i).2 x hx y hy, map_add]

theorem ap_bar_one {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]}
    (hπ : ∀ i, IsHom p V (π i)) (n : ℕ) : levelClass₂ p π n 1 = 0 := by
  have h1 := ap_bar_mul p hπ n V.one_mem V.one_mem
  rw [mul_one] at h1
  linear_combination -h1

theorem ap_bar_conj {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]}
    (hπ : ∀ i, IsHom p V (π i)) (n : ℕ) {d g : F} (hd : d ∈ V) (hg : g ∈ V) :
    levelClass₂ p π n (d * g * d⁻¹) = levelClass₂ p π n g := by
  have h1 := ap_bar_mul p hπ n (V.mul_mem hd hg) (V.inv_mem hd)
  have h2 := ap_bar_mul p hπ n hd hg
  have h3 := ap_bar_mul p hπ n hd (V.inv_mem hd)
  rw [mul_inv_cancel, ap_bar_one p hπ n] at h3
  rw [h1, h2]
  linear_combination -h3

theorem crossedHomCoords_add {h n r : ℕ} (x : Fin r → F) (c c' : F → levelGroupRing p h n) :
    crossedHomCoords p x (fun y => c y + c' y) = crossedHomCoords p x c + crossedHomCoords p x c' := rfl

theorem crossedHomCoords_sub {h n r : ℕ} (x : Fin r → F) (c c' : F → levelGroupRing p h n) :
    crossedHomCoords p x (fun y => c y - c' y) = crossedHomCoords p x c - crossedHomCoords p x c' := rfl

theorem crossedHomCoords_smul {h n r : ℕ} (x : Fin r → F) (t : ℤ_[p]) (c : F → levelGroupRing p h n) :
    crossedHomCoords p x (fun y => t • c y) = t • crossedHomCoords p x c := rfl

theorem crossedHomCoords_of_mul {h n r : ℕ} (x : Fin r → F) (g : levelQuotientGroup₂ p h n) (c : F → levelGroupRing p h n) :
    crossedHomCoords p x (fun y => groupRingOf p g * c y) = groupRingOf p g • crossedHomCoords p x c := rfl

end Group

theorem ap_lvl (hTrR : groupRingLinearTraceBound p) (hTrZ : traceThroughLattice p) (hLev : levelSubgroupIsKernel p)
    (hSh : crossedHomsLevelHomsCorrespondence p) : traceBoundAtLevel p := by
  intro F _ _ _ _ _ _ φ E m V h π r x k n Z Ψ hφ hE hV hCo hx hPSn d hd c hc i Φ hΦ
  obtain ⟨hKV, hTV, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hPSn
  obtain ⟨hNN, hNS, hNo, -⟩ := hLev F V h π hV hCo n
  obtain ⟨hS1, hS2, hS3, hS4⟩ := hSh F V h π hV hCo n
  obtain ⟨-, -, hnorm, -⟩ := AbsoluteGrothendieck.SecondMomentModules.Pure.E1_thm p E hE
  have hsub : ∀ y, y ∈ LevelKernelClosure p n V → y ∈ V := fun y hy => ((hNN y).1 ((hNS y).1 hy)).1
  have hNopen : IsOpen ((LevelKernelClosure p n V : Subgroup F) : Set F) := by
    rw [show ((LevelKernelClosure p n V : Subgroup F) : Set F) = NN p n V from Set.ext fun y => hNS y]
    exact hNo
  set T : MulAut F := φ ^ p ^ (n + k) with hTdef
  have hTq : (T ^ p ^ i : MulAut F) = φ ^ p ^ (n + k + i) := by
    rw [hTdef, ← pow_mul, ← pow_add]
  have hTa : ∀ a : ℕ, ∀ y ∈ V, y⁻¹ * (T ^ a : MulAut F) y ∈ LevelKernelClosure p n V := by
    intro a
    induction a with
    | zero => intro y _; simp
    | succ a ih =>
      intro y hy
      have hTy : T y ∈ V := (hKV y).2 hy
      have := (LevelKernelClosure p n V).mul_mem ((hNS _).2 (hTV y hy)) (ih _ hTy)
      rw [pow_succ, MulAut.mul_apply]
      simpa [mul_assoc] using this
  have hKσV : Keeps (T ^ p ^ i : MulAut F) V := keeps_mulAut_pow₂ _ _ hKV _
  have hKσ : Keeps (T ^ p ^ i : MulAut F) (LevelKernelClosure p n V) := by
    intro y
    constructor
    · intro hy
      have hyV : y ∈ V := (hKσV y).1 (hsub _ hy)
      have := (LevelKernelClosure p n V).mul_mem hy ((LevelKernelClosure p n V).inv_mem (hTa (p ^ i) y hyV))
      simpa [mul_assoc] using this
    · intro hy
      have := (LevelKernelClosure p n V).mul_mem hy (hTa (p ^ i) y (hsub _ hy))
      simpa using this
  have hΦ' : ∀ (lam : ContinuousPadicHoms p (LevelKernelClosure p n V)) (w : LevelKernelClosure p n V),
      (Φ lam : LevelKernelClosure p n V → ℚ_[p]) w =
        (lam : LevelKernelClosure p n V → ℚ_[p]) ⟨(T ^ p ^ i : MulAut F) w, (hKσ _).2 w.2⟩ :=
    fun lam w => hΦ lam w _ (congrArg (fun f : MulAut F => f (w : F)) hTq)
  have hCrσ : ∀ cc, isContinuousCrossedHom p V π n cc → isContinuousCrossedHom p V π n (fun y => cc ((T ^ p ^ i : MulAut F) y)) :=
    levelCrossedHom_comp_pow p T h5 _
  have hΨσ : ∀ cc, isContinuousCrossedHom p V π n cc → (Ψ ^ p ^ i) (crossedHomCoords p x cc) =
      crossedHomCoords p x (fun y => cc ((T ^ p ^ i : MulAut F) y)) := pow_crossedHomCoords_eq_comp_pow p x T Ψ h5 h6 _
  have hΨZ : ∀ z ∈ Z, Ψ z ∈ Z := by
    intro z hz
    obtain ⟨cc, hcc, rfl⟩ := h2 z hz
    rw [h6 cc hcc]
    exact h1 _ (h5 cc hcc)
  set Y := Ψ ^ p ^ i with hYdef
  have hYZ : ∀ z ∈ Z, Y z ∈ Z := by
    intro z hz
    obtain ⟨cc, hcc, rfl⟩ := h2 z hz
    rw [hΨσ cc hcc]
    exact h1 _ (hCrσ cc hcc)
  set e : ℤ_[p] := E ((p : ℤ_[p]) ^ (n + k + i) * m) with hedef
  have hpowe : ∀ a : ℕ, ∀ v, (Ψ ^ a) v - (E ((p : ℤ_[p]) ^ (n + k) * m)) ^ a • v ∈ Z := by
    intro a
    induction a with
    | zero => intro v; simp
    | succ a ih =>
      intro v
      have e1 : (Ψ ^ (a + 1)) v - (E ((p : ℤ_[p]) ^ (n + k) * m)) ^ (a + 1) • v =
          Ψ ((Ψ ^ a) v - (E ((p : ℤ_[p]) ^ (n + k) * m)) ^ a • v) +
            (E ((p : ℤ_[p]) ^ (n + k) * m)) ^ a • (Ψ v - E ((p : ℤ_[p]) ^ (n + k) * m) • v) := by
        rw [pow_succ' Ψ, Module.End.mul_apply, map_sub, LinearMap.map_smul_of_tower, smul_sub,
          smul_smul, ← pow_succ]
        abel
      rw [e1]
      exact Z.add_mem (hΨZ _ (ih v)) (Z.smul_of_tower_mem _ (h7 v))
  have hEq : E ((p : ℤ_[p]) ^ (n + k) * m) ^ p ^ i = e := by
    rw [hedef, ← isExp_map_natCast_mul p E hE]
    congr 1
    push_cast
    ring
  have hYe : ∀ v, Y v - e • v ∈ Z := fun v => by rw [← hEq]; exact hpowe _ v
  have hP1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have he1 : ‖e - 1‖ ≤ (p : ℝ) ^ (-((i + 2 : ℕ) : ℤ)) := by
    rw [hedef, hnorm, norm_mul, PadicInt.norm_p_pow]
    have hq : ‖E 1 - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := hE.2.2.1 1
    have hm1 : ‖m‖ ≤ 1 := PadicInt.norm_le_one m
    have hz : (p : ℝ) ^ (-((n + k + i : ℕ) : ℤ)) ≤ (p : ℝ) ^ (-(i : ℤ)) :=
      zpow_le_zpow_right₀ hP1 (by push_cast; omega)
    have hpos : (0 : ℝ) < p := by linarith
    calc (p : ℝ) ^ (-((n + k + i : ℕ) : ℤ)) * ‖m‖ * ‖E 1 - 1‖
        ≤ (p : ℝ) ^ (-(i : ℤ)) * 1 * (p : ℝ) ^ (-2 : ℤ) := by
          apply mul_le_mul (mul_le_mul hz hm1 (norm_nonneg _) (by positivity)) hq
            (norm_nonneg _) (by positivity)
      _ = (p : ℝ) ^ (-((i + 2 : ℕ) : ℤ)) := by
          rw [mul_one, ← zpow_add₀ hpos.ne']
          congr 1
          push_cast
          ring
  obtain ⟨t, ht⟩ : (p : ℤ_[p]) ^ (i + 2) ∣ e - 1 :=
    Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow (e - 1) (i + 2)).1 he1)
  set X : Module.End (levelGroupRing p h n) (Fin r → levelGroupRing p h n) :=
    (Y - 1) * (Y - (algebraMap ℤ_[p] (levelGroupRing p h n) e) • 1) with hXdef
  have hXv : ∀ v, X v = Y (Y v - e • v) - (Y v - e • v) := by
    intro v
    simp only [hXdef, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
      LinearMap.smul_apply, algebraMap_smul]
  have hXdiv : ∀ v, ∃ w, X v = (p : ℤ_[p]) ^ (2 * i + 4) • w := by
    intro v
    obtain ⟨w1, hw1⟩ := h8 i v
    have hu : Y v - e • v = (p : ℤ_[p]) ^ (i + 2) • (w1 - t • v) := by
      have e0 : Y v - e • v = (Y v - v) - (e - 1) • v := by
        rw [sub_smul, one_smul]
        abel
      rw [e0, hw1, ht, mul_smul, ← smul_sub]
    obtain ⟨w2, hw2⟩ := h8 i (w1 - t • v)
    refine ⟨w2, ?_⟩
    rw [hXv, hu, LinearMap.map_smul_of_tower, ← smul_sub, hw2, smul_smul, ← pow_add]
    congr 2
    ring
  have hXZ : ∀ v, X v ∈ Z := fun v => by
    rw [hXv]
    exact Z.sub_mem (hYZ _ (hYe v)) (hYe v)
  set G : Module.End (levelGroupRing p h n) (Fin r → levelGroupRing p h n) := groupRingOf p (levelClass₂ p π n d) • X with hGdef
  have hGv : ∀ v, G v = groupRingOf p (levelClass₂ p π n d) • X v := fun v => rfl
  have hGZ : ∀ v, G v ∈ Z := fun v => by rw [hGv]; exact Z.smul_mem _ (hXZ v)
  have hTr := hTrR h n r (2 * i + 4) G (fun j => by
    obtain ⟨w, hw⟩ := hXdiv (Pi.single j 1)
    exact ⟨groupRingOf p (levelClass₂ p π n d) • w, by rw [hGv, hw, smul_comm]⟩)
  let Z' : Submodule ℤ_[p] (Fin r → levelGroupRing p h n) := Z.restrictScalars ℤ_[p]
  have hcz : ∀ z : Z', ∃ cc, isContinuousCrossedHom p V π n cc ∧ crossedHomCoords p x cc = z := fun z => h2 z z.2
  choose cz hczCr hczcrd using hcz
  have huniq : ∀ c1 c2, isContinuousCrossedHom p V π n c1 → isContinuousCrossedHom p V π n c2 → crossedHomCoords p x c1 = crossedHomCoords p x c2 →
      ∀ y : LevelKernelClosure p n V, crossedHomZeroCoeff p c1 y = crossedHomZeroCoeff p c2 y := by
    intro c1 c2 hc1 hc2 he y
    simp only [crossedHomZeroCoeff, h3 c1 c2 hc1 hc2 he y (hsub _ y.2)]
  let Sf : Z' → ContinuousPadicHoms p (LevelKernelClosure p n V) := fun z =>
    padicHomToRationalHom p (LevelKernelClosure p n V) (crossedHomZeroCoeff p (cz z)) (hS1 _ (hczCr z))
  have hSf : ∀ z (y : LevelKernelClosure p n V), (Sf z : LevelKernelClosure p n V → ℚ_[p]) y = ((crossedHomZeroCoeff p (cz z) y : ℤ_[p]) : ℚ_[p]) :=
    fun z y => rfl
  have hSadd : ∀ z1 z2, Sf (z1 + z2) = Sf z1 + Sf z2 := by
    intro z1 z2
    apply Subtype.ext
    funext y
    rw [Submodule.coe_add, Pi.add_apply, hSf, hSf, hSf,
      huniq _ (fun w => cz z1 w + cz z2 w) (hczCr _) (levelCrossedHom_add p (hczCr z1) (hczCr z2))
        (by rw [hczcrd, crossedHomCoords_add, hczcrd, hczcrd]; rfl) y]
    simp only [crossedHomZeroCoeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, PadicInt.coe_add]
  let S : Z' →+ ContinuousPadicHoms p (LevelKernelClosure p n V) := AddMonoidHom.mk' Sf hSadd
  have hS : ∀ z (y : LevelKernelClosure p n V), (S z : LevelKernelClosure p n V → ℚ_[p]) y = ((crossedHomZeroCoeff p (cz z) y : ℤ_[p]) : ℚ_[p]) :=
    fun z y => rfl
  have hSsm : ∀ (a : ℤ_[p]) (z : Z'), S (a • z) = (a : ℚ_[p]) • S z := by
    intro a z
    apply Subtype.ext
    funext y
    rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hS, hS,
      huniq _ (fun w => a • cz z w) (hczCr _) (levelCrossedHom_smul p a (hczCr z))
        (by rw [hczcrd, crossedHomCoords_smul, hczcrd]; rfl) y]
    simp only [crossedHomZeroCoeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, PadicInt.coe_mul]
  set G' : Module.End ℚ_[p] (ContinuousPadicHoms p (LevelKernelClosure p n V)) :=
    c * ((Φ - 1) * (Φ - ((e : ℤ_[p]) : ℚ_[p]) • 1)) with hG'def
  have hint : ∀ z : Z', S ⟨G z, hGZ z⟩ = G' (S z) := by
    intro z
    have hcc : isContinuousCrossedHom p V π n (cz z) := hczCr z
    let c1 : F → levelGroupRing p h n := fun y => cz z ((T ^ p ^ i : MulAut F) y)
    let c2 : F → levelGroupRing p h n := fun y => c1 ((T ^ p ^ i : MulAut F) y)
    have hc1 : isContinuousCrossedHom p V π n c1 := hCrσ _ hcc
    have hc2 : isContinuousCrossedHom p V π n c2 := hCrσ c1 hc1
    let c' : F → levelGroupRing p h n := fun y => (c2 y - e • c1 y) - (c1 y - e • cz z y)
    have hc' : isContinuousCrossedHom p V π n c' :=
      levelCrossedHom_sub p (levelCrossedHom_sub p hc2 (levelCrossedHom_smul p e hc1))
        (levelCrossedHom_sub p hc1 (levelCrossedHom_smul p e hcc))
    let cG : F → levelGroupRing p h n := fun y => groupRingOf p (levelClass₂ p π n d) * c' y
    have hcG : isContinuousCrossedHom p V π n cG := levelCrossedHom_of_mul p _ hc'
    have hcrdG : crossedHomCoords p x cG = G z := by
      have hz : crossedHomCoords p x (cz z) = (z : Fin r → levelGroupRing p h n) := hczcrd z
      have hY1 : Y (z : Fin r → levelGroupRing p h n) = crossedHomCoords p x c1 := by rw [← hz]; exact hΨσ _ hcc
      have hY2 : Y (crossedHomCoords p x c1) = crossedHomCoords p x c2 := hΨσ c1 hc1
      rw [hGv, hXv, hY1, map_sub, LinearMap.map_smul_of_tower, hY1, hY2, ← hz]
      rfl
    apply Subtype.ext
    funext y
    have hyNN : (y : F) ∈ NN p n V := (hNS _).1 y.2
    have hyV : (y : F) ∈ V := hsub _ y.2
    have hw : d * (y : F) * d⁻¹ ∈ LevelKernelClosure p n V := by
      rw [hNS, hNN]
      exact ⟨V.mul_mem (V.mul_mem hd hyV) (V.inv_mem hd),
        by rw [ap_bar_conj p hCo.1 n hd hyV]; exact ((hNN _).1 hyNN).2⟩
    let w : LevelKernelClosure p n V := ⟨d * y * d⁻¹, hw⟩
    rw [hS, huniq _ cG (hczCr _) hcG (by rw [hczcrd]; exact hcrdG.symm) y,
      show crossedHomZeroCoeff p cG y = crossedHomZeroCoeff p c' (d * y * d⁻¹) from hS4 c' hc' d hd y hyNN,
      hG'def, Module.End.mul_apply, hc _ y w rfl]
    simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
      LinearMap.smul_apply, Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hΦ', hS]
    simp only [c', c2, c1, w, crossedHomZeroCoeff, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
      Finsupp.sub_apply, smul_eq_mul, PadicInt.coe_sub, PadicInt.coe_mul]
  have hker : ∀ z : Z', S z = 0 → G z = 0 := by
    intro z hz0
    have h0 : ∀ y ∈ NN p n V, crossedHomZeroCoeff p (cz z) y = 0 := by
      intro y hy
      have := congrArg (fun lam : ContinuousPadicHoms p (LevelKernelClosure p n V) => (lam : LevelKernelClosure p n V → ℚ_[p]) ⟨y, (hNS y).2 hy⟩) hz0
      simp only [hS, ZeroMemClass.coe_zero, Pi.zero_apply] at this
      exact Subtype.ext this
    have hc0 := hS3 _ (hczCr z) h0
    have hfix : ∀ y ∈ V, cz z ((T ^ p ^ i : MulAut F) y) = cz z y := by
      intro y hy
      have hu : y⁻¹ * (T ^ p ^ i : MulAut F) y ∈ NN p n V := (hNS _).1 (hTa _ y hy)
      have := (hczCr z).2 y hy _ (hsub _ ((hNS _).2 hu))
      rw [mul_inv_cancel_left, hc0 _ hu, mul_zero, add_zero] at this
      exact this
    have hYz : Y (z : Fin r → levelGroupRing p h n) = z := by
      rw [← hczcrd z, hΨσ _ (hczCr z)]
      funext j
      exact hfix _ (hx j)
    rw [hGv, hXv, hYz, map_sub, LinearMap.map_smul_of_tower, hYz, sub_self, smul_zero]
  have hspan : ∀ μ : ContinuousPadicHoms p (LevelKernelClosure p n V), ∃ (kk : ℕ) (z : Z'), (p : ℚ_[p]) ^ kk • μ = S z := by
    intro μ
    obtain ⟨kk, mu, hmu, hmuv⟩ := exists_integral_pow_mul_padicHom p (LevelKernelClosure p n V) hNopen μ
    obtain ⟨cc, hcc, hccv⟩ := hS2 mu hmu
    refine ⟨kk, ⟨crossedHomCoords p x cc, h1 cc hcc⟩, ?_⟩
    apply Subtype.ext
    funext y
    rw [hS, huniq _ cc (hczCr _) hcc (hczcrd _) y, hccv _ ((hNS _).1 y.2), hmuv]
    rfl
  obtain ⟨hFD, htr⟩ := hTrZ (Fin r → levelGroupRing p h n) (ContinuousPadicHoms p (LevelKernelClosure p n V)) Z' S
    (G.restrictScalars ℤ_[p]) G' hSsm hGZ hint hker hspan
  refine ⟨hFD, ?_⟩
  rw [← htr, ← PadicInt.norm_def]
  exact hTr

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
