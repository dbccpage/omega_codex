import Gln.Functoriality.Statements.CentreFiniteness.Defs
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z
namespace M
open AutomorphicRepresentation
section gen
variable {B : Type} [Ring B] [Algebra ℂ B] {ι : Type}
def opE (L : ι → B) : (List ι →₀ ℂ) →ₗ[ℂ] B := Finsupp.linearCombination ℂ fun w => (w.map L).prod
theorem mem_adj (L : ι → B) (b : B) : b ∈ Algebra.adjoin ℂ (Set.range L) ↔ ∃ z, opE L z = b := by
  constructor
  · intro h
    have : b ∈ Submodule.span ℂ (Submonoid.closure (Set.range L) : Set B) := by
      rw [← Algebra.adjoin_eq_span]; exact h
    refine (Submodule.span_le (p := LinearMap.range (opE L))).2 (fun x hx => ?_) this
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    have : ∃ w : List ι, w.map L = l := by
      clear hx
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons a l ih =>
        obtain ⟨i, rfl⟩ := hl a (by simp)
        obtain ⟨w, rfl⟩ := ih fun y hy => hl y (by simp [hy])
        exact ⟨i :: w, rfl⟩
    obtain ⟨w, rfl⟩ := this
    exact ⟨Finsupp.single w 1, by simp [opE]⟩
  · rintro ⟨z, rfl⟩
    rw [opE, Finsupp.linearCombination_apply]
    refine Subalgebra.sum_mem _ fun w _ => Subalgebra.smul_mem _ (Subalgebra.list_prod_mem _ fun x hx => ?_) _
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact Algebra.subset_adjoin ⟨i, rfl⟩
theorem capelliDet_mem_subalgebra {n : ℕ} (E : Fin n → Fin n → B) (u : ℂ) (S : Subalgebra ℂ B) (h : ∀ a b, E a b ∈ S) : RamanujanSelberg.capelliColumnDet E u ∈ S := by
  refine Subalgebra.sum_mem _ fun σ _ => zsmul_mem (Subalgebra.list_prod_mem _ fun x hx => ?_) _
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  refine add_mem (h _ _) ?_
  split_ifs
  · exact S.algebraMap_mem _
  · exact zero_mem _
end gen
section fn
variable {H : Type} (W : Subalgebra ℂ (H → ℂ))
theorem word_val {ι : Type} (L : ι → Module.End ℂ W) (d : ι → (H → ℂ) → H → ℂ) (h : ∀ Y f, (L Y f).1 = d Y f.1)
    (w : List ι) (f : W) : ((w.map L).prod f).1 = w.foldr d f.1 := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply, h, ih, List.foldr_cons]
def evalEndAt (f : W) : Module.End ℂ W →ₗ[ℂ] (H → ℂ) where
  toFun b := (b f).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem evalEndAt_apply (f : W) (b) : evalEndAt W f b = (b f).1 := rfl
theorem op_val {ι : Type} (L : ι → Module.End ℂ W) (d : ι → (H → ℂ) → H → ℂ) (h : ∀ Y f, (L Y f).1 = d Y f.1)
    (z : List ι →₀ ℂ) (f : W) : (opE L z f).1 = z.sum fun w c => c • w.foldr d f.1 := by
  rw [← evalEndAt_apply, opE, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, evalEndAt_apply, word_val W L d h]
variable [Group H] {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (j : GL (Fin n) 𝕜 →* H)
theorem capelliDet_apply_eq_capelli (E : Fin n → Fin n → Module.End ℂ W) (h : ∀ a b f, (E a b f).1 = RamanujanSelberg.elementaryLieDerivative j a b f.1) (u : ℂ) (f : W) :
    (RamanujanSelberg.capelliColumnDet E u f).1 = RamanujanSelberg.capelli j u f.1 := by
  rw [← evalEndAt_apply, RamanujanSelberg.capelliColumnDet, map_sum]
  funext g
  rw [Finset.sum_apply, RamanujanSelberg.capelli]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, evalEndAt_apply]
  congr 1
  refine congrFun (word_val W (fun b => E (σ b) b + if σ b = b then algebraMap ℂ _ (u + ((n : ℂ) - 1) / 2 - b.val) else 0)
    (fun b f x => RamanujanSelberg.elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) (fun b f => ?_) _ f) g
  funext x
  rw [← h]
  split_ifs
  · rfl
  · rfl
end fn
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem at_mono {P Q : ∀ (𝕜 : Type) [RCLike 𝕜], (GL (Fin n) 𝕜 →* RamanujanSelberg.G F n) → Prop}
    (h : ∀ (𝕜 : Type) [RCLike 𝕜] j, P 𝕜 j → Q 𝕜 j) (a : AtInf P) : AtInf Q :=
  fun w => ⟨fun e => h _ _ ((a w).1 e), fun e c => h _ _ ((a w).2 e c)⟩
theorem faith {R : Type} [CommRing R] [Algebra ℂ R] {T A : Type} [Fintype T] [CommRing A] [Algebra ℝ A] (z : Z3b)
    (χ : T → A →ₐ[ℝ] ℂ) (E : T → Fin n → Fin n → Module.End ℂ R) (L : Matrix (Fin n) (Fin n) A → Module.End ℂ R) (ε : R →ₐ[ℂ] ℂ)
    (lb : ∀ Y f g, L Y (f * g) = f * L Y g + L Y f * g)
    (ts : ∀ (l : A →ₗ[ℝ] ℂ) a b, ∃ f : R, ε f = 0 ∧ ∀ Y, ε (L Y f) = l (Y a b))
    (du : ∀ τ, ∃ (m : ℕ) (c : Fin m → ℂ) (x : Fin m → A), (∀ τ', ∑ k, c k * χ τ' (x k) = if τ' = τ then 1 else 0) ∧
      ∀ a b, E τ a b = ∑ k, c k • L (single a b (x k))) : IsSymbolFaithful (unc E) := by
  refine z R _ _ ε (fun i f g => ?_) fun ξ => ?_
  · obtain ⟨m, c, x, -, e⟩ := du i.1
    simp only [unc, e, LinearMap.sum_apply, LinearMap.smul_apply, lb, smul_add, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  · choose f f0 f1 using fun i : MatrixTupleIndex T n => ts (χ i.1).toLinearMap i.2.1 i.2.2
    refine ⟨∑ i, ξ i • f i, by simp [f0], fun i => ?_⟩
    obtain ⟨m, c, x, d, e⟩ := du i.1
    have k : ∀ i', ε (unc E i (f i')) = if i' = i then 1 else 0 := fun i' => by
      simp only [unc, e, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, f1, smul_eq_mul, AlgHom.toLinearMap_apply]
      obtain ⟨τ, a, b⟩ := i
      obtain ⟨τ', a', b'⟩ := i'
      by_cases h : a = a' ∧ b = b'
      · obtain ⟨rfl, rfl⟩ := h
        simp only [single_apply_same, d]
        simp
      · rw [if_neg (by rintro ⟨⟩; exact h ⟨rfl, rfl⟩)]
        simp [h]
    simp [k]
theorem exists_invariant_subalgebra_le_adjoin_capelliDet {B : Type} [Ring B] [Algebra ℂ B] {T A : Type} [Fintype T] [CommRing A] [Algebra ℝ A]
    (za : ZAc) (ze : GeneratorsFromRealLieAlgebra) (χ : T → A →ₐ[ℝ] ℂ) (E : T → Fin n → Fin n → B)
    (L : Matrix (Fin n) (Fin n) A → B) (ρ : GL (Fin n) A →* B) (sp : Split χ)
    (ex : ∀ Y, L Y = ∑ τ, ∑ a, ∑ b, χ τ (Y a b) • E τ a b) (br : ∀ Y Y', L Y * L Y' - L Y' * L Y = L (Y * Y' - Y' * Y))
    (cj : ∀ h Y, ρ h * L Y = L (h.val * Y * h⁻¹.val) * ρ h)
    (fa : (∀ τ, ∃ (m : ℕ) (c : Fin m → ℂ) (x : Fin m → A), (∀ τ', ∑ k, c k * χ τ' (x k) = if τ' = τ then 1 else 0) ∧
      ∀ a b, E τ a b = ∑ k, c k • L (single a b (x k))) → IsSymbolFaithful (unc E)) :
    ∃ C : Subalgebra ℂ B, (∀ b, b ∈ C ↔ (∃ z, opE L z = b) ∧ ∀ h, ρ h * b = b * ρ h) ∧
      (∀ τ u, RamanujanSelberg.capelliColumnDet (E τ) u ∈ C) ∧ ∀ b ∈ C, b ∈ Algebra.adjoin ℂ {c | ∃ τ u, c = RamanujanSelberg.capelliColumnDet (E τ) u} := by
  obtain ⟨gl, b2, c2, du⟩ := ze B T n A χ E L sp ex br
  obtain ⟨z1, z2⟩ := za B T n A χ E ρ sp gl b2 (fa du) fun h => c2 h _ (cj h)
  have eE : ∀ τ a b, E τ a b ∈ Algebra.adjoin ℂ (Set.range (unc E)) := fun τ a b =>
    Algebra.subset_adjoin (Set.mem_range_self (f := unc E) (τ, a, b))
  have ad : Algebra.adjoin ℂ (Set.range L) = Algebra.adjoin ℂ (Set.range (unc E)) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
    · rintro _ ⟨Y, rfl⟩
      rw [ex]
      exact sum_mem fun τ _ => sum_mem fun a _ => sum_mem fun b _ => Subalgebra.smul_mem _ (eE τ a b) _
    · rintro _ ⟨i, rfl⟩
      obtain ⟨m, c, x, -, e⟩ := du i.1
      rw [unc, e]
      exact sum_mem fun k _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self _)) _
  let C : Subalgebra ℂ B := Algebra.adjoin ℂ (Set.range (unc E)) ⊓ Subalgebra.centralizer ℂ (Set.range ρ)
  have mC : ∀ b, b ∈ C ↔ b ∈ Algebra.adjoin ℂ (Set.range (unc E)) ∧ ∀ h, ρ h * b = b * ρ h := fun b => by
    simp only [C, Algebra.mem_inf, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  exact ⟨C, fun b => by rw [mC, ← ad, mem_adj], fun τ u => (mC _).2 ⟨capelliDet_mem_subalgebra _ _ _ (eE τ), z1 τ u⟩,
    fun b hb => z2 b ((mC b).1 hb).1 ((mC b).1 hb).2⟩
theorem stab {H : Type} (W : Subalgebra ℂ (H → ℂ)) (s : Set (Module.End ℂ W)) (U : Submodule ℂ (H → ℂ))
    (st : ∀ b ∈ s, ∀ ψ : W, ψ.1 ∈ U → (b ψ).1 ∈ U) : ∀ b ∈ Algebra.adjoin ℂ s, ∀ ψ : W, ψ.1 ∈ U → (b ψ).1 ∈ U := by
  intro b hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact st x hx
  | algebraMap r => exact fun ψ h => U.smul_mem r h
  | add x y _ _ p q => exact fun ψ h => U.add_mem (p ψ h) (q ψ h)
  | mul x y _ _ p q => exact fun ψ h => p _ (q ψ h)
theorem core {H : Type} [Group H] (W : Subalgebra ℂ (H → ℂ)) {T A : Type} [Fintype T] [CommRing A] [Algebra ℝ A]
    (za : ZAc) (ze : GeneratorsFromRealLieAlgebra) (zb : Z3b) (χ : T → A →ₐ[ℝ] ℂ) (E : T → Fin n → Fin n → Module.End ℂ W)
    (L : Matrix (Fin n) (Fin n) A → Module.End ℂ W) (ρ : GL (Fin n) A →* Module.End ℂ W) (sp : Split χ)
    (ex : ∀ Y, L Y = ∑ τ, ∑ a, ∑ b, χ τ (Y a b) • E τ a b)
    (d : Matrix (Fin n) (Fin n) A → (H → ℂ) → H → ℂ) (hL : ∀ Y f, (L Y f).1 = d Y f.1)
    (l2 : ∀ f Y Y', f ∈ W → d Y (d Y' f) - d Y' (d Y f) = d (Y * Y' - Y' * Y) f)
    (lb : ∀ Y f g, L Y (f * g) = f * L Y g + L Y f * g) (cj : ∀ h Y, ρ h * L Y = L (h.val * Y * h⁻¹.val) * ρ h)
    (ts : ∀ (l : A →ₗ[ℝ] ℂ) a b, ∃ f : W, f.1 1 = 0 ∧ ∀ Y, (L Y f).1 1 = l (Y a b)) :
    ∃ C : Subalgebra ℂ (Module.End ℂ W), (∀ b, b ∈ C ↔ (∃ z, opE L z = b) ∧ ∀ h, ρ h * b = b * ρ h) ∧
      (∀ τ u, RamanujanSelberg.capelliColumnDet (E τ) u ∈ C) ∧ ∀ U : Submodule ℂ (H → ℂ), (∀ τ u (ψ : W), ψ.1 ∈ U → (RamanujanSelberg.capelliColumnDet (E τ) u ψ).1 ∈ U) →
        ∀ b ∈ C, ∀ ψ : W, ψ.1 ∈ U → (b ψ).1 ∈ U := by
  have br : ∀ Y Y', L Y * L Y' - L Y' * L Y = L (Y * Y' - Y' * Y) := fun Y Y' => LinearMap.ext fun f => Subtype.ext (by
    rw [hL, ← l2 f.1 Y Y' f.2, ← hL Y', ← hL Y f, ← hL, ← hL]; rfl)
  have fa := faith (R := W) zb χ E L ((Pi.evalAlgHom ℂ (fun _ : H => ℂ) 1).comp W.val) lb ts
  have t := exists_invariant_subalgebra_le_adjoin_capelliDet (B := Module.End ℂ W) za ze χ E L ρ sp ex br cj fa
  refine t.imp fun C h => ⟨h.1, h.2.1, fun U st b hb => stab W _ U ?_ b (h.2.2 b hb)⟩
  rintro _ ⟨τ, u, rfl⟩
  exact st τ u
end M
open M AutomorphicRepresentation in
theorem zM : CentreFinitenessImplication := by
  intro za ze zb l1 l2 zp F _ _ n φ sf
  obtain ⟨L, ρ, hL, hρ, lb, cj, ts⟩ := l1 F n
  obtain ⟨T, _, χ, E, sp, ex, a1, a2⟩ := zp F n L hL
  obtain ⟨C, mC, cC, sC⟩ := core (SmoothFunctionAlgebra₂ F n) za ze zb χ E L ρ sp ex D hL (l2 F n) lb cj ts
  have ov : ∀ z f, (opE L z f).1 = op z f.1 := fun z f => op_val _ L D hL z f
  have ce : ∀ z, Central z ↔ ∀ h, ρ h * opE L z = opE L z * ρ h := fun z => by
    constructor
    · intro c h
      refine LinearMap.ext fun f => Subtype.ext ?_
      rw [Module.End.mul_apply, Module.End.mul_apply, hρ, ov, ov, hρ, c h _ f.2]
    · intro c h ψ s
      have := congrArg (fun b : SmoothFunctionEnd₂ F n => (b ⟨ψ, s⟩).1) (c h)
      simp only [Module.End.mul_apply, hρ, ov] at this
      exact this.symm
  obtain ⟨f, rfl⟩ : ∃ f : SmoothFunctionAlgebra₂ F n, f.1 = φ := ⟨⟨φ, sf.smooth⟩, rfl⟩
  have se : {ψ | ∃ z, Central z ∧ ψ = op z f.1} = (C.toSubmodule.map (evalEndAt _ f) : Set (AdelicFunction F n)) := by
    ext ψ
    constructor
    · rintro ⟨z, c, rfl⟩
      exact ⟨opE L z, (mC _).2 ⟨⟨z, rfl⟩, (ce z).1 c⟩, ov z f⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨⟨z, rfl⟩, q⟩ := (mC b).1 hb
      exact ⟨z, (ce z).2 q, ov z f⟩
  rw [se, Submodule.span_eq]
  constructor
  · rintro ⟨U, fd, hφ, st⟩
    refine Submodule.finiteDimensional_of_le (S₂ := U) ?_
    rintro _ ⟨b, hb, rfl⟩
    refine sC U (fun τ u ψ h => ?_) b hb f hφ
    obtain ⟨𝕜, _, j, p, q⟩ := a2 τ _ st
    rw [capelliDet_apply_eq_capelli _ j _ q]
    exact p u _ h
  · intro fd
    refine ⟨_, fd, ⟨1, C.one_mem, rfl⟩, at_mono (fun 𝕜 _ j ⟨τ, q⟩ u => ?_) a1⟩
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨RamanujanSelberg.capelliColumnDet (E τ) u * b, C.mul_mem (cC τ u) hb, ?_⟩
    rw [evalEndAt_apply, evalEndAt_apply, Module.End.mul_apply, capelliDet_apply_eq_capelli _ j _ q]
end AutomorphicRepComparison.Z
