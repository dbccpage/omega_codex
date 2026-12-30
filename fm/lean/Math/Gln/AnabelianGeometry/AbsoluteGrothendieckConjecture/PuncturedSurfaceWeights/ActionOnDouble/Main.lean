import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceForm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.FormMultiplier

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ActionOnDouble
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem padicInt_continuous_hom_ext_one {X : Type} [Group X] [TopologicalSpace X] [T2Space X]
    (f1 f2 : Multiplicative ℤ_[p] →* X) (h1 : Continuous f1) (h2 : Continuous f2)
    (h : f1 (Multiplicative.ofAdd 1) = f2 (Multiplicative.ofAdd 1)) (a : ℤ_[p]) :
    f1 (Multiplicative.ofAdd a) = f2 (Multiplicative.ofAdd a) := by
  have := (PadicInt.denseRange_natCast (p := p)).equalizer
    (g := fun a => f1 (Multiplicative.ofAdd a)) (h := fun a => f2 (Multiplicative.ofAdd a))
    (h1.comp continuous_ofAdd) (h2.comp continuous_ofAdd)
    (funext fun n => by
      have e1 : Multiplicative.ofAdd ((n : ℕ) : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
        rw [← ofAdd_nsmul, nsmul_one]
      simp only [Function.comp_apply, e1, map_pow, h])
  exact congrFun this a

theorem proP_multiplicative_padicInt : ProP p (Multiplicative ℤ_[p]) := by
  intro N hNo hNn
  have hS : IsOpen (Multiplicative.ofAdd ⁻¹' (N : Set (Multiplicative ℤ_[p])) : Set ℤ_[p]) :=
    hNo.preimage continuous_ofAdd
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS 0 (by
    show Multiplicative.ofAdd (0 : ℤ_[p]) ∈ N
    rw [ofAdd_zero]; exact N.one_mem)
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  let f : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ k)) :=
    AddMonoidHom.toMultiplicative (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)).toAddMonoidHom
  have hle : f.ker ≤ N := by
    intro y hy
    have h0 : Multiplicative.ofAdd (PadicInt.toZModPow k (Multiplicative.toAdd y)) = 1 :=
      MonoidHom.mem_ker.mp hy
    have h1 : PadicInt.toZModPow k (Multiplicative.toAdd y) = 0 := by simpa using h0
    rw [toZModPow_eq_zero_iff_norm_le] at h1
    have h2 : Multiplicative.toAdd y ∈ Metric.ball (0 : ℤ_[p]) ε := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt h1 hk
    exact hball h2
  have h3 : Nat.card (Multiplicative (ZMod (p ^ k))) = p ^ k := by
    rw [show Nat.card (Multiplicative (ZMod (p ^ k))) = Nat.card (ZMod (p ^ k)) from rfl,
      Nat.card_zmod]
  have hdvd : N.index ∣ p ^ k := by
    have h4 := Subgroup.index_dvd_of_le hle
    rw [Subgroup.index_ker] at h4
    have h5 := Subgroup.card_subgroup_dvd_card f.range
    rw [h3] at h5
    exact h4.trans h5
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
  exact ⟨j, hj⟩

section
variable {X Y : Type} [Group X] [TopologicalSpace X] [Group Y] [TopologicalSpace Y]

theorem phi_homOf (h : X →* Multiplicative ℤ_[p]) (hc : Continuous h) :
    IsHom p ⊤ (fun z => Multiplicative.toAdd (h z)) :=
  ⟨(continuous_toAdd.comp hc).continuousOn, fun a _ b _ => by simp [toAdd_mul]⟩

theorem phi_homComp (f : X →* Y) (hf : Continuous f) {l : Y → ℤ_[p]} (hl : IsHom p ⊤ l) :
    IsHom p ⊤ (fun z => l (f z)) := by
  have hlc : Continuous l := by simpa using hl.1
  refine ⟨(hlc.comp hf).continuousOn, fun a _ b _ => ?_⟩
  simp only [map_mul]
  exact hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)

theorem phi_conj {l : X → ℤ_[p]} (hl : IsHom p ⊤ l) (a b : X) : l (a * b * a⁻¹) = l b := by
  rw [hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _),
    hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _), isHom_map_inv₃ p hl (Subgroup.mem_top _)]
  ring

theorem phi_lin {l : X → ℤ_[p]} (hl : IsHom p ⊤ l)
    (e : Multiplicative ℤ_[p] →* X) (he : Continuous e) (a : ℤ_[p]) :
    l (e (Multiplicative.ofAdd a)) = a * l (e (Multiplicative.ofAdd 1)) := by
  have hlc : Continuous l := by simpa using hl.1
  have := (PadicInt.denseRange_natCast (p := p)).equalizer
    (g := fun a => l (e (Multiplicative.ofAdd a))) (h := fun a => a * l (e (Multiplicative.ofAdd 1)))
    (hlc.comp (he.comp continuous_ofAdd)) (continuous_id.mul continuous_const)
    (funext fun n => by
      have e1 : Multiplicative.ofAdd ((n : ℕ) : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
        rw [← ofAdd_nsmul, nsmul_one]
      simp only [Function.comp_apply, e1, map_pow]
      exact isHom_map_pow₂ p hl (Subgroup.mem_top _) n)
  exact congrFun this a

theorem phi_nondeg {G : ℕ} {A B : Fin G → (⊤ : Subgroup X)}
    (hS : SurfSys p ⊤ G A B) {la : X → ℤ_[p]} (hla : IsHom p ⊤ la) (y : X) (hy : la y ≠ 0) :
    ∃ l, IsHom p ⊤ l ∧ om p A B l la ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hG := gen_of_surf p hS
  apply hy
  have h0 : IsHom p (⊤ : Subgroup X) (fun _ => (0 : ℤ_[p])) :=
    ⟨continuousOn_const, fun _ _ _ _ => by simp⟩
  refine isHom_ext_of_isAbelianPPowerBasis p hG hla h0 (fun k => ?_) y (Subgroup.mem_top y)
  cases k with
  | inl j =>
    obtain ⟨l, hl, hle⟩ := exists_isHom_of_isAbelianPPowerBasis p hG
      (Sum.elim (fun _ => 0) (fun i => if i = j then (1 : ℤ_[p]) else 0))
    have h1 : ∀ i, l (A i) = 0 := fun i => by simpa using hle (.inl i)
    have h2 : ∀ i, l (B i) = if i = j then 1 else 0 := fun i => by simpa using hle (.inr i)
    have := hcon l hl
    simp only [om, h1, h2] at this
    simp at this
    simpa using this
  | inr j =>
    obtain ⟨l, hl, hle⟩ := exists_isHom_of_isAbelianPPowerBasis p hG
      (Sum.elim (fun i => if i = j then (1 : ℤ_[p]) else 0) (fun _ => 0))
    have h1 : ∀ i, l (A i) = if i = j then 1 else 0 := fun i => by simpa using hle (.inl i)
    have h2 : ∀ i, l (B i) = 0 := fun i => by simpa using hle (.inr i)
    have := hcon l hl
    simp only [om, h1, h2] at this
    simp at this
    simpa using this
end

section
variable {F : Type} [Group F] [TopologicalSpace F]

def surfaceCommutatorProd {g : ℕ} (α β : Fin g → F) : F := (List.ofFn fun j => α j * β j * (α j)⁻¹ * (β j)⁻¹).prod

theorem phi_x0 {g : ℕ} {α β : Fin g → F} {x : Fin 1 → F} (hM : MarkSys p α β x) :
    x 0 = (surfaceCommutatorProd α β)⁻¹ := by
  have h := hM.2.2.1
  simp only [rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem map_surfaceCommutatorProd_eq_one {g : ℕ} (α β : Fin g → F) {P : Type} [CommGroup P] (f : F →* P) :
    f (surfaceCommutatorProd α β) = 1 := by
  have e : (⇑f ∘ fun j => α j * β j * (α j)⁻¹ * (β j)⁻¹) = fun _ => 1 := funext fun j => by
    simp only [Function.comp_apply, map_mul, map_inv]
    rw [mul_right_comm (f (α j)), mul_inv_cancel, one_mul, mul_inv_cancel]
  rw [surfaceCommutatorProd, map_list_prod, List.map_ofFn, e]
  simp

theorem phi_relComm {g : ℕ} {P : Type} [CommGroup P] (a b : Fin g → P) (ξ : Fin 1 → P) :
    rel a b ξ = ξ 0 := by
  have e : (fun j => a j * b j * (a j)⁻¹ * (b j)⁻¹) = fun _ => (1 : P) := funext fun j => by
    rw [mul_right_comm (a j), mul_inv_cancel, one_mul, mul_inv_cancel]
  simp only [rel, e, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  simp

theorem one_cusp_free_on_abelian_quotients {g : ℕ} {α β : Fin g → F} {x : Fin 1 → F} (hM : MarkSys p α β x) :
    isAbelianPPowerBasis p (⊤ : Subgroup F) (Sum.elim (fun j => (⟨α j, Subgroup.mem_top _⟩ : (⊤ : Subgroup F)))
      (fun j => ⟨β j, Subgroup.mem_top _⟩)) := by
  intro m v
  obtain ⟨t0, ⟨ht0l, ht0a, ht0b, -⟩, hu⟩ := hM.2.2.2 (Multiplicative (ZMod (p ^ m)))
    (isPGroup_multiplicative_zmod_pow₃ p m) (fun j => Multiplicative.ofAdd (v (.inl j)))
    (fun j => Multiplicative.ofAdd (v (.inr j))) (fun _ => 1) (by rw [phi_relComm])
  refine ⟨t0.comp (⊤ : Subgroup F).subtype, ⟨ht0l.comp_continuous continuous_subtype_val,
    fun k => ?_⟩, fun t' ht' => ?_⟩
  · cases k with
    | inl j => exact ht0a j
    | inr j => exact ht0b j
  · let t'' : F →* Multiplicative (ZMod (p ^ m)) :=
      { toFun := fun z => t' ⟨z, Subgroup.mem_top z⟩
        map_one' := t'.map_one
        map_mul' := fun a b => t'.map_mul ⟨a, Subgroup.mem_top a⟩ ⟨b, Subgroup.mem_top b⟩ }
    have hx0 : t'' (x 0) = 1 := by
      rw [phi_x0 p hM, map_inv, map_surfaceCommutatorProd_eq_one, inv_one]
    have e := hu t'' ⟨ht'.1.comp_continuous (continuous_id.subtype_mk _),
      fun j => ht'.2 (.inl j), fun j => ht'.2 (.inr j), fun c => by
        rw [Subsingleton.elim c 0, hx0]⟩
    ext z
    exact DFunLike.congr_fun e (z : F)

theorem heisenberg_map_surfaceCommutatorProd {g : ℕ} (α β : Fin g → F) {k : ℕ} (Θ : F →* heisenbergZModPow₂ p k) (M M' : F → ℤ_[p])
    (hA : ∀ u, (Θ u).a = PadicInt.toZModPow k (M u))
    (hB : ∀ u, (Θ u).b = PadicInt.toZModPow k (M' u)) :
    Θ (surfaceCommutatorProd α β) = ⟨0, 0, PadicInt.toZModPow k
      (∑ j, (M (α j) * M' (β j) - M (β j) * M' (α j)))⟩ := by
  have hc : ∀ u v : F, Θ (u * v * u⁻¹ * v⁻¹) =
      ⟨0, 0, PadicInt.toZModPow k (M u * M' v - M v * M' u)⟩ := by
    intro u v
    simp only [map_mul, map_inv, heisenbergZModPow_commutator, hA, hB, map_sub]
  have e2 : (⇑Θ ∘ fun j => α j * β j * (α j)⁻¹ * (β j)⁻¹) =
      fun j => (⟨0, 0, PadicInt.toZModPow k
        (M (α j) * M' (β j) - M (β j) * M' (α j))⟩ : heisenbergZModPow₂ p k) := by
    funext j
    exact hc _ _
  rw [surfaceCommutatorProd, map_list_prod, List.map_ofFn, e2, heisenbergZModPow_prod_central, map_sum]

theorem heisenberg_one_cusp_form_comp_eq_mul [IsTopologicalGroup F] {g : ℕ} {α β : Fin g → F} {x : Fin 1 → F}
    (hM : MarkSys p α β x) {l l' : F → ℤ_[p]} (hl : IsHom p ⊤ l) (hl' : IsHom p ⊤ l')
    (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (he1 : e (Multiplicative.ofAdd 1) = x 0)
    (T : F →* F) (χ : ℤ_[p]) (s : F) (hTx : T (x 0) = s * e (Multiplicative.ofAdd χ) * s⁻¹) :
    ∑ j, (l (T (α j)) * l' (T (β j)) - l (T (β j)) * l' (T (α j))) =
      χ * ∑ j, (l (α j) * l' (β j) - l (β j) * l' (α j)) := by
  refine PadicInt.ext_of_toZModPow.mp fun k => ?_
  have hG := one_cusp_free_on_abelian_quotients p hM
  let aa : Fin g → heisenbergZModPow₂ p k := fun j =>
    ⟨PadicInt.toZModPow k (l (α j)), PadicInt.toZModPow k (l' (α j)), 0⟩
  let bb : Fin g → heisenbergZModPow₂ p k := fun j =>
    ⟨PadicInt.toZModPow k (l (β j)), PadicInt.toZModPow k (l' (β j)), 0⟩
  let ξ : heisenbergZModPow₂ p k := ((List.ofFn fun j => aa j * bb j * (aa j)⁻¹ * (bb j)⁻¹).prod)⁻¹
  obtain ⟨Θ, ⟨hΘl, hΘa, hΘb, -⟩, -⟩ := hM.2.2.2 (heisenbergZModPow₂ p k) (Hs_pgroup p k) aa bb
    (fun _ => ξ) (by
      simp only [rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, ξ]
      exact mul_inv_cancel _)
  have hA : ∀ z, (Θ z).a = PadicInt.toZModPow k (l z) := by
    have := zmodHom_ext_of_isAbelianPPowerBasis p hG (t := ((heisenbergZModPowFst p k).comp Θ).comp (⊤ : Subgroup F).subtype)
      (by exact (hΘl.comp (heisenbergZModPowFst p k)).comp_continuous continuous_subtype_val)
      (red_lc p hl k) (fun j => by
        cases j with
        | inl j =>
          show Multiplicative.ofAdd (Θ (α j)).a = Multiplicative.ofAdd (PadicInt.toZModPow k (l (α j)))
          rw [hΘa j]
        | inr j =>
          show Multiplicative.ofAdd (Θ (β j)).a = Multiplicative.ofAdd (PadicInt.toZModPow k (l (β j)))
          rw [hΘb j])
    intro z
    have h1 := DFunLike.congr_fun this ⟨z, Subgroup.mem_top z⟩
    exact Multiplicative.ofAdd.injective h1
  have hB : ∀ z, (Θ z).b = PadicInt.toZModPow k (l' z) := by
    have := zmodHom_ext_of_isAbelianPPowerBasis p hG (t := ((heisenbergZModPowSnd p k).comp Θ).comp (⊤ : Subgroup F).subtype)
      (by exact (hΘl.comp (heisenbergZModPowSnd p k)).comp_continuous continuous_subtype_val)
      (red_lc p hl' k) (fun j => by
        cases j with
        | inl j =>
          show Multiplicative.ofAdd (Θ (α j)).b = Multiplicative.ofAdd (PadicInt.toZModPow k (l' (α j)))
          rw [hΘa j]
        | inr j =>
          show Multiplicative.ofAdd (Θ (β j)).b = Multiplicative.ofAdd (PadicInt.toZModPow k (l' (β j)))
          rw [hΘb j])
    intro z
    have h1 := DFunLike.congr_fun this ⟨z, Subgroup.mem_top z⟩
    exact Multiplicative.ofAdd.injective h1
  have hP := heisenberg_map_surfaceCommutatorProd p α β Θ l l' hA hB
  have hPT := heisenberg_map_surfaceCommutatorProd p α β (Θ.comp T) (fun z => l (T z)) (fun z => l' (T z))
    (fun u => hA (T u)) (fun u => hB (T u))
  set C := PadicInt.toZModPow k (∑ j, (l (α j) * l' (β j) - l (β j) * l' (α j))) with hC
  have hx0 : Θ (x 0) = ⟨0, 0, -C⟩ := by
    rw [phi_x0 p hM, map_inv, hP]
    ext <;> simp
  have hE := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.heisenberg_map_padic_power p Θ hΘl e he (-C) (by rw [he1, hx0]) χ
  have hPi : surfaceCommutatorProd α β = (x 0)⁻¹ := by rw [phi_x0 p hM, inv_inv]
  rw [MonoidHom.comp_apply, hPi, map_inv, hTx, map_inv, map_mul, map_mul, hE, map_inv] at hPT
  have hc := congrArg heisenbergZModPow₂.c hPT
  simp only [Hs_inv_c, Hs_mul_c, Hs_mul_a, Hs_mul_b, Hs_inv_a, Hs_inv_b] at hc
  rw [map_mul, ← hC]
  linear_combination -hc
end

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {n G : ℕ} {x : Fin n → F} {A B : Fin G → (⊤ : Subgroup D)}
  {i i' : F →* D} {r : D →* F} {t : Fin n → D} {c0 : Fin n}

theorem phi_ext (hD : Dbl p x A B i i' r t c0) (e : Fin n → Multiplicative ℤ_[p] →* F)
    (he : ∀ c, Continuous (e c)) (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = x c)
    (W : Subgroup D) (hWn : W.Normal) (hWo : IsOpen (W : Set D))
    (T : F →* F) (hT : Continuous T) (χ : ℤ_[p])
    (hTN : ∀ z, z⁻¹ * T z ∈ W.comap i ⊓ W.comap i')
    (hTc : ∀ c, ∃ s ∈ W.comap i ⊓ W.comap i', ∀ a : ℤ_[p],
      T (e c (Multiplicative.ofAdd a)) = s * e c (Multiplicative.ofAdd (χ * a)) * s⁻¹) :
    ∃ φ : D →* D, Continuous φ ∧ (∀ z, φ (i z) = i (T z)) ∧
      (∃ s ∈ W, ∀ z, φ (i' z) = s * i' (T z) * s⁻¹) ∧
      (∀ c, ∃ u v w : F, φ (t c) = i u * t c * i' v * i w) ∧ ∀ z, z⁻¹ * φ z ∈ W := by
  classical
  obtain ⟨hP, -, hic, hi'c, -, -, -, ht0, hrel, hUP, -⟩ := hD
  choose sc hsc hsce using hTc
  have hiW : ∀ c, i (sc c) ∈ W := fun c => (hsc c).1
  have hi'W : ∀ c, i' (sc c) ∈ W := fun c => (hsc c).2
  have hrelE : ∀ c a, i (e c (Multiplicative.ofAdd a)) =
      t c * i' (e c (Multiplicative.ofAdd a)) * (t c)⁻¹ := by
    intro c a
    let f2 : Multiplicative ℤ_[p] →* D :=
      { toFun := fun a => t c * i' (e c a) * (t c)⁻¹
        map_one' := by simp
        map_mul' := fun a b => by simp only [map_mul]; group }
    have hf2 : Continuous f2 := by
      show Continuous (fun a => t c * i' (e c a) * (t c)⁻¹)
      exact (continuous_const.mul (hi'c.comp (he c))).mul continuous_const
    have := padicInt_continuous_hom_ext_one p (i.comp (e c)) f2 (hic.comp (he c)) hf2 (by
      show i (e c (Multiplicative.ofAdd 1)) = t c * i' (e c (Multiplicative.ofAdd 1)) * (t c)⁻¹
      rw [he1 c]; exact hrel c) a
    exact this
  set s0 : D := i (sc c0) * (i' (sc c0))⁻¹ with hs0
  have hs0W : s0 ∈ W := W.mul_mem (hiW c0) (W.inv_mem (hi'W c0))
  let u' : F →* D :=
    { toFun := fun z => s0 * i' (T z) * s0⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp only [map_mul]; group }
  let τ : Fin n → D := fun c => i (sc c) * t c * (i' (sc c))⁻¹ * s0⁻¹
  have hτ0 : τ c0 = 1 := by simp only [τ, ht0, hs0]; group
  have hu'c : Continuous u' := by
    show Continuous (fun z => s0 * i' (T z) * s0⁻¹)
    exact (continuous_const.mul (hi'c.comp hT)).mul continuous_const
  have hTx : ∀ c, T (x c) = sc c * e c (Multiplicative.ofAdd χ) * (sc c)⁻¹ := by
    intro c; rw [← he1 c, hsce c 1, mul_one]
  have hrelτ : ∀ c, (i.comp T) (x c) = τ c * u' (x c) * (τ c)⁻¹ := by
    intro c
    show i (T (x c)) = τ c * (s0 * i' (T (x c)) * s0⁻¹) * (τ c)⁻¹
    rw [hTx c]
    simp only [map_mul, map_inv, hrelE c χ, τ]
    group
  obtain ⟨φ, ⟨hφc, hφi, hφi', hφt⟩, -⟩ := hUP D hP (i.comp T) u' τ (hic.comp hT) hu'c hτ0 hrelτ
  refine ⟨φ, hφc, fun z => hφi z, ⟨s0, hs0W, fun z => hφi' z⟩, fun c => ⟨sc c, (sc c)⁻¹ * sc c0,
    (sc c0)⁻¹, by rw [hφt c]; simp only [τ, hs0, map_mul, map_inv]; group⟩, ?_⟩
  have := hWn
  have hdisc : DiscreteTopology (D ⧸ W) := by
    rw [discreteTopology_iff_isOpen_singleton_one]
    have h := QuotientGroup.isOpenMap_coe (N := W) _ hWo
    convert h using 1
    ext q
    constructor
    · intro hq; rw [Set.mem_singleton_iff.mp hq]; exact ⟨1, W.one_mem, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact (QuotientGroup.eq_one_iff w).mpr hw
  let mk := QuotientGroup.mk' W
  have hmkc : Continuous mk := (QuotientGroup.isQuotientMap_mk W).continuous
  have hmk1 : ∀ w ∈ W, mk w = 1 := fun w hw => (QuotientGroup.eq_one_iff w).mpr hw
  have hPQ : ProP p (D ⧸ W) := by
    intro N hNo hNn
    have := hP (N.comap mk) (hNo.preimage hmkc) (hNn.comap _)
    rwa [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective W)] at this
  obtain ⟨h0, -, hu0⟩ := hUP (D ⧸ W) hPQ (mk.comp i) (mk.comp i') (fun c => mk (t c))
    (hmkc.comp hic) (hmkc.comp hi'c) (by simp only [ht0, map_one]) (fun c => by
      show mk (i (x c)) = mk (t c) * mk (i' (x c)) * (mk (t c))⁻¹
      rw [hrel c, map_mul, map_mul, map_inv])
  have e1 := hu0 mk ⟨hmkc, fun z => rfl, fun z => rfl, fun c => rfl⟩
  have e2 : mk.comp φ = h0 := hu0 _ ⟨hmkc.comp hφc, fun z => ?_, fun z => ?_, fun c => ?_⟩
  · intro z
    have := DFunLike.congr_fun (e2.trans e1.symm) z
    exact QuotientGroup.eq.mp this.symm
  · show mk (φ (i z)) = mk (i z)
    rw [hφi z]
    show mk (i (T z)) = mk (i z)
    have h3 : (i z)⁻¹ * i (T z) ∈ W := by rw [← map_inv, ← map_mul]; exact (hTN z).1
    exact (QuotientGroup.eq.mpr h3).symm
  · show mk (φ (i' z)) = mk (i' z)
    rw [hφi' z]
    show mk (s0 * i' (T z) * s0⁻¹) = mk (i' z)
    rw [map_mul, map_mul, map_inv, hmk1 s0 hs0W, one_mul, inv_one, mul_one]
    have h3 : (i' z)⁻¹ * i' (T z) ∈ W := by rw [← map_inv, ← map_mul]; exact (hTN z).2
    exact (QuotientGroup.eq.mpr h3).symm
  · show mk (φ (t c)) = mk (t c)
    rw [hφt c]
    show mk (i (sc c) * t c * (i' (sc c))⁻¹ * s0⁻¹) = mk (t c)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hmk1 _ (hiW c), hmk1 _ (hi'W c),
      hmk1 s0 hs0W]
    simp

theorem exists_form_ne_zero_scaled_of_two_le (hD : Dbl p x A B i i' r t c0) (hn : 2 ≤ n)
    (e : Fin n → Multiplicative ℤ_[p] →* F) (he : ∀ c, Continuous (e c))
    (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = x c)
    (T : F →* F) (χ : ℤ_[p])
    (hTx : ∀ c, ∃ s : F, T (x c) = s * e c (Multiplicative.ofAdd χ) * s⁻¹)
    (φ : D →* D) (hφ : Continuous φ) (hφi : ∀ z, φ (i z) = i (T z))
    (hφi' : ∃ s, ∀ z, φ (i' z) = s * i' (T z) * s⁻¹)
    (hφt : ∀ c, ∃ u v w : F, φ (t c) = i u * t c * i' v * i w) :
    ∃ l l', IsHom p ⊤ l ∧ IsHom p ⊤ l' ∧ om p A B l l' ≠ 0 ∧
      om p A B (fun z => l (φ z)) (fun z => l' (φ z)) = χ * om p A B l l' := by
  classical
  obtain ⟨hP, hS, hic, hi'c, -, -, -, ht0, hrel, hUP, hform⟩ := hD
  obtain ⟨c1, hc1⟩ : ∃ c1 : Fin n, c1 ≠ c0 := by
    by_contra h
    push Not at h
    have : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := (h _).trans (h _).symm
    simp [Fin.ext_iff] at this
  let τ : Fin n → Multiplicative ℤ_[p] := fun c => Multiplicative.ofAdd (if c = c1 then 1 else 0)
  obtain ⟨h0, ⟨hh0c, hh0i, hh0i', hh0t⟩, hu0⟩ := hUP (Multiplicative ℤ_[p]) (proP_multiplicative_padicInt p) 1 1 τ
    continuous_const continuous_const (by simp [τ, Ne.symm hc1]) (fun c => by simp)
  obtain ⟨s, hs⟩ := hφi'
  have eφ : h0.comp φ = h0 := hu0 _ ⟨hh0c.comp hφ, fun z => ?_, fun z => ?_, fun c => ?_⟩
  rotate_left
  · show h0 (φ (i z)) = _
    rw [hφi z, hh0i]
    simp
  · show h0 (φ (i' z)) = _
    rw [hs z, map_mul, map_mul, map_inv, hh0i' (T z)]
    simp
  · obtain ⟨u, v, w, huvw⟩ := hφt c
    show h0 (φ (t c)) = _
    rw [huvw, map_mul, map_mul, map_mul, hh0i, hh0i', hh0i, hh0t]
    simp
  let la : D → ℤ_[p] := fun z => Multiplicative.toAdd (h0 z)
  have hla : IsHom p ⊤ la := phi_homOf p h0 hh0c
  have hlaφ : (fun z => la (φ z)) = la := funext fun z => by
    show Multiplicative.toAdd (h0 (φ z)) = Multiplicative.toAdd (h0 z)
    rw [← MonoidHom.comp_apply, eφ]
  have hlai : ∀ z, la (i z) = 0 := fun z => by simp [la, hh0i]
  have hlai' : ∀ z, la (i' z) = 0 := fun z => by simp [la, hh0i']
  have hlat : ∀ c, la (t c) = if c = c1 then 1 else 0 := fun c => by simp [la, hh0t, τ]
  have hom1 : ∀ l, IsHom p ⊤ l → om p A B l la = - l (i (x c1)) := by
    intro l hl
    rw [hform l la hl hla hlai hlai']
    simp [hlat]
  obtain ⟨l0, hl0, hne⟩ := phi_nondeg p hS hla (t c1) (by rw [hlat]; simp)
  refine ⟨l0, la, hl0, hla, hne, ?_⟩
  rw [hlaφ, hom1 _ (phi_homComp p φ hφ hl0), hom1 _ hl0]
  obtain ⟨s1, hs1⟩ := hTx c1
  have hL := phi_homComp p i hic hl0
  show -l0 (φ (i (x c1))) = χ * -l0 (i (x c1))
  rw [hφi, hs1, phi_conj p hL, phi_lin p hL (e c1) (he c1), he1 c1]
  ring

theorem exists_form_ne_zero_scaled_of_one_cusp {g : ℕ} {α β : Fin g → F} (hD : Dbl p x A B i i' r t c0)
    (hM : MarkSys p α β x) (hn : n = 1)
    (h1 : n = 1 → ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
        om p A B l l' = ∑ j, (l (i (α j)) * l' (i (β j)) - l (i (β j)) * l' (i (α j))))
    (e : Fin n → Multiplicative ℤ_[p] →* F) (he : ∀ c, Continuous (e c))
    (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = x c)
    (T : F →* F) (χ : ℤ_[p])
    (hTx : ∀ c, ∃ s : F, T (x c) = s * e c (Multiplicative.ofAdd χ) * s⁻¹)
    (φ : D →* D) (hφ : Continuous φ) (hφi : ∀ z, φ (i z) = i (T z))
    (hφi' : ∃ s, ∀ z, φ (i' z) = s * i' (T z) * s⁻¹) :
    ∃ l l', IsHom p ⊤ l ∧ IsHom p ⊤ l' ∧ om p A B l l' ≠ 0 ∧
      om p A B (fun z => l (φ z)) (fun z => l' (φ z)) = χ * om p A B l l' := by
  classical
  subst hn
  obtain ⟨hP, hS, hic, hi'c, -, -, -, ht0, hrel, hUP, -⟩ := hD
  have hg : 0 < g := by have := hM.2.1; omega
  let j0 : Fin g := ⟨0, hg⟩
  have hG := one_cusp_free_on_abelian_quotients p hM
  obtain ⟨l0, hl0, hl0e⟩ := exists_isHom_of_isAbelianPPowerBasis p hG
    (Sum.elim (fun j => if j = j0 then (1 : ℤ_[p]) else 0) (fun _ => 0))
  obtain ⟨m0, hm0, hm0e⟩ := exists_isHom_of_isAbelianPPowerBasis p hG
    (Sum.elim (fun _ => 0) (fun j => if j = j0 then (1 : ℤ_[p]) else 0))
  have h1a : ∀ j, l0 (α j) = if j = j0 then 1 else 0 := fun j => by simpa using hl0e (.inl j)
  have h1b : ∀ j, l0 (β j) = 0 := fun j => by simpa using hl0e (.inr j)
  have h2a : ∀ j, m0 (α j) = 0 := fun j => by simpa using hm0e (.inl j)
  have h2b : ∀ j, m0 (β j) = if j = j0 then 1 else 0 := fun j => by simpa using hm0e (.inr j)
  have hF1 : ∑ j, (l0 (α j) * m0 (β j) - l0 (β j) * m0 (α j)) = 1 := by
    simp [h1a, h1b, h2a, h2b]
  have hlift : ∀ m : F → ℤ_[p], IsHom p ⊤ m → ∃ L : D → ℤ_[p], IsHom p ⊤ L ∧
      (∀ z, L (i z) = m z) ∧ (∀ z, L (i' z) = 0) := by
    intro m hm
    have hmc : Continuous m := by simpa using hm.1
    let u : F →* Multiplicative ℤ_[p] :=
      { toFun := fun z => Multiplicative.ofAdd (m z)
        map_one' := by simp [isHom_map_one₂ p hm]
        map_mul' := fun a b => by
          simp [hm.2 a (Subgroup.mem_top _) b (Subgroup.mem_top _), ofAdd_add] }
    have hx : m (x 0) = 0 := by
      have h := map_surfaceCommutatorProd_eq_one α β u
      rw [phi_x0 p hM, isHom_map_inv₃ p hm (Subgroup.mem_top _)]
      have : m (surfaceCommutatorProd α β) = 0 := by simpa [u] using h
      rw [this, neg_zero]
    obtain ⟨h, ⟨hc, hhi, hhi', -⟩, -⟩ := hUP (Multiplicative ℤ_[p]) (proP_multiplicative_padicInt p) u 1 (fun _ => 1)
      (by show Continuous (fun z => Multiplicative.ofAdd (m z)); exact continuous_ofAdd.comp hmc)
      continuous_const rfl (fun c => by
        rw [Subsingleton.elim c 0]
        show Multiplicative.ofAdd (m (x 0)) = 1 * 1 * 1⁻¹
        rw [hx]; simp)
    refine ⟨fun z => Multiplicative.toAdd (h z), phi_homOf p h hc, fun z => ?_, fun z => ?_⟩
    · show Multiplicative.toAdd (h (i z)) = m z
      rw [hhi]; rfl
    · show Multiplicative.toAdd (h (i' z)) = 0
      rw [hhi']; rfl
  obtain ⟨L, hL, hLi, hLi'⟩ := hlift l0 hl0
  obtain ⟨L', hL', hLi2, hLi2'⟩ := hlift m0 hm0
  obtain ⟨s, hs⟩ := hφi'
  obtain ⟨s1, hs1⟩ := hTx 0
  have hLφ := phi_homComp p φ hφ hL
  have hL'φ := phi_homComp p φ hφ hL'
  have hLφi' : ∀ z, L (φ (i' z)) = 0 := fun z => by rw [hs z, phi_conj p hL, hLi']
  have e1 := h1 rfl L L' hL hL' hLi'
  have e2 := h1 rfl _ _ hLφ hL'φ hLφi'
  refine ⟨L, L', hL, hL', ?_, ?_⟩
  · rw [e1]
    simp only [hLi, hLi2]
    rw [hF1]
    exact one_ne_zero
  · rw [e2, e1]
    simp only [hφi, hLi, hLi2]
    exact heisenberg_one_cusp_form_comp_eq_mul p hM hl0 hm0 (e 0) (he 0) (he1 0) T χ s1 hs1

theorem double_form_comp_eq_mul {g : ℕ} {α β : Fin g → F} (hD : Dbl p x A B i i' r t c0)
    (hM : MarkSys p α β x)
    (h1 : n = 1 → ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
        om p A B l l' = ∑ j, (l (i (α j)) * l' (i (β j)) - l (i (β j)) * l' (i (α j))))
    (e : Fin n → Multiplicative ℤ_[p] →* F) (he : ∀ c, Continuous (e c))
    (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = x c)
    (T : F →* F) (χ : ℤ_[p])
    (hTx : ∀ c, ∃ s : F, T (x c) = s * e c (Multiplicative.ofAdd χ) * s⁻¹)
    (φ : D →* D) (hφ : Continuous φ) (hφi : ∀ z, φ (i z) = i (T z))
    (hφi' : ∃ s, ∀ z, φ (i' z) = s * i' (T z) * s⁻¹)
    (hφt : ∀ c, ∃ u v w : F, φ (t c) = i u * t c * i' v * i w) :
    ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' →
      om p A B (fun z => l (φ z)) (fun z => l' (φ z)) = χ * om p A B l l' := by
  classical
  obtain ⟨ll, ll', hll, hll', hne, heq⟩ : ∃ l l', IsHom p ⊤ l ∧ IsHom p ⊤ l' ∧ om p A B l l' ≠ 0 ∧
      om p A B (fun z => l (φ z)) (fun z => l' (φ z)) = χ * om p A B l l' := by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · exact exists_form_ne_zero_scaled_of_one_cusp p hD hM (by have := hM.1; omega) h1 e he he1 T χ hTx φ hφ hφi hφi'
    · exact exists_form_ne_zero_scaled_of_two_le p hD hn e he he1 T χ hTx φ hφ hφi hφi' hφt
  have hS := hD.2.1
  let f : (⊤ : Subgroup D) →* (⊤ : Subgroup D) :=
    MonoidHom.codRestrict (φ.comp (⊤ : Subgroup D).subtype) ⊤ (fun _ => Subgroup.mem_top _)
  have hrelf : (List.ofFn fun j => f (A j) * f (B j) * (f (A j))⁻¹ * (f (B j))⁻¹).prod = 1 := by
    have h1 := congrArg f hS.2.1
    rw [map_one, map_list_prod, List.map_ofFn] at h1
    have e : (⇑f ∘ fun j => A j * B j * (A j)⁻¹ * (B j)⁻¹) =
        fun j => f (A j) * f (B j) * (f (A j))⁻¹ * (f (B j))⁻¹ := by
      funext j
      simp only [Function.comp_apply, map_mul, map_inv]
    rw [e] at h1
    exact h1
  obtain ⟨z, hz⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p D ⊤ G G A B (fun j => f (A j)) (fun j => f (B j)) hS hrelf
  have hzom : ∀ m m', IsHom p ⊤ m → IsHom p ⊤ m' →
      om p A B (fun x => m (φ x)) (fun x => m' (φ x)) = z * om p A B m m' :=
    fun m m' hm hm' => hz m m' hm hm'
  have hzχ : z = χ := by
    rw [hzom _ _ hll hll'] at heq
    exact mul_right_cancel₀ hne heq
  intro l l' hl hl'
  rw [hzom l l' hl hl', hzχ]
end

theorem phi_down {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
    [T2Space D] [TotallyDisconnectedSpace D] (hP : ProP p D) {G : ℕ}
    {A B : Fin G → (⊤ : Subgroup D)} (hS : SurfSys p ⊤ G A B) (φ : D →* D) (hφ : Continuous φ)
    (χ : ℤ_[p]) (hχ : ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' →
      om p A B (fun z => l (φ z)) (fun z => l' (φ z)) = χ * om p A B l l')
    (W : Subgroup D) (hWo : IsOpen (W : Set D)) (hφW : ∀ z, z⁻¹ * φ z ∈ W)
    {g' : ℕ} {a' b' : Fin g' → W} (hS' : SurfSys p W g' a' b') :
    ∀ l l', IsHom p W l → IsHom p W l' →
      om p a' b' (fun z => l (φ z)) (fun z => l' (φ z)) = χ * om p a' b' l l' := by
  intro l l' hl hl'
  classical
  obtain ⟨g0, a, b, hSab, y, hy0, hyF⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_good_all p (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.openSubgroupIndexPInduction_holds (p := p))
    (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.surfaceIndexPStep_holds p) hP hS W hWo
  obtain ⟨l0, m0, hl0, hm0, h01⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hS
  obtain ⟨u, hu⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p D W g0 g' a b a' b' hSab hS'.2.1
  have hkeep : ∀ z : W, φ (z : D) ∈ W := fun z => by
    have h := W.mul_mem z.2 (hφW z)
    simpa using h
  let f : W →* W := MonoidHom.codRestrict (φ.comp W.subtype) W (fun z => hkeep z)
  have hrelf : (List.ofFn fun i => f (a i) * f (b i) * (f (a i))⁻¹ * (f (b i))⁻¹).prod = 1 := by
    have h1 := congrArg f hSab.2.1
    rw [map_one, map_list_prod, List.map_ofFn] at h1
    have e : (⇑f ∘ fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹) =
        fun i => f (a i) * f (b i) * (f (a i))⁻¹ * (f (b i))⁻¹ := by
      funext i
      simp only [Function.comp_apply, map_mul, map_inv]
    rw [e] at h1
    exact h1
  obtain ⟨z, hz⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p D W g0 g0 a b (fun i => f (a i)) (fun i => f (b i))
    hSab hrelf
  have hcompW : ∀ {m : D → ℤ_[p]}, IsHom p W m → IsHom p W (fun x => m (φ x)) := by
    intro m hm
    refine ⟨hm.1.comp hφ.continuousOn (fun x hx => hkeep ⟨x, hx⟩), fun x hx y hy => ?_⟩
    simp only [map_mul]
    exact hm.2 _ (hkeep ⟨x, hx⟩) _ (hkeep ⟨y, hy⟩)
  have hcD : ∀ {m : D → ℤ_[p]}, IsHom p ⊤ m → IsHom p ⊤ (fun x => m (φ x)) := by
    intro m hm
    have hmc : Continuous m := by simpa using hm.1
    refine ⟨(hmc.comp hφ).continuousOn, fun x _ y _ => ?_⟩
    simp only [map_mul]
    exact hm.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)
  have hzom : ∀ m m', IsHom p W m → IsHom p W m' →
      om p a b (fun x => m (φ x)) (fun x => m' (φ x)) = z * om p a b m m' :=
    fun m m' hm hm' => hz m m' hm hm'
  have hzχ : z = χ := by
    have e1 := hzom l0 m0 (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_hom_restrict p hl0) (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_hom_restrict p hm0)
    rw [hyF _ _ (hcD hl0) (hcD hm0), hχ l0 m0 hl0 hm0, hyF _ _ hl0 hm0, h01] at e1
    have e2 : z * y = χ * y := by linear_combination -e1
    exact mul_right_cancel₀ hy0 e2
  rw [hu _ _ (hcompW hl) (hcompW hl'), hzom l l' hl hl', hu l l' hl hl', hzχ]
  ring

def ActionExtendsWithConjugator : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    (n = 1 → ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
        om p A B l l' = ∑ j, (l (i (α j)) * l' (i (β j)) - l (i (β j)) * l' (i (α j)))) →
    ∀ W : Subgroup D, W.Normal → IsOpen (W : Set D) → ∀ (g' : ℕ) (a' b' : Fin g' → W),
    SurfSys p W g' a' b' → ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∃ φ : D →* D, Continuous φ ∧ (∀ z, φ (i z) = i (ρ σ z)) ∧
        (∃ s ∈ W, ∀ z, φ (i' z) = s * i' (ρ σ z) * s⁻¹) ∧
        (∀ z, z⁻¹ * φ z ∈ W) ∧ ∀ l l', IsHom p W l → IsHom p W l' →
          om p a' b' (fun z => l (φ z)) (fun z => l' (φ z)) = cyclotomicCharPadicInt₃ p σ * om p a' b' l l'

theorem actionExtendsWithConjugator_of_localVanishing (hL : LocalProperty p) : ActionExtendsWithConjugator p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM D _ _ _ _ _ _ G A B i i' r t c0 hD h1 W hWn hWo g' a' b' hS'
  choose e he hex hρ using hM.2.2
  let N : Subgroup F := W.comap i ⊓ W.comap i'
  have hNn : N.Normal := by
    have : (W.comap i).Normal := Subgroup.Normal.comap hWn i
    have : (W.comap i').Normal := Subgroup.Normal.comap hWn i'
    exact Subgroup.normal_inf_normal _ _
  have hNo : IsOpen (N : Set F) := (hWo.preimage hD.2.2.1).inter (hWo.preimage hD.2.2.2.1)
  obtain ⟨H, hHo, hHH0, hH⟩ := hL H0 F ρ g n α β x hM e he hex N hNn hNo
  refine ⟨H, hHo, hHH0, fun σ hσ => ?_⟩
  obtain ⟨hTN, hTc⟩ := hH σ hσ
  have hc : Continuous (ρ σ) := hM.1.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)
  obtain ⟨φ, hφ, hφi, ⟨s, hsW, hφi'⟩, hφt, hφW⟩ := phi_ext p hD e he hex W hWn hWo
    (ρ σ).toMonoidHom hc (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) hTN hTc
  have hD' := double_form_comp_eq_mul p hD hM.2.1 h1 e he hex (ρ σ).toMonoidHom (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))
    (fun c => hρ c σ) φ hφ hφi ⟨s, hφi'⟩ hφt
  refine ⟨φ, hφ, hφi, ⟨s, hsW, hφi'⟩, hφW, ?_⟩
  exact phi_down p hD.1 hD.2.1 φ hφ _ hD' W hWo hφW hS'

theorem phi_main_of (hL : LocalProperty p) : ActionExtendsToDouble p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM D _ _ _ _ _ _ G A B i i' r t c0 hD h1 W hWn hWo g' a' b' hS'
  obtain ⟨H, hHo, hHH0, hH⟩ := actionExtendsWithConjugator_of_localVanishing p hL H0 F ρ g n α β x hM D G A B i i' r t c0 hD h1 W hWn
    hWo g' a' b' hS'
  refine ⟨H, hHo, hHH0, fun σ hσ => ?_⟩
  obtain ⟨φ, hφ, hφi, -, hφW, hom⟩ := hH σ hσ
  exact ⟨φ, hφ, hφi, hφW, hom⟩

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ActionOnDouble
