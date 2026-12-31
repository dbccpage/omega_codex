import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceIndexP.SubgroupSystem

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceIndexP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules Topology

variable {p : ℕ} [hp : Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
variable {U U' : Subgroup F}

theorem eq_of_generators_mem_homEqualizerSubgroup {h : ℕ} (a b : Fin (h + 1) → U) (ch : U →* Multiplicative (ZMod p))
    (hle : U' ≤ U) (hch : IsLocallyConstant ch) (hU' : ∀ x : U, (x : F) ∈ U' ↔ ch x = 1)
    (hS : SurfSys p U (h + 1) a b) (ha0 : ch (a 0) = Multiplicative.ofAdd 1)
    (ha : ∀ i : Fin h, ch (a i.succ) = 1) (hb : ∀ i, ch (b i) = 1)
    {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (t1 t2 : U' →* P)
    (h1 : IsLocallyConstant t1) (h2 : IsLocallyConstant t2)
    (eA : ∀ k, ssA p a k ∈ homEqualizerSubgroup t1 t2) (eB : ∀ k, indexPSecondFamily p a b k ∈ homEqualizerSubgroup t1 t2) : t1 = t2 := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have := finite_zmodWreathProduct (p := p) P
  set S := homEqualizerSubgroup (U' := U') t1 t2 with hSdef
  set w := (List.ofFn fun i : Fin h => a i.succ * b i.succ * (a i.succ)⁻¹ * (b i.succ)⁻¹).prod
  have hw1 : a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ * w = 1 := by
    have h0 := hS.2.1
    rw [List.ofFn_succ, List.prod_cons] at h0; exact h0
  have hgA : ∀ n : ℕ, n < p → ∀ i : Fin h, conjByPow (a 0) n (a i.succ) ∈ S := by
    intro n hn i
    have := eA (Fin.succ ⟨n * h + i, mul_add_fin_lt_mul n hn i⟩)
    rwa [indexPFirstFamily_succ, (blockOfIndex_placeInBlock_mk n hn i).1, (blockOfIndex_placeInBlock_mk n hn i).2] at this
  have hgB : ∀ n : ℕ, n < p → ∀ i : Fin h, conjByPow (a 0) n (b i.succ) ∈ S := by
    intro n hn i
    have := eB (Fin.succ ⟨n * h + i, mul_add_fin_lt_mul n hn i⟩)
    rwa [indexPSecondFamily_succ, (blockOfIndex_placeInBlock_mk n hn i).1, (blockOfIndex_placeInBlock_mk n hn i).2] at this
  have hw : ∀ n : ℕ, n < p → a 0 ^ n * w * (a 0 ^ n)⁻¹ ∈ S := by
    intro n hn
    rw [← prod_commutator_conjByPow]
    apply Subgroup.list_prod_mem
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact S.mul_mem (S.mul_mem (S.mul_mem (hgA n hn i) (hgB n hn i)) (S.inv_mem (hgA n hn i)))
      (S.inv_mem (hgB n hn i))
  have agree : ∀ x : U, (∀ j, kernelConjugate ch (a 0) j x ∈ S) →
      wreathInducedHom ch hU' (a 0) ha0 t2 x = wreathInducedHom ch hU' (a 0) ha0 t1 x := by
    intro x hx
    refine SemidirectProduct.ext (funext fun j => ?_) rfl
    obtain ⟨_, e⟩ := hx j
    exact e.symm
  have cjA0 : ∀ j, kernelConjugate ch (a 0) j (a 0) ∈ S := by
    intro j
    have e : kernelConjugate ch (a 0) j (a 0) = (a 0 ^ p) ^ ((j.val + 1) / p) := by
      rw [kernelConjugate, ha0, toAdd_ofAdd, ZMod.val_add, ZMod.val_one, ← pow_succ, pow_mul_pow_mod_inv_eq_pow_div]
    rw [e]
    exact S.pow_mem (eA 0) _
  have cjA : ∀ (i : Fin h) j, kernelConjugate ch (a 0) j (a i.succ) ∈ S := by
    intro i j
    have e : kernelConjugate ch (a 0) j (a i.succ) = conjByPow (a 0) j.val (a i.succ) := by
      rw [kernelConjugate, ha i, toAdd_one, add_zero]; rfl
    rw [e]; exact hgA _ (ZMod.val_lt j) i
  have cjB : ∀ (i : Fin h) j, kernelConjugate ch (a 0) j (b i.succ) ∈ S := by
    intro i j
    have e : kernelConjugate ch (a 0) j (b i.succ) = conjByPow (a 0) j.val (b i.succ) := by
      rw [kernelConjugate, hb, toAdd_one, add_zero]; rfl
    rw [e]; exact hgB _ (ZMod.val_lt j) i
  have cjB0 : ∀ j, kernelConjugate ch (a 0) j (b 0) ∈ S := by
    intro j
    have e : kernelConjugate ch (a 0) j (b 0) =
        ((List.range j.val).map fun k => a 0 ^ k * w * (a 0 ^ k)⁻¹).prod⁻¹ * b 0 := by
      rw [← pow_conj_eq_prod_conj_inv_mul (a 0) (b 0) w hw1, kernelConjugate, hb, toAdd_one, add_zero]
    rw [e]
    refine S.mul_mem (S.inv_mem (Subgroup.list_prod_mem _ ?_)) (eB 0)
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact hw k (lt_trans (List.mem_range.1 hk) (ZMod.val_lt j))
  have hrel1 : (List.ofFn fun i => wreathInducedHom ch hU' (a 0) ha0 t1 (a i) * wreathInducedHom ch hU' (a 0) ha0 t1 (b i) *
      (wreathInducedHom ch hU' (a 0) ha0 t1 (a i))⁻¹ * (wreathInducedHom ch hU' (a 0) ha0 t1 (b i))⁻¹).prod = 1 := by
    have := congrArg (wreathInducedHom ch hU' (a 0) ha0 t1) hS.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at this
    rw [← this]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    simp only [Function.comp_apply, map_mul, map_inv]
  obtain ⟨T0, -, hu⟩ := hS.2.2 (zmodWreathProduct₂ p P) (isPGroup_zmodWreathProduct P hP) _ _ hrel1
  have e1 := hu _ ⟨isLocallyConstant_wreathInducedHom ch hU' (a 0) ha0 t1 h1 hch, fun _ => rfl, fun _ => rfl⟩
  have e2 := hu (wreathInducedHom ch hU' (a 0) ha0 t2) ⟨isLocallyConstant_wreathInducedHom ch hU' (a 0) ha0 t2 h2 hch, fun i => ?_, fun i => ?_⟩
  rotate_left
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact agree _ cjA0
    · exact agree _ (cjA i)
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact agree _ cjB0
    · exact agree _ (cjB i)
  have heq := e2.trans e1.symm
  ext x
  have key : ∀ (t : U' →* P) (hm : ((kernelConjugate ch (a 0) 0 (Subgroup.inclusion hle x) : U) : F) ∈ U'),
      t ⟨_, hm⟩ = t x := by
    intro t hm
    congr 1
    apply Subtype.ext
    have hx : ch (Subgroup.inclusion hle x) = 1 := (hU' _).1 (by simp)
    simp [kernelConjugate, hx]
  have := congrArg (fun T : U →* zmodWreathProduct₂ p P => (T (Subgroup.inclusion hle x)).left 0) heq
  simp only [wreathInducedHom_left] at this
  rw [key t1, key t2] at this
  exact this.symm

end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceIndexP
