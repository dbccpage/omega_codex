import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.SetLift
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.Kernel
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.KernelReduction.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftOfKilledObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinAllFields.Gal.Pres ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual Filter IsLocalRing TensorProduct ArtinAllFieldsProofs.BasePointObstruction

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

def ι₀ {C R₀ : Type} [CommRing C] [CommRing R₀] (N : Ideal C) [Module R₀ N] (N₀ : Submodule R₀ N) :
    MatrixVectorAlgebra n R₀ ⊗[R₀] N₀ →+ El n C :=
  (ιN N).comp (LinearMap.lTensor (MatrixVectorAlgebra n R₀) N₀.subtype).toAddMonoidHom

theorem finite_span {R₀ : Type} [CommRing R₀] [IsCNL R₀] [Finite (ResidueField R₀)] {𝔶 : Ideal (𝒰 O D.K n)} (φ : R₀ →+* 𝒰 O D.K n ⧸ 𝔶) [IsLocalHom φ]
    (C : Type) [CommRing C] [Algebra O C] [IsCNL C] [IsArtinianRing C] (N : Ideal C) (g : 𝒰 O D.K n →ₐ[O] C) [IsLocalHom g]
    [Module R₀ N] (hact : ∀ (r : R₀) (u : 𝒰 O D.K n) (z : N), φ r = Ideal.Quotient.mk 𝔶 u → ((r • z : N) : C) = g u * z)
    (s : Finset N) : Finite (Submodule.span R₀ (s : Set N)) := by
  classical
  have : IsLocalRing C := IsCNL.isLocalRing
  have : IsLocalRing R₀ := IsCNL.isLocalRing
  have : IsNoetherianRing R₀ := IsCNL.isNoetherianRing
  obtain ⟨k, hk⟩ : ∃ k : ℕ, maximalIdeal C ^ k = ⊥ := by
    have h := IsArtinianRing.isNilpotent_jacobson_bot (R := C)
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h
    exact h
  have hm : ∀ a ∈ maximalIdeal R₀, ∃ u, φ a = Ideal.Quotient.mk 𝔶 u ∧ g u ∈ maximalIdeal C := by
    intro a ha
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (φ a)
    refine ⟨u, hu.symm, (mem_maximalIdeal _).2 fun hgu => (mem_maximalIdeal _).1 ha ?_⟩
    exact isUnit_of_map_unit φ a (hu ▸ (isUnit_of_map_unit g u hgu).map (Ideal.Quotient.mk 𝔶))
  have hpow : ∀ j : ℕ, ∀ r ∈ maximalIdeal R₀ ^ j, ∀ z : N, ((r • z : N) : C) ∈ maximalIdeal C ^ j := by
    intro j
    induction j with
    | zero => intro r _ z; simp
    | succ j ih =>
      intro r hr
      rw [pow_succ'] at hr
      refine Submodule.mul_induction_on hr (fun a ha b hb z => ?_) (fun x y hx hy z => ?_)
      · obtain ⟨u, hu, hgu⟩ := hm a ha
        rw [mul_smul, hact a u _ hu, pow_succ']
        exact Ideal.mul_mem_mul hgu (ih b hb z)
      · rw [add_smul, Submodule.coe_add]; exact add_mem (hx z) (hy z)
  have hkill : ∀ r ∈ maximalIdeal R₀ ^ k, ∀ z : N, r • z = 0 := fun r hr z =>
    Subtype.ext (by have := hpow k r hr z; rwa [hk, Ideal.mem_bot] at this)
  have : Finite (R₀ ⧸ maximalIdeal R₀) := ‹Finite (ResidueField R₀)›
  have : Finite (R₀ ⧸ maximalIdeal R₀ ^ k) := Ideal.finite_quotient_pow (IsNoetherian.noetherian _) k
  let F : (s → R₀ ⧸ maximalIdeal R₀ ^ k) → N := fun q => ∑ x : s, (q x).out • (x : N)
  have hsub : (Submodule.span R₀ (s : Set N) : Set N) ⊆ Set.range F := by
    intro m hm'
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hm'
    refine ⟨fun x => Ideal.Quotient.mk _ (f x), ?_⟩
    rw [← hf, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : (Ideal.Quotient.mk (maximalIdeal R₀ ^ k) (f x)).out - f x ∈ maximalIdeal R₀ ^ k :=
      Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out _)
    rw [← sub_eq_zero, ← sub_smul]
    exact hkill _ hx _
  exact Set.Finite.to_subtype ((Set.finite_range F).subset hsub)

theorem t_mem_core (S : D.K.Lev) (j : Fin n) : (uS O D.K n).t j ∈ core O n D S := by
  unfold core Cond.all Cond.ideal
  exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (Cond.Eqn.zero j (Set.mem_univ _))))

theorem descend {R₀ : Type} [CommRing R₀] (X : D.K.G →* MatrixVectorAlgebra n R₀) (S : D.K.Lev)
    (C : Type) [CommRing C] [IsLocalRing C] (N : Ideal C) (hN : N * N = ⊥) [Module R₀ N]
    (hfin : ∀ s : Finset N, Finite (Submodule.span R₀ (s : Set N)))
    (t : Fin n → C) (ht : ∀ j, ∀ z ∈ N, t j * z = 0)
    (x₀ : D.K.G → El n C) (hlc : IsLocallyConstant x₀) (h1 : x₀ 1 = 1)
    (hinv : ∀ a, ∀ j ∈ inertiaOff D.K.G S.set, x₀ (a * j) = x₀ a)
    (hoff : ∀ w ∉ S.set, ∀ j : D.K.G, (j : 𝔾 p) ∈ w.I → ∀ a : D.K.G, a⁻¹ * j * a ∈ inertiaOff D.K.G S.set)
    (hres : ∀ a, Resid N (x₀ a) (X a)) (hunit : ∀ a j, IsUnit (tail j (x₀ a).y)) (hXu : ∀ a j, IsUnit (tail j (X a).y))
    (hdef : ∀ a b, (groupLaw₂ t (x₀ a) (x₀ b)).map (Ideal.Quotient.mk N) = (x₀ (a * b)).map (Ideal.Quotient.mk N))
    {σ : Type} [Fintype σ] (v : σ → Place p) (y : σ → D.K.G → El n C) (hylc : ∀ i, IsLocallyConstant (y i))
    (hy : ∀ i a, ↑a ∈ (v i).D → (y i a).map (Ideal.Quotient.mk N) = (x₀ a).map (Ideal.Quotient.mk N))
    (hyh : ∀ i a b, ↑a ∈ (v i).D → ↑b ∈ (v i).D → y i (a * b) = groupLaw₂ t (y i a) (y i b)) :
    ∃ (N₀ : Submodule R₀ N) (_ : Finite N₀) (c : D.K.G → D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀)) (s : σ → D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀)),
      (∀ a b, groupLaw₂ t (x₀ a) (x₀ b) = groupLaw₂ t (1 + ι₀ N N₀ (c a b)) (x₀ (a * b))) ∧
      (∀ i a, ↑a ∈ (v i).D → x₀ a = groupLaw₂ t (1 + ι₀ N N₀ (s i a)) (y i a)) ∧
      c ∈ DiscreteCohomology.Z2 (obstructionRep X N₀) ⊤ ∧ (∀ w ∉ S.set, Unram2 ⊤ w c) ∧ (∀ i, SmoothOn (v i).D (s i)) ∧
      ∀ i (a b : D.K.G), ↑a ∈ (v i).D → ↑b ∈ (v i).D → c a b = obstructionRep X N₀ a (s i b) - s i (a * b) + s i a := by
  classical
  let M := MatrixVectorAlgebra n R₀ ⊗[R₀] N
  let Fc : El n C → El n C → El n C → M := fun u u' w =>
    if h : ∃ A : M, groupLaw₂ t u u' = groupLaw₂ t (1 + ιN N A) w then h.choose else 0
  let Fs : El n C → El n C → M := fun u w => if h : ∃ A : M, u = groupLaw₂ t (1 + ιN N A) w then h.choose else 0
  let cN : D.K.G → D.K.G → M := fun a b => Fc (x₀ a) (x₀ b) (x₀ (a * b))
  let sN : σ → D.K.G → M := fun i a => Fs (x₀ a) (y i a)
  have hcex : ∀ a b, ∃ A : M, groupLaw₂ t (x₀ a) (x₀ b) = groupLaw₂ t (1 + ιN N A) (x₀ (a * b)) := by
    intro a b
    obtain ⟨m, hm, -⟩ := existsUnique_eq_gmul_one_add N hN t ht (x₀ (a * b)) (X (a * b)) (hres _) (hunit _)
      ((Group.isUnit _).map X) _ (ArtinAllFieldsProofs.KernelElementDescent.sub_mem_of_map_quotient_eq N (hdef a b))
    exact ⟨obstructionRep X N (a * b) m, by rw [hm, ArtinAllFieldsProofs.KernelElementDescent.move N hN t ht X _ _ (hres _) (hunit _) (hXu _)]⟩
  have hsex : ∀ i a, ↑a ∈ (v i).D → ∃ A : M, x₀ a = groupLaw₂ t (1 + ιN N A) (y i a) := by
    intro i a ha
    obtain ⟨m, hm, -⟩ := existsUnique_eq_gmul_one_add N hN t ht (x₀ a) (X a) (hres _) (hunit _)
      ((Group.isUnit _).map X) _ (ArtinAllFieldsProofs.KernelElementDescent.sub_mem_of_map_quotient_eq N (hy i a ha))
    refine ⟨-obstructionRep X N a m, ?_⟩
    rw [hm, ← ArtinAllFieldsProofs.KernelElementDescent.move N hN t ht X _ _ (hres _) (hunit _) (hXu _), ← groupMul_assoc, gmul_one_add_one_add N hN t,
      neg_add_cancel, map_zero, add_zero, one_groupMul]
  have hc : ∀ a b, groupLaw₂ t (x₀ a) (x₀ b) = groupLaw₂ t (1 + ιN N (cN a b)) (x₀ (a * b)) := by
    intro a b
    have h := hcex a b
    simp only [cN, Fc, dif_pos h]
    exact h.choose_spec
  have hs : ∀ i a, ↑a ∈ (v i).D → x₀ a = groupLaw₂ t (1 + ιN N (sN i a)) (y i a) := by
    intro i a ha
    have h := hsex i a ha
    simp only [sN, Fs, dif_pos h]
    exact h.choose_spec
  have hcan : ∀ e {A B : M}, groupLaw₂ t (1 + ιN N A) (x₀ e) = groupLaw₂ t (1 + ιN N B) (x₀ e) → A = B := fun e _ _ h =>
    ArtinAllFieldsProofs.KernelElementDescent.cancel N hN t ht X (x₀ e) e (hres e) (hunit e) (hXu e) h
  have hmv : ∀ a (m : M), groupLaw₂ t (x₀ a) (1 + ιN N m) = groupLaw₂ t (1 + ιN N (obstructionRep X N a m)) (x₀ a) := fun a m =>
    (ArtinAllFieldsProofs.KernelElementDescent.move N hN t ht X (x₀ a) a (hres a) (hunit a) (hXu a) m).symm
  have hcoc : ∀ a b d, cN (a * b) d + cN a b = obstructionRep X N a (cN b d) + cN a (b * d) := by
    intro a b d
    apply hcan (a * b * d)
    calc groupLaw₂ t (1 + ιN N (cN (a * b) d + cN a b)) (x₀ (a * b * d))
        = groupLaw₂ t (1 + ιN N (cN a b)) (groupLaw₂ t (1 + ιN N (cN (a * b) d)) (x₀ (a * b * d))) := by
          rw [← groupMul_assoc, gmul_one_add_one_add N hN t, add_comm (cN a b)]
      _ = groupLaw₂ t (groupLaw₂ t (x₀ a) (x₀ b)) (x₀ d) := by rw [← hc (a * b) d, ← groupMul_assoc, ← hc a b]
      _ = groupLaw₂ t (x₀ a) (groupLaw₂ t (x₀ b) (x₀ d)) := groupMul_assoc _ _ _ _
      _ = groupLaw₂ t (groupLaw₂ t (1 + ιN N (obstructionRep X N a (cN b d))) (x₀ a)) (x₀ (b * d)) := by
          rw [hc b d, ← groupMul_assoc, hmv]
      _ = groupLaw₂ t (1 + ιN N (obstructionRep X N a (cN b d))) (groupLaw₂ t (1 + ιN N (cN a (b * d))) (x₀ (a * (b * d)))) := by
          rw [groupMul_assoc, hc a (b * d)]
      _ = groupLaw₂ t (1 + ιN N (obstructionRep X N a (cN b d) + cN a (b * d))) (x₀ (a * b * d)) := by
          rw [← groupMul_assoc, gmul_one_add_one_add N hN t, mul_assoc]
  have hcs : ∀ i (a b : D.K.G), ↑a ∈ (v i).D → ↑b ∈ (v i).D →
      cN a b = obstructionRep X N a (sN i b) - sN i (a * b) + sN i a := by
    intro i a b ha hb
    have hab : ((a * b : D.K.G) : 𝔾 p) ∈ (v i).D := by rw [Subgroup.coe_mul]; exact mul_mem ha hb
    have hyinv : y i (a * b) = groupLaw₂ t (1 + ιN N (-sN i (a * b))) (x₀ (a * b)) := by
      rw [hs i (a * b) hab, ← groupMul_assoc, gmul_one_add_one_add N hN t, neg_add_cancel, map_zero, add_zero, one_groupMul]
    apply hcan (a * b)
    calc groupLaw₂ t (1 + ιN N (cN a b)) (x₀ (a * b)) = groupLaw₂ t (x₀ a) (x₀ b) := (hc a b).symm
      _ = groupLaw₂ t (groupLaw₂ t (x₀ a) (1 + ιN N (sN i b))) (y i b) := by rw [groupMul_assoc, ← hs i b hb]
      _ = groupLaw₂ t (groupLaw₂ t (1 + ιN N (obstructionRep X N a (sN i b))) (groupLaw₂ t (1 + ιN N (sN i a)) (y i a))) (y i b) := by
          rw [hmv, ← hs i a ha]
      _ = groupLaw₂ t (1 + ιN N (obstructionRep X N a (sN i b) + sN i a)) (y i (a * b)) := by
          rw [hyh i a b ha hb, ← gmul_one_add_one_add N hN t]; simp only [groupMul_assoc]
      _ = groupLaw₂ t (1 + ιN N (obstructionRep X N a (sN i b) - sN i (a * b) + sN i a)) (x₀ (a * b)) := by
          rw [hyinv, ← groupMul_assoc, gmul_one_add_one_add N hN t]
          congr 3
          abel
  have hunr : ∀ w ∉ S.set, ∀ a b j : D.K.G, (j : 𝔾 p) ∈ w.I → cN (a * j) b = cN a b ∧ cN a (b * j) = cN a b := by
    intro w hw a b j hj
    have hjI : j ∈ inertiaOff D.K.G S.set := ⟨w, hw, hj⟩
    have h1 : x₀ (a * j * b) = x₀ (a * b) := by
      rw [show a * j * b = a * b * (b⁻¹ * j * b) by group]; exact hinv _ _ (hoff w hw j hj b)
    refine ⟨?_, ?_⟩
    · show Fc (x₀ (a * j)) (x₀ b) (x₀ (a * j * b)) = Fc (x₀ a) (x₀ b) (x₀ (a * b))
      rw [hinv a j hjI, h1]
    · show Fc (x₀ a) (x₀ (b * j)) (x₀ (a * (b * j))) = Fc (x₀ a) (x₀ b) (x₀ (a * b))
      rw [hinv b j hjI, ← mul_assoc, hinv (a * b) j hjI]
  have hcN_lc : IsLocallyConstant (Function.uncurry cN) := by
    have h3 : IsLocallyConstant fun ab : D.K.G × D.K.G => (x₀ ab.1, x₀ ab.2, x₀ (ab.1 * ab.2)) :=
      (hlc.comp_continuous continuous_fst).prodMk
        ((hlc.comp_continuous continuous_snd).prodMk (hlc.comp_continuous continuous_mul))
    exact h3.comp fun tr => Fc tr.1 tr.2.1 tr.2.2
  have hsN_lc : ∀ i, IsLocallyConstant (sN i) := fun i =>
    (hlc.prodMk (hylc i)).comp fun pr => Fs pr.1 pr.2
  have hV : (Set.range (Function.uncurry cN) ∪ ⋃ i, Set.range (sN i)).Finite :=
    hcN_lc.range_finite.union (Set.finite_iUnion fun i => (hsN_lc i).range_finite)
  obtain ⟨N₀, hN₀f, hN₀⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite _ hV
  have hN₀fin : Finite N₀ := by
    obtain ⟨T, hT⟩ := (Module.Finite.iff_fg.1 hN₀f)
    have := hfin T
    rw [hT] at this
    exact this
  have : Module.Free R₀ (MatrixVectorAlgebra n R₀) := Module.Free.of_equiv MatrixVectorAlgebra.equiv
  let j := N₀.subtype.lTensor (MatrixVectorAlgebra n R₀)
  have hjinj : Function.Injective j := Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hjrep : ∀ a (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀), j (obstructionRep X N₀ a m) = obstructionRep X N a (j m) := by
    intro a m
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul z w => simp [j, obstructionRep, Representation.tprod_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  let Fp : M → MatrixVectorAlgebra n R₀ ⊗[R₀] N₀ := fun m => if h : m ∈ LinearMap.range j then h.choose else 0
  have hFp : ∀ m ∈ LinearMap.range j, j (Fp m) = m := fun m h => by simp only [Fp, dif_pos h]; exact h.choose_spec
  let c : D.K.G → D.K.G → MatrixVectorAlgebra n R₀ ⊗[R₀] N₀ := fun a b => Fp (cN a b)
  let s : σ → D.K.G → MatrixVectorAlgebra n R₀ ⊗[R₀] N₀ := fun i a => Fp (sN i a)
  have hjc : ∀ a b, j (c a b) = cN a b := fun a b => hFp _ (hN₀ (Or.inl ⟨(a, b), rfl⟩))
  have hjs : ∀ i a, j (s i a) = sN i a := fun i a => hFp _ (hN₀ (Or.inr (Set.mem_iUnion.2 ⟨i, a, rfl⟩)))
  have hι : ∀ m, ι₀ N N₀ m = ιN N (j m) := fun _ => rfl
  refine ⟨N₀, hN₀fin, c, s, fun a b => ?_, fun i a ha => ?_, ?_, fun w hw a b k _ _ hk => ?_, fun i => ?_, fun i a b ha hb => ?_⟩
  · rw [hι, hjc]; exact hc a b
  · rw [hι, hjs]; exact hs i a ha
  · refine ⟨?_, fun a b d _ _ _ => hjinj ?_⟩
    · have : IsLocallyConstant (Function.uncurry c) := hcN_lc.comp Fp
      exact ArtinSoluble.Selmer.smoothOn₂_of this ⊤
    · rw [map_add, map_add, hjrep, hjc, hjc, hjc, hjc, hcoc]
  · exact ⟨congrArg Fp (hunr w hw a b k hk).1, congrArg Fp (hunr w hw a b k hk).2⟩
  · exact ArtinSoluble.Selmer.smoothOn_of ((hsN_lc i).comp Fp) _
  · apply hjinj
    rw [map_add, map_sub, hjrep, hjc, hjs, hjs, hjs]
    exact hcs i a b ha hb

end ArtinAllFieldsProofs.LiftOfKilledObstruction
