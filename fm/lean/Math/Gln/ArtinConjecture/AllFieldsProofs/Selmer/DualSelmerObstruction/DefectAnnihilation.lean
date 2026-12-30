import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.LocalConditions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraceZeroAdjointModule
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {R : Type} [CommRing R]

theorem coe_pr_eq_sub_trace_smul (hN : IsUnit ((n + 1 : ℕ) : R)) (M : Mat n R) :
    (pr hN M).1 = M - ((↑hN.unit⁻¹ : R) * M.trace) • (1 : Mat n R) := rfl

theorem pr_val_of_trace_eq_zero (hN : IsUnit ((n + 1 : ℕ) : R)) {M : Mat n R} (h : M.trace = 0) : (pr hN M).1 = M := by
  rw [coe_pr_eq_sub_trace_smul, h, mul_zero, zero_smul, sub_zero]

theorem isUnit_of_res1 [IsLocalRing R] {M : Mat n R} (h : IsResiduallyTrivial M) : IsUnit M := by
  have hmap : M.map (IsLocalRing.residue R) = 1 := by
    ext i k
    have h0 : IsLocalRing.residue R ((M - 1) i k) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 (h i k))
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h0
    rw [Matrix.map_apply, h0]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  have hdet : IsLocalRing.residue R M.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, Matrix.det_one]
  rw [Matrix.isUnit_iff_isUnit_det]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [hdet]; exact one_ne_zero)

variable [IsLocalRing R]

theorem traceZeroAdjointRep_val {x : F.G → Mat n R} (h : IsLift x) (g : F.G) (M : M0 n R) : (traceZeroAdjointRep h g M).1 = x g * M.1 * x g⁻¹ := rfl

theorem x_inv_mul {x : F.G → Mat n R} (h : IsLift x) (g : F.G) : x g⁻¹ * x g = 1 := by
  rw [← h.mul, inv_mul_cancel, x_one h]

theorem x_mul_inv {x : F.G → Mat n R} (h : IsLift x) (g : F.G) : x g * x g⁻¹ = 1 := by
  rw [← h.mul, mul_inv_cancel, x_one h]

omit [IsLocalRing R] in
theorem isCont_k [Finite R] {x : F.G → Mat n R} (h : IsLift x) (U : F.G → M0 n R) (hU : SmoothOn ⊤ U) :
    IsCont R (fun g => -((U g).1 * x g)) := by
  obtain ⟨N0, hN0⟩ := hU
  obtain ⟨Nx, -, -, hx⟩ := h.cont
  obtain ⟨m, hm⟩ := (IsArtinianRing.isNilpotent_jacobson_bot (R := R))
  rw [Ideal.jacobson_bot] at hm
  refine ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun k t => ?_⟩
  have h1 : ∀ᶠ t' in nhds t, x t' = x t := by
    filter_upwards [hx m t] with t' ht'
    rw [hm, Submodule.zero_eq_bot, Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at ht'
    exact ht'
  have h2 : ∀ᶠ t' in nhds t, ((t⁻¹ * t' : F.G) : 𝔾 p) ∈ N0 := by
    have hc : Continuous fun t' : F.G => ((t⁻¹ * t' : F.G) : 𝔾 p) :=
      continuous_subtype_val.comp (continuous_const.mul continuous_id)
    exact hc.continuousAt.preimage_mem_nhds (N0.isOpen.mem_nhds (by simp))
  filter_upwards [h1, h2] with t' e1 e2
  have : U t' = U t := by
    have := hN0 t (t⁻¹ * t') trivial trivial e2
    rwa [mul_inv_cancel_left] at this
  rw [e1, this, sub_self]
  exact zero_mem _

omit [IsLocalRing R] in
theorem scalar_chart (A T : Mat n R) (η : Fin (n + 1) → R) (hT : T = 1 + ∑ i, η i • (A - 1) ^ (i : ℕ)) (α β : R) :
    ∃ δ : Fin (n + 1) → R, α • T - chartLin A η δ (β • A) = 0 := by
  set B : Mat n R := A - 1 with hB
  let V : Submodule R (Mat n R) := Submodule.span R (Set.range fun a : Fin (n + 1) => B ^ (a : ℕ))
  have hpow : ∀ k, k ≤ n → B ^ k ∈ V := fun k hk => Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩
  have hA : A = B + 1 := by rw [hB]; abel
  have hcomm : Commute B A := by rw [hA]; exact (Commute.refl B).add_right (Commute.one_right B)
  have hterm : ∀ (a : Fin (n + 1)) (i : ℕ), i ∈ Finset.range a.1 → B ^ i * (β • A) * B ^ (a.1 - 1 - i) ∈ V := by
    intro a i hi
    rw [Finset.mem_range] at hi
    have e : B ^ i * (β • A) * B ^ (a.1 - 1 - i) = β • (B ^ (a.1 - 1 + 1) + B ^ (a.1 - 1)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← (hcomm.pow_left _).eq, ← Matrix.mul_assoc, ← pow_add,
        show i + (a.1 - 1 - i) = a.1 - 1 by omega, hA, Matrix.mul_add, Matrix.mul_one, ← pow_succ]
    rw [e]
    exact Submodule.smul_mem _ _ (add_mem (hpow _ (by omega)) (hpow _ (by omega)))
  have hQ : (∑ a : Fin (n + 1), η a • ∑ i ∈ Finset.range a.1, B ^ i * (β • A) * B ^ (a.1 - 1 - i)) ∈ V :=
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi => hterm a i hi)
  have hTV : T ∈ V := by
    rw [hT]
    refine add_mem (by simpa using hpow 0 (Nat.zero_le _)) (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_)
    exact hpow _ (by omega)
  have hmem : α • T - ∑ a : Fin (n + 1), η a • ∑ i ∈ Finset.range a.1, B ^ i * (β • A) * B ^ (a.1 - 1 - i) ∈ V :=
    sub_mem (Submodule.smul_mem _ _ hTV) hQ
  obtain ⟨δ, hδ⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hmem
  refine ⟨δ, ?_⟩
  unfold chartLin
  rw [hδ]
  abel

variable [Finite R]

theorem killed_of {S : F.Lev} {P : Sol F n R} (hP : IsSol S P) (hN : IsUnit ((n + 1 : ℕ) : R)) {f : F.G → F.G → Mat n R}
    {w : WildPrime F → F.G → Mat n R} {e : TamePrime F → Mat n R} (ho : IsLiftObstruction S (Base.of P) f w e)
    (hf0 : ∀ g h, (f g h * P.x (g * h)⁻¹).trace = 0) (hw0 : ∀ v (g : Dec v.1), (w v ↑g * (P.x ↑g * P.j v)⁻¹).trace = 0)
    (u : R) (U : F.G → M0 n R) (hU : SmoothOn ⊤ U) (hUn : ∀ w' ∉ S.set, ∀ a j : F.G, ↑j ∈ w'.I → U (a * j) = U a)
    (hc : ∀ a b, smulHom u (cc P hN f a b) = traceZeroAdjointRep hP.rep a (U b) - U (a * b) + U a)
    (hL : ∀ i, (fun g => smulHom u (tt P hN ho i g)) - U ∈ SelmerLocalCondition₂ P hP.rep i) : Killed S (Base.of P) u f w e := by
  refine ⟨fun g => -((U g).1 * P.x g), isCont_k hP.rep U hU, ?_, ?_, ?_, ?_⟩
  · intro a j hj
    obtain ⟨w', hw', hjw⟩ := hj
    show -((U (a * j)).1 * P.x (a * j)) = -((U a).1 * P.x a)
    rw [hUn w' hw' a j hjw, hP.rep.mul, hP.unr j ⟨w', hw', hjw⟩, Matrix.mul_one]
  · intro g h
    have e0 := congrArg Subtype.val (hc g h)
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, traceZeroAdjointRep_val] at e0
    have e1 : (smulHom u (cc P hN f g h)).1 = u • (f g h * P.x (g * h)⁻¹) := by
      show u • (pr hN _).1 = _
      rw [pr_val_of_trace_eq_zero hN (hf0 g h)]
    rw [e1] at e0
    have e2 := congrArg (· * P.x (g * h)) e0
    rw [Matrix.smul_mul, Matrix.mul_assoc, x_inv_mul hP.rep, Matrix.mul_one] at e2
    show u • f g h = -((U (g * h)).1 * P.x (g * h)) - P.x g * -((U h).1 * P.x h) - -((U g).1 * P.x g) * P.x h
    rw [e2, hP.rep.mul g h]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P.x g⁻¹) (P.x g) (P.x h), x_inv_mul hP.rep, Matrix.one_mul]
    abel
  · intro v
    have hvS : v.1 ∈ S.primes := (Fld.Lev.mem_primes S).2 (S.isLevel.pPlaces_subset v.2)
    have hLi := hL ⟨v.1, hvS⟩
    simp only [SelmerLocalCondition₂, dif_pos v.2] at hLi
    obtain ⟨M, hM⟩ := hLi
    refine ⟨-(M.1 * P.j v), fun g => ?_⟩
    have hgD : ((g : F.G) : 𝔾 p) ∈ (pl (⟨v.1, hvS⟩ : LevelPrime S)).D := Subgroup.mem_subgroupOf.1 g.2
    have hv := congrArg Subtype.val (hM g hgD)
    have htt : tt P hN ho ⟨v.1, hvS⟩ ↑g = pr hN (w v ↑g * (P.x ↑g * P.j v)⁻¹) := by
      simp only [tt, dif_pos v.2]
    simp only [Pi.sub_apply, AddSubgroup.coe_sub, traceZeroAdjointRep_val, htt] at hv
    have hW : (smulHom u (pr hN (w v ↑g * (P.x ↑g * P.j v)⁻¹))).1 = u • (w v ↑g * (P.x ↑g * P.j v)⁻¹) := by
      show u • (pr hN _).1 = _
      rw [pr_val_of_trace_eq_zero hN (hw0 v g)]
    rw [hW] at hv
    have hU' : (U ↑g).1 = u • (w v ↑g * (P.x ↑g * P.j v)⁻¹) - (P.x ↑g * M.1 * P.x (↑g)⁻¹ - M.1) := by
      rw [← hv]; abel
    have hunit : IsUnit (P.x ↑g * P.j v) := by
      refine IsUnit.mul ?_ (isUnit_of_res1 (hP.j_res v))
      exact ⟨⟨P.x ↑g, P.x (↑g)⁻¹, x_mul_inv hP.rep _, x_inv_mul hP.rep _⟩, rfl⟩
    have hinv : (P.x ↑g * P.j v)⁻¹ * (P.x ↑g * P.j v) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
    have hfr := hP.frame v g
    show u • w v ↑g = -(-((U ↑g).1 * P.x ↑g) * P.j v + P.x ↑g * -(M.1 * P.j v) - -(M.1 * P.j v) * P.c v g)
    rw [hU']
    have e3 : u • (w v ↑g * (P.x ↑g * P.j v)⁻¹) * P.x ↑g * P.j v = u • w v ↑g := by
      rw [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_assoc, hinv, Matrix.mul_one]
    have e4 : P.x ↑g * M.1 * P.x (↑g)⁻¹ * P.x ↑g * P.j v = P.x ↑g * (M.1 * P.j v) := by
      rw [Matrix.mul_assoc (P.x ↑g * M.1), x_inv_mul hP.rep, Matrix.mul_one, Matrix.mul_assoc]
    have e5 : M.1 * P.x ↑g * P.j v = M.1 * P.j v * P.c v g := by
      rw [Matrix.mul_assoc, hfr, Matrix.mul_assoc]
    simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, e3, e4, e5]
    abel
  · intro v hv
    have hLi := hL ⟨v.1, hv⟩
    simp only [SelmerLocalCondition₂, dif_neg v.2] at hLi
    obtain ⟨-, δ, a, b, hrel⟩ := hLi
    obtain ⟨δη0, -, -, hspec⟩ := Classical.choose_spec (ho.tame v hv)
    set m := Classical.choose (ho.tame v hv) with hm
    have htt : ∀ g, tt P hN ho ⟨v.1, hv⟩ g = -pr hN (m g * P.x g⁻¹) := by
      intro g; simp only [tt, dif_neg v.2, hm]
    have hX : ∀ g, (((fun g => smulHom u (tt P hN ho ⟨v.1, hv⟩ g)) - U) g).1 * P.x g =
        -((U g).1 * P.x g) - u • m g + (u * (↑hN.unit⁻¹ * (m g * P.x g⁻¹).trace)) • P.x g := by
      intro g
      show (u • (tt P hN ho ⟨v.1, hv⟩ g).1 - (U g).1) * P.x g = _
      rw [htt, AddSubgroup.coe_neg, coe_pr_eq_sub_trace_smul]
      simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc, x_inv_mul hP.rep, Matrix.mul_one,
        Matrix.one_mul, smul_neg, smul_sub, smul_smul]
      abel
    have hkeq : ∀ g (c : R), -((U g).1 * P.x g) =
        ((((fun g => smulHom u (tt P hN ho ⟨v.1, hv⟩ g)) - U) g).1 * P.x g + c • P.x g) + u • m g +
          (-(u * (↑hN.unit⁻¹ * (m g * P.x g⁻¹).trace)) - c) • P.x g := by
      intro g c; rw [hX]; simp only [sub_smul, neg_smul]; abel
    obtain ⟨δ'', hsc⟩ := scalar_chart (P.x (frob v.1)) (P.x (tau v.1)) (P.η v) (hP.chart v)
      (-(u * (↑hN.unit⁻¹ * (m (tau v.1) * P.x (tau v.1)⁻¹).trace)) - a)
      (-(u * (↑hN.unit⁻¹ * (m (frob v.1) * P.x (frob v.1)⁻¹).trace)) - b)
    refine ⟨δ + u • δη0 + δ'', ?_⟩
    show u • e v + -((U (tau v.1)).1 * P.x (tau v.1)) -
      chartLin (P.x (frob v.1)) (P.η v) (δ + u • δη0 + δ'') (-((U (frob v.1)).1 * P.x (frob v.1))) = 0
    rw [hkeq (tau v.1) a, hkeq (frob v.1) b, chartLin_add, chartLin_add, chartLin_smul]
    unfold tameRel at hrel
    have hspec' : u • (e v + m (tau v.1) - chartLin (P.x (frob v.1)) (P.η v) δη0 (m (frob v.1))) = 0 := by
      simp only [Base.of] at hspec; rw [hspec, smul_zero]
    have H := congrArg₂ (fun x y : Mat n R => x + y) (congrArg₂ (fun x y : Mat n R => x + y) hrel hspec') hsc
    simp only [add_zero] at H
    rw [← H]
    simp only [smul_add, smul_sub]
    abel

end ArtinAllFieldsProofs.TraceZeroAdjointModule
