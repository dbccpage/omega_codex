import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
import Mathlib.Analysis.Normed.Module.Connected
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory
namespace R

private theorem countable_scaledLattice (n : ℤ) : {v : V | Lat n v}.Countable :=
  (Set.countable_range fun (m : Fin 2 → ℤ) => (fun k => ((n * m k : ℤ) : ℝ) : V)).mono fun v hv => by
    choose m hm using hv
    exact ⟨m, funext fun k => (hm k).symm⟩

private theorem pc {S : Set V} (h : S.Countable) : PathConnectedSpace (Sᶜ : Set V) :=
  isPathConnected_iff_pathConnectedSpace.1 (h.isPathConnected_compl_of_one_lt_rank (by simp))

private theorem fib {K : Type} [Finite K] (x : X K) (u : K) : ∃ S : Set V, S.Countable ∧
    ∃ f : C((Sᶜ : Set V), MovingPointFibre x u), (∀ v, (f v).1.1.2 u = v.1) ∧ ∃ w, f w = fb0 x u := by
  refine ⟨{v | IsAdmissibleTuple (Function.update x.1.2 u v)}ᶜ, ?_, ⟨fun v => ⟨⟨(x.1.1, Function.update x.1.2 u v.1),
    not_not.1 v.2⟩, rfl, fun i hi => Function.update_of_ne hi _ _⟩, ?_⟩, fun v => Function.update_self u v.1 x.1.2,
    ⟨x.1.2 u, not_not.2 ?_⟩, ?_⟩
  · refine ((countable_scaledLattice 1).union (Set.countable_iUnion fun i : K =>
      (((countable_scaledLattice 2).preimage (sub_left_injective (b := x.1.2 i))).union
        ((countable_scaledLattice 2).preimage (sub_right_injective (b := x.1.2 i)))).union
        ((countable_scaledLattice 2).preimage (add_left_injective (x.1.2 i))))).mono fun v hv => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_exists] at hn
    obtain ⟨h1, h2⟩ := hn
    refine hv ⟨fun i => ?_, fun i j h => ?_⟩
    · by_cases hi : i = u
      · subst hi; rwa [Function.update_self]
      · rw [Function.update_of_ne hi]; exact x.2.1 _
    · by_cases hi : i = u
      · subst hi
        rw [Function.update_self, Function.update_of_ne h.symm]
        exact ⟨(h2 j).1.1, (h2 j).2⟩
      · rw [Function.update_of_ne hi]
        by_cases hj : j = u
        · subst hj
          rw [Function.update_self]
          exact ⟨(h2 i).1.2, by rw [add_comm]; exact (h2 i).2⟩
        · rw [Function.update_of_ne hj]; exact x.2.2 _ _ h
  · exact Continuous.subtype_mk (Continuous.subtype_mk (continuous_const.prodMk
      (Continuous.update (f := fun _ => x.1.2) continuous_const u continuous_subtype_val)) _) _
  · show IsAdmissibleTuple (Function.update x.1.2 u (x.1.2 u))
    rw [Function.update_eq_self]; exact x.2
  · exact Subtype.ext (Subtype.ext (Prod.ext rfl (Function.update_eq_self _ _)))

private theorem eps {S : Set V} (hS : S.Countable) (v : V) {p : ℝ → Prop} (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε) :
    ∃ ε, p ε ∧ ∀ θ, v + rot θ (dg ε) ∈ Sᶜ := by
  obtain ⟨d, hd, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hp
  obtain ⟨ε, h1, h2⟩ := ((hS.image fun w => √(((w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2) / 2)).dense_compl ℝ).exists_mem_open
    isOpen_Ioo (Set.nonempty_Ioo.2 hd)
  refine ⟨ε, h h2, fun θ hm => h1 ⟨_, hm, ?_⟩⟩
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos h2.1]
  simp [rot, dg]
  linear_combination (-ε ^ 2) * Real.sin_sq_add_cos_sq θ

private theorem isClusterTwist_preimage_forget {I J : Type} (j : J ↪ I) {A : Set I} {a : M I} {g : G (M I)} (h : IsClusterTwist A a g) :
    IsClusterTwist (j ⁻¹' A) (fg j a) (profinitePathMap (fg j) g) := by
  obtain ⟨b, γ, ⟨z, r, h1, h2, h3⟩, t, ht, rfl⟩ := h
  refine ⟨forgetConfiguration j b, γ.map (forgetConfiguration j).continuous, ⟨z, r, fun i hi => h1 _ hi, fun i hi => h2 _ hi,
    fun s => ⟨fun i hi => (h3 s).1 _ hi, fun i hi => (h3 s).2 _ hi⟩⟩, profinitePathMap (fg j) t, P.map (fg j) ht, ?_⟩
  rw [map_mul, map_mul, map_inv, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
  rfl

private theorem isT_conj₂ {I : Type} {A : Set I} {a a' : M I} {g p : G (M I)} (h : IsClusterTwist A a g) (hp : p ∈ P a a') :
    IsClusterTwist A a' (p * g * p⁻¹) := by
  obtain ⟨b, γ, H, t, ht, rfl⟩ := h
  exact ⟨b, γ, H, p * t, P.mul hp ht, by group⟩

private theorem loop (mer : MeridianAtTwoTorsion) (e : El) {K J : Type} [Finite K] [Finite J] (x : X K) (u : K) (b : C(MovingPointFibre x u, X J))
    (c : J → V) (ρ : J → ℝ) (hb : ∀ y, (b y).1.1 = I ∧ ∀ j, (b y).1.2 j = c j + ρ j • y.1.1.2 u) (i : J) (k : Fin 3) (v : V)
    (hρ : ρ i ≠ 0) (hv : c i + ρ i • v = ep k) (ho : IsAdmissibleTuple fun j : {j // j ≠ i} => c j + ρ j • v) :
    ∃ r ∈ ProfiniteFundamentalGroup (fb0 x u), ∃ T, IsClusterTwist {.inr i, .inl k} (e.Wm J (b (fb0 x u))) T ∧ profinitePathMap ((e.Wm J).comp b) r = T ^ 2 := by
  obtain ⟨S, hS, f, hf, w, hw⟩ := fib x u
  have := pc hS
  obtain ⟨ε, h1, h2⟩ := eps hS v (mer e J (fun j => c j + ρ j • v) ρ i k
    (fun n => ⟨0, by simp [hv]⟩) hρ ho)
  let γ : C(unitInterval, (Sᶜ : Set V)) := ⟨fun s => ⟨_, h2 (2 * Real.pi * s)⟩,
    Continuous.subtype_mk (by unfold rot; fun_prop) _⟩
  have h01 : γ 1 = γ 0 := Subtype.ext (by simp [γ, rot])
  obtain ⟨T, hT, hT2⟩ := h1 (b.comp (f.comp γ)) fun s => ⟨(hb _).1, fun j => by
    refine ((hb (f (γ s))).2 j).trans ?_
    rw [hf]
    show c j + ρ j • (v + _) = _
    rw [smul_add, add_assoc]⟩
  obtain ⟨p⟩ := PathConnectedSpace.joined (γ 0) w
  have hp : profinitePathMap f (cls p) ∈ P (f (γ 0)) (fb0 x u) := hw ▸ P.map f (cls_mem p)
  have hc : curveClass₂ (f.comp γ) ∈ P (f (γ 0)) (f (γ 0)) := by
    have : curveClass₂ (f.comp γ) ∈ P (f (γ 0)) (f (γ 1)) := cls_mem _
    rwa [h01] at this
  refine ⟨_, mem_Pi.2 (P.mul (P.mul hp hc) (P.inv hp)), _, isT_conj₂ hT (P.map ((e.Wm J).comp b) hp), ?_⟩
  have : profinitePathMap ((e.Wm J).comp b) (curveClass₂ (f.comp γ)) = T ^ 2 := by
    rw [← hT2, El.w, curveClass₂, curveClass₂, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]; rfl
  rw [map_mul, map_mul, map_inv, this, conj_pow]

theorem affineFamilyLabelCondition_of_meridianAtTwoTorsion (l : BaseFacts) (h0 : E0) (mer : MeridianAtTwoTorsion) : AffineFamilyLabelCondition := by
  intro e K J _ _ x u b c ρ rk _ hb hrk H y hy h1 hc
  let R : Fin 3 ⊕ J → ℕ := Sum.elim Fin.val fun j => rk j + 3
  refine l.zl (Fin 3 ⊕ J) (Fin 3) .inl R _ ((fun r => e.w (profinitePathMap b r)) '' ProfiniteFundamentalGroup (fb0 x u)) ?_ ?_ ?_ ?_ y hy h1 ?_
  · rintro _ ⟨r, hr, rfl⟩
    exact mem_Pi.2 (P.map _ (P.map b (mem_Pi.1 hr)))
  · rintro (a | a) (a' | a') h <;> simp only [R, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (Fin.ext h)
    · omega
    · omega
    · exact congrArg _ (hrk (by omega))
  · rintro k (a | a) h
    · exact (h ⟨a, rfl⟩).elim
    · show k.val < rk a + 3
      omega
  · rintro (a | i) h
    · exact (h ⟨a, rfl⟩).elim
    have hl : ∀ k : Fin 3, R (.inl k) ≤ R (.inr i) := fun k => by
      show k.val ≤ rk i + 3
      omega
    refine ⟨fun n => ⟨.inl n.succ, hl _⟩, by simp, fun n => ⟨by simp, ?_⟩⟩
    obtain ⟨v, hv, ho⟩ := (H i).2 n.succ (Fin.succ_ne_zero n)
    let sub : {j // rk j ≤ rk i} ↪ J := .subtype _
    obtain ⟨s, hs, hs2⟩ := (h0 e J (b (fb0 x u)) (b (fb0 x u))).2.2 _ sub
    have hlt : ∀ j : {j : {j // rk j ≤ rk i} // j ≠ ⟨i, le_rfl⟩}, rk j.1.1 < rk i := fun j =>
      lt_of_le_of_ne j.1.2 fun h => j.2 (Subtype.ext (hrk h))
    obtain ⟨r, hr, T, hT, hT2⟩ := loop mer e x u (s.comp b) (fun j => c j) (fun j => ρ j)
      (fun y => ⟨(hs _).1.trans (hb y).1, fun j => (congrFun (hs _).2 j).trans ((hb y).2 _)⟩) ⟨i, le_rfl⟩ n.succ v (H i).1 hv
      ⟨fun j => ho.1 ⟨_, hlt j⟩, fun j j' h => ho.2 ⟨_, hlt j⟩ ⟨_, hlt j'⟩ fun h' =>
        h (Subtype.ext (Subtype.ext (Subtype.mk.inj h')))⟩
    have ex : ∀ z : {z // R z ≤ R (.inr i)}, ∃ w, sb sub w = z.1 := by
      rintro ⟨a | a, h⟩
      · exact ⟨.inl a, rfl⟩
      · exact ⟨.inr ⟨a, Nat.le_of_add_le_add_right h⟩, rfl⟩
    choose j0 hj using ex
    let j : {z // R z ≤ R (.inr i)} ↪ _ := ⟨j0, fun a a' h => Subtype.ext (by rw [← hj, h, hj])⟩
    have hjj : (Function.Embedding.subtype fun z => R z ≤ R (.inr i)) = j.trans (sb sub) :=
      Function.Embedding.ext fun z => (hj z).symm
    refine ⟨_, ⟨r, hr, rfl⟩, profinitePathMap (fg j) T, 2, two_pos, ?_, ?_⟩
    · have := isClusterTwist_preimage_forget j hT
      have e1 : fg (j.trans (sb sub)) (e.Wm J (b (fb0 x u))) = fg j (e.Wm _ ((s.comp b) (fb0 x u))) := by
        rw [fg_trans]
        exact congrArg (fg j) (DFunLike.congr_fun hs2 (b (fb0 x u)))
      rw [hjj, e1]
      convert this using 1
      ext z
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
        ← (sb sub).apply_eq_iff_eq]
      rw [show sb sub (j z) = z.1 from hj z]
      rfl
    · rw [← map_pow, ← hT2, hjj, fg_trans, profinitePathMap_comp, ← ContinuousMap.comp_assoc, ← hs2, profinitePathMap_comp, profinitePathMap_comp]
      rfl
  · rintro _ ⟨r, hr, rfl⟩
    exact hc r hr
end R
end PadicSections.GrothendieckTeichmullerTheory
