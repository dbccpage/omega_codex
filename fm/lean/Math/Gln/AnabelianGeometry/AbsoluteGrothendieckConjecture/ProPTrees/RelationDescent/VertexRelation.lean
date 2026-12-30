import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.DescentStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.RelationDescent.Main

namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelationFromLevel
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem jumpRelationFromFiniteLevel_holds : JumpRelationFromFiniteLevel p := by
  classical
  intro F _ _ _ _ _ _ k c V _ _ _ _ _ _ o t _ hT W hWn hWo k' y η hη U hrel hU R r ωs xs hR
  let sj : Fin k' → Fin k := fun j => (η (baseEdge y j)).1
  let U' : Fin k → ℤ_[p]ˣ := fun s => if h : ∃ j, sj j = s then U h.choose else 1
  have hU' : ∀ j, U' (sj j) = U j := fun j => by
    have h : ∃ j', sj j' = sj j := ⟨j, rfl⟩
    simp only [U', dif_pos h]
    exact hU _ _ h.choose_spec
  have hcount : ∀ s, (Finset.univ.filter fun j => sj j = s).card * generatorOrderMod W c s = W.index := by
    intro s
    have hq : ∀ j : {j // sj j = s}, ∃ q, η (baseEdge y j) = ⟨s, q⟩ := by
      rintro ⟨j, rfl⟩
      exact ⟨_, rfl⟩
    choose q hq using hq
    rw [← Fintype.card_subtype]
    refine procyclicCosetOrbitCount_holds F W hWo (c s) _ q (fun e => ?_) fun j j' w hw h => ?_
    · obtain ⟨⟨j, e'⟩, he⟩ := η.surjective ⟨s, e⟩
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective e'
      have h1 : (⟨j, (w : W ⧸ Cyc (y j))⟩ : procyclicCosetSpace y) = w • baseEdge y j :=
        congrArg (Sigma.mk j) (congrArg QuotientGroup.mk (mul_one w).symm)
      rw [h1, hη] at he
      have h2 : sj j = s := congrArg Sigma.fst he
      rw [hq ⟨j, h2⟩] at he
      exact ⟨⟨j, h2⟩, w, w.2, eq_of_heq (Sigma.mk.inj he).2⟩
    · have h1 : η ((⟨w, hw⟩ : W) • baseEdge y j) = η (baseEdge y j') := by
        rw [hη, hq j, hq j', ← h]
        rfl
      exact Subtype.ext (congrArg Sigma.fst (η.injective h1))
  refine ⟨fun f => cond f.2 (U' f.1) (-U' f.1), fun ω l hl => ?_⟩
  let H : V → F → ℤ_[p] := fun v a => if h : ∃ x : F, x • r ω = v then l (h.choose⁻¹ * a * h.choose) else 0
  have hmem : ∀ (x a : F), a ∈ stabilizer F (x • r ω) → x⁻¹ * a * x ∈ stabilizer F (r ω) := fun x a ha => by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, mem_stabilizer_iff.1 ha, inv_smul_smul]
  have hH : ∀ (x a : F), a ∈ stabilizer F (x • r ω) → H (x • r ω) a = l (x⁻¹ * a * x) := fun x a ha => by
    have h : ∃ x' : F, x' • r ω = x • r ω := ⟨x, rfl⟩
    simp only [H, dif_pos h]
    have hn : h.choose⁻¹ * x ∈ stabilizer F (r ω) := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, h.choose_spec]
    rw [← additive_on_subgroup_apply_conj p hl.2 hn (hmem x a ha)]
    congr 1
    group
  have hH0 : ∀ v a, (¬ ∃ x : F, x • r ω = v) → H v a = 0 := fun v a h => dif_neg h
  have hsys : IsEquivariantVertexHomSystem p W H := by
    refine ⟨fun v => ?_, fun u _ v x hx => ?_⟩
    · by_cases h : ∃ x : F, x • r ω = v
      · obtain ⟨x, rfl⟩ := h
        refine ⟨(hl.1.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
          fun a ha => hmem x a ha.1).congr fun a ha => hH x a ha.1, fun a ha b hb => ?_⟩
        rw [hH x a ha.1, hH x b hb.1, hH x _ (mul_mem ha.1 hb.1), ← hl.2 _ (hmem x a ha.1) _ (hmem x b hb.1)]
        congr 1
        group
      · exact ⟨continuousOn_const.congr fun a _ => hH0 v a h, fun a _ b _ => by simp [hH0 v _ h]⟩
    · by_cases h : ∃ x : F, x • r ω = v
      · obtain ⟨z, rfl⟩ := h
        rw [hH z x hx.1, smul_smul, hH (u * z) _ (by
          rw [mem_stabilizer_iff, mul_smul u z, mul_smul, inv_smul_smul, mul_smul,
            mem_stabilizer_iff.1 hx.1])]
        congr 1
        group
      · rw [hH0 v x h, hH0 _ _ fun ⟨z, hz⟩ => h ⟨u⁻¹ * z, by rw [mul_smul, hz, inv_smul_smul]⟩]
  let L : Fin k × Bool → ℤ_[p] := fun f => if ωs f = ω then l ((xs f)⁻¹ * c f.1 * xs f) else 0
  have hL : ∀ (f : Fin k × Bool) (z : F) (n : ℕ),
      H (z • baseEdgeEndpoint c o t f) (z * c f.1 ^ n * z⁻¹) = n * L f := by
    intro f z n
    have hf := flag_conj_mem_stabilizer p hT hR f
    rw [← hR.2.2 f, smul_smul]
    by_cases h : ωs f = ω
    · have e : (z * xs f)⁻¹ * (z * c f.1 ^ n * z⁻¹) * (z * xs f) = ((xs f)⁻¹ * c f.1 * xs f) ^ n := by
        rw [show (xs f)⁻¹ * c f.1 * xs f = (xs f)⁻¹ * c f.1 * (xs f)⁻¹⁻¹ by group, conj_pow]
        group
      rw [h] at hf
      simp only [L, if_pos h]
      rw [h, hH, e, MM.isHom_map_pow₂ p hl hf]
      have h2 := mem_stabilizer_iff.1 (pow_mem hf n)
      rw [← e, mul_smul, mul_smul, inv_smul_eq_iff] at h2
      exact h2
    · simp only [L, if_neg h, mul_zero]
      refine hH0 _ _ fun ⟨x, hx⟩ => h (hR.2.1 _ _ (x⁻¹ * (z * xs f)) ?_)
      rw [mul_smul, ← hx, inv_smul_smul]
  have hJ : ∀ e : procyclicCosetSpace c, systemJump p W c o t H e = generatorOrderMod W c e.1 * (L (e.1, true) - L (e.1, false)) := by
    rintro ⟨s, q⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    have h1 : (⟨s, (z : F ⧸ Cyc (c s))⟩ : procyclicCosetSpace c) = z • baseEdge c s :=
      congrArg (Sigma.mk s) (congrArg QuotientGroup.mk (mul_one z).symm)
    unfold systemJump
    rw [gam_rep s _ z rfl, mul_sub, ← hL (s, true) z, ← hL (s, false) z, h1, hT.2.2.2.1, hT.2.2.1]
    rfl
  have h1 := hrel H hsys
  simp only [hJ] at h1
  rw [← Finset.sum_fiberwise Finset.univ sj] at h1
  have h2 : ∀ s, ∑ j ∈ Finset.univ.filter (fun j => sj j = s), (U j : ℤ_[p]) *
      (generatorOrderMod W c (η (baseEdge y j)).1 * (L ((η (baseEdge y j)).1, true) - L ((η (baseEdge y j)).1, false))) =
      (W.index : ℤ_[p]) * ((U' s : ℤ_[p]) * (L (s, true) - L (s, false))) := by
    intro s
    rw [Finset.sum_congr rfl (g := fun _ => (U' s : ℤ_[p]) * (generatorOrderMod W c s * (L (s, true) - L (s, false))))
      fun j hj => by rw [← (Finset.mem_filter.1 hj).2, hU'], Finset.sum_const, nsmul_eq_mul, ← hcount s]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun s _ => h2 s, ← Finset.mul_sum] at h1
  have : Finite (F ⧸ W) := W.quotient_finite_of_isOpen hWo
  have h3 := (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite)
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h3
  rw [Fintype.sum_bool]
  simp only [L, Bool.cond_true, Bool.cond_false, Units.val_neg]
  split_ifs <;> ring
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelationFromLevel
