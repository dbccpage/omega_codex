import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.MarkingGenus
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.WeightOneMultiplicity.Heis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ProPGenerators

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂ in
theorem as_free {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g m : ℕ}
    {α β : Fin g → F} {x : Fin (m + 1) → F} (hM : Pre p α β x) :
    FreeSys p ⊤ (g + g + m) (fun i => iso0_gen α β x (iso0_eq g m i)) := by
  classical
  obtain ⟨hrel, huniv⟩ := hM
  intro P _ _ hP v
  set e := iso0_eq g m with he
  set a : Fin g → P := fun j => v (e.symm (.inl (.inl j))) with ha
  set b : Fin g → P := fun j => v (e.symm (.inl (.inr j))) with hb
  set ξ' : Fin m → P := fun c => v (e.symm (.inr c)) with hξ'
  set C : P := (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod with hC
  set z : P := C⁻¹ * ((List.ofFn ξ').prod)⁻¹ with hz
  set ξ : Fin (m + 1) → P := Fin.cons (α := fun _ => P) z ξ' with hξ
  have hξc : ∀ c : Fin m, ξ c.succ = ξ' c := fun c => by rw [hξ, Fin.cons_succ]
  have hξ0 : ξ 0 = z := by rw [hξ, Fin.cons_zero]
  have hr : rel a b ξ = 1 := by
    rw [rel, List.ofFn_succ, List.prod_cons, hξ0, ← hC]
    simp only [hξc]
    rw [hz]
    group
  obtain ⟨t, ⟨ht0, hta, htb, htx⟩, htu⟩ := huniv P hP a b ξ hr
  refine ⟨t.comp (Subgroup.subtype ⊤), ⟨ht0.comp_continuous continuous_subtype_val, ?_⟩, ?_⟩
  · intro i
    show t (iso0_gen α β x (e i) : F) = v i
    rcases hi : e i with (j | j) | c
    · show t (α j) = v i
      rw [hta, ha]
      simp only [← hi, Equiv.symm_apply_apply]
    · show t (β j) = v i
      rw [htb, hb]
      simp only [← hi, Equiv.symm_apply_apply]
    · show t (x c.succ) = v i
      rw [htx, hξc, hξ']
      simp only [← hi, Equiv.symm_apply_apply]
  · rintro t1 ⟨h10, h1v⟩
    let t2 : F →* P := t1.comp (Subgroup.topEquiv (G := F)).symm.toMonoidHom
    have ht2 : ∀ y : F, t2 y = t1 ⟨y, Subgroup.mem_top _⟩ := fun y => rfl
    have h2a : ∀ j, t2 (α j) = a j := by
      intro j
      have := h1v (e.symm (.inl (.inl j)))
      simp only [Equiv.apply_symm_apply] at this
      exact this
    have h2b : ∀ j, t2 (β j) = b j := by
      intro j
      have := h1v (e.symm (.inl (.inr j)))
      simp only [Equiv.apply_symm_apply] at this
      exact this
    have h2c : ∀ c : Fin m, t2 (x c.succ) = ξ' c := by
      intro c
      have := h1v (e.symm (.inr c))
      simp only [Equiv.apply_symm_apply] at this
      exact this
    have h20 : t2 (x 0) = z := by
      have h3 := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.map_rel₂ t2 α β x
      rw [hrel, map_one, rel, List.ofFn_succ, List.prod_cons] at h3
      simp only [h2a, h2b, h2c] at h3
      rw [← hC] at h3
      rw [hz]
      have h4 : t2 (x 0) * (List.ofFn ξ').prod = C⁻¹ := eq_inv_of_mul_eq_one_right h3.symm
      rw [← h4]
      group
    have h2lc : IsLocallyConstant t2 :=
      h10.comp_continuous (continuous_id.subtype_mk _)
    have e2 := htu t2 ⟨h2lc, h2a, h2b, fun c => by
      refine Fin.cases ?_ (fun c => ?_) c
      · rw [h20, hξ0]
      · rw [h2c, hξc]⟩
    ext y
    exact DFunLike.congr_fun e2 (y : F)

theorem as_lc_of_ker {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group P] (f : G →* P)
    (K : Subgroup G) (hK : IsOpen (K : Set G)) (hf : ∀ k ∈ K, f k = 1) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun w => x⁻¹ * w) ⁻¹' (K : Set G), hK.preimage (continuous_const.mul continuous_id), ?_,
    fun w hw => ?_⟩
  · show x⁻¹ * x ∈ K
    rw [inv_mul_cancel]
    exact K.one_mem
  · have := hf _ hw
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm

theorem as_zmodp : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by
  rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod p)), Nat.card_zmod, pow_one])

theorem as_fg (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (hP : ProP p F) (hF : IsFreeProP p (⊤ : Subgroup F)) :
    ∃ S : Finset F, (Subgroup.closure (S : Set F)).topologicalClosure = ⊤ := by
  classical
  obtain ⟨h, a, ha⟩ := hF
  refine ⟨Finset.univ.image fun i => (a i : F), ?_⟩
  set H := (Subgroup.closure ((Finset.univ.image fun i => (a i : F) : Finset F) : Set F)).topologicalClosure
    with hH
  have haH : ∀ i, (a i : F) ∈ H := fun i =>
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  by_contra hne
  obtain ⟨z, hz⟩ : ∃ z, z ∉ H := by
    by_contra hc
    push_neg at hc
    exact hne (eq_top_iff.2 fun z _ => hc z)
  have hU : IsOpen {w : F | z * w ∉ H} :=
    (Subgroup.isClosed_topologicalClosure _).isOpen_compl.preimage (continuous_const.mul continuous_id)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU (by simpa using hz)
  let K : Subgroup F := N.toSubgroup
  have hKo : IsOpen (K : Set F) := N.isOpen'
  have hKn : K.Normal := N.isNormal'
  obtain ⟨k, hk⟩ := hP K hKo hKn
  have hidx : K.index ≠ 0 := by rw [hk]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : K.FiniteIndex := ⟨hidx⟩
  have hQ : IsPGroup p (F ⧸ K) := IsPGroup.of_card (n := k) (by rw [← hk]; rfl)
  let M : Subgroup (F ⧸ K) := H.map (QuotientGroup.mk' K)
  have hM : M ≠ ⊤ := by
    intro hMt
    have hzM : QuotientGroup.mk' K z ∈ M := hMt ▸ Subgroup.mem_top _
    obtain ⟨y, hy, hyz⟩ := hzM
    have h1 : y⁻¹ * z ∈ K := QuotientGroup.eq.1 hyz
    have h2 : z⁻¹ * y ∈ K := by simpa using K.inv_mem h1
    have h3 := hN h2
    simp only [Set.mem_setOf_eq, mul_inv_cancel_left] at h3
    exact h3 hy
  obtain ⟨χ, hχ1, hχ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ge_char p (F ⧸ K) hQ M hM
  let t1 : (⊤ : Subgroup F) →* Multiplicative (ZMod p) :=
    (χ.comp (QuotientGroup.mk' K)).comp (⊤ : Subgroup F).subtype
  have lc0 : IsLocallyConstant (χ.comp (QuotientGroup.mk' K)) :=
    as_lc_of_ker _ K hKo fun w hw => by
      show χ (QuotientGroup.mk' K w) = 1
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff w).2 hw, map_one]
  have e : t1 = 1 := (ha _ as_zmodp (fun _ => 1)).unique
    ⟨lc0.comp_continuous continuous_subtype_val, fun i => hχ _ ⟨_, haH i, rfl⟩⟩
    ⟨IsLocallyConstant.const 1, fun _ => rfl⟩
  apply hχ1
  ext q
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun e ⟨q, Subgroup.mem_top q⟩)



theorem as_rank_eq {F : Type} [Group F] [TopologicalSpace F] {m m' : ℕ} {e : Fin m → (⊤ : Subgroup F)}
    {e' : Fin m' → (⊤ : Subgroup F)} (h : FreeSys p ⊤ m e) (h' : FreeSys p ⊤ m' e') : m = m' := by
  have key : ∀ {m : ℕ} {e : Fin m → (⊤ : Subgroup F)}, FreeSys p ⊤ m e →
      Nat.card {t : (⊤ : Subgroup F) →* Multiplicative (ZMod p) // IsLocallyConstant t} = p ^ m := by
    intro m e h
    have hb : Function.Bijective (fun (t : {t : (⊤ : Subgroup F) →* Multiplicative (ZMod p) // IsLocallyConstant t})
        (i : Fin m) => t.1 (e i)) := by
      constructor
      · intro t t' htt
        exact Subtype.ext ((h _ as_zmodp (fun i => t'.1 (e i))).unique ⟨t.2, fun i => congrFun htt i⟩
          ⟨t'.2, fun _ => rfl⟩)
      · intro v
        obtain ⟨t, h1, h2⟩ := (h _ as_zmodp v).exists
        exact ⟨⟨t, h1⟩, funext h2⟩
    rw [Nat.card_eq_of_bijective _ hb, Nat.card_fun, ← Nat.card_congr (Multiplicative.ofAdd (α := ZMod p)),
      Nat.card_zmod]
    simp
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le ((key h).symm.trans (key h'))

theorem as_rank (hB : as_B p) (hC : CoreStatement₂ p) : RankFormula p := by
  classical
  intro hp M _ _ _ _ _ Ω _ _ _ F _ _ _ _ _ _ π S m e hπ hS he
  obtain ⟨ε, hε⟩ := (hB.grp (Qb p) M Ω S).1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, S.card = n + 1 := ⟨S.card - 1, by have := Finset.card_pos.2 hS; omega⟩
  let b : Fin (n + 1) → Place (Qb p) M := fun j => ((S.equivFinOfCardEq hn).symm j : Place (Qb p) M)
  choose γ hγ using fun j : Fin (n + 1) => as_nu (Ω := Ω) hB.grp hB.pow hε (b j)
  have hc : IsCuspGeneratorFamily p ε S π b (fun c => π (γ c)) := by
    refine ⟨fun c c' h => (S.equivFinOfCardEq hn).symm.injective (Subtype.ext h), fun V => ⟨fun hV => ?_, ?_⟩,
      fun c => ⟨γ c, hγ c, IsConj.refl _⟩⟩
    · exact ⟨S.equivFinOfCardEq hn ⟨V, hV⟩, by simp [b]⟩
    · rintro ⟨c, rfl⟩
      exact ((S.equivFinOfCardEq hn).symm c).2
  obtain ⟨-, α, β, x', -, h, -⟩ := curveGroupMarkedType_of_coreStatement hB hC hp M Ω F π S ε (n + 1) b _ hπ hε hc
  have := as_rank_eq he (as_free h)
  omega

end
end AbsoluteGrothendieck.CurveSurfaceGroup
