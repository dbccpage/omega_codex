import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
open Classical Matrix
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem isDivisibleVector_vecMul {L : ℕ} {t : Fin 2 → ProfiniteIntegerRing₂} (g : M2) (h : IsDivisibleVector L t) : IsDivisibleVector L (t ᵥ* g) := fun k =>
  show (L : ProfiniteIntegerRing₂) ∣ ∑ i, t i * g i k from Finset.dvd_sum fun i _ => (h i).mul_right (g i k)

private theorem isDivisibleVector_vecMul_iff {L : ℕ} {t : Fin 2 → ProfiniteIntegerRing₂} {g : M2} (hg : IsUnit g) :
    IsDivisibleVector L (t ᵥ* g) ↔ IsDivisibleVector L t := by
  refine ⟨fun h => ?_, isDivisibleVector_vecMul g⟩
  obtain ⟨g', e⟩ := hg.exists_right_inv
  have := isDivisibleVector_vecMul g' h
  rwa [vecMul_vecMul, e, vecMul_one] at this

private theorem row_eq {g : M2} {A A' : M3} (h : aff g 0 * A' = A * aff g 0) :
    (fun k => A' (.inr ()) (.inl k)) = (fun k => A (.inr ()) (.inl k)) ᵥ* g := by
  funext k
  have := congrFun (congrFun h (.inr ())) (.inl k)
  simpa [aff, Matrix.mul_apply, Fintype.sum_sum_type, vecMul, dotProduct] using this

section
variable {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P]
private theorem cl_le {S : Set P} {H : Subgroup P} (hc : IsClosed (H : Set P)) (h : S ⊆ H) :
    cl S ≤ H := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 h) hc
private theorem cl_mem {S : Set P} {y : P} (h : y ∈ S) : y ∈ cl S :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure h)
private theorem cl_closed (S : Set P) : IsClosed (cl S : Set P) :=
  Subgroup.isClosed_topologicalClosure _
private theorem cl_one {H : Subgroup P} (hc : IsClosed (H : Set P)) {a b : P}
    (e : cl {a} = cl {b}) (h : b ∈ H) : a ∈ H :=
  cl_le hc (Set.singleton_subset_iff.2 h) (e ▸ cl_mem rfl)
end

private def be (B : Fam) {J : Type} (c : G (M J)) : G (M J) →* G (M J) :=
  MonoidHom.mk' (tr B c c) fun a b => by simp only [tr, map_mul]; group

private theorem continuous_be₄ (B : Fam) {J : Type} (c : G (M J)) : Continuous (be B c) :=
  (continuous_const.mul (B J).continuous).mul continuous_const

private theorem cl_fa_map_be_eq (hQN6 : TwistNameFact6) (hQN2 : TwistNamesExistUnique) (hB0 : B0) {m B} (f : FixedUniformizationData m B) {K : Type}
    [Finite K] (L : ℕ) (x : X K) (u : K) {c} (h : f.E x c) :
    (cl (f.FalseMeridians L x u)).map (be B c) = cl (f.FalseMeridians L x u) := by
  have b := (hB0 m B f.sys _ _ c h.2.1).2.2
  have hg := f.hg.1
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    refine cl_le ((cl_closed _).preimage (continuous_be₄ B c)) ?_
    rintro y (⟨w, z, q, hz, hq, rfl⟩ | ⟨j, s, t, hz, ht⟩)
    · obtain ⟨y', h1, h2⟩ := (b _ _ hz.2.1).1
      obtain ⟨q', h3, -⟩ := (hQN2 f.toEl K x u y').1 w hz.1 h1
      have e := (hQN6 m B f K x u c z y' h h2).1 w q q' hz h3
      have : be B c (z * z) = lp y' m * lp y' m := by rw [map_mul]; exact congrArg₂ _ h2 h2
      show be B c (z * z) ∈ cl _
      rw [this]
      exact cl_one (cl_closed _) (b _ _ h1).2.2.2
        (cl_mem (Or.inl ⟨w, y', q', h3, by rwa [e, isDivisibleVector_vecMul_iff hg], rfl⟩))
    · obtain ⟨y', h1, h2⟩ := (b _ _ hz.2.1).1
      have e := (hQN6 m B f K x u c y y' h h2).2 j s t hz h1
      show tr B c c y ∈ cl _
      rw [h2]
      exact cl_one (cl_closed _) (b _ _ h1).2.2.1
        (cl_mem (Or.inr ⟨j, s, _, e, by rwa [isDivisibleVector_vecMul_iff hg]⟩))
  · have hc : IsClosed ((cl (f.FalseMeridians L x u)).map (be B c) : Set (G (MM K))) :=
      ((cl_closed _).isCompact.image (continuous_be₄ B c)).isClosed
    refine cl_le hc ?_
    rintro y (⟨w, z, q, hz, hq, rfl⟩ | ⟨j, s, t, hz, ht⟩)
    · obtain ⟨y', h1, h2⟩ := (b _ _ hz.2.1).2.1
      obtain ⟨q', h3, -⟩ := (hQN2 f.toEl K x u y').1 w hz.1 h1
      have e := (hQN6 m B f K x u c y' z h h2).1 w q' q h3 hz
      refine cl_one hc (b _ _ hz.2.1).2.2.2.symm ⟨y' * y',
        cl_mem (Or.inl ⟨w, y', q', h3, by rwa [e, isDivisibleVector_vecMul_iff hg] at hq, rfl⟩), ?_⟩
      rw [map_mul]; exact congrArg₂ _ h2 h2
    · obtain ⟨y', h1, h2⟩ := (b _ _ hz.2.1).2.1
      obtain ⟨s', t', h3⟩ := ((hQN2 f.toEl K x u y').2 j).1 hz.1 h1
      have e := (hQN6 m B f K x u c y' y h h2).2 j s' t' h3 hz.2.1
      have e' := ((((hQN2 f.toEl K x u y).2 j).2 s t hz).1 _ _ e).2
      exact cl_one hc (b _ _ hz.2.1).2.2.1.symm ⟨y',
        cl_mem (Or.inr ⟨j, s', t', h3, by rwa [e', isDivisibleVector_vecMul_iff hg] at ht⟩), h2⟩

private theorem crit (l : BaseFacts) (hQN5 : TwistNameFact5) (hRL1 : DivisionIsGraph) (hQL2 : DivisionFact2) (hQL0 : DivisionClosedGroup) (e : El)
    {K : Type} [Finite K] {L : ℕ} {x x' : X K} (u : K) (hs : Sc L x x') (y : G (MM K)) :
    (y, 1) ∈ e.DivisionRelation L x x' ↔ y ∈ Prod.fst '' e.DivisionRelation L x x' ∧ ∀ v, IsPointPushingLoop (e.Wm K x) (.inr u) v →
      v ∈ Prod.fst '' e.DivisionRelation L x x' → y * v * y⁻¹ * v⁻¹ ∈ cl (e.FalseMeridians L x u) := by
  obtain ⟨-, ⟨Γ, hΓ⟩, h0⟩ := hQL0 e K L x x' hs
  have cm : ∀ a b a' b', (a, b) ∈ e.DivisionRelation L x x' → (a', b') ∈ e.DivisionRelation L x x' →
      (a * a' * a⁻¹ * a'⁻¹, b * b' * b⁻¹ * b'⁻¹) ∈ e.DivisionRelation L x x' := by
    intro a b a' b' h h'
    rw [hΓ] at h h' ⊢
    exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem h h') (Γ.inv_mem h)) (Γ.inv_mem h')
  constructor
  · refine fun h => ⟨⟨_, h, rfl⟩, ?_⟩
    rintro _ hv ⟨⟨v, b⟩, hb, rfl⟩
    have := cm _ _ _ _ h hb
    refine (hQN5 e K L x x' u _ hs).1 ⟨⟨(h0 _ this).1, ?_⟩, by simpa using this⟩
    simp only [map_mul, map_inv, hv.2]; simp
  · rintro ⟨⟨⟨y, b⟩, hb, rfl⟩, h⟩
    have : b = 1 := by
      refine l.p3.as _ (e.Wm K x') (.inr u) _
        ⟨le_rfl, ⟨⊤, (inferInstance : (⊤ : Subgroup _).Normal)⟩, inf_le_left⟩ b (h0 _ hb).2.1 ?_
      intro s hs'
      obtain ⟨a, ha, ha'⟩ := hQL2 e K L x x' u hs s ⟨hs'.1, hs'.2⟩
      have h1 := ((hQN5 e K L x x' u _ hs).2 (h a ha ⟨_, ha', rfl⟩)).2
      have h2 := (hRL1 e K L x x' hs.1 hs.2.1 hs.2.2).1 _ _ _ (cm _ _ _ _ hb ha') h1
      exact commutatorElement_eq_one_iff_commute.1 h2
    rwa [this] at hb

private theorem emp {K : Type} [IsEmpty K] (y : G (MM K)) (h : profinitePathMap (fg .inl) y = 1) : y = 1 := by
  have e : (fg (Equiv.sumEmpty (Fin 3) K).toEmbedding).comp (fg .inl) = ContinuousMap.id (MM K) := by
    ext a
    induction a using Quotient.inductionOn with
    | h a =>
      refine congrArg (Quotient.mk _) (Subtype.ext (funext ?_))
      rintro (i | i)
      · rfl
      · exact isEmptyElim i
  have := profinitePathMap_comp (fg (Equiv.sumEmpty (Fin 3) K).toEmbedding) (fg .inl) y
  rw [e, gmap_id_apply, h, map_one] at this
  exact this

theorem ql3_of_qn5_qn6_qn2_b0_rl1_ql2_ql0 (l : BaseFacts) (hQN5 : TwistNameFact5) (hQN6 : TwistNameFact6) (hQN2 : TwistNamesExistUnique) (hB0 : B0) (hRL1 : DivisionIsGraph)
    (hQL2 : DivisionFact2) (hQL0 : DivisionClosedGroup) : DivisionFact3 := by
  intro m B f K _ L x x' c hs h
  obtain ⟨bij, ker, -⟩ := hB0 m B f.sys _ _ c h.2.1
  have one : ∀ y ∈ ProfiniteFundamentalGroup (f.Wm K x),
      (tr B c c y ∈ Prod.fst '' f.DivisionRelation L x x' ↔ y ∈ Prod.fst '' f.DivisionRelation L x x') := by
    intro y hy
    rw [(hRL1 f.toEl K L x x' hs.1 hs.2.1 hs.2.2).2.1]
    refine and_congr (iff_of_true (bij.1 hy) hy) (forall_congr' fun i => ?_)
    have := isDivisibleVector_vecMul_iff (L := L) (t := fun k => f.om x i y (.inr ()) (.inl k)) f.hg.1
    rw [← row_eq (h.2.2.2 i y hy)] at this
    exact this
  refine fun y hy => ⟨one y hy, ?_⟩
  rcases isEmpty_or_nonempty K with hK | ⟨⟨u⟩⟩
  · obtain ⟨-, ⟨Γ, hΓ⟩, h0⟩ := hQL0 f.toEl K L x x' hs
    have : ∀ z, (z, 1) ∈ f.DivisionRelation L x x' ↔ profinitePathMap (fg .inl) z = 1 := fun z =>
      ⟨fun k => (h0 _ k).2.2.1.trans (map_one _), fun k => by rw [emp z k, hΓ]; exact Γ.one_mem⟩
    rw [this, this, ker _ _ y hy]
  · have fm := cl_fa_map_be_eq hQN6 hQN2 hB0 f L x u h
    have hN : ∀ z ∈ ProfiniteFundamentalGroup (f.Wm K x), be B c z ∈ cl (f.FalseMeridians L x u) ↔ z ∈ cl (f.FalseMeridians L x u) := by
      refine fun z hz => ⟨fun k => ?_, fun k => fm.le ⟨z, k, rfl⟩⟩
      obtain ⟨n, hn, e⟩ := fm.ge k
      rwa [← bij.2.1 ((hQN5 f.toEl K L x x' u n hs).2 hn).1.1 hz e]
    have hC : ∀ v ∈ ProfiniteFundamentalGroup (f.Wm K x), tr B c c y * tr B c c v * (tr B c c y)⁻¹ * (tr B c c v)⁻¹ ∈
        cl (f.FalseMeridians L x u) ↔ y * v * y⁻¹ * v⁻¹ ∈ cl (f.FalseMeridians L x u) := by
      intro v hv
      rw [← hN _ (mul_mem (mul_mem (mul_mem hy hv) (inv_mem hy)) (inv_mem hv))]
      simp only [map_mul, map_inv]
      rfl
    rw [crit l hQN5 hRL1 hQL2 hQL0 _ u hs, crit l hQN5 hRL1 hQL2 hQL0 _ u hs]
    refine and_congr (one y hy) ⟨fun k v hv hw => ?_, fun k v hv hw => ?_⟩
    · exact (hC v hv.1).1 (k _ ⟨bij.1 hv.1, (ker _ _ v hv.1).2 hv.2⟩ ((one v hv.1).2 hw))
    · obtain ⟨v, hv', rfl⟩ := bij.2.2 hv.1
      exact (hC v hv').2 (k _ ⟨hv', (ker _ _ v hv').1 hv.2⟩ ((one v hv').1 hw))

end PadicSections.GrothendieckTeichmullerTheory.R
