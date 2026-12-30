import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
structure as_B : Prop where
  grp : CurveGroupExists p
  pow : Pow_Cut p
  vals : CuspCharacterValues p
  free : FreenessStatement p
  cup : CupProductNondegenerate p
  mark : MarkingTheorem p
  cap : Cap_Cut p
  vz : CuspValuesPadicIntStatement p
  lay : Lay_Cut
  sec : Sec_Cut p
  rho : Rho_Cut p
  mk' : Mk_Cut p
  inn : Inn_Cut
  quo : p ≠ 2 → Quo_Cut p
  w01 : WeightsZeroOrOne p

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem as_card {ε : ℕ → k} {S : Finset (Place k M)} {π : (Ω ≃ₐ[M] Ω) →* F} {n : ℕ} {b : Fin n → Place k M}
    {x : Fin n → F} (h : IsCuspGeneratorFamily p ε S π b x) : S.card = n := by
  classical
  have : S = Finset.univ.image b := by
    ext V
    simp [h.2.1 V]
  rw [this, Finset.card_image_of_injective _ h.1]
  simp

theorem cusps_of_isConj {ε : ℕ → k} {S : Finset (Place k M)} {π : (Ω ≃ₐ[M] Ω) →* F} {n : ℕ} {b : Fin n → Place k M}
    {x x' : Fin n → F} (h : IsCuspGeneratorFamily p ε S π b x) (hx : ∀ c : Fin n, IsConj (x c) (x' c)) : IsCuspGeneratorFamily p ε S π b x' := by
  refine ⟨h.1, h.2.1, fun c => ?_⟩
  obtain ⟨γ, h1, h2⟩ := h.2.2 c
  exact ⟨γ, h1, h2.trans (hx c)⟩

theorem as_nu (hG : CurveGroupExists p) (hP : Pow_Cut p) {ε : ℕ → k} (hε : Eps p ε) (V : Place k M) :
    ∃ γ : Ω ≃ₐ[M] Ω, IsCanonicalGeneratorAt₂ p ε V γ := by
  obtain ⟨-, ⟨F, _, _, _, _, _, _, π, hπ⟩, h3⟩ := hG k M Ω ∅
  obtain ⟨O, hO⟩ := (hP k M Ω ε V hε).1
  obtain ⟨γ, hγ⟩ := (h3 F π hπ).2 ε hε V O hO
  exact ⟨γ, O, hγ⟩

theorem as_mark (hG : CurveGroupExists p) (hV : CuspCharacterValues p) (hF : FreenessStatement p) (hC : CupProductNondegenerate p) (hM : MarkingTheorem p)
    {ε : ℕ → k} {S : Finset (Place k M)} {π : (Ω ≃ₐ[M] Ω) →* F} {n : ℕ} {b : Fin n → Place k M}
    {x : Fin n → F} (hπ : Grp p S π) (hε : Eps p ε) (h : IsCuspGeneratorFamily p ε S π b x) (hn : 1 ≤ n) :
    ∃ (m : ℕ) (e : Fin m → (⊤ : Subgroup F)) (g : ℕ) (α β : Fin g → F) (x' : Fin n → F), FreeSys p ⊤ m e ∧
      2 * g + n = m + 1 ∧ g ≤ gen k M ∧ (∀ c : Fin n, IsConj (x c) (x' c)) ∧ Pre p α β x' := by
  have hc := as_card h
  obtain ⟨m, e, he, hm⟩ := hF k M Ω F π S hπ (Finset.card_pos.1 (by omega))
  obtain ⟨h1, h2⟩ := hV k M Ω F π S ε n b x hπ hε h
  obtain ⟨g, α, β, x', h3, h4, h5⟩ := hM F m n e x ((hG k M Ω S).2.2 F π hπ).1 he hn h1
    (fun c0 => hC F n x c0 h2)
  exact ⟨m, e, g, α, β, x', he, h3, by omega, h4, h5⟩

theorem curveGroupTypeLe_of_markingTheorem (hG : CurveGroupExists p) (hV : CuspCharacterValues p) (hF : FreenessStatement p) (hC : CupProductNondegenerate p) (hM : MarkingTheorem p) :
    CurveGroupTypeLe p := by
  intro k _ _ _ M _ _ _ _ _ Ω _ _ _ F _ _ _ _ _ _ π S ε n b x hπ hε h hn
  obtain ⟨m, e, g, α, β, x', -, -, h3, h4, h5⟩ := as_mark hG hV hF hC hM hπ hε h hn
  exact ⟨g, α, β, x', h3, h4, h5⟩

theorem as_rel_map {G G' : Type} [Group G] [Group G'] (t : G →* G') {g n : ℕ} (α β : Fin g → G) (x : Fin n → G) :
    t (rel α β x) = rel (fun i => t (α i)) (fun i => t (β i)) (fun c => t (x c)) := by
  simp [rel, map_list_prod, List.map_ofFn, Function.comp_def]

theorem as_rel_app {G : Type} [Group G] {g n r : ℕ} (α β : Fin g → G) (x : Fin (n + r) → G)
    (h : ∀ c : Fin r, x (Fin.natAdd n c) = 1) : rel α β x = rel α β (fun c : Fin n => x (Fin.castAdd r c)) := by
  unfold rel
  congr 1
  rw [List.ofFn_add, List.prod_append]
  have : (List.ofFn fun j : Fin r => x (Fin.natAdd n j)).prod = 1 := by
    apply List.prod_eq_one
    intro y hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    exact h j
  rw [this, mul_one]
  rfl

theorem as_pre_cap {F' : Type} [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
  [TotallyDisconnectedSpace F'] (q : F' →* F) (hq : Continuous q) (hs : Function.Surjective q) {g n r : ℕ}
    {α β : Fin g → F'} {x : Fin (n + r) → F'} (h : Pre p α β x) (h1 : ∀ c : Fin r, q (x (Fin.natAdd n c)) = 1)
    (h2 : ∀ (P : Type) [Group P] [Finite P] (t : F' →* P), IsPGroup p P → IsLocallyConstant t →
      (∀ c : Fin r, t (x (Fin.natAdd n c)) = 1) → ∃ t' : F →* P, IsLocallyConstant t' ∧ ∀ y : F', t' (q y) = t y) :
    Pre p (fun i => q (α i)) (fun i => q (β i)) (fun c : Fin n => q (x (Fin.castAdd r c))) := by
  refine ⟨?_, fun P _ _ hP a b ξ hr => ?_⟩
  · rw [← as_rel_app (fun i => q (α i)) (fun i => q (β i)) (fun c => q (x c)) h1, ← as_rel_map, h.1, map_one]
  · have hr' : rel a b (Fin.append ξ (fun _ : Fin r => (1 : P))) = 1 := by
      rw [as_rel_app _ _ _ (fun c => by simp)]
      simpa using hr
    obtain ⟨t, ⟨ht0, hta, htb, htx⟩, htu⟩ := h.2 P hP a b _ hr'
    obtain ⟨t', ht', ht'q⟩ := h2 P t hP ht0 (fun c => by rw [htx]; simp)
    refine ⟨t', ⟨ht', fun i => by rw [ht'q, hta], fun i => by rw [ht'q, htb], fun c => by rw [ht'q, htx]; simp⟩, ?_⟩
    rintro u ⟨hu0, hua, hub, hux⟩
    have := htu (u.comp q) ⟨hu0.comp_continuous hq, hua, hub, fun c => by
      refine Fin.addCases (fun c => ?_) (fun c => ?_) c
      · simpa using hux c
      · simp [h1 c]⟩
    ext y
    obtain ⟨y, rfl⟩ := hs y
    rw [ht'q, ← this]
    rfl

end
end AbsoluteGrothendieck.CurveSurfaceGroup
