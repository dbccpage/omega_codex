import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private theorem exists_mem_forall_ne_zero_of_add_closed₃ {ι : Type} (N : Set (ι → ℂ)) (h0 : N.Nonempty)
    (hN : ∀ a ∈ N, ∀ b ∈ N, a + b ∈ N) (F : Finset ι) (h : ∀ s ∈ F, ∃ v ∈ N, v s ≠ 0) :
    ∃ v ∈ N, ∀ s ∈ F, v s ≠ 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => obtain ⟨v, hv⟩ := h0; exact ⟨v, hv, by simp⟩
  | insert t F _ ih =>
    obtain ⟨a, ha, ha'⟩ := ih fun s hs => h s (Finset.mem_insert_of_mem hs)
    obtain ⟨b, hb, hb'⟩ := h t (Finset.mem_insert_self _ _)
    have hm : ∀ n : ℕ, a + n • b ∈ N := by
      intro n
      induction n with
      | zero => simpa using ha
      | succ n ih => rw [succ_nsmul, ← add_assoc]; exact hN _ ih _ hb
    have hf : (⋃ s ∈ ((insert t F : Finset ι) : Set ι), {n : ℕ | a s + n * b s = 0}).Finite := by
      refine (Finset.finite_toSet _).biUnion fun s hs => Set.Subsingleton.finite ?_
      intro n hn m hm
      have hn : a s + n * b s = 0 := hn
      have hm : a s + m * b s = 0 := hm
      have hbs : b s ≠ 0 := by
        intro e
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact hb' e
        · exact ha' s hs (by simpa [e] using hn)
      have : (n : ℂ) = m := mul_right_cancel₀ hbs (by linear_combination hn - hm)
      exact_mod_cast this
    obtain ⟨n, hn⟩ := hf.exists_notMem
    refine ⟨_, hm n, fun s hs e => hn ?_⟩
    exact Set.mem_biUnion (x := s) hs (by simpa using e)

private theorem integralOverRatPolynomial_add_mem {v w : RatFuncClosure₂} (hv : v ∈ IntegralOverRatPolynomial) (hw : w ∈ IntegralOverRatPolynomial) : v + w ∈ IntegralOverRatPolynomial :=
  IsIntegral.add hv hw
private theorem integralOverRatPolynomial_mul_mem {v w : RatFuncClosure₂} (hv : v ∈ IntegralOverRatPolynomial) (hw : w ∈ IntegralOverRatPolynomial) : v * w ∈ IntegralOverRatPolynomial :=
  IsIntegral.mul hv hw

private theorem eval_mem_integralOverRatPolynomial_and_map {A : Type} [CommRing A] {j : Qb →+* ℂ} {L : RatFuncClosure₂ → ℂ} (hL : IsRingMapOverConstants j L)
    (φ : A →+* RatFuncClosure₂) (ψ : A →+* ℂ) (h : ∀ a, φ a ∈ IntegralOverRatPolynomial ∧ L (φ a) = ψ a) {w : RatFuncClosure₂} (hw : w ∈ IntegralOverRatPolynomial)
    (g : A[X]) : eval₂RingHom φ w g ∈ IntegralOverRatPolynomial ∧ L (eval₂RingHom φ w g) = eval₂RingHom ψ (L w) g := by
  induction g using Polynomial.induction_on with
  | C a => simpa using h a
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨integralOverRatPolynomial_add_mem hp.1 hq.1, by rw [(hL.2 _ hp.1 _ hq.1).1, hp.2, hq.2]⟩
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X]
    have e1 : eval₂RingHom φ w X = w := by simp
    have e2 : eval₂RingHom ψ (L w) X = L w := by simp
    rw [e1, e2]
    exact ⟨integralOverRatPolynomial_mul_mem ih.1 hw, by rw [(hL.2 _ ih.1 _ hw).2, ih.2]⟩

private theorem map_bivariate_eval_eq (hc : ∀ c : Qb, (c : RatFuncClosure₂) ∈ IntegralOverRatPolynomial) {j : Qb →+* ℂ} {L : RatFuncClosure₂ → ℂ} (hL : IsRingMapOverConstants j L)
    {u w : RatFuncClosure₂} (hu : u ∈ IntegralOverRatPolynomial) (hw : w ∈ IntegralOverRatPolynomial) (g : Qb[X][X]) :
    L (eval₂RingHom (eval₂RingHom (algebraMap Qb RatFuncClosure₂) u) w g) =
      ((g.map (mapRingHom j)).map (evalRingHom (L u))).eval (L w) := by
  rw [(eval_mem_integralOverRatPolynomial_and_map hL _ _ (eval_mem_integralOverRatPolynomial_and_map hL (algebraMap Qb RatFuncClosure₂) j (fun c => ⟨hc c, hL.1 c⟩) hu) hw g).2,
    Polynomial.map_map, eval_map, coe_eval₂RingHom]
  congr 1
  refine RingHom.ext fun a => ?_
  simp [eval_map]

private theorem isClopen_joined_of_isCoveringMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (p : C(Y, X))
    (hX : Nice X) (hp : IsCoveringMap p) (r : Y) : IsClopen {s | Joined r s} := by
  have key : ∀ s : Y, ∀ᶠ t in nhds s, Joined s t := by
    intro s
    obtain ⟨e, hs, he⟩ := hp.isLocalHomeomorph s
    obtain ⟨V, hV, ho, hm, hsc⟩ := hX (e s) e.target (e.open_target.mem_nhds (e.map_source hs))
    have h1 : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.2 inferInstance
    have h2 : IsPathConnected (e.symm '' V) := h1.image' (e.continuousOn_symm.mono hV)
    filter_upwards [e.open_source.mem_nhds hs, e.continuousAt hs (ho.mem_nhds hm)] with t ht htV
    exact (h2.joinedIn s ⟨_, hm, e.left_inv hs⟩ t ⟨_, htV, e.left_inv ht⟩).joined
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro s hs
    filter_upwards [key s] with t ht h using hs (Joined.trans h ht.symm)
  · rw [isOpen_iff_mem_nhds]
    intro s hs
    filter_upwards [key s] with t ht using Joined.trans hs ht

private def PathsToMatchingValues {S : Set ℂ} (J L : RatFuncClosure₂ → ℂ) (y : Lf S) {Y : Type} [TopologicalSpace Y]
    (p : C(Y, Lf S)) (r : Y) : Set (G (Lf S)) :=
  ⋃ s ∈ {s | p s = y ∧ ∀ f ∈ PolynomialIntegralFunctions kk p, ∀ w ∈ IntegralOverRatPolynomial, J w = f r → L w = f s}, profinitePathMap p '' P r s

private theorem pathsToMatchingValues_comp_subset {S : Set ℂ} (J L : RatFuncClosure₂ → ℂ) (y : Lf S) {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] (p : C(Y, Lf S)) (k : C(Z, Y)) (r : Z) :
    PathsToMatchingValues J L y (p.comp k) r ⊆ PathsToMatchingValues J L y p (k r) := by
  intro g hg
  obtain ⟨s, ⟨hs, hs'⟩, a, ha, rfl⟩ := Set.mem_iUnion₂.1 hg
  refine Set.mem_iUnion₂.2 ⟨k s, ⟨hs, ?_⟩, profinitePathMap k a, P.map k ha, (profinitePathMap_comp _ _ _).symm⟩
  rintro f ⟨q, h1, h2, h3⟩ w hw e
  exact hs' (f.comp k) ⟨q, h1, h2, fun z => h3 (k z)⟩ w hw e

private theorem pathsToMatchingValues_nonempty (hP : PullbackStatement) (hNL : GaloisTopologyFact1) (hN : GaloisAlgebraFact7) (hR : FunctionRingStatement) (hA : AV) {j : Qb →+* ℂ}
    {J : RatFuncClosure₂ →+* ℂ} {L : RatFuncClosure₂ → ℂ} {u : RatFuncClosure₂} {S : Set ℂ} {y : Lf S} (hS : S.Finite) (hJ : IsRingMapOverConstants j J)
    (hL : IsRingMapOverConstants j L) (hu : Par u) (hy : y.1 = L u) {Y : Type} [TopologicalSpace Y] (p : C(Y, Lf S))
    (hp : IsFiniteCovering p) (r : Y) (hx : (p r).1 = J u) : (PathsToMatchingValues J L y p r).Nonempty := by
  have hu' : u ∈ IntegralOverRatPolynomial := (hu u).2
    (isIntegral_algebraMap (x := (⟨u, Algebra.self_mem_adjoin_singleton ℚ u⟩ : Algebra.adjoin ℚ {u})))
  have hF : ∀ z, ∃ F : Finset Y, ∀ s, s ∈ F ↔ s ∈ {s | Joined r s} ∧ p s = z := fun z =>
    ⟨((hp.2 z).inter_of_right {s | Joined r s}).toFinset, fun s => by simp⟩
  obtain ⟨F, hFy⟩ := hF y
  obtain ⟨F0, hF0⟩ := hF (p r)
  obtain ⟨hadd, hconst, -⟩ := hR S Y p hS hp kk
  by_contra hne
  obtain ⟨_, ⟨f, hf, w, hw, e, rfl⟩, hv⟩ := exists_mem_forall_ne_zero_of_add_closed₃
    {v : Y → ℂ | ∃ f ∈ PolynomialIntegralFunctions kk p, ∃ w ∈ IntegralOverRatPolynomial, J w = f r ∧ v = fun s => L w - f s}
    ⟨_, _, hconst 0 kk.zero_mem, 0, isIntegral_zero, by simp, rfl⟩
    (by
      rintro _ ⟨f, hf, w, hw, e, rfl⟩ _ ⟨f', hf', w', hw', e', rfl⟩
      refine ⟨_, (hadd f hf f' hf').1, _, integralOverRatPolynomial_add_mem hw hw', by simp [e, e'], funext fun s => ?_⟩
      rw [(hL.2 _ hw _ hw').1]; simp; ring) F
    (by
      intro s hs
      obtain ⟨⟨γ⟩, h2⟩ := (hFy s).1 hs
      by_contra hc
      refine hne ⟨_, Set.mem_iUnion₂.2 ⟨s, ⟨h2, fun f hf w hw e => ?_⟩, _, cls_mem γ, rfl⟩⟩
      by_contra h
      exact hc ⟨_, ⟨f, hf, w, hw, e, rfl⟩, sub_ne_zero.2 h⟩)
  obtain ⟨q, h1, h2, h3⟩ := hN S Y p hS hp kk (Or.inr rfl) f hf _
    (isClopen_joined_of_isCoveringMap p (hNL S hS).1 hp.1 r)
  obtain ⟨g, -, rfl, -⟩ := hP j q h1 h2
  have a1 := map_bivariate_eval_eq hA.2.1 hJ hu' hw g
  have a2 := map_bivariate_eval_eq hA.2.1 hL hu' hw g
  rw [← hx, h3 _ F0 hF0, eval_prod,
    Finset.prod_eq_zero ((hF0 r).2 ⟨Joined.refl r, rfl⟩) (by simp [e]), map_eq_zero] at a1
  have L0 : L 0 = 0 := by simpa using hL.1 0
  rw [a1, L0, ← hy, h3 _ F hFy, eval_prod, eq_comm, Finset.prod_eq_zero_iff] at a2
  obtain ⟨s, hs, hs'⟩ := a2
  exact hv s hs (by simpa using hs')

theorem actionFirstImplication_holds : actionFirstImplication := by
  intro hP h1 h2 hNL hN hR hA j J L u S x y hS hJ hL hu hx hy
  let K : Set (Set (G (Lf S))) := {A | ∃ (Y : Type) (_ : TopologicalSpace Y) (p : C(Y, Lf S)) (r : Y),
    IsFiniteCovering p ∧ p r = x ∧ A = PathsToMatchingValues J L y p r}
  rcases K.eq_empty_or_nonempty with hK | hK
  · obtain ⟨γ⟩ := (hNL S hS).2.joined x y
    refine ⟨_, cls_mem γ, fun Y _ p hp f _ r s hr => ?_⟩
    have : PathsToMatchingValues J L y p r ∈ K := ⟨Y, _, p, r, hp, hr, rfl⟩
    simp [hK] at this
  have hc : ∀ A ∈ K, IsCompact A := by
    rintro _ ⟨Y, _, p, r, hp, hr, rfl⟩
    exact ((hp.2 y).subset fun s hs => hs.1).isCompact_biUnion fun s _ =>
      (P.compact r s).image (profinitePathMap p).continuous
  haveI := hK.to_subtype
  obtain ⟨g, hg⟩ := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed (S := K)
    (by
      rintro _ ⟨Y, _, p, r, hp, hr, rfl⟩ _ ⟨Z, _, h, t, hh, ht, rfl⟩
      let q : C({w : Z × Y // h w.1 = p w.2}, Z) := ⟨fun w => w.1.1, by fun_prop⟩
      let k : C({w : Z × Y // h w.1 = p w.2}, Y) := ⟨fun w => w.1.2, by fun_prop⟩
      have e : h.comp q = p.comp k := ContinuousMap.ext fun w => w.2
      refine ⟨_, ⟨_, _, h.comp q, ⟨(t, r), ht.trans hr.symm⟩,
        (h2 _ _ _ p h hp q fun _ => rfl).2 hh, ht, rfl⟩, ?_, pathsToMatchingValues_comp_subset J L y h q _⟩
      rw [e]
      exact pathsToMatchingValues_comp_subset J L y p k _)
    (by
      rintro _ ⟨Y, _, p, r, hp, hr, rfl⟩
      exact pathsToMatchingValues_nonempty hP hNL hN hR hA hS hJ hL hu hy p hp r (by rw [hr, hx]))
    hc (fun A hA => (hc A hA).isClosed)
  have hxy : g ∈ P x y := by
    obtain ⟨A, hA⟩ := hK
    have := hg A hA
    obtain ⟨Y, _, p, r, hp, hr, rfl⟩ := hA
    obtain ⟨s, ⟨hs, -⟩, a, ha, rfl⟩ := Set.mem_iUnion₂.1 this
    exact hr ▸ hs ▸ P.map p ha
  refine ⟨g, hxy, fun Y _ p hp f hf r s hr hs hm w hw e => ?_⟩
  obtain ⟨s', ⟨hs', hg'⟩, hm'⟩ := Set.mem_iUnion₂.1 (hg _ ⟨Y, _, p, r, hp, hr, rfl⟩)
  rw [(h1 _ _ p hp r y g (by rw [hr]; exact hxy)).unique ⟨hs, hm⟩ ⟨hs', hm'⟩]
  exact hg' f hf w hw e

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
