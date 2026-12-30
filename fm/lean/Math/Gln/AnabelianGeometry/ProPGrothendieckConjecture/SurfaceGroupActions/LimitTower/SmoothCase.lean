import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter MvPolynomial ProPGrothendieck.SurfaceActionLimitTower.A Classical
open scoped Matrix IntermediateField
theorem eqv_symm_equiv {k G m : Type} [Field k] [Fintype m] {ρ ρ' : G → Matrix m m k} {F F' : MvPolynomial (m ⊕ m) k} (κ : G ≃ G)
    (h : Eqv ρ F (fun q => ρ' (κ q)) F') : Eqv ρ' F' (fun q => ρ (κ.symm q)) F := by
  obtain ⟨_, ⟨A, rfl⟩, h1, h2⟩ := h
  refine ⟨A⁻¹.1, A⁻¹.isUnit, fun q => ?_, fun a b => ?_⟩
  · rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h1, Units.mul_inv_cancel_right]
    exact congrArg ρ' (κ.apply_symm_apply q).symm
  · rw [← h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Matrix.one_mulVec]

theorem exists_injective_seq_of_uncountable_image {X C I : Type} [Countable I] {S : Set X} (t : X → C) (P : I → X → Prop) (h : ¬ (t '' S).Countable) (hP : ∀ x ∈ S, ∃ i, P i x) :
    ∃ (i : I) (V : ℕ → X), (∀ n, V n ∈ S ∧ P i (V n)) ∧ Function.Injective fun n => t (V n) := by
  obtain ⟨i, hi⟩ : ∃ i, (t '' {x ∈ S | P i x}).Infinite := by
    by_contra hn
    refine h ((Set.countable_iUnion fun i => (not_not.1 (not_exists.1 hn i)).countable).mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := hP x hx
    exact Set.mem_iUnion.2 ⟨i, x, ⟨hx, hi⟩, rfl⟩
  choose V hV hV' using fun n => (hi.natEmbedding _ n).2
  exact ⟨i, V, hV, fun n n' e => (hi.natEmbedding _).injective (Subtype.ext ((hV' n).symm.trans (e.trans (hV' n'))))⟩

theorem limitTowerSmoothCase_of_limitTowerDescent : FormsAtGenericPoint → ModelOverSubfieldOfRelations → allTowerPrimeProperty → allUltraproductTowerBase → allUltraproductTowerFirst → allTowerFirstProperty₂ → limitTowerFirstIsomorphism → limitTowerDescent → limitTowerIsomorphism₂ → allTowerFiniteness → limitTowerSmoothCase := by
  intro gd ord nh ut0 ut1 zi is1 des iso fin p _ k _ _ _ Q _ _ _ _ _ _ g a b F0 E _ _ _ _ _ _ _ _ j π κ h1 h2 h3 h4 h5 h6 h7 h8 h9 _ ι t _ σ G _ _ r κ' h R B ρ F
    e1 e2 e3 e4 e5 e6 hc
  obtain ⟨⟨l0, D⟩, V, hV, hi⟩ := exists_injective_seq_of_uncountable_image (vl ι t) (fun (i : ℕ × ℕ) W => ∃ (T : BranchedGaloisCover (PadicAlgCl p) Q) (s : T.KK) (ω : ∀ l, Fin (h l) → T.KK), T.IsFreeOnPlacesWithGenus g ∧
      dN (PadicAlgCl p) T.af ⊤ s ≤ i.2 ∧ ∀ l ≥ i.1, SpansRegularForms T (r l) (ω l) s ∧ IsLinearSystemWithForm T (r l) (ω l) (ρ W l) (F W l) ∧ rt T (ω l) = fx _ T.af (r l).ker) hc (by
    rintro W ⟨⟨T, s, hT, hω⟩, -⟩
    choose ω hω using hω
    obtain ⟨N, hN⟩ := nh p _ Q a b h1 T hT
    obtain ⟨l0, hl⟩ := eventually_atTop.1 (e4.2 N)
    exact ⟨(l0, _), T, s, ω, hT, le_rfl, fun l m => ⟨(hω l).1, (hω l).2, hN _ (r l) _ _ s (e4.1 l).2 (hl l m) (hω l).1⟩⟩)
  have hO : ∀ i l, V i ∈ PlacesOffFiniteSet ι t (B l) := fun i => Set.mem_iInter.1 (hV i).1.2
  choose T s ω hT hD hω using fun i => (hV i).2
  obtain ⟨K, _, _, _, μ, U, x, ρ', F', m1, m2, m3, m4, m5⟩ := gd p k F0 E π ι t σ G κ' h R B ρ F e1 e2 e3 e6 V hO hi
  obtain ⟨T', B', ν, hU, hT'⟩ := ut0 p _ K Q a b h1 U μ T m1 m2 hT
  have hL : ∀ᶠ l in atTop, ∃ ω', IsLinearSystemWithForm T' (r l) ω' (ρ' l) (F' l) ∧ rt T' ω' = fx K T'.af (r l).ker := (eventually_ge_atTop l0).mono fun l m =>
    ut1 p _ K Q a b U μ T T' B' ν (G l) (r l) (h l) (R l) (ω · l) s _ _ _ _ D h1 m1 m2 hU (e4.1 l).2 (e6 l).1 (m4 l).1 (.of_forall fun i =>
      ⟨hT i, (hω i l m).2.1, ((e6 l).2.1 _ (hO i l)).1, (hω i l m).1, hD i, (hω i l m).2.2⟩)
  obtain ⟨T0, hT0, hd⟩ := des p k K Q a b h1 m3 x T' G r hT' e4 (hL.mono fun l ⟨ω', w1, w2⟩ => by
    obtain ⟨ρ0, P, he⟩ := ord k (G l) (h l) (R l) (e6 l).1 K x (ρ' l) (F' l) (m4 l).2.1 (m4 l).2.2.2
    obtain ⟨ω2, v1, v2⟩ := (zi K Q T' (G l) (r l) _ ω' _ _ (e6 l).1 w1).2.2 _ _ he
    refine ⟨_, ω2, v2.trans w2, fun τ hτ => ?_⟩
    have e : map (τ : K →+* K) (map x P) = map x P := by
      rw [MvPolynomial.map_map]
      exact congrArg (MvPolynomial.map · P) (RingHom.ext hτ)
    obtain ⟨θ, t1, t2⟩ := is1 K Q T' (G l) (r l) _ ω2 ω2 _ _ _ τ id (e6 l).1 v1 (e.symm ▸ v1) (v2.trans w2) (v2.trans w2)
      fun q => Matrix.ext fun i i' => (hτ _).symm
    exact ⟨θ, t1, fun i i' z hz => Subtype.ext ((t2 i i' z hz).trans hz.symm)⟩)
  refine fin p k Q a b F0 E j π κ h1 h2 h3 h4 h5 h6 h7 h8 h9 T0 hT0 fun e => ?_
  obtain ⟨τ, t1, t2⟩ := m5 e
  obtain ⟨τ', t3, -⟩ := iso p K Q a b h1 m3 T' G r τ (κ e) hT' e4 (fun l q => by rw [e5, map_eq_one_iff _ (κ' l e).injective])
    (hL.mono fun l ⟨ω', w1, w2⟩ => by
      obtain ⟨ω2, v1, v2⟩ := (zi K Q T' (G l) (r l) _ ω' _ _ (e6 l).1 w1).2.2 _ _ (eqv_symm_equiv (κ' l e).toEquiv (t2 l))
      obtain ⟨θ, t1, -⟩ := is1 K Q T' (G l) (r l) _ ω' ω2 _ _ _ τ (κ e) (e6 l).1 w1 v1 w2 (v2.trans w2) fun q => by
        rw [e5]
        exact congrArg (fun y => (ρ' l y).map τ) ((κ' l e).symm_apply_apply _)
      exact ⟨θ, t1⟩)
  exact hd (π e).toRingEquiv τ τ' (κ e) t1 t3
end ProPGrothendieck.SurfaceActionLimitTower.C
