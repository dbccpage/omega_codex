import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.ScalarCommutant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Analyticity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Steps.Part06

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
open ProPGrothendieck.SurfaceGroupOuterActions.B (ConvergesOnOpenPolydisc₄ idS idH idM idD commutant_scalar_iff_exists_minor_det_ne_zero id_ne id_dom id_ext id_am)
attribute [local instance] id_dom
theorem snd_ck_dual_map (kc : CornerMatrixIdentities) {R S n : Type} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n] (f : R →+* S) {g : ℕ} (r x y r' x' y' : Fin g ⊕ Fin g → Matrix n n R) (u : ∀ i, IsUnit (r i)) :
    (ck (du (fun i => (r i).map f) fun i => (r' i).map f) (du (fun i => (x i).map f) fun i => (x' i).map f) (du (fun i => (y i).map f) fun i => (y' i).map f)).snd =
      f (ck (du r r') (du x x') (du y y')).snd :=
  congrArg TrivSqZeroExt.snd (((kc _ n g).2 (du r r') (du x x') (du y y') fun i => ((kc R n g).2 r x y u).2.2.2.2.1 i r').2.2.1 _ (idD f))
theorem cupProduct_pi_single_entry {R I n : Type} [CommRing R] [DecidableEq I] [DecidableEq n] (x y : I) (k l a b : n) :
    Pi.single (M := fun _ => Matrix n n R) x (single k l 1) y a b = if y = x ∧ k = a ∧ l = b then 1 else 0 := by
  by_cases e : y = x
  · subst e; simp [single_apply]
  · simp [e]
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n] [Finite σ] [Nonempty n] {t : σ → ℂ_[p]} {ρ : X.Q →* Matrix n n (PS p σ)}
  {A : Subalgebra ℂ_[p] (PS p σ)} {φ : A →ₐ[ℂ_[p]] PS p Empty} (h : idH t A φ) (rp : FamiliesFromGenerators₂) (f : IsIntegralFamily₂ ρ) {ρ' : X.Q →* Matrix n n (PS p Empty)} (m : IsSpecialisationAt ρ t ρ') (M : OnePunctureFrame X)
include rp f
theorem cupProduct_derivation_elementary_values {D} (d : IsFamilyDerivation ρ D) (e : ∃ (x : M.C.I) (k l : n), D ∘ M.z = Pi.single (M := fun _ => Matrix n n (PS p σ)) x (single k l 1)) : ∀ k l, hasAnalyticCoeffBounds fun q => D q k l :=
  hasAnalyticCoeffBounds_derivation rp f d (M := 1) fun i a b I => by
    obtain ⟨x, k, l, e⟩ := e
    obtain ⟨i, rfl⟩ := M.e.surjective i
    rw [show D (X.z (M.e i)) = _ from congrFun e i, cupProduct_pi_single_entry]
    split_ifs
    · simpa using ((f a a I).2 1).1
    · exact norm_zero.trans_le zero_le_one
include h m
theorem cupProduct_elementary_derivation_lift (f' : IsIntegralFamily₂ ρ') {D'} (d : IsFamilyDerivation ρ' D') (e : ∃ (x : M.C.I) (k l : n), D' ∘ M.z = Pi.single (M := fun _ => Matrix n n (PS p Empty)) x (single k l 1)) :
    ∃ D, IsFamilyDerivation ρ D ∧ (∀ k l, hasAnalyticCoeffBounds fun q => D q k l) ∧ ∀ q k l, idS t (D q k l) (D' q k l) := by
  obtain ⟨x, k, l, e⟩ := e
  obtain ⟨D, ⟨d1, d2⟩, -⟩ := (rp.2 p X _ n ρ f).2.2.2.2.1 (Pi.single (M := fun _ => Matrix n n (PS p σ)) x (single k l 1) ∘ M.e.symm)
  have d3 : D ∘ M.z = Pi.single (M := fun _ => Matrix n n (PS p σ)) x (single k l 1) := funext fun i => (congrFun d2 (M.e i)).trans (by simp)
  have g := cupProduct_derivation_elementary_values rp f M d1 ⟨x, k, l, d3⟩
  obtain ⟨E, c1, c2⟩ := exists_derivation_idS_specialization h rp f m d1 g
  obtain rfl : E = D' := ((rp.2 p X _ n ρ' f').2.2.2.2.1 _).unique ⟨c1, funext₃ fun i a b => by
    obtain ⟨i, rfl⟩ := M.e.surjective i
    refine id_ext ((c2 _ a b).2.unique (And.right (?_ : idS t _ _)))
    rw [show D (X.z (M.e i)) = _ from congrFun d3 i, show (D' ∘ X.z) (M.e i) = _ from congrFun e i, cupProduct_pi_single_entry, cupProduct_pi_single_entry]
    split_ifs
    · simpa using h.2 1
    · simpa using h.2 0⟩ ⟨d, rfl⟩
  exact ⟨D, d1, g, c2⟩
theorem idS_dF_of_analytic_bounds (kc : CornerMatrixIdentities) {D D'} (g : ∀ k l, hasAnalyticCoeffBounds fun q => D q k l) (s : ∀ q k l, idS t (D q k l) (D' q k l)) (w w') : idS t (M.dF ρ w w' D) (M.dF ρ' w w' D') := by
  obtain ⟨U, a, b⟩ := exists_rep_subalgebra_common_lift h rp f m
  obtain ⟨V, a1, b1⟩ := h.mat s
  choose U' a2 b2 using fun w => h.mat (idS_cw_of_analytic_bounds m.1 (hasAnalyticCoeffBounds_rep rp f) (idS_rep_entries rp f m) (ev_ev an_holds₄ w))
  choose V' a3 b3 using fun w => h.mat (idS_cw_of_analytic_bounds m.1 g s (ev_ev an_holds₄ w))
  have e := fun {S : Type} [CommRing S] (g : A →+* S) => snd_ck_dual_map kc g (U ∘ M.z) (U' w ∘ M.z) (U' w' ∘ M.z) (V ∘ M.z) (V' w ∘ M.z) (V' w' ∘ M.z) fun i => (U.toHomUnits _).isUnit
  unfold OnePunctureFrame.dF
  rw [a2, a2, a3, a3, b2, b2, b3, b3, a, b, a1, b1]
  exact (e A.val.toRingHom).symm ▸ (e φ.toRingHom).symm ▸ h.2 _
theorem series_agree_single_and_word : (∀ a x k l, idS t ((Pi.single a (ρ (M.z a)) : M.C.I → _) x k l) ((Pi.single a (ρ' (M.z a)) : M.C.I → _) x k l)) ∧ ∀ w x k l, idS t ((cw (ev w) ρ ∘ M.z) x k l) ((cw (ev w) ρ' ∘ M.z) x k l) := by
  refine ⟨fun a x k l => ?_, fun w x => idS_cw_of_analytic_bounds m.1 (hasAnalyticCoeffBounds_rep rp f) (idS_rep_entries rp f m) (ev_ev an_holds₄ w) _⟩
  by_cases e : x = a
  · subst e; rw [Pi.single_eq_same, Pi.single_eq_same]; exact idS_rep_entries rp f m _ k l
  · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e]; simpa using h.2 0
theorem Gm_false_of_Gm_true_specialization (kc : CornerMatrixIdentities) (f' : IsIntegralFamily₂ ρ') {i} (g : M.TwoMinorsCondition₂ True ρ' i) : M.TwoMinorsCondition₂ False ρ i := by
  obtain ⟨s, ⟨D', w, w', a1, a2⟩, v', u, b1, b2⟩ := g
  choose D c1 c2 c3 using fun j => cupProduct_elementary_derivation_lift h rp f m M f' (a1 j).1 ((a1 j).2 trivial)
  obtain ⟨v2, v3⟩ := series_agree_single_and_word h rp f m M
  have : ∀ j, ∃ v : M.C.I → Matrix n n (PS p σ), (∀ x k l, idS t (v x k l) (v' j x k l)) ∧ ((∃ k, v = Pi.single k (ρ (M.z k))) ∨ ∃ w, HasOrderWithLeadingTerm w i 0 ∧ v = cw (ev w) ρ ∘ M.z) := fun j => by
    obtain ⟨a, e⟩ | ⟨a, b, e⟩ := b2 j
    exacts [⟨_, e ▸ v2 a, .inl ⟨a, rfl⟩⟩, ⟨_, e ▸ v3 a, .inr ⟨a, b, rfl⟩⟩]
  choose v d1 d2 using this
  exact ⟨scalarCommutant_of_specialization h rp f m s, ⟨D, w, w', fun j => ⟨c1 j, False.elim⟩, id_ne (h.det fun k j => idS_dF_of_analytic_bounds h rp f m M kc (c2 j) (c3 j) _ _) a2⟩, v, u, id_ne (h.det fun k j => d1 j _ _ _) b1, d2⟩
omit h m in
theorem exists_ne_zero_Gm_false_of_Gm_true (kc : CornerMatrixIdentities) {i} (g : M.TwoMinorsCondition₂ True ρ i) : ∃ d ≠ 0, ∀ t ρ' (φ : A →ₐ[ℂ_[p]] PS p Empty), idH t A φ → IsSpecialisationAt ρ t ρ' → ∃ d', idS t d d' ∧ (d' ≠ 0 → M.TwoMinorsCondition₂ False ρ' i) := by
  obtain ⟨s, ⟨D, w, w', a1, a2⟩, v, u, b1, b2⟩ := g
  obtain ⟨y, s⟩ := (commutant_scalar_iff_exists_minor_det_ne_zero (Classical.arbitrary n) ρ).1 s
  refine ⟨_, mul_ne_zero s (mul_ne_zero a2 b1), fun t ρ' φ h m => ?_⟩
  have c2 := fun j => cupProduct_derivation_elementary_values rp f M (a1 j).1 ((a1 j).2 trivial)
  choose D' c1 c3 using fun j => exists_derivation_idS_specialization h rp f m (a1 j).1 (c2 j)
  obtain ⟨v2, v3⟩ := series_agree_single_and_word h rp f m M
  have : ∀ j, ∃ v' : M.C.I → Matrix n n (PS p Empty), (∀ x k l, idS t (v j x k l) (v' x k l)) ∧ ((∃ k, v' = Pi.single k (ρ' (M.z k))) ∨ ∃ w, HasOrderWithLeadingTerm w i 0 ∧ v' = cw (ev w) ρ' ∘ M.z) := fun j => by
    obtain ⟨a, e⟩ | ⟨a, b, e⟩ := b2 j
    exacts [⟨_, e ▸ v2 a, .inl ⟨a, rfl⟩⟩, ⟨_, e ▸ v3 a, .inr ⟨a, b, rfl⟩⟩]
  choose v' d1 d2 using this
  refine ⟨_, h.mul (h.det (M' := of fun k j => idM _ ρ' (y k) j) fun _ _ => idS_idM_entries h rp f m _ _ _) (h.mul (h.det (M' := of fun k j => M.dF ρ' (w k) (w' k) (D' j)) fun k j => idS_dF_of_analytic_bounds h rp f m M kc (c2 j) (c3 j) _ _)
    (h.det (M' := of fun k j => v' j (u k).1 (u k).2.1 (u k).2.2) fun k j => d1 j _ _ _)), fun e => ?_⟩
  exact ⟨(commutant_scalar_iff_exists_minor_det_ne_zero _ ρ').2 ⟨y, left_ne_zero_of_mul e⟩, ⟨D', w, w', fun j => ⟨c1 j, False.elim⟩, left_ne_zero_of_mul (right_ne_zero_of_mul e)⟩, v', u, right_ne_zero_of_mul (right_ne_zero_of_mul e), d2⟩
end
theorem onePunctureFamily_ID : CornerMatrixIdentities → GoodIffTwoMinors → GoodFamilyIdentityPrinciple := by
  intro kc gc p _ X σ n _ _ _ _ ρ f M i t
  have rp := unipotentFunctions_RP_of_AN an_holds₄
  have k := (rp.2 p X σ n ρ f).2.2.2.2.2
  obtain ⟨A, e, a1, a2⟩ := B.ek.1 p σ
  have H : ∀ t : σ → ℂ_[p], (∀ i, ‖t i‖ < 1) → idH t A ((Algebra.ofId _ _).comp (e t)) := fun t ht => ⟨fun f => (a1 f).2, fun a => ⟨(a1 _).1 a.2, by
    rw [show (Algebra.ofId _ (PS p Empty)).comp (e t) a 0 = e t a from id_am (p := p) (σ := Empty) (e t a)]; exact ((a2 t ht).1 a).1⟩⟩
  refine ⟨fun ρ' m g => ?_, fun g => ?_⟩
  · have f' : IsIntegralFamily₂ ρ' := by
      obtain ⟨r, a, b⟩ := k t m.1
      rwa [show ρ' = r from MonoidHom.ext fun q => Matrix.ext fun k l => id_ext ((m.2 q k l).unique (a.2 q k l))]
    exact (gc p X σ n ρ f M i).2 (Gm_false_of_Gm_true_specialization (H t m.1) rp f m M kc f' ((gc p X _ n ρ' f' M i).1 g))
  obtain ⟨d, d0, hd⟩ := exists_ne_zero_Gm_false_of_Gm_true (A := A) rp f M kc ((gc p X σ n ρ f M i).1 g)
  obtain ⟨ρ', m, -⟩ := k 0 (by simp)
  obtain ⟨_, ⟨dA, -⟩, -⟩ := hd 0 ρ' _ (H 0 m.1) m
  obtain ⟨s, s1, s2⟩ := ((a2 0 m.1).1 ⟨d, (a1 d).2 dA⟩).2.2 (fun e => d0 (congrArg Subtype.val e)) 1 one_pos
  obtain ⟨r, r1, r2⟩ := k s fun i => (s1 i).2
  obtain ⟨d', c1, c2⟩ := hd s r _ (H s r1.1) r1
  exact ⟨s, r, r1, (gc p X _ n r r2 M i).2 (c2 fun z => s2 ((((a2 s r1.1).1 ⟨d, (a1 d).2 dA⟩).1.unique c1.2).trans (congrFun z 0)))⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
