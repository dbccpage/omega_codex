import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionNine.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionNine.Part06

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf Filter Topology
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S (IsLatticePreservingMatrix IsCutOutOfCurves₂ exists_embedding_relations_mod_range exists_sum_comp_proj_eq_sum det_pi_comp_proj)
set_option maxHeartbeats 1600000 in
theorem l8_of (lm : LM) (lp : LP) (fy : MovedPartInLargerChart) (fl' : TargetLatticeFillsBound) (q8 : Q8) : ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.L8 := by
  intro p _ Γ M _ _ _ _ π g n m b F _ _ _ C δ ς R d s σ S ϖ p2 ct pd ps h ri rs sb nr mq
  have t4 := ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.t4_holds
  obtain ⟨κ, _, β, i, bj, i1, i2⟩ := (constantsAndNormalCovering_holds p (F 0) _ (h 0).1.1).1
  have := β.ok.1.2.1
  obtain ⟨a, ε, ss⟩ := Pf.hE4 p κ Fact.out p2 ((Pf.hM0 p (Qb p) (F 0)).2 κ β).1
  choose T Θ τ k₁ Mo z ρ D Z ti nv ac gh dk nt hρ hD io H using fun x => sectionNine_lemma1 bj i1 i2 t4 p2 ss (h x).1 ((h x).2.1.trans ps)
  by_cases sI : PadicSections.G.LocalCurveModels.IsInertiaElement₄ (fl ⊥) (i σ)
  swap
  · exact .of_forall fun _ => LinearMap.ext fun v => by rw [ri v fun x => ((io x).resolve_right sI).le ((h x).2.2.1 ⟨v, rfl⟩), map_zero, map_zero]
  have this (x) : ∃ A : M →ₗ[ℚ_[p]] (ms (T x) (z x) - 1).range, ∀ v, Θ x (A v) = R x v := ⟨(Submodule.equivMapOfInjective _ (ti x) _).symm.toLinearMap ∘ₗ (R x).codRestrict _ fun v => (nv x).ge ((h x).2.2.1 ⟨v, rfl⟩),
    fun v => congrArg Subtype.val ((Submodule.equivMapOfInjective _ (ti x) _).apply_symm_apply _)⟩
  choose A hA using this
  have ai (v) (o : ∀ x, A x v = 0) : v = 0 := ri v fun x => by rw [← hA, o x]; exact map_zero _
  obtain ⟨u, u1, hP⟩ := l8_P A ai (fun y => (rs fun x => ⟨_, (nv x).le ⟨_, (y x).2, rfl⟩⟩).imp fun v o x => Subtype.ext (ti x ((hA x v).trans (o x)))) ρ
  have : FiniteDimensional ℚ_[p] M := .of_injective (LinearMap.pi A) ((injective_iff_map_eq_zero _).2 fun v o => ai v (congrFun o))
  have rb (x σ) (o : IsIsometryFixingField (k₁ x) σ) : Bijective (ρ x σ) := have : Injective (ρ x σ) := (injective_iff_map_eq_zero _).2 fun v w => Subtype.ext (eq_zero_of_matrix_push_eq_zero (T x) _ _ ((hρ x σ o v).symm.trans (congrArg _ w)))
    ⟨this, LinearMap.injective_iff_surjective.1 this⟩
  choose k₂ h2 using fun x => (q1_holds p _ κ _ β a ε _ _ (T x) p2 ss (ac x)).2 _ (gh x)
  have lv (k' : FinitePadicSubfield p) : ∃ (k : FinitePadicSubfield p) (Λ : AbsoluteGenusZero.N.Lw β a ε k) (Y : Cy p (Au p) Λ.E.toSv.Z) (t : (End ℚ_[p] Λ.E.toSv.Z)ˣ), k'.1 ≤ k.1 ∧ Λ.IsCompatibleCyclotomicDatum (fl ⊥) Y ∧ t.1 = Y.t (i σ) ∧ ∀ x, (k₁ x).1 ≤ k.1 ∧ (k₂ x).1 ≤ k.1 := by
    refine Exists.elim (l8_up (Sum.elim (fun _ : Unit => k') (Sum.elim k₁ k₂))) fun k₆ h6 => ?_
    refine Exists.elim ((q1_holds p _ κ _ β a ε _ _ (T 0) p2 ss (ac 0)).1 (fl ⊥) k₆) fun k hk => Nonempty.elim hk.2.2 fun Λ => ?_
    have le := hk.2.1
    refine Exists.elim (q2_holds p _ κ _ β a ε _ _ (T 0) p2 ss (ac 0) _ k Λ hk.1) fun Y is => ?_
    refine Exists.elim (@exists_unit_eq_boundedHomSpace_action p _ (Au p) Λ.E.toSv.Z _ _ Λ.E.toSv.md Y (i σ) ((is.2.2 _).2.1.2 sI)) fun t et => ?_
    exact ⟨k, Λ, Y, t, (h6 (.inl ())).trans le, is, et, fun x => ⟨(h6 (.inr (.inl x))).trans le, (h6 (.inr (.inr x))).trans le⟩⟩
  have this (x) : ∃ (ν : ℕ) (M' : GaussModel β (C x)) (k₃ : FinitePadicSubfield p), ∀ (k : FinitePadicSubfield p) (Λ : AbsoluteGenusZero.N.Lw β a ε k), k₃.1 ≤ k.1 → ∃ (c : AbsoluteGenusZero.N.Lc (τ x) (T x) Λ M') (ι : _), HasRationalLatticeLogarithms Λ.E c.X ι (ρ x) ν := by
    refine Exists.elim (lv (fl ⊥)) fun k h' => Exists.elim h' fun Λ h' => Exists.elim h' fun Y h' => Exists.elim h' fun t h' => ?_
    have is := h'.2.1
    have et := h'.2.2.1
    have k1 := h'.2.2.2
    refine Nonempty.elim (h2 x k (k1 x).2 Λ) fun c => ?_
    refine Exists.elim (H x k Λ c Y t (k1 x).1 is ((is.2.2 _).2.1.2 sI) et) fun le pq => ?_
    exact sectionNine_lemma8 c fy le ⟨(dk x).1, (dk x).2.1, (dk x).2.2.1, fun σ o => (dk x).2.2.2 σ (sectionNine_lemma9 (k1 x).1 o)⟩ (fun σ o => hρ x σ (sectionNine_lemma9 (k1 x).1 o)) (@sectionNine_lemma12 p _ _ Λ.E.toSv.Z c.U _ _ _ Λ.E.toSv.md _ _ p2 _ Y c.lat _ _ _ _ _ _ _ pq fun σ o => rb x σ (sectionNine_lemma9 (k1 x).1 ((is.2.2 σ).1.1 o)))
  choose ν M' k₃ h3 using this
  obtain ⟨X, _, _, T', t', τ', k₄, r, j, ι, ac', tt, ii, ⟨U, Un, hU⟩, ev, hB⟩ := lm bj i1 mq ct
  choose s' B o1 o2 o3 o4 o5 using fun y : Fin 3 => hB (![1, d, s] y) (![1, 1, σ] y) (by fin_cases y; exacts [π.map_one, pd, ps])
  choose a' Na N0 co ea using o3
  let ix := Fintype.equivFin (Fin 3 × Fin r × Fin r)
  obtain ⟨MX, mt, -, gx, k₅, h5⟩ := q0_holds p _ κ X β a ε _ _ T' p2 ss ac' t' t' _ (fun y => a' (ix.symm y).1 (ix.symm y).2.1 (ix.symm y).2.2) tt tt (fun _ => co _ _ _) (fl ⊥)
  obtain ⟨k₆, h6⟩ := (q1_holds p _ κ _ β a ε _ _ T' p2 ss ac').2 _ gx
  obtain ⟨J, hJ⟩ := nr U Un
  obtain ⟨k₇, h7⟩ := ev_all Finset.univ fun x => eventually_exists_lift_action bj i1 (h x).1.1 (ac x) (J x)
  obtain ⟨k₈, h8⟩ := l8_up (Sum.elim k₃ ![k₄, k₅, k₆, k₇])
  have key : ∀ (E : Type) [AddCommGroup E] [Module ℚ_[p] E] (Y : Cy p (Au p) E) (t : (End ℚ_[p] E)ˣ) (Q : End ℚ_[p] (Fin (j + 1) → M) → End ℚ_[p] E → Prop), t.1 = Y.t (i σ) → i σ ∈ Y.I →
      (∀ y : Fin 3, Q ((cq (π (![1, d, s] y)) • g (![1, d, s] y)).compLeft _) (Y.t (i (![1, 1, σ] y))⁻¹)) → Q 1 1 ∧ Q ((g d).compLeft _) 1 ∧ Q ((cq (π s) • g s).compLeft _) t⁻¹.1 := by
    intro E _ _ Y t Q et hI bx
    have b0 : Q ((cq (π 1) • g 1).compLeft _) (Y.t (i 1)⁻¹) := bx 0
    have b1 : Q ((cq (π d) • g d).compLeft _) (Y.t (i 1)⁻¹) := bx 1
    have b2 : Q ((cq (π s) • g s).compLeft _) (Y.t (i σ)⁻¹) := bx 2
    rw [i.map_one, inv_one, Y.mul.1] at b0 b1
    rw [π.map_one, isRationalCorrespondence₂_one, one_smul, g.map_one] at b0
    rw [pd, isRationalCorrespondence₂_one, one_smul] at b1
    rw [← Units.inv_eq_of_mul_eq_one_right (u := t) (a := Y.t (i σ)⁻¹) (by rw [et]; exact (boundedHomSpace_action_mul_inv Y hI).1)] at b2
    exact ⟨b0, b1, b2⟩
  refine Exists.elim (lv k₈) fun k h' => Exists.elim h' fun Λ h' => Exists.elim h' fun Y h' => Exists.elim h' fun t h' => ?_
  have le := h'.1
  have is := h'.2.1
  have et := h'.2.2.1
  have k1 := h'.2.2.2
  replace h8 := fun x => (h8 x).trans le
  refine Nonempty.elim (h6 k (h8 (.inr 2)) Λ) fun c => ?_
  have eq (σ) (o : IsIsometryFixingField k σ) : ∀ v i, ι (u σ ∘ v) i = ms T' (τ' σ) (ι v i) := by
    obtain ⟨σ, rfl⟩ := (i2 σ).1 o.1
    choose γ g1 g2 g3 using fun x => h7 _ (sectionNine_lemma9 (h8 (.inr 3)) o) x (Finset.mem_univ _) σ rfl
    obtain ⟨y, e1, e0, e2⟩ := hJ σ γ fun x => ⟨g1 x, g2 x⟩
    rw [show u (i σ) = cq (π y) • g y from LinearMap.ext fun v => sub_eq_zero.1 (ai _ fun x => (map_sub ..).trans (sub_eq_zero.2 (Subtype.ext (ti x (by
      rw [u1, hρ x _ (sectionNine_lemma9 (k1 x).1 o), nt x _ _ (g3 x), hA, hA, g1, e0, LinearMap.smul_apply, map_smul]; exact congrArg _ (LinearMap.congr_fun (e2 x) v).symm)))))]
    exact hU σ (sectionNine_lemma9 (h8 (.inr 0)) o) y e1 e0
  have u2 (σ) (o : σ ∈ Y.H) (x) : Bijective (ρ x σ) ∧ A x ∘ₗ u σ = ρ x σ ∘ₗ A x := ⟨rb x σ (sectionNine_lemma9 (k1 x).1 ((is.2.2 σ).1.1 o)), LinearMap.ext (u1 σ x)⟩
  have aw (x v) : A x (ϖ v) = if x = 0 then A x v else 0 := Subtype.ext (ti x ((hA x _).trans ((LinearMap.congr_fun (h x).2.2.2.2.2 v).trans (by split_ifs; exacts [(hA x v).symm, (map_zero (Θ x)).symm]))))
  have cw (σ v) : ϖ (u σ v) = u σ (ϖ v) := sub_eq_zero.1 (ai _ fun x => by rw [map_sub, u1, aw, aw, u1]; split_ifs <;> simp)
  refine Exists.elim (Classical.axiomOfChoice fun x => H x k Λ (h2 x k (k1 x).2 Λ).some Y t (k1 x).1 is ((is.2.2 _).2.1.2 sI) et) fun le' pq => ?_
  have fw := l7_t4 t4 p2 (Y := Y) (t := t) (A := A) (u := u) (d := g d) (s := cq (π s) • g s) (ϖ := ϖ) ai sb (fun x σ o => u2 σ o x) (fun x v => by
    obtain ⟨-, b0, -, b1, b2, -⟩ := h x
    refine ⟨Subtype.ext (ti x ((hA x _).trans ((LinearMap.congr_fun b1 v).trans (((hD x _).1.trans (congrArg _ (hA x v))).symm)))), Subtype.ext (ti x ((hA x _).trans ?_)), aw x v⟩
    rw [(hD x _).2, hA, b0, LinearMap.smul_apply, map_smul]; exact congrArg _ (LinearMap.congr_fun b2 v)) pq
  have fu := fw.1
  have w := fw.2.1
  obtain ⟨ι, rfl⟩ := l8_in c is fu ι eq
  have a4 := (q3_holds p _ κ X β a ε _ _ T' p2 ss ac' _ k Λ Y MX c is).2.2.2
  have yi (y : Fin 3) : PadicSections.G.LocalCurveModels.IsInertiaElement₄ (fl ⊥) (i (![1, 1, σ] y)) := by fin_cases y; exacts [i.map_one.symm ▸ q2_one _, i.map_one.symm ▸ q2_one _, sI]
  have bx (y : Fin 3) : IsLatticePreservingMatrix c.lat ι ((cq (π (![1, d, s] y)) • g (![1, d, s] y)).compLeft _) (Y.t (i (![1, 1, σ] y))⁻¹) := sectionNine_lemma2 (a4 _ ((is.2.2 _).2.1.2 (yi y)) _ (o1 y) (aut_apply_eq_of_mem_closure_of_autLiesOver mt (o1 y) (yi y).1 (o2 y)))
    (fun i j => ⟨_, _, N0 y i j, by simpa only [ix.symm_apply_apply] using h5 k (h8 (.inr 1)) Λ c (ix (y, i, j)), ea y i j⟩) (o4 y) fun z j => (o5 y z j).imp fun _ => congrFun
  have bb := @key Λ.E.toSv.Z _ Λ.E.toSv.md Y t (IsLatticePreservingMatrix c.lat ι) et ((is.2.2 _).2.1.2 sI) bx
  refine Exists.elim (hP (j + 1)) fun P hP => ?_
  have co' := l8_co c is lp fl' q8 fu eq (fun x : Fin (j + 1) × Fin (n + 1) => h3 x.2 k Λ (h8 (.inl x.2))) P hP (.of_comp (f := c.U.subtype.compLeft _) ii) cw bb.1 bb.2.1 bb.2.2 w
  choose φ nn n1 cr hc using co'
  choose K K' hK using fun i l => hCJ _ _ _ _ ac'.ff.2.1 ac'.ff.2.1 (cr i l)
  classical
  filter_upwards [ev (Finset.univ.biUnion fun x : _ × _ => K x.1 x.2 ∪ K' x.1 x.2)] with γ ⟨s, e1, e2, e3⟩
  replace hK := fun i l => hK i l _ s s e1 e1 (fun z o => e2 z (Finset.mem_biUnion.2 ⟨(i, l), Finset.mem_univ _, Finset.mem_union_left _ o⟩)) fun z o => e2 z (Finset.mem_biUnion.2 ⟨(i, l), Finset.mem_univ _, Finset.mem_union_right _ o⟩)
  exact (Commute.smul_right_iff₀ (padicCyclotomicCharacter_ne_zero (π γ))).1 (l8_end ii n1 hc hK e3)
end ProPGrothendieck.ProPGrothendieckLemmas.L
