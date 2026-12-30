import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExactnessDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.ScalarCommutant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.Evaluation

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.B (idS idH idM idD commutant_scalar_iff_exists_minor_det_ne_zero norm_coeff_matrix_mul_le id_ext id_am id_dom)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] id_dom
section
variable {A K α : Type} [CommRing A] [IsDomain A] [CommRing K] [IsDomain K] {φ : α → A →+* K}
variable (φ) in
def holdsGenerically (P : Prop) (P' : α → Prop) : Prop := (∀ a, P' a → P) ∧ (P → ∃ d ≠ 0, ∀ a, φ a d ≠ 0 → P' a)
omit [IsDomain K] in
theorem holdsGenerically_and {P Q P' Q'} (a : holdsGenerically φ P P') (b : holdsGenerically φ Q Q') : holdsGenerically φ (P ∧ Q) fun x => P' x ∧ Q' x := ⟨fun x h => ⟨a.1 x h.1, b.1 x h.2⟩, fun h =>
  let ⟨d, d0, hd⟩ := a.2 h.1; let ⟨e, e0, he⟩ := b.2 h.2
  ⟨d * e, mul_ne_zero d0 e0, fun x z => by rw [map_mul] at z; exact ⟨hd x (left_ne_zero_of_mul z), he x (right_ne_zero_of_mul z)⟩⟩⟩
theorem holdsGenerically_forall {ι : Type} [Fintype ι] {P : ι → Prop} {P' : ι → α → Prop} (a : ∀ i, holdsGenerically φ (P i) (P' i)) : holdsGenerically φ (∀ i, P i) fun x => ∀ i, P' i x := ⟨fun x h i => (a i).1 x (h i), fun h => by
  choose d d0 hd using fun i => (a i).2 (h i)
  exact ⟨∏ i, d i, Finset.prod_ne_zero_iff.2 fun i _ => d0 i, fun x z i => hd i x (Finset.prod_ne_zero_iff.1 (map_prod (φ x) _ _ ▸ z) i (Finset.mem_univ i))⟩⟩
omit [IsDomain A] in
theorem holdsGenerically_of_exists_ne_zero {R : Type} [CommRing R] [IsDomain R] {j : A →+* R} (i : Function.Injective j) {Q : Prop} {G : ∀ (S : Type) [CommRing S], (A →+* S) → Prop}
    (a : ∀ (S : Type) [CommRing S] [IsDomain S] g, G S g → Q) (b : Q → ∃ d ≠ 0, ∀ (S : Type) [CommRing S] [IsDomain S] (g : A →+* S), g d ≠ 0 → G S g) : holdsGenerically φ (G R j) fun x => G K (φ x) :=
  ⟨fun _ h => let ⟨_, d0, hd⟩ := b (a _ _ h); hd _ _ ((map_ne_zero_iff j i).2 d0), fun h => let ⟨d, d0, hd⟩ := b (a _ _ h); ⟨d, d0, fun _ => hd _ _⟩⟩
end
theorem cz_du_map_snd (cz' : CornerAlgebra) {R S n : Type} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n] (f : R →+* S) {g : ℕ} (r x y r' x' y' : Fin g ⊕ Fin g → Matrix n n R) (u : ∀ i, IsUnit (r i)) :
    (cz (du (fun i => (r i).map f) fun i => (r' i).map f) (du (fun i => (x i).map f) fun i => (x' i).map f) (du (fun i => (y i).map f) fun i => (y' i).map f)).snd =
      f (cz (du r r') (du x x') (du y y')).snd :=
  congrArg TrivSqZeroExt.snd ((cz' _ n g (du r r') (du x x') (du y y') fun i => (isUnit_iff_isUnit_det _).2 (TrivSqZeroExt.isUnit_iff_isUnit_fst.2
    (((TrivSqZeroExt.fstHom R R R).map_det (du r r' i)).symm ▸ (isUnit_iff_isUnit_det _).1 (u i) : IsUnit (TrivSqZeroExt.fstHom R R R _)))).2.2.1 _ (idD f))
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} {A : Subalgebra ℂ_[p] (PS p σ)}
section
variable {α : Type} [Nonempty α] {t : α → σ → ℂ_[p]} {φ : α → A →ₐ[ℂ_[p]] PS p Empty} (H : ∀ a, idH (t a) A (φ a))
include H
theorem exists_common_lift_of_specializations {ι κ : Type} {x : ι → κ → PS p σ} {x' : α → ι → κ → PS p Empty} (s : ∀ a i k, idS (t a) (x i k) (x' a i k)) :
    ∃ u : ι → κ → A, x = (A.val.toRingHom ∘ u ·) ∧ x' = fun a => ((φ a).toRingHom ∘ u ·) :=
  ⟨fun i k => ⟨x i k, (H (Classical.arbitrary α)).1 _ (s (Classical.arbitrary α) i k).1⟩, rfl, funext₃ fun a i k => id_ext ((s a i k).2.unique ((H a).2 ⟨_, _⟩).2)⟩
theorem holdsGenerically_Xc (xc : ExactnessIsOpenCondition) {b S T : Type} [Fintype b] {U : S → b → PS p σ} {F : T → b → PS p σ} {U' : α → S → b → _} {F' : α → T → b → _} (z : ∀ s t, F t ⬝ᵥ U s = 0) (hu : ∀ a i k, idS (t a) (U i k) (U' a i k))
    (hf : ∀ a i k, idS (t a) (F i k) (F' a i k)) : holdsGenerically (fun a => (φ a).toRingHom) (IsExactOverFractionField U F) fun a => IsExactOverFractionField (U' a) (F' a) := by
  obtain ⟨u, rfl, rfl⟩ := exists_common_lift_of_specializations H hu
  obtain ⟨f, rfl, rfl⟩ := exists_common_lift_of_specializations H hf
  have := xc A b S T u f fun s t => Subtype.ext ((A.val.toRingHom.map_dotProduct _ _).trans (z s t))
  exact holdsGenerically_of_exists_ne_zero (j := A.val.toRingHom) (G := fun _ _ g => IsExactOverFractionField (g ∘ u ·) (g ∘ f ·)) Subtype.val_injective this.1 this.2
theorem holdsGenerically_Ry (cy : RegularMatrixCommutant) [Fintype n] [DecidableEq n] {Y : Matrix n n (PS p σ)} {Y' : α → Matrix n n _} (hu : ∀ a i k, idS (t a) (Y i k) (Y' a i k)) :
    holdsGenerically (fun a => (φ a).toRingHom) (HasIndependentPowers Y) fun a => HasIndependentPowers (Y' a) := by
  obtain ⟨u, rfl, rfl⟩ := exists_common_lift_of_specializations H hu
  exact holdsGenerically_of_exists_ne_zero (j := A.val.toRingHom) (G := fun _ _ g => HasIndependentPowers (Matrix.map u g)) Subtype.val_injective (cy A n u).2 fun h => ((cy A n u).1 h).2.2.2
theorem holdsGenerically_hasScalarCommutant (rp : FamiliesFromGenerators₂) [Finite σ] [Fintype n] [DecidableEq n] [Nonempty n] {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralFamily₂ ρ) {ρ' : α → _} (m : ∀ a, IsSpecialisationAt ρ (t a) (ρ' a)) :
    holdsGenerically (fun a => (φ a).toRingHom) (HasScalarCommutant₃ ρ) fun a => HasScalarCommutant₃ (ρ' a) := by
  refine ⟨fun a => scalarCommutant_of_specialization (H a) rp f (m a), fun s => ?_⟩
  obtain ⟨y, s⟩ := (commutant_scalar_iff_exists_minor_det_ne_zero (Classical.arbitrary n) ρ).1 s
  obtain ⟨u, a, b⟩ := exists_common_lift_of_specializations H (ι := Unit) (κ := Unit) fun a _ _ => (H a).det (M := of fun k j => idM (Classical.arbitrary n) ρ (y k) j) (M' := of fun k j => idM _ (ρ' a) (y k) j) fun _ _ => idS_idM_entries (H a) rp f (m a) _ _ _
  exact ⟨u () (), fun e => s ((congrFun₂ a () ()).trans (congrArg Subtype.val e)), fun x e => (commutant_scalar_iff_exists_minor_det_ne_zero _ (ρ' x)).2 ⟨y, (congrFun₃ b x () ()).trans_ne e⟩⟩
end
theorem holdsGenerically_pt (an : LogarithmConvergenceBounds₂) (rp : FamiliesFromGenerators₂) (cz' : CornerAlgebra) [Finite σ] [Fintype n] [DecidableEq n] [Nonempty n] {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralFamily₂ ρ) (M : MarkedLineFrame X) {D} (d : M.IsFrameDerivationBasis ρ D) (i) {t φ} (h : idH t A φ) {ρ'} (m : IsSpecialisationAt ρ t ρ') :
    ∃ D', M.IsFrameDerivationBasis ρ' D' ∧ (∀ s j, idS t (M.Up ρ s j) (M.Up ρ' s j)) ∧ (∀ s j, idS t (M.WordFrameCoordinate ρ i s j) (M.WordFrameCoordinate ρ' i s j)) ∧ (∀ s j, idS t (M.DerivationBasisEntry D s j) (M.DerivationBasisEntry D' s j)) ∧ ∀ s j, idS t (M.Fd ρ D s j) (M.Fd ρ' D' s j) := by
  have g := fun j => hasAnalyticCoeffBounds_derivation rp f (d j).1 (M := 1 * 1 + 1 * 1) fun x k l I => by
    have b := fun q k l I => ((f k l I).2 q).1
    have e : ∀ c k l I, ‖(Pi.single j.1 (single j.2.1 j.2.2 1) : _ → Matrix n n (PS p σ)) c k l I‖ ≤ 1 := fun c k l I => by
      simp only [Pi.single_apply, apply_ite fun Y : Matrix n n (PS p σ) => Y k l, single_apply, Matrix.zero_apply]
      split_ifs
      exacts [by simpa using b 1 k k I, norm_zero.trans_le zero_le_one, norm_zero.trans_le zero_le_one]
    obtain ⟨c | c, rfl⟩ := M.e.surjective x
    · rw [show D j (X.z _) = _ from ((d j).2 c).2]
      exact (norm_sub_le _ _).trans (add_le_add (norm_coeff_matrix_mul_le (e c) (b _) k l I) (norm_coeff_matrix_mul_le (b _) (e c) k l I))
    · rw [show D j (X.z _) = _ from ((d j).2 c).1]
      exact (norm_coeff_matrix_mul_le (e c) (b _) k l I).trans (by simp)
  choose D' c1 s using fun j => exists_derivation_idS_specialization h rp f m (d j).1 (g j)
  obtain ⟨U, a, b⟩ := exists_rep_subalgebra_common_lift h rp f m
  choose V a1 b1 using fun j => h.mat (s j)
  choose U' a2 b2 using fun w => h.mat (idS_cw_of_analytic_bounds m.1 (hasAnalyticCoeffBounds_rep rp f) (idS_rep_entries rp f m) (ev_ev an w))
  choose V' a3 b3 using fun j w => h.mat (idS_cw_of_analytic_bounds m.1 (g j) (s j) (ev_ev an w))
  refine ⟨D', fun j => ⟨c1 j, fun c => ?_⟩, ?_, fun w j => ?_, fun _ j => s j _ _ _, fun w j => ?_⟩
  · have e : ∀ {S : Type} [CommRing S] (g : A →+* S), (Pi.single j.1 (single j.2.1 j.2.2 1) : _ → Matrix n n S) c = g.mapMatrix ((Pi.single j.1 (single j.2.1 j.2.2 1) : _ → Matrix n n A) c) := fun g => by
      simp only [Pi.single_apply, apply_ite g.mapMatrix, map_zero, RingHom.mapMatrix_apply, map_single, map_one]
    have := (d j).2 c
    rw [a, a1 j, e A.val.toRingHom] at this
    rw [b, b1 j, e φ.toRingHom]
    simp only [← RingHom.mapMatrix_apply, Ring.lie_def, ← map_mul, ← map_sub] at this ⊢
    have i := Matrix.map_injective (m := n) (n := n) (f := A.val.toRingHom) Subtype.val_injective
    exact ⟨congrArg _ (i this.1), congrArg _ (i this.2)⟩
  · rintro ⟨_ | c, k⟩ j <;> simp only [MarkedLineFrame.Up, ← map_pow]
    · exact idS_rep_entries rp f m _ _ _
    · split_ifs
      exacts [idS_rep_entries rp f m _ _ _, by simpa using h.2 0]
  · rw [MarkedLineFrame.WordFrameCoordinate, MarkedLineFrame.WordFrameCoordinate, a2, b2, a, b]
    simp only [← Matrix.map_mul]
    exact h.2 _
  have e := fun {S : Type} [CommRing S] (g : A →+* S) => cz_du_map_snd cz' g (U ∘ M.z) (U' w.1 ∘ M.z) (U' w.2 ∘ M.z) (V j ∘ M.z) (V' j w.1 ∘ M.z) (V' j w.2 ∘ M.z) fun i => (U.toHomUnits _).isUnit
  unfold MarkedLineFrame.Fd MarkedLineFrame.dF
  rw [a2, a2, a3, a3, b2, b2, b3, b3, a, b, a1 j, b1 j]
  exact (e A.val.toRingHom).symm ▸ (e φ.toRingHom).symm ▸ h.2 _
theorem goodnessSpecialisation_of_lemmas : LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → ExactnessIsOpenCondition → RegularMatrixCommutant → CornerAlgebra → GoodInCoordinates → GoodnessSpecialisation := by
  intro an rp xc cy cz' gy p _ X σ n _ _ _ _ ρ f M i
  obtain ⟨A, e, a1, a2⟩ := B.ek.1 p σ
  have k := (rp.2 p X σ n ρ f).2.2.2.2.2
  have : Nonempty {x : _ × _ // IsSpecialisationAt ρ x.1 x.2} := let ⟨r, a, _⟩ := k 0 (by simp); ⟨⟨(0, r), a⟩⟩
  have H : ∀ x : {x : _ × _ // IsSpecialisationAt ρ x.1 x.2}, idH x.1.1 A ((Algebra.ofId _ _).comp (e x.1.1)) := fun x => ⟨fun f => (a1 f).2, fun a => ⟨(a1 _).1 a.2, by
    rw [show (Algebra.ofId _ (PS p Empty)).comp (e _) a 0 = e _ a from id_am (p := p) (σ := Empty) (e _ a)]; exact ((a2 _ x.2.1).1 a).1⟩⟩
  have G : ∀ {τ : Type} [Finite τ] (r : X.Q →* Matrix n n (PS p τ)) D, IsIntegralFamily₂ r → M.IsFrameDerivationBasis r D → (M.Gd r i ↔ HasScalarCommutant₃ (r.comp M.f) ∧ (∀ c, HasIndependentPowers (r (M.x c))) ∧ M.IsExactFramePair r D i (M.Up r)) := fun r D f d =>
    let ⟨_, a, b⟩ := gy p X _ n r f M i; ⟨fun g => ⟨g.1, g.2.1, (b D d).2.2.1 g⟩, fun g => (b D d).2.2.2 _ _ a g.1 g.2.1 g.2.2⟩
  obtain ⟨g1, g2, g3⟩ := gy p X σ n ρ f M i
  choose D d using fun j : Fin M.k × n × n => (g1 (Pi.single j.1 (single j.2.1 j.2.2 1))).exists
  choose D' d' u1 u2 u3 u4 using fun x => holdsGenerically_pt an rp cz' f M d i (H x) x.2
  have z := fun s => ((g3 D d).1 _).2.2 (g2 s)
  have O := holdsGenerically_and (holdsGenerically_hasScalarCommutant H rp (ρ := ρ.comp M.f) (fun k l I => ⟨(f k l I).1.comp M.con.2.1, fun _ => (f k l I).2 _⟩) (ρ' := fun x => x.1.2.comp M.f) fun x => ⟨x.2.1, fun _ => x.2.2 _⟩)
    (holdsGenerically_and (holdsGenerically_forall fun c => holdsGenerically_Ry H cy fun x => idS_rep_entries rp f x.2 (M.x c)) (holdsGenerically_and
      (holdsGenerically_Xc H xc (F := Sum.elim (M.DerivationBasisEntry D) (M.Fd ρ D)) (F' := fun x => Sum.elim (M.DerivationBasisEntry (D' x)) (M.Fd x.1.2 (D' x))) (fun s => Sum.rec (z s).1 (z s).2) u1 fun x => Sum.rec (u3 x) (u4 x))
      (holdsGenerically_Xc H xc (U := Sum.elim (M.Up ρ) (M.WordFrameCoordinate ρ i)) (U' := fun x => Sum.elim (M.Up x.1.2) (M.WordFrameCoordinate x.1.2 i)) (Sum.rec (fun s => (z s).1) fun w a => (g3 D d).2.1 a w) (fun x => Sum.rec (u1 x) (u2 x)) u3)))
  refine ⟨fun t ρ' m g => (G ρ D f d).2 (O.1 ⟨(t, ρ'), m⟩ ((G ρ' _ ?_ (d' ⟨(t, ρ'), m⟩)).1 g)), fun g => ?_⟩
  · obtain ⟨r, a, b⟩ := k t m.1
    rwa [show ρ' = r from MonoidHom.ext fun q => Matrix.ext fun k l => id_ext ((m.2 q k l).unique (a.2 q k l))]
  obtain ⟨c, c0, hc⟩ := O.2 ((G ρ D f d).1 g)
  obtain ⟨s, s1, s2⟩ := ((a2 0 (by simp)).1 c).2.2 c0 1 one_pos
  obtain ⟨r, a, b⟩ := k s fun i => (s1 i).2
  exact ⟨s, r, a, (G r _ b (d' ⟨(s, r), a⟩)).2 (hc ⟨(s, r), a⟩ fun z => s2 ((id_am (p := p) (σ := Empty) (e s c)).symm.trans (congrFun z 0)))⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
