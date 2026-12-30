import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.DerivationBound

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} (t : σ → ℂ_[p])
def idS (f : PS p σ) (f' : PS p Empty) : Prop := ConvergesOnOpenPolydisc₄ f ∧ HasSum (fun I : σ →₀ ℕ => f I * I.prod fun i m => t i ^ m) (f' 0)
def idH (A : Subalgebra ℂ_[p] (PS p σ)) (φ : A →ₐ[ℂ_[p]] PS p Empty) : Prop := (∀ f, ConvergesOnOpenPolydisc₄ f → f ∈ A) ∧ ∀ a : A, idS t a (φ a)
variable {t}
theorem id_dom : IsDomain (PS p σ) := NoZeroDivisors.to_isDomain _
attribute [local instance] id_dom
theorem id_am (c : ℂ_[p]) : algebraMap ℂ_[p] (PS p σ) c 0 = c := MvPowerSeries.coeff_zero_C (σ := σ) c
theorem id_ext {f g : PS p Empty} (h : f 0 = g 0) : f = g := funext fun I => Subsingleton.elim 0 I ▸ h
theorem id_ne {f f'} (h : idS t f f') (a : f' ≠ 0) : f ≠ 0 := by
  rintro rfl
  exact a (id_ext (h.2.unique (by convert hasSum_zero using 2; exacts [zero_mul _, rfl])))
theorem id_fld : IsField (PS p Empty) := ⟨exists_pair_ne _, mul_comm, fun {_} h => (MvPowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit fun e => h (id_ext e))).exists_right_inv⟩
theorem operator_entries_specialise [Finite σ] [Fintype n] [DecidableEq n] (ht : ∀ i, ‖t i‖ < 1) {D : X.Q → Matrix n n (PS p σ)} {D' : X.Q → Matrix n n (PS p Empty)} (g : ∀ k l, idG fun q => D q k l) (s : ∀ q k l, idS t (D q k l) (D' q k l)) {T} (o : EvOp T) (q k l) :
    idS t (cw T D q k l) (cw T D' q k l) := ⟨((g k l).op o).gw q, (id_key (g k l) ht fun q => (s q k l).2).2 T o q⟩
variable {A : Subalgebra ℂ_[p] (PS p σ)} {φ : A →ₐ[ℂ_[p]] PS p Empty} (h : idH t A φ)
include h
theorem idH.ex {f f'} (s : idS t f f') : ∃ a : A, a = f ∧ φ a = f' := ⟨⟨f, h.1 f s.1⟩, rfl, id_ext ((h.2 _).2.unique s.2)⟩
theorem idH.mul {f f' g g'} (a : idS t f f') (b : idS t g g') : idS t (f * g) (f' * g') := by
  obtain ⟨x, rfl, rfl⟩ := h.ex a
  obtain ⟨y, rfl, rfl⟩ := h.ex b
  rw [← map_mul]; exact h.2 (x * y)
theorem idH.mat {ι : Type} {M : ι → Matrix n n (PS p σ)} {M' : ι → Matrix n n (PS p Empty)} (s : ∀ i k l, idS t (M i k l) (M' i k l)) :
    ∃ U : ι → Matrix n n A, M = (fun i => (U i).map A.val.toRingHom) ∧ M' = fun i => (U i).map φ.toRingHom := by
  choose U a b using fun i k l => h.ex (s i k l)
  exact ⟨U, funext₃ fun i k l => (a i k l).symm, funext₃ fun i k l => (b i k l).symm⟩
variable [Fintype n] [DecidableEq n]
theorem idH.det {M : Matrix n n (PS p σ)} {M' : Matrix n n (PS p Empty)} (s : ∀ k l, idS t (M k l) (M' k l)) : idS t M.det M'.det := by
  obtain ⟨U, a, b⟩ := h.mat (ι := Unit) fun _ => s
  rw [show M = _ from congrFun a (), show M' = _ from congrFun b (), ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det]
  exact h.2 _
variable [Finite σ] [Nonempty n] (an : LogarithmConvergenceBounds) (rp : FamiliesDerivationsFromGenerators) {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralResiduallyTrivial ρ) {ρ' : X.Q →* Matrix n n (PS p Empty)} (m : IsSpecializationAt ρ t ρ')
include rp f m
omit h in
theorem id_at (q k l) : idS t (ρ q k l) (ρ' q k l) := ⟨(id_g0 rp f k l).gw q, m.2 q k l⟩
theorem idH.hom : ∃ U : X.Q →* Matrix n n A, ⇑ρ = (fun i => (U i).map A.val.toRingHom) ∧ ⇑ρ' = fun i => (U i).map φ.toRingHom := by
  obtain ⟨U, a, b⟩ := h.mat (id_at rp f m)
  have i := Matrix.map_injective (m := n) (n := n) (f := A.val.toRingHom) Subtype.val_injective
  have a' := congrFun a
  exact ⟨⟨⟨U, i ((a' 1).symm.trans ((map_one ρ).trans (map_one A.val.toRingHom.mapMatrix).symm))⟩, fun x y => i (by beta_reduce; rw [Matrix.map_mul, ← a', ← a', ← a', map_mul])⟩, a, b⟩
theorem idH.mn (o s j) : idS t (idM o ρ s j) (idM o ρ' s j) := by
  obtain ⟨U, a, b⟩ := h.hom rp f m
  have e : ∀ {S : Type} [CommRing S] (g : A →+* S), idM o (fun i => (U i).map g) s j = g (idM o U s j) := fun g => by
    have : (single j.1 j.2 1 : Matrix n n _) = (single j.1 j.2 1).map g := by rw [map_single, map_one]
    cases s
    · exact congrFun (congrFun this o) o
    · simp only [idM]
      rw [this, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.sub_apply, Matrix.sub_apply, map_sub]; rfl
  rw [a, b, e, e]; exact h.2 _
theorem idH.de {D} (d : De ρ D) (g : ∀ k l, idG fun q => D q k l) : ∃ D', De ρ' D' ∧ ∀ q k l, idS t (D q k l) (D' q k l) := by
  obtain ⟨U, a, b⟩ := h.hom rp f m
  let V : X.Q → Matrix n n A := fun q => of fun k l => ⟨D q k l, h.1 _ ((g k l).gw q)⟩
  refine ⟨fun q => (V q).map φ.toRingHom, ⟨fun k l I => Subsingleton.elim 0 I ▸ (id_key (g k l) m.1 fun q => (h.2 (V q k l)).2).1, fun x y => ?_⟩, fun q k l => h.2 (V q k l)⟩
  have : V (x * y) = V x * U y + U x * V y := Matrix.map_injective (f := A.val.toRingHom) Subtype.val_injective (by
    beta_reduce; rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, ← congrFun a x, ← congrFun a y]; exact d.2 x y)
  beta_reduce; rw [this, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, b]
theorem idH.up (lk : LinearisedRelationProperties) (f' : IsIntegralResiduallyTrivial ρ') (sc : HasScalarCommutant₂ ρ') {D'} (d : De ρ' D') : ∃ D, De ρ D ∧ (∀ k l, idG fun q => D q k l) ∧ ∀ q k l, idS t (D q k l) (D' q k l) := by
  obtain ⟨U, a, b⟩ := h.hom rp f m
  let O := (M.s3O p σ).comap A.val.toRingHom
  let i : O →+* PS p σ := A.val.toRingHom.comp O.subtype
  let j : O →+* PS p Empty := φ.toRingHom.comp O.subtype
  have ii := Matrix.map_injective (m := n) (n := n) (f := O.subtype) Subtype.val_injective
  let V0 : X.Q → Matrix n n O := fun q => of fun k l => ⟨U q k l, fun I => by have := ((f k l I).2 q).1; rwa [a] at this⟩
  let V : X.Q →* Matrix n n O := ⟨⟨V0, ii ((map_one U).trans (map_one O.subtype.mapMatrix).symm)⟩, fun x y => ii (by beta_reduce; rw [Matrix.map_mul]; exact map_mul U x y)⟩
  have K : ∀ {S : Type} [CommRing S] (r : X.Q →* Matrix n n S), rel (r.toHomUnits ∘ X.a) (r.toHomUnits ∘ X.b) = 1 ∧ vl (r.toHomUnits ∘ X.a) (r.toHomUnits ∘ X.b) = r ∘ X.z := fun r =>
    ⟨by rw [← ProSigmaSurfaceGroups.map_surfaceRel, X.sf.2.1, map_one], funext (by rintro (_ | _) <;> rfl)⟩
  have l := lk _ n _ (V.toHomUnits ∘ X.a) (V.toHomUnits ∘ X.b)
  have l0 := lk _ n _ (ρ'.toHomUnits ∘ X.a) (ρ'.toHomUnits ∘ X.b)
  have l1 := lk _ n _ (ρ.toHomUnits ∘ X.a) (ρ.toHomUnits ∘ X.b)
  have k0 := l0.2.2.2.2.2 (K ρ').1
  have k1 := (l1.2.2.2.2.2 (K ρ).1).1
  rw [(K _).2] at k0 k1
  obtain ⟨u, u0, η, e1, e2⟩ := id_lift (Classical.arbitrary n) j _ _ l.1 l0.1 l.2.1 (l.2.2.1 _ j _ _ fun x => by rw [(K _).2, (K _).2, b]; rfl) (k0.2 id_fld (id_gen f' sc)) (fun ξ => by
    obtain ⟨u, u0, u1⟩ := NormedField.exists_norm_lt ℂ_[p] (r := (‖fun x k l => ξ x k l 0‖ + 1)⁻¹) (by positivity)
    refine ⟨algebraMap _ _ u, (map_ne_zero _).2 (norm_pos_iff.1 u0), fun x => of fun k l => ⟨algebraMap _ _ (u * ξ x k l 0), fun I => ?_⟩, funext₃ fun x k l => (φ.commutes _).trans ?_⟩
    · change ‖MvPowerSeries.coeff I (MvPowerSeries.C (u * ξ x k l 0))‖ ≤ 1
      classical
      rw [MvPowerSeries.coeff_C]
      split_ifs
      · rw [norm_mul, ← inv_mul_cancel₀ (a := ‖fun x k l => ξ x k l 0‖ + 1) (by positivity)]
        exact mul_le_mul u1.le ((norm_le_pi_norm _ l).trans ((norm_le_pi_norm (fun k l => ξ x k l 0) k).trans ((norm_le_pi_norm (fun x k l => ξ x k l 0) x).trans (by simp)))) (norm_nonneg _) (by positivity)
      · simp
    · rw [map_mul]; exact congrArg _ (id_ext (id_am _))) (D' ∘ X.z)
    ((k0.1 _).2 (((rp.2 p X _ n ρ' f').2.2.2.2 _).1 ⟨D', ⟨d, rfl⟩, fun E e => isContinuousDerivation_ext_generators e.1 d e.2⟩))
  obtain ⟨D, ⟨d1, d2⟩, -⟩ := ((rp.2 p X _ n ρ f).2.2.2.2 (algebraMap _ (PS p σ) (u 0)⁻¹ • fun x => (η x).map i)).2 ((k1 _).1 (by
    rw [l1.1.2, l.2.2.1 _ i _ _ fun x => by rw [(K _).2, (K _).2, a]; rfl, e1]; simp))
  have d3 : ∀ x k l, D (X.z x) k l = ((u 0)⁻¹ • (η x k l).1 : A) := fun x k l => (congrFun (congrFun (congrFun d2 x) k) l).trans (Algebra.smul_def _ _).symm
  have g := id_g1 rp f d1 (M := ‖(u 0)⁻¹‖) fun x k l I => by
    rw [d3]; exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ((η x k l).2 I))
  obtain ⟨E, c1, c2⟩ := h.de rp f m d1 g
  obtain rfl : E = D' := isContinuousDerivation_ext_generators c1 d (funext₃ fun x k l => by
    obtain ⟨y, y1, y2⟩ := h.ex (c2 (X.z x) k l)
    obtain rfl := Subtype.ext (y1.trans (d3 x k l))
    refine y2.symm.trans ?_
    rw [map_smul, show φ (η x k l).1 = u * (D' ∘ X.z) x k l from congrFun (congrFun (congrFun e2 x) k) l]
    refine id_ext ?_
    change (u 0)⁻¹ * MvPowerSeries.constantCoeff (u * (D' ∘ X.z) x k l) = _
    rw [map_mul]; exact inv_mul_cancel_left₀ (fun e => u0 (id_ext e)) _)
  exact ⟨D, d1, g, c2⟩
include an
theorem idH.df (ck : CupProductAlgebra) {D D'} (g : ∀ k l, idG fun q => D q k l) (s : ∀ q k l, idS t (D q k l) (D' q k l)) (w w') : idS t (dF ρ w w' D) (dF ρ' w w' D') := by
  obtain ⟨U, a, b⟩ := h.hom rp f m
  obtain ⟨V, a1, b1⟩ := h.mat s
  choose U' a2 b2 using fun w => h.mat (operator_entries_specialise m.1 (id_g0 rp f) (id_at rp f m) (ev_ev an w))
  choose V' a3 b3 using fun w => h.mat (operator_entries_specialise m.1 g s (ev_ev an w))
  have e := fun {S : Type} [CommRing S] (g : A →+* S) => id_cup ck g (U ∘ X.z) (U' w ∘ X.z) (U' w' ∘ X.z) (V ∘ X.z) (V' w ∘ X.z) (V' w' ∘ X.z) fun i => (U.toHomUnits _).isUnit
  unfold dF
  rw [a2, a2, a3, a3, b2, b2, b3, b3, a, b, a1, b1]
  exact (e A.val.toRingHom).symm ▸ (e φ.toRingHom).symm ▸ h.2 _
theorem idH.v : (∀ a b x k l, idS t ((single a b 1 * ρ (X.z x) - ρ (X.z x) * single a b 1 : Matrix n n _) k l) ((single a b 1 * ρ' (X.z x) - ρ' (X.z x) * single a b 1 : Matrix n n _) k l)) ∧
    (∀ a x k l, idS t ((Pi.single a (ρ (X.z a)) : X.I → _) x k l) ((Pi.single a (ρ' (X.z a)) : X.I → _) x k l)) ∧ ∀ w x k l, idS t ((cw (ev w) ρ ∘ X.z) x k l) ((cw (ev w) ρ' ∘ X.z) x k l) := by
  refine ⟨fun a b x k l => h.mn rp f m a (some (X.z x, k, l)) (a, b), fun a x k l => ?_, fun w x => operator_entries_specialise m.1 (id_g0 rp f) (id_at rp f m) (ev_ev an w) _⟩
  by_cases e : x = a
  · subst e; rw [Pi.single_eq_same, Pi.single_eq_same]; exact id_at rp f m _ k l
  · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e]; simpa using h.2 0
omit an in
theorem idH.sc (s : HasScalarCommutant₂ ρ') : HasScalarCommutant₂ ρ :=
  let ⟨u, a⟩ := (commutant_scalar_iff_exists_minor_det_ne_zero (Classical.arbitrary n) ρ').1 s; (commutant_scalar_iff_exists_minor_det_ne_zero _ ρ).2 ⟨u, id_ne (h.det fun _ _ => h.mn rp f m _ _ _) a⟩
theorem idH.gm (lk : LinearisedRelationProperties) (ck : CupProductAlgebra) (f' : IsIntegralResiduallyTrivial ρ') {i} (g : HasTwoMinors True ρ' i) : HasTwoMinors False ρ i := by
  obtain ⟨s, ⟨D', w, w', a1, a2⟩, v', u, b1, b2⟩ := g
  choose D c1 c2 c3 using fun j => h.up rp f m lk f' s (a1 j).1
  obtain ⟨v1, v2, v3⟩ := h.v an rp f m
  have : ∀ j, ∃ v : X.I → Matrix n n (PS p σ), (∀ x k l, idS t (v x k l) (v' j x k l)) ∧ ((∃ k l, ∀ m, v m = single k l 1 * ρ (X.z m) - ρ (X.z m) * single k l 1) ∨
      (∃ k, v = Pi.single k (ρ (X.z k))) ∨ ∃ w, HasLeadingTerm₃ w i 0 ∧ v = cw (ev w) ρ ∘ X.z) := fun j => by
    obtain ⟨a, b, e⟩ | ⟨a, e⟩ | ⟨a, b, e⟩ := b2 j
    exacts [⟨_, fun x => e x ▸ v1 a b x, .inl ⟨a, b, fun _ => rfl⟩⟩, ⟨_, e ▸ v2 a, .inr (.inl ⟨a, rfl⟩)⟩, ⟨_, e ▸ v3 a, .inr (.inr ⟨a, b, rfl⟩)⟩]
  choose v d1 d2 using this
  exact ⟨h.sc rp f m s, ⟨D, w, w', fun j => ⟨c1 j, False.elim⟩, id_ne (h.det fun k j => h.df an rp f m ck (c2 j) (c3 j) _ _) a2⟩, v, u, id_ne (h.det fun k j => d1 j _ _ _) b1, d2⟩
omit h m in
theorem id_down (ck : CupProductAlgebra) {i} (g : HasTwoMinors True ρ i) : ∃ d ≠ 0, ∀ t ρ' (φ : A →ₐ[ℂ_[p]] PS p Empty), idH t A φ → IsSpecializationAt ρ t ρ' → ∃ d', idS t d d' ∧ (d' ≠ 0 → HasTwoMinors False ρ' i) := by
  obtain ⟨s, ⟨D, w, w', a1, a2⟩, v, u, b1, b2⟩ := g
  obtain ⟨y, s⟩ := (commutant_scalar_iff_exists_minor_det_ne_zero (Classical.arbitrary n) ρ).1 s
  refine ⟨_, mul_ne_zero s (mul_ne_zero a2 b1), fun t ρ' φ h m => ?_⟩
  have c2 := fun j => id_g1 rp f (a1 j).1 ((a1 j).2 trivial)
  choose D' c1 c3 using fun j => h.de rp f m (a1 j).1 (c2 j)
  obtain ⟨v1, v2, v3⟩ := h.v an rp f m
  have : ∀ j, ∃ v' : X.I → Matrix n n (PS p Empty), (∀ x k l, idS t (v j x k l) (v' x k l)) ∧ ((∃ k l, ∀ m, v' m = single k l 1 * ρ' (X.z m) - ρ' (X.z m) * single k l 1) ∨
      (∃ k, v' = Pi.single k (ρ' (X.z k))) ∨ ∃ w, HasLeadingTerm₃ w i 0 ∧ v' = cw (ev w) ρ' ∘ X.z) := fun j => by
    obtain ⟨a, b, e⟩ | ⟨a, e⟩ | ⟨a, b, e⟩ := b2 j
    exacts [⟨_, fun x => e x ▸ v1 a b x, .inl ⟨a, b, fun _ => rfl⟩⟩, ⟨_, e ▸ v2 a, .inr (.inl ⟨a, rfl⟩)⟩, ⟨_, e ▸ v3 a, .inr (.inr ⟨a, b, rfl⟩)⟩]
  choose v' d1 d2 using this
  refine ⟨_, h.mul (h.det (M' := of fun k j => idM _ ρ' (y k) j) fun _ _ => h.mn rp f m _ _ _) (h.mul (h.det (M' := of fun k j => dF ρ' (w k) (w' k) (D' j)) fun k j => h.df an rp f m ck (c2 j) (c3 j) _ _)
    (h.det (M' := of fun k j => v' j (u k).1 (u k).2.1 (u k).2.2) fun k j => d1 j _ _ _)), fun e => ?_⟩
  exact ⟨(commutant_scalar_iff_exists_minor_det_ne_zero _ ρ').2 ⟨y, left_ne_zero_of_mul e⟩, ⟨D', w, w', fun j => ⟨c1 j, False.elim⟩, left_ne_zero_of_mul (right_ne_zero_of_mul e)⟩, v', u, right_ne_zero_of_mul (right_ne_zero_of_mul e), d2⟩
end
theorem id_of' (an : LogarithmConvergenceBounds) (rp : FamiliesDerivationsFromGenerators) (ek : PowerSeriesEvaluationSubalgebra) (lk : LinearisedRelationProperties) (ck : CupProductAlgebra) (gc : GoodnessMinorCriterion) (cj : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    (ρ ρ' : X.Q →* Matrix n n (PS p Empty)) i, IsIntegralResiduallyTrivial ρ → IsIntegralResiduallyTrivial ρ' → AreConjugateRepresentations ρ ρ' → Gd ρ i → Gd ρ' i) : IntegralFamilyIdentityPrinciple := by
  intro p _ X σ n _ _ _ _ ρ f
  have k := ek.2 p X σ n ρ f
  refine ⟨k, fun t ρ' m => ?_⟩
  obtain ⟨A, e, a1, a2⟩ := ek.1 p σ
  have H : ∀ t : σ → ℂ_[p], (∀ i, ‖t i‖ < 1) → idH t A ((Algebra.ofId _ _).comp (e t)) := fun t ht => ⟨fun f => (a1 f).2, fun a => ⟨(a1 _).1 a.2, by
    rw [show (Algebra.ofId _ (PS p Empty)).comp (e t) a 0 = e t a from id_am (p := p) (σ := Empty) (e t a)]; exact ((a2 t ht).1 a).1⟩⟩
  have f' : IsIntegralResiduallyTrivial ρ' := by
    obtain ⟨r, a, b⟩ := k t m.1
    rwa [show ρ' = r from MonoidHom.ext fun q => Matrix.ext fun k l => id_ext ((m.2 q k l).unique (a.2 q k l))]
  refine ⟨(H t m.1).sc rp f m, fun i => ⟨fun g => (gc p X σ n ρ f i).2 ((H t m.1).gm an rp f m lk ck f' ((gc p X _ n ρ' f' i).1 g)), fun g η hη => ?_, fun ρ'' f'' => cj p X n ρ' ρ'' i f' f''⟩⟩
  obtain ⟨d, d0, hd⟩ := id_down (A := A) an rp f ck ((gc p X σ n ρ f i).1 g)
  obtain ⟨_, ⟨dA, -⟩, -⟩ := hd t ρ' _ (H t m.1) m
  let U : X.I × n × n → A := fun x => ⟨ρ (X.z x.1) x.2.1 x.2.2, (a1 _).2 ((id_g0 rp f _ _).gw _)⟩
  choose ε e0 e1 using fun x => ((a2 t m.1).1 (U x)).2.1 η hη
  obtain ⟨δ, b1, b2⟩ := ((eventually_all.2 fun x => Ioc_mem_nhdsGT (e0 x)).and self_mem_nhdsWithin).exists
  obtain ⟨s, s1, s2⟩ := ((a2 t m.1).1 ⟨d, (a1 d).2 dA⟩).2.2 (fun e => d0 (congrArg Subtype.val e)) δ b2
  obtain ⟨r, r1, r2⟩ := k s fun i => (s1 i).2
  obtain ⟨d', c1, c2⟩ := hd s r _ (H s r1.1) r1
  refine ⟨s, r, r1, (gc p X _ n r r2 i).2 (c2 fun z => s2 ((((a2 s r1.1).1 ⟨d, (a1 d).2 dA⟩).1.unique c1.2).trans (congrFun z 0))), fun x k l => ?_⟩
  have := e1 (x, k, l) s fun i => (s1 i).1.trans (b1 _).2
  rw [((a2 s r1.1).1 (U (x, k, l))).1.unique (r1.2 (X.z x) k l), ((a2 t m.1).1 (U (x, k, l))).1.unique (m.2 (X.z x) k l)] at this
  exact this
end ProPGrothendieck.SurfaceGroupOuterActions.B
