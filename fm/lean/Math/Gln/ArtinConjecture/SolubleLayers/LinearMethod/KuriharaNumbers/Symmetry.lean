import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.Main
noncomputable section
namespace ArtinSoluble.L.KuriharaNumbers.Sym
open Function PowerSeries
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L : LimitField p} [B.Over L.toSubgroup]
  {Λ R ι G : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [CommGroup G]
  {θ : Sys B L Λ} {T : KuriharaLevel L} {Q Q' : ι → Marked p} {x : BoundaryTwist B L Λ R} {s : ℤ}

theorem deform [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {g : ι → G} (hg : IsFreeFamily p g) (f : E.𝔸 Λ →+* R) (b : ι → R) :
    ∃ F : E.𝔸 Λ →+* PowerSeries R, (∀ r, constantCoeff (F r) = f r) ∧
      (∀ a, F (algebraMap _ _ (algebraMap Λ (Iwasawa Λ G) a)) = PowerSeries.C (f (algebraMap _ _ (algebraMap Λ (Iwasawa Λ G) a)))) ∧
      ∀ i, F (algebraMap _ _ (Iwasawa.of Λ (g i))) = PowerSeries.C (f (algebraMap _ _ (Iwasawa.of Λ (g i)))) * (1 + PowerSeries.C (b i) * X) := by
  simp only [← IsScalarTower.algebraMap_apply]
  exact Lead.exists_deformation hg f (fun i => (PowerSeries.C (b i) * X : PowerSeries R)) fun i => (by simp : constantCoeff (PowerSeries.C (b i) * X) = 0)

theorem exists_arc (h : System.IsFree L.toSubgroup T.S Q) (le : x.T ≤ T) (mem : ∀ i, (Q i).w ∈ T.S) (a b : ι → R) : ∃ f, x.IsArc ⟨T, f⟩ Q a b := by
  obtain ⟨F, F1, F2, F3⟩ := deform h (x.f.comp (lower le)) (Sum.elim a (-b))
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr] at F3
  exact ⟨F, le, mem, F1, by simp [BoundaryTwist.iwasawaTwist, F1], by simp [BoundaryTwist.iwasawaTwist, F2], by simp [BoundaryTwist.iwasawaTwist, F3.1], by simp [BoundaryTwist.iwasawaTwist, F3.2]⟩

theorem coeff_zpow (hs : s = 1 ∨ s = -1) (F : G →* R⟦X⟧) {a : G} {z : R} (h : coeff 1 (F a) = -(constantCoeff (F a) * z)) :
    coeff 1 (F (a ^ s)) = -(constantCoeff (F (a ^ s)) * (z * s)) := by
  rcases hs with rfl | rfl
  · simpa using h
  have e : F a * F a⁻¹ = 1 := by rw [← map_mul]; simp
  have e0 := congrArg constantCoeff e
  have e1 := congrArg (coeff 1) e
  simp [coeff_one_mul, h] at e0 e1 ⊢
  linear_combination constantCoeff (F a⁻¹) * e1 - (coeff 1 (F a⁻¹) - constantCoeff (F a⁻¹) * z) * e0

theorem through_of_raise {le : x.T ≤ T} (h : θ.Through (x.raise le) Q) (n : θ.NormRel x.T.S) (r : θ.base.KuriharaRichHypotheses x.T.S x.iwasawaTwist) : θ.Through x Q := by
  have k := h.base
  rw [BoundaryExpansions.iw_raise_eq_comp_lower] at k
  exact ⟨n, r, k.deep, fun i m => k.notMem i (le m), k.inj, by simpa using k.root, by simpa using k.simple⟩

variable (θ x Q T) in
structure Computes : Prop where
  le : x.T ≤ T
  mem : ∀ i, (Q i).w ∈ T.S
  free : System.IsFree L.toSubgroup T.S Q
  unit : IsUnit (θ.eul x (T.S \ (x.T.S ∪ ⋃ i, (Q i).w.prime L)))

theorem Computes.transport (c : Computes θ T Q x) (h : θ.Through x Q) (h' : θ.Through x Q') (u : IsUnit (θ.val x)) (m : ∀ i, (Q' i).w ∈ T.S)
    {γ} {k : (Fam.edge B L T.S).IsHom (Fam.edge B L T.S) γ} (sym : Associated (θ.meas T) (Edge.map k (.id Λ) (θ.meas T))) (hs : s = 1 ∨ s = -1)
    (fix : ∀ r, x.f (lower c.le (Edge.map k (.id Λ) r)) = x.f (lower c.le r))
    (τ : ∀ i, γ (cl L.toSubgroup T.S (Q' i).τ) = cl L.toSubgroup T.S (Q i).τ)
    (φ : ∀ i, γ (cl L.toSubgroup T.S (Q' i).φ) = cl L.toSubgroup T.S (Q i).φ ^ s) (J) :
    θ.poly x Q' J = s ^ J.card * θ.poly x Q J := by
  have arc {f a b} (A : x.IsArc ⟨T, f⟩ Q a b) : x.IsArc ⟨T, f.comp (Edge.map k (.id Λ))⟩ Q' (fun i => a i * 1) fun i => b i * s := by
    have c0 (r) := (A.const _).trans (fix r)
    refine ⟨c.le, m, c0, ?_⟩
    have c1 (r) : (BoundaryTwist.iwasawaTwist ⟨T, f.comp (Edge.map k (.id Λ))⟩ r).constantCoeff = x.iwasawaTwist (System.lower L.toSubgroup Λ (BoundaryExpansions.sub c.le) r) :=
      (c0 _).trans (congrArg x.f (BoundaryExpansions.lower_alg c.le r))
    have e (r) : BoundaryTwist.iwasawaTwist ⟨T, f.comp (Edge.map k (.id Λ))⟩ r = BoundaryTwist.iwasawaTwist ⟨T, f⟩ (Iwasawa.push Λ γ r) := by simp [BoundaryTwist.iwasawaTwist]
    have A : System.IsArc Q x.iwasawaTwist (BoundaryExpansions.sub c.le) (BoundaryTwist.iwasawaTwist ⟨T, f⟩) a b := A.arc
    generalize BoundaryTwist.iwasawaTwist ⟨T, f.comp (Edge.map k (.id Λ))⟩ = F' at *
    generalize BoundaryTwist.iwasawaTwist ⟨T, f⟩ = F at *
    refine ⟨c1, fun a => by rw [e, AlgHom.commutes, A.alg], fun i => ?_, fun i => ?_⟩ <;>
      rw [← System.lower_of (BoundaryExpansions.sub c.le), ← c1, e, Iwasawa.push_of]
    · rw [τ, A.const, System.lower_of, A.tau, mul_one]
    · rw [φ]
      exact coeff_zpow hs (F.toMonoidHom.comp (Iwasawa.of Λ)) ((A.phi i).trans (by rw [← System.lower_of (BoundaryExpansions.sub c.le), ← A.const]; rfl))
  obtain ⟨v, hv⟩ := sym
  obtain ⟨U, V, hU, key⟩ : ∃ U V : R, IsUnit U ∧ ∀ J, U * θ.kurihara₂ x Q J = V * (θ.kurihara₂ x Q' J * s ^ Jᶜ.card) := by
    refine ⟨_, θ.eul x (T.S \ (x.T.S ∪ ⋃ i, (Q' i).w.prime L)) * ∏ i, θ.cof x (Q' i),
      (c.unit.mul (BoundaryExpansions.cof_unit h .univ)).mul ((v.isUnit.map (lower c.le)).map x.f), fun J => ?_⟩
    obtain ⟨f, A⟩ := exists_arc c.free c.le c.mem (fun i => if i ∈ J then 1 else 0) fun i => if i ∈ J then 0 else 1
    have a := Expansion.Lead.mul (h.val_arc A) (.zero (f v))
    rw [Sys.val, ← f.map_mul, hv] at a
    have := a.unique (h'.val_arc (arc A))
    rw [Expansion.form_mul, Expansion.form_indicator, Expansion.form_indicator, A.const] at this
    simp only [Expansion.mono, Finset.prod_const, one_pow] at this
    linear_combination this
  have e := key ∅
  rw [h.kuriharaNumber_empty, h'.kuriharaNumber_empty, Finset.compl_empty, Finset.card_univ, ← J.card_add_card_compl] at e
  have e : U = V * s ^ (J.card + Jᶜ.card) := u.mul_left_cancel (by linear_combination e)
  rw [Sys.poly, Sys.poly, mul_left_comm]
  exact congrArg _ (hU.mul_left_cancel (by linear_combination θ.kurihara₂ x Q' J * e - (s : R) ^ J.card * key J))

end ArtinSoluble.L.KuriharaNumbers.Sym
