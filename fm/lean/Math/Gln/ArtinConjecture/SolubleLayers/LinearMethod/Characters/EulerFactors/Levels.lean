import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.ZetaForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.CriticalPoints
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Directions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DistinctLeadingPrimes
noncomputable section
namespace ArtinSoluble.L.CharacterCase.CharacterEulerFactors
open C C.Mix Filter
open Iwasawa (of IsPrimitive)
open System (zpFinite)
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))} {F G : P.Form W T} {x y r : Iwasawa W (Cl K.toSubgroup T)} {χ : Z.Twist K}

theorem group_induction {X : Type} (E : ∀ (H : Type) [CommGroup H], (X → H) → Prop)
    (map : ∀ {H H' : Type} [CommGroup H] [CommGroup H'] (e : H →* H') {f}, E H f → E H' fun x => e (f x))
    (pi : ∀ {ι : Type} [Fintype ι] {H : ι → Type} [∀ i, CommGroup (H i)] (f : X → ∀ i, H i), (∀ i, E _ (f · i)) → E _ f)
    {H : Type} [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] (f : X → H) (zp : ∀ l : H →ₜ* Multiplicative ℤ_[p], E _ (l ∘ f))
    (zm : ∀ n (l : H →ₜ* Multiplicative (ZMod (p ^ n))), E _ (l ∘ f)) : E H f := by
  obtain ⟨n, e, -⟩ := IsFiniteZpModule.exists_equiv (p := p) (G := H)
  obtain ⟨ι, _, m, hm, ⟨q⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite (CommGroup.torsion H)
  have a := pi (fun x => q (e (f x)).1) fun i => by
    have : NeZero (m i) := ⟨(hm i).ne_bot⟩
    let l := (Pi.evalMonoidHom _ i).comp q.toMonoidHom
    obtain ⟨k, h⟩ := IsPGroup.iff_card.1 (IsPGroup.of_surjective (p := p) (fun g => (IsFiniteZpModule.exists_pow_eq_one g.2).imp fun _ h => Subtype.ext h) l
      ((Function.surjective_eval i).comp q.surjective))
    have z := zm k
    rw [← show m i = p ^ k by simpa using h] at z
    exact z (.comp ⟨l, continuous_of_discreteTopology⟩ (.comp (.fst _ _) ⟨e.toMonoidHom, e.continuous⟩))
  have b := pi (fun x => MulEquiv.piMultiplicative _ (e (f x)).2) fun i => zp ((IsFiniteZpModule.coord i).comp (.comp (.snd _ _) ⟨e.toMonoidHom, e.continuous⟩))
  have := pi (fun x (b : Bool) => cond b ((e (f x)).1, 1) (1, (e (f x)).2)) (Bool.forall_bool.2
    ⟨by exact map (.inr (CommGroup.torsion H) _) (map (MulEquiv.piMultiplicative _).symm.toMonoidHom b),
      by simpa using map (.inl _ (Multiplicative (Fin n → ℤ_[p]))) (map q.symm.toMonoidHom a)⟩)
  rw [show f = fun x => e.symm (((e (f x)).1, 1) * (1, (e (f x)).2)) by simp]
  exact map e.symm.toMonoidHom (map (Pi.evalMonoidHom (fun _ : Bool => CommGroup.torsion H × Multiplicative (Fin n → ℤ_[p])) true * Pi.evalMonoidHom _ false) this)

variable (P) (hK : Ground B K)
include hK

theorem exists_retracts (hS : IsLevel K S) (M : Subgroup (Cl K.toSubgroup S)) {a : K.toSubgroup} (ea : eps p a = 1) (ha : toCl _ S a ∉ M) :
    ∃ T, (IsLevel K.toSubgroup T ∧ S ⊆ T ∧ ∀ w ∈ T \ S, ∀ φ : K.toSubgroup, w.IsFrob K φ → toCl _ S φ ∉ M) ∧ P.Retracts T := by
  obtain ⟨E, hE⟩ := exists_imagQuad (good B true) (hK.isOver _)
  have cx : TotallyComplex K.toSubgroup := E.complex.mono hE
  let I := {T // IsLevel K.toSubgroup T ∧ S ⊆ T ∧ ∀ w ∈ T \ S, ∀ φ : K.toSubgroup, w.IsFrob K φ → toCl _ S φ ∉ M}
  have : Nonempty I := ⟨S, hS, le_rfl, by simp⟩
  have : IsDirectedOrder I := ⟨fun T U => ⟨⟨T.1 ∪ U.1, T.2.1.union U.2.1.1, fun _ h => .inl (T.2.2.1 h),
    fun w h => h.1.elim (T.2.2.2 w ⟨·, h.2⟩) (U.2.2.2 w ⟨·, h.2⟩)⟩, fun _ => .inl, fun _ => .inr⟩⟩
  have gen {N : Subgroup (𝔾 p)} (h : a.1 ∈ N) : Aux.Generates (K.toSubgroup ⊓ N) {g | cl K.toSubgroup S g ∉ M} :=
    (Aux.Generates.compl (M := (M.comap (toCl _ S).toMonoidHom).map K.toSubgroup.subtype) fun k =>
      let ⟨x, hx, e⟩ := k (Subgroup.mem_inf.2 ⟨a.2, h⟩); ha (Subtype.ext e ▸ hx)).mono fun x a b e => a ⟨⟨x, b.1⟩, (cl_of_mem b.1 ▸ e :), rfl⟩
  let X (H : Type) [CommGroup H] (f : (Σ v, P.G v) → H) := ∀ᶠ T : I in atTop, ∃ r : Cl K.toSubgroup T.1 →* H, ∀ v g, r (toCl _ _ (P.loc v g)) = f ⟨v, g⟩
  have base {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsFiniteZpModule p (Multiplicative A)] {Q} (h : Aux.IsAux K S {g | cl K.toSubgroup S g ∉ M} Q)
      (o : Aux.Onto K A S Q) (f : ∀ v, P.G v →ₜ* Multiplicative A) : X _ fun x => f x.1 x.2 := by
    obtain ⟨F, e, -, un⟩ := o _ (fun v => hS.2 (P.reps.mem v)) P.reps.inj fun v => (f v).comp ⟨(GaloisDataExistence₂.locEquiv P v).symm.toMonoidHom, (GaloisDataExistence₂.locEquiv P v).symm.continuous⟩
    refine (eventually_ge_atTop (α := I) ⟨S ∪ Q, hS.union h.primeSet, fun _ => .inl, fun w m φ k => ?_⟩).mono fun T le => ?_
    · obtain ⟨b, n, -, e⟩ := h.cl_frob (m.1.resolve_left m.2) k
      rwa [← cl_coe, e S le_rfl]
    obtain ⟨r, k⟩ := Cl.exists_lift (S := T.1) (fun a n => (not_forall.1 (mt IsFiniteZpModule.eq_one n)).imp fun U h => ⟨h, IsFiniteZpModule.exists_pow_mem U⟩) F
      fun w n => un w fun m => n (le m)
    exact ⟨r.toMonoidHom, fun v g => (k _).trans ((e v _ (GaloisDataExistence₂.locEquiv P v g).2.1).trans (congrArg (f v) ((GaloisDataExistence₂.locEquiv P v).symm_apply_apply g)))⟩
  have all (H : Type) [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] (f : ∀ v, P.G v →ₜ* H) : X H fun x => f x.1 x.2 := by
    refine group_induction (p := p) (H := H) X (fun e _ h => h.mono fun _ ⟨r, k⟩ => ⟨e.comp r, fun v g => congrArg e (k v g)⟩)
      (fun f h => (eventually_all.2 h).mono fun _ h => ?_) (fun x => f x.1 x.2) (fun l => ?_) fun n l => ?_
    · choose r k using h
      exact ⟨Pi.monoidHom r, fun v g => funext (k · v g)⟩
    · obtain ⟨Q, h, -, o⟩ := Aux.exists_onto B.odd cx hS (gen ea)
      exact base h o fun v => l.comp (f v)
    · obtain ⟨Q, h, o⟩ := Aux.grunwald_wang B.odd cx hS n (gen (by simp [Aux.AuxiliaryPrimeExistence₃.epsMod_apply, ea]))
      have : IsFiniteZpModule p (Multiplicative (ZMod (p ^ n))) := .of_isPGroup (.of_card (n := n) (by simp))
      exact base h o fun v => l.comp (f v)
  choose 𝒢 _ _ _ A using fun v => Rec.exists_ab _ B.odd (CriticalPoints.exists_root P hK v)
  obtain ⟨T, h⟩ := (eventually_all.2 fun v => all (𝒢 v) (Pi.mulSingle v (A v).some.gal)).exists
  choose r e using h
  refine ⟨T.1, T.2, fun H _ _ _ f => ?_⟩
  have := zpFinite T.2.1
  choose φ k using fun v => (A v).some.gal_univ H (f v)
  refine ⟨⟨∏ v, (φ v).toMonoidHom.comp (r v), IsFiniteZpModule.continuous _⟩, fun v g => (MonoidHom.finset_prod_apply ..).trans ?_⟩
  rw [Fintype.prod_eq_single v fun w n => by simp [e, n.symm], ← k]; simp [e]

include P in
theorem exists_indep (hT : Wide (halfSystemType B t) K T) : ∃ g h : K.toSubgroup, eps p g = 1 ∧ eps p h = 1 ∧ C.Indep p (toCl _ T g ^ 2) (toCl _ T h ^ 2) := by
  have := zpFinite hT.level
  obtain ⟨χ, hχ⟩ := exists_crit true hK hT.level
  obtain ⟨f, hf⟩ := PointsOnArcs.descend hχ.toIsPt
  obtain ⟨n, q, -, -, tor⟩ := IsFiniteZpModule.exists_torus (Cl K.toSubgroup T)
  choose a ha using P.exists_far hK
  obtain ⟨Q, sub, o⟩ := hT.onto
  have this (v) : ∃ l : Dir p (Cl K.toSubgroup T), ∀ w, l (toCl _ T (P.loc w (a w)) ^ 2) = 1 ↔ w ≠ v := by
    obtain ⟨i, hi⟩ : ∃ i, (q (toCl _ T (P.loc v (a v)))).toAdd i ≠ 0 := Function.ne_iff.1 fun e =>
      (ha v).inf _ _ _ _ hχ (hf _ ▸ f.toMonoidHom.isOfFinOrder ((tor _).2 e))
    obtain ⟨c, c0, l, e⟩ := C.exists_dir o sub _ P.reps.mem P.reps.inj
      (fun w => if w = v then (((IsFiniteZpModule.coord i).comp q).comp (toCl _ T)).comp ⟨Subgroup.inclusion inf_le_right, continuous_subtype_val.subtype_mk _⟩ else 1)
      fun w => .inl fun _ ⟨g, m, e⟩ => e ▸ hT.level.stable g m _ (hT.level.2 (P.reps.mem w))
    refine ⟨l, fun w => ?_⟩
    rw [map_pow, ← toAdd_eq_zero, toAdd_pow, e w _ (B.mem_D.2 ⟨a w, rfl⟩), smul_eq_zero_iff_right two_ne_zero, mul_eq_zero_iff_left c0]
    split_ifs with h
    exacts [by subst h; exact iff_of_false hi (· rfl), iff_of_true rfl h]
  choose l e using this
  obtain ⟨E, hE⟩ := exists_imagQuad (good B true) (hK.isOver _)
  have this (E : ImagQuad p) (hE : K ≤ E.E) : ∃ v, B.place (P.g v) ∈ E.P := (P.reps.surj _ E.v_mem).imp fun v ⟨g, m, e⟩ => mem_prime_comm ⟨g, hE m, e⟩
  obtain ⟨v, hv⟩ := this E hE
  obtain ⟨w, hw⟩ := this E.star hE
  exact ⟨_, _, (ha v).eps, (ha w).eps, l v, l w, ((e v v).1 · rfl), (e w v).2 fun h => (E.star_P.le hw).2 (h ▸ hv), ((e w w).1 · rfl)⟩

end ArtinSoluble.L.CharacterCase.CharacterEulerFactors
