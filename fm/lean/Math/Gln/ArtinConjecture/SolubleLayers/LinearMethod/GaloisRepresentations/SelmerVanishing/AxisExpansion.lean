import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Assembly.HypothesisDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerVanishing.TwistExpansion
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.KuriharaNumbers
noncomputable section
namespace ArtinSoluble.L.Rep.SelmerVanishing
open Lines IsLocalRing Expansion
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S T : Lev D.K} {X : ArtinSoluble.R.Slice D.toR} {R : Type} [CommRing R] {b : Bool}

scoped instance : CA.IsCNL (Iwasawa X.Λbar (Torus D.K.toSubgroup S.S)) := {}

variable (S X) in
abbrev bar : 𝔸 D.B X.Λ S →+* 𝔸 D.B X.Λbar S := Fix.push D.B S S le_rfl subset_rfl (Ideal.Quotient.mk X.𝔓)

theorem bar_eq : bar S X = (S.edge D.B).spec (Ideal.Quotient.mk X.𝔓) := by
  have key (φ) (h : (S.edge D.B).IsHom (S.edge D.B) φ) (e : φ = .id _) :
      Edge.map h (Ideal.Quotient.mk X.𝔓) = (S.edge D.B).spec (Ideal.Quotient.mk X.𝔓) := by subst e; rfl
  exact key _ _ (DFunLike.ext _ _ (toTorus_surjective.forall.2 fun g => Fix.torus_map le_rfl subset_rfl g))

theorem lower_bar (h : S.S ⊆ T.S) (a) : lower D.B h (bar T X a) = bar S X (lower D.B h a) :=
  (Fix.push_push ..).trans (Fix.push_push le_rfl subset_rfl (Ideal.Quotient.mk X.𝔓) le_rfl h (.id X.Λ) a).symm

theorem axisRep_apply (g i j) : axisRep S X b g i j =
    (univ D.B X.Λbar S g).1 * algebraMap X.Λbar _ (X.V.twist (D.branch _ b) g i j) := by
  simp [tw, chi]; ring

theorem axisRep_map (x : 𝔸 D.B X.Λbar S →+* R) (g) : (axisRep S X b).map x g =
    x (univ D.B X.Λbar S g) • (X.V.twist (D.branch _ b) g).map (x.comp (algebraMap X.Λbar _)) :=
  Matrix.ext fun i j => (congrArg x (axisRep_apply g i j)).trans (map_mul x _ _)

variable (S X b) in
theorem isRep_axis : (axisRep S X b).IsRep (Iwasawa X.Λbar (Torus D.K.toSubgroup S.S)) S.S := by
  have := ArtinSoluble.R.Slice.KuriharaSlice.isLocalHom_push (X := X) S.level (Torus.ofCl _ S.S)
  convert ((System.isRep_univRep (ArtinSoluble.R.Slice.KuriharaSlice.isRep_branch X b S.level.pPlaces_subset) S.level).localHom
    (Iwasawa.push X.Λbar (Torus.ofCl _ S.S)).toRingHom).base (𝔸 D.B X.Λbar S) using 1
  refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
  rw [axisRep_apply, MatRep.map_apply, Matrix.map_apply, System.univRep_map_apply, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Iwasawa.push_of, cl_coe, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  rfl

theorem univ_τ {q : Marked p} (h : q.IsDeep D.K) (n : q.w ∉ S.S) : univ D.B X.Λbar S (inK D.K q.τ) = 1 := by
  have : toCl D.K.toSubgroup S.S (inK D.K q.τ) = 1 := by rw [← cl_coe, Bundle.coe_τ h, System.cl_tau h n]
  change (S.edge D.B).univ X.Λbar (Torus.ofCl _ _ (toCl D.K.toSubgroup S.S (inK D.K q.τ))) = 1
  rw [this, map_one, map_one]

theorem tame (hne : (S.S \ pPlaces p).Nonempty) : Tame D.K S.S := ⟨D.p_ne_two, D.E.complex.mono D.K_le_E, S.level, hne⟩

variable [IsLocalRing R] [Algebra (Iwasawa X.Λbar (Torus D.K.toSubgroup S.S)) R]

theorem expands {θ : Sys D X.Λ} (h : θ.IsTrue) (hS : D.IsGoodModulus S.S) (hne : (S.S \ pPlaces p).Nonempty)
    (x : 𝔸 D.B X.Λbar S →+* R) (hj : ∀ a : Iwasawa X.Λbar (Torus D.K.toSubgroup S.S), x (algebraMap _ _ a) = algebraMap _ R a) :
    ∃ c : Fin (half D.K (ZMod p)) → _, Indep (K := D.K) (Iwasawa X.Λbar (Torus D.K.toSubgroup S.S)) ((axisRep S X θ.b).map x) c ∧
      ∀ (n : ℕ) (Q : Fin n → Marked p) (ℓ : Fin n → ZMod p → R), IsNew D.K S.S Q →
        (∀ i, IsLineMat 1 ((axisRep S X θ.b).map x (inK D.K (Q i).φ)) (ℓ i) 0 0) →
        (∀ i, x (univ D.B X.Λbar S (inK D.K (Q i).φ)) = 1) →
        (∀ i, (X.V.twist (D.branch _ θ.b) (inK D.K (Q i).φ)).charpolyRev.eval 1 = 0) →
        ∀ (T : Lev D.K) (le : S.S ∪ primes D.K Q ⊆ T.S), (∀ w ∈ T.S \ (S.S ∪ primes D.K Q), w.IsDeep D.K ∧
          ∀ φ : D.GK, w.IsFrob D.K φ → IsUnit (1 - (axisRep S X θ.b).map x φ).det) →
        ∀ M : LModel (K := D.K) (Iwasawa X.Λbar (Torus D.K.toSubgroup S.S)) ((axisRep S X θ.b).map x) S.S Q, ∃ u : Rˣ,
          HasExpansion (x.comp (lower D.B (Set.subset_union_left.trans le))) (bar T X (θ.Θ T))
            (fun i => (univ D.B X.Λbar T (inK D.K (Q i).τ)).1 - 1) (fun i => 1 - (univ D.B X.Λbar T (inK D.K (Q i).φ)).1)
            (u • M.num Q ℓ c) := by
  obtain ⟨c, hc, h⟩ := h S hS hne
  refine ⟨_, hc.map (.id _) x hj, fun n Q ℓ hQ hℓ thru root T le rest M => ?_⟩
  have k := Set.subset_union_left.trans le
  obtain ⟨N, c', hc', as⟩ := h T k fun w hw np => by
    by_cases m : w ∈ S.S ∪ primes D.K Q
    swap; exact (rest w ⟨hw, m⟩).1
    refine m.elim (hS.deep w · np) fun m => ?_
    obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 m
    exact (hQ.deep i).deep.smul hg
  obtain ⟨j, _, ej⟩ := Fix.push_iwasawa (B := D.B) le_rfl k (.id X.Λbar)
  obtain ⟨u, ex⟩ := Below.expand ⟨tame hne, hQ, (isRep_axis S X θ.b).map ⟨x, hj⟩, hℓ, T.level, le, rest⟩ j (x.comp (lower D.B k))
    (W' := (axisRep S X θ.b).map x) (fun a => (congrArg x (ej a)).trans (hj _)) (isRep_axis T X θ.b)
    (MonoidHom.ext fun g => Matrix.ext fun i j => congrArg x (show lower D.B k _ = _ by
      rw [axisRep_apply, axisRep_apply, map_mul, Fix.push_univ, Fix.push_algebraMap, RingHom.id_apply]))
    (X := fun i => (univ D.B X.Λbar T (inK D.K (Q i).τ)).1 - 1) (Y := fun i => 1 - (univ D.B X.Λbar T (inK D.K (Q i).φ)).1)
    (fun i => by simp [Fix.push_univ, thru, univ_τ (hQ.deep i) (hQ.not_mem i)])
    (fun i => (axisRep_map (.id _) _).trans (by
      rw [(ArtinSoluble.R.Slice.KuriharaSlice.isRep_branch X θ.b S.level.pPlaces_subset).unr _ (Bundle.τ_mem (hQ.deep i) (hQ.not_mem i))]; simp))
    (fun i => ⟨(X.V.twist (D.branch _ θ.b) (inK D.K (Q i).φ)).map (algebraMap X.Λbar _),
      by rw [Amitsur.charpolyRev_map, Polynomial.eval_one_map, root, map_zero], by rw [sub_sub_cancel]; exact axisRep_map (.id _) _⟩)
    N M fun i => (hc' i).1
  obtain ⟨v, hv⟩ := as.symm
  have e : Chain.map (x.comp (lower D.B k)) ∘ c' = Chain.map x ∘ c := funext fun i =>
    (map_map ..).symm.trans (congrArg _ (hc' i).2)
  refine ⟨Units.map (x.comp (lower D.B k)).toMonoidHom v * u, ?_⟩
  rw [bar, ← hv, mul_smul, mul_comm, ← e]
  exact ex.mul_left v

end ArtinSoluble.L.Rep.SelmerVanishing
