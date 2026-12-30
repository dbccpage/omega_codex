import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.LoopLeadingTerm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.InnerOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.FramedElementsOpen

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter
variable {p : ℕ} [Fact p.Prime]
structure equivariantSurjection (X A : Fr p) where
  ψ : X.E →* A.E
  H : Set X.Q
  r : X.Q →* A.Q
  cr : Continuous r
  g : ∀ e ∈ X.G, ψ e ∈ A.G
  eq : ∀ e, ∀ h ∈ H, X.κ e h ∈ H ∧ r (X.κ e h) = A.κ (ψ e) (r h)
  su : ∀ y, ∃ h ∈ H, r h = y
variable {X A : Fr p}
theorem hasGeometricLetter_map_and_hasTwoGeometricLetters_map {s : X.E → A.E} (a : ∀ e ∈ X.G, s e ∈ A.G) (w : FreeMagma X.E) : (HasGeometricLetter₂ w → HasGeometricLetter₂ (w.map s)) ∧ (HasTwoGeometricLetters w → HasTwoGeometricLetters (w.map s)) := by
  induction w with
  | ih1 e => exact ⟨a e, id⟩
  | ih2 u v i j => exact ⟨Or.imp i.1 j.1, Or.imp (And.imp i.1 j.1) (Or.imp i.2 j.2)⟩
theorem Pl_top_comp {r : X.Q →* A.Q} (c : Continuous r) {k} {F : A.F} (h : IsKilledByIteratedDifferences ⊤ k F) : IsKilledByIteratedDifferences ⊤ k (F ∘ r) := ⟨h.1.comp c, fun l e _ => funext fun z => (SurfaceGroupOuterActions.A.iteratedDifference_comp_of_equivariant _ _ r.map_mul _ l z).trans
  (congrFun (h.2 _ (by simpa using e) fun _ _ => trivial) _)⟩
namespace equivariantSurjection
variable (S : equivariantSurjection X A)
def T : WordCombination X →ₗ[ℚ_[p]] WordCombination A := Finsupp.lmapDomain _ _ fun u => ⟨_, (hasGeometricLetter_map_and_hasTwoGeometricLetters_map S.g u.1).2 u.2⟩
def R (G : X.F) (F : A.F) : Prop := ∀ h ∈ S.H, G h = F (S.r h)
variable {S} {G G' : X.F} {F F' : A.F}
theorem lg (h : S.R G F) (e) : S.R (ActionLogarithm₂ e G) (ActionLogarithm₂ (S.ψ e) F) := fun y m => congrArg (limUnder atTop) (funext fun k => by
  rw [h y m, h _ (S.eq _ y m).1, (S.eq _ y m).2, map_pow S.ψ])
theorem sub (h : S.R G F) (h' : S.R G' F') : S.R (G - G') (F - F') := fun y m => by rw [Pi.sub_apply, h y m, h' y m, Pi.sub_apply]
theorem wd (w : FreeMagma X.E) : ∀ {G F}, S.R G F → S.R (wd w G) (wd (w.map S.ψ) F) := by
  induction w with
  | ih1 e => exact fun h => lg h e
  | ih2 u v i j => exact fun h => sub (j (i h)) (i (j h))
theorem ev (h : S.R G F) (w : WordCombination X) : S.R (ev w G) (ev (S.T w) F) := fun y m => by
  rw [K.ev, K.ev, T, Finsupp.lmapDomain_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [Finsupp.sum, wd _ h y m]
theorem eu (h : S.R G F) (e : X.E →₀ ℚ_[p]) : S.R (eu e G) (eu (e.mapDomain S.ψ) F) := fun y m => by
  rw [K.eu, K.eu, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [Finsupp.sum, lg h _ y m]
theorem inj (h : S.R G F) (h' : S.R G F') : F = F' := funext fun y => by
  obtain ⟨x, m, rfl⟩ := S.su y
  rw [← h x m, h' x m]
variable (S)
theorem rf (F : A.F) : S.R (F ∘ S.r) F := fun _ _ => rfl
theorem br {v w w' : WordCombination X} (h : ∀ f, HasGeometricDecay f → K.ev v f = K.ev w (K.ev w' f) - K.ev w' (K.ev w f)) {c} (b : IsKilledByIteratedDifferences ⊤ c F) :
    K.ev (S.T v) F = K.ev (S.T w) (K.ev (S.T w') F) - K.ev (S.T w') (K.ev (S.T w) F) :=
  inj (ev (S.rf F) v) (h _ (mem_evS_of_unipotent unipotent_an_holds isOpen_univ (Pl_top_comp S.cr b)) ▸ sub (ev (ev (S.rf F) _) _) (ev (ev (S.rf F) _) _))
theorem ad {v w : WordCombination X} {e} (h : ∀ f, HasGeometricDecay f → K.ev v f = K.ev w (K.eu e f) - K.eu e (K.ev w f)) {c} (b : IsKilledByIteratedDifferences ⊤ c F) :
    K.ev (S.T v) F = K.ev (S.T w) (K.eu (e.mapDomain S.ψ) F) - K.eu (e.mapDomain S.ψ) (K.ev (S.T w) F) :=
  inj (ev (S.rf F) v) (h _ (mem_evS_of_unipotent unipotent_an_holds isOpen_univ (Pl_top_comp S.cr b)) ▸ sub (ev (eu (S.rf F) _) _) (eu (ev (S.rf F) _) _))
theorem sur (s : A.E → X.E) (a : ∀ e ∈ A.G, s e ∈ X.G) (b : ∀ e, S.ψ (s e) = e) : Function.Surjective S.T :=
  Finsupp.mapDomain_surjective fun u => ⟨⟨_, (hasGeometricLetter_map_and_hasTwoGeometricLetters_map a u.1).2 u.2⟩, Subtype.ext (by
    show FreeMagma.map _ (FreeMagma.map _ u.1) = u.1
    induction u.1 with
    | ih1 e => exact congrArg FreeMagma.of (b e)
    | ih2 x y i j => rw [map_mul, map_mul, i, j])⟩
end equivariantSurjection
theorem pairing_freeAlgebra_lift_coeff_sum_map {Q Q' I : Type} [Group Q] [Group Q'] (r : Q →* Q') (z : I → Q) (F : Q' → ℂ_[p]) (t : FreeAlgebra ℚ_[p] I) :
    ((FreeAlgebra.lift ℚ_[p] (fun k => MonoidAlgebra.of ℚ_[p] Q' (r (z k)) - 1) t).coeff.sum fun y c => c • F y) =
    (FreeAlgebra.lift ℚ_[p] (fun k => MonoidAlgebra.of ℚ_[p] Q (z k) - 1) t).coeff.sum fun y c => c • F (r y) := by
  rw [show (FreeAlgebra.lift ℚ_[p] fun k => MonoidAlgebra.of ℚ_[p] Q' (r (z k)) - 1) =
    (MonoidAlgebra.lift ℚ_[p] _ Q ((MonoidAlgebra.of ℚ_[p] Q').comp r)).comp (FreeAlgebra.lift ℚ_[p] fun k => MonoidAlgebra.of ℚ_[p] Q (z k) - 1)
      from FreeAlgebra.hom_ext (funext fun k => by simp), AlgHom.comp_apply, MonoidAlgebra.lift_apply]
  exact (map_finsuppSum (Finsupp.linearCombination ℚ_[p] F ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ_[p]).toLinearMap) ..).trans (by simp)
theorem leading_term_pairing_through_quotient (S : equivariantSurjection X A) (ι : A.Q →* X.Q) (c : Continuous ι) (h : ∀ y, S.r (ι y) = y) {I : Type} (z : I → A.Q) (w : WordCombination X) (k) (x) (m : x ∈ S.H) (t : FreeAlgebra ℚ_[p] I) :
    (∀ F : X.F, IsKilledByIteratedDifferences ⊤ k F → ev w (F ∘ ι.comp S.r) x = (FreeAlgebra.lift ℚ_[p] (fun j => MonoidAlgebra.of ℚ_[p] X.Q (ι (z j)) - 1) t).coeff.sum fun y r => r • F y) ↔
    ∀ F : A.F, IsKilledByIteratedDifferences ⊤ k F → ev (S.T w) F (S.r x) = (FreeAlgebra.lift ℚ_[p] (fun j => MonoidAlgebra.of ℚ_[p] A.Q (z j) - 1) t).coeff.sum fun y r => r • F y := by
  refine ⟨fun a F b => ?_, fun a F b => ?_⟩
  · have := a _ (Pl_top_comp S.cr b)
    rw [pairing_freeAlgebra_lift_coeff_sum_map, show (F ∘ S.r) ∘ ι.comp S.r = F ∘ S.r from funext fun y => congrArg F (h _), equivariantSurjection.ev (S.rf F) w x m] at this
    simpa only [Function.comp, h] using this
  · rw [pairing_freeAlgebra_lift_coeff_sum_map]
    exact (equivariantSurjection.ev (S.rf (F ∘ ι)) w x m).trans (a _ (Pl_top_comp c b))
@[reducible] def syA {g : ℕ} (e : HandleIndex g ≃ A.I) (ψ : X.E →* A.E) (t : X.E → A.Q) (h : Continuous ψ ∧ Continuous t ∧ ∀ a b, t (a * b) = A.κ (ψ a) (t b) * t a) : Fr p where
  Q := A.Q
  E := X.E
  J := Unit
  I := HandleIndex g
  i3 := e.nontrivial
  z := A.z ∘ e
  j := 1
  κ := .mk' (fun a => MulAut.conj (t a)⁻¹ * A.κ (ψ a)) fun a b => MulEquiv.ext fun y => by simp [h.2.2, mul_assoc]
  G := X.G
  χ := X.χ
  odd := X.odd
  pro := A.pro
  fr P _ _ o α := (existsUnique_congr fun t => and_congr_right' (Equiv.eq_comp_symm _ _ _)).1 (A.fr P o (α ∘ e.symm))
  con := ⟨continuous_const, X.con.2.1, ((h.2.1.comp continuous_fst).inv.mul (A.con.2.2.comp (h.1.prodMap continuous_id))).mul (h.2.1.comp continuous_fst).inv.inv⟩
  inn := by rw [MonoidHom.range_one]; exact ⟨inferInstance, bot_le⟩
  geo := X.geo
  sm a l c q := by simpa using A.sm (ψ a) l c q
theorem framesAtMarks_euA {g : ℕ} (e : HandleIndex g ≃ A.I) (ψ : X.E →* A.E) (t h) (u : X.E →₀ ℚ_[p]) (F : A.F) (b : IsKilledByIteratedDifferences ⊤ 2 F) : eu (X := syA e ψ t h) u F = eu (u.mapDomain ψ) F := by
  rw [eu, eu, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  refine Finsupp.sum_congr fun a _ => congrArg _ (funext fun y => congrArg (limUnder atTop) (funext fun k => ?_))
  show _ * (F ((t _)⁻¹ * A.κ (ψ _) y * (t _)⁻¹⁻¹) - _) = _
  rw [← map_pow ψ]
  generalize (t (a ^ p ^ k))⁻¹ = s
  generalize A.κ (ψ (a ^ p ^ k)) y = t
  have := apply_mul_add_of_second_difference_zero b.2 (s * t) s⁻¹
  have := apply_mul_add_of_second_difference_zero b.2 s⁻¹ (s * t)
  rw [inv_mul_cancel_left] at this
  rw [show F (s * t * s⁻¹) = F t by grind]
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
