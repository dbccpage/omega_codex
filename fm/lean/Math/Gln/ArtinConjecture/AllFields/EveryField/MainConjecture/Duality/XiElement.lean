import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
noncomputable section
namespace ArtinAllFields.EF.MC.OperatorDuality
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Gal
open scoped Det
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {ι G Λ A : Type} [Fintype ι] [DecidableEq ι] [CommRing Λ] [CommRing A]
  (σ : Equiv.Perm ι) {S : F.Lev} {f : Λ →+* A}

variable (A) in
def pm : Matrix ι ι A := .of fun i k => if σ.symm i = k then 1 else 0

theorem permMatrix_map (f : Λ →+* A) : (pm Λ σ).map f = pm A σ := by ext; simp [pm]

theorem val_comp_permMatrix (c : Form G ι A) (z) : (c.comp (pm A σ)).val z = c.val fun g i => z g (σ.symm i) := by
  rw [Det.val_comp]; congr 1; ext; simp [pm, Matrix.mulVec, dotProduct]

def pc (c : Conds B F ι A) : Conds B F ι A := fun v i => (c v (i.1, σ i.2)).comp (pm A σ)

theorem permuteConds_map (c : Conds B F ι Λ) : (pc σ c).map f = pc σ (c.map f) := by funext v i; simp only [pc, Conds.map, CohomologyPosition.Fn.map_comp, permMatrix_map]

variable {σ}

theorem isCond_comp_permMatrix [Group G] [TopologicalSpace G] {m : Type} [Fintype m] [DecidableEq m] {r r' : MatRep G ι Λ} (e : ∀ g, r' g = (r g).submatrix σ σ)
    {c : m → Form G ι A} (h : IsCond f r c) (τ : Equiv.Perm m) : IsCond f r' fun i => (c (τ i)).comp (pm A σ) := by
  obtain ⟨z, u⟩ := h.indep
  refine ⟨fun i v => ?_, fun k => ⟨fun g => (z (τ k)).1 g ∘ σ, fun g g' => ?_, (z _).2.cont.map (LinearMap.funLeft Λ Λ σ), nofun⟩, ?_⟩
  · rw [val_comp_permMatrix, ← h.cycle (τ i) (v ∘ σ.symm)]; congr 1; ext; simp [e, ← Matrix.submatrix_map, Matrix.submatrix_mulVec_equiv]
  · have l (r : MatRep G ι Λ) (v) : r.lin g v = (r g).mulVec v := rfl
    rw [(z _).2.mul, l, l]; ext; simp [e, Matrix.submatrix_mulVec_equiv, Function.comp_def]
  rw [← Matrix.det_submatrix_equiv_self τ] at u
  convert u using 2; ext; simp [Form.on, val_comp_permMatrix, Function.comp_def]

variable [IsCNL Λ] [PComplete p Λ] {x x' : MatRep F.G ι Λ}

theorem isPos_permuteConds [IsCNL A] {v : B.PrimesAboveP F.K} {r r' : MatRep v.K.fixingSubgroup ι Λ} (e : ∀ g, r' g = (r g).submatrix σ σ) {c : Conds B F ι A} {t j}
    (h : IsPos t j f r (c v)) (a : AtEdge f r) (a' : AtEdge f r') : IsPos t j f r' (pc σ c v) :=
  ⟨isCond_comp_permMatrix e h.1 ((Equiv.refl _).prodCongr σ), h.card, fun i => by
    rw [pc, ← permMatrix_map σ f]
    refine (h.form _).comp (Det.ne_two B) a a' fun g => ?_
    ext i k; rw [Matrix.mul_apply, ← Equiv.sum_comp σ]; simp [pm, e, Matrix.mul_apply, -Matrix.mul_submatrix_one]⟩

theorem xi_eq_unit_mul_xi_permuteConds (h : x.IsRep Λ S.set) (h' : x'.IsRep Λ S.set) (ne : (tames S).Nonempty) (e : ∀ g, x' g = (x g).submatrix σ σ) {c : Conds B F ι A}
    (k : ∀ v, IsCond f (cpt x v) (c v)) : ∃ u, IsUnit u ∧ xi f x S c = f u * xi f x' S (pc σ c) := by
  obtain ⟨n, D, y, H⟩ := Det.exists_univ B ne ![⟨x, h⟩, ⟨x', h'⟩]
  choose w H using H
  have ev (a) : Det.ev x' a = (Det.ev x a).submatrix σ σ := by ext; simp [MonoidAlgebra.lift_apply, Finsupp.sum, Matrix.sum_apply, e]
  have a : xi f x S c = f (w 0) * (Matrix.comp _ _ _ _ _ (Det.big f x D y c)).det := H 0 f c fun v => (k v).cycle
  have b : xi f x' S (pc σ c) = f (w 1) * (Matrix.comp _ _ _ _ _ (Det.big f x' D y (pc σ c))).det :=
    H 1 f (pc σ c) fun v => (isCond_comp_permMatrix (r := cpt x v) (r' := cpt x' v) (fun _ => e _) (k v) ((Equiv.refl _).prodCongr σ)).cycle
  refine ⟨_, (w 0 / w 1).isUnit, ?_⟩
  rw [a, b, ← mul_assoc, ← map_mul, ← Units.val_mul, div_mul_cancel, ← Matrix.det_submatrix_equiv_self ((Equiv.refl _).prodCongr σ)]
  congr 2; ext ⟨a | ⟨v, a⟩, i⟩ b <;> simp [Det.big, ev, pc, val_comp_permMatrix]

theorem utw_eq_submatrix_of_eq_submatrix {Γ : Type} [Group Γ] [CommGroup G] [TopologicalSpace G] (ε : Γ →* ℤ_[p]ˣ) (π : Γ →* G) {r r' : MatRep Γ ι Λ} (e : ∀ g, r' g = (r g).submatrix σ σ) (g) :
    universalTwist ε π r' g = (universalTwist ε π r g).submatrix σ σ := by
  obtain ⟨φ, h⟩ : ∃ φ : Λ → 𝕀 Λ G, ∀ r : MatRep Γ ι Λ, universalTwist ε π r g = (r g).map φ :=
    ⟨fun a => (Iwasawa.univChar _ G (π g)).1 * algebraMap (PowerSeries Λ) _ ((onePow Λ (unitLog₂ (ε g))).1 * algebraMap Λ _ a), fun _ => rfl⟩
  rw [h, h, e]; rfl

theorem Xi_perm (h : Small S x) (h' : Small S x') (e : ∀ g, x' g = (x g).submatrix σ σ) (t j) (X : F.Lev) :
    ∃ u b, IsUnit u ∧ IsUnit b ∧ Xi B t j x S = inc Λ _ u * glob X S b * Xi B t j x' S := by
  have k := Det.good B t j h
  have k' : Det.Good t j x' (pc (B := B) σ fun v => forms B t j v (cpt x v)) := fun v =>
    isPos_permuteConds (utw_eq_submatrix_of_eq_submatrix _ _ (r := cpt x v) (r' := cpt x' v) fun _ => e _) (k v) (Det.atEdge h v (Det.continuous_lπ v)) (Det.atEdge h' v (Det.continuous_lπ v))
  obtain ⟨b, hb, H⟩ := k'.xi_eq h' X
  obtain ⟨u, hu, q⟩ := xi_eq_unit_mul_xi_permuteConds h.isRep_universalTwist₂ h'.isRep_universalTwist₂ h.3 (utw_eq_submatrix_of_eq_submatrix _ _ e) fun v => (k.glob h v).1
  rw [← permuteConds_map, H S h', ← mul_assoc] at q
  exact ⟨u, b, hu, hb, q⟩

end ArtinAllFields.EF.MC.OperatorDuality
