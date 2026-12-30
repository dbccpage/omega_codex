import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.GluedExtension.ParameterContinuity

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction Filter Topology
noncomputable section

def am_d {B Γ : Type} [Group B] [Group Γ] (pr : B →* Γ) (x z : B) (h : pr x = pr z) : pr.ker :=
  ⟨x * z⁻¹, by simp [MonoidHom.mem_ker, h]⟩

variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] {k n : ℕ} {S : NodalGraphShape k n}
  {B : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (B v)] {pr : ∀ v : Fin (S.r + 1), B v →* Γ}
  {y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker} {Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e))}
  {F : Type} [Group F] {i : ∀ v : Fin (S.r + 1), (pr v).ker →* F} {t : Fin k → F}

structure am_H (pr : ∀ v : Fin (S.r + 1), B v →* Γ) (Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e)))
    (H : Type) [Group H] where
  σ : H →* Γ
  β : ∀ v : Fin (S.r + 1), H →* B v
  η : ∀ e : Fin k, H →* B (S.vt e) × B (S.vo e)
  hβ : ∀ v h, pr v (β v h) = σ h
  hQ : ∀ e h, η e h ∈ Q e
  h1 : ∀ e h, pr _ (η e h).1 = σ h
  h2 : ∀ e h, pr _ (η e h).2 = σ h

variable {H : Type} [Group H] (A : am_H pr Q H)
def am_K (Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e))) (i : ∀ v : Fin (S.r + 1), (pr v).ker →* F)
    (t : Fin k → F) : Prop :=
  ∀ (e : Fin k) (c1 : (pr (S.vt e)).ker) (c2 : (pr (S.vo e)).ker), ((c1 : B _), (c2 : B _)) ∈ Q e →
    t e * i _ c2 * (t e)⁻¹ = i _ c1
def edgeTargetConjugator (h : H) (e : Fin k) : (pr (S.vt e)).ker := am_d _ (A.β _ h) (A.η e h).1 ((A.hβ _ h).trans (A.h1 e h).symm)
def edgeOriginConjugator (h : H) (e : Fin k) : (pr (S.vo e)).ker := am_d _ (A.β _ h) (A.η e h).2 ((A.hβ _ h).trans (A.h2 e h).symm)
def am_φ (i : ∀ v : Fin (S.r + 1), (pr v).ker →* F) (h : H) (v : Fin (S.r + 1)) : (pr v).ker →* F :=
  (i v).comp (MulAut.conjNormal (A.β v h)).toMonoidHom
def am_s (i : ∀ v : Fin (S.r + 1), (pr v).ker →* F) (t : Fin k → F) (h : H) (e : Fin k) : F :=
  i _ (edgeTargetConjugator A h e) * t e * (i _ (edgeOriginConjugator A h e))⁻¹
theorem am_φ_apply (h : H) (v : Fin (S.r + 1)) (d : (pr v).ker) :
    am_φ A i h v d = i v (MulAut.conjNormal (A.β v h) d) := rfl

theorem am_cmp (hK : am_K Q i t) (hy : ∀ e, ((y _ (S.ft e) : B _), (y _ (S.fo e) : B _)⁻¹) ∈ Q e) (h : H) :
    Cmp y (am_φ A i h) (am_s A i t h) := fun e => by
  have e1 : MulAut.conjNormal (A.β _ h) (y _ (S.ft e)) =
      edgeTargetConjugator A h e * MulAut.conjNormal (A.η e h).1 (y _ (S.ft e)) * (edgeTargetConjugator A h e)⁻¹ :=
    Subtype.ext (by simp [edgeTargetConjugator, am_d, mul_assoc])
  have e2 : MulAut.conjNormal (A.β _ h) (y _ (S.fo e)) =
      edgeOriginConjugator A h e * (MulAut.conjNormal (A.η e h).2 (y _ (S.fo e))⁻¹)⁻¹ * (edgeOriginConjugator A h e)⁻¹ :=
    Subtype.ext (by simp [edgeOriginConjugator, am_d, mul_assoc])
  have e3 := hK e (MulAut.conjNormal (A.η e h).1 (y _ (S.ft e))) (MulAut.conjNormal (A.η e h).2 (y _ (S.fo e))⁻¹)
    ((Q e).mul_mem ((Q e).mul_mem (A.hQ e h) (hy e)) ((Q e).inv_mem (A.hQ e h)))
  rw [am_φ_apply, am_φ_apply, e1, e2, map_mul, map_mul, map_mul, map_mul, ← e3, am_s, map_inv (i _), map_inv (i _),
    map_inv (i _)]
  group

theorem am_over_mul {g h : H} {ψ ψ' : F →* F} {q q' : Fin (S.r + 1) → F}
    (o : Over i t (am_φ A i g) (am_s A i t g) ψ q) (o' : Over i t (am_φ A i h) (am_s A i t h) ψ' q') :
    Over i t (am_φ A i (g * h)) (am_s A i t (g * h)) (ψ.comp ψ') fun v => ψ (q' v) * q v := by
  refine ⟨fun v d => ?_, fun e => ?_⟩
  · rw [MonoidHom.comp_apply, o'.1, map_mul, map_mul, am_φ_apply, o.1, am_φ_apply, am_φ_apply, map_mul (A.β v),
      map_mul MulAut.conjNormal, MulAut.mul_apply, map_inv]
    group
  · have e1 : edgeTargetConjugator A (g * h) e = MulAut.conjNormal (A.β _ g) (edgeTargetConjugator A h e) * edgeTargetConjugator A g e :=
      Subtype.ext (by simp [edgeTargetConjugator, am_d, mul_assoc])
    have e2 : edgeOriginConjugator A (g * h) e = MulAut.conjNormal (A.β _ g) (edgeOriginConjugator A h e) * edgeOriginConjugator A g e :=
      Subtype.ext (by simp [edgeOriginConjugator, am_d, mul_assoc])
    rw [MonoidHom.comp_apply, o'.2]
    simp only [am_s, e1, e2, map_mul, map_inv, o.1, o.2, am_φ_apply]
    group

def am_b (v : Fin (S.r + 1)) : A.σ.ker →* (pr v).ker :=
  ((A.β v).comp A.σ.ker.subtype).codRestrict _ fun h => (A.hβ v h).trans h.2

theorem am_over_ker (hK : am_K Q i t) (h : A.σ.ker) (c : F) :
    Over i t (am_φ A i h) (am_s A i t h) (MulAut.conj c).toMonoidHom fun v => c * (i v (am_b A v h))⁻¹ := by
  refine ⟨fun v d => ?_, fun e => ?_⟩
  · have e1 : MulAut.conjNormal (A.β v h) d = am_b A v h * d * (am_b A v h)⁻¹ := rfl
    rw [am_φ_apply, e1]
    simp [mul_assoc]
  · let c1 : (pr (S.vt e)).ker := ⟨(A.η e h).1, (A.h1 e h).trans h.2⟩
    let c2 : (pr (S.vo e)).ker := ⟨(A.η e h).2, (A.h2 e h).trans h.2⟩
    have e1 : edgeTargetConjugator A h e = am_b A _ h * c1⁻¹ := rfl
    have e2 : edgeOriginConjugator A h e = am_b A _ h * c2⁻¹ := rfl
    have e3 := hK e c1 c2 (A.hQ e h)
    rw [am_s, e1, e2, map_mul, map_mul, map_inv, map_inv, ← e3]
    simp [mul_assoc]

end
end AbsoluteGrothendieck.NodalDataConverse
