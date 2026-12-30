import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.SemidirectProductTransfer.CorrespondingElements

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Tf
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G G' : Subgroup (padicAbsGaloisGroup p)} {F F' : Type} [Group F] [Group F']
  {ρ : G → MulAut F} {ρ' : G' → MulAut F'} {E E' : Type} [Group E] [Group E']
  [TopologicalSpace F] [TopologicalSpace F']

structure isCorrespondingSubgroup (S : tf_Ex ρ E) (S' : tf_Ex ρ' E') (φ : F ≃* F') (B : Subgroup E) (B' : Subgroup E')
    (bk : B' →* B) : Prop where
  inj : Function.Injective bk
  rr : ∀ e' : B', ((S.r (bk e' : E) : G) : padicAbsGaloisGroup p) = (S'.r (e' : E') : G')
  fw : ∀ e : B, S.r (e : E) = 1 → ∃ e' : B', S'.r (e' : E') = 1 ∧ bk e' = e
  mem : ∀ d : F', S'.i d ∈ B' ↔ S.i (φ.symm d) ∈ B
  ii : ∀ (d : F') (h : S'.i d ∈ B'), (bk ⟨_, h⟩ : E) = S.i (φ.symm d)
  cont : ∀ N : Subgroup F, IsOpen (N : Set F) → ∃ (N' : Subgroup F') (U : Subgroup (padicAbsGaloisGroup p)),
    IsOpen (N' : Set F') ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e' : B', S'.l (e' : E') ∈ N' →
      ((S'.r (e' : E') : G') : padicAbsGaloisGroup p) ∈ U → S.l (bk e' : E) ∈ N
  img : ∀ N' : Subgroup F', IsOpen (N' : Set F') → ∃ (N : Subgroup F) (U : Subgroup (padicAbsGaloisGroup p)),
    IsOpen (N : Set F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : B, S.l (e : E) ∈ N →
      ((S.r (e : E) : G) : padicAbsGaloisGroup p) ∈ U →
      ∃ e' : B', S'.l (e' : E') ∈ N' ∧ ((S'.r (e' : E') : G') : padicAbsGaloisGroup p) = (S.r (e : E) : G)

theorem exists_isCorrespondingSubgroup (S : tf_Ex ρ E) (S' : tf_Ex ρ' E') {φ : F ≃* F'} (h : outerActionIsoData ρ ρ' φ) (B : Subgroup E) :
    ∃ (B' : Subgroup E') (bk : B' →* B), isCorrespondingSubgroup S S' φ B B' bk := by
  have u2 : ∀ {e1 e2 : E} {e' : E'}, correspondsUnderIso S S' φ e1 e' → correspondsUnderIso S S' φ e2 e' → e1 = e2 :=
    fun h1 h2 => correspondsUnderIso_unique_of_centerFree h.z1 (correspondsUnderIso_symm h1) (correspondsUnderIso_symm h2)
  let B' : Subgroup E' :=
    { carrier := {e' | ∃ e : B, correspondsUnderIso S S' φ (e : E) e'}
      one_mem' := ⟨1, correspondsUnderIso_one⟩
      mul_mem' := fun ⟨e, h1⟩ ⟨f, h2⟩ => ⟨e * f, correspondsUnderIso_mul h1 h2⟩
      inv_mem' := fun ⟨e, h1⟩ => ⟨e⁻¹, correspondsUnderIso_inv h1⟩ }
  have ex : ∀ e' : B', ∃ e : B, correspondsUnderIso S S' φ (e : E) (e' : E') := fun e' => e'.2
  choose b hb using ex
  let bk : B' →* B := MonoidHom.mk' b fun x y => Subtype.ext (u2 (hb (x * y)) (correspondsUnderIso_mul (hb x) (hb y)))
  have hk : ∀ e' : B', correspondsUnderIso S S' φ (bk e' : E) (e' : E') := hb
  refine ⟨B', bk, fun x y hxy => Subtype.ext (correspondsUnderIso_unique_of_centerFree h.z2 (hk x) (hxy ▸ hk y)), fun e' => (hk e').1.symm,
    fun e he => ?_, fun d => ⟨fun ⟨e, h1⟩ => u2 h1 (rel_i2 d) ▸ e.2, fun hd => ⟨⟨_, hd⟩, rel_i2 d⟩⟩,
    fun d hd => u2 (hk _) (rel_i2 d), fun N hN => ?_, fun N' hN' => ?_⟩
  · have k := rel_i (S := S) (S' := S') (φ := φ) (S.l (e : E))
    rw [← eq_i he] at k
    exact ⟨⟨_, e, k⟩, S'.r_i _, Subtype.ext (u2 (hk _) k)⟩
  · obtain ⟨U, hU, h1⟩ := exists_correspondsUnderIso_near_one S' S h.l2 N hN
    refine ⟨N.comap φ.symm.toMonoidHom, U, hN.preimage h.c2, hU, fun e' a1 a2 => ?_⟩
    obtain ⟨e, k1, k2⟩ := h1 e' a2 a1
    rw [u2 (hk e') (correspondsUnderIso_symm k1)]
    exact k2
  · obtain ⟨U, hU, h1⟩ := exists_correspondsUnderIso_near_one S S' h.l1 N' hN'
    refine ⟨N'.comap φ.toMonoidHom, U, hN'.preimage h.c1, hU, fun e a1 a2 => ?_⟩
    obtain ⟨e', k1, k2⟩ := h1 e a2 a1
    exact ⟨⟨e', e, k1⟩, k2, k1.1⟩

theorem isCorrespondingSubgroup_proj_eq_one {S : tf_Ex ρ E} {S' : tf_Ex ρ' E'} {φ : F ≃* F'} {B : Subgroup E} {B' : Subgroup E'}
    {bk : B' →* B} (h : isCorrespondingSubgroup S S' φ B B' bk) (e' : B') (he : S'.r (e' : E') = 1) : S.r (bk e' : E) = 1 :=
  Subtype.ext (by rw [h.rr, he]; rfl)

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Tf
