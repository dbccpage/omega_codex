import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.SpaceDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Lemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Sections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.RestrictionCorestriction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.StrictBoundaryNorms
namespace ArtinSoluble.L.Purity₂.Mod.HolomorphyAverages
open Blk (Weil weil gal recip H Conj ofChar IsSec IsFam)
variable {p N : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {C Θ : Type} [NormedField C] {c : Cocycle N B K C}
  {g g' : 𝔾 p} {i : Fin N} {F F' : PField p} [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] F'] {s : Weil p}

theorem c_conj (m : g'⁻¹ * (B.dec₀ (gal s) * g) ∈ K) {w w'} (h : B.dec g (gal w) ∈ K) (e : w' * s = s * w) : c.c w' g' i = c.c w g i := by
  have k {a b} (h : a⁻¹ * b ∈ K) (t) : c.c t b i = c.c t a i := by simpa using c.inv t a i _ h
  have := c.mul w' s g i
  rw [B.dec_apply, mul_assoc] at h
  rwa [e, c.mul, k m, k h, mul_comm, mul_left_inj, eq_comm] at this

variable (B K g g' F F' s) in
structure Rel (χ χ' : PadicAbsoluteGaloisGroup₂ p → Cˣ) : Prop where
  mem : g'⁻¹ * (B.dec₀ (gal s) * g) ∈ K
  sub : ∀ u ∈ F'.fixingSubgroup, (gal s)⁻¹ * u * gal s ∈ F.fixingSubgroup
  eq : ∀ u ∈ F'.fixingSubgroup, χ' u = χ ((gal s)⁻¹ * u * gal s)

variable (B g g') in
theorem dec_conj (t u : PadicAbsoluteGaloisGroup₂ p) : g'⁻¹ * (B.dec₀ t * g) * B.dec g (t⁻¹ * u * t) * (g'⁻¹ * (B.dec₀ t * g))⁻¹ = B.dec g' u := by
  simp [B.dec_apply, mul_assoc]

section
variable {χ χ' : PadicAbsoluteGaloisGroup₂ p → Cˣ} {δ : Fˣ →ₜ* Cˣ} {δ' : F'ˣ →ₜ* Cˣ} (r : Rel B K g g' F F' s χ χ') (h : c.Fits g i δ χ) (h' : c.Fits g' i δ' χ')
include r h

theorem Rel.apply (w : weil F') : ∃ m : s⁻¹ * w * s ∈ weil F, δ (recip ⟨_, m⟩) = c.c w g' i * χ' (gal w.1) := by
  have m : gal (s⁻¹ * w.1 * s) ∈ F.fixingSubgroup := r.sub _ w.2
  exact ⟨m, (h.eq _).trans (congrArg₂ (· * ·) (c_conj (c := c) (w' := w) r.mem (h.le _ m) (by group)) (r.eq (gal w.1) w.2)).symm⟩

theorem Rel.exists_fits : ∃ δ' : F'ˣ →ₜ* Cˣ, c.Fits g' i δ' χ' := by
  obtain ⟨j, hj⟩ := Blk.StrictBoundaryNorm.exists_emb fun w => (r.apply h w).1
  have ct : Continuous (Blk.normAlong j) := (Blk.isOpenMap_recip.isQuotientMap recip.continuous Blk.recip_surjective).continuous_iff.2
    (Continuous.congr (by fun_prop) (Blk.recip_conj hj))
  refine ⟨δ.comp ⟨_, ct⟩, ‹_›, fun u m => dec_conj B g g' (gal s) u ▸ mul_mem (mul_mem r.mem (h.le _ (r.sub u m))) (inv_mem r.mem),
    fun a x b y => ?_, (h.cont.comp (f := ((gal s)⁻¹ * · * gal s)) (by fun_prop) r.sub).congr r.eq,
    fun w => (congrArg δ (Blk.recip_conj hj w)).symm.trans (r.apply h w).2⟩
  rw [r.eq a x, r.eq b y, r.eq _ (mul_mem x y), ← h.isChar _ (r.sub a x) _ (r.sub b y)]; simp [mul_assoc]

include h'
theorem Rel.conj : Conj s (ofChar δ) (ofChar δ') :=
  ⟨fun w => (r.apply h w).1, fun w => Matrix.ext fun _ _ => congrArg Units.val ((r.apply h w).2.trans (h'.eq w).symm)⟩

variable [n : F'.fixingSubgroup.Normal]
omit h' in
theorem Rel.self (w : weil F) : Rel B K g' g' F' F' (s * w * s⁻¹) χ' χ' := by
  have hw : gal w.1 ∈ F.fixingSubgroup := w.2
  refine ⟨by simpa [B.dec_apply, mul_assoc] using mul_mem (mul_mem r.mem (h.le _ hw)) (inv_mem r.mem), fun u m => n.conj_mem' u m _, fun u m => ?_⟩
  rw [r.eq u m, r.eq _ (n.conj_mem' u m _), ← h.isChar.conj (inv_mem hw) (r.sub u m)]; simp [mul_assoc]

variable [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] (E : Space c) (f : E.V →ₗ[C] H δ)
  (f1 : ∀ u ∈ F.fixingSubgroup, ∀ v, (χ u : C) • f (E.σ u v) = f v) (f2 : ∀ x, f (E.inc g i δ x) = x)
include f1 f2

theorem Rel.cores {Q : Type} [Fintype Q] [Nonempty Q] (w : Q → weil F) {x y}
    (e : (r.conj h h').pull y = ∑ q, (δ (recip (w q)) : C) • ((r.self h (w q)).conj h' h').pull x) :
    f (E.σ (gal s)⁻¹ (E.inc g' i δ' x)) = ((c.c s g i).1 * Fintype.card Q)⁻¹ • y := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
  have k (w : weil F) : (δ (recip w) : C) • f (E.σ (gal s)⁻¹ (E.inc g' i δ' (((r.self h w).conj h' h').pull x))) = f (E.σ (gal s)⁻¹ (E.inc g' i δ' x)) := by
    rw [← f1 (gal w.1) w.2 (E.σ _ (E.inc g' i δ' x)), h.eq, mul_comm (c.c ..), Units.val_mul, mul_smul, ← f.map_smul (c.c ..).1, ← (E.σ _).map_smul,
      ← c_conj r.mem (h.le (gal w.1) w.2) (inv_mul_cancel_right ..), ← E.inc_pull h' h' _ (r.self h w).mem]
    simp
  have a := congrArg (fun v => f (E.σ (gal s)⁻¹ v)) (E.inc_pull h h' (r.conj h h') r.mem y)
  simp only [e, map_sum, map_smul, k, Representation.inv_self_apply, f2] at a
  rw [a, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul C, ← mul_smul (c.c s g i).1, inv_smul_smul₀ (by simp)]

theorem Rel.retract (v) : f (E.σ (gal s)⁻¹ (E.inc g' i δ' (E.proj g' i δ' v))) = E.proj g i δ (E.σ (gal s)⁻¹ v) := by
  obtain ⟨y, e⟩ := Blk.Pull.norm_mem (r.conj h h') (fun w => (r.self h w).conj h' h') (fun _ => rfl) (E.proj g' i δ' v)
  rw [r.cores h h' E f f1 f2 _ e, ← r.cores h h' E _ (E.proj_σ h) (E.proj_inc h) _ e, ← sub_eq_zero, ← map_sub]
  exact E.proj_eq_zero h h' (r.conj h h') r.mem _ (by simp [E.proj_inc h'])
end

theorem isSec_proj [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [F'.fixingSubgroup.Normal] [HasQuad F] [HasQuad F'] (E : Space c)
    {χ χ' : Θ → PadicAbsoluteGaloisGroup₂ p → Cˣ} {δ : Θ → Fˣ →ₜ* Cˣ} {δ' : Θ → F'ˣ →ₜ* Cˣ} (r : ∀ θ, Rel B K g g' F F' s (χ θ) (χ' θ))
    (h : ∀ θ, c.Fits g i (δ θ) (χ θ)) (h' : ∀ θ, c.Fits g' i (δ' θ) (χ' θ)) {M : Submonoid (Θ → C)} {U : Set Θ} (ne : U.Nonempty) (fam : IsFam M U δ)
    {x : ∀ θ, H (δ' θ)} (hx : IsSec M U x) : IsSec M U fun θ => E.proj g i (δ θ) (E.σ (gal s)⁻¹ (E.inc g' i _ (x θ))) := by
  obtain ⟨R, η', u', X, hX⟩ := hx.exists_fn ne
  obtain ⟨η, u⟩ := R.exists_is fam
  have up {F : PField p} {η} {δ : Θ → Fˣ →ₜ* Cˣ} {s} (u : R.IsUniversalCharacter₂ η δ) (e : ∀ θ, Conj s (ofChar (δ θ)) (ofChar (δ' θ))) : Conj s (ofChar η) (ofChar η') :=
    ⟨(e ne.some).conj_mem, fun g => Matrix.ext fun _ _ => R.ext fun x hx => by
      rw [Blk.ofChar_apply, Blk.ofChar_apply, (u x hx).eq, (u' x hx).eq]; exact congrFun₂ ((e x).eq g) () ()⟩
  have a θ := (r θ).conj (h θ) (h' θ)
  have b w θ := ((r θ).self (h θ) w).conj (h' θ) (h' θ)
  obtain ⟨y, e⟩ := Blk.Pull.norm_mem (up u a) (fun w => up u' (b w)) (fun _ => rfl) X
  obtain ⟨Y, hY⟩ : ∃ Y : ∀ θ, H (δ θ), ∀ θ m, (u θ m).map y = Y θ := by
    classical exact ⟨fun θ => if m : θ ∈ U then (u θ m).map y else 0, fun θ m => by simp only [m, dite_true]⟩
  have key θ (m : θ ∈ U) := (r θ).cores (h θ) (h' θ) E _ (E.proj_σ (h θ)) (E.proj_inc (h θ))
    (fun q : weil F ⧸ (Blk.Pull.hom (up u a)).range => q.out) (x := x θ) (y := Y θ) (by
      rw [← hY θ m, ← hX θ m]
      refine ((u θ m).over.map_pull (u' θ m).over (up u a) (a θ) y).symm.trans ?_
      rw [e, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [LinearMap.map_smulₛₗ, (u θ m).eq]
      exact congrArg _ ((u' θ m).over.map_pull (u' θ m).over _ (b _ θ) X))
  exact ((u.isSec y hY).smul (.const _)).congr fun θ m => (key θ m).symm

end ArtinSoluble.L.Purity₂.Mod.HolomorphyAverages
