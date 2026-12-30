import Gln.ArtinConjecture.AllFields.GaloisPoints.TripleProductDefs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.DualNumbers
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.MatrixEquivalence
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Gal.Mx
open ArtinSoluble Module Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A k ι m : Type} [CommRing A]
  [Fintype ι] [DecidableEq ι] [Field k] [Algebra A k] [Fintype m] [DecidableEq m] {ρ : MatRep F.G ι A} {B : Matrix m m A}
  {d : Derivation ℤ A k} {ξ : F.G → k}

variable (ρ d ξ) in
def Twists : Prop := ∀ g i j, d (ρ g i j) = ξ g * algebraMap A k (ρ g i j)

theorem Twists.thick (h : Twists ρ d ξ) (a : ∀ g h, ξ (g * h) = ξ g + ξ h) : thick (ρ.base k) ξ = jet d ρ := by
  rw [Gal.thick, dif_pos a]
  ext g (i | i) (j | j)
  exacts [rfl, (h g i j).symm, rfl, rfl]

theorem Twists.selmerCorank (h : Twists ρ d ξ) (a : ∀ g h, ξ (g * h) = ξ g + ξ h) (hd : Bdd d) {u}
    (P : PresAll ρ (inertiaOff F.G S.set) (S.set \ E.P) B u) :
    selmerCorank A S (Gal.thick (ρ.base k) ξ) = matrixNullity (dbl (B.map (algebraMap A k)) (B.map d)) := by
  rw [h.thick a]; exact (P.deriv hd).finrank

theorem versal [CharP k p] (bd : ∀ d : Derivation ℤ A k, Bdd d) {Z} (hv : IsVersal A S (ρ.base k) Z) {u}
    (h : Presents (ρ.H1 A S.set (S.set \ E.P)) B u) {U : Type}
    (der : U → Derivation ℤ A k) (ξ : U → F.G → k) (hξ : ∀ a, Twists ρ (der a) (ξ a))
    (sp : ∀ x ∈ S.homs k, (∀ g ∈ Z, x g = 0) → x ∈ Submodule.span k (Set.range ξ)) (dσ : Derivation ℤ A A) {B' : Matrix m m A}
    (hσ : ∀ g i l, (p : A) ∣ dσ (ρ g i l) - sigma F A g * ρ g i l) (hB : ∀ i l, (p : A) ∣ dσ (B i l) - B' i l)
    {C} (hC : C ∈ rels (B.map (algebraMap A k)) (B'.map (algebraMap A k)))
    (o : ∀ a, trace (C.1 * B.map (der a) + C.2 * B'.map (der a)) = 0) : C = 0 := by
  obtain ⟨r, r', V, h1, h2, le, hV, hZ, H⟩ := hv
  have P := presAll h
  have c0 {a b : A} (h : (p : A) ∣ a - b) : algebraMap A k a = algebraMap A k b := by
    simpa [sub_eq_zero] using map_dvd (algebraMap A k) h
  have c1 (d : Derivation ℤ A k) {a b : A} (h : (p : A) ∣ a - b) : d a = d b := by
    obtain ⟨c, e⟩ := h
    simpa [sub_eq_zero, Algebra.smul_def] using congrArg d e
  have tσ : Twists ρ (push k dσ) (sigma F k) := fun g i j => by
    simp only [push_apply, c0 (hσ g i j), _root_.map_mul, sigma, _root_.map_natCast]
  have eB : B.map (push k dσ) = B'.map (algebraMap A k) := by ext i j; exact c0 (hB i j)
  let X (B : Matrix m m A) : Derivation ℤ A k →ₗ[k] Matrix m m k := ⟨⟨fun d => B.map d, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let Γ : Submodule k (Derivation ℤ A k × (F.G → k)) :=
    { carrier := {x | Twists ρ x.1 x.2 ∧ trace (C.1 * X B x.1 + C.2 * X B' x.1) = 0}
      zero_mem' := by simp [Twists]
      add_mem' := fun a b => ⟨fun g i j => by simp [a.1 g i j, b.1 g i j, add_mul], by
        simp only [Prod.fst_add, _root_.map_add, mul_add]; rw [add_add_add_comm, trace_add, a.2, b.2, add_zero]⟩
      smul_mem' := fun c _ a => ⟨fun g i j => by simp [a.1 g i j, mul_assoc], by
        simp only [Prod.smul_fst, _root_.map_smul, mul_smul_comm, ← smul_add, trace_smul, a.2, smul_zero]⟩ }
  obtain ⟨D, hD⟩ : ∃ D : V →ₗ[k] Derivation ℤ A k, ∀ v, (D v, v.1) ∈ Γ := by
    let f := LinearMap.snd k _ _ ∘ₗ Γ.subtype
    have : V ≤ LinearMap.range f := fun x hx =>
      Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact ⟨⟨(der a, ξ a), hξ a, o a⟩, rfl⟩) (sp x (le hx) (hZ x hx))
    obtain ⟨g, hg⟩ := projective_lifting_property f.rangeRestrict (Submodule.inclusion this) f.surjective_rangeRestrict
    refine ⟨LinearMap.fst k _ _ ∘ₗ Γ.subtype ∘ₗ g, fun v => ?_⟩
    rw [← show (g v).1.2 = v.1 from congrArg Subtype.val (LinearMap.congr_fun hg v)]
    exact (g v).2
  rw [tσ.selmerCorank (fun g h => by simp [sigma, S.σ_mem.1 g h]) (bd _) P, eB] at h2
  refine rel_eq_zero _ _ (X B ∘ₗ D) (X B' ∘ₗ D) ((P k).finrank.symm.trans h1) h2 hV (fun v a b => ?_) hC fun v => (hD v).2
  have t : Twists ρ (D v) v := (hD v).1
  refine Subtype.ext (H v v.2 ((t.selmerCorank (le v.2).1 (bd _) P).trans a) ?_)
  have t' : Twists (jet dσ ρ) (D v) v := by
    rintro g (i | i) (j | j)
    · exact t g i j
    · show D v (dσ (ρ g i j)) = _ * algebraMap A k (dσ (ρ g i j))
      rw [c0 (hσ g i j), c1 _ (hσ g i j), sigma, ← nsmul_eq_mul, map_nsmul, map_nsmul, t, mul_smul_comm]
    · simp [jet_apply, blk]
    · exact t g i j
  rw [tσ.thick (fun g h => by simp [sigma, S.σ_mem.1 g h]), ← jet_base, t'.selmerCorank (le v.2).1 (bd _) (P.jet dσ), ← b]
  refine congrArg₂ (fun x y => matrixNullity (dbl x y)) ?_ ?_ <;> ext (i | i) (j | j)
  exacts [rfl, c0 (hB i j), map_zero (algebraMap A k), rfl, rfl, c1 (D v) (hB i j), map_zero (D v), rfl]

end ArtinAllFields.Gal.Mx
