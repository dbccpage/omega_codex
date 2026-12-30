import Gln.ArtinConjecture.AllFields.GaloisPoints.FreePoints
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.PointSymmetries.Scaling
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.PointSymmetries.Conjugation
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.PointSymmetries.Duality
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
  {A R : Type} [CommRing A] [IsCNL A] [CommRing R] [Algebra A R] {P : GPt F n R}

def GPt.scale (P : GPt F n R) (u : Fin n → Rˣ) : GPt F n R :=
  let s (y : Mat n R) : Mat n R := .of fun i l => wt (fun j => (u j).1) l i * y i l
  ⟨fun j => (u j)⁻¹.1 * P.t j, fun g => ⟨s (P.x g).y, fun j => u j * (P.x g).e j⟩, fun v => s (P.k v), P.η⟩

theorem IsFlagged.scale (h : IsFlagged S A P) (u) :
    IsFlagged S A (P.scale u) ∧ (P.scale u).δ = P.δ ∧ ∀ g, ((P.scale u).mat g).charpoly = (P.mat g).charpoly :=
  ArtinAllFieldsProofs.YSymm.isFlagged_scale h u
theorem IsPt.scale (h : IsPt b S A P) (u) : IsPt b S A (P.scale u) :=
  ArtinAllFieldsProofs.YSymm.pt_scale h u

structure GPt.ConjBy (P P' : GPt F n R) (u : Mat n R) : Prop where
  t : P'.t = P.t
  x : ∀ g, groupLaw₂ P.t (P'.x g) ⟨u, 0⟩ = groupLaw₂ P.t ⟨u, 0⟩ (P.x g)
  k : ∀ v, Wild v → ∃ β ∈ tri n R (up v), triangularAlgebraMul P.t u (P.k v) = triangularAlgebraMul P.t (P'.k v) β
  η : P'.η = P.η
  δ : ∀ v, Wild v → ∀ g ∈ Dec v, ∀ i, P'.δ v i g = P.δ v i g

theorem IsFlagged.exists_conj (h : IsFlagged S A P) (ht : ∀ j, P.t j ∈ Ring.jacobson R) {u} (hu : IsUnit (Ot.of P.t u)) :
    ∃ P', P.ConjBy P' u ∧ IsFlagged S A P' ∧ ∀ b, IsPt b S A P → IsPt b S A P' :=
  let ⟨P', e₁, e₂, e₃, e₄, e₅, h'⟩ := ArtinAllFieldsProofs.YSymm.exists_conj h ht hu; ⟨P', ⟨e₁, e₂, e₃, e₄, e₅⟩, h'⟩
theorem IsLocPt.exists_conj [IsCNL R] (h : IsLocPt b S P) {u : Mat n R} (hu : ∀ i l, (u - 1) i l ∈ maximalIdeal R) :
    ∃ P', P.ConjBy P' u ∧ IsLocPt b S P' :=
  let ⟨P', e₁, e₂, e₃, e₄, e₅, h'⟩ := ArtinAllFieldsProofs.YSymm.exists_loc_conj h hu; ⟨P', ⟨e₁, e₂, e₃, e₄, e₅⟩, h'⟩

open TrivSqZeroExt in
theorem IsLocPt.exists_scaled [IsCNL R] (h : IsLocPt b S P) (j : Fin n) : ∃ φ : Y n b S →+* DualNumber R, IsLocalHom φ ∧ ((upt n b S).map φ).map fst = P ∧
    let s (y : Mat n R) : Mat n R := .of fun i l => if i.1 ≤ j.1 ∧ j.1 < l.1 then y i l else 0
    ((upt n b S).map φ).map snd = ⟨Pi.single j (-P.t j), fun g => ⟨s (P.x g).y, Pi.single j ((P.x g).e j)⟩, fun v => s (P.k v), 0⟩ := by
  obtain ⟨_, _, -⟩ := ArtinAllFieldsProofs.YSymm.exists_dual (R := R)
  let u (a : Fin n) : (DualNumber R)ˣ := ⟨1 + inr (if a = j then 1 else 0), 1 - inr (if a = j then 1 else 0), by split_ifs <;> ext <;> simp, by split_ifs <;> ext <;> simp⟩
  have w i l : wt (fun a => (u a).1) l i = 1 + inr (if i.1 ≤ j.1 ∧ j.1 < l.1 then 1 else 0) := by
    rw [wt, Fintype.prod_eq_single j fun a h => by simp [u, h]]; split_ifs <;> simp [u]
  have e : ((P.map (inlHom R R)).scale u).map fst = P := by simp only [GPt.scale, w]; ext <;> simp [u, apply_ite fst]
  have h' := h.map (inlHom R R)
  obtain ⟨φ, l, k⟩ := IsLocPt.exists_hom ⟨h'.1.scale u, h'.2, fun c a => h.3 c (by
    rw [isUnit_iff_isUnit_fst, fst_sub, ← GPt.coord_map _ fst, e] at a
    convert a; cases c <;> simp [GPt.coord, Frame.o, Matrix.one_apply, apply_ite fst])⟩
  refine ⟨φ, l, k ▸ e, ?_⟩
  simp only [k, GPt.scale, w]
  ext <;> simp +contextual [u, Pi.single_apply, neg_ite, apply_ite snd]

variable (b S)
theorem exists_euler (j : Fin n) : ∃ ξ : Derivation ℤ (Y n b S) (Y n b S),
    let P := upt n b S
    let s (y : Mat n (Y n b S)) : Mat n (Y n b S) := .of fun i l => if i.1 ≤ j.1 ∧ j.1 < l.1 then y i l else 0
    P.map ξ = ⟨Pi.single j (-P.t j), fun g => ⟨s (P.x g).y, Pi.single j ((P.x g).e j)⟩, fun v => s (P.k v), 0⟩ := by
  obtain ⟨φ, _, a, c⟩ := (isLocPt_universalPoint n b S).exists_scaled j
  have := (ArtinAllFieldsProofs.YSymm.exists_dual (R := Y n b S)).2.2
  have e : (TrivSqZeroExt.fstHom (Y n b S) (Y n b S) (Y n b S)).toRingHom.comp φ = .id _ := Y.hom_ext a
  have e x : (φ x).fst = x := RingHom.congr_fun e x
  exact ⟨Univ.toDer (s := ∅) (d := fun x => (φ x).snd) ⟨by simp, by simp [e, mul_comm], by simp⟩, c⟩

theorem exists_inner (m : Mat n (Y n b S)) : ∃ ξ : Derivation ℤ (Y n b S) (Y n b S),
    let P := upt n b S
    (∀ j, ξ (P.t j) = 0) ∧ (∀ w i, ξ (P.η w i) = 0) ∧ (∀ g, (P.x g).y.map ξ = algebraCommutator P.t m (P.x g).y ∧ ∀ j, ξ ((P.x g).a P.t j) = 0) ∧
      ∀ v, Wild v → ∃ β ∈ tri n _ (up v), (P.k v).map ξ = triangularAlgebraMul P.t m (P.k v) + triangularAlgebraMul P.t (P.k v) β :=
  ArtinAllFieldsProofs.YSymm.exists_inner m

def GPt.flagVec (P : GPt F n R) (α : Root F n) : GPt F n R :=
  ⟨0, fun _ => ⟨0, 0⟩, Pi.single α.v (triangularAlgebraMul P.t (P.k α.v) (Matrix.single α.k α.i 1)), 0⟩

theorem exists_flagVec (α : Root F n) (f : Y n b S →+* R) (hf : (upt n b S).rootIdeal α ≤ RingHom.ker f) :
    let P := upt n b S
    ∃ d ∈ Der f ∅, P.map d = (P.map f).flagVec α ∧
      ∀ g ∈ Dec α.v, ∀ i, d (P.δ α.v i g) = rootVec α.i α.k i • f (P.t α.j * (P.loc α.v g).y α.i α.k) :=
  ArtinAllFieldsProofs.YSymm.exists_flagVec α f hf

end ArtinAllFields.Gal
