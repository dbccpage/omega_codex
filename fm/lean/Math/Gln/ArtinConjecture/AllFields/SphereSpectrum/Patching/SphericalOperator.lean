import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.BidiagonalWord
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.IteratedPatching
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.PatchedLink
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
namespace Word
open Tate
variable {p : ℕ} [Fact p.Prime] [StableData p] [Stable p] [StableOps p] {J : Type} [SmallCategory J]

section
variable {A B α : Type} [CommRing A] [Algebra (ZMod p) A] [CommGroup B] {β : B →* A} (w : List α)

abbrev pwL (X : LinearComplexDiagram A J) : LinearComplexDiagram A J :=
  ⟨fun j => pw w (X.obj j), fun φ => blockDiagonalMap w (X.map φ), fun φ => isHom_diagonal w (X.isHom φ), fun j _ => funext fun _ => X.map_id j _,
    fun φ ψ _ => funext fun _ => X.map_comp φ ψ _⟩

theorem isPi_power_diagram (X : LinearComplexDiagram A J) : IsPi (fun _ : Fin (w.length + 1) => X.cx p β) ((pwL w X).cx p β) fun m _ x => x m :=
  ⟨fun m => ⟨⟨fun _ _ _ => rfl, fun _ _ _ a => mem_cast (a m), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ x a => ⟨x, a, fun _ => rfl⟩, fun _ _ _ _ => funext⟩

abbrev powerObj (X : Obj p β J) : Obj p β J := ⟨pwL w X.toLinearComplexDiagram, fun j => have := X.proj j
  .of_equiv (DFinsupp.linearEquivFunOnFintype (R := A) (M := fun _ : Fin (w.length + 1) => X.obj j)), (StableOps.pi (fun _ => X.lift) (isPi_power_diagram w _)).choose⟩

theorem sph_at (X : Obj p β J) (m) : Sph (𝟭 _) (powerObj w X).lift X.lift 0 fun _ x => x m := (StableOps.pi (fun _ => X.lift) (isPi_power_diagram w _)).choose_spec.1 m

theorem sph_to {T X : Obj p β J} (f : ∀ j, T.obj j →ₗ[A] pw w (X.obj j)) (h : ∀ m, Sph (𝟭 _) T.lift X.lift 0 fun j x => f j.1 x m) :
    Sph (𝟭 _) T.lift (powerObj w X).lift 0 fun j => f j.1 := (isPi_power_diagram w _).sph_to (sph_at w X)
  ⟨⟨fun j => (f j.1).map_add, fun j _ _ a m => (h m).isMap.deg j a, fun φ x => funext fun m => (h m).isMap.nat φ x⟩,
    fun j x => funext fun m => (h m).isMap.comm j x⟩ h

variable (Y : Layer p β J α)

theorem spherical_inn : Sph (𝟭 _) Y.X.lift (powerObj w Y.X').lift 0 fun j => inn w (Y.ι j.1) := sph_to w (fun j => inn w (Y.ι j)) fun m => by
  simp only [blockInclusion_apply]; cases w[m.1]?; exacts [Y.sph_ι, sph_zero]

theorem sph_out : Sph (𝟭 _) (powerObj w Y.R).lift Y.X.lift 0 fun j => out w (Y.π j.1) := (sph_at w Y.R 0).post Y.sph_π

theorem sphereSpectrum_bidiagonal : Sph (𝟭 _) (powerObj w Y.R).lift (powerObj w Y.X').lift 0 fun j => auxiliaryComponent₄ w (Y.ι j.1 ∘ₗ Y.π j.1) (Y.Z · j.1) :=
  sph_to w (T := powerObj w Y.R) (fun j => auxiliaryComponent₄ w (Y.ι j ∘ₗ Y.π j) (Y.Z · j)) fun m => by
    have h := (sph_at w Y.R m).post (n := 0) (Y.sph_π.post (n := 0) Y.sph_ι)
    simp only [bidiagonal_apply]
    rcases w[m.1]? with _ | a
    exacts [h.sub sph_zero, h.sub ((sph_at w Y.R (m + 1)).post (Y.sph_Z a))]

theorem isEquiv_π (j) : Ch.IsEquiv A 0 (Y.π j) := have := Y.R.proj j; have := Y.X.proj j
  (Y.qis j).isEquiv (DGModule.isDG _) (DGModule.isDG _) (Y.lπ.isHom j)

theorem exists_factor {P X Y : Cx p J} {a : Lift P} {b : Lift X} {c : Lift Y} {f : ∀ j, P.M j → Y.M j} {g : ∀ j, X.M j → Y.M j} (free : P.Free)
    (hf : Sph (𝟭 J) a c 0 f) (hg : Sph (𝟭 J) b c 0 g) (q : ∀ j, IsQuasiIsomorphism (g j)) :
    ∃ l : ∀ j, P.M j → X.M j, Sph (𝟭 J) a b 0 l ∧ Null (𝟭 J) P Y 0 fun j x => f j x - g j (l j x) := by
  obtain ⟨l, m, n⟩ := free.exists_lift (u := 𝟭 J) (e := 0) hg.isMap q hf.isMap
  exact ⟨l, hg.cancel_target (n := 0) q m (hf.of_null (n.neg.congr fun _ _ => neg_sub _ _)), n⟩

theorem cl_null {P Y : Cx p J} {f g : ∀ j, P.M j → Y.M j} (h : Null (𝟭 J) P Y 0 fun j x => f j x - g j x) (j) {x} (c : d x = 0) : cl (f j x) = cl (g j x) := by
  obtain ⟨h, n, e⟩ := h
  exact cl_eq.2 ⟨h j x, sub_eq_iff_eq_add'.1 ((e j x).trans (by rw [c, n.map_zero]; exact add_zero _))⟩
end

variable [StableUniv p] {ι κ : Type} {A B α : ι → Type} [∀ i, CommRing (A i)] [∀ i, Algebra (ZMod p) (A i)] [∀ i, CommGroup (B i)] [Field κ]
  [Algebra (ZMod p) κ] {β : ∀ i, B i →* A i} {ξ : (∀ i, A i) →+* κ} (pt : Patchable p β (Units.coeHom κ) ξ) (Y : ∀ i, Layer p (β i) J (α i))
  (w : ∀ i, List (α i))

variable (ξ) in
abbrev unitsPatchedComplex (X : ∀ i, Obj p (β i) J) : Cx p (J × SingleObj κˣ) := patchedComplex p (Units.coeHom κ) ξ fun i => (X i).toLinearComplexDiagram

structure Oper where
  R : (unitsPatchedComplex ξ fun i => (Y i).X).Res
  y : ∀ j, R.P.M j → Patched ξ fun i => pw (w i) ((Y i).R.obj j.1)
  z : ∀ j, R.P.M j → R.P.M j
  isMap : IsMap (𝟭 _) R.P (unitsPatchedComplex ξ fun i => powerObj (w i) (Y i).R) 0 y
  sph : Sph (𝟭 _) ((pt.lift fun i => (Y i).X).res R) ((pt.lift fun i => (Y i).X).res R) 0 z
  left : Null (𝟭 _) R.P (unitsPatchedComplex ξ fun i => powerObj (w i) (Y i).X') 0 fun j x =>
    pat.map ξ 0 (fun i => inn (w i) ((Y i).ι j.1)) (R.ε j x) - pat.map ξ 0 (fun i => auxiliaryComponent₄ (w i) ((Y i).ι j.1 ∘ₗ (Y i).π j.1) ((Y i).Z · j.1)) (y j x)
  right : Null (𝟭 _) R.P (unitsPatchedComplex ξ fun i => (Y i).X) 0 fun j x => pat.map ξ 0 (fun i => out (w i) ((Y i).π j.1)) (y j x) - R.ε j (z j x)
  qis : ∀ j, IsQuasiIsomorphism (pat.map ξ 0 fun i => auxiliaryComponent₄ (w i) ((Y i).ι j ∘ₗ (Y i).π j) ((Y i).Z · j))
  conj : ∀ j, Conj (z j) (patchedOperator₂ ξ Y w j.1) (R.ε j)

theorem nonempty_oper (int : ∀ j, ∃ h, ξ h ≠ 0 ∧ ∀ i, Isog (h i) ((Y i).ι j)) : Nonempty (Oper pt Y w) := by
  choose h u int using int
  have cor (j) := corner ξ w (fun i => isEquiv_π (Y i) j) (f := fun i => (Y i).ι j) (fun i => (Y i).lι.isHom j) (fun i a => (Y i).isHom a j) (u j).isUnit (int j)
    fun i a => (Y i).htpy a j
  obtain ⟨R⟩ := (unitsPatchedComplex ξ fun i => (Y i).X).nonempty_res
  have sε := (pt.lift fun i => (Y i).X).sph_res R
  have si := pt.sph' (fun i => (Y i).X) (fun i => powerObj (w i) (Y i).X') (fun i j => inn (w i) ((Y i).ι j)) fun i => spherical_inn (w i) (Y i)
  have sb := pt.sph' (fun i => powerObj (w i) (Y i).R) (fun i => powerObj (w i) (Y i).X') (fun i j => auxiliaryComponent₄ (w i) ((Y i).ι j ∘ₗ (Y i).π j) ((Y i).Z · j))
    fun i => sphereSpectrum_bidiagonal (w i) (Y i)
  have so := pt.sph' (fun i => powerObj (w i) (Y i).R) (fun i => (Y i).X) (fun i j => out (w i) ((Y i).π j)) fun i => sph_out (w i) (Y i)
  obtain ⟨y, sy, l⟩ := exists_factor R.free (sε.post si) sb fun j => (cor j.1).1
  obtain ⟨z, sz, r⟩ := exists_factor R.free (sy.post so) sε R.qis
  exact ⟨R, y, z, sy.isMap, sz, l, r, fun j => (cor j).1, fun j => ⟨toZ (R.P.isDG j), toZ (pat.isDifferentialGraded_patched _ _), cm' sz.isMap j,
    .of (pat.isHom_map fun i => isHom_word _ ((Y i).isHom · j.1)), cm' R.isMap j, R.qis j, fun x c => (cl_null r j c).symm.trans
      ((cor j.1).2 _ _ ((cm' sy.isMap j).cyc c) ((cm' R.isMap j).cyc c) (cl_null l j c).symm)⟩⟩

end Word

end ArtinAllFields.SphereSpectrum.Pat
