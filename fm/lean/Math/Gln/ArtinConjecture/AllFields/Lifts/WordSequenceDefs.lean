import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.WeightTwistDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.ToriDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPointDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.DirectSystemDefs
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.LayerDefs
noncomputable section
namespace ArtinAllFields.GaloisLifts
open CategoryTheory ArtinSoluble Fld Iwasawa IsLocalRing CyclicPatchedModules SphereSpectrum
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {O κ : Type} [CommRing O] [IsCoef p O] [Field κ] [IsCoef p (WittVector p κ)]

abbrev Stalk (p : ℕ) [Fact p.Prime] (κ Γ : Type) [Field κ] [CommGroup Γ] [TopologicalSpace Γ] : Type := Iwasawa (WittVector p κ) Γ

section
variable {F : Fld E} {S : F.Lev} {N : ℕ} (y : (ℕ → S.𝔸 O N) →+* κ)

structure IsTaylor (Y : (ℕ → S.𝔸 O N) →+* Stalk p κ (S.Tor N)) : Prop where
  res : ∀ a, WittVector.constantCoeff (aug _ _ (Y a)) = y a
  chr : ∀ t, base Y (of O t) = WittVector.teichmuller p (base y (of O t)) • of (WittVector p κ) t

structure IsPart (Pa : Patched E O) (z : ℕ → List (S.LevelClassGroup → S.𝔸 O N)) (I : Ideal (Stalk p κ (S.Tor N))) : Prop where
  interior : S.IsInterior (base y).chr
  cuts : let e := OperatorCalculus.seq fun m => (Pa.ch (.id (S.Tor N))).word Set.univ (z m)
    ∃ Y v, IsTaylor y Y ∧ OperatorCalculus.OneModule Y e (topDeg F N) ∧ OperatorCalculus.Defines Y (maximalIdeal _) e (topDeg F N) I v
end

variable {L : ℕ → Fld E} (le : ∀ k, L k ≤ L 0) (S : (L 0).Lev) (N n : ℕ)

abbrev TorOf (k : ℕ) : Type := (S.above (le k)).Tor N

variable (O) in
structure Probes (s : ℕ) where
  𝔽 : Type
  [field : Field 𝔽]
  [finite : Finite 𝔽]
  lift : 𝔽 → O
  hom : ∃ f : 𝔽 →+* ResidueField O, ∀ a, residue O (lift a) = f a
  φ : S.LevelClassGroup → Fin s → 𝔽 × S.Tor N
  a : ∀ k, (S.above (le k)).LevelClassGroup → Fin s → 𝔽
  t : ∀ k, (S.above (le k)).LevelClassGroup → Fin s → TorOf le S N k
  smooth : ∀ k, IsLocallyConstant (a k)
  cont : ∀ k, Continuous (t k)
  down : ∀ k ≤ n, ∀ c j, φ (downCl le S n k c) j = (a k c j ^ p ^ (n - k), layerTorusNorm le S N n k (t k c j))

variable {le S N n} in
def Probes.letter {s : ℕ} (W : Probes O le S N n s) (k : ℕ) (j : Fin s) (c : (S.above (le k)).LevelClassGroup) : (S.above (le k)).𝔸 O N :=
  W.lift (W.a k c j) • of O (W.t k c j)

variable {le S N} in
def H1 (Pa : Patched E O) (I : ∀ k, Ideal (Stalk p κ (TorOf le S N k))) : Prop :=
  ∃ (s : ℕ) (W : Probes O le S N n s) (z : ℕ → List (Fin s)) (y : (ℕ → S.𝔸 O N) →+* κ),
    (∀ n' ≤ n, ∃ φ : S.LevelClassGroup → Fin s → W.𝔽 × S.Tor N, letI := W.field
      ∀ k ≤ n', ∀ c j, φ (downCl le S n' k c) j = (W.a k c j ^ p ^ (n' - k), layerTorusNorm le S N n' k (W.t k c j))) ∧
    ∀ k ≤ n, IsPart (movedPointPullback y ((S.above (le k)).toTor S N (le k))) Pa (fun m => (z m).map (W.letter k)) (I k)

variable {le S N n} in
theorem H1.mono {Pa : Patched E O} {I : ∀ k, Ideal (Stalk p κ (TorOf le S N k))} (h : H1 n Pa I) {n'} (l : n' ≤ n) : H1 n' Pa I := by
  obtain ⟨s, W, z, y, d, h⟩ := h
  obtain ⟨φ, down⟩ := d n' l
  exact ⟨s, { W with φ, down }, z, y, fun m k => d m (k.trans l), fun m k => h m (k.trans l)⟩

variable {le S N} in
def LettersDescendFromTopLayer (Pa : Patched E O) (I : ∀ k, Ideal (Stalk p κ (TorOf le S N k))) : Prop :=
  ∃ (s : ℕ) (W : Probes O le S N n s) (z : ℕ → List (Fin s)) (y : (ℕ → S.𝔸 O N) →+* κ),
    ∀ k ≤ n, IsPart (movedPointPullback y ((S.above (le k)).toTor S N (le k))) Pa (fun m => (z m).map (W.letter k)) (I k)

instance {Pa : Patched E O} {I : ∀ k, Ideal (Stalk p κ (TorOf le S N k))} : CoeOut (H1 n Pa I) (LettersDescendFromTopLayer n Pa I) :=
  ⟨fun ⟨s, W, z, y, _, h⟩ => ⟨s, W, z, y, h⟩⟩

def IsLayers {κ α Γ : Type} [Field κ] [CommGroup Γ] [TopologicalSpace Γ] {n : ℕ} (X : GammaSpaceModel.Ladders α p κ n) (j k : ℕ)
    (ν : GammaSpaceModel.Lat α (p ^ n) → Γ) (Λ : ℕ → Set Γ) (I : Ideal (Stalk p κ Γ)) : Prop :=
  ∃ (M : ℕ ⥤ ModuleCat.{0} (Stalk p κ Γ)) (d : ℕ),
    (∀ c, Tr.IsFunctions (Ideal.Quotient.mk (Ideal.span {(p : WittVector p κ) ^ j})) (Λ c) (M.obj c)) ∧
    (∀ {c c'} (f : c ⟶ c'), Function.Injective (M.map f)) ∧ (∀ c, ∀ i < d, Subsingleton ((GammaSpaceModel.H (ZMod (p ^ j)) i).obj (X.obj k c))) ∧
    ∀ i, ∃ e : ∀ c, (GammaSpaceModel.H (ZMod (p ^ j)) (i + d)).obj (X.obj k c) ≃+ Tr.tor (M.obj c) I i, ∀ {c c'} (h : c ≤ c') t (b : κˣ) x,
      e c' ((GammaSpaceModel.H _ _).map (X.map h (GammaSpaceModel.Lat.norm α (p ^ k) (p ^ n) t) (b ^ p ^ (n - k))) x) =
        ((Tor _ i).map (M.map (homOfLE h))).app _ ((algebraMap _ (Stalk p κ Γ) (Tr.teich p κ b) * of _ (ν t)) • e c x)

def HasLadders (Pa : Patched E O) : Prop :=
  ∀ {L : ℕ → Fld E} {le : ∀ k, L k ≤ L 0} {S : (L 0).Lev} {N n s : ℕ} (T : ℕ → Tori le S (N + 1) n), (∀ k ≤ n, (S.above (le k)).Ample) →
    (∀ c, ∃ π : (T (c + 1)).𝒬 →* (T c).𝒬, (∀ x, π ((T (c + 1)).g x) = (T c).g (π x)) ∧ ∀ k ≤ n, ∀ t, π ((T (c + 1)).q k t) = (T c).q k t) →
    (∀ c, (T c).c = (T 0).c) → (∃ C, ∀ c ≥ C, T c = T C) →
  ∀ ν : GammaSpaceModel.Lat (Fin s) (p ^ n) →* TorOf le S (N + 1) n, (∀ c t, (T c).q n (ν (GammaSpaceModel.Lat.rot _ _ (.ofAdd 1) t)) = (T c).g ((T c).q n (ν t))) →
  ∀ {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p] [IsCoef p (WittVector p κ)] (I : ∀ k, Ideal (Stalk p κ (TorOf le S (N + 1) k))),
    LettersDescendFromTopLayer n Pa I → ∀ j ≠ 0,
  ∃ (κ' : Type) (_ : Field κ') (_ : IsAlgClosed κ') (_ : CharP κ' p) (ι : κ →+* κ') (X : GammaSpaceModel.Ladders (Fin s) p κ' n),
    ∀ k ≤ n, ∀ h : L n ≤ L k, IsLayers X j k ((S.above (le n)).toTor (S.above (le k)) _ h ∘ ν) (fun c => {t | (T c).q k t = 1})
      (((I k).map ((S.above (le k)).onFlags _ _)).map (mapCoeff _ (WittVector.map ι)))

end ArtinAllFields.GaloisLifts
