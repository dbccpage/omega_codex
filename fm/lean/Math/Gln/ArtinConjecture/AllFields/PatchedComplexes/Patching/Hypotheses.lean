import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.HypothesisDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Support
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearFormDefs
import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
import Gln.ArtinConjecture.AllFields.Monodromy.AmpleLevels
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble Iwasawa Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p}

structure Chains {F : Fld E} (S : F.Lev) (N : ℕ) (Λ : Type) [CommRing Λ] where
  Y : Set (S.Fam N) → Cx Λ
  Z : ∀ 𝒮 (T : F.Lev), (T.LevelClassGroup → Λ) → (Y 𝒮 ⟶ Y 𝒮)
  hecke : ∀ 𝒮, F.Prime → ℕ → (Y 𝒮 ⟶ Y 𝒮)

variable (E) in
structure Patched (O : Type) [CommRing O] where
  ch : ∀ {F : Fld E} {S : F.Lev} {N : ℕ} {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ],
    (S.Tor N →ₜ* Γ) → Chains S N (Iwasawa O Γ)
  katz : ∀ {F : Fld E} (S : F.Lev), Iwasawa O S.LevelClassGroup

variable {F : Fld E} {S : F.Lev} {N n : ℕ} {Λ O Γ : Type} [CommRing Λ] [IsLocalRing Λ] [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

inductive Name (S S' : F.Lev) (Λ : Type) [CommRing Λ] [IsLocalRing Λ] : Type
  | zeta (T : F.Lev) (h : S' ≤ T) (l : T.LevelClassGroup → Λ) (hl : IsLetter l)
  | hecke (w : Place p) (h : w ∉ S) (i : ℕ)

def Chains.op (C : Chains S N Λ) (𝒮 : Set (S.Fam N)) {S₁ S₂ : F.Lev} : Name S₁ S₂ Λ → (C.Y 𝒮 ⟶ C.Y 𝒮)
  | .zeta T _ l _ => C.Z 𝒮 T l
  | .hecke w _ i => C.hecke 𝒮 (F.prime w) i

def IsPar (δ : S.Tor N →ₜ* Γ) : Prop := ∃ ρ : Γ →ₜ* S.Tor N, ∀ t, ρ (δ t) = t

def shift {T : F.Lev} (χ : T.LevelClassGroup →ₜ* Γ) : Iwasawa O T.LevelClassGroup →+* Iwasawa (Iwasawa O Γ) T.LevelClassGroup := ((Pt.univ O Γ).pull χ).taylor

def Kills (𝔟 : Ideal (Iwasawa O Γ)) (χ : S.LevelClassGroup →ₜ* Γ) (l : S.LevelClassGroup → Iwasawa O Γ) : Prop :=
  IsLetter l ∧ ∀ j ∈ S.J O, integ (shift χ j) l ∈ 𝔟

variable (O) in
def divBy (χ : S.LevelClassGroup →ₜ* Γ) (f : F.G → ℤ_[p]) (g : S.LevelClassGroup) : Iwasawa O Γ := padicIntHom p O (f (S.out g)) • of O (χ g)⁻¹

namespace Patched
variable (Pa : Patched E O)

structure Basic (δ : S.Tor N →ₜ* Γ) (𝒮 : Set (S.Fam N)) : Prop where
  nonpos : ∀ i > 0, Subsingleton (((Pa.ch δ).Y 𝒮).X i)
  linear : ∀ T ≥ S, ∀ (c : Iwasawa O Γ) l l', IsLetter l → IsLetter l' →
    (Pa.ch δ).Z 𝒮 T (c • l + l') = c • (Pa.ch δ).Z 𝒮 T l + (Pa.ch δ).Z 𝒮 T l'
  degree : ∀ w ∉ S, (Pa.ch δ).hecke 𝒮 (F.prime w) 0 = 𝟙 _ ∧ ∀ i > N, (Pa.ch δ).hecke 𝒮 (F.prime w) i = 0
  comm : ∀ w ∉ S, ∀ i (a : Name S S _), Inter ⊥ 0 (mat ((Pa.ch δ).hecke 𝒮 (F.prime w) i)) ((Pa.ch δ).op 𝒮 a) ((Pa.ch δ).op 𝒮 a)
  euler : ∀ T ≥ S, ∀ w ∉ T, ∀ φ : F.G, w.IsFrob F.G φ → ∀ l : T.LevelClassGroup → Iwasawa O Γ, IsLetter l →
    Null ⊥ 0 (mat ((Pa.ch δ).Z 𝒮 (T.add w) (l ∘ lower (T := T.add w) fun _ => Or.inl) -
      ∑ i ∈ Finset.range (N + 1), (Pa.ch δ).Z 𝒮 T (fun g => l (g * T.toCl φ ^ i)) ≫ (Pa.ch δ).hecke 𝒮 (F.prime w) i))
  central : ∀ a ∈ S.U, Null ⊥ 0 ((of O (δ fun _ => a) - 1) • mat (𝟙 ((Pa.ch δ).Y 𝒮)))
  strata : ∀ 𝒮' ⊆ 𝒮, S.IsSupport 𝒮' → ∃ (K : Cx (Iwasawa O Γ)) (f : K ⟶ (Pa.ch δ).Y 𝒮) (g : (Pa.ch δ).Y 𝒮 ⟶ (Pa.ch δ).Y 𝒮'),
    IsSplit f g ∧ (∀ a : Name S S _, (Pa.ch δ).op 𝒮 a ≫ g = g ≫ (Pa.ch δ).op 𝒮' a) ∧
      ∀ b, (∀ I ∈ 𝒮, I ∉ 𝒮' → S.IsFamily I → b ∈ S.famIdeal O I) → ∃ k : ℕ, Nonempty (Homotopy (push O δ b ^ k • 𝟙 K) 0)
  ext : ∀ {Γ' : Type} [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] (φ : Γ →ₜ* Γ') δ', δ' = φ.comp δ →
    ∃ L : OperatorCalculus.Lift (push O φ).toRingHom ((Pa.ch δ).Y 𝒮) ((Pa.ch δ').Y 𝒮),
      (∀ T ≥ S, ∀ l, IsLetter l → L.map ((Pa.ch δ).Z 𝒮 T l) = (Pa.ch δ').Z 𝒮 T (push O φ ∘ l)) ∧
      ∀ w ∉ S, ∀ k, L.map ((Pa.ch δ).hecke 𝒮 (F.prime w) k) = (Pa.ch δ').hecke 𝒮 (F.prime w) k

def One (δ : S.Tor 1 →ₜ* Γ) (𝒮 : Set (S.Fam 1)) : Prop :=
  let C := Pa.ch δ
  let χ := δ.comp (S.glob 0)
  let I := (S.GlobalCharacterIdeal O 0).map (push O δ)
  ∃ (P : Cx (Iwasawa O Γ)) (ι : P ⟶ C.Y 𝒮) (π : C.Y 𝒮 ⟶ P), IsTermwiseFiniteFree P ∧ IsLine P ⊥ 0 I ∧ (∀ i > 0, Subsingleton (P.X i)) ∧
    Null ⊥ 0 (mat (ι ≫ π - 𝟙 P)) ∧
    (∀ T (h : S ≤ T), ∃ c : Oˣ, ∀ l, IsLetter l →
      Null I 0 (mat (C.Z 𝒮 T l ≫ π - ((c : O) • integ (shift (χ.comp (lower h)) (Pa.katz T)) l) • π))) ∧
    (∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → Null I 0 (mat (C.hecke 𝒮 (F.prime w) 1 ≫ π + of O (χ (S.toCl φ)) • π))) ∧
    ∀ l, Kills (Ideal.span {(p : Iwasawa O Γ)} ⊔ I) χ l →
      Null (Ideal.span {(p : Iwasawa O Γ)} ⊔ I) 0 (mat (C.Z 𝒮 S l - π ≫ ι ≫ C.Z 𝒮 S l))

def Framed (δ : S.Tor (n + 1) →ₜ* Γ) (e : ℕ → Bool) : Prop :=
  let C := Pa.ch δ
  let C' := Pa.ch (δ.comp (S.trunc n))
  let χ := δ.comp (S.glob (Fin.last n))
  let g : ℤ := F.d * n
  ∃ (r : ℕ) (b : Fin (r + 1) → S.H) (Φ : Frame r (C'.Y (S.ends e n)) (C.Y (S.ends e (n + 1)))),
    let u := fun a => of O (δ (S.emb (Fin.last n) (b a))) - 1
    S.IsUBasis b ∧ IsSplit (Φ.incl false) Φ.proj ∧
    Φ.Laws p u g (fun s => C'.Z _ S (divBy O χ fun x => if s = e n then 1 else F.ε x))
      (fun a => C'.Z _ S (divBy O χ fun x => (S.kummerClass (b a) x).val)) ∧
    (∃ (z : (S.LevelClassGroup → Iwasawa O Γ) → Φ.FrameOperator) (bound : ℤ → ℕ),
      (∀ l, IsLetter l → (z l).IsZeta p u g ∧ (z l).onX = C.Z _ S l ∧ (z l).onE = C'.Z _ S (conv (shift χ (Pa.katz S)) l)) ∧
      ∀ l l' (m : List (S.LevelClassGroup → Iwasawa O Γ)), Kills (spanPSupIU p u) χ l → Kills (spanPSupIU p u) χ l' → (∀ x ∈ m, IsLetter x) →
        (z l * (m.map z).prod * z l').IsPolar p u g bound) ∧
    (∀ T (h : S ≤ T), ∃ c : Oˣ, ∀ l, IsLetter l → ∃ f : Φ.FrameOperator, f.IsBdry u g ∧ f.onX = C.Z _ T l ∧
      f.onE = algebraMap O (Iwasawa O Γ) c • C'.Z _ T (conv (shift (χ.comp (lower h)) (Pa.katz T)) l)) ∧
    ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → ∀ i, ∃ f : Φ.FrameOperator, f.IsBdry u g ∧ f.onX = C.hecke _ (F.prime w) (i + 1) ∧
      f.onE = C'.hecke _ (F.prime w) (i + 1) - of O (χ (S.toCl φ)) • C'.hecke _ (F.prime w) i

def Level {w : Place p} (hw : w ∉ S) (φ : 𝔾 p) (δ : (S.add w).Tor N →ₜ* Γ) (𝒮 : Set (S.Fam N)) : Prop :=
  let T := S.add w
  let C := Pa.ch (δ.comp (S.toTor T N le_rfl))
  let X := fun g i => of O (δ (T.emb i (T.loc w g)))
  let 𝔡 : Ideal (Iwasawa O Γ) := .span {x | ∃ g ∈ w.I, ∃ i, x = X g i - 1}
  let 𝔟 := Ideal.span {(p : Iwasawa O Γ)} ⊔ 𝔡
  let Δ := ∏ x ∈ (Finset.univ : Finset (Fin N)).offDiag, (X φ x.1 - X φ x.2)
  ∃ (K : OperatorComplex (Iwasawa O Γ) (Name S T (Iwasawa O Γ))) (α : Mat K.X ((Pa.ch δ).Y (raise T 𝒮))) (β : Mat ((Pa.ch δ).Y (raise T 𝒮)) K.X) (k : ℕ),
    OperatorComplex.IsKoszul ((List.range N).map fun i =>
      (.hecke w hw (i + 1), (∏ j, (1 - Polynomial.C (X φ j) * Polynomial.X)).coeff (i + 1))) ⟨C.Y 𝒮, C.op 𝒮⟩ K ∧
    IsChainMapMod 𝔡 0 α ∧ (∀ a, (∀ v h i, a = .hecke v h i → v ∉ T) → Inter 𝔡 0 α (K.op a) ((Pa.ch δ).op _ a)) ∧
    IsChainMapMod 𝔟 0 β ∧ Null 𝔟 0 (β ∘[0] α - Δ ^ k • mat (𝟙 K.X)) ∧ Null 𝔟 0 (α ∘[0] β - Δ ^ k • mat (𝟙 ((Pa.ch δ).Y (raise T 𝒮))))

def Swap (δ : S.Tor N →ₜ* Γ) (𝒮 : Set (S.Fam N)) (v : S.primes) (s : Equiv.Perm (Fin N)) : Prop :=
  ∃ f : HomotopyEquiv ((Pa.ch (δ.comp (S.perm v s))).Y 𝒮) ((Pa.ch δ).Y 𝒮),
    ∀ a : Name S S _, Inter ⊥ 0 (mat f.hom) ((Pa.ch (δ.comp (S.perm v s))).op 𝒮 a) ((Pa.ch δ).op 𝒮 a)

def Bruhat (δ : S.Tor N →ₜ* Γ) (𝒮 : Set (S.Fam N)) (v : S.primes) (i j : Fin N) : Prop :=
  ∀ τ : Γ →ₜ* Γ, (∀ x, τ (τ x) = x) → τ.comp δ = δ.comp (S.perm v (.swap i j)) → (∀ x, ∃ h, τ x = x * δ (S.coroot v i j h)) →
    let C := Pa.ch δ
    let s := (push O τ).toRingHom
    let f := v.1.place.locDeg F.G
    ∃ (a : Fin (f + 1) → Iwasawa O Γ) (k : ℕ) (M : _ → Mat (C.Y 𝒮) _),
      IsBruhat s (augIdeal O (Set.range (δ.comp (S.coroot v i j)))) a (p ^ k) M ∧ ∀ J, J.card = f →
        (∀ l, IsLetter l → Inter ⊥ f (M J) (C.Z 𝒮 S l) ((twist s).map (C.Z 𝒮 S (s ∘ l)))) ∧
        ∀ w ∉ S, ∀ m, Inter ⊥ f (M J) (C.hecke 𝒮 (F.prime w) m) ((twist s).map (C.hecke 𝒮 (F.prime w) m))

def Conj (δ : S.Tor N →ₜ* Γ) (e : ℕ → Bool) : Prop :=
  ∀ g ∈ E.E, ∀ (h : ∀ a, g * a * g⁻¹ ∈ F.G ↔ a ∈ F.G) (hS : ∀ w : Place p, g • w ∈ S ↔ w ∈ S),
    let C := Pa.ch δ
    let C' := Pa.ch (δ.comp (torMap N (S.levelConjugationHom S g fun a => (h a).2)))
    ∃ (f : HomotopyEquiv (C'.Y (S.ends e N)) (C.Y (S.ends e N))) (c : Oˣ),
      (∀ l : S.LevelClassGroup → Iwasawa O Γ, IsLetter l → Inter ⊥ 0 (mat f.hom) (C'.Z _ S (l ∘ Cl.conj g (fun a => (h a).2) fun w => (hS w).1))
        (algebraMap O (Iwasawa O Γ) c • C.Z _ S l)) ∧
      ∀ w ∉ S, ∀ i, Inter ⊥ 0 (mat f.hom) (C'.hecke _ (F.prime w) i) (C.hecke _ (F.prime (g • w)) i)

variable (S Γ) in
structure ImportsAt : Prop where
  basic : ∀ {n} (δ : S.Tor (n + 1) →ₜ* Γ) 𝒮, S.IsSupport 𝒮 → Pa.Basic δ 𝒮
  one : ∀ δ : S.Tor 1 →ₜ* Γ, IsPar δ → ∀ e, Pa.One δ (S.ends e 1)
  framed : ∀ {n} (δ : S.Tor (n + 2) →ₜ* Γ), IsPar δ → ∀ e, Pa.Framed δ e
  level : ∀ {n w} (hw : w ∉ S) φ, w.IsFrob F.G φ → ∀ (δ : (S.add w).Tor (n + 1) →ₜ* Γ) 𝒮, S.IsSupport 𝒮 → Pa.Level hw φ δ 𝒮
  swap : ∀ {n} (δ : S.Tor (n + 1) →ₜ* Γ) 𝒮 v, S.IsSupport 𝒮 → S.Ignores 𝒮 v → v.1.place.IsDeep F.G → ∀ s, Pa.Swap δ 𝒮 v s
  bruhat : ∀ {n} (δ : S.Tor (n + 1) →ₜ* Γ) 𝒮 v, S.IsSupport 𝒮 → S.Ignores 𝒮 v → v.1.place ∈ pPlaces p →
    ∀ i : Fin n, Pa.Bruhat δ 𝒮 v i.castSucc i.succ
  conj : ∀ {n} (δ : S.Tor (n + 1) →ₜ* Γ) e, Pa.Conj δ e

structure Imports : Prop where
  ample : ∀ {F : Fld E} {S : F.Lev}, S.Ample → ∀ (Γ : Type) [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ], Pa.ImportsAt S Γ
  ample_mem : ∀ {F : Fld E} {S : F.Lev}, S.Ample → ∀ g h, (of O g - 1) * (of O h - 1) * Pa.katz S ∈ S.J O ⊔ Ideal.span {(p : Iwasawa O S.LevelClassGroup)}
  ample_zeta : ∀ {F : Fld E} {S : F.Lev}, S.Ample → Associated (Pa.katz S) (mapCoeff S.LevelClassGroup (padicIntHom p O) S.zeta)

variable {Pa} in
theorem Imports.at' (H : Pa.Imports) : ∀ {F : Fld E} {S : F.Lev}, S.Full → ∀ (Γ : Type) [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ], Pa.ImportsAt S Γ :=
  fun h => H.ample h.ample
variable {Pa} in
theorem Imports.katz_mem (H : Pa.Imports) : ∀ {F : Fld E} {S : F.Lev}, S.Full → ∀ g h, (of O g - 1) * (of O h - 1) * Pa.katz S ∈ S.J O ⊔ Ideal.span {(p : Iwasawa O S.LevelClassGroup)} :=
  fun h => H.ample_mem h.ample
variable {Pa} in
theorem Imports.katz_zeta (H : Pa.Imports) : ∀ {F : Fld E} {S : F.Lev}, S.Full → Associated (Pa.katz S) (mapCoeff S.LevelClassGroup (padicIntHom p O) S.zeta) :=
  fun h => H.ample_zeta h.ample

end Patched
end ArtinAllFields.CyclicPatchedModules
