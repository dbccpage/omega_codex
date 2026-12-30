import Gln.ArtinConjecture.AllFields.Chains.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Ch

structure Fib (G I : Type) where
  act : G → I → I
  ok : List I → Prop
  bd : List I → Prop

variable {R G G' Γ I I' J 𝒜 A B M W Y : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup M]
  [AddCommGroup W] [Module R W]

def bdry (c : List I → M) (t : List I) : M := ∑ᶠ u, cob (fun r => if r = t then (1 : ℤ) else 0) u • c u

namespace Fib
variable (𝔉 : Fib G I)

@[simps] def res (ι : Γ → G) : Fib Γ I := ⟨fun γ => 𝔉.act (ι γ), 𝔉.ok, 𝔉.bd⟩

@[simps] def prod (𝔊 : Fib G' I') : Fib (G × G') (I × I') :=
  ⟨fun γ => Prod.map (𝔉.act γ.1) (𝔊.act γ.2), fun r => 𝔉.ok (r.map Prod.fst) ∧ 𝔊.ok (r.map Prod.snd),
    fun r => 𝔉.bd (r.map Prod.fst) ∨ 𝔊.bd (r.map Prod.snd)⟩

@[simps] def sys (ρ : G → A → A) (S : Submodule R A) : Sys R G I A :=
  ⟨𝔉.act, ρ, fun s => if 𝔉.ok s then S else ⊥, fun s => if 𝔉.bd s then ⊤ else ⊥⟩

def sum (f : List I → M) : M := ∑ᶠ o : Quot fun s t : List I => ∃ γ, s.map (𝔉.act γ) = t, f o.out

def keep (c : List I → M) (t : List I) : M := if 𝔉.ok t ∧ ¬ 𝔉.bd t then c t else 0

def pull (D : ℕ) (f : List 𝒜 → List I → ℤ) (ℓ : J → Y → 𝒜) (η : List (I × J) → (Y → W) → M) (s : List J) (h : Y → W) : M :=
  ∑ k ∈ Finset.range s.length, (-1 : ℤ) ^ (D * (s.length - (k + 1))) •
    𝔉.sum fun t => ez (η · fun y => f ((s.take (k + 1)).map (ℓ · y)) t • h y) t (s.drop k)

variable [Group G] [Group Γ]

structure Valid : Prop where
  act_one : ∀ i, 𝔉.act 1 i = i
  act_mul : ∀ γ γ' i, 𝔉.act (γ * γ') i = 𝔉.act γ (𝔉.act γ' i)
  free : ∀ γ i, 𝔉.act γ i = i → γ = 1
  admissibleAnti₂ : ∀ ⦃t s⦄, t ⊆ s → 𝔉.ok s → 𝔉.ok t
  bd_anti : ∀ ⦃t s⦄, t ⊆ s → 𝔉.bd s → 𝔉.bd t
  admissibleAct : ∀ γ s, 𝔉.ok s → 𝔉.ok (s.map (𝔉.act γ))
  bd_act : ∀ γ s, 𝔉.bd s → 𝔉.bd (s.map (𝔉.act γ))

structure IsPer (Δ : Subgroup G) (n : ℕ) (c : List I → ℤ) : Prop where
  supp : ∀ t, c t ≠ 0 → t.length = n ∧ 𝔉.ok t ∧ ¬ 𝔉.bd t
  inv : ∀ γ ∈ Δ, ∀ t, c (t.map (𝔉.act γ)) = c t
  fin : ∃ T : Finset (List I), ∀ t, c t ≠ 0 → ∃ γ ∈ Δ, t.map (𝔉.act γ) ∈ T

abbrev loc (Δ : Subgroup G) (ρ : Representation ℤ Δ M) : Sys ℤ Δ I M := (𝔉.res Δ.subtype).sys (fun γ => ρ γ) ⊤

def cyc (Δ : Subgroup G) (ρ : Representation ℤ Δ M) (c : List I → ℤ) (a : M) : (𝔉.loc Δ ρ).Ch :=
  (𝔉.res Δ.subtype).sum fun t => (𝔉.loc Δ ρ).of t (c t • a)

structure IsDual (Δ : Subgroup G) (D : ℕ) (c : List I → ℤ) : Prop extends 𝔉.IsPer Δ (D + 1) c where
  closed : ∀ t, t ≠ [] → ¬ 𝔉.bd t → bdry c t = 0
  exact : ∀ (M : Type) [AddCommGroup M] (ρ : Representation ℤ Δ M), ∀ n > (D : ℤ), ExactAt (𝔉.loc Δ ρ).Ch n
  top : ∀ (M : Type) [AddCommGroup M] (ρ : Representation ℤ Δ M) (x : (𝔉.loc Δ ρ).Ch), x ∈ DifferentialGrading.X D → d x = 0 →
    ∃! a, (∀ γ, ρ γ a = a) ∧ ∃ y, x = 𝔉.cyc Δ ρ c a + d y

def _root_.ArtinAllFields.Ch.stab (α : G →* Equiv.Perm 𝒜) (a : List 𝒜) : Subgroup G := (fixingSubgroup (Equiv.Perm 𝒜) {x | x ∈ a}).comap α

structure IsFam (D : ℕ) (α : G →* Equiv.Perm 𝒜) (good : Set 𝒜) (f : List 𝒜 → List I → ℤ) : Prop where
  valid : 𝔉.Valid
  good_act : ∀ γ, ∀ a ∈ good, α γ a ∈ good
  comm : ∀ a ∈ good, ∀ b ∈ good, (stab α [a]).Commensurable (stab α [b])
  nil : f [] = 0
  per : ∀ a, (∀ x ∈ a, x ∈ good) → 𝔉.IsPer (stab α a) (D + a.length) (f a)
  eqv : ∀ γ a t, f (a.map (α γ)) (t.map (𝔉.act γ)) = f a t
  closed : ∀ a, (∀ x ∈ a, x ∈ good) → ∀ t, t ≠ [] → ¬ 𝔉.bd t → bdry (f a) t = cob (f · t) a

structure IsFund (D : ℕ) (α : G →* Equiv.Perm 𝒜) (good : Set 𝒜) (f : List 𝒜 → List I → ℤ) : Prop extends 𝔉.IsFam D α good f where
  dual : ∀ a ∈ good, 𝔉.IsDual (stab α [a]) D (f [a])

structure IsPull (α : G →* Equiv.Perm 𝒜) (good : Set 𝒜) (Ψ : Sys R Γ J B) (Φ : Sys R (G × Γ) (I × J) (Y → W)) (mv : G × Γ → Y → Y)
    (k : B → Y → W) (ℓ : J → Y → 𝒜) : Prop where
  base : Ψ.Valid
  valid : Φ.Valid
  act : ∀ γ, Φ.act γ = Prod.map (𝔉.act γ.1) (Ψ.act γ.2)
  mv_one : ∀ y, mv 1 y = y
  mv_mul : ∀ γ γ' y, mv (γ * γ') y = mv γ (mv γ' y)
  ρ : ∀ γ y, ∃ e : W ≃ₗ[R] W, ∀ h, Φ.ρ γ h (mv γ y) = e (h y)
  lin : ∀ s, s ≠ [] → LinOn (Ψ.sub s) k
  eqv : ∀ γ j, ∀ b ∈ Ψ.sub [j], Φ.ρ γ (k b) = k (Ψ.ρ γ.2 b)
  lat : ∀ j, ∀ b ∈ Ψ.sub [j], ∀ y, k b y ≠ 0 → ℓ j y ∈ good ∧ ∀ γ, ℓ (Ψ.act γ.2 j) (mv γ y) = α γ.1 (ℓ j y)
  fin : ∀ s, s ≠ [] → ∀ b ∈ Ψ.sub s, ∃ T : Finset (List 𝒜), ∀ y, k b y ≠ 0 → ∃ γ, s.map (fun j => α γ (ℓ j y)) ∈ T
  sub : ∀ s, ∀ b ∈ Ψ.sub s, ∀ a r, r ≠ [] → 𝔉.ok (r.map Prod.fst) → r.map Prod.snd ⊆ s → {y | s.map (ℓ · y) = a}.indicator (k b) ∈ Φ.sub r
  null : ∀ s, ∀ b ∈ Ψ.sub s, ∀ a r, r ≠ [] → 𝔉.ok (r.map Prod.fst) → r.map Prod.snd ⊆ s → 𝔉.bd (r.map Prod.fst) ∨ b ∈ Ψ.null s →
    {y | s.map (ℓ · y) = a}.indicator (k b) ∈ Φ.null r

end Fib

structure IsSoft [Group G] (α : G →* Equiv.Perm 𝒜) (good : Set 𝒜) (ρ : Representation R G (Y → W)) (mv : G →* Equiv.Perm Y)
    (S : Submodule R (Y → W)) (ℓ : Y → 𝒜) : Prop where
  act : ∀ γ y, ∃ e : W ≃ₗ[R] W, ∀ h, ρ γ h (mv γ y) = e (h y)
  stable : ∀ γ, ∀ h ∈ S, ρ γ h ∈ S
  lat : ∀ h ∈ S, ∀ y, h y ≠ 0 → ℓ y ∈ good ∧ ∀ γ, ℓ (mv γ y) = α γ (ℓ y)
  cut : ∀ h ∈ S, ∀ a, {y | ℓ y = a}.indicator h ∈ S
  fin : ∀ h ∈ S, (ℓ '' Function.support h).Finite

structure IsSection [Group G] (α : G →* Equiv.Perm 𝒜) (ρ : Representation R G (Y → W)) (S : Submodule R (Y → W)) (ℓ : Y → 𝒜) (u : Y → W) : Prop where
  inv : ∀ γ, ρ γ u = u
  cut : ∀ a, {y | ℓ y = a}.indicator u ∈ S
  fin : ∃ T : Finset 𝒜, ∀ y, u y ≠ 0 → ∃ γ, α γ (ℓ y) ∈ T

def Fib.cls (𝔉 : Fib G I) (f : List 𝒜 → List I → ℤ) (ℓ : Y → 𝒜) (η : List I → (Y → W) → M) (u : Y → W) : M :=
  𝔉.sum fun t => η t fun y => f [ℓ y] t • u y

variable (K : Type) [Field K] (N : ℕ)

abbrev CoordSubspace : Type := Submodule K (Fin N → K)
abbrev GeneralLinearOver : Type := GL (Fin N) K

abbrev SubspaceFlagVertex : Type := Vx (GeneralLinearOver K N) (CoordSubspace K N)

abbrev FibreVertex₂ : Type := Vx (GeneralLinearOver K N) (CoordSubspace K N × ℕ)

variable {K N}

@[simps] def CoordSubspace.move (γ : GeneralLinearOver K N) : CoordSubspace K N →o CoordSubspace K N := ⟨Submodule.map γ.val.mulVecLin, fun _ _ => Submodule.map_mono⟩

instance : MulAction (GeneralLinearOver K N) (SubspaceFlagVertex K N) where
  smul γ := Vx.map (γ * ·) (CoordSubspace.move γ)
  one_smul v := show Vx.map _ _ _ = _ by ext1 <;> simp
  mul_smul γ δ v := show Vx.map _ _ _ = Vx.map _ _ (Vx.map _ _ _) by ext1 <;> simp [mul_assoc, Set.image_image, Submodule.map_comp]

instance : MulAction (GeneralLinearOver K N) (FibreVertex₂ K N) where
  smul γ := Vx.map (γ * ·) ((CoordSubspace.move γ).prodMap .id)
  one_smul v := show Vx.map _ _ _ = _ by ext1 <;> simp [Prod.map]
  mul_smul γ δ v := show Vx.map _ _ _ = Vx.map _ _ (Vx.map _ _ _) by ext1 <;> simp [mul_assoc, Set.image_image, Submodule.map_comp, Prod.map]

def par (F : CoordSubspace K N) : Subgroup (GeneralLinearOver K N) where
  carrier := {γ | F.map γ.val.mulVecLin = F}
  one_mem' := by simp
  mul_mem' := by simp +contextual [Submodule.map_comp]
  inv_mem' {γ} h := by
    have := congrArg (Submodule.map γ⁻¹.val.mulVecLin) h
    rwa [← Submodule.map_comp, ← Matrix.mulVecLin_mul, Units.inv_mul, Matrix.mulVecLin_one, Submodule.map_id, eq_comm] at this

variable (K N) in
def fib (m : ℕ) : Fib (GeneralLinearOver K N) (FibreVertex₂ K N) where
  act γ v := γ • v
  ok s := ∀ i, 0 < i → i < m → ∃ F, Shares s (F, i)
  bd s := ∃ F, F ≠ ⊥ ∧ Shares s (F, 0) ∨ F ≠ ⊤ ∧ Shares s (F, m)

def cut (m : ℕ) (F : CoordSubspace K N) (i : ℕ) : Fib (par F) (FibreVertex₂ K N) where
  act γ v := γ.1 • v
  ok s := (fib K N m).ok s ∧ Shares s (F, i)
  bd s := ∃ x, Shares s x ∧ (x.2 = 0 ∨ x.2 = i ∨ x.2 = m) ∧ x ≠ (⊥, 0) ∧ x ≠ (F, i) ∧ x ≠ (⊤, m)

variable (K N) in
def tits : Fib (GeneralLinearOver K N) (SubspaceFlagVertex K N) := ⟨(· • ·), fun _ => True, fun s => ∃ F, F ≠ ⊥ ∧ F ≠ ⊤ ∧ Shares s F⟩

variable (K N) in
def dimX [NumberField K] : ℕ := Fintype.card (NumberField.InfinitePlace K) * N * N

structure IsNeat (Δ : Subgroup (GeneralLinearOver K N)) : Prop where
  arith : Δ.Commensurable (Matrix.GeneralLinearGroup.map (algebraMap (NumberField.RingOfIntegers K) K)).range
  neat : ∀ γ ∈ Δ, ∀ (n : ℕ) (x : Fin N → K), (γ ^ (n + 1)).val.mulVec x = x → γ.val.mulVec x = x

end ArtinAllFields.Ch
