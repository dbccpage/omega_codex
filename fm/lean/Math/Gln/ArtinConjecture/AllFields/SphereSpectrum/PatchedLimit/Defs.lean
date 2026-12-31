import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LiftDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram Patched mono)
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)

section
variable {R A V : Type} [CommRing R] [CommRing A] [AddCommGroup V] [Module A V]

structure IsTens (ρ : R →+* Module.End A V) (Y : OperatorCalculus.Cx R) (X : DGModule A) (b : ∀ n, Y.X n →+ V →ₗ[A] X) : Prop where
  bal : ∀ n (r : R) y v, b n (r • y) v = b n y (ρ r v)
  deg : ∀ n y v, b n y v ∈ DifferentialGrading.X (-n)
  comm : ∀ n y v, DifferentialGrading.d (b n y v) = b (n + 1) ((Y.d n (n + 1)).hom y) v
  ind : ∀ {P : X → Prop}, (∀ n y v, P (b n y v)) → (∀ x y, P x → P y → P (x + y)) → ∀ x, P x
  lift : ∀ (T : Type) [AddCommGroup T] [Module A T] (f : ∀ n, Y.X n →+ V →ₗ[A] T), (∀ n (r : R) y v, f n (r • y) v = f n y (ρ r v)) →
    ∃ g : X →ₗ[A] T, ∀ n y v, g (b n y v) = f n y v

variable (A) in
def shift {Q : Type} [CommGroup Q] : Q →* Module.End A (Q → A) where
  toFun q := .funLeft A A (q * ·)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc, mul_left_comm]

variable (Γ J : Type) [CommGroup Γ] [TopologicalSpace Γ] [SmallCategory J]

structure Grid where
  Q : J → Type
  [group : ∀ c, CommGroup (Q c)]
  [finite : ∀ c, Finite (Q c)]
  q : ∀ c, Γ →* Q c
  isOpen : ∀ c, IsOpen ((q c).ker : Set Γ)
  map : ∀ {c c'}, (c ⟶ c') → Q c' → Q c
  map_id : ∀ c x, map (𝟙 c) x = x
  map_comp : ∀ {c c' c''} (u : c ⟶ c') (v : c' ⟶ c'') x, map (u ≫ v) x = map u (map v x)
  map_mul : ∀ {c c'} (u : c ⟶ c') t x, map u (q c' t * x) = q c t * map u x

attribute [instance] Grid.group Grid.finite
variable {Γ J} (G : Grid Γ J)

variable (A) in
def Grid.act (c : J) : Iwasawa A Γ →+* Module.End A (G.Q c → A) :=
  ((MonoidAlgebra.lift A _ _ ((shift A).comp (QuotientGroup.kerLift (G.q c)))).comp (proj ⟨(G.q c).ker, G.isOpen c⟩)).toRingHom

@[simp] theorem Grid.act_of (c t f x) : G.act A c (of A t) f x = f (G.q c t * x) := by
  show MonoidAlgebra.lift A _ _ ((shift A).comp (QuotientGroup.kerLift (G.q c))) (.single (t : Γ ⧸ (G.q c).ker) 1) f x = _
  simp [shift]

@[simp] theorem Grid.act_algebraMap (c) (a : A) (f) : G.act A c (algebraMap A _ a) f = a • f := by simp [Grid.act]

structure Tens (φ : R →+* Iwasawa A Γ) (Y : OperatorCalculus.Cx R) (X : LinearComplexDiagram A J) where
  b : ∀ c n, Y.X n →+ (G.Q c → A) →ₗ[A] X.obj c
  is : ∀ c, IsTens ((G.act A c).comp φ) Y (X.obj c) (b c)
  nat : ∀ {c c'} (u : c ⟶ c') n y f, X.map u (b c n y f) = b c' n y (f ∘ G.map u)
end

variable (p j : ℕ)

structure IsThick {A' A B : Type} [CommRing A'] [CommRing A] [CommGroup B] (r : A' →+* A) (β' : B →* A') (β : B →* A) : Prop where
  surj : Function.Surjective r
  ker : ∀ a, r a = 0 ↔ (p : A') ∣ a
  flat : ∀ a : A', p * a = 0 → (p : A') ^ (j - 1) ∣ a
  map : ∀ b, r (β' b) = β b

variable [Fact p.Prime] (P D : Type) [CommRing P] [CommGroup D]

def TruncatedWittQuotient : Type := WittVector p P ⧸ Ideal.span {(p : WittVector p P) ^ j}

instance : CommRing (TruncatedWittQuotient p j P) := inferInstanceAs (CommRing (_ ⧸ _))

def TruncatedWittQuotient.mk : WittVector p P →+* TruncatedWittQuotient p j P := Ideal.Quotient.mk _

theorem TruncatedWittQuotient.p_pow : (p : TruncatedWittQuotient p j P) ^ j = 0 := by
  rw [← map_natCast (TruncatedWittQuotient.mk p j P), ← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

instance : Algebra (ZMod (p ^ j)) (TruncatedWittQuotient p j P) :=
  (ZMod.castHom (ringChar.dvd ((Nat.cast_pow p j).trans (TruncatedWittQuotient.p_pow p j P))) (TruncatedWittQuotient p j P)).toAlgebra

def TruncatedWittQuotient.teich : Pˣ →* TruncatedWittQuotient p j P := (TruncatedWittQuotient.mk p j P).toMonoidHom.comp ((WittVector.teichmuller p).comp (Units.coeHom P))

def TruncatedWittQuotient.monos : D × Pˣ →* MonoidAlgebra (TruncatedWittQuotient p j P) D := (mono D _).comp ((MonoidHom.id D).prodMap (TruncatedWittQuotient.teich p j P).toHomUnits)

def TruncatedWittQuotient.red [CharP P p] [NeZero j] : TruncatedWittQuotient p j P →+* P := Ideal.Quotient.lift _ WittVector.constantCoeff fun _ h => by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 h
  rw [map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow (NeZero.ne j), zero_mul]

end ArtinAllFields.SphereSpectrum.Lim
