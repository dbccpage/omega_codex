import Gln.AnabelianGeometry.CoveringTowers.Exact.Members.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Span

section Forms

variable {A R : Type} [CommRing A] [CommRing R] (σ : Fin 3 → A →+* R) {V : Type} [AddCommGroup V]
  [Module A V]

structure IsTrilinear (F : V → V → V → R) : Prop where
  add₀ : ∀ u u' v w, F (u + u') v w = F u v w + F u' v w
  add₁ : ∀ u v v' w, F u (v + v') w = F u v w + F u v' w
  add₂ : ∀ u v w w', F u v (w + w') = F u v w + F u v w'
  smul₀ : ∀ (a : A) u v w, F (a • u) v w = σ 0 a * F u v w
  smul₁ : ∀ (a : A) u v w, F u (a • v) w = σ 1 a * F u v w
  smul₂ : ∀ (a : A) u v w, F u v (a • w) = σ 2 a * F u v w

variable (V) in
def trilinearForms : Submodule R (V → V → V → R) where
  carrier := {F | IsTrilinear σ F}
  zero_mem' := by constructor <;> simp
  add_mem' := by
    rintro F F' ⟨⟩ ⟨⟩
    constructor <;> intros <;> simp only [Pi.add_apply, *] <;> ring
  smul_mem' := by
    rintro r F ⟨⟩
    constructor <;> intros <;> simp only [Pi.smul_apply, smul_eq_mul, *] <;> ring

end Forms

section Ring

variable (p : ℕ) [Fact p.Prime] (T : Type) [CommGroup T] [TopologicalSpace T]

def SquareRing : Type := Iwasawa p (T × T) ⧸ Ideal.span {(p : Iwasawa p (T × T))}

instance instCommRingSquareRing : CommRing (SquareRing p T) := inferInstanceAs (CommRing (_ ⧸ _))

variable {T}

def reduce : Iwasawa p (T × T) →+* SquareRing p T := Ideal.Quotient.mk _

theorem reduce_surjective : Function.Surjective (reduce p (T := T)) := Ideal.Quotient.mk_surjective

variable {p} in
theorem reduce_eq_zero {a : Iwasawa p (T × T)} : reduce p a = 0 ↔ (p : Iwasawa p (T × T)) ∣ a :=
  Ideal.Quotient.eq_zero_iff_dvd _ _

def squareMap (e : T →ₜ* T) : SquareRing p T →+* SquareRing p T :=
  Ideal.quotientMap _ (Iwasawa.map p (e.prodMap e)).toRingHom
    ((Ideal.span_singleton_le_iff_mem _).2 (by simp))

theorem squareMap_reduce (e : T →ₜ* T) (a : Iwasawa p (T × T)) :
    squareMap p e (reduce p a) = reduce p (Iwasawa.map p (e.prodMap e) a) := rfl

variable (T) [IsTopologicalGroup T]

def leg : Fin 3 → T →ₜ* T × T := ![.inl T T, .inr T T, (ContinuousMonoidHom.inv T).prod (.inv T)]

def legMap (i : Fin 3) : Iwasawa p T →+* SquareRing p T :=
  (reduce p).comp (Iwasawa.map p (leg T i)).toRingHom

theorem legMap_apply (i : Fin 3) (a : Iwasawa p T) :
    legMap p T i a = reduce p (Iwasawa.map p (leg T i) a) := rfl

end Ring

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G} (M : Model Φ)

abbrev Form : Type := M.complex.module → M.complex.module → M.complex.module → SquareRing p (Layer Φ.kernel)

def conjugate (e : Φ.group) (F : Form M) : Form M := fun u v w =>
  squareMap p (layerAction Φ e) (F (M.action.rep e⁻¹ u) (M.action.rep e⁻¹ v) (M.action.rep e⁻¹ w))

end MainClauses.AnabelianReciprocity.Tower.Exact.Span
