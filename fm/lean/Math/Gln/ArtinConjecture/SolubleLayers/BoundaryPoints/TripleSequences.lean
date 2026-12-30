import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.TameDefs
noncomputable section
namespace ArtinSoluble.D
open Filter

abbrev Idx : Type := ℕ × ℕ × ℕ

def U3 : Ultrafilter Idx := NatHyperfilter.bind fun j => NatHyperfilter.bind fun i => NatHyperfilter.map fun t => (j, i, t)

theorem eventually_tripleUltrafilter_iff {P : Idx → Prop} : (∀ᶠ a in U3, P a) ↔ ∀ᶠ j in NatHyperfilter, ∀ᶠ i in NatHyperfilter, ∀ᶠ t in NatHyperfilter, P (j, i, t) := .rfl

def Lim (C : Type) : Type := Germ (U3 : Filter Idx) C

variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C]

instance : Field (Lim C) := inferInstanceAs (Field (Germ (U3 : Filter Idx) C))

def Lim.mk : (Idx → C) →+* Lim C := Germ.coeRingHom _

theorem Lim.mk_surjective : Function.Surjective (Lim.mk (C := C)) := Quot.mk_surjective
theorem Lim.mk_eq {a b : Idx → C} : Lim.mk a = Lim.mk b ↔ ∀ᶠ t in U3, a t = b t := Germ.coe_eq
theorem Lim.mk_inv (a : Idx → C) : Lim.mk a⁻¹ = (Lim.mk a)⁻¹ := rfl

instance : Algebra (PadicAlgCl p) (Lim C) := (Lim.mk.comp (algebraMap _ _)).toAlgebra

variable (p) in
def Lim.mkₐ : (Idx → C) →ₐ[PadicAlgCl p] Lim C := ⟨Lim.mk, fun _ => rfl⟩

@[simp] theorem Lim.mkₐ_apply (a : Idx → C) : Lim.mkₐ p a = Lim.mk a := rfl

variable (C) in
def Lim.of : (Idx → PadicAlgCl p) →+* Lim C := Lim.mk.comp ((algebraMap _ C).compLeft Idx)

theorem Lim.of_apply (a : Idx → PadicAlgCl p) : Lim.of C a = Lim.mk fun t => algebraMap _ C (a t) := rfl

variable (p C) in
def Val : ValuationSubring (Lim C) where
  carrier := {x | ∀ r : ℝ, 1 < r → Germ.LiftPred (‖·‖ ≤ r) x}
  one_mem' r h := Eventually.of_forall (f := (U3 : Filter Idx)) fun _ => (norm_one (α := C)).trans_le h.le
  zero_mem' r h := Eventually.of_forall (f := (U3 : Filter Idx)) fun _ => (norm_zero (E := C)).trans_le (by linarith)
  mul_mem' := by
    rintro ⟨a⟩ ⟨b⟩ ha hb r h
    have k : 1 < √r := by rwa [Real.lt_sqrt zero_le_one, one_pow]
    refine Eventually.mono (Eventually.and (ha _ k) (hb _ k)) fun t ht => ?_
    exact (norm_mul_le_of_le (a₁ := a t) (a₂ := b t) ht.1 ht.2).trans (Real.mul_self_sqrt (by linarith)).le
  add_mem' := by
    have := IsUltrametricDist.of_normedAlgebra (PadicAlgCl p) (L := C)
    rintro ⟨a⟩ ⟨b⟩ ha hb r h
    exact Eventually.mono (Eventually.and (ha _ h) (hb _ h)) fun t ht =>
      (IsUltrametricDist.norm_add_le_max (a t) (b t)).trans (max_le ht.1 ht.2)
  neg_mem' := by
    rintro ⟨a⟩ ha r h
    exact Eventually.mono (ha _ h) fun t ht => (norm_neg (a t)).trans_le ht
  mem_or_inv_mem' := by
    rintro ⟨a⟩
    refine (U3.em fun t => ‖a t‖ ≤ 1).imp (fun k r h => k.mono fun t ht => ht.trans h.le) fun k r h => k.mono fun t ht => ?_
    exact (norm_inv (a t)).trans_le ((inv_le_one_of_one_le₀ (not_le.1 ht).le).trans h.le)

theorem mk_mem_val {a : Idx → C} : Lim.mk a ∈ Val p C ↔ ∀ r : ℝ, 1 < r → ∀ᶠ t in U3, ‖a t‖ ≤ r := .rfl

theorem of_mem_val {a : Idx → PadicAlgCl p} (h : ∀ t, ‖a t‖ ≤ 1) : Lim.of C a ∈ Val p C := by
  rw [Lim.of_apply, mk_mem_val]
  exact fun r k => .of_forall fun t => by simpa using (h t).trans k.le

@[simp] theorem norm_padicIntEmbedding₅ (a : ℤ_[p]) : ‖zq a‖ = ‖a‖ := norm_algebraMap' (PadicAlgCl p) (a : ℚ_[p])

instance : Algebra ℤ_[p] (Val p C) :=
  (((algebraMap (PadicAlgCl p) (Lim C)).comp zq).codRestrict (Val p C) fun a =>
    of_mem_val (a := fun _ => zq a) fun _ => (norm_padicIntEmbedding₅ a).trans_le a.2).toAlgebra

variable (C) {G : Type} [Group G]

def limChar (χ : Idx → G →* (PadicAlgCl p)ˣ) : G →* Lim C :=
  (Lim.of C).toMonoidHom.comp (MonoidHom.pi fun t => (Units.coeHom _).comp (χ t))

open Classical in
def valChar (χ : Idx → G →* (PadicAlgCl p)ˣ) : G →* (Val p C)ˣ :=
  if h : ∀ g, limChar C χ g ∈ Val p C then ((limChar C χ).codRestrict _ h).toHomUnits else 1

theorem coe_valChar {χ : Idx → G →* (PadicAlgCl p)ˣ} (h : ∀ t g, ‖(χ t g : PadicAlgCl p)‖ ≤ 1) (g : G) :
    ((valChar C χ g : Val p C) : Lim C) = Lim.of C fun t => (χ t g : PadicAlgCl p) := by
  rw [valChar, dif_pos fun g => show limChar C χ g ∈ _ from of_mem_val fun t => h t g]; rfl

end ArtinSoluble.D
