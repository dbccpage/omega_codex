import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Places
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.MaximalProPKernel
noncomputable section
namespace ArtinSoluble
open Filter Topology
variable {p : ℕ}

def eps (p : ℕ) [Fact p.Prime] : 𝔾 p →ₜ* ℤ_[p]ˣ :=
  ContinuousMonoidHom.comp
    ⟨(cyclotomicCharacter Qb p).comp (MulSemiringAction.toRingAut GQ Qb),
      cyclotomicCharacter.continuous p ℚ Qb⟩ (toAbsoluteGalois p)

def epsKer (p : ℕ) [Fact p.Prime] : Subgroup (𝔾 p) := (eps p).toMonoidHom.ker

def complexConjugation (p : ℕ) : 𝔾 p := ofAbsGaloisRat p Qb.conj

def LimitField.ofField (p : ℕ) (F : IntermediateField ℚ Qb) [FiniteDimensional ℚ F] : LimitField p :=
  OpenSubgroup.comap (toAbsoluteGalois p).toMonoidHom (toAbsoluteGalois p).continuous ⟨F.fixingSubgroup, F.fixingSubgroup_isOpen⟩

def LimitField.conj (g : 𝔾 p) (K : LimitField p) : LimitField p :=
  OpenSubgroup.comap (MulAut.conj g⁻¹).toMonoidHom (IsTopologicalGroup.continuous_conj g⁻¹) K

section
variable (K L : Subgroup (𝔾 p)) (S : Set (Place p))

def IsFixedField : Prop := ∀ g, toAbsoluteGalois p g = 1 → g ∈ K
def TotallyComplex : Prop := ∀ g : 𝔾 p, g * complexConjugation p * g⁻¹ ∉ K

structure IsGaloisExt : Prop where
  le : L ≤ K
  conj_mem : ∀ g ∈ K, ∀ x ∈ L, g * x * g⁻¹ ∈ L

def pPlaces (p : ℕ) : Set (Place p) := {w | w.char = Germ.const p}

namespace Place
variable (w : Place p)

def prime : Set (Place p) := {v | ∃ g ∈ K, g • w = v}
def ofQ (p : ℕ) (v : QPlace) : Place p := Place.ofSeq p fun _ => v
def IsFixed : Prop := ∃ ℓ : ℕ, w.char = Germ.const ℓ
def IsMoving : Prop := ¬ w.IsFixed
def Unram : Prop := w.I ⊓ K ≤ L
def Split : Prop := w.D ⊓ K ≤ L
def locDeg : ℕ := K.relIndex w.D
def ramIdx : ℕ := K.relIndex w.I
def resDeg : ℕ := (w.D ⊓ K ⊔ w.I).relIndex w.D
def IsFrob (φ : 𝔾 p) : Prop := φ ∈ K ∧ ∃ φ₀, w.IsFrobQ φ₀ ∧ (φ₀ ^ w.resDeg K)⁻¹ * φ ∈ w.I

variable [Fact p.Prime]
def norm : ℤ_[p] := (ulim fun m => ((Quot.out w.char m : ℕ) : ℤ_[p])) ^ w.resDeg K
def IsDeep : Prop := w.IsMoving ∧ w.D ⊓ K ≤ epsKer p
def IsTau (τ : 𝔾 p) : Prop := τ ∈ w.I ⊓ K ∧ ∀ σ ∈ w.I ⊓ K, w.tame τ ∣ w.tame σ
end Place

def IsStable : Prop := ∀ g ∈ K, ∀ w ∈ S, g • w ∈ S
def primesOf : Set (Place p) := {v | ∃ w ∈ S, ∃ g ∈ K, g • w = v}

structure IsPrimeSet : Prop where
  stable : IsStable K S
  finite : (Place.char '' S).Finite

structure IsLevel : Prop extends IsPrimeSet K S where
  pPlaces_subset : pPlaces p ⊆ S

structure IsReps {ι : Type*} (v : ι → Place p) : Prop where
  mem : ∀ i, v i ∈ S
  surj : ∀ w ∈ S, ∃ i, ∃ g ∈ K, g • v i = w
  inj : ∀ i j, ∀ g ∈ K, g • v i = v j → i = j

def UnramOutside : Prop := ∀ w ∉ S, w.I ⊓ K ≤ L

def ramKer : Subgroup (𝔾 p) :=
  (Subgroup.closure {y | ∃ w ∉ S, ∃ g ∈ K, ∃ x ∈ w.I ⊓ K, y = g * x * g⁻¹}).topologicalClosure

theorem ramKer_le_comap_conj {g : 𝔾 p} (hg : g ∈ K) :
    ramKer K S ≤ (ramKer K S).comap (MulAut.conj g).toMonoidHom := by
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
    (isClosed_closure.preimage (IsTopologicalGroup.continuous_conj g))
  rintro _ ⟨w, hw, a, ha, x, hx, rfl⟩
  exact subset_closure (Subgroup.subset_closure ⟨w, hw, g * a, mul_mem hg ha, x, hx, by simp [mul_assoc]⟩)

instance : ((ramKer K S).subgroupOf K).Normal := ⟨fun _ h g => ramKer_le_comap_conj K S g.2 h⟩

abbrev GaloisGroupUnramifiedOutside : Type := K ⧸ (ramKer K S).subgroupOf K

def clKer : Subgroup K :=
  sInf {U | IsOpen (U : Set K) ∧ commutator K ≤ U ∧ (∃ n : ℕ, ∀ g : K, g ^ p ^ n ∈ U) ∧
    ∀ w ∉ S, w.I.subgroupOf K ≤ U}

theorem commutator_le_clKer : commutator K ≤ clKer K S := le_sInf fun _ h => h.2.1
instance : (clKer K S).Normal := by
  apply Subgroup.Normal.of_commutator_le; exact commutator_le_clKer K S

def Cl : Type := K ⧸ clKer K S
instance : CommGroup (Cl K S) :=
  { (inferInstanceAs (Group (K ⧸ clKer K S)) : Group (Cl K S)) with
    mul_comm := by
      rintro ⟨a⟩ ⟨b⟩
      exact (QuotientGroup.eq (s := clKer K S) (a := a * b) (b := b * a)).2 (commutator_le_clKer K S
        (QuotientGroup.eq.1 (mul_comm (Abelianization.of a) (Abelianization.of b)))) }
instance : TopologicalSpace (Cl K S) := inferInstanceAs (TopologicalSpace (K ⧸ clKer K S))
instance : IsTopologicalGroup (Cl K S) := inferInstanceAs (IsTopologicalGroup (K ⧸ clKer K S))
theorem Cl.residually_p (a : Cl K S) (ha : a ≠ 1) :
    ∃ U : OpenSubgroup (Cl K S), a ∉ U ∧ ∃ n : ℕ, ∀ b : Cl K S, b ^ p ^ n ∈ U := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective (s := clKer K S) a
  have : x ∉ clKer K S := fun h => ha ((QuotientGroup.eq_one_iff x).2 h)
  obtain ⟨U, hU, hx⟩ := not_forall₂.1 (mt Subgroup.mem_sInf.2 this)
  obtain ⟨n, hn⟩ := hU.2.2.1
  refine ⟨⟨U.map (QuotientGroup.mk' (clKer K S)), QuotientGroup.isOpenMap_coe _ hU.1⟩, ?_, n, ?_⟩
  · rintro ⟨y, hy, e⟩
    exact hx (by simpa using U.mul_mem hy (Subgroup.mem_sInf.1 (QuotientGroup.eq.1 e) U hU))
  · rintro ⟨b⟩; exact ⟨_, hn b, rfl⟩
instance : TotallySeparatedSpace (Cl K S) := totallySeparatedSpace_iff_exists_isClopen.2 fun a b h => by
  obtain ⟨U, hU, -⟩ := Cl.residually_p K S (a⁻¹ * b) (mt inv_mul_eq_one.1 h)
  exact ⟨_, U.isClopen.preimage (continuous_const_mul a⁻¹), by simp, hU⟩
instance : T2Space (Cl K S) := inferInstance
instance LimitField.compactSpace (K : LimitField p) : CompactSpace (K : Subgroup (𝔾 p)) :=
  isCompact_iff_compactSpace.mp K.isClosed.isCompact
instance LimitField.compactSpace' (K : LimitField p) : CompactSpace K := K.compactSpace
instance LimitField.finiteIndex (K : LimitField p) : (K : Subgroup (𝔾 p)).FiniteIndex :=
  Subgroup.finiteIndex_of_finite_quotient
instance (K : LimitField p) : CompactSpace (Cl (K : Subgroup (𝔾 p)) S) :=
  inferInstanceAs (CompactSpace (_ ⧸ clKer (K : Subgroup (𝔾 p)) S))

def toCl : K →ₜ* Cl K S := ⟨QuotientGroup.mk' (clKer K S), continuous_quot_mk⟩

open Classical in
def cl (g : 𝔾 p) : Cl K S := if h : g ∈ K then toCl K S ⟨g, h⟩ else 1
end

section
variable {K L : Subgroup (𝔾 p)} {S T : Set (Place p)}
theorem clKer_le_comap_open {A : Type*} [CommGroup A] [TopologicalSpace A] (f : K →ₜ* A) (U : OpenSubgroup A)
    (hU : ∃ n : ℕ, ∀ b : A, b ^ p ^ n ∈ U) (hf : ∀ w ∉ S, ∀ x : K, ↑x ∈ w.I → f x ∈ U) {x : K}
    (hx : x ∈ clKer K S) : f x ∈ U :=
  Subgroup.mem_sInf.1 hx (U.toSubgroup.comap f.toMonoidHom) ⟨U.isOpen.preimage f.continuous,
    (Abelianization.commutator_subset_ker f.toMonoidHom).trans (Subgroup.ker_le_comap _ _),
    hU.imp fun n h g => by simpa using h (f g), hf⟩

theorem toCl_inertia {w : Place p} (hw : w ∉ S) {x : K} (hx : ↑x ∈ w.I) : toCl K S x = 1 :=
  (QuotientGroup.eq_one_iff (N := clKer K S) x).2 (Subgroup.mem_sInf.2 fun _ h => h.2.2.2 w hw hx)

theorem conj_mem_clKer_of (g : 𝔾 p) (hK : ∀ x ∈ L, g * x * g⁻¹ ∈ K) (hS : ∀ w, g • w ∈ S → w ∈ T)
    (x : L) (hx : x ∈ clKer L T) : (⟨_, hK x x.2⟩ : K) ∈ clKer K S := by
  let c : L →ₜ* K := ⟨((MulAut.conj g).toMonoidHom.comp L.subtype).codRestrict K fun x => hK x x.2,
    ((IsTopologicalGroup.continuous_conj g).comp continuous_subtype_val).subtype_mk _⟩
  rw [← QuotientGroup.eq_one_iff]
  by_contra h
  obtain ⟨U, h1, h2⟩ := Cl.residually_p K S (toCl K S (c x)) h
  refine h1 (clKer_le_comap_open ((toCl K S).comp c) U h2 (fun w hw y hy => ?_) hx)
  have : g * y * g⁻¹ ∈ (g • w).I := by simpa [Place.Aux.mem_I_smul, mul_assoc] using hy
  show toCl K S (c y) ∈ U
  rw [toCl_inertia (x := c y) (mt (hS w) hw) this]; exact one_mem _

def Cl.conj (g : 𝔾 p) (hK : ∀ x ∈ L, g * x * g⁻¹ ∈ K) (hS : ∀ w, g • w ∈ S → w ∈ T) :
    Cl L T →ₜ* Cl K S where
  toMonoidHom := QuotientGroup.map (clKer L T) (clKer K S)
    (((MulAut.conj g).toMonoidHom.comp L.subtype).codRestrict K fun x => hK x x.2) (conj_mem_clKer_of g hK hS)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
    (((IsTopologicalGroup.continuous_conj g).comp continuous_subtype_val).subtype_mk _))

def Cl.map (hK : L ≤ K) (hS : S ⊆ T) : Cl L T →ₜ* Cl K S :=
  Cl.conj 1 (fun x hx => by simpa using hK hx) fun w hw => hS (by simpa using hw)
end

@[ext] structure Marked (p : ℕ) where
  w : Place p
  τ : 𝔾 p
  φ : 𝔾 p

instance : SMul (𝔾 p) (Marked p) := ⟨fun g q => ⟨g • q.w, g * q.τ * g⁻¹, g * q.φ * g⁻¹⟩⟩
@[simp] theorem Marked.smul_w (g : 𝔾 p) (q : Marked p) : (g • q).w = g • q.w := rfl
@[simp] theorem Marked.smul_τ (g : 𝔾 p) (q : Marked p) : (g • q).τ = g * q.τ * g⁻¹ := rfl
@[simp] theorem Marked.smul_φ (g : 𝔾 p) (q : Marked p) : (g • q).φ = g * q.φ * g⁻¹ := rfl
instance : MulAction (𝔾 p) (Marked p) where
  one_smul q := by ext <;> simp
  mul_smul a b q := by ext <;> simp [mul_smul, mul_assoc]

structure Marked.IsOver [Fact p.Prime] (q : Marked p) (K : Subgroup (𝔾 p)) : Prop where
  moving : q.w.IsMoving
  isTau : q.w.IsTau K q.τ
  isFrob : q.w.IsFrob K q.φ

structure Marked.IsDeep [Fact p.Prime] (q : Marked p) (K : Subgroup (𝔾 p)) : Prop
    extends q.IsOver K where
  deep : q.w.IsDeep K

structure ImagQuad (p : ℕ) where
  E : LimitField p
  fixed : IsFixedField (E : Subgroup (𝔾 p))
  index_eq : (E : Subgroup (𝔾 p)).index = 2
  complex : TotallyComplex (E : Subgroup (𝔾 p))
  v : Place p
  v_mem : v ∈ pPlaces p
  split : v.D ≤ E

def ImagQuad.P (E : ImagQuad p) : Set (Place p) := E.v.prime E.E
def ImagQuad.ConjugatePlaces (E : ImagQuad p) : Set (Place p) := pPlaces p \ E.P
def ImagQuad.star (E : ImagQuad p) : ImagQuad p :=
  { E with
    v := complexConjugation p • E.v
    v_mem := (Place.Aux.char_smul _ _).trans E.v_mem
    split := fun x hx => by
      simpa [mul_assoc] using (Subgroup.normal_of_index_eq_two E.index_eq).conj_mem _
        (E.split (Place.Aux.mem_D_smul.1 hx)) (complexConjugation p) }

end ArtinSoluble
