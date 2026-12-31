import Gln.ArtinConjecture.GaloisFields.FieldTheory.CyclicTowers.PrimeDegreeSteps
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IntermediateField
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerBaseChangeForm
open DworkFamily.St (Fld Qb Gal AbsGaloisRat)

def IsPrimeDegreeGaloisStep₄ (F K : Type) [Field F] [Field K] [Algebra F K] (E E' : IntermediateField F K) : Prop :=
  ∃ h : E ≤ E', IsGalois E (extendScalars h) ∧ (Module.finrank E (extendScalars h)).Prime

def ringEquivExtendScalars {F L : Type} [Field F] [Field L] [Algebra F L] {E E' : IntermediateField F L} (h : E ≤ E') :
    E' ≃+* extendScalars h where
  toFun x := ⟨x.1, (mem_extendScalars h).2 x.2⟩
  invFun x := ⟨x.1, (mem_extendScalars h).1 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

section lift
variable {K K' A B : Fld} [Algebra K K'] [Algebra A B]
  (hKK : ∀ x : K, ((algebraMap K K' x : K') : Qb) = x) (hAB : ∀ x : A, ((algebraMap A B x : B) : Qb) = x)
  (hKA : K ≤ A)

def img (G : IntermediateField A B) : IntermediateField K K' where
  carrier := {x | ∃ y ∈ G, ((y : B) : Qb) = (x : Qb)}
  mul_mem' := by
    rintro a b ⟨y, hy, ey⟩ ⟨z, hz, ez⟩
    exact ⟨y * z, G.mul_mem hy hz, by simp [ey, ez]⟩
  one_mem' := ⟨1, G.one_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨y, hy, ey⟩ ⟨z, hz, ez⟩
    exact ⟨y + z, G.add_mem hy hz, by simp [ey, ez]⟩
  zero_mem' := ⟨0, G.zero_mem, by simp⟩
  algebraMap_mem' r := ⟨algebraMap A B ⟨r, hKA r.2⟩, G.algebraMap_mem _, by rw [hAB, hKK]⟩
  inv_mem' := by
    rintro a ⟨y, hy, ey⟩
    exact ⟨y⁻¹, G.inv_mem hy, by simp [ey]⟩

theorem mem_img {G : IntermediateField A B} {x : K'} :
    x ∈ img hKK hAB hKA G ↔ ∃ y ∈ G, ((y : B) : Qb) = (x : Qb) := Iff.rfl

variable (hBK : B ≤ K')
include hBK

def toImg (G : IntermediateField A B) : G →+* img hKK hAB hKA G where
  toFun y := ⟨⟨((y : B) : Qb), hBK (y : B).2⟩, ⟨y, y.2, rfl⟩⟩
  map_one' := Subtype.ext (Subtype.ext (by simp))
  map_mul' _ _ := Subtype.ext (Subtype.ext (by simp))
  map_zero' := Subtype.ext (Subtype.ext (by simp))
  map_add' _ _ := Subtype.ext (Subtype.ext (by simp))

theorem toImg_bij (G : IntermediateField A B) : Function.Bijective (toImg hKK hAB hKA hBK G) := by
  refine ⟨fun y z h => ?_, fun x => ?_⟩
  · have := congrArg (fun t : img hKK hAB hKA G => ((t : K') : Qb)) h
    exact Subtype.ext (Subtype.ext this)
  · obtain ⟨y, hy, ey⟩ := x.2
    exact ⟨⟨y, hy⟩, Subtype.ext (Subtype.ext ey)⟩

def eqvImg (G : IntermediateField A B) : G ≃+* img hKK hAB hKA G :=
  RingEquiv.ofBijective _ (toImg_bij hKK hAB hKA hBK G)

theorem img_step {G G' : IntermediateField A B} (s : IsPrimeDegreeGaloisStep₄ A B G G') :
    IsPrimeDegreeGaloisStep₄ K K' (img hKK hAB hKA G) (img hKK hAB hKA G') := by
  obtain ⟨h, hg, hp⟩ := s
  have h' : img hKK hAB hKA G ≤ img hKK hAB hKA G' := fun x ⟨y, hy, ey⟩ => ⟨y, h hy, ey⟩
  let g : extendScalars h ≃+* extendScalars h' :=
    ((ringEquivExtendScalars h).symm.trans (eqvImg hKK hAB hKA hBK G')).trans (ringEquivExtendScalars h')
  have hc : (algebraMap (img hKK hAB hKA G) (extendScalars h')).comp
      ((eqvImg hKK hAB hKA hBK G : G ≃+* _) : G →+* _) = (g : _ →+* _).comp (algebraMap G (extendScalars h)) := by
    ext x
    rfl
  refine ⟨h', IsGalois.of_equiv_equiv hc, ?_⟩
  rwa [← Algebra.finrank_eq_of_equiv_equiv (eqvImg hKK hAB hKA hBK G) g hc]

theorem img_chain {G0 G1 : IntermediateField A B} (t : Relation.ReflTransGen (IsPrimeDegreeGaloisStep₄ A B) G0 G1) :
    Relation.ReflTransGen (IsPrimeDegreeGaloisStep₄ K K') (img hKK hAB hKA G0) (img hKK hAB hKA G1) := by
  induction t with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (img_step hKK hAB hKA hBK s)

end lift

section sub
variable {K K' : Fld} [Algebra K K'] (hKK : ∀ x : K, ((algebraMap K K' x : K') : Qb) = x)

def sub (E : Fld) (hKE : K ≤ E) : IntermediateField K K' where
  carrier := {x | (x : Qb) ∈ E}
  mul_mem' {a b} ha hb := by simpa using E.mul_mem ha hb
  one_mem' := by simpa using E.one_mem
  add_mem' {a b} ha hb := by simpa using E.add_mem ha hb
  zero_mem' := by simpa using E.zero_mem
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq, hKK]
    exact hKE r.2
  inv_mem' x hx := by simpa using E.inv_mem hx

theorem sub_bot (E : Fld) (hKE : K ≤ E) (h : E = K) : sub hKK E hKE = ⊥ := by
  subst h
  ext x
  constructor
  · intro hx
    exact IntermediateField.mem_bot.2 ⟨⟨x, hx⟩, Subtype.ext (hKK _)⟩
  · intro hx
    obtain ⟨k, rfl⟩ := IntermediateField.mem_bot.1 hx
    have hk := k.2
    rw [← hKK k] at hk
    exact hk

theorem sub_top (E : Fld) (hKE : K ≤ E) (h : E = K') : sub hKK E hKE = ⊤ := by
  subst h
  ext x
  exact ⟨fun _ => mem_top, fun _ => x.2⟩

variable {A B : Fld} [Algebra A B] (hAB : ∀ x : A, ((algebraMap A B x : B) : Qb) = x) (hKA : K ≤ A)

theorem img_bot : img hKK hAB hKA (⊥ : IntermediateField A B) = sub hKK A hKA := by
  ext x
  rw [mem_img]
  constructor
  · rintro ⟨y, hy, ey⟩
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hy
    show (x : Qb) ∈ A
    rw [← ey, hAB]
    exact a.2
  · intro hx
    exact ⟨algebraMap A B ⟨x, hx⟩, IntermediateField.algebraMap_mem _ _, by rw [hAB]⟩

theorem img_top (hKB : K ≤ B) : img hKK hAB hKA (⊤ : IntermediateField A B) = sub hKK B hKB := by
  ext x
  rw [mem_img]
  constructor
  · rintro ⟨y, -, ey⟩
    show (x : Qb) ∈ B
    rw [← ey]
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, mem_top, rfl⟩

end sub

theorem tower_chain {K K' : Fld} [NumberField K] [NumberField K'] (hle : K ≤ K') {F : ℕ → Fld} {e : ℕ → ℕ} {m : ℕ}
    (h0 : F 0 = K) (hm : F m = K') (hc : ∀ i < m, ArtinGalois.Data.CycExt (e i) (F i) (F (i + 1))) :
    letI := ArtinGalois.alg hle
    SolubleTowers.IsTower K K' := by
  letI := ArtinGalois.alg hle
  have hKK : ∀ x : K, ((algebraMap K K' x : K') : Qb) = x := fun _ => rfl
  have mono : ∀ i ≤ m, K ≤ F i := by
    intro i
    induction i with
    | zero => exact fun _ => h0 ▸ le_rfl
    | succ i ih => exact fun hi => (ih (by omega)).trans (hc i (by omega)).1
  have up : ∀ d i, i + d = m → F i ≤ K' := by
    intro d
    induction d with
    | zero => intro i hi; rw [← hm, ← hi]; rfl
    | succ d ih => intro i hi; exact (hc i (by omega)).1.trans (ih (i + 1) (by omega))
  have top : ∀ i ≤ m, F i ≤ K' := fun i hi => up (m - i) i (by omega)
  have nf : ∀ i ≤ m, NumberField (F i) := by
    intro i hi
    cases i with
    | zero => exact h0 ▸ inferInstance
    | succ i =>
      haveI := (hc i (by omega)).2.1
      exact {}
  have step : ∀ i (hi : i < m), Relation.ReflTransGen (IsPrimeDegreeGaloisStep₄ K K') (sub hKK (F i) (mono i hi.le))
      (sub hKK (F (i + 1)) (mono (i + 1) hi)) := by
    intro i hi
    haveI := nf i hi.le
    haveI := nf (i + 1) hi
    have hci := hc i hi
    letI := ArtinGalois.alg hci.1
    have t : SolubleTowers.IsTower (F i) (F (i + 1)) := cyc_tower hci
    have := img_chain hKK (fun _ => rfl) (mono i hi.le) (top (i + 1) hi) t
    rwa [img_bot hKK (fun _ => rfl) (mono i hi.le), img_top hKK (fun _ => rfl) (mono i hi.le) (mono (i + 1) hi)] at this
  have all : ∀ i (hi : i ≤ m), Relation.ReflTransGen (IsPrimeDegreeGaloisStep₄ K K') (sub hKK (F 0) (mono 0 (Nat.zero_le _)))
      (sub hKK (F i) (mono i hi)) := by
    intro i
    induction i with
    | zero => intro _; exact .refl
    | succ i ih => intro hi; exact (ih (by omega)).trans (step i (by omega))
  have := all m le_rfl
  rw [sub_bot hKK _ _ h0, sub_top hKK _ _ hm] at this
  exact this

theorem totCx {K : Fld} [NumberField K] {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (h : DworkFamily.St.cyc p ≤ K) :
    IsTotallyComplex K := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb p
  have hm : ζ ∈ DworkFamily.St.cyc p := IntermediateField.subset_adjoin ℚ _ hζ.pow_eq_one
  let z : K := ⟨ζ, h hm⟩
  refine ⟨fun w => ?_⟩
  by_contra hw
  rw [← InfinitePlace.not_isReal_iff_isComplex, not_not] at hw
  set f := InfinitePlace.embedding_of_isReal hw
  have e : f z ^ p = 1 := by
    rw [← map_pow]
    have : z ^ p = 1 := Subtype.ext (by simpa using hζ.pow_eq_one)
    rw [this, map_one]
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  rcases (pow_eq_one_iff_cases).1 e with h0 | h1 | ⟨_, hev⟩
  · exact (Fact.out : p.Prime).ne_zero h0
  · have : z = 1 := f.injective (by rw [h1, map_one])
    exact hζ.ne_one (Fact.out : p.Prime).one_lt (congrArg Subtype.val this)
  · exact (Nat.not_even_iff_odd.2 hodd) hev

end ArtinGaloisProofs.CyclicTowerBaseChangeForm
