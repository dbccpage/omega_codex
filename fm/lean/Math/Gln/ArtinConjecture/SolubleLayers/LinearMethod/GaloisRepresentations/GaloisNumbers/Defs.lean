import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisForms.Defs
noncomputable section
namespace ArtinSoluble.L.Rep.Point
open Matrix Lines
variable {p : ℕ} {K : LimitField p} {A R ν ι κ : Type} [CommRing A] [CommRing R] [Algebra A R] [Fintype ν]

variable (K R ν) in
def evₗ : Chain K R ν →ₗ[R] (K.toSubgroup → ν → R) →ₗ[R] R := Finsupp.lsum R fun g => (dotProductBilin R R).compl₂ (.proj g)

def ev (c : Chain K R ν) : (K.toSubgroup → ν → R) →ₗ[R] R := evₗ K R ν c

theorem ev_apply (c : Chain K R ν) (h) : ev c h = c.sum fun g a => a ⬝ᵥ h g := by simp [ev, evₗ]

@[simp] theorem ev_single (g : K.toSubgroup) (a : ν → R) (h) : ev (.single g a) h = a ⬝ᵥ h g := by simp [ev_apply]

variable [DecidableEq ν] {W : MatRep K.toSubgroup ν R} {S : Set (Place p)} {c : Chain K R ν}

variable (W) in
def closed : Submodule R (Chain K R ν) := LinearMap.ker ((evₗ K R ν).compl₂ (cobd W.lin))

theorem mem_closed : c ∈ closed W ↔ ∀ x, ev c (cobd W.lin x) = 0 := LinearMap.mem_ker.trans LinearMap.ext_iff

theorem mem_closed' : c ∈ closed W ↔ (c.sum fun g a => a ᵥ* (W g - 1)) = 0 := by
  rw [mem_closed, ← dotProduct_eq_zero_iff]
  simp only [ev_apply, Finsupp.sum, sum_dotProduct, ← dotProduct_mulVec, sub_mulVec, one_mulVec, cobd_apply, MatRep.lin_apply]

theorem ev_eq_zero (hc : c ∈ closed W) {h} (hh : h ∈ LinearMap.range (cobd W.lin)) : ev c h = 0 := by
  obtain ⟨x, rfl⟩ := hh; exact mem_closed.1 hc x

theorem cycles_le_closed : cycles W ≤ closed W := Submodule.span_le.2 fun _ ⟨_, _, h⟩ => mem_closed'.2 h.zero

theorem single_closed {g} {a : ν → R} (h : a ᵥ* W g = a) : .single g a ∈ closed W := by simp [mem_closed', vecMul_sub, h]

theorem mem_cycles_of_indep [DecidableEq κ] {c : κ → Chain K R ν} (h : Indep A W c) (i) : c i ∈ cycles W :=
  let ⟨v, h, _⟩ := h; Submodule.subset_span ⟨v i, h i⟩

def rows [DecidableEq ι] (Q : ι → Marked p) (ℓ : ι → ν → R) (c : κ → Chain K R ν) (J : Finset ι) : κ ⊕ ι → Chain K R ν :=
  Sum.elim c fun i => .single (inK K.toSubgroup (if i ∈ J then (Q i).φ else (Q i).τ)) (ℓ i)

theorem num_eq [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {T Z} (M : GModel A W T Z (κ ⊕ ι)) (Q ℓ c J) :
    M.num Q ℓ c J = M.det (rows Q ℓ c J) := rfl

variable [Fact p.Prime]

theorem rows_closed [DecidableEq ι] {Q : ι → Marked p} {ℓ : ι → ν → R} (hW : W.IsRep A S) (hQ : IsNew K S Q)
    (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0) {c : κ → Chain K R ν} (hc : ∀ i, c i ∈ cycles W) (J) :
    ∀ i, rows Q ℓ c J i ∈ closed W
  | .inl i => cycles_le_closed (hc i)
  | .inr i => single_closed (by
    split
    · simpa using (hℓ i).vecMul_φ
    · rw [hW.unr _ (τ_mem_inertiaOff (hQ.deep i) (hQ.not_mem i)), vecMul_one])

variable (A W S) in
structure TotReg : Prop where
  complex : TotallyComplex K.toSubgroup
  level : IsLevel K S
  rep : W.IsRep A S
  inv : ∀ w ∈ S, localInv W.lin w = ⊥ ∧ localInv (W.tate A).lin w = ⊥

theorem _root_.ArtinSoluble.L.Rep.Regular.totReg (h : Regular A W S) : TotReg A W S := ⟨h.complex, h.level, h.rep, h.inv⟩

theorem TotReg.tate [IsLocalRing A] (h : TotReg A W S) : TotReg A (W.tate A) S :=
  ⟨h.complex, h.level, h.rep.tate h.level.pPlaces_subset, fun w hw => by rw [MatRep.tate_tate]; exact (h.inv w hw).symm⟩

structure IsDet [Fintype κ] [DecidableEq κ] (W : MatRep K.toSubgroup ν R) (C : Submodule R (K.toSubgroup → ν → R))
    (d : (κ → Chain K R ν) → R) : Prop where
  ne_zero_iff : ∀ c, (∀ i, c i ∈ closed W) → (d c ≠ 0 ↔ ∀ h ∈ C, (∀ i, ev (c i) h = 0) → h ∈ LinearMap.range (cobd W.lin))
  surj : ∀ c, d c ≠ 0 → ∀ y : κ → R, ∃ h ∈ C, ∀ i, ev (c i) h = y i
  cross : ∀ h : κ → K.toSubgroup → ν → R, (∀ j, h j ∈ C) → ∀ c c', (∀ i, c i ∈ closed W) → (∀ i, c' i ∈ closed W) →
    d c * (of fun i j => ev (c' i) (h j)).det = d c' * (of fun i j => ev (c i) (h j)).det

end ArtinSoluble.L.Rep.Point
