import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation
noncomputable section
namespace ArtinSoluble.R.Setting
variable {p : ℕ} [Fact p.Prime] (D : Setting p)

abbrev T (S : Set (Place p)) : Type := Tor (D.K : Subgroup (𝔾 p)) D.c S
abbrev Γ : Type := D.T (pPlaces p)
abbrev toT (S : Set (Place p)) : D.GK →ₜ* D.T S := toTor (D.K : Subgroup (𝔾 p)) D.c S
abbrev toΓ : D.GK →ₜ* D.Γ := D.toT (pPlaces p)
abbrev classGroupToMinusQuotient (S : Set (Place p)) : Cl (D.K : Subgroup (𝔾 p)) S →ₜ* D.T S := Tor.ofCl _ D.c S
abbrev TorusToGamma {S : Set (Place p)} (h : pPlaces p ⊆ S) : D.T S →ₜ* D.Γ := Tor.map _ D.c h
def clToΓ {S : Set (Place p)} (h : pPlaces p ⊆ S) : Cl (D.K : Subgroup (𝔾 p)) S →ₜ* D.Γ :=
  (D.TorusToGamma h).comp (D.classGroupToMinusQuotient S)
@[simp] theorem clToΓ_toCl {S : Set (Place p)} (h : pPlaces p ⊆ S) (g : D.GK) :
    D.clToΓ h (toCl _ S g) = D.toΓ g := rfl

def IsNontrivialInGamma (g : 𝔾 p) : Prop := ∃ h : g ∈ D.K, D.toΓ ⟨g, h⟩ ≠ 1
def Good (w : Place p) : Prop := w ∉ pPlaces p ∧ ∃ g ∈ w.D, D.IsNontrivialInGamma g
def CStable (S : Set (Place p)) : Prop := ∀ w ∈ S, D.c • w ∈ S
def pR : Set (Place p) := pPlaces p ∪ D.R

structure IsModulus (S : Set (Place p)) : Prop extends IsLevel (D.K : Subgroup (𝔾 p)) S where
  R_subset : D.R ⊆ S

structure IsGoodModulus (S : Set (Place p)) : Prop extends D.IsModulus S where
  good : ∀ w ∈ S, w ∉ pPlaces p → D.Good w
  deep : ∀ w ∈ S, w ∉ pPlaces p → w.IsDeep D.K

def levelKer (S : Set (Place p)) : Subgroup (𝔾 p) := (D.N ⊔ ramKer D.K S).topologicalClosure

def sqrtEps : D.GK →* ℤ_[p]ˣ :=
  Classical.epsilon fun s : D.GK →* ℤ_[p]ˣ => (∀ g, s g ^ 2 = eps p g) ∧
    (∀ g, PadicInt.toZMod (s g : ℤ_[p]) = 1) ∧ Continuous fun g => (s g : ℤ_[p])

variable {A : Type} [CommRing A]

variable (A) in
def ωK : D.GK →* Aˣ := (Units.map (Int.castRingHom A).toMonoidHom).comp (D.ω.comp (Subgroup.subtype _))
@[simp] theorem coe_ωK (g : D.GK) : (D.ωK A g : A) = ((D.ω g : ℤ) : A) := rfl

def V (θ : D.W →* Aˣ) : MatRep D.GK (ZMod p) A where
  toFun g := Matrix.of fun i j => if i = D.act g j then (θ (D.ξ j g) : A) else 0
  map_one' := by ext i j; simp [Matrix.one_apply]
  map_mul' g h := by
    ext i j
    simp [Matrix.mul_apply, D.act_mul (D.K_le_F g.2) (D.K_le_F h.2), D.ξ_mul g.2 h.2]

theorem V_apply (θ : D.W →* Aˣ) (g : D.GK) (i j : ZMod p) :
    D.V θ g i j = if i = D.act g j then (θ (D.ξ j g) : A) else 0 := rfl

variable (A) in
def PermutationModuleBar : MatRep D.GK (ZMod p) A := D.V 1

@[ext] structure Layer where
  U : LimitField p
  le_Kω : U ≤ D.Kω
  N_le : D.N ≤ U
  conj_mem : ∀ g ∈ D.Kc, ∀ x ∈ U, g * x * g⁻¹ ∈ U
  unram : ∀ w ∉ pPlaces p, ¬ D.Good w → w.Unram D.K U

def layerK1 : D.Layer :=
  ⟨D.K1, D.K1_le_Kω, D.N_le_K1, fun _ hg _ => D.conj_mem_K1 (D.basicData_Kc_le_F hg),
    fun w _ _ _ hg => D.K1_unram w ⟨hg.1, D.K_le_F hg.2⟩⟩

namespace Layer
variable {D} (L B : D.Layer)

instance : Min D.Layer := ⟨fun L B => ⟨L.U ⊓ B.U, inf_le_left.trans L.le_Kω, le_inf L.N_le B.N_le,
  fun g hg x hx => ⟨L.conj_mem g hg x hx.1, B.conj_mem g hg x hx.2⟩,
  fun w h h' => le_inf (L.unram w h h') (B.unram w h h')⟩⟩
instance : Max D.Layer := ⟨fun L B => ⟨L.U ⊔ B.U, sup_le L.le_Kω B.le_Kω, le_sup_of_le_left L.N_le,
  fun g hg => sup_le (a := L.U.toSubgroup) (b := B.U.toSubgroup)
    (c := (L.U.toSubgroup ⊔ B.U.toSubgroup).comap (MulAut.conj g).toMonoidHom)
    (fun x hx => Subgroup.mem_sup_left (L.conj_mem g hg x hx))
    (fun x hx => Subgroup.mem_sup_right (B.conj_mem g hg x hx)),
  fun w h h' => le_sup_of_le_left (L.unram w h h')⟩⟩
instance : PartialOrder D.Layer := .lift U fun _ _ => Layer.ext
instance : Lattice D.Layer where
  inf := min
  sup := max
  inf_le_left a b := inf_le_left (a := a.U) (b := b.U)
  inf_le_right a b := inf_le_right (a := a.U) (b := b.U)
  le_inf a b c h h' := (le_inf h h' : a.U ≤ b.U ⊓ c.U)
  le_sup_left a b := le_sup_left (a := a.U) (b := b.U)
  le_sup_right a b := le_sup_right (a := a.U) (b := b.U)
  sup_le a b c h h' := (sup_le h h' : a.U ⊔ b.U ≤ c.U)
instance : OrderTop D.Layer where
  top := ⟨D.Kω, le_rfl, D.N_le_Kω, fun _ hg _ => D.conj_mem_Kω (D.basicData_Kc_le_F hg),
    fun w h h' _ hg => D.K1_le_Kω (D.layerK1.unram w h h' hg)⟩
  le_top L := L.le_Kω

variable {L B} in theorem le_def : L ≤ B ↔ L.U ≤ B.U := .rfl
@[simp] theorem inf_U : (L ⊓ B).U = L.U ⊓ B.U := rfl
@[simp] theorem sup_U : (L ⊔ B).U = L.U ⊔ B.U := rfl
@[simp] theorem top_U : (⊤ : D.Layer).U = D.Kω := rfl
theorem le_K : L.U ≤ D.K := L.le_Kω.trans D.Kω_le_K

def r : ℕ := p * (L.U : Subgroup (𝔾 p)).relIndex D.E.E

def Safe : Prop := ∀ g ∈ D.Kω, ∃ l ∈ L.U, D.rot l = D.rot g ∧ eps p l = eps p g
def Abelian : Prop := ∀ g ∈ D.K, ∀ h ∈ D.K, g * h * g⁻¹ * h⁻¹ ∈ L.U
structure IsAnticyclotomic₂ : Prop where
  abelian : L.Abelian
  inverts : ∀ g ∈ D.Kω, D.c * g * D.c⁻¹ * g ∈ L.U
def Clean (n : ℕ) : Prop := ∀ w ∈ D.R, p ^ n ∣ (L.U : Subgroup (𝔾 p)).relIndex (w.I ⊓ D.K)
structure IsBottom (n : ℕ) : Prop where
  isAnticyclotomic : L.IsAnticyclotomic₂
  clean : L.Clean n
structure HasBottom (n : ℕ) (B : D.Layer) : Prop where
  bottom : B.IsBottom n
  le : L ≤ B
  unram : UnramOutside B.U L.U (pPlaces p)
def Admissible (n : ℕ) : Prop := ∃ B, L.HasBottom n B

abbrev sub : Subgroup D.GK := (L.U : Subgroup (𝔾 p)).subgroupOf D.K
instance : L.sub.Normal := ⟨fun x hx g => L.conj_mem g (D.setting_le_conjugationFixedField g.2) x hx⟩

def Gal : Type := D.GK ⧸ L.sub
instance : Group L.Gal := inferInstanceAs (Group (D.GK ⧸ L.sub))
instance : Finite L.Gal := inferInstanceAs (Finite (D.GK ⧸ L.sub))
instance : Fintype L.Gal := .ofFinite _
instance : DecidableEq L.Gal := Classical.decEq _

def toGal : D.GK →* L.Gal := QuotientGroup.mk' L.sub
theorem toGal_surjective : Function.Surjective L.toGal := Quot.mk_surjective
@[simp] theorem toGal_eq_one {g : D.GK} : L.toGal g = 1 ↔ (g : 𝔾 p) ∈ L.U := QuotientGroup.eq_one_iff g
theorem toGal_eq {g h : D.GK} : L.toGal g = L.toGal h ↔ (g : 𝔾 p)⁻¹ * h ∈ L.U := QuotientGroup.eq
def lift (g : L.Gal) : D.GK := Function.surjInv L.toGal_surjective g
@[simp] theorem toGal_lift (g : L.Gal) : L.toGal (L.lift g) = g := Function.surjInv_eq _ g

def cGal : L.Gal →* L.Gal :=
  QuotientGroup.map L.sub L.sub D.cK.toMonoidHom fun x hx => L.conj_mem _ D.conjugation_mem_conjugationFixedField x hx
@[simp] theorem cGal_toGal (g : D.GK) : L.cGal (L.toGal g) = L.toGal (D.cK g) := rfl
@[simp] theorem cGal_cGal (g : L.Gal) : L.cGal (L.cGal g) = g := by
  obtain ⟨g, rfl⟩ := L.toGal_surjective g
  let n : D.GK := ⟨_, D.N_le_K D.c_sq⟩
  have h1 : L.toGal n = 1 := L.toGal_eq_one.2 (L.N_le D.c_sq)
  have h2 : D.cK (D.cK g) = n * g * n⁻¹ := by ext; simp [n, mul_assoc]
  simp [h2, h1]
def ωGal : L.Gal →* ℤˣ :=
  QuotientGroup.lift L.sub (D.ω.comp (Subgroup.subtype _)) fun _ hx => (D.mem_Kω.1 (L.le_Kω hx)).2
@[simp] theorem ωGal_toGal (g : D.GK) : L.ωGal (L.toGal g) = D.ω g := rfl

variable {L B}
def res (h : L ≤ B) : L.Gal →* B.Gal := QuotientGroup.map L.sub B.sub (.id _) fun _ hx => h hx
@[simp] theorem res_toGal (h : L ≤ B) (g : D.GK) : res h (L.toGal g) = B.toGal g := rfl
theorem res_surjective (h : L ≤ B) : Function.Surjective (res h) := .of_comp (g := L.toGal) B.toGal_surjective
@[simp] theorem res_self (g : L.Gal) : res le_rfl g = g := by obtain ⟨g⟩ := g; rfl
@[simp] theorem res_res {C : D.Layer} (h : L ≤ B) (h' : B ≤ C) (g : L.Gal) :
    res h' (res h g) = res (h.trans h') g := by obtain ⟨g⟩ := g; rfl
@[simp] theorem res_cGal (h : L ≤ B) (g : L.Gal) : res h (L.cGal g) = B.cGal (res h g) := by
  obtain ⟨g⟩ := g; rfl
@[simp] theorem ωGal_res (h : L ≤ B) (g : L.Gal) : B.ωGal (res h g) = L.ωGal g := by obtain ⟨g⟩ := g; rfl
end Layer

@[ext] structure Probe extends Marked p where
  isDeep : toMarked.IsDeep D.K
  tame_τ : w.tame τ = 1
  c_fixes : ∃ n ∈ D.N, D.c * n ∈ w.D
  c_φ : D.c * φ * D.c⁻¹ * φ⁻¹ ∈ D.N
  ξ_ne_one : ∀ j, j ≠ 0 → D.ξ j φ ≠ 1

instance : DecidableEq D.Probe := Classical.decEq _

variable {D}
def Probe.τK (q : D.Probe) : D.GK := ⟨q.τ, q.isDeep.isTau.1.2⟩
def Probe.φK (q : D.Probe) : D.GK := ⟨q.φ, q.isDeep.isFrob.1⟩
@[simp] theorem Probe.coe_τK (q : D.Probe) : (q.τK : 𝔾 p) = q.τ := rfl
@[simp] theorem Probe.coe_φK (q : D.Probe) : (q.φK : 𝔾 p) = q.φ := rfl

def primesUnderProbes (Q : Finset D.Probe) : Set (Place p) := {v | ∃ q ∈ Q, v ∈ q.w.prime D.K}

structure Layer.Splits (L : D.Layer) (Q : Finset D.Probe) : Prop where
  distinct : ∀ q ∈ Q, ∀ q' ∈ Q, q'.w ∈ q.w.prime D.K → q = q'
  split : ∀ q ∈ Q, q.w.Split D.K L.U

abbrev Layer.Places (L : D.Layer) (Q : Finset D.Probe) : Type := Q × L.Gal

def Layer.marked (L : D.Layer) (q : D.Probe) (g : L.Gal) : Marked p := (L.lift g : 𝔾 p) • q.toMarked

end ArtinSoluble.R.Setting
