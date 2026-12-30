import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.HomogeneousCochains
noncomputable section
namespace ArtinSoluble.DiscreteCohomology
open MulAction

def almost (G P : Type) [Group G] [MulAction G P] : Filter P := Filter.cofinite.comap (orbit G)

class HasInertia (G P : Type) [Group G] [TopologicalSpace G] [MulAction G P] where
  decomp : P → Subgroup G
  mem_decomp : ∀ {g : G} {w : P}, g ∈ decomp w ↔ g • w = w
  inertia : P → Subgroup G
  inertia_le : ∀ w, inertia w ≤ decomp w
  inertia_conj : ∀ (g : G) (w : P), ∀ h ∈ inertia w, g * h * g⁻¹ ∈ inertia (g • w)
  inertia_almost : ∀ U : OpenNormalSubgroup G, ∀ᶠ w in almost G P, inertia w ≤ U.toSubgroup
export HasInertia (decomp mem_decomp inertia inertia_le inertia_conj inertia_almost)

variable {G P : Type} [Group G] [MulAction G P]

theorem almost_iff {q : P → Prop} :
    (∀ᶠ w in almost G P, q w) ↔ ∃ s : Set P, s.Finite ∧ ∀ w, ¬ q w → ∃ g : G, g • w ∈ s := by
  rw [almost, Filter.Eventually, Filter.mem_comap_iff_compl, Filter.mem_cofinite, compl_compl]
  constructor
  · intro h
    obtain ⟨s, -, hs, e⟩ := h.exists_subset_finite_image_eq subset_rfl
    refine ⟨s, hs, fun w hw => ?_⟩
    obtain ⟨v, hv, e⟩ := e.symm.subset ⟨w, hw, rfl⟩
    obtain ⟨g, rfl⟩ := orbit_eq_iff.1 e
    exact ⟨g, hv⟩
  · rintro ⟨s, hs, h⟩
    refine (hs.image (orbit G)).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨g, hg⟩ := h w hw
    exact ⟨_, hg, orbit_smul g w⟩

theorem almost_smul {q : P → Prop} (h : ∀ᶠ w in almost G P, q w) : ∀ᶠ w in almost G P, ∀ g : G, q (g • w) := by
  rw [almost, Filter.eventually_comap] at *
  exact h.mono fun o ho w e g => ho _ ((orbit_smul g w).trans e)

def Stable (L : Subgroup G) (T : Set P) : Prop := ∀ g ∈ L, ∀ w ∈ T, g • w ∈ T

structure Reps (L : Subgroup G) {ι : Type} (v : ι → P) (T : Set P) : Prop where
  mem_iff : ∀ w, w ∈ T ↔ ∃ j, ∃ g ∈ L, g • v j = w
  inj : ∀ i j, ∀ g ∈ L, g • v i = v j → i = j

variable [TopologicalSpace G] {K K' : Subgroup G} {R R' : Type} [Ring R] [Ring R'] {M M' M₂ : Type}
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M₂] [Module R' M₂] {k n : ℕ}

structure IsFam (ρ : Representation R K M) (H : Subgroup G) (u : P → Fn G M k) : Prop where
  smooth : ∃ U : OpenNormalSubgroup G, ∀ w, Through U.toSubgroup (u w) ∧ ∀ g ∈ U, u (g • w) = u w
  equiv : ∀ g : K, (g : G) ∈ H → ∀ w (x : Fin k → G), (u ((g : G) • w) fun i => g * x i) = ρ g (u w x)
  nil : k = 0 → u = 0

namespace IsFam
variable {ρ : Representation R K M} {H H' N : Subgroup G} {u u' : P → Fn G M k}
theorem const {f : Fn G M k} (h : IsCochain ρ H N f) : IsFam ρ H fun _ : P => f :=
  ⟨h.smooth.imp fun _ hU _ => ⟨hU, fun _ _ => rfl⟩, fun g hg _ => h.equiv g hg, fun e => funext fun _ => h.nil e⟩
theorem zero : IsFam ρ H (0 : P → Fn G M k) := const (N := ⊥) .zero
theorem add (h : IsFam ρ H u) (h' : IsFam ρ H u') : IsFam ρ H (u + u') := by
  obtain ⟨U, hU⟩ := h.smooth; obtain ⟨V, hV⟩ := h'.smooth
  exact ⟨⟨U ⊓ V, fun w => ⟨((hU w).1.anti inf_le_left).add ((hV w).1.anti inf_le_right),
    fun g hg => by simp [(hU w).2 g hg.1, (hV w).2 g hg.2]⟩⟩,
    fun g hg w x => by simp [h.equiv g hg, h'.equiv g hg], fun e => by simp [h.nil e, h'.nil e]⟩
theorem smul (h : IsFam ρ H u) (r : R) : IsFam ρ H (r • u) :=
  ⟨h.smooth.imp fun _ hU w => ⟨(hU w).1.smul r, fun g hg => by simp [(hU w).2 g hg]⟩,
    fun g hg w x => by simp [h.equiv g hg], fun e => by simp [h.nil e]⟩
theorem neg (h : IsFam ρ H u) : IsFam ρ H (-u) := by simpa using h.smul (-1)
theorem sub (h : IsFam ρ H u) (h' : IsFam ρ H u') : IsFam ρ H (u - u') := sub_eq_add_neg u u' ▸ h.add h'.neg
theorem d (h : IsFam ρ H u) : IsFam ρ H fun w => dF (u w) :=
  ⟨h.smooth.imp fun _ hU w => ⟨(hU w).1.d, fun g hg => congrArg dF ((hU w).2 g hg)⟩,
    fun g hg w x => by simp only [dF_apply, h.equiv g hg, map_sum, map_zsmul], by simp⟩
theorem anti (h : IsFam ρ H u) (l : H' ≤ H) : IsFam ρ H' u := ⟨h.smooth, fun g hg => h.equiv g (l hg), h.nil⟩
theorem eval (h : IsFam ρ H u) (w : P) (l : K ⊓ H' ≤ H ⊓ stabilizer G w) (t : Through (K ⊓ H' ⊓ N) (u w)) :
    IsCochain ρ H' N (u w) :=
  ⟨h.smooth.imp fun _ hU => (hU w).1, fun g hg x => by
    rw [← h.equiv g (l ⟨g.2, hg⟩).1, show (g : G) • w = w from (l ⟨g.2, hg⟩).2], t, fun e => congrFun (h.nil e) w⟩
theorem conj (h : IsFam ρ H u) {ρ' : Representation R' K' M₂} {g : G} {φ : M → M₂}
    (c : Compat ρ H ρ' H' g φ) (z : φ 0 = 0) : IsFam ρ' H' fun w x => φ (u (g⁻¹ • w) fun i => g⁻¹ * x i) := by
  refine ⟨h.smooth.imp fun U hU w => ⟨(hU _).1.conj φ g fun ν hν => U.isNormal'.conj_mem' ν hν g,
    fun ν hν => ?_⟩, fun a ha w x => ?_, fun e => by rw [h.nil e]; exact funext₂ fun _ _ => z⟩
  · rw [← (hU (g⁻¹ • w)).2 _ (U.isNormal'.conj_mem' ν hν g)]; simp [mul_smul]
  · obtain ⟨b, hb, e, hφ⟩ := c a ha
    rw [← hφ, ← h.equiv b hb, e]; simp [mul_assoc, mul_smul]
end IsFam

variable [HasInertia G P]

def Unram (ρ : Representation R K M) (H : Subgroup G) (S : Set P) : Prop :=
  ∀ w ∉ S, TrivialOn ρ (H ⊓ inertia w)

structure IsSemi (ρ : Representation R K M) (H : Subgroup G) (S T : Set P) (a : P → Fn G M k) : Prop where
  fam : IsFam ρ H a
  almost : ∀ᶠ w in almost G P, a w = 0
  supp : ∀ w ∉ T, a w = 0
  unram : ∀ w ∉ S, Through (K ⊓ H ⊓ inertia w) (a w)

structure IsSel (ρ : Representation R K M) (H : Subgroup G) (S Z : Set P)
    (f : Fn G M (n + 1)) (a : P → Fn G M (n + 1)) (u : P → Fn G M n) : Prop where
  glob : IsCochain ρ H ⊥ f
  fam : IsFam ρ H a
  hom : IsFam ρ H u
  almost : ∀ᶠ w in almost G P, a w = f ∧ u w = 0
  strict : ∀ w ∈ Z, a w = 0
  unram : ∀ w ∉ S, Through (K ⊓ H ⊓ inertia w) (a w)

variable (ρ : Representation R K M) (H : Subgroup G) (S Z T : Set P)

def semis (k : ℕ) : Submodule R (P → Fn G M k) where
  carrier := {a | IsSemi ρ H S T a}
  zero_mem' := ⟨.zero, by simp, by simp, fun _ _ => .zero⟩
  add_mem' h h' := ⟨h.fam.add h'.fam, (h.almost.and h'.almost).mono fun w e => by simp [e],
    fun w e => by simp [h.supp w e, h'.supp w e], fun w e => (h.unram w e).add (h'.unram w e)⟩
  smul_mem' r _ h := ⟨h.fam.smul r, h.almost.mono fun w e => by simp [e], fun w e => by simp [h.supp w e],
    fun w e => (h.unram w e).smul r⟩

def semilocalDifferential (n : ℕ) : semis ρ H S T (n + 1) →ₗ[R] semis ρ H S T (n + 1 + 1) where
  toFun a := ⟨fun w => dF (a.1 w), a.2.fam.d, a.2.almost.mono fun w e => by simp [e],
    fun w e => by simp [a.2.supp w e], fun w e => (a.2.unram w e).d⟩
  map_add' a b := Subtype.ext (funext fun w => map_add dF (a.1 w) (b.1 w))
  map_smul' r a := Subtype.ext (funext fun w => dF_smul r (a.1 w))

@[simp] theorem semilocalDifferential_val (n a w) : (semilocalDifferential ρ H S T n a).1 w = dF (a.1 w) := rfl

abbrev semi : Cx R where
  X n := semis ρ H S T (n + 1)
  d := semilocalDifferential ρ H S T
  dd _ a := Subtype.ext (funext fun w => dF_dF (a.1 w))

def selmerCochains (n : ℕ) : Submodule R (Fn G M (n + 1) × (P → Fn G M (n + 1)) × (P → Fn G M n)) where
  carrier := {c | IsSel ρ H S Z c.1 c.2.1 c.2.2}
  zero_mem' := ⟨.zero, .zero, .zero, by simp, by simp, fun _ _ => .zero⟩
  add_mem' h h' := ⟨h.glob.add h'.glob, h.fam.add h'.fam, h.hom.add h'.hom,
    (h.almost.and h'.almost).mono fun w e => by simp [e],
    fun w e => by simp [h.strict w e, h'.strict w e], fun w e => (h.unram w e).add (h'.unram w e)⟩
  smul_mem' r _ h := ⟨h.glob.smul r, h.fam.smul r, h.hom.smul r, h.almost.mono fun w e => by simp [e],
    fun w e => by simp [h.strict w e], fun w e => (h.unram w e).smul r⟩

def selmerDifferential (n : ℕ) : selmerCochains ρ H S Z n →ₗ[R] selmerCochains ρ H S Z (n + 1) where
  toFun c := ⟨(dF c.1.1, fun w => dF (c.1.2.1 w), fun w => c.1.1 - c.1.2.1 w - dF (c.1.2.2 w)),
    c.2.glob.d, c.2.fam.d, ((IsFam.const c.2.glob).sub c.2.fam).sub c.2.hom.d,
    c.2.almost.mono fun w e => by simp [e], fun w e => by simp [c.2.strict w e], fun w e => (c.2.unram w e).d⟩
  map_add' a b := by ext <;> simp; abel
  map_smul' r a := by ext <;> simp [dF_smul, smul_sub]

@[simp] theorem selmerDifferential_val (n c) : (selmerDifferential ρ H S Z n c).1 =
    (dF c.1.1, fun w => dF (c.1.2.1 w), fun w => c.1.1 - c.1.2.1 w - dF (c.1.2.2 w)) := rfl

abbrev sel : Cx R where
  X n := selmerCochains ρ H S Z n
  d := selmerDifferential ρ H S Z
  dd _ c := by ext <;> simp

def selmerToGlobal : (sel ρ H S Z).Hom (cx ρ H ⊥) :=
  ⟨fun _ => ⟨⟨fun c => ⟨c.1.1, c.2.glob⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
@[simp] theorem selmerToGlobal_val (n c) : ((selmerToGlobal ρ H S Z).f n c).1 = c.1.1 := rfl

variable {ρ H S Z T} {H' N : Subgroup G} {S' Z' T' : Set P}

theorem selmerCochains_ext {c c' : selmerCochains ρ H S Z n} (h₁ : c.1.1 = c'.1.1) (h₂ : ∀ w, c.1.2.1 w = c'.1.2.1 w)
    (h₃ : ∀ w, c.1.2.2 w = c'.1.2.2 w) : c = c' := Subtype.ext (Prod.ext h₁ (Prod.ext (funext h₂) (funext h₃)))

theorem IsSel.mono {f : Fn G M (n + 1)} {a u} (h : IsSel ρ H S Z f a u) (lH : H' ≤ H) (lS : S ⊆ S' ∪ Z)
    (lZ : Z' ⊆ Z) : IsSel ρ H' S' Z' f a u :=
  ⟨h.glob.anti lH le_rfl, h.fam.anti lH, h.hom.anti lH, h.almost, fun w e => h.strict w (lZ e), fun w e => by
    by_cases s : w ∈ S
    · rw [h.strict w ((lS s).resolve_left e)]; exact .zero
    · exact (h.unram w s).anti (by gcongr)⟩

theorem IsSemi.mono {a : P → Fn G M k} (h : IsSemi ρ H S T a) (lH : H' ≤ H) (lS : S ⊆ S') (lT : T ⊆ T') :
    IsSemi ρ H' S' T' a :=
  ⟨h.fam.anti lH, h.almost, fun w e => h.supp w fun t => e (lT t),
    fun w e => (h.unram w fun s => e (lS s)).anti (by gcongr)⟩

theorem IsSel.conj {f : Fn G M (n + 1)} {a u} (h : IsSel ρ H S Z f a u) {ρ' : Representation R' K' M₂} {g : G}
    {φ : M → M₂} (c : Compat ρ H ρ' H' g φ) (z : φ 0 = 0) (lS : ∀ w, g⁻¹ • w ∈ S → w ∈ S')
    (lZ : ∀ w ∈ Z', g⁻¹ • w ∈ Z) :
    IsSel ρ' H' S' Z' (fun x => φ (f fun i => g⁻¹ * x i)) (fun w x => φ (a (g⁻¹ • w) fun i => g⁻¹ * x i))
      (fun w x => φ (u (g⁻¹ • w) fun i => g⁻¹ * x i)) :=
  ⟨h.glob.conj c z (by simp), h.fam.conj c z, h.hom.conj c z,
    (almost_smul h.almost).mono fun w e => by simp [e g⁻¹, z, Pi.zero_def],
    fun w e => by simp [h.strict _ (lZ w e), z, Pi.zero_def],
    fun w e => (h.unram _ (mt (lS w) e)).conj φ g fun ν hν =>
      ⟨c.mem hν.1, by simpa using inertia_conj g⁻¹ w ν hν.2⟩⟩

theorem IsSemi.conj {a : P → Fn G M k} (h : IsSemi ρ H S T a) {ρ' : Representation R' K' M₂} {g : G}
    {φ : M → M₂} (c : Compat ρ H ρ' H' g φ) (z : φ 0 = 0) (lS : ∀ w, g⁻¹ • w ∈ S → w ∈ S')
    (lT : ∀ w, g⁻¹ • w ∈ T → w ∈ T') : IsSemi ρ' H' S' T' fun w x => φ (a (g⁻¹ • w) fun i => g⁻¹ * x i) :=
  ⟨h.fam.conj c z, (almost_smul h.almost).mono fun w e => by simp [e g⁻¹, z, Pi.zero_def],
    fun w e => by simp [h.supp _ (mt (lT w) e), z, Pi.zero_def],
    fun w e => (h.unram _ (mt (lS w) e)).conj φ g fun ν hν =>
      ⟨c.mem hν.1, by simpa using inertia_conj g⁻¹ w ν hν.2⟩⟩

theorem IsSel.map {f : Fn G M (n + 1)} {a u} (h : IsSel ρ H S Z f a u) {ρ' : Representation R' K' M₂}
    {φ : M → M₂} (c : Compat ρ H ρ' H' 1 φ) (z : φ 0 = 0) :
    IsSel ρ' H' S Z (fun x => φ (f x)) (fun w x => φ (a w x)) (fun w x => φ (u w x)) := by
  simpa using h.conj (S' := S) (Z' := Z) c z (by simp) (by simp)

theorem IsSemi.map {a : P → Fn G M k} (h : IsSemi ρ H S T a) {ρ' : Representation R' K' M₂}
    {φ : M → M₂} (c : Compat ρ H ρ' H' 1 φ) (z : φ 0 = 0) : IsSemi ρ' H' S T fun w x => φ (a w x) := by
  simpa using h.conj (S' := S) (T' := T) c z (by simp) (by simp)

variable (ρ) in
def selmerRestriction (lH : H' ≤ H) (lS : S ⊆ S' ∪ Z) (lZ : Z' ⊆ Z) : (sel ρ H S Z).Hom (sel ρ H' S' Z') :=
  ⟨fun _ => Submodule.inclusion fun _ h => IsSel.mono h lH lS lZ, fun _ _ => rfl⟩
@[simp] theorem selmerRestriction_val (lH : H' ≤ H) (lS : S ⊆ S' ∪ Z) (lZ : Z' ⊆ Z) (n c) :
    ((selmerRestriction ρ lH lS lZ).f n c).1 = c.1 := rfl

variable (ρ) in
def semiRes (lH : H' ≤ H) (lS : S ⊆ S') (lT : T ⊆ T') : (semi ρ H S T).Hom (semi ρ H' S' T') :=
  ⟨fun _ => Submodule.inclusion fun _ h => IsSemi.mono h lH lS lT, fun _ _ => rfl⟩
@[simp] theorem semiRes_val (lH : H' ≤ H) (lS : S ⊆ S') (lT : T ⊆ T') (n c) :
    ((semiRes ρ lH lS lT).f n c).1 = c.1 := rfl

def selmerMap {ρ' : Representation R K M'} {φ} (e : EquivOn ρ ρ' H φ) (S Z : Set P) :
    (sel ρ H S Z).Hom (sel ρ' H S Z) where
  f _ := { toFun := fun c => ⟨(fun x => φ (c.1.1 x), fun w x => φ (c.1.2.1 w x), fun w x => φ (c.1.2.2 w x)),
             IsSel.map c.2 e.compat (map_zero φ)⟩
           map_add' := by intros; ext <;> exact map_add φ _ _
           map_smul' := by intros; ext <;> exact map_smul φ _ _ }
  comm _ c := by ext <;> simp [dF_map]
@[simp] theorem selmerMap_val {ρ' : Representation R K M'} {φ} (e : EquivOn ρ ρ' H φ) (n c) :
    ((selmerMap e S Z).f n c).1 = (fun x => φ (c.1.1 x), fun w x => φ (c.1.2.1 w x), fun w x => φ (c.1.2.2 w x)) := rfl

def semiMap {ρ' : Representation R K M'} {φ} (e : EquivOn ρ ρ' H φ) (S T : Set P) :
    (semi ρ H S T).Hom (semi ρ' H S T) where
  f _ := { toFun := fun a => ⟨fun w x => φ (a.1 w x), IsSemi.map a.2 e.compat (map_zero φ)⟩
           map_add' := by intros; ext; exact map_add φ _ _
           map_smul' := by intros; ext; exact map_smul φ _ _ }
  comm _ a := Subtype.ext (funext fun w => dF_map φ (a.1 w))
@[simp] theorem semiMap_val {ρ' : Representation R K M'} {φ} (e : EquivOn ρ ρ' H φ) (n a) :
    ((semiMap e S T).f n a).1 = fun w x => φ (a.1 w x) := rfl

section
variable {ρ' : Representation R K' M'} {g : G} {φ : M →ₗ[R] M'} (e : Compat ρ H ρ' H' g φ)
  (lS : ∀ w, g⁻¹ • w ∈ S → w ∈ S') (lZ : ∀ w ∈ Z', g⁻¹ • w ∈ Z) (lT : ∀ w, g⁻¹ • w ∈ T → w ∈ T')

def selmerConj : (sel ρ H S Z).Hom (sel ρ' H' S' Z') where
  f _ := { toFun := fun c => ⟨(fun x => φ (c.1.1 fun i => g⁻¹ * x i),
             fun w x => φ (c.1.2.1 (g⁻¹ • w) fun i => g⁻¹ * x i), fun w x => φ (c.1.2.2 (g⁻¹ • w) fun i => g⁻¹ * x i)),
             IsSel.conj c.2 e (map_zero φ) lS lZ⟩
           map_add' := by intros; ext <;> exact map_add φ _ _
           map_smul' := by intros; ext <;> exact map_smul φ _ _ }
  comm _ c := by ext <;> simp [dF_natural φ (g⁻¹ * ·)]
@[simp] theorem selmerConj_val (n c) : ((selmerConj e lS lZ).f n c).1 = (fun x => φ (c.1.1 fun i => g⁻¹ * x i),
    fun w x => φ (c.1.2.1 (g⁻¹ • w) fun i => g⁻¹ * x i), fun w x => φ (c.1.2.2 (g⁻¹ • w) fun i => g⁻¹ * x i)) := rfl

def semiConj : (semi ρ H S T).Hom (semi ρ' H' S' T') where
  f _ := { toFun := fun a => ⟨fun w x => φ (a.1 (g⁻¹ • w) fun i => g⁻¹ * x i), IsSemi.conj a.2 e (map_zero φ) lS lT⟩
           map_add' := by intros; ext; exact map_add φ _ _
           map_smul' := by intros; ext; exact map_smul φ _ _ }
  comm _ a := Subtype.ext (funext fun w => dF_natural φ (g⁻¹ * ·) (a.1 (g⁻¹ • w)))
@[simp] theorem semiConj_val (n a) :
    ((semiConj e lS lT).f n a).1 = fun w x => φ (a.1 (g⁻¹ • w) fun i => g⁻¹ * x i) := rfl
end

structure IsPrimes (L : Subgroup G) (T : Set P) : Prop where
  stable : Stable L T
  smooth : ∃ U : OpenNormalSubgroup G, Stable U.toSubgroup T
  finite : ∀ᶠ w in almost G P, w ∉ T

omit [TopologicalSpace G] [HasInertia G P] in
theorem Stable.iff {L : Subgroup G} (h : Stable L T) {g : G} (hg : g ∈ L) (w : P) : g • w ∈ T ↔ w ∈ T :=
  ⟨fun e => by simpa using h g⁻¹ (inv_mem hg) _ e, h g hg w⟩

omit [HasInertia G P] in
theorem IsFam.indicator {a : P → Fn G M k} (h : IsFam ρ H a) (hT : IsPrimes (K ⊓ H) T) :
    IsFam ρ H (T.indicator a) := by
  classical
  obtain ⟨U, hU⟩ := h.smooth; obtain ⟨V, hV⟩ := hT.smooth
  refine ⟨⟨U ⊓ V, fun w => ⟨?_, fun g hg => ?_⟩⟩, fun g hg w x => ?_, fun e => by simp [h.nil e]⟩
  · rw [Set.indicator_apply]; split_ifs; exacts [(hU w).1.anti inf_le_left, .zero]
  · simp only [Set.indicator_apply, hV.iff hg.2, (hU w).2 g hg.1]
  · simp only [Set.indicator_apply, hT.stable.iff (g := g) ⟨g.2, hg⟩]; split_ifs <;> simp [h.equiv g hg]

variable (ρ Z) in
def selmerLocalization (hT : IsPrimes (K ⊓ H) T) (lS : S ⊆ S') : (sel ρ H S Z).Hom (semi ρ H S' T) where
  f _ := { toFun := fun c => ⟨T.indicator c.1.2.1, c.2.fam.indicator hT, hT.finite.mono fun w e => by simp [e],
             fun w e => by simp [e], fun w e => by
               classical rw [Set.indicator_apply]; split_ifs; exacts [c.2.unram w fun s => e (lS s), .zero]⟩
           map_add' := fun _ _ => Subtype.ext (funext fun w => by by_cases e : w ∈ T <;> simp [e])
           map_smul' := fun _ _ => Subtype.ext (funext fun w => by by_cases e : w ∈ T <;> simp [e]) }
  comm _ c := Subtype.ext (funext fun w => by by_cases e : w ∈ T <;> simp [e])
@[simp] theorem selmerLocalization_val (hT : IsPrimes (K ⊓ H) T) (lS : S ⊆ S') (n c) :
    ((selmerLocalization ρ Z hT lS).f n c).1 = T.indicator c.1.2.1 := rfl

def IsBotOrInertia (S : Set P) (w : P) (N : Subgroup G) : Prop := N = ⊥ ∨ w ∉ S ∧ N = inertia w

theorem IsFam.at {a : P → Fn G M k} (h : IsFam ρ H a) (u : ∀ w ∉ S, Through (K ⊓ H ⊓ inertia w) (a w)) {w : P}
    (o : IsBotOrInertia S w N) : IsCochain ρ (H ⊓ decomp w) N (a w) := by
  refine h.eval w (fun _ e => ⟨e.2.1, mem_decomp.1 e.2.2⟩) ?_
  rcases o with rfl | ⟨s, rfl⟩
  · exact .of_le_bot _ inf_le_right
  · exact (u w s).anti fun _ e => ⟨⟨e.1.1, e.1.2.1⟩, e.2⟩

variable (ρ H S Z) in
def selmerAtPlace (w : P) (N : Subgroup G) (o : IsBotOrInertia S w N) : (sel ρ H S Z).Hom (cx ρ (H ⊓ decomp w) N) :=
  ⟨fun _ => ⟨⟨fun c => ⟨c.1.2.1 w, c.2.fam.at c.2.unram o⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
@[simp] theorem selmerAtPlace_val (w o n c) : ((selmerAtPlace ρ H S Z w N o).f n c).1 = c.1.2.1 w := rfl

variable (ρ H S T) in
def semiAt (w : P) (N : Subgroup G) (o : IsBotOrInertia S w N) : (semi ρ H S T).Hom (cx ρ (H ⊓ decomp w) N) :=
  ⟨fun _ => ⟨⟨fun a => ⟨a.1 w, a.2.fam.at a.2.unram o⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
@[simp] theorem semiAt_val (w o n a) : ((semiAt ρ H S T w N o).f n a).1 = a.1 w := rfl

variable (ρ) in
def selmerInflation (l : ∀ w ∉ S, K ⊓ H ⊓ inertia w ≤ N) : (cx ρ H N).Hom (sel ρ H S ∅) where
  f _ := { toFun := fun f => ⟨(f.1, fun _ => f.1, 0), IsCochain.anti f.2 le_rfl bot_le, .const f.2, .zero, by simp,
             by simp, fun w e => f.2.through.anti (le_inf inf_le_left (l w e))⟩
           map_add' := by intros; ext <;> simp
           map_smul' := by intros; ext <;> simp }
  comm _ f := by ext <;> simp
@[simp] theorem selmerInflation_val (l : ∀ w ∉ S, K ⊓ H ⊓ inertia w ≤ N) (n f) :
    ((selmerInflation ρ l).f n f).1 = (f.1, fun _ => f.1, 0) := rfl

variable (ρ H S Z) in
structure IsLoc (w : P) (a : Fn G M (n + 1)) (u : Fn G M n) : Prop where
  fam : IsCochain ρ (H ⊓ decomp w) ⊥ a
  hom : IsCochain ρ (H ⊓ decomp w) ⊥ u
  strict : w ∈ Z → a = 0
  unram : w ∉ S → Through (K ⊓ H ⊓ inertia w) a

theorem IsSel.loc {f : Fn G M (n + 1)} {a u} (h : IsSel ρ H S Z f a u) (w : P) : IsLoc ρ H S Z w (a w) (u w) :=
  ⟨h.fam.at h.unram (.inl rfl), h.hom.at (S := .univ) (by simp) (.inl rfl), h.strict w, h.unram w⟩

structure Usual (L : Subgroup G) (S Z : Set P) : Prop where
  isOpen : ∃ U : OpenNormalSubgroup G, U.toSubgroup ≤ L
  stableS : Stable L S
  stableZ : Stable L Z
  finiteZ : ∀ᶠ w in almost G P, w ∉ Z

end ArtinSoluble.DiscreteCohomology
