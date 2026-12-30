import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.Koszul
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Locality.SchwartzFunctions
import Gln.ArtinConjecture.AllFields.Chains.AcyclicCarriers
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Filter Topology
namespace ArtinAllFields.EF.Op.StandardFlagCohomology
open Ch ArtinAllFields.Cx Lc
open Kron (IsTest IsDist kuhn map_kuhn)
open Bd.Loc (SchwartzSubmodule)
open ArtinSoluble.Z.K (prism map_prism map_cob cob_mem prism_mem cob_map)
variable {R G V X M N ι : Type} [CommRing R] [Group G] [MulAction G V] [MulAction G X] [TopologicalSpace X] [T2Space X] [ContinuousConstSMul G X]
  [AddCommGroup M] [AddCommGroup N] {m : ℕ}

def torus (z : Finset (Fin m) → V) : List G → (List V → M) → M
  | [], c => kuhn c z
  | τ :: T, c => torus z T (prism id (τ • ·) c)

theorem map_torus {F : Type} [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (z : Finset (Fin m) → V) (T : List G) (c : List V → M) :
    f (torus z T c) = torus z T fun s => f (c s) := by
  induction T generalizing c <;> simp only [torus, map_kuhn, map_prism, *]

variable (G V X) in
structure Supp where
  Z : List V → Set X
  free : ∀ (γ : G) (v : V), γ • v = v → γ = 1
  mono : ∀ ⦃s t⦄, s ⊆ t → Z s ⊆ Z t
  inv : ∀ (γ : G) (s : List V) y, γ • y ∈ Z (s.map (γ • ·)) ↔ y ∈ Z s
  closed : ∀ s, IsClosed (Z s)

def Spans (P : List V → Prop) (m : ℕ) (𝒵 : Set (Finset (Fin m) → V)) : Prop := ∀ (M : Type) [AddCommGroup M] (c : List V → M), (∀ s, ¬ P s → c s = 0) →
  (∀ s, cob c s = 0) → (∀ s, s.length ≠ m + 1 → c s = 0) → (∀ z ∈ 𝒵, kuhn c z = 0) → ∃ h, h [] = 0 ∧ (∀ s, ¬ P s → h s = 0) ∧ ∀ s, cob h s = c s

variable [Module R M]

theorem comp_smul_mem_schwartz (γ : G) {f : X → R} (h : f ∈ SchwartzSubmodule R X) : (fun y => f (γ • y)) ∈ SchwartzSubmodule R X := IsSch.precomp h (Homeomorph.smul γ).isClosedEmbedding

variable (R X) in
def rep : Representation R G (SchwartzSubmodule R X) where
  toFun γ := ⟨⟨fun f => ⟨_, comp_smul_mem_schwartz γ⁻¹ f.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_smul]

@[simp] theorem rep_apply (γ : G) (f y) : (rep R X γ f).1 y = f.1 (γ⁻¹ • y) := rfl

def mul (φ : LocallyConstant X R) : Module.End R (SchwartzSubmodule R X) := (LinearMap.mulLeft R ⇑φ).restrict fun _ h => IsSch.smul h φ.2

@[simp] theorem mul_apply (φ : LocallyConstant X R) (f y) : (mul φ f).1 y = φ y * f.1 y := rfl

variable (R) in
def one (U : Set X) : SchwartzSubmodule R X := if h : IsTest .univ U then ⟨_, Bd.Loc.ind_mem h⟩ else 0

theorem one_val {O U : Set X} (h : IsTest O U) : (one R U).1 = fun y => if y ∈ U then 1 else 0 := by rw [one, dif_pos h.univ]; rfl

theorem one_dist : IsDist (X := X) .univ (one R) := fun U W u w d => by
  ext y
  have : y ∈ U → y ∉ W := fun h => Set.disjoint_left.1 d h
  by_cases h : y ∈ U <;> simp [one_val u, one_val w, one_val (u.union w), h, this]

theorem mem_of_levels {Q : Submodule R (SchwartzSubmodule R X)} {f : SchwartzSubmodule R X} (h : ∀ r ≠ 0, IsTest .univ (f.1 ⁻¹' {r}) → one R (f.1 ⁻¹' {r}) ∈ Q) : f ∈ Q := by
  have s : IsSch .univ f.1 := f.2
  convert Q.sum_mem (t := s.finite.toFinset) (f := fun r => r • one R (f.1 ⁻¹' {r})) fun r _ => ?_
  · ext y
    have (r : R) : r * (one R (f.1 ⁻¹' {r})).1 y = if f.1 y = r then r else 0 := by
      by_cases z : r = 0
      · simp [z]
      · simp [one_val (s.fibre z)]
    simp [this]
  · by_cases z : r = 0
    · simp [z]
    · exact Q.smul_mem _ (h r z (s.fibre z))

def event [Module R N] (𝓕 : Filter ι) (F : ι → M →ₗ[R] N) (Q : Submodule R N) : Submodule R M where
  carrier := {x | ∀ᶠ i in 𝓕, F i x ∈ Q}
  zero_mem' := by simp
  add_mem' a b := (Eventually.and a b).mono fun _ h => by simpa using add_mem h.1 h.2
  smul_mem' r _ a := Eventually.mono a fun _ h => by simpa using Q.smul_mem r h

theorem mem_event [Module R N] {𝓕 : Filter ι} {F : ι → M →ₗ[R] N} {Q x} : x ∈ event 𝓕 F Q ↔ ∀ᶠ i in 𝓕, F i x ∈ Q := Iff.rfl

namespace Supp
variable (Z : Supp G V X)

def site (χ : G →* R) : Kron.Site V X R := ⟨fun _ => True, .univ, Z.Z, Set.range fun γ : G => ((γ • ·), (γ • ·), χ γ)⟩

def Fix (σ : G) : Prop := ∀ s r : List V, (∀ i ∈ r, ∃ x ∈ s, i = x ∨ i = σ • x) → Z.Z r ⊆ Z.Z s

structure Series (p : ℕ) [Fact p.Prime] (S : List G) : Prop where
  central : Central S
  fix : ∀ σ ∈ gp S, Z.Fix σ
  smooth : ∀ σ ∈ S, ∀ U : Set X, IsTest .univ U → ∀ᶠ n in atTop, ∀ y, σ ^ (Nat.factorial n) • y ∈ U ↔ y ∈ U
  coord : ∀ ⦃τ T⦄, τ :: T <:+ S → ∃ ψ : X → ℚ_[p], Continuous ψ ∧ (∀ t ∈ T, ∀ y, ψ (t • y) = ψ y) ∧ ∀ y, ψ (τ • y) = ψ y + 1
  contract : ∃ 𝓕 : Filter G, 𝓕.NeBot ∧ ∀ σ ∈ S, ∀ δ, ∀ᶠ γ in 𝓕, γ * (δ * σ * δ⁻¹) * γ⁻¹ ∈ gp S

structure Cubes (S : List G) (z : ι → Finset (Fin m) → V) (W : ι → Set X) : Prop where
  comm : ∀ σ ∈ S, ∀ τ ∈ S, σ * τ = τ * σ
  isOpen : ∀ i, IsOpen (W i)
  act : ∀ σ ∈ S, ∀ i, ∀ y ∈ W i, σ • y ∈ W i
  cycle : ∀ i (M : Type) [AddCommGroup M] (c : List V → M), (∀ s, Disjoint (W i) (Z.Z s) → c s = 0) → kuhn (cob c) (z i) = 0
  spans : ∀ y, Spans (y ∈ Z.Z ·) m (z '' {i | y ∈ W i})

variable (R)

def sys : Sys R G V (X → R) := ⟨(· • ·), fun γ f y => f (γ⁻¹ • y), fun _ => SchwartzSubmodule R X, fun s => vanish R R (Z.Z s)⟩

theorem valid : (Z.sys R).Valid := ⟨one_smul G, mul_smul, Z.free, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, by simp [sys], by simp [sys, mul_smul],
  fun _ _ _ _ => le_rfl, fun _ _ _ h _ k y m => k y (Z.mono h m), fun γ _ _ => comp_smul_mem_schwartz γ⁻¹, fun γ s _ h y m => h _ ((Z.inv γ s _).1 (by simpa))⟩

def ClosedSupportChains : Type := ((Z.sys R).res fun _ : Unit => 1).Ch

instance : AddCommGroup (Z.ClosedSupportChains R) := inferInstanceAs (AddCommGroup (Sys.Ch _))
instance : Module R (Z.ClosedSupportChains R) := inferInstanceAs (Module R (Sys.Ch _))

variable {R}

def gen (s : List V) : SchwartzSubmodule R X →ₗ[R] Z.ClosedSupportChains R := (((Z.sys R).res fun _ : Unit => 1).isCo_of.lin s).lm

variable {s : List V} {f g : SchwartzSubmodule R X}

@[simp] theorem gen_nil : Z.gen [] f = 0 := Sys.of_nil
theorem gen_null (h : ∀ y ∈ Z.Z s, f.1 y = 0) : Z.gen s f = 0 := Sys.of_null h

@[elab_as_elim] theorem ind {P : Z.ClosedSupportChains R → Prop} (gen : ∀ s f, P (Z.gen s f)) (add : ∀ x y, P x → P y → P (x + y)) (x) : P x :=
  Sys.Ch.ind (P := P) (fun s a h => gen s ⟨a, h⟩) add x

theorem ext (F F' : Z.ClosedSupportChains R →ₗ[R] M) (h : ∀ s f, F (Z.gen s f) = F' (Z.gen s f)) (x) : F x = F' x := by
  induction x using Z.ind <;> simp [*]

theorem desc (η : List V → SchwartzSubmodule R X →ₗ[R] M) (nil : ∀ f, η [] f = 0) (null : ∀ s (f : SchwartzSubmodule R X), (∀ y ∈ Z.Z s, f.1 y = 0) → η s f = 0) :
    ∃ F : Z.ClosedSupportChains R →ₗ[R] M, ∀ s f, F (Z.gen s f) = η s f := by
  obtain ⟨r, h⟩ : ∃ r : (X → R) → SchwartzSubmodule R X, ∀ f : SchwartzSubmodule R X, r f = f := Subtype.val_injective.hasLeftInverse
  have k (a) (m : a ∈ SchwartzSubmodule R X) := h ⟨a, m⟩
  have : ((Z.sys R).res fun _ : Unit => 1).IsCo fun s a => η s (r a) :=
    ⟨fun _ => nil _, fun s => .of_comb fun t a x b y => by rw [k a x, k b y, k _ (add_mem ((SchwartzSubmodule R X).smul_mem t x) y), ← map_smul, ← map_add]; rfl,
      fun s a x n => by rw [k a x]; exact null _ _ n, fun _ s a _ => by simp [sys, Sys.res]⟩
  exact ⟨Sys.desc _ _, fun s f => (this.desc_of f.2).trans (by rw [h])⟩

variable (R)

theorem exists_D : ∃ F : Module.End R (Z.ClosedSupportChains R), ∀ s f, F (Z.gen s f) = cob (Z.gen · f) s := by
  have e (s) (f : SchwartzSubmodule R X) : cob Z.gen s f = cob (Z.gen · f) s := map_cob (LinearMap.applyₗ (R := R) f) _ _
  simpa only [e] using Z.desc (R := R) (cob Z.gen) (by simp) fun s f h => (e s f).trans
    (cob_mem (S := (⊥ : AddSubgroup _)) fun t k _ => Z.gen_null fun y m => h y (Z.mono k m))

theorem exists_ρ : ∃ F : Representation R G (Z.ClosedSupportChains R), ∀ γ s f, F γ (Z.gen s f) = Z.gen (s.map (γ • ·)) (rep R X γ f) := by
  choose F h using fun γ : G => Z.desc (fun s => Z.gen (s.map (γ • ·)) ∘ₗ rep R X γ) (by simp) fun s f h => Z.gen_null ((Z.valid R).null_act γ s _ h)
  exact ⟨⟨⟨F, LinearMap.ext (Z.ext _ _ fun _ _ => by simp [h])⟩, fun _ _ => LinearMap.ext (Z.ext _ _ fun _ _ => by simp [h, Function.comp_def, mul_smul])⟩, h⟩

theorem exists_cut (Q : List V → Prop) : ∃ F : Module.End R (Z.ClosedSupportChains R), ∀ s f, F (Z.gen s f) = if Q s then Z.gen s f else 0 :=
  (Z.desc (R := R) (fun s => if Q s then Z.gen s else 0) (by split_ifs <;> simp) fun s f h => by split_ifs <;> simp [Z.gen_null h]).imp
    fun F h s f => by rw [h]; split_ifs <;> rfl

def D := (Z.exists_D R).choose
def ρ := (Z.exists_ρ R).choose
def cut (Q : List V → Prop) := (Z.exists_cut R Q).choose
def P (n : ℤ) := Z.cut R fun s => s.length = n + 1

variable {R}

@[simp] theorem D_gen : Z.D R (Z.gen s f) = cob (Z.gen · f) s := (Z.exists_D R).choose_spec ..
@[simp] theorem ρ_gen {γ} : Z.ρ R γ (Z.gen s f) = Z.gen (s.map (γ • ·)) (rep R X γ f) := (Z.exists_ρ R).choose_spec ..
@[simp] theorem cut_gen {Q} : Z.cut R Q (Z.gen s f) = if Q s then Z.gen s f else 0 := (Z.exists_cut R Q).choose_spec ..

theorem exists_μ (φ : LocallyConstant X R) : ∃ F : Module.End R (Z.ClosedSupportChains R), ∀ s f, F (Z.gen s f) = Z.gen s (mul φ f) :=
  Z.desc (fun s => Z.gen s ∘ₗ mul φ) (by simp) fun s f h => Z.gen_null fun y m => by simp [h y m]

def μ (φ : LocallyConstant X R) := (Z.exists_μ φ).choose

@[simp] theorem μ_gen {φ} : Z.μ φ (Z.gen s f) = Z.gen s (mul φ f) := (Z.exists_μ φ).choose_spec ..

theorem D_μ (φ) : ∀ x, Z.D R (Z.μ φ x) = Z.μ φ (Z.D R x) := Z.ext (Z.D R * Z.μ φ) (Z.μ φ * Z.D R) fun _ _ => by simp [map_cob]
theorem D_ρ (γ) : ∀ x, Z.D R (Z.ρ R γ x) = Z.ρ R γ (Z.D R x) := Z.ext (Z.D R * Z.ρ R γ) (Z.ρ R γ * Z.D R) fun _ _ => by simp [map_cob, cob_map]
theorem D_D : ∀ x, Z.D R (Z.D R x) = 0 := Z.ext (Z.D R * Z.D R) 0 fun _ _ => by simp [map_cob]

theorem ρ_cut {γ : G} {Q : List V → Prop} (h : ∀ s : List V, Q (s.map (γ • ·)) ↔ Q s) : ∀ x, Z.ρ R γ (Z.cut R Q x) = Z.cut R Q (Z.ρ R γ x) :=
  Z.ext (Z.ρ R γ * Z.cut R Q) (Z.cut R Q * Z.ρ R γ) fun s _ => by by_cases k : Q s <;> simp [h, k]

theorem ρ_P (n γ) : ∀ x, Z.ρ R γ (Z.P R n x) = Z.P R n (Z.ρ R γ x) := Z.ρ_cut (by simp)

theorem D_P (n) : ∀ x, Z.D R (Z.P R (n + 1) x) = Z.P R n (Z.D R x) := Z.ext (Z.D R * Z.P R _) (Z.P R _ * Z.D R) fun s _ => by
  simp only [Module.End.mul_apply, P, cut_gen, D_gen, map_cob]
  split_ifs with h
  · exact Z.D_gen.trans (ArtinSoluble.Z.K.cob_congr fun t _ _ => (if_pos (by omega)).symm)
  · rw [map_zero, eq_comm]; exact cob_mem (S := (⊥ : AddSubgroup _)) fun t _ _ => if_neg (by omega)

variable {Z} (R) in
theorem Fix.exists_prism_homotopy {σ : G} (h : Z.Fix σ) : ∃ F : Module.End R (Z.ClosedSupportChains R), (∀ s f, F (Z.gen s f) = prism id (σ • ·) (Z.gen · f) s) ∧
    ∀ s f, (1 + Z.D R * F + F * Z.D R) (Z.gen s f) = Z.gen (s.map (σ • ·)) f := by
  have e (s) (f : SchwartzSubmodule R X) : prism id (σ • ·) Z.gen s f = prism id (σ • ·) (Z.gen · f) s := map_prism (LinearMap.applyₗ (R := R) f) _ _ _ _
  refine (Z.desc (R := R) (prism id (σ • ·) Z.gen) (by simp [prism]) fun s f z => (e s f).trans
    (prism_mem (S := (⊥ : AddSubgroup _)) fun t k _ => Z.gen_null fun y m => z y (h s t k m))).imp fun F k => ?_
  simp only [e] at k
  exact ⟨k, fun s f => by simp [k, map_cob, map_prism, ArtinSoluble.Z.K.cob_prism]⟩

theorem exists_sum (x : Z.ClosedSupportChains R) : ∃ l : List (List V × SchwartzSubmodule R X), x = (l.map fun a => Z.gen a.1 a.2).sum := by
  induction x using Z.ind with
  | gen s f => exact ⟨[(s, f)], by simp⟩
  | add _ _ a b => obtain ⟨a, rfl⟩ := a; obtain ⟨b, rfl⟩ := b; exact ⟨a ++ b, by simp⟩

theorem exists_finset (x : Z.ClosedSupportChains R) : ∃ l : Finset (List V × SchwartzSubmodule R X), ∀ F F' : Module.End R (Z.ClosedSupportChains R),
    (∀ s f, (s, f) ∈ l → F (Z.gen s f) = F' (Z.gen s f)) → F x = F' x := by
  obtain ⟨l, rfl⟩ := Z.exists_sum x
  refine ⟨l.toFinset, fun F F' h => ?_⟩
  simp only [map_list_sum, List.map_map]
  exact congrArg _ (List.map_congr_left fun a m => h _ _ (by simpa))

theorem of_points [LocallyCompactSpace X] [TotallyDisconnectedSpace X] (q : Z.ClosedSupportChains R →ₗ[R] M) (cl : ∀ x, q (Z.D R x) = 0)
    (sp : ∀ y, ∃ 𝒵, Spans (y ∈ Z.Z ·) m 𝒵 ∧ ∀ z ∈ 𝒵, ∀ᶠ U in Kron.smallTestSets y, q (kuhn (Z.gen · (one R U)) z) = 0) {x} (dx : Z.D R x = 0) : q (Z.P R m x) = 0 := by
  let φ (U : Set X) : LocallyConstant X R := ⟨(one R U).1, IsSch.smooth (one R U).2⟩
  obtain ⟨l, hl⟩ := Z.exists_finset x
  have t : IsTest .univ (⋃ a ∈ l, a.2.1 ⁻¹' {0}ᶜ) := .biUnion fun a _ => IsSch.isTest a.2.2 (by simp)
  have d : IsDist .univ fun U => Z.μ (φ U) x := fun U W u w d => Z.ext _ (Z.μ (φ U) + Z.μ (φ W)) (fun s f => by
    simp only [LinearMap.add_apply, μ_gen, ← map_add]; congr 1; ext; simp [φ, one_dist U W u w d, add_mul]) x
  refine Eq.trans (congrArg (q ∘ₗ Z.P R m) (hl 1 _ fun s f h => ?_)) ((d.map (q ∘ₗ Z.P R m).toAddMonoidHom).eq_of_local .zero t fun y _ => ?_)
  · rw [μ_gen]; refine congrArg (Z.gen s) (Subtype.ext (funext fun y => ?_))
    by_cases z : f.1 y = 0
    · simp [z]
    change _ = (one R _).1 y * _
    rw [one_val t]; dsimp only; rw [if_pos (Set.mem_iUnion₂.2 ⟨_, h, z⟩), one_mul]; rfl
  let gm : (Set X → M) →ₗ[R] Germ (Kron.smallTestSets y) M := ⟨⟨Germ.ofFun, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have g0 {a} : gm a = 0 ↔ ∀ᶠ U in Kron.smallTestSets y, a U = 0 := Germ.coe_eq
  obtain ⟨𝒵, sp, cu⟩ := sp y
  obtain ⟨h, nil, rel, e⟩ := sp _ (fun s => gm fun U => q (Z.P R m (Z.gen s (one R U))))
    (fun s h => g0.2 ((Kron.eventually_isTest ((Z.closed s).compl_mem_nhds h)).mono fun U u => by
      rw [Z.gen_null fun y m => by rw [one_val u]; exact if_neg fun k => u.3 k m]; simp))
    (fun s => by
      rw [← map_cob gm]; refine g0.2 (.of_forall fun U => ?_)
      rw [ArtinSoluble.Z.K.cob_apply, ← map_cob q, ← map_cob (Z.P R m), ← D_gen, ← D_P, cl])
    (fun s l => g0.2 (.of_forall fun U => by rw [P, cut_gen, if_neg (by omega), map_zero])) fun z k => by
      rw [← map_kuhn _ _ gm]; refine g0.2 ((cu z k).mono fun U e => ?_)
      rw [← e, Kron.kuhn_apply, map_kuhn _ _ q]; exact Kron.kuhn_congr fun s l _ => by simp [P, l]
  obtain ⟨H, hH⟩ := Z.desc (fun s => (LinearMap.proj y ∘ₗ (SchwartzSubmodule R X).subtype).smulRight (h s)) (by simp [nil]) fun s f z => by
    by_cases k : y ∈ Z.Z s
    · simp [z y k]
    · simp [rel s k]
  refine g0.1 ((Z.ext (gm ∘ₗ .pi fun U => q ∘ₗ Z.P R m ∘ₗ Z.μ (φ U)) (H ∘ₗ Z.D R) (fun s f => ?_) x).trans (by simp [dx]))
  simp only [LinearMap.comp_apply, D_gen, map_cob, hH, LinearMap.smulRight_apply, ArtinSoluble.Z.K.cob_smul, e]
  refine Germ.coe_eq.2 ((Kron.eventually_isTest ((IsSch.smooth f.2).eventually_eq y)).mono fun U u => ?_)
  have : mul (φ U) f = f.1 y • one R U := by
    ext y'; by_cases k : y' ∈ U <;> simp [φ, one_val u, k]; exact u.3 k
  simp [this]

end ArtinAllFields.EF.Op.StandardFlagCohomology.Supp
