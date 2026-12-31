import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.BoundedChains
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockDescent.FiveLemma
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KoszulConeDescent
open CategoryTheory ArtinAllFields.CyclicPatchedModules

variable {A : Type} [CommRing A]

theorem lin_mem {P Q : Type} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] (g : P →ₗ[A] Q) {𝔟 : Ideal A} {x : P}
    (h : x ∈ 𝔟 • (⊤ : Submodule A P)) : g x ∈ 𝔟 • (⊤ : Submodule A Q) := by
  have := Submodule.mem_map_of_mem (f := g) h
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono le_rfl le_top this

theorem dd (M : Cx A) (a b c : ℤ) (x : M.X a) : dif M b c (dif M a b x) = 0 := ArtinAllFields.EF.Op.BlockPoles.d_d_apply_eq_zero₂ M a b c x

theorem d_mem (M : Cx A) {𝔟 : Ideal A} {a b : ℤ} {x : M.X a} (h : x ∈ 𝔟 • (⊤ : Submodule A (M.X a))) :
    dif M a b x ∈ 𝔟 • (⊤ : Submodule A (M.X b)) := lin_mem _ h

theorem dif_mem_boundaries (M : Cx A) (𝔟 : Ideal A) {k i : ℤ} (h : k + 1 = i) (w : M.X k) : dif M k i w ∈ boundary₂ M 𝔟 i := by
  apply Submodule.mem_sup_left
  have e : k = i - 1 := by omega
  refine ⟨(M.XIsoOfEq e).hom w, ?_⟩
  exact congr(($(HomologicalComplex.XIsoOfEq_hom_comp_d M e i)).hom w)

theorem mem_boundaries_of_mem_ideal_smul_top (M : Cx A) {𝔟 : Ideal A} {i : ℤ} {x : M.X i} (h : x ∈ 𝔟 • (⊤ : Submodule A (M.X i))) : x ∈ boundary₂ M 𝔟 i :=
  Submodule.mem_sup_right h

theorem mem_boundaries_iff_exists_sub_differential (M : Cx A) (𝔟 : Ideal A) {k i : ℤ} (h : k + 1 = i) (x : M.X i) :
    x ∈ boundary₂ M 𝔟 i ↔ ∃ w : M.X k, x - dif M k i w ∈ 𝔟 • (⊤ : Submodule A (M.X i)) := by
  constructor
  · intro hx
    obtain ⟨y, ⟨u, rfl⟩, β, hβ, rfl⟩ := Submodule.mem_sup.1 hx
    have e : i - 1 = k := by omega
    refine ⟨(M.XIsoOfEq e).hom u, ?_⟩
    have := congr(($(HomologicalComplex.XIsoOfEq_hom_comp_d M e i)).hom u)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    simpa [dif, this] using hβ
  · rintro ⟨w, hw⟩
    have := Submodule.add_mem _ (dif_mem_boundaries M 𝔟 h w) (mem_boundaries_of_mem_ideal_smul_top M hw)
    simpa using this

theorem mem_cyc_iff (M : Cx A) (𝔟 : Ideal A) (i : ℤ) (x : M.X i) :
    x ∈ cyc M 𝔟 i ↔ dif M i (i + 1) x ∈ 𝔟 • (⊤ : Submodule A (M.X (i + 1))) := Iff.rfl

theorem boundaries_le_cycles (M : Cx A) (𝔟 : Ideal A) (i : ℤ) : boundary₂ M 𝔟 i ≤ cyc M 𝔟 i := by
  intro x hx
  obtain ⟨w, hw⟩ := (mem_boundaries_iff_exists_sub_differential M 𝔟 (sub_add_cancel i 1) x).1 hx
  rw [mem_cyc_iff]
  have := d_mem M (b := i + 1) hw
  rwa [map_sub, dd, sub_zero] at this

def cy (M : Cx A) (𝔟 : Ideal A) (n : ℤ) : AddSubgroup (M.X n) := (cyc M 𝔟 n).toAddSubgroup
def bd (M : Cx A) (𝔟 : Ideal A) (n : ℤ) : AddSubgroup (cy M 𝔟 n) := (boundary₂ M 𝔟 n).toAddSubgroup.comap (cy M 𝔟 n).subtype
abbrev H (M : Cx A) (𝔟 : Ideal A) (n : ℤ) : Type := cy M 𝔟 n ⧸ bd M 𝔟 n

def cls {M : Cx A} {𝔟 : Ideal A} {n : ℤ} (x : M.X n) (h : x ∈ cyc M 𝔟 n) : H M 𝔟 n := QuotientAddGroup.mk ⟨x, h⟩

theorem cls_eq_zero {M : Cx A} {𝔟 : Ideal A} {n : ℤ} {x : M.X n} (h : x ∈ cyc M 𝔟 n) : cls x h = 0 ↔ x ∈ boundary₂ M 𝔟 n :=
  QuotientAddGroup.eq_zero_iff _

theorem cls_add {M : Cx A} {𝔟 : Ideal A} {n : ℤ} {x y : M.X n} (h : x ∈ cyc M 𝔟 n) (k : y ∈ cyc M 𝔟 n) :
    cls (x + y) (Submodule.add_mem _ h k) = cls x h + cls y k := rfl
theorem cls_sub {M : Cx A} {𝔟 : Ideal A} {n : ℤ} {x y : M.X n} (h : x ∈ cyc M 𝔟 n) (k : y ∈ cyc M 𝔟 n) :
    cls (x - y) (Submodule.sub_mem _ h k) = cls x h - cls y k := rfl

theorem cls_eq {M : Cx A} {𝔟 : Ideal A} {n : ℤ} {x y : M.X n} (h : x ∈ cyc M 𝔟 n) (k : y ∈ cyc M 𝔟 n) :
    cls x h = cls y k ↔ x - y ∈ boundary₂ M 𝔟 n := by
  rw [← sub_eq_zero, ← cls_sub, cls_eq_zero]

theorem cls_surj {M : Cx A} {𝔟 : Ideal A} {n : ℤ} (c : H M 𝔟 n) : ∃ x h, cls (M := M) (𝔟 := 𝔟) (n := n) x h = c := by
  obtain ⟨⟨x, h⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact ⟨x, h, rfl⟩

structure AdditiveChainMapModIdeal (M M' : Cx A) (𝔟 𝔟' : Ideal A) where
  f : ∀ n, M.X n →+ M'.X n
  d : ∀ n m x, f m (dif M n m x) = dif M' n m (f n x)
  sm : ∀ n x, x ∈ 𝔟 • (⊤ : Submodule A (M.X n)) → f n x ∈ 𝔟' • (⊤ : Submodule A (M'.X n))

namespace AdditiveChainMapModIdeal
variable {M M' M'' : Cx A} {𝔟 𝔟' 𝔟'' : Ideal A}

theorem cyc (φ : AdditiveChainMapModIdeal M M' 𝔟 𝔟') {n : ℤ} {x : M.X n} (h : x ∈ ArtinAllFields.CyclicPatchedModules.cyc M 𝔟 n) : φ.f n x ∈ ArtinAllFields.CyclicPatchedModules.cyc M' 𝔟' n := by
  rw [mem_cyc_iff, ← φ.d]; exact φ.sm _ _ h

theorem boundary₂ (φ : AdditiveChainMapModIdeal M M' 𝔟 𝔟') {n : ℤ} {x : M.X n} (h : x ∈ ArtinAllFields.CyclicPatchedModules.boundary₂ M 𝔟 n) : φ.f n x ∈ ArtinAllFields.CyclicPatchedModules.boundary₂ M' 𝔟' n := by
  obtain ⟨w, hw⟩ := (mem_boundaries_iff_exists_sub_differential M 𝔟 (sub_add_cancel n 1) x).1 h
  refine (mem_boundaries_iff_exists_sub_differential M' 𝔟' (sub_add_cancel n 1) _).2 ⟨φ.f _ w, ?_⟩
  rw [← φ.d, ← map_sub]; exact φ.sm _ _ hw

def H (φ : AdditiveChainMapModIdeal M M' 𝔟 𝔟') (n : ℤ) : ArtinAllFieldsProofs.KoszulConeDescent.H M 𝔟 n →+ ArtinAllFieldsProofs.KoszulConeDescent.H M' 𝔟' n :=
  QuotientAddGroup.map _ _ (((φ.f n).comp (cy M 𝔟 n).subtype).codRestrict (cy M' 𝔟' n) fun x => φ.cyc x.2)
    fun _ hx => φ.boundary₂ hx

theorem H_cls (φ : AdditiveChainMapModIdeal M M' 𝔟 𝔟') {n : ℤ} {x : M.X n} (h : x ∈ ArtinAllFields.CyclicPatchedModules.cyc M 𝔟 n) : φ.H n (cls x h) = cls (φ.f n x) (φ.cyc h) := rfl

def ofHom (f : M ⟶ M') (𝔟 : Ideal A) : AdditiveChainMapModIdeal M M' 𝔟 𝔟 :=
  ⟨fun n => (f.f n).hom.toAddMonoidHom, fun n m x => (ArtinAllFields.EF.Op.BlockPoles.comm_apply f n m x).symm, fun _ _ h => lin_mem _ h⟩

@[simp] theorem ofHom_f (f : M ⟶ M') (𝔟 : Ideal A) (n : ℤ) (x : M.X n) : (ofHom f 𝔟).f n x = (f.f n).hom x := rfl

end AdditiveChainMapModIdeal

section Ses
variable {M₁ M₂ M₃ : Cx A} {𝔟₁ 𝔟₂ 𝔟₃ : Ideal A}

structure IsShortExactModIdeal (f : AdditiveChainMapModIdeal M₁ M₂ 𝔟₁ 𝔟₂) (g : AdditiveChainMapModIdeal M₂ M₃ 𝔟₂ 𝔟₃) : Prop where
  gf : ∀ n x, g.f n (f.f n x) ∈ 𝔟₃ • (⊤ : Submodule A (M₃.X n))
  surj : ∀ n z, ∃ y, g.f n y - z ∈ 𝔟₃ • (⊤ : Submodule A (M₃.X n))
  exact : ∀ n y, g.f n y ∈ 𝔟₃ • (⊤ : Submodule A (M₃.X n)) → ∃ x, y - f.f n x ∈ 𝔟₂ • (⊤ : Submodule A (M₂.X n))
  inj : ∀ n x, f.f n x ∈ 𝔟₂ • (⊤ : Submodule A (M₂.X n)) → x ∈ 𝔟₁ • (⊤ : Submodule A (M₁.X n))

variable {f : AdditiveChainMapModIdeal M₁ M₂ 𝔟₁ 𝔟₂} {g : AdditiveChainMapModIdeal M₂ M₃ 𝔟₂ 𝔟₃}

def Rel (f : AdditiveChainMapModIdeal M₁ M₂ 𝔟₁ 𝔟₂) (g : AdditiveChainMapModIdeal M₂ M₃ 𝔟₂ 𝔟₃) (n : ℤ) (z : M₃.X n) (x : M₁.X (n + 1)) : Prop :=
  ∃ y : M₂.X n, g.f n y - z ∈ 𝔟₃ • (⊤ : Submodule A (M₃.X n)) ∧ dif M₂ n (n + 1) y - f.f (n + 1) x ∈ 𝔟₂ • (⊤ : Submodule A (M₂.X (n + 1)))

theorem rel_cyc (hs : IsShortExactModIdeal f g) {n : ℤ} {z : M₃.X n} {x : M₁.X (n + 1)} (r : Rel f g n z x) : x ∈ cyc M₁ 𝔟₁ (n + 1) := by
  obtain ⟨y, -, h⟩ := r
  apply hs.inj
  rw [f.d]
  have := d_mem M₂ (b := n + 1 + 1) h
  rw [map_sub, dd, zero_sub] at this
  simpa using Submodule.neg_mem _ this

theorem rel_exists (hs : IsShortExactModIdeal f g) {n : ℤ} {z : M₃.X n} (hz : z ∈ cyc M₃ 𝔟₃ n) : ∃ x, Rel f g n z x := by
  obtain ⟨y, hy⟩ := hs.surj n z
  have : g.f (n + 1) (dif M₂ n (n + 1) y) ∈ 𝔟₃ • (⊤ : Submodule A (M₃.X (n + 1))) := by
    rw [g.d]
    have := Submodule.add_mem _ (d_mem M₃ (b := n + 1) hy) hz
    simpa using this
  obtain ⟨x, hx⟩ := hs.exact _ _ this
  exact ⟨x, y, hy, hx⟩

theorem rel_add {n : ℤ} {z z' : M₃.X n} {x x' : M₁.X (n + 1)} (r : Rel f g n z x) (r' : Rel f g n z' x') : Rel f g n (z + z') (x + x') := by
  obtain ⟨y, h₁, h₂⟩ := r; obtain ⟨y', h₁', h₂'⟩ := r'
  refine ⟨y + y', ?_, ?_⟩
  · have := Submodule.add_mem _ h₁ h₁'; rw [map_add]; convert this using 1; abel
  · have := Submodule.add_mem _ h₂ h₂'; rw [map_add, map_add]; convert this using 1; abel

theorem rel_zero (n : ℤ) : Rel f g n 0 0 := ⟨0, by simp, by simp⟩

theorem rel_wd (hs : IsShortExactModIdeal f g) {n : ℤ} {z z' : M₃.X n} {x x' : M₁.X (n + 1)} (r : Rel f g n z x) (r' : Rel f g n z' x')
    (h : z - z' ∈ boundary₂ M₃ 𝔟₃ n) : x - x' ∈ boundary₂ M₁ 𝔟₁ (n + 1) := by
  obtain ⟨y, h₁, h₂⟩ := r; obtain ⟨y', h₁', h₂'⟩ := r'
  obtain ⟨u, hu⟩ := (mem_boundaries_iff_exists_sub_differential M₃ 𝔟₃ (sub_add_cancel n 1) _).1 h
  obtain ⟨u₂, hu₂⟩ := hs.surj _ u
  have k : g.f n (y - y' - dif M₂ (n - 1) n u₂) ∈ 𝔟₃ • (⊤ : Submodule A (M₃.X n)) := by
    have e : g.f n (y - y' - dif M₂ (n - 1) n u₂) = (g.f n y - z) - (g.f n y' - z') + (z - z' - dif M₃ (n - 1) n u)
        - dif M₃ (n - 1) n (g.f (n - 1) u₂ - u) := by
      simp only [map_sub, g.d]; abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ h₁ h₁') hu) (d_mem M₃ hu₂)
  obtain ⟨w, hw⟩ := hs.exact _ _ k
  refine (mem_boundaries_iff_exists_sub_differential M₁ 𝔟₁ (k := n) rfl _).2 ⟨w, hs.inj _ _ ?_⟩
  have e : f.f (n + 1) (x - x' - dif M₁ n (n + 1) w) = -(dif M₂ n (n + 1) y - f.f (n + 1) x) + (dif M₂ n (n + 1) y' - f.f (n + 1) x')
      + dif M₂ n (n + 1) (y - y' - dif M₂ (n - 1) n u₂ - f.f n w) := by
    rw [map_sub, map_sub, map_sub, map_sub, map_sub, dd, f.d]; abel
  rw [e]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.neg_mem _ h₂) h₂') (d_mem M₂ hw)

def δ (hs : IsShortExactModIdeal f g) (n : ℤ) : H M₃ 𝔟₃ n →+ H M₁ 𝔟₁ (n + 1) :=
  QuotientAddGroup.lift _
    { toFun := fun z => cls (Classical.choose (rel_exists hs z.2)) (rel_cyc hs (Classical.choose_spec (rel_exists hs z.2)))
      map_zero' := by
        rw [cls_eq_zero]
        have := rel_wd hs (Classical.choose_spec (rel_exists hs (Submodule.zero_mem _))) (rel_zero (f := f) (g := g) n) (by simp)
        simpa using this
      map_add' := fun z z' => by
        rw [← cls_add, cls_eq]
        exact rel_wd hs (Classical.choose_spec (rel_exists hs (Submodule.add_mem _ z.2 z'.2)))
          (rel_add (Classical.choose_spec (rel_exists hs z.2)) (Classical.choose_spec (rel_exists hs z'.2))) (by simp) }
    fun z hz => by
      change cls _ _ = 0
      rw [cls_eq_zero]
      have := rel_wd hs (Classical.choose_spec (rel_exists hs z.2)) (rel_zero (f := f) (g := g) n) (by simpa using show (z : M₃.X n) ∈ boundary₂ M₃ 𝔟₃ n from hz)
      simpa using this

theorem δ_cls (hs : IsShortExactModIdeal f g) {n : ℤ} {z : M₃.X n} {x : M₁.X (n + 1)} (hz : z ∈ cyc M₃ 𝔟₃ n) (r : Rel f g n z x) :
    δ hs n (cls z hz) = cls x (rel_cyc hs r) := by
  change cls _ _ = _
  rw [cls_eq]
  exact rel_wd hs (Classical.choose_spec (rel_exists hs hz)) r (by simp)

theorem cls_congr {M : Cx A} {𝔟 : Ideal A} {n : ℤ} {x y : M.X n} (h : x ∈ cyc M 𝔟 n) (e : x = y) :
    cls x h = cls y (e ▸ h) := by subst e; rfl

section Exact
variable (hs : IsShortExactModIdeal f g)
include hs

theorem cohomologyMap_comp_eq_zero (n : ℤ) (c : H M₁ 𝔟₁ n) : g.H n (f.H n c) = 0 := by
  obtain ⟨x, h, rfl⟩ := cls_surj c
  rw [AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls, cls_eq_zero]; exact mem_boundaries_of_mem_ideal_smul_top _ (hs.gf n x)

theorem H_δg (n : ℤ) (c : H M₂ 𝔟₂ n) : δ hs n (g.H n c) = 0 := by
  obtain ⟨y, h, rfl⟩ := cls_surj c
  rw [AdditiveChainMapModIdeal.H_cls, δ_cls hs _ (x := 0) ⟨y, by simp, by simpa using (mem_cyc_iff M₂ 𝔟₂ n y).1 h⟩]
  exact (cls_eq_zero _).2 (Submodule.zero_mem _)

theorem H_fδ (n : ℤ) (c : H M₃ 𝔟₃ n) : f.H (n + 1) (δ hs n c) = 0 := by
  obtain ⟨z, h, rfl⟩ := cls_surj c
  obtain ⟨x, r⟩ := rel_exists hs h
  rw [δ_cls hs h r, AdditiveChainMapModIdeal.H_cls, cls_eq_zero]
  obtain ⟨y, -, hy⟩ := r
  have := Submodule.sub_mem _ (dif_mem_boundaries M₂ 𝔟₂ (k := n) rfl y) (mem_boundaries_of_mem_ideal_smul_top M₂ hy)
  simpa using this

theorem H_ex₂ (n : ℤ) (c : H M₂ 𝔟₂ n) (hc : g.H n c = 0) : ∃ c₁, f.H n c₁ = c := by
  obtain ⟨y, hy, rfl⟩ := cls_surj c
  rw [AdditiveChainMapModIdeal.H_cls, cls_eq_zero] at hc
  obtain ⟨u, hu⟩ := (mem_boundaries_iff_exists_sub_differential M₃ 𝔟₃ (sub_add_cancel n 1) _).1 hc
  obtain ⟨u₂, hu₂⟩ := hs.surj _ u
  have k : g.f n (y - dif M₂ (n - 1) n u₂) ∈ 𝔟₃ • (⊤ : Submodule A (M₃.X n)) := by
    have e : g.f n (y - dif M₂ (n - 1) n u₂) = (g.f n y - dif M₃ (n - 1) n u) - dif M₃ (n - 1) n (g.f (n - 1) u₂ - u) := by
      simp only [map_sub, g.d]; abel
    rw [e]; exact Submodule.sub_mem _ hu (d_mem M₃ hu₂)
  obtain ⟨x, hx⟩ := hs.exact _ _ k
  have hxc : x ∈ cyc M₁ 𝔟₁ n := by
    apply hs.inj
    rw [f.d]
    have e : dif M₂ n (n + 1) (f.f n x) = dif M₂ n (n + 1) y - dif M₂ n (n + 1) (y - dif M₂ (n - 1) n u₂ - f.f n x) := by
      simp only [map_sub, dd]; abel
    rw [e]; exact Submodule.sub_mem _ hy (d_mem M₂ hx)
  refine ⟨cls x hxc, ?_⟩
  rw [AdditiveChainMapModIdeal.H_cls, cls_eq]
  have := Submodule.neg_mem _ (Submodule.add_mem _ (dif_mem_boundaries M₂ 𝔟₂ (sub_add_cancel n 1) u₂) (mem_boundaries_of_mem_ideal_smul_top M₂ hx))
  convert this using 1; abel

theorem H_ex₃ (n : ℤ) (c : H M₃ 𝔟₃ n) (hc : δ hs n c = 0) : ∃ c₂, g.H n c₂ = c := by
  obtain ⟨z, hz, rfl⟩ := cls_surj c
  obtain ⟨x, r⟩ := rel_exists hs hz
  rw [δ_cls hs hz r, cls_eq_zero] at hc
  obtain ⟨w, hw⟩ := (mem_boundaries_iff_exists_sub_differential M₁ 𝔟₁ (k := n) rfl _).1 hc
  obtain ⟨y, h₁, h₂⟩ := r
  have hy : y - f.f n w ∈ cyc M₂ 𝔟₂ n := by
    rw [mem_cyc_iff]
    have e : dif M₂ n (n + 1) (y - f.f n w) = (dif M₂ n (n + 1) y - f.f (n + 1) x) + f.f (n + 1) (x - dif M₁ n (n + 1) w) := by
      simp only [map_sub, f.d]; abel
    rw [e]; exact Submodule.add_mem _ h₂ (f.sm _ _ hw)
  refine ⟨cls _ hy, ?_⟩
  rw [AdditiveChainMapModIdeal.H_cls, cls_eq]
  apply mem_boundaries_of_mem_ideal_smul_top
  have e : g.f n (y - f.f n w) - z = (g.f n y - z) - g.f n (f.f n w) := by rw [map_sub]; abel
  rw [e]; exact Submodule.sub_mem _ h₁ (hs.gf n w)

theorem H_ex₁ (n : ℤ) (c : H M₁ 𝔟₁ (n + 1)) (hc : f.H (n + 1) c = 0) : ∃ c₃, δ hs n c₃ = c := by
  obtain ⟨x, hx, rfl⟩ := cls_surj c
  rw [AdditiveChainMapModIdeal.H_cls, cls_eq_zero] at hc
  obtain ⟨y, hy⟩ := (mem_boundaries_iff_exists_sub_differential M₂ 𝔟₂ (k := n) rfl _).1 hc
  have hz : g.f n y ∈ cyc M₃ 𝔟₃ n := by
    rw [mem_cyc_iff, ← g.d]
    have e : dif M₂ n (n + 1) y = f.f (n + 1) x - (f.f (n + 1) x - dif M₂ n (n + 1) y) := by abel
    rw [e, map_sub]; exact Submodule.sub_mem _ (hs.gf _ x) (g.sm _ _ hy)
  refine ⟨cls _ hz, ?_⟩
  rw [δ_cls hs hz ⟨y, by simp, by have := Submodule.neg_mem _ hy; rwa [neg_sub] at this⟩]
end Exact

structure ShortExactHom {M₁' M₂' M₃' : Cx A} {𝔟₁' 𝔟₂' 𝔟₃' : Ideal A} (f : AdditiveChainMapModIdeal M₁ M₂ 𝔟₁ 𝔟₂) (g : AdditiveChainMapModIdeal M₂ M₃ 𝔟₂ 𝔟₃)
    (f' : AdditiveChainMapModIdeal M₁' M₂' 𝔟₁' 𝔟₂') (g' : AdditiveChainMapModIdeal M₂' M₃' 𝔟₂' 𝔟₃') where
  α₁ : AdditiveChainMapModIdeal M₁ M₁' 𝔟₁ 𝔟₁'
  α₂ : AdditiveChainMapModIdeal M₂ M₂' 𝔟₂ 𝔟₂'
  α₃ : AdditiveChainMapModIdeal M₃ M₃' 𝔟₃ 𝔟₃'
  hf : ∀ n x, α₂.f n (f.f n x) = f'.f n (α₁.f n x)
  hg : ∀ n x, α₃.f n (g.f n x) = g'.f n (α₂.f n x)

namespace ShortExactHom
variable {M₁' M₂' M₃' : Cx A} {𝔟₁' 𝔟₂' 𝔟₃' : Ideal A} {f' : AdditiveChainMapModIdeal M₁' M₂' 𝔟₁' 𝔟₂'} {g' : AdditiveChainMapModIdeal M₂' M₃' 𝔟₂' 𝔟₃'}
  (α : ShortExactHom f g f' g')

theorem H_f (n : ℤ) (c : H M₁ 𝔟₁ n) : α.α₂.H n (f.H n c) = f'.H n (α.α₁.H n c) := by
  obtain ⟨x, h, rfl⟩ := cls_surj c
  rw [AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls]; exact cls_congr _ (α.hf n x)

theorem H_g (n : ℤ) (c : H M₂ 𝔟₂ n) : α.α₃.H n (g.H n c) = g'.H n (α.α₂.H n c) := by
  obtain ⟨x, h, rfl⟩ := cls_surj c
  rw [AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls]; exact cls_congr _ (α.hg n x)

theorem H_δ (hs : IsShortExactModIdeal f g) (hs' : IsShortExactModIdeal f' g') (n : ℤ) (c : H M₃ 𝔟₃ n) :
    α.α₁.H (n + 1) (δ hs n c) = δ hs' n (α.α₃.H n c) := by
  obtain ⟨z, hz, rfl⟩ := cls_surj c
  obtain ⟨x, r⟩ := rel_exists hs hz
  obtain ⟨y, h₁, h₂⟩ := r
  rw [δ_cls hs hz ⟨y, h₁, h₂⟩, AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls]
  refine (δ_cls hs' _ ⟨α.α₂.f n y, ?_, ?_⟩).symm
  · rw [← α.hg, ← map_sub]; exact α.α₃.sm _ _ h₁
  · rw [← α.α₂.d, ← α.hf, ← map_sub]; exact α.α₂.sm _ _ h₂

end ShortExactHom

def side (hs : IsShortExactModIdeal f g) (e : ShortExactHom f g f g) : Side (H M₁ 𝔟₁) (H M₂ 𝔟₂) (H M₃ 𝔟₃) :=
  ⟨fun n => f.H n, fun n => g.H n, δ hs, fun n => e.α₁.H n, fun n => e.α₂.H n, fun n => e.α₃.H n⟩

theorem side_valid (hs : IsShortExactModIdeal f g) (e : ShortExactHom f g f g) : (side hs e).Ok where
  gf := cohomologyMap_comp_eq_zero hs
  δg := H_δg hs
  fδ := H_fδ hs
  ex₂ := H_ex₂ hs
  ex₃ := H_ex₃ hs
  ex₁ := H_ex₁ hs
  fe n x := (e.H_f n x).symm
  ge n x := (e.H_g n x).symm
  δe n x := (e.H_δ hs hs n x).symm

def bridge {M₁' M₂' M₃' : Cx A} {𝔟₁' 𝔟₂' 𝔟₃' : Ideal A} {f' : AdditiveChainMapModIdeal M₁' M₂' 𝔟₁' 𝔟₂'} {g' : AdditiveChainMapModIdeal M₂' M₃' 𝔟₂' 𝔟₃'}
    (hs : IsShortExactModIdeal f g) (hs' : IsShortExactModIdeal f' g') (e : ShortExactHom f g f g) (e' : ShortExactHom f' g' f' g') (α : ShortExactHom f g f' g') :
    Bridge (side hs e) (side hs' e') :=
  ⟨fun n => α.α₁.H n, fun n => α.α₂.H n, fun n => α.α₃.H n⟩

theorem bridge_ok_of_shortExact {M₁' M₂' M₃' : Cx A} {𝔟₁' 𝔟₂' 𝔟₃' : Ideal A} {f' : AdditiveChainMapModIdeal M₁' M₂' 𝔟₁' 𝔟₂'} {g' : AdditiveChainMapModIdeal M₂' M₃' 𝔟₂' 𝔟₃'}
    (hs : IsShortExactModIdeal f g) (hs' : IsShortExactModIdeal f' g') (e : ShortExactHom f g f g) (e' : ShortExactHom f' g' f' g') (α : ShortExactHom f g f' g') :
    (bridge hs hs' e e' α).Ok where
  f n x := (α.H_f n x).symm
  g n x := (α.H_g n x).symm
  δ n x := (α.H_δ hs hs' n x).symm

end Ses

section Inst
variable {M M₁ M₂ M₃ M' : Cx A}

theorem mem_pow_iff {P : Type} [AddCommGroup P] [Module A P] (ϖ : A) (j : ℕ) (x : P) :
    x ∈ (Ideal.span {ϖ} ^ j) • (⊤ : Submodule A P) ↔ ∃ m : P, ϖ ^ j • m = x := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

theorem mem_span_iff {P : Type} [AddCommGroup P] [Module A P] (ϖ : A) (x : P) :
    x ∈ (Ideal.span {ϖ}) • (⊤ : Submodule A P) ↔ ∃ m : P, ϖ • m = x := by
  simpa using mem_pow_iff ϖ 1 x

theorem isShortExactModIdeal_split {f : M₁ ⟶ M₂} {g : M₂ ⟶ M₃} (h : IsSplit f g) (𝔟 : Ideal A) : IsShortExactModIdeal (AdditiveChainMapModIdeal.ofHom f 𝔟) (AdditiveChainMapModIdeal.ofHom g 𝔟) where
  gf n x := by
    have := congr((($(h.1)).f n).hom x)
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, HomologicalComplex.zero_f,
      ModuleCat.hom_zero, LinearMap.zero_apply] at this
    simp [this]
  surj n z := by
    obtain ⟨r, s, -, h₂, -⟩ := h.2 n
    refine ⟨s.hom z, ?_⟩
    have := congr(($h₂).hom z)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at this
    simp [this]
  exact n y hy := by
    obtain ⟨r, s, -, -, h₃⟩ := h.2 n
    refine ⟨r.hom y, ?_⟩
    have := congr(($h₃).hom y)
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] at this
    have e : y - (AdditiveChainMapModIdeal.ofHom f 𝔟).f n (r.hom y) = s.hom ((g.f n).hom y) := by
      simp only [AdditiveChainMapModIdeal.ofHom_f]; rw [sub_eq_iff_eq_add]; exact this.symm.trans (add_comm _ _)
    rw [e]; exact lin_mem _ hy
  inj n x hx := by
    obtain ⟨r, s, h₁, -, -⟩ := h.2 n
    have := congr(($h₁).hom x)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at this
    rw [← this]; exact lin_mem _ hx

def mulMap (M : Cx A) (ϖ : A) (j : ℕ) : AdditiveChainMapModIdeal M M (Ideal.span {ϖ} ^ j) (Ideal.span {ϖ} ^ (j + 1)) :=
  ⟨fun _ => AddMonoidHom.mk' (fun x => ϖ • x) (smul_add ϖ), fun n m x => by simp [dif], fun n x hx => by
    obtain ⟨y, rfl⟩ := (mem_pow_iff ϖ j x).1 hx
    exact (mem_pow_iff ϖ (j + 1) _).2 ⟨y, by simp [pow_succ', mul_smul]⟩⟩

@[simp] theorem mulMap_f (M : Cx A) (ϖ : A) (j : ℕ) (n : ℤ) (x : M.X n) : (mulMap M ϖ j).f n x = ϖ • x := rfl

def idMap (M : Cx A) {𝔟 𝔟' : Ideal A} (h : 𝔟 ≤ 𝔟') : AdditiveChainMapModIdeal M M 𝔟 𝔟' :=
  ⟨fun _ => AddMonoidHom.id _, fun _ _ _ => rfl, fun _ _ hx => Submodule.smul_mono h le_rfl hx⟩

@[simp] theorem idMap_f (M : Cx A) {𝔟 𝔟' : Ideal A} (h : 𝔟 ≤ 𝔟') (n : ℤ) (x : M.X n) : (idMap M h).f n x = x := rfl

theorem pow_succ_le (ϖ : A) (j : ℕ) : Ideal.span {ϖ} ^ (j + 1) ≤ Ideal.span {ϖ} := by
  rw [pow_succ]; exact Ideal.mul_le_right

theorem isShortExactModIdeal_pow (M : Cx A) (ϖ : A) (j : ℕ) (reg : ∀ n, IsSMulRegular (M.X n) ϖ) :
    IsShortExactModIdeal (mulMap M ϖ j) (idMap M (pow_succ_le ϖ j)) where
  gf n x := (mem_span_iff ϖ _).2 ⟨x, rfl⟩
  surj n z := ⟨z, by simp⟩
  exact n y hy := by
    obtain ⟨m, rfl⟩ := (mem_span_iff ϖ y).1 hy
    exact ⟨m, by simp⟩
  inj n x hx := by
    obtain ⟨m, hm⟩ := (mem_pow_iff ϖ (j + 1) _).1 hx
    refine (mem_pow_iff ϖ j x).2 ⟨m, reg n ?_⟩
    simp only [mulMap_f] at hm
    show ϖ • (ϖ ^ j • m) = ϖ • x
    rw [← hm, pow_succ', mul_smul]

theorem H_bij {𝔟 𝔟' : Ideal A} (F : AdditiveChainMapModIdeal M M' 𝔟 𝔟') (surj : ∀ n, Function.Surjective (F.f n))
    (refl : ∀ n x, F.f n x ∈ 𝔟' • (⊤ : Submodule A (M'.X n)) → x ∈ 𝔟 • (⊤ : Submodule A (M.X n))) (n : ℤ) :
    Function.Bijective (F.H n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨x, hx, rfl⟩ := cls_surj c
    rw [AdditiveChainMapModIdeal.H_cls, cls_eq_zero] at hc
    rw [cls_eq_zero]
    obtain ⟨u', hu'⟩ := (mem_boundaries_iff_exists_sub_differential M' 𝔟' (sub_add_cancel n 1) _).1 hc
    obtain ⟨u, rfl⟩ := surj _ u'
    refine (mem_boundaries_iff_exists_sub_differential M 𝔟 (sub_add_cancel n 1) _).2 ⟨u, refl _ _ ?_⟩
    rwa [map_sub, F.d]
  · intro c
    obtain ⟨x', hx', rfl⟩ := cls_surj c
    obtain ⟨x, rfl⟩ := surj _ x'
    refine ⟨cls x (refl _ _ ?_), rfl⟩
    rw [F.d]; try exact hx'
end Inst

def AdditiveChainMapModIdeal.e {M : Cx A} {𝔟 : Ideal A} (φ : AdditiveChainMapModIdeal M M 𝔟 𝔟) (n : ℤ) : AddMonoid.End (M.X n) := φ.f n
def AdditiveChainMapModIdeal.eH {M : Cx A} {𝔟 : Ideal A} (φ : AdditiveChainMapModIdeal M M 𝔟 𝔟) (n : ℤ) : AddMonoid.End (ArtinAllFieldsProofs.KoszulConeDescent.H M 𝔟 n) := φ.H n

section Ring
variable {M : Cx A} (𝔟 : Ideal A) (n : ℤ)

theorem AdditiveChainMapModIdeal.H_ext {M' : Cx A} {𝔟' : Ideal A} {φ ψ : AdditiveChainMapModIdeal M M' 𝔟 𝔟'} (h : ∀ x, x ∈ ArtinAllFields.CyclicPatchedModules.cyc M 𝔟 n → φ.f n x = ψ.f n x) : φ.H n = ψ.H n := by
  refine AddMonoidHom.ext fun c => ?_
  obtain ⟨x, hx, rfl⟩ := cls_surj c
  rw [AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls]; exact cls_congr _ (h x hx)

def CohomologyRingHom : End M →+* AddMonoid.End (H M 𝔟 n) where
  toFun f := (AdditiveChainMapModIdeal.ofHom f 𝔟).H n
  map_one' := by
    ext c; obtain ⟨x, hx, rfl⟩ := cls_surj c; rfl
  map_mul' f f' := by
    ext c; obtain ⟨x, hx, rfl⟩ := cls_surj c; rfl
  map_zero' := by
    ext c; obtain ⟨x, hx, rfl⟩ := cls_surj c
    show cls _ _ = 0
    rw [cls_eq_zero]; simp
  map_add' f f' := by
    ext c; obtain ⟨x, hx, rfl⟩ := cls_surj c; rfl

theorem Hr_apply_class (f : End M) {x : M.X n} (hx : x ∈ ArtinAllFields.CyclicPatchedModules.cyc M 𝔟 n) : (CohomologyRingHom (M := M) 𝔟 n) f (cls x hx) = cls ((f.f n).hom x) ((AdditiveChainMapModIdeal.ofHom f 𝔟).cyc hx) := rfl


theorem AdditiveChainMapModIdeal.H_pow (φ : AdditiveChainMapModIdeal M M 𝔟 𝔟) (k : ℕ) {x : M.X n} (hx : x ∈ ArtinAllFields.CyclicPatchedModules.cyc M 𝔟 n) :
    ∃ h, ((φ.eH n) ^ k) (cls x hx) = cls (((φ.e n) ^ k) x) h := by
  induction k with
  | zero => exact ⟨hx, rfl⟩
  | succ k ih =>
    obtain ⟨h, e⟩ := ih
    refine ⟨by rw [pow_succ', end_mul_apply]; exact φ.cyc h, ?_⟩
    rw [pow_succ', end_mul_apply, e]
    exact (AdditiveChainMapModIdeal.H_cls φ h).trans (cls_congr _ (by rw [pow_succ', end_mul_apply]; rfl))
end Ring

end ArtinAllFieldsProofs.KoszulConeDescent
