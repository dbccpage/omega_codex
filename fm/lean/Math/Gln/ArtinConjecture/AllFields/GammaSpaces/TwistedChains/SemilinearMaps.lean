import Mathlib
open CategoryTheory Limits HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Twist

abbrev ModuleChainComplex (R : Type) [CommRing R] := ChainComplex (ModuleCat.{0} R) ℕ

variable {R R' S S' : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing S'] {r : R →+* R'} {C E : ModuleChainComplex R} {D : ModuleChainComplex R'} {n : ℕ}

theorem d_d (C : ModuleChainComplex R) (i j k) (x : C.X i) : C.d j k (C.d i j x) = 0 := ConcreteCategory.congr_hom (C.d_comp_d i j k) x
theorem d_f (f : C ⟶ E) (i j) (x : C.X i) : E.d i j (f.f i x) = f.f j (C.d i j x) := ConcreteCategory.congr_hom (f.comm i j) x
theorem d_zero (x : C.X 0) : C.d 0 (0 - 1) x = 0 := ConcreteCategory.congr_hom (C.shape 0 0 (by simp)) x

def Cls (x : C.X n) (h : C.homology n) : Prop := ∃ z, C.iCycles n z = x ∧ C.homologyπ n z = h

namespace Cls
variable {x y : C.X n} {h k : C.homology n}

theorem of_class (h : C.homology n) : ∃ x, Cls x h := by
  obtain ⟨z, e⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).1 inferInstance h
  exact ⟨_, z, rfl, e⟩

theorem of_cycle (e : C.d n (n - 1) x = 0) : ∃ h, Cls x h :=
  ⟨_, _, C.i_cyclesMk x (n - 1) (by cases n <;> simp) e, rfl⟩

theorem cycle (a : Cls x h) (j) : C.d n j x = 0 := by
  obtain ⟨z, rfl, -⟩ := a
  exact ConcreteCategory.congr_hom (C.iCycles_d n j) z

theorem add (a : Cls x h) (b : Cls y k) : Cls (x + y) (h + k) := by
  obtain ⟨⟨z, rfl, rfl⟩, w, rfl, rfl⟩ := And.intro a b
  exact ⟨z + w, map_add .., map_add ..⟩

theorem smul (a : Cls x h) (c : R) : Cls (c • x) (c • h) := by
  obtain ⟨z, rfl, rfl⟩ := a
  exact ⟨c • z, map_smul .., map_smul ..⟩

theorem eq_zero_iff (a : Cls x h) : h = 0 ↔ ∃ y, C.d (n + 1) n y = x := by
  obtain ⟨z, rfl, rfl⟩ := a
  have := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((ShortComplex.mk _ _ (C.toCycles_comp_homologyπ (n + 1) n)).exact_of_g_is_cokernel (C.homologyIsCokernel (n + 1) n (by simp))) z
  refine this.trans (exists_congr fun y => ?_)
  rw [← C.toCycles_i]
  exact ((ModuleCat.mono_iff_injective (C.iCycles n)).1 inferInstance).eq_iff.symm

theorem eq_iff (a : Cls x h) (b : Cls y k) : h = k ↔ ∃ z, C.d (n + 1) n z = x - y := by
  simpa [← sub_eq_add_neg, sub_eq_zero] using (a.add (b.smul (-1))).eq_zero_iff

theorem unique (a : Cls x h) (b : Cls y k) (e : x = y) : h = k := (a.eq_iff b).2 ⟨0, by simp [e]⟩

theorem map (a : Cls x h) (f : C ⟶ E) : Cls (f.f n x) (homologyMap f n h) := by
  obtain ⟨z, rfl, rfl⟩ := a
  exact ⟨cyclesMap f n z, ConcreteCategory.congr_hom (cyclesMap_i f n) z, (ConcreteCategory.congr_hom (homologyπ_naturality f n) z).symm⟩
end Cls

structure SMap (r : R →+* R') (C : ModuleChainComplex R) (D : ModuleChainComplex R') where
  f : ∀ n, C.X n →ₛₗ[r] D.X n
  comm : ∀ i j x, D.d i j (f i x) = f j (C.d i j x)

namespace SMap
variable (u : SMap r C D)

def of (f : C ⟶ E) : SMap (.id R) C E := ⟨fun n => (f.f n).hom, d_f f⟩

def hom (u : SMap (.id R) C E) : C ⟶ E := ⟨fun n => ModuleCat.ofHom (u.f n), fun i j _ => ConcreteCategory.hom_ext _ _ (u.comm i j)⟩

theorem exists_semilinear_homology_map (n : ℕ) : ∃ g : C.homology n →ₛₗ[r] D.homology n, ∀ {x h}, Cls x h → Cls (u.f n x) (g h) := by
  have (h : C.homology n) : ∃ k, ∀ x, Cls x h → Cls (u.f n x) k := by
    have ex {x} (a : Cls x h) : ∃ k, Cls (u.f n x) k := Cls.of_cycle (by rw [u.comm, a.cycle, map_zero])
    obtain ⟨y, b⟩ := Cls.of_class h
    refine (ex b).imp fun k b' x a => ?_
    obtain ⟨l, a'⟩ := ex a
    obtain ⟨z, e⟩ := (a.eq_iff b).1 rfl
    rwa [← (a'.eq_iff b').2 ⟨u.f _ z, by rw [u.comm, e, map_sub]⟩]
  choose g hg using this
  choose x a using Cls.of_class (C := C) (n := n)
  exact ⟨⟨⟨g, fun h k => (hg _ _ ((a h).add (a k))).unique ((hg _ _ (a h)).add (hg _ _ (a k))) (map_add ..)⟩,
    fun c h => (hg _ _ ((a h).smul c)).unique ((hg _ _ (a h)).smul _) (map_smulₛₗ ..)⟩, hg _ _⟩

def hmg (n : ℕ) : C.homology n →ₛₗ[r] D.homology n := (u.exists_semilinear_homology_map n).choose

theorem cls {x h} (a : Cls x h) : Cls (u.f n x) (u.hmg n h) := (u.exists_semilinear_homology_map n).choose_spec a

def IsSemilinearQuasiIso : Prop := ∀ n, Function.Bijective (u.hmg n)

theorem semilinear_quasiIso_of_iff (f : C ⟶ E) : (of f).IsSemilinearQuasiIso ↔ QuasiIso f := by
  rw [quasiIso_iff]
  refine forall_congr' fun n => ?_
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  exact iff_of_eq (congrArg _ (funext fun h => (Cls.of_class h).elim fun x a => ((of f).cls a).unique (a.map f) rfl))

variable {u} in
theorem IsSemilinearQuasiIso.comp {s : R' →+* S} {t : R →+* S} {F : ModuleChainComplex S} {v : SMap s D F} {w : SMap t C F} (hu : u.IsSemilinearQuasiIso) (hv : v.IsSemilinearQuasiIso)
    (e : ∀ n x, v.f n (u.f n x) = w.f n x) : w.IsSemilinearQuasiIso := fun n => by
  rw [← show v.hmg n ∘ u.hmg n = w.hmg n from funext fun h => (Cls.of_class h).elim fun x a => (v.cls (u.cls a)).unique (w.cls a) (e n x)]
  exact (hv n).comp (hu n)

theorem semilinear_quasiIso_iff_cycles : u.IsSemilinearQuasiIso ↔ ∀ n, (∀ x y, C.d n (n - 1) x = 0 → D.d (n + 1) n y = u.f n x → ∃ z, C.d (n + 1) n z = x) ∧
    ∀ y, D.d n (n - 1) y = 0 → ∃ x, C.d n (n - 1) x = 0 ∧ ∃ z, D.d (n + 1) n z = y - u.f n x := by
  refine forall_congr' fun n => and_congr ((injective_iff_map_eq_zero _).trans ⟨fun H x y hx e => ?_, fun H h e => ?_⟩)
    ⟨fun H y hy => ?_, fun H k => ?_⟩
  · obtain ⟨h, a⟩ := Cls.of_cycle hx
    exact a.eq_zero_iff.1 (H h ((u.cls a).eq_zero_iff.2 ⟨y, e⟩))
  · obtain ⟨x, a⟩ := Cls.of_class h
    obtain ⟨y, e⟩ := (u.cls a).eq_zero_iff.1 e
    exact a.eq_zero_iff.2 (H x y (a.cycle _) e)
  · obtain ⟨k, b⟩ := Cls.of_cycle hy
    obtain ⟨h, rfl⟩ := H k
    obtain ⟨x, a⟩ := Cls.of_class h
    exact ⟨x, a.cycle _, (b.eq_iff (u.cls a)).1 rfl⟩
  · obtain ⟨y, b⟩ := Cls.of_class k
    obtain ⟨x, hx, e⟩ := H y (b.cycle _)
    obtain ⟨h, a⟩ := Cls.of_cycle hx
    exact ⟨h, ((b.eq_iff (u.cls a)).2 e).symm⟩

theorem semilinear_quasiIso_iff_cone_exact : u.IsSemilinearQuasiIso ↔ (∀ y, ∃ x z, y = u.f 0 x + D.d 1 0 z) ∧ ∀ n x y, C.d n (n - 1) x = 0 → D.d (n + 1) n y = u.f n x →
    ∃ a b, x = C.d (n + 1) n a ∧ y = u.f _ a + D.d (n + 1 + 1) _ b := by
  rw [semilinear_quasiIso_iff_cycles]
  refine ⟨fun H => ⟨fun y => ?_, fun n x y hx e => ?_⟩, fun H n => ⟨fun x y hx e => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨x, -, z, e⟩ := (H 0).2 y (d_zero y)
    exact ⟨x, z, eq_add_of_sub_eq' e.symm⟩
  · obtain ⟨a, rfl⟩ := (H n).1 x y hx e
    obtain ⟨c, (hc : C.d _ n c = 0), b, e⟩ := (H (n + 1)).2 (y - u.f _ a) (show D.d _ n _ = 0 by rw [map_sub, e, u.comm, sub_self])
    exact ⟨a + c, b, by rw [map_add, hc, add_zero], by rw [e, map_add]; abel⟩
  · obtain ⟨a, -, e, -⟩ := H.2 n x y hx e
    exact ⟨a, e.symm⟩
  · cases n with
    | zero => obtain ⟨x, z, e⟩ := H.1 y; exact ⟨x, d_zero x, z, eq_sub_of_add_eq' e.symm⟩
    | succ n =>
      obtain ⟨a, b, e, e'⟩ := H.2 n 0 y (map_zero _) (hy.trans (map_zero _).symm)
      exact ⟨a, e.symm, b, eq_sub_of_add_eq' e'.symm⟩

theorem semilinear_quasiIso_of_surjective (hs : ∀ n, Function.Surjective (u.f n))
    (hk : ∀ n x, u.f n x = 0 → C.d n (n - 1) x = 0 → ∃ y, u.f _ y = 0 ∧ C.d (n + 1) n y = x) : u.IsSemilinearQuasiIso := by
  refine u.semilinear_quasiIso_iff_cone_exact.2 ⟨fun y => (hs 0 y).imp fun x e => ⟨0, by simp [e]⟩, fun n x y hx e => ?_⟩
  obtain ⟨a, rfl⟩ := hs _ y
  obtain ⟨c, h1, h2⟩ := hk n (x - C.d _ n a) (by rw [map_sub, ← u.comm, e, sub_self]) (by rw [map_sub, hx, d_d, sub_self])
  exact ⟨a + c, 0, by simp [h2], by simp [h1]⟩

theorem semilinear_quasiIso_of_bijective (h : ∀ n, Function.Bijective (u.f n)) : u.IsSemilinearQuasiIso :=
  u.semilinear_quasiIso_of_surjective (fun n => (h n).2) fun n x e _ => ⟨0, map_zero _, (h n).1 (by simp [e])⟩

def QuasiIsoMod (m : ℕ) : Prop := (∀ y, ∃ x z, ∃ w : D.X 0, y = u.f 0 x + D.d 1 0 z + m • w) ∧
  ∀ n x y, (∃ v : C.X (n - 1), C.d n (n - 1) x = m • v) → (∃ w : D.X n, D.d (n + 1) n y - u.f n x = m • w) →
    ∃ a b, ∃ (v : C.X n) (w : D.X (n + 1)), x = C.d (n + 1) n a + m • v ∧ y = u.f _ a + D.d (n + 1 + 1) _ b + m • w

structure IsRed (m : ℕ) : Prop where
  surj : ∀ n, Function.Surjective (u.f n)
  ker : ∀ n x, u.f n x = 0 ↔ ∃ v, x = m • v

variable {u} {m : ℕ}

theorem IsRed.eq_iff (h : u.IsRed m) (x y : C.X n) : u.f n x = u.f n y ↔ ∃ v, x = y + m • v := by
  simpa only [map_sub, sub_eq_iff_eq_add', add_zero] using h.ker n (x - y)

theorem QuasiIsoMod.pow (h : u.QuasiIsoMod m) (hC : ∀ n, IsSMulRegular (C.X n) m) (hD : ∀ n, IsSMulRegular (D.X n) m) (j : ℕ) : u.QuasiIsoMod (m ^ j) := by
  induction j with
  | zero => exact ⟨fun y => ⟨0, 0, y, by simp⟩, fun n x y _ _ => ⟨0, 0, x, y, by simp⟩⟩
  | succ j ih =>
    simp only [QuasiIsoMod, pow_succ', mul_smul]
    refine ⟨fun y => ?_, fun n x y ⟨s, hs⟩ ⟨t, ht⟩ => ?_⟩
    · obtain ⟨x, z, y, rfl⟩ := h.1 y
      obtain ⟨x', z', w, rfl⟩ := ih.1 y
      exact ⟨x + m • x', z + m • z', w, by simp only [map_add, map_nsmul, smul_add]; abel⟩
    · obtain ⟨a, b, x, y, rfl, rfl⟩ := h.2 n x y ⟨_, hs⟩ ⟨_, ht⟩
      simp only [map_add, map_nsmul, d_d, u.comm, zero_add, add_zero, add_sub_add_left_eq_sub, ← smul_sub] at hs ht
      obtain ⟨a', b', v, w, rfl, rfl⟩ := ih.2 n x y ⟨s, hC _ hs⟩ ⟨t, hD _ ht⟩
      refine ⟨a + m • a', b + m • b', v, w, ?_, ?_⟩ <;> simp only [map_add, map_nsmul, smul_add] <;> abel

theorem quasiIsoMod_iff_quasiIso_reduction {s : R →+* S} {s' : R' →+* S'} {t : S →+* S'} {C' : ModuleChainComplex S} {D' : ModuleChainComplex S'} {α : SMap s C C'} {β : SMap s' D D'}
    (u : SMap r C D) (u' : SMap t C' D') (hα : α.IsRed m) (hβ : β.IsRed m) (e : ∀ n x, u'.f n (α.f n x) = β.f n (u.f n x)) :
    u.QuasiIsoMod m ↔ u'.IsSemilinearQuasiIso := by
  rw [semilinear_quasiIso_iff_cone_exact]
  refine and_congr ?_ (forall_congr' fun n => ?_)
  · simp only [(hβ.surj 0).forall, (hα.surj 0).exists, (hβ.surj 1).exists, e, β.comm, ← map_add, hβ.eq_iff]
  · simp only [(hα.surj n).forall, (hβ.surj (n + 1)).forall, (hα.surj (n + 1)).exists, (hβ.surj (n + 1 + 1)).exists, e, α.comm, β.comm,
      ← map_add, hα.eq_iff, hβ.eq_iff, hα.ker, sub_eq_iff_eq_add', exists_and_left, exists_and_right]

end SMap
end ArtinAllFields.GammaSpaceModel.Twist
