import Gln.GaussianModel.ArthurParameters.Tower.Leray
import Gln.GaussianModel.ArthurParameters.Tower.RegularSheaves
import Gln.GaussianModel.ArthurParameters.Tower.ExternalProduct

namespace ArthurParameters

open CategoryTheory RamanujanBound Variety Spectator Function Filter Tower

noncomputable section

variable {k : Type} [Field k] {q : ℕ} {X : Variety k} {𝔏 𝔅 : (base k q).Alg}

namespace Spectator

variable (k) in
def var (l : Fin (q + 1)) : (base k q).A := MvPolynomial.X l

theorem var_mem (l : Fin (q + 1)) (n : ℕ) {j : ℤ} (e : n = j := by omega) : var k l ^ n ∈ (base k q).deg j :=
  Mod.mem_of_eq (base k q).O ((base k q).pow_mem (MvPolynomial.isWeightedHomogeneous_X k (fun _ => (1 : ℤ)) l) n) ((nsmul_one (A := ℤ) n).trans e)

structure Sheaf.Second (N : Sheaf 𝔏) (𝔅 : (base k q).Alg) extends N.Right 𝔅 where
  ρ_algebraMap (a : (base k q).A) (m) : ρ (algebraMap _ _ a) m = a • m

abbrev Sheaf.self (N : Sheaf 𝔏) : N.Second (selfAlg _) where
  ρ := Module.toModuleEnd 𝔏.B (S := (base k q).A) N.mod
  mem := N.mod.smul_mem
  nonneg j h := eq_bot_iff.2 fun (p : MvPolynomial _ k) m => MvPolynomial.ext p 0 fun d => by_contra fun n =>
    h.not_ge ((Finsupp.sum_nonneg fun _ _ => by simp : 0 ≤ Finsupp.weight (fun _ => (1 : ℤ)) d).trans_eq (m n))
  ρ_algebraMap _ _ := rfl

theorem Sheaf.exists_coker {K M : Sheaf 𝔏} (u : K ⟶ M) (h : (base k q).Null (under u).hom.ker) :
    ∃ (N : Sheaf 𝔏) (v : M ⟶ N), Surjective v.hom ∧ Function.Exact u.hom v.hom := by
  have good (j : ℕ) : (Mod.image (under u)).Good (j : ℤ) :=
    Mod.good₃ (f := Mod.incl _ (under u).hom.ker) (g := ⟨(under u).hom.rangeRestrict, (under u).map_mem⟩) Subtype.val_injective
      (by exact LinearMap.exact_iff.2 ((under u).hom.ker_rangeRestrict.trans (Submodule.range_subtype _).symm)) (under u).hom.surjective_rangeRestrict
      ((Mod.good_of_null h).2 (eq_bot_iff.2 fun x m => Subtype.ext ((K.good j).eq_zero m fun a ha => (h x a ha).imp fun _ => congrArg Subtype.val))) (K.good j)
  refine ⟨@Sheaf.mk _ _ _ _ (Mod.coker (under u)) (inferInstanceAs (Module 𝔏.B (M.mod ⧸ u.hom.range)))
    (inferInstanceAs (IsScalarTower (base k q).A 𝔏.B (M.mod ⧸ u.hom.range))) ?_ (fun j => Module.Finite.map (M.mod.deg j) _) fun j =>
    Mod.good₃ (f := Mod.incl _ (under u).hom.range) (g := Mod.toQuot _ _) Subtype.val_injective (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) (good j) (M.good j),
    ⟨u.hom.range.mkQ, fun h => ⟨_, by simpa using h, rfl⟩⟩, u.hom.range.mkQ_surjective, LinearMap.exact_map_mkQ_range u.hom⟩
  rintro i j x _ hx ⟨m, hm, rfl⟩
  exact ⟨_, M.smul_mem hx hm, rfl⟩

end Spectator

namespace Tower

theorem torsion_of_var {M : Type} [AddCommGroup M] [Module (base k q).A M] {m : M} {n : ℕ} (h : ∀ l : Fin (q + 1), var k l ^ n • m = 0) :
    m ∈ (base k q).torsion M := fun _ a =>
  (Ideal.span_le (I := Ideal.radical (LinearMap.toSpanSingleton (base k q).A _ m).ker)).2 (Set.range_subset_iff.2 fun l => ⟨n, h l⟩) (irr_base.le a)

section

variable {ι A B C : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup A] [Module X.A A] [AddCommGroup B] [Module X.A B] [AddCommGroup C] [Module X.A C] {s : X.A}
  {f : ι → A →ₗ[X.A] B} {g : ι → B →ₗ[X.A] C}

def Homotopy (s : X.A) (f : ι → A →ₗ[X.A] B) (g : ι → B →ₗ[X.A] C) : Prop := ∃ (r : ι → B →ₗ[X.A] A) (t : ι → C →ₗ[X.A] B),
  ∑ l, r l ∘ₗ f l = s • .id ∧ (∀ l m, f l ∘ₗ r m + t l ∘ₗ g m = (if l = m then s else 0) • .id) ∧ ∑ l, g l ∘ₗ t l = s • .id

theorem Homotopy.H (h : Homotopy s f g) (i) : Homotopy s (fun l => X.mapH i (f l)) fun l => X.mapH i (g l) := by
  obtain ⟨r, t, a, b, c⟩ := h
  exact ⟨fun l => X.mapH i (r l), fun l => X.mapH i (t l), by simp only [← mapH_comp, ← mapH_sum, ← mapH_add, a, b, c, mapH_smul, mapH_id, implies_true, and_self]⟩

theorem Homotopy.nearly (h : Homotopy s f g) : Nearly s f g := by
  obtain ⟨r, t, a, b, c⟩ := h
  refine ⟨fun x z => by simpa [z] using congr($a x).symm, fun y z => ⟨∑ m, r m (y m), fun l => ?_⟩, fun z => ⟨(t · z), by simpa using congr($c z)⟩⟩
  have e (m : ι) : f l (r m (y m)) + t l (g m (y m)) = (if l = m then s else 0) • y m := congr($(b l m) (y m))
  simpa [Finset.sum_add_distrib, ← map_sum (t l), z] using Fintype.sum_congr _ _ e

end

variable (F : Spectator.Sheaf 𝔏 ⥤ X.Mod) {σ : X.Form} {N : Spectator.Sheaf 𝔏} {M : (X.prod (base k q)).Mod}

structure Splits (σ : X.Form) : Prop where
  additive : F.Additive
  out {K M N} {u : K ⟶ M} {v : M ⟶ N} : Sheaf.Short .univ u v → Injective (F.map u).hom ∧
    ∃ r ∈ (F.obj M).homDeg (F.obj K) σ.deg, ∃ t ∈ (F.obj N).homDeg (F.obj M) σ.deg,
      (∀ m, F.map u (r m) + t (F.map v m) = σ.val • m) ∧ ∀ m, F.map v (t m) = σ.val • m

abbrev twistsOf (N : Spectator.Sheaf 𝔏) : Twists q X := ⟨fun j => F.obj (N.twist j), fun l n a b e => (F.map (N.self.hom a b (var_mem l n))).hom⟩

variable {F}

theorem Splits.mul (h : Splits F σ) (τ : X.Form) : Splits F (σ * τ) := ⟨h.additive, fun s => by
  obtain ⟨i, r, hr, t, ht, a, b⟩ := h.out s
  exact ⟨i, τ.val • r, fun _ _ m => Mod.smul_mem' _ τ.mem (hr _ _ m) (by rw [Form.deg_mul]; abel), τ.val • t,
    fun _ _ m => Mod.smul_mem' _ τ.mem (ht _ _ m) (by rw [Form.deg_mul]; abel), by simp [← smul_add, a, b, mul_comm σ.val, mul_smul]⟩⟩

theorem exists_next (N : Spectator.Sheaf 𝔏) (n : ℕ) : ∃ (N' : Spectator.Sheaf 𝔏) (G : Fin (q + 1) → N.Map N' (-n)), (∀ x, ∑ l, (G l).hom (var k l ^ n • x) = 0) ∧
    (∀ (j : ℤ) (y : _ → N.mod), (∀ l, y l ∈ N.mod.deg (j + n : ℤ)) → ∑ l, (G l).hom (y l) = 0 → ∃ x ∈ N.mod.deg j, ∀ l, var k l ^ n • x = y l) ∧
    ∀ j : ℤ, ∀ z ∈ N'.mod.deg j, ∃ y : _ → N.mod, (∀ l, y l ∈ N.mod.deg (j + n : ℤ)) ∧ ∑ l, (G l).hom (y l) = z := by
  let u : N ⟶ Sheaf.pi fun _ : Fin (q + 1) => N.twist n := Sheaf.lift fun l => ⟨N.self.ρ (var k l ^ n), fun {j _} m =>
    N.mod.smul_mem' (var_mem l n rfl) m (show (n + j : ℤ) = j + 0 + n by omega)⟩
  obtain ⟨N', v, onto, exact⟩ := Sheaf.exists_coker u fun x => torsion_of_var (n := n) fun l => Subtype.ext (congrFun x.2 l)
  have sum (y : Fin (q + 1) → N.mod) : ∑ l, (Sheaf.single _ l ≫ v).hom (y l) = v.hom y := by
    simpa [Preadditive.sum_comp] using congr(($(Sheaf.total fun _ : Fin (q + 1) => N.twist n) ≫ v).hom y)
  refine ⟨N', fun l => ⟨(Sheaf.single _ l ≫ v).hom, fun {j _} m => Sheaf.hom_mem (Sheaf.single _ l ≫ v) (Mod.mem_of_eq N.mod m (show j = j + -n + n by omega))⟩,
    fun x => (sum _).trans (exact.apply_apply_eq_zero x), fun j y m z => ?_, fun j z m => ?_⟩
  · exact (Mod.exists_preimage (Sheaf.under u) (g := j) (fun l _ => m l) ((exact y).1 ((sum y).symm.trans z))).imp fun _ => .imp_right congrFun
  · exact (Mod.exists_preimage (Sheaf.under v) m (onto z)).imp fun y => .imp (· · trivial) (sum y).trans

theorem Splits.homotopy (h : Splits F σ) {A B C : Spectator.Sheaf 𝔏} {f : Fin (q + 1) → (A ⟶ B)} {g : Fin (q + 1) → (B ⟶ C)}
    (s : Sheaf.Short .univ (Sheaf.lift f) (∑ l, Sheaf.proj (fun _ => B) l ≫ g l)) : Homotopy σ.val (fun l => (F.map (f l)).hom) fun l => (F.map (g l)).hom := by
  have := h.additive
  have comp {A B C : Spectator.Sheaf 𝔏} (u : A ⟶ B) (v : B ⟶ C) x : (F.map v).hom ((F.map u).hom x) = (F.map (u ≫ v)).hom x := by simp
  have sum {A B : Spectator.Sheaf 𝔏} (u : Fin (q + 1) → (A ⟶ B)) x : ∑ l, (F.map (u l)).hom x = (F.map (∑ l, u l)).hom x := by simp
  let S (_ : Fin (q + 1)) := B
  obtain ⟨inj, r, -, t, -, a, b⟩ := h.out s
  refine ⟨fun l => r ∘ₗ (F.map (Sheaf.single S l)).hom, fun l => (F.map (Sheaf.proj S l)).hom ∘ₗ t, ?_, fun l m => ?_, ?_⟩
  all_goals ext x; simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, comp]
  · have : ∑ l, f l ≫ Sheaf.single S l = Sheaf.lift f := (Preadditive.comp_sum _ (Sheaf.lift f) _).symm.trans ((_ ≫= Sheaf.total S).trans (Category.comp_id _))
    rw [← map_sum, sum, this, ← inj.eq_iff, map_smul, ← a, comp _ (∑ _, _), s.zero]; simp
  · have : Sheaf.single S m ≫ ∑ l, Sheaf.proj S l ≫ g l = g m := by
      rw [Preadditive.comp_sum, Fintype.sum_eq_single m fun l n => by rw [reassoc_of% Sheaf.single_proj_of_ne S n, Limits.zero_comp], Sheaf.single_proj_assoc]
    have e := congrArg (F.map (Sheaf.proj S l)).hom (a ((F.map (Sheaf.single S m)).hom x))
    rw [map_add, map_smul, comp, comp, comp, this] at e
    obtain rfl | ne := eq_or_ne l m
    exacts [e.trans (by rw [Sheaf.single_proj]; simp), e.trans (by rw [Sheaf.single_proj_of_ne S ne]; simp [ne])]
  · rw [sum, b]

variable (𝔏 σ) in
theorem closed : Closed σ.val fun a : {F : Spectator.Sheaf 𝔏 ⥤ X.Mod // Splits F σ} × Spectator.Sheaf 𝔏 => twistsOf a.1.1 a.2 := by
  rintro ⟨⟨F, h⟩, N⟩ n
  have := h.additive
  obtain ⟨N', G, zero, exact, onto⟩ := exists_next N n
  have comp {A B C : Spectator.Sheaf 𝔏} (u : A ⟶ B) (v : B ⟶ C) x : (F.map v).hom ((F.map u).hom x) = (F.map (u ≫ v)).hom x := by simp
  have sum {A B : Spectator.Sheaf 𝔏} (u : Fin (q + 1) → (A ⟶ B)) x : ∑ l, (F.map (u l)).hom x = (F.map (∑ l, u l)).hom x := by simp
  refine ⟨⟨⟨F, h⟩, N'⟩, fun j l => (F.map ((G l).twist (j + n) j)).hom, fun j l l' m x => ?_, fun j => ⟨fun x => ?_, ?_⟩⟩
  · dsimp only [twistsOf]
    rw [comp, comp]
    congr 3
    exact Spectator.Sheaf.hom_ext fun y => (G l).hom.map_smul_of_tower (var k l' ^ m) y
  · simp only [comp, sum]
    exact (congrArg (fun u => (F.map u).hom x) (Spectator.Sheaf.hom_ext (g := 0) fun y => by rw [Sheaf.sum_hom, LinearMap.sum_apply]; exact zero y)).trans (by simp)
  let f (l : Fin (q + 1)) : N.twist j ⟶ N.twist (j + n) := N.self.hom j (j + n) (var_mem l n)
  let g l : N.twist (j + n) ⟶ N'.twist j := (G l).twist (j + n) j
  suffices Homotopy σ.val (fun l => (F.map (f l)).hom) fun l => (F.map (g l)).hom from ⟨this.nearly, fun i => (this.H i).nearly⟩
  have val y : (∑ l, Sheaf.proj (fun _ => N.twist (j + n)) l ≫ g l).hom y = ∑ l, (G l).hom (y l) := by rw [Sheaf.sum_hom, LinearMap.sum_apply]; rfl
  refine h.homotopy ⟨⟨Spectator.Sheaf.hom_ext fun x => (val _).trans (zero x), fun i _ x m z => (N.good (i + j)).eq_zero m (torsion_of_var (congrFun z)),
    fun i _ y m z => ?_⟩, fun i _ z m => ?_⟩
  · obtain ⟨x, d, e⟩ := exact (i + j) y (fun l => Mod.mem_of_eq N.mod (m l trivial) (add_assoc (G := ℤ) i j n).symm) ((val y).symm.trans z)
    exact ⟨x, d, funext e⟩
  · obtain ⟨y, d, e⟩ := onto (i + j) z m
    exact ⟨y, fun l _ => Mod.mem_of_eq N.mod (d l) (add_assoc (G := ℤ) i j n), (val y).trans e⟩

variable (F N M) in
structure Slices where
  of (j : ℕ) : F.obj (N.twist j) →ₛₗ[(X.fst (base k q)).ring] M
  bij (j : ℕ) (g) : Set.BijOn (of j) ((F.obj (N.twist j)).deg g) (M.deg (g, (j : ℤ)))
  mul (a b : ℕ) {y} (h : y ∈ (base k q).deg (b - a : ℤ)) (x) : of b (F.map (N.self.hom a b h) x) = (X.snd _).ring y • of a x

theorem Slices.exists_iso (S : Slices F N M) (j : ℕ) : ∃ e : F.obj (N.twist j) ≅ slice M j, ∀ x, inc M j (e.hom x) = S.of j x :=
  ⟨(X.fst _).isoPushOf (M.twist (0, (j : ℤ))) _ (S.of j) fun g => by convert S.bij j g using 2; exact congrArg M.deg (Prod.fst_add_snd ((g, j) : X.G × ℤ)),
    (X.fst _).fromPush_isoPushOf (M.twist (0, (j : ℤ))) _ _ _⟩

theorem Slices.isTotal (S : Slices F N M) (s : X.A) : IsTotal (s ^ 0) (twistsOf F N) M := by
  choose e h using S.exists_iso
  refine ⟨fun j => (e j).inv.hom, fun j => ⟨fun x z => by simpa using congrArg (e j).hom.hom z, fun y => ⟨(e j).hom y, by simp⟩⟩, fun l n a b w x => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ y, (e a).hom y = x := ⟨(e a).inv x, by simp⟩
  have : Tower.mul M l n (congrArg Nat.cast w) ((e a).hom x) = (e b).hom ((twistsOf F N).mul l n w x) := inc_injective _ _ (by rw [inc_mul, h, h, S.mul, map_pow]; rfl)
  rw [this]; simp

variable (𝔏 σ) in
theorem exists_leray (i : ℕ) : ∃ e : ℕ, ∀ {F : Spectator.Sheaf 𝔏 ⥤ X.Mod}, Splits F σ → ∀ {N M} (S : Slices F N M) (j : ℕ),
    (∀ x, (X.fst _).mapH i (S.of j) x = 0 → σ.val ^ e • x = 0) ∧ ∀ g, ∀ c ∈ (M.H i).deg (g, (j : ℤ)),
      ∃ x ∈ ((F.obj (N.twist j)).H i).deg (e • σ.deg + g), (X.fst _).mapH i (S.of j) x = (X.fst (base k q)).ring (σ.val ^ e) • c := by
  obtain ⟨⟨a, inj⟩, b, surj⟩ := And.intro ((closed 𝔏 σ).exists_inj 0) ((closed 𝔏 σ).exists_surj i 0)
  refine ⟨a + b, fun {F} h N M S j => ?_⟩
  obtain ⟨e, he⟩ := S.exists_iso j
  have key x : edge M j i (X.mapH i e.hom.hom x) = (X.fst _).mapH i (S.of j) x := (Map.mapH_natural _ _ _ _ .id he x).trans (by simp)
  refine ⟨fun x z => ?_, fun g c m => ?_⟩
  · have := inj (a := ⟨⟨F, h⟩, N⟩) (S.isTotal _) j i _ ((key x).trans z)
    rw [← map_smul] at this
    rw [add_comm, pow_add, mul_smul, (X.congrH i (Mod.equiv e)).map_eq_zero_iff.1 this, smul_zero]
  obtain ⟨y, hy, rfl⟩ := (inc_bijOn (M.H i) j g).surjOn m
  obtain ⟨x, w⟩ := surj (a := ⟨⟨F, h⟩, N⟩) (S.isTotal _) j (σ.val ^ a • y)
  obtain ⟨x, rfl⟩ := (X.congrH i (Mod.equiv e)).surjective x
  obtain ⟨θ, hθ⟩ := exists_toSlice (A := (slice M j).H i) (N := M.H i) (edge M j i) fun _ _ => edge_mem M
  rw [smul_smul, ← pow_add, add_comm b] at w
  obtain ⟨x, hx, w⟩ := Mod.exists_preimage (Mod.mapH e.hom i ≫ θ) ((slice _ _).smul_mem (X.pow_mem σ.mem (a + b)) hy) ⟨x, inc_injective _ _ ((hθ _).trans w)⟩
  exact ⟨x, hx, (key x).symm.trans ((hθ _).symm.trans ((congrArg (inc (M.H i) j) w).trans (LinearMap.map_smulₛₗ ..)))⟩

theorem Slices.good (S : Slices F N M) (h : Splits F 1) {j : ℕ} {g} (good : (F.obj (N.twist j)).Good g) : M.Good (g, (j : ℤ)) := by
  have key i := (exists_leray 𝔏 1 i).choose_spec h S j
  simp only [Form.val_one, Form.deg_one, one_pow, one_smul, smul_zero, zero_add, map_one] at key
  refine .of (fun m d t => ?_) (fun c d => ?_) fun i => eq_bot_iff.2 fun c d => ?_
  · obtain ⟨x, e, rfl⟩ := (S.bij j g).surjOn d
    rw [good.eq_zero e (toH_eq_zero.1 ((key 0).1 _ (by rwa [Map.mapH_toH, toH_eq_zero]))), map_zero]
  · obtain ⟨x, e, rfl⟩ := (key 0).2 g c d
    obtain ⟨m, -, rfl⟩ := good.exists e
    exact ⟨_, (Map.mapH_toH ..).symm⟩
  · obtain ⟨x, e, rfl⟩ := (key _).2 g c d
    exact (congrArg _ ((good.higher i).le e : x = 0)).trans (map_zero _)

end Tower

end

end ArthurParameters
