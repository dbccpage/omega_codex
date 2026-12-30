import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Flatness.FiniteOperatorAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Flatness.RankOneProjector
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ConstituentModules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModuleAnnihilators.PrimeIdeals
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.LongExactSequences
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FlatPurity
open CategoryTheory Function ArtinAllFields.OperatorCalculus IsLocalRing ModuleAnnihilators
variable {T R k A L H : Type} {Ω : Type*} [CommRing T] [CommRing R] [Field k] [Ring A] [Algebra T A] [Ring Ω] {x : T →+* R}

def var (l : L) : Pol T L := .single (.of l) 1

@[simp] theorem ev_var {B : Type} [Ring B] [Algebra R B] (g : T →+* R) (ρ : L → B) (l) : ev g ρ (var l) = ρ l := by simp [var, ev_single]
@[simp] theorem evalAlgHom_var (ρ : L → A) (l) : evA T ρ (var l) = ρ l := ev_var _ _ _

theorem pol_ind {P : Pol T L → Prop} (alg : ∀ r : T, P (r • 1)) (letter : ∀ l, P (var l)) (add : ∀ a b, P a → P b → P (a + b))
    (mul : ∀ a b, P a → P b → P (a * b)) (f) : P f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simpa using alg 0
  | add a b i j => exact add a b i j
  | single w r => induction w using FreeMonoid.recOn
                  · simpa [MonoidAlgebra.one_def] using alg r
                  · rename_i l w ih; simpa [var] using mul _ _ (letter l) ih

theorem mem_span {op : Ω →+* A} {P : Subring Ω} {a} (m : a ∈ Algebra.adjoin T (op '' P)) : a ∈ Submodule.span T (op '' P) := by
  rwa [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, show op '' P = (P.map op).toSubmonoid from rfl, Submonoid.closure_eq] at m

variable (T Ω L H) in
structure Sys where
  Y : ArtinAllFields.OperatorCalculus.Cx T
  j : ℤ
  op : Ω →+* End Y
  ops : L → Ω
  ϑ : L → T
  hk : H → L

namespace Sys
variable (𝔖 : Sys T L H Ω) (J : Ideal T) (w : T) (x₀ : T →+* k) (val₀ : Ω → k)

abbrev ρ : Pol T L →ₐ[T] End 𝔖.Y := evA T fun l => 𝔖.op (𝔖.ops l)
abbrev θ : Pol T L →ₐ[T] T := evA T 𝔖.ϑ
def h (i : H) : End 𝔖.Y := 𝔖.op (𝔖.ops (𝔖.hk i)) - 𝔖.ϑ (𝔖.hk i) • 1
def all : Subalgebra T (End 𝔖.Y) := Algebra.adjoin T (𝔖.op '' (⊤ : Subring Ω))
def E : Subalgebra T (End 𝔖.Y) := 𝔖.all ⊓ (Subalgebra.centralizer T (Set.range fun i => Mod.clHom (𝔖.h i))).comap Mod.clHom

section
variable (x) (val : Ω → R)
def Eigen : Prop := ∀ i U, val (U * 𝔖.ops (𝔖.hk i)) = x (𝔖.ϑ (𝔖.hk i)) * val U ∧ val (𝔖.ops (𝔖.hk i) * U) = x (𝔖.ϑ (𝔖.hk i)) * val U
def Has : Prop := 𝔖.Eigen x val ∧ ∃ c : Vec ((tens x).cx.obj 𝔖.Y) 𝔖.j, val = coef c ∘ 𝔖.op
def HasProjectorEigenvector : Prop := 𝔖.Eigen x val ∧ ∃ (c : Vec ((tens x).cx.obj 𝔖.Y) 𝔖.j) (e : _), IsProjectorUpToUnit c (𝔖.ρ e) ∧ val = coef c ∘ 𝔖.op
def _root_.ArtinAllFields.EF.RankInduction₂.Purity₃.FlatPurity.Above [IsLocalRing R] : Prop := ∃ ψ : k →+* ResidueField R, (∀ r, residue R (x r) = ψ (x₀ r)) ∧ ∀ U, residue R (val U) = ψ (val₀ U)
end

structure Ok : Prop where
  perf : ∃ u, IsUnit u ∧ Sh.Perf u 𝔖.Y
  bd : ∃ b, ∀ i > b, Subsingleton (𝔖.Y.X i)
  normal : Normal J
  at₀ : At J x₀
  nat : ∀ n : ℕ, n ≠ 0 → IsUnit (n : T)
  comm : ∀ l, 𝔖.op (𝔖.ops l) ∈ 𝔖.E
  on₀ : 𝔖.HasProjectorEigenvector x₀ val₀
  char : ∀ U l, val₀ (U * 𝔖.ops l) = val₀ U * x₀ (𝔖.ϑ l)
  simple : ∀ {R : Type} [CommRing R] [IsLocalRing R] {x : T →+* R} {val}, IsArtinianRing R → At J x → x w = 0 → 𝔖.Has x val → Above x x₀ val₀ val → J ≤ RingHom.ker x
  alone : ∀ M : GeometricPointModule T L, M.Simple → M.g w = 0 → (∀ i, M.ρ (𝔖.hk i) = M.g (𝔖.ϑ (𝔖.hk i)) • 1) →
    Sub ((tens M.g).cx.obj 𝔖.Y) (fun l => (tens M.g).cx.map (𝔖.op (𝔖.ops l))) M.ρ → (∃ f ∈ M.ker, IsUnit (𝔖.θ f)) ∨ J ≤ RingHom.ker M.g ∧ ∀ l, M.ρ l = M.g (𝔖.ϑ l) • 1

variable {𝔖 J w x₀ val₀}

theorem op_all (U) : 𝔖.op U ∈ 𝔖.all := Algebra.subset_adjoin ⟨U, trivial, rfl⟩

theorem op_mem {U} (c : ∀ i, Htpy (𝔖.op (U * 𝔖.ops (𝔖.hk i))) (𝔖.op (𝔖.ops (𝔖.hk i) * U))) : 𝔖.op U ∈ 𝔖.E := by
  refine ⟨op_all U, ?_⟩
  rintro _ ⟨i, rfl⟩
  have : Mod.clHom (𝔖.op _) = Mod.clHom (𝔖.op _) := Mod.cl_eq.2 (c i)
  simp only [map_mul] at this
  change Mod.clHom (𝔖.h i) * Mod.clHom (𝔖.op U) = Mod.clHom (𝔖.op U) * Mod.clHom (𝔖.h i)
  simp only [h, map_sub, map_smul, map_one, sub_mul, mul_sub, this, smul_one_mul, mul_smul_one]

theorem all_zero (V : End 𝔖.Y →ₛₗ[x] R) (z : ∀ U, V (𝔖.op U) = 0) {a} (m : a ∈ 𝔖.all) : V a = 0 :=
  (Submodule.span_le (p := LinearMap.ker V)).2 (Set.image_subset_iff.2 fun U _ => z U) (mem_span m)

theorem eigen_iff (V : End 𝔖.Y →ₛₗ[x] R) : 𝔖.Eigen x (V ∘ 𝔖.op) ↔ ∀ i, ∀ a ∈ 𝔖.all, V (a * 𝔖.h i) = 0 ∧ V (𝔖.h i * a) = 0 := by
  trans ∀ i U, V (𝔖.op U * 𝔖.h i) = 0 ∧ V (𝔖.h i * 𝔖.op U) = 0
  · simp only [Eigen, h, Function.comp_apply, map_mul, mul_sub, sub_mul, map_sub, sub_eq_zero, smul_one_mul, mul_smul_one, map_smulₛₗ, smul_eq_mul]
  · exact ⟨fun e i a m => ⟨all_zero (V.comp (.mulRight T (𝔖.h i))) (fun U => (e i U).1) m, all_zero (V.comp (.mulLeft T (𝔖.h i))) (fun U => (e i U).2) m⟩,
      fun e i U => e i _ (op_all U)⟩

theorem null_comm {a} (m : a ∈ 𝔖.E) (i) (b c : End 𝔖.Y) : RankAt x (b * 𝔖.h i * a * c - b * a * 𝔖.h i * c : End 𝔖.Y) 𝔖.j 0 := by
  have : Mod.clHom (𝔖.h i) * Mod.clHom a = Mod.clHom a * Mod.clHom (𝔖.h i) := m.2 _ ⟨i, rfl⟩
  have : Mod.clHom (b * 𝔖.h i * a * c) = Mod.clHom (b * a * 𝔖.h i * c) := by simp only [map_mul, mul_assoc (Mod.clHom b), this]
  exact (Mod.cl_eq.1 this).null _ _

theorem coef_comm (v : Vec ((tens x).cx.obj 𝔖.Y) 𝔖.j) {a} (m : a ∈ 𝔖.E) (i b) :
    coef v (b * 𝔖.h i * a) = coef v (b * a * 𝔖.h i) ∧ coef v (𝔖.h i * a * b) = coef v (a * 𝔖.h i * b) := by
  simpa only [map_sub, sub_eq_zero, mul_one, one_mul] using And.intro (coef_null v (null_comm m i b 1)) (coef_null v (null_comm m i 1 b))

theorem h_eq (i) : 𝔖.ρ (var (𝔖.hk i) - 𝔖.ϑ (𝔖.hk i) • 1) = 𝔖.h i := by simp only [h, map_sub, map_smul, map_one, evalAlgHom_var]

namespace Ok
variable (ok : 𝔖.Ok J w x₀ val₀)
include ok

theorem ρ_mem (f) : 𝔖.ρ f ∈ 𝔖.E := pol_ind (P := (· ∈ 𝔖.E.comap 𝔖.ρ)) (Subalgebra.smul_mem _ (one_mem _))
  (fun l => by rw [Subalgebra.mem_comap, evalAlgHom_var]; exact ok.comm l) (fun _ _ => add_mem) (fun _ _ => mul_mem) f

def ρ : Pol T L →ₐ[T] 𝔖.E := 𝔖.ρ.codRestrict _ ok.ρ_mem

theorem coef_ρ {c : Vec ((tens x₀).cx.obj 𝔖.Y) 𝔖.j} (e : val₀ = coef c ∘ 𝔖.op) (f) : coef c (𝔖.ρ f) = x₀ (𝔖.θ f) := by
  suffices ∀ a ∈ 𝔖.all, coef c (a * 𝔖.ρ f) = x₀ (𝔖.θ f) * coef c a by simpa only [coef_one, one_mul, mul_one] using this 1 (one_mem _)
  induction f using pol_ind with intro a m
  | alg r => rw [map_smul, map_smul, map_one, map_one, mul_smul_one, map_smulₛₗ]; simp
  | letter l =>
    refine sub_eq_zero.1 (all_zero ((coef c).comp (.mulRight T (𝔖.ρ (var l))) - x₀ (𝔖.θ (var l)) • coef c) (fun U => sub_eq_zero.2 ?_) m)
    change coef c (𝔖.op U * _) = _ * coef c _
    simpa only [e, Function.comp_apply, map_mul, evalAlgHom_var] using (ok.char U l).trans (mul_comm _ _)
  | add f g i j => simp only [map_add, mul_add, add_mul, i a m, j a m]
  | mul f g i j => simp only [map_mul, ← mul_assoc]; rw [j _ (mul_mem m (ok.ρ_mem f).1), i a m]; ring

variable [IsNoetherianRing T]
section
variable (q : 𝔖.E →ₐ[T] A) (nul : ∀ a : 𝔖.E, RankAt (.id T) a.1 𝔖.j 0 → q a = 0) (hh : ∀ i (a : 𝔖.E), a.1 = 𝔖.h i → q a = 0)
include nul hh

theorem support [Module.Finite T A] : ∃ f, 𝔖.θ f = 1 ∧ ∀ y z, 𝔖.θ z ∈ J → ∃ (n : ℕ) (b : A), q (ok.ρ (y * f * z)) ^ n = w • b := by
  obtain ⟨Q, _, _, π, su, kπ⟩ := exists_mod A w
  have := Module.Finite.of_surjective π.toLinearMap su
  let φ := π.comp (q.comp ok.ρ)
  have : Module.Finite T (_ ⧸ RingHom.ker φ) := .of_injective (Ideal.kerLiftAlg φ).toLinearMap (Ideal.kerLiftAlg_injective φ)
  simp only [← kπ, ← map_pow]
  by_contra n
  obtain ⟨N, le, _, n, pr⟩ := exists_prime (RingHom.ker φ) (fun I => ∃ f, 𝔖.θ f = 1 ∧ ∀ y z, 𝔖.θ z ∈ J → ∃ n : ℕ, (y * f * z) ^ n ∈ I) (by
    rintro I I' K ⟨f, o, a⟩ ⟨f', o', a'⟩ m
    refine ⟨f * f', by simp [o, o'], fun y z mz => ?_⟩
    obtain ⟨⟨i, a⟩, i', a'⟩ := And.intro (a y (f' * z) (by simpa [o'])) (a' (y * f) z mz)
    exact ⟨i + i', by simpa only [pow_add, mul_assoc] using m _ a _ a'⟩) n
  have : Module.Finite T (_ ⧸ N) := .of_surjective (Ideal.Quotient.factorₐ T le).toLinearMap (Ideal.Quotient.factor_surjective le)
  have no (f) (m : f ∈ N) (u : IsUnit (𝔖.θ f)) : False := let ⟨c, e⟩ := u.exists_left_inv
    n ⟨c • f, by simpa, fun y z _ => ⟨1, by rw [pow_one]; exact N.mul_mem_right _ (N.mul_mem_left _ (N.smul_of_tower_mem c m))⟩⟩
  obtain ⟨M, s, rfl⟩ := exists_simple_module_ker_eq N pr fun i m => by_contra fun z => no _ m (by simpa using ok.nat i z)
  have kill (f) (z : q (ok.ρ f) = 0) : ev M.g M.ρ f = 0 := le ((congrArg π z).trans (map_zero π))
  obtain ⟨u, hu, r, B⟩ := ok.perf
  refine (ok.alone M s ?_ (fun i => ?_) ((sub_iff ⟨r, B⟩ ok.bd _ s (hu.map _).ne_zero).2 fun f z => by_contra fun m => ?_)).elim
    (fun ⟨f, m, u⟩ => no f m u) fun ⟨l, e⟩ => n ⟨1, map_one _, fun y z m => ⟨1, ?_⟩⟩
  · exact alg_mem.1 (le ((kπ _).2 ⟨1, ((q.comp ok.ρ).commutes w).trans (Algebra.algebraMap_eq_smul_one w)⟩))
  · simpa [ev_smul, sub_eq_zero] using kill _ (hh i _ (h_eq i))
  · obtain ⟨y, ny⟩ := exists_not_nil s m
    obtain ⟨i, g⟩ := ghost 𝔖.j B hu ok.bd (f := 𝔖.ρ (y * f)) fun i => by
      obtain ⟨e, z⟩ := z i
      rw [map_mul]
      exact (HomologicalComplex.homologyMap_comp (𝔖.ρ f) (𝔖.ρ y) i).trans ((eq_whisker ((hu.pow e).smul_eq_zero.1 z) _).trans Limits.zero_comp)
    exact ny ⟨i, by rw [← map_pow] at g ⊢; exact kill _ (nul _ g)⟩
  · have (f : Pol T L) : ev M.g M.ρ f = M.g (𝔖.θ f) • 1 := by
      induction f using pol_ind with
      | alg r => simp [ev_smul]
      | letter l => simp [e]
      | add f g i j => simp [i, j, add_smul]
      | mul f g i j => simp only [map_mul, i, j, smul_one_mul, mul_smul]
    simp [this z, show M.g _ = 0 from l m]

theorem generic [pr : J.IsPrime] {c : Vec ((tens x₀).cx.obj 𝔖.Y) 𝔖.j} {e} (pj : IsProjectorUpToUnit c (𝔖.ρ e)) (ev₀ : val₀ = coef c ∘ 𝔖.op) (n : ℕ) : ∃ u, 𝔖.θ u ∉ J ∧
    ∀ a : 𝔖.E, coef c a.1 = 0 → ∃ s ∉ J, s • q (ok.ρ u * a * ok.ρ u) ∈ (Ideal.span {w} ⊔ J ^ n) • (⊤ : Submodule T A) := by
  have addS {X : Type} [AddCommGroup X] [Module T X] {N : Submodule T X} (a b : X) : (∃ s ∉ J, s • a ∈ N) → (∃ s ∉ J, s • b ∈ N) → ∃ s ∉ J, s • (a + b) ∈ N :=
    fun ⟨s, i, a⟩ ⟨t, j, b⟩ => ⟨_, pr.mul_notMem i j, by convert add_mem (N.smul_mem t a) (N.smul_mem s b) using 1; module⟩
  let 𝔐 : Submodule T A := ⟨⟨⟨{a | ∃ s ∉ J, s • a ∈ (Ideal.span {w} ⊔ J ^ n) • (⊤ : Submodule T A)}, addS _ _⟩, 1, J.one_notMem, by simp⟩,
    fun r a ⟨s, i, m⟩ => ⟨s, i, by rw [smul_comm]; exact Submodule.smul_mem _ r m⟩⟩
  have sat {s : T} {a} (i : s ∉ J) : s • a ∈ 𝔐 → a ∈ 𝔐 := fun ⟨t, j, m⟩ => ⟨_, pr.mul_notMem j i, by rwa [mul_smul]⟩
  obtain ⟨u, hu, r, B⟩ := ok.perf
  obtain ⟨X, _, _, _, Ψ, inj, test⟩ := exists_test 𝔖.j B hu ok.bd
  obtain ⟨K, ar⟩ := J.exists_pow_inf_eq_pow_smul (.map (Ψ ∘ₗ 𝔖.E.val.toLinearMap) ⊤)
  obtain ⟨R, _, _, _, x, ax, kx⟩ := exists_at (Ideal.pow_le_self (I := J) (n := n + 1 + K) (by omega))
  have AR (a : 𝔖.E) (z : RankAt x a.1 𝔖.j 0) : q a ∈ 𝔐 := by
    obtain ⟨s, i, m⟩ := test z
    obtain ⟨t, j, m⟩ := Submodule.smul_induction_on (p := fun y => ∃ t ∉ J, t • y ∈ J ^ (n + 1 + K) • (⊤ : Submodule T X)) m
      (fun r m y _ => ((kx r).1 m).imp fun t m => ⟨m.1, by rw [smul_smul]; exact Submodule.smul_mem_smul m.2 trivial⟩) addS
    rw [smul_smul, ← map_smul] at m
    have := Submodule.smul_mono (Ideal.pow_le_pow_right (m := n) (by omega)) inf_le_right ((ar (n + 1 + K) (by omega)).le ⟨m, (t * s) • a, trivial, rfl⟩)
    rw [← Submodule.map_smul''] at this
    obtain ⟨b, m, e⟩ := this
    have := nul (b - (t * s) • a) (inj _ ((Ψ.map_sub _ _).trans (sub_eq_zero.2 e)))
    rw [map_sub, sub_eq_zero, map_smul] at this
    exact ⟨_, pr.mul_notMem j (ax.unit.1 i), by rw [← this]; exact Submodule.smul_mono_left le_sup_right (Mod.Sm.map m q.toLinearMap)⟩
  obtain ⟨d, i, Z, μ, ud, eZ, one, ex⟩ := exists_line ((pj.cuts (fun y => by simpa only [Ne, ok.at₀.zero] using ok.at₀.surj y) B hu ok.bd).of_ker (y := x)
    (fun a z => ⟨_, (map_pow x a _).symm.trans ((kx _).2 ⟨1, J.one_notMem, Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (ok.at₀.zero.1 z) _)⟩)⟩)
    fun a u => ax.unit.2 (ok.at₀.unit.1 u))
  obtain ⟨γ, nγ, th⟩ : ∃ γ ≠ 0, ∀ a, coef c (Z * a) = γ * coef c a ∧ coef c (a * Z) = γ * coef c a := by
    rw [eZ]; clear eZ
    induction i with
    | zero => exact ⟨x₀ d, (ok.at₀.unit.2 (ax.unit.1 ud)).ne_zero, fun a => by simp only [pow_zero, smul_one_mul, mul_smul_one, map_smulₛₗ, smul_eq_mul, and_self]⟩
    | succ i ih =>
      obtain ⟨γ, nγ, th⟩ := ih
      refine ⟨_, mul_ne_zero nγ pj.thin.1.ne_zero, fun a => ?_⟩
      rw [pow_succ, ← smul_mul_assoc, mul_assoc, (th _).1, (pj.thin.2 _).1, ← mul_assoc a, (pj.thin.2 _).2, (th _).2]; constructor <;> ring
  have cZ : coef c Z = γ := by simpa only [coef_one, mul_one] using (th 1).1
  have res (a) : x₀ (μ a) = γ * coef c a := by
    have := coef_null c ((one a).of_ker (fun r z => let ⟨s, i, m⟩ := (kx r).1 z; ok.at₀.zero.2 ((pr.mem_or_mem (Ideal.pow_le_self (by omega) m)).resolve_left i))
      fun a u => ok.at₀.unit.2 (ax.unit.1 u))
    rw [map_sub, (th _).2, (th _).1, map_smulₛₗ, cZ, smul_eq_mul] at this
    exact mul_left_cancel₀ nγ (by linear_combination -this)
  rw [← map_pow, ← map_smul] at eZ
  generalize d • e ^ i = f at eZ
  subst eZ
  let 𝔟 : Ideal T := 𝔐.comap (LinearMap.toSpanSingleton T A (q (ok.ρ f)))
  have mem {r} : r ∈ 𝔟 ↔ q (r • ok.ρ f) ∈ 𝔐 := by rw [map_smul]; rfl
  suffices J ≤ 𝔟 by
    refine ⟨f, by rwa [← ok.at₀.zero, ← ok.coef_ρ ev₀, cZ], fun a z => (𝔐.sub_mem_iff_left (mem.1 (@this (μ a.1) (ok.at₀.zero.1 (by rw [res, z, mul_zero]))))).1 ?_⟩
    rw [← map_sub]; exact AR _ (one a.1)
  by_cases le : 𝔟 ≤ J; swap
  · obtain ⟨s, m, i⟩ := SetLike.not_le_iff_exists.1 le
    exact fun r _ => 𝔐.smul_mem r (sat i m)
  obtain ⟨S, _, _, _, y, ay, ky⟩ := exists_at le
  have zy {r} (m : r ∈ 𝔟) : y r = 0 := (ky r).2 ⟨1, J.one_notMem, by rwa [one_mul]⟩
  have zw {r} (m : r ∈ Ideal.span {w} ⊔ J ^ n) : y r = 0 := zy ⟨1, J.one_notMem, by rw [one_smul]; exact Submodule.smul_mem_smul m trivial⟩
  have r₁ : x₀ (μ 1) = γ := by rw [res, coef_one, mul_one]
  obtain ⟨v, hv⟩ := (ay.unit (r := μ 1) |>.2 (by rwa [← ok.at₀.zero, r₁])).exists_left_inv
  obtain ⟨c', ec⟩ := ex y v (fun r z => zy (mem.2 (AR _ z))) hv
  refine (ok.simple (ay.artinian fun r m => ⟨n, (map_pow ..).symm.trans (zw (Ideal.mem_sup_right (Ideal.pow_mem_pow m n)))⟩) ay
    (zw (Ideal.mem_sup_left (Ideal.mem_span_singleton_self w))) ⟨(eigen_iff _).2 fun i a _ => ?_, c', rfl⟩ ?_).trans fun r z => ?_
  · have key (b) (z : RankAt x (𝔖.ρ f * b * 𝔖.ρ f - μ a • (𝔖.ρ f * 𝔖.h i) : End 𝔖.Y) 𝔖.j 0) : coef c' b = 0 := by
      have := AR (μ b • ok.ρ f - μ a • (ok.ρ f * ⟨𝔖.h i, h_eq (𝔖 := 𝔖) i ▸ ok.ρ_mem _⟩)) (RieszCalculus.of_eq (z.add ((one b).smul (-1)))
        (show 𝔖.ρ f * b * 𝔖.ρ f - μ a • (𝔖.ρ f * 𝔖.h i) + (-1 : T) • (𝔖.ρ f * b * 𝔖.ρ f - μ b • 𝔖.ρ f) = μ b • 𝔖.ρ f - μ a • (𝔖.ρ f * 𝔖.h i) by module))
      rw [map_sub, map_smul q (μ a), map_mul, hh i ⟨𝔖.h i, _⟩ rfl, mul_zero, smul_zero, sub_zero] at this
      rw [ec, zy (mem.2 this), mul_zero]
    obtain ⟨Q, _, _, ν, -, kν⟩ := exists_quot T (fun f : End 𝔖.Y => RankAt x f 𝔖.j 0) (null_of_eq (f := 0) ⟨0, 0, by simp⟩) (fun _ _ a b => a.add b)
      fun _ b z => ⟨z.postcomp b, z.precomp b⟩
    have cm := (kν _).2 (null_comm (ok.ρ_mem f) i 1 1)
    have o := (kν _).2 (one a)
    constructor <;> refine key _ ((kν _).1 ?_) <;> simp only [map_sub, map_mul, map_smul, sub_eq_zero, one_mul, mul_one, ← mul_assoc] at cm o ⊢
    · rw [mul_assoc, cm, ← mul_assoc, o, smul_mul_assoc]
    · rw [← cm, ← mul_smul_comm, ← o]; simp only [mul_assoc]
  · obtain ⟨ψ, e⟩ := ok.at₀.lift ((residue S).comp y) (fun r z => (residue_eq_zero_iff _).2 fun u => ay.unit.1 u (ok.at₀.zero.1 z)) fun r i => (ay.unit.2 i).map (residue S)
    have e (r) : residue S (y r) = ψ (x₀ r) := RingHom.congr_fun e.symm r
    refine ⟨ψ, e, fun U => ?_⟩
    have := congrArg (residue S) hv
    rw [map_mul, e, r₁, map_one] at this
    rw [Function.comp_apply, ec, map_mul, e, res, map_mul, ← mul_assoc, this, one_mul, ev₀]; rfl
  · obtain ⟨s, i, m⟩ := (ky r).1 z
    exact sat i (a := r • q (ok.ρ f)) (by rw [smul_smul]; exact m)
end

theorem main [J.IsPrime] (n : ℕ) : ∃ m > n, ∀ {R : Type} [CommRing R] [IsLocalRing R] {x : T →+* R} {val}, Jets J w m x → 𝔖.HasProjectorEigenvector x val → Above x x₀ val₀ val →
    (∀ r ∈ J, ∃ t, x w ^ n ∣ x r - x w * x t) ∧ ∃ val', 𝔖.HasProjectorEigenvector x val' ∧ (∀ U, 𝔖.op U ∈ 𝔖.ρ.range → residue R (val' U) = residue R (val U)) ∧
      ∀ U, 𝔖.op U ∈ 𝔖.E → ∃ t, x w ^ n ∣ val' U - x t := by
  obtain ⟨A, _, _, q, su, kq⟩ := exists_quot T (fun a : 𝔖.E => ∀ (R : Type) [CommRing R] (x : T →+* R) (c : Vec ((tens x).cx.obj 𝔖.Y) 𝔖.j),
      𝔖.Eigen x (coef c ∘ 𝔖.op) → ∀ u v : 𝔖.E, coef c (u * a * v).1 = 0) (by simp only [mul_zero, zero_mul, Subalgebra.coe_zero, map_zero, implies_true])
    (fun a b i j R _ x c e u v => by rw [mul_add, add_mul, Subalgebra.coe_add, map_add, i R x c e, j R x c e, add_zero])
    fun a b i => ⟨fun R _ x c e u v => by simpa only [mul_assoc] using i R x c e (u * b) v, fun R _ x c e u v => by simpa only [mul_assoc] using i R x c e u (b * v)⟩
  have nul (a : 𝔖.E) (z : RankAt (.id T) a.1 𝔖.j 0) : q a = 0 := (kq a).2 fun R _ x c _ u v => coef_null c (((of_id z).postcomp u.1).precomp v.1)
  have hh (i) (a : 𝔖.E) (z : a.1 = 𝔖.h i) : q a = 0 := (kq a).2 fun R _ x c e u v => by
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, z, (coef_comm c v.2 i _).1]; exact ((eigen_iff _).1 e i _ (u * v).2.1).1
  have fac {R : Type} [CommRing R] {x : T →+* R} {c : Vec ((tens x).cx.obj 𝔖.Y) 𝔖.j} (e : 𝔖.Eigen x (coef c ∘ 𝔖.op)) : ∃ V : A →ₛₗ[x] R, ∀ a, V (q a) = coef c a.1 :=
    factor q.toLinearMap su ((coef c).comp 𝔖.E.val.toLinearMap) fun a z => by have := (kq a).1 z R x c e 1 1; rwa [one_mul, mul_one] at this
  have : Module.Finite T A := by
    obtain ⟨u, hu, r, B⟩ := ok.perf
    obtain ⟨X, _, _, _, Ψ, inj, -⟩ := exists_test 𝔖.j B hu ok.bd
    obtain ⟨V, e⟩ := factor _ (Ψ ∘ₗ 𝔖.E.val.toLinearMap).surjective_rangeRestrict q.toLinearMap fun a z => nul a (inj _ (congrArg Subtype.val z))
    exact .of_surjective V (su.forall.2 fun a => ⟨_, e a⟩)
  obtain ⟨eg, c₀, e₀, pj, ev₀⟩ := ok.on₀
  obtain ⟨V₀, eV₀⟩ := fac (ev₀ ▸ eg)
  obtain ⟨m, lt, H⟩ := exists_level (w := w) ok.normal (q.comp ok.ρ) 𝔖.θ ok.at₀ V₀ (fun f => (eV₀ _).trans (ok.coef_ρ ev₀ f)) (ok.support q nul hh)
    (fun i => (ok.generic q nul hh pj ev₀ i).imp fun u k => ⟨k.1, su.forall.2 fun a z => by simpa only [map_mul, AlgHom.comp_apply] using k.2 a (eV₀ a ▸ z)⟩) n
  refine ⟨m, lt, ?_⟩
  rintro R _ _ x _ je ⟨eg, c, ε, pj, rfl⟩ ⟨ψ, ex, eψ⟩
  obtain ⟨V, eV⟩ := fac eg
  have res (f) : residue R (coef c (𝔖.ρ f)) = ψ (x₀ (𝔖.θ f)) := by
    rw [← ok.coef_ρ ev₀]
    refine Submodule.span_induction (p := fun a _ => residue R (coef c a) = ψ (coef c₀ a)) ?_ (by simp only [map_zero]) (fun _ _ _ _ i j => by simp only [map_add, i, j])
      (fun _ _ _ i => by simp only [LinearMap.map_smulₛₗ, smul_eq_mul, map_mul, i, ex]) (mem_span (ok.ρ_mem f).1)
    rintro _ ⟨U, -, rfl⟩; exact (eψ U).trans (congrArg ψ (congrFun ev₀ U))
  obtain ⟨e, u, oe, hu, sc⟩ := H je V fun f o => by
    rw [AlgHom.comp_apply, eV]; exact (residue_ne_zero_iff_isUnit _).1 ((res f).trans_ne (by simp [o]))
  simp only [su.forall, AlgHom.comp_apply, ← map_mul q, eV] at hu sc
  obtain ⟨c', pj', ec⟩ := pj.conj (𝔖.ρ e) hu
  replace sc (k) (l : k ≤ 1) (a) (m : a ∈ 𝔖.E) : x w ^ k ∣ coef c' a → ∃ t, x w ^ (k + n) ∣ coef c' a - x w ^ k * x t := by rw [ec]; exact sc k l ⟨a, m⟩
  refine ⟨fun r m => ?_, _, ⟨(eigen_iff _).2 fun i a m => ?_, c', e * ε * e, by rwa [map_mul, map_mul], rfl⟩, fun U ⟨f, (ef : 𝔖.ρ f = _)⟩ => ?_, fun U m => ?_⟩
  · have := sc 1 le_rfl (r • 1) (𝔖.E.smul_mem (one_mem _) r)
    rw [map_smulₛₗ, coef_one, smul_eq_mul, mul_one, pow_one] at this
    exact (this (je.mem.2 m)).imp fun t => (pow_dvd_pow _ (by omega)).trans
  · have me := ok.ρ_mem e
    have z := (eigen_iff _).1 eg i _ (mul_mem (mul_mem me.1 m) me.1)
    have l := (coef_comm c me i (𝔖.ρ e * a)).1
    have r := (coef_comm c me i (a * 𝔖.ρ e)).2
    simp only [ec, ← mul_assoc] at z l r ⊢
    rw [l, ← r, z.1, z.2]; simp
  · rw [Function.comp_apply, Function.comp_apply, ← ef]
    have (f : Pol T L) : residue R (coef c' (𝔖.ρ f)) = residue R u * residue R (coef c (𝔖.ρ f)) := by
      rw [ec, map_mul, ← map_mul 𝔖.ρ, ← map_mul 𝔖.ρ, res, res]; simp [oe]
    have o := this 1
    simp only [map_one, coef_one, mul_one] at o
    rw [this, ← o, one_mul]
  · simpa using sc 0 zero_le_one _ m

end ArtinAllFields.EF.RankInduction₂.Purity₃.FlatPurity.Sys.Ok
