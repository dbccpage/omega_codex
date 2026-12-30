import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Staircases.Alternating
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.CochainData
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Basic
noncomputable section
open Matrix Filter
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.StaircaseComplexes
open Z.K
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {d c N : ℕ} {G Y D : Type} [CommGroup G] [MulAction G Y] [AddCommGroup D] [DistribMulAction G D] (I : Input X n d c N G Y D)

theorem nsmul_bij {m : ℕ} (h : m ≠ 0) : Function.Bijective fun x : Cx X n N => m • x := by
  simpa only [Nat.cast_smul_eq_nsmul] using ((Nat.cast_ne_zero (R := ℂ)).2 h).isUnit.smul_bijective (β := Cx X n N)
scoped instance : IsAddTorsionFree (Cx X n N) := ⟨fun _ h => (nsmul_bij h).1⟩

def dH : Cx X n N →+ Cx X n N := .mk' dC fun _ _ => cechDifferential_add
theorem cochainDifferential_nsmul (m : ℕ) (x : Cx X n N) : dC (m • x) = m • dC x := map_nsmul dH m x
def dV : (Y → Cx X n N) →+ Y → Cx X n N := dH.compLeft Y
theorem act_nsmul (g) (m : ℕ) (x : Cx X n N) : act (I.ρ g) (m • x) = m • act (I.ρ g) x := map_nsmul (AddMonoidHom.mk' (act (I.ρ g)) fun _ _ => act_add (I.aut g)) m x

def L : G →* AddMonoid.End (Y → Cx X n N) where
  toFun g := AddMonoidHom.mk' (fun v i => act (I.ρ g) (v (g • i))) fun _ _ => funext fun _ => act_add (I.aut g)
  map_one' := AddMonoidHom.ext fun v => funext fun i => show act (I.ρ 1) (v ((1 : G) • i)) = v i by rw [map_one, act_one, one_smul]
  map_mul' g h := AddMonoidHom.ext fun v => funext fun i => show act (I.ρ (g * h)) (v ((g * h) • i)) = act (I.ρ g) (act (I.ρ h) (v (h • g • i))) by
    rw [mul_comm, map_mul, act_mul (I.aut h) (I.aut g), mul_smul]

def dv (m : ℕ) (H : Y → AddSubgroup (Cx X n N)) : AddSubgroup (Y → Cx X n N) :=
  ((AddSubgroup.pi .univ H).comap (nsmulAddMonoidHom m)).copy {v | ∀ i, m • v i ∈ H i} (Set.ext fun _ => ⟨fun h i _ => h i, fun h i => h i trivial⟩)

theorem mem_map {m : ℕ} (h : m ≠ 0) {H : Y → AddSubgroup (Cx X n N)} {v : Y → Cx X n N} (k : ∀ i, ∃ b ∈ H i, dC b = m • v i) : v ∈ (dv m H).map dV := by
  choose b hb e using k
  choose x hx using fun i => (nsmul_bij h).2 (b i)
  simp only [← hx, cochainDifferential_nsmul] at hb e
  exact ⟨x, hb, funext fun i => (nsmul_bij h).1 (e i)⟩

def pr : Cx X n N →+ ℂ_[p] := (prim I.v X.ι).comp (.mk' atNil fun _ _ => atNil_add)
def eps [Fintype Y] : (Y → Cx X n N) →+ ℂ_[p] := .mk' (fun v => ∑ i, pr I (v i)) fun _ _ => by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]

def poles (o : Fin d ≃ n × X.Φ) (N) (y : n → k) : AddSubgroup (((n → k) → ℂ) × Cx X n N) :=
  .ofSub {x | x.2 ∈ glob X N y d ∧ dC x.2 = 0 ∧ HasPoles o x.2 x.1} ⟨0, zero_mem _, map_zero dH, hasPoles_zero⟩ fun x a y b => by
    rw [← sub_eq_add_neg]
    exact ⟨sub_mem a.1 b.1, (map_sub dH _ _).trans (sub_eq_zero.2 (a.2.1.trans b.2.1.symm)), a.2.2.sub b.2.2⟩

theorem fixes (g : G) (i) : Dvd X N (I.y i ᵥ* (I.ρ (g ^ I.m)).val - I.y i) := by simpa only [I.pow_smul] using I.y_smul (g ^ I.m) i

theorem component {ι : Type} {g : ι → G} {A B u e} (s : IsKoszulStaircase dV (fun j v => L I (g j ^ I.m) v - v) A B u e) (i : Y) (m : ℕ) {A' B' : ℕ → AddSubgroup (Cx X n N)}
    (a : ∀ j, ∀ v ∈ A j, v i ∈ A' j) (b : ∀ j, ∀ v ∈ B j, v i ∈ B' j) : IsKoszulStaircase dC (fun j x => act (I.ρ (g j ^ I.m)) x - x) A' B' u fun J => m • e J i := fun J h => by
  refine ⟨nsmul_mem (b _ _ (s J h).1) m, ?_⟩
  have : m • kos _ e J i = kos _ (fun J => m • e J i) J := kos_hom (m • Pi.evalAddMonoidHom (fun _ => Cx X n N) i) (T := fun j v => L I (g j ^ I.m) v - v)
    (T' := fun j x => act (I.ρ (g j ^ I.m)) x - x)
    (fun j v => show m • (act _ (v (g j ^ I.m • i)) - v i) = act _ (m • v i) - m • v i by rw [I.pow_smul, act_nsmul, nsmul_sub]) e J
  rw [← this, cochainDifferential_nsmul, ← nsmul_sub]
  exact nsmul_mem (a _ _ (s J h).2) m

end ArtinSoluble.C.Zeta.EisensteinKronecker.StaircaseComplexes
