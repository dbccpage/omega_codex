import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.FiniteSlope
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.GeometricSeries
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.An.SmallSlope
open CategoryTheory _root_.ArtinAllFields.Cx Sh Places Function
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K R : Type} [CommRing R] [Field K] [NumberField K] {V : Places p K} (e : ℕ)

section
variable {L : ArtinSoluble.L.PField p} (M M' : LocalMonoidModule N R L) (φ : M.M →ₗ[R] M'.M)

structure Nice : Prop where
  act : IsAct (mon _ N) fun g => M.A g
  smooth : ∃ h, ∀ g ∈ lev _ N h, M.A g = 1
  free : Module.Free R M.M

def IsMonoidEquivariant : Prop := ∀ g ∈ mon L N, φ ∘ₗ M.A g = M'.A g ∘ₗ φ

def Steep (i : ℕ) (ϖ : Lˣ) (κ a : R) : Prop := Retr κ φ ∧ ∀ (n : ℕ) y, κ • M'.A (dg N i (ϖ ^ n)) y ∈ near φ (a ^ n)
end

variable {M M' M'' : ∀ u, LocalMonoidModule N R (V.𝒦 u)} {φ : ∀ u, (M u).M →ₗ[R] (M' u).M} {ψ : ∀ u, (M' u).M →ₗ[R] (M'' u).M} (x : V.ι → Fin N → R)

theorem good (h : ∀ u, Nice (M u)) : V.Good M := ⟨fun u => (h u).act, fun u => (h u).smooth⟩

theorem map_comp (h : V.Good M) (h' : V.Good M') (h'' : V.Good M'') (a : ∀ u, IsMonoidEquivariant _ _ (φ u)) (b : ∀ u, IsMonoidEquivariant _ _ (ψ u)) {χ : ∀ u, _} (eq : ∀ u, χ u = ψ u ∘ₗ φ u) :
    V.map e x φ ≫ V.map e x ψ = V.map e x χ := by
  have c (u) : IsMonoidEquivariant _ _ (χ u) := fun g m => by rw [eq, LinearMap.comp_assoc, a u g m, ← LinearMap.comp_assoc, b u g m, LinearMap.comp_assoc]
  obtain ⟨f, f₁, f₂⟩ := h.map_eq e x h' a
  obtain ⟨g, g₁, g₂⟩ := h'.map_eq e x h'' b
  obtain ⟨k, k₁, k₂⟩ := h.map_eq e x h'' c
  have : V.indMap φ ≫ V.indMap ψ = V.indMap χ := Good.hom_ext fun f => funext fun y => by
    rw [RankInduction₂.InductionComplexes.comp_ap, h'.indMap_apply h'' fun u g m => b u g (iwahori_le_monoid m), h.indMap_apply h' fun u g m => a u g (iwahori_le_monoid m),
      h.indMap_apply h'' fun u g m => c u g (iwahori_le_monoid m), funext eq, PiTensorProduct.map_comp]; rfl
  rw [← this, Sh.one.map_comp, ← f₁, ← g₁] at k₁
  rw [f₂, g₂, k₂, show k = f ≫ g from Subtype.ext k₁]
  exact (kos.map_comp f g).symm

theorem map_id (h : V.Good M) : V.map (M := M) e x (fun _ => .id) = 𝟙 _ := by
  obtain ⟨f, f₁, f₂⟩ := h.map_eq e x h (φ := fun _ => .id) fun _ _ _ => rfl
  have : V.indMap (M := M) (fun _ => .id) = 𝟙 _ := Good.hom_ext fun f => funext fun y => by
    rw [h.indMap_apply h (φ := fun _ => .id) fun _ _ _ => rfl, PiTensorProduct.map_id]; rfl
  rw [this, Sh.one.map_id] at f₁
  rw [f₂, show f = 𝟙 _ from Subtype.ext f₁]
  exact kos.map_id _

attribute [local irreducible] Places.hecke Places.op

theorem op_ap {G : Type} [Group G] {W : Rep.{0} R G} (S : W ⟶ W) (m : ℕ) (c : R) (v) : (m • S - c • 𝟙 W).hom v = (m : R) • S.hom v - c • v := by rw [Nat.cast_smul_eq_nsmul]; rfl

theorem inv_rep {G : Type} [Group G] {A B : Rep.{0} R G} (fr : Module.Free R B) {π l a : R} {k m b c : ℕ} (nil : IsNilpotent π) {f : A ⟶ B} {s t} (cm : s ≫ f = f ≫ t)
    (r : Retr (π ^ k) f.hom.toLinearMap) (T : ℕ → (B ⟶ B)) (T0 : T 0 = 𝟙 _) (T1 : ∀ n, T (n + 1) = t ≫ T n) (d : l ^ m ∣ π ^ b) (sm : π * l ^ m ∣ (c * a) ^ m)
    (sl : ∀ n y, π ^ k • (T n).hom y ∈ near f.hom.toLinearMap (a ^ n)) : Inv (π ^ (k * 3 + b * (2 * k + 1))) f.hom (c • t - l • 𝟙 B).hom := by
  have pw (n) : t.hom.toLinearMap ^ n = (T n).hom.toLinearMap := by
    induction n with
    | zero => rw [T0]; rfl
    | succ n ih => rw [T1, pow_succ, ih]; rfl
  rw [funext (op_ap t c l)]
  refine inv_of (T := (c : R) • t.hom.toLinearMap) (n := m * (2 * k + 1)) nil r (fun x => ⟨(c : R) • s.hom x, (map_smul ..).trans (congrArg _ (KosBC.ap cm x))⟩) (fun y => ?_) ?_
  · rw [smul_pow, pw, LinearMap.smul_apply, smul_comm]
    exact near_smul (sl _ y) (by convert pow_dvd_pow_of_dvd sm (2 * k + 1) using 1 <;> ring)
  · rw [pow_add, pow_mul, pow_mul, pow_mul]; exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd d _)

theorem inv_ind (nil : IsNilpotent (p : R)) (h : V.Good M) (n' : ∀ u, Nice (M' u)) (hφ : ∀ u, IsMonoidEquivariant _ _ (φ u)) {u} (bij : ∀ v ≠ u, Bijective (φ v)) {i : Fin N} {a : R} {k m b : ℕ}
    (st : Steep _ _ (φ u) i (V.ϖ u) (p ^ k) a) (d : root x (u, i) ^ m ∣ (p : R) ^ b) (sm : p * root x (u, i) ^ m ∣ (coef V e (u, i) * a) ^ m) :
    Inv ((p : R) ^ (k * 3 + b * (2 * k + 1))) (V.indMap φ).hom (V.op M' e x (u, i)).hom := by
  have h' := good n'
  obtain ⟨C, hC⟩ := (V.isCompactOpenSubgroupAt_J (N := N)).exists_sum
  obtain ⟨E, hE⟩ := hC R _ h.isSm_rep
  obtain ⟨E', hE'⟩ := hC R _ h'.isSm_rep
  have := fun u => (n' u).free
  have : Module.Free R (V.rep M') := .of_basis (Basis.piTensorProduct fun u => Module.Free.chooseBasis R (M' u).M)
  obtain ⟨r, H⟩ := of_sum E E' (f := (V.indMap φ).hom.toLinearMap) (φ := PiTensorProduct.map φ)
    (fun f c => by rw [hE, hE']; exact h.indMap_apply h' (fun u g m => hφ u g (iwahori_le_monoid m)) f c) (retr_tensor bij st.1)
  rw [op_eq]
  refine inv_rep (.of_equiv E'.symm) nil (h.hecke_indMap h' hφ (IwahoriModuleEnd.U_mem (Good.ϖ_le u))) r (fun n => V.hecke M' u (.U N (V.ϖ u) i ^ n))
    (by rw [pow_zero, h'.hecke_one]) (hecke_succ h' u i) d sm fun n f => H _ _ fun c => ?_
  obtain ⟨_, g, S⟩ := hecke_sum N u i n
  obtain ⟨κ, hκ, S⟩ := S h'
  rw [hE', S, Finset.smul_sum]
  refine Submodule.sum_mem _ fun j _ => near_tensor bij (fun y => ?_) _
  obtain ⟨g, m, eq⟩ := hκ j
  obtain ⟨v, z, l⟩ := st.2 n y
  exact ⟨(M u).A g v, (M' u).A g z, by rw [eq, LinearMap.comp_apply, ← map_smul, l, map_add, map_smul, ← LinearMap.comp_apply, ← hφ u g m]; rfl⟩

variable (V) in
theorem classical (i : Fin N) (k m b : V.ι → ℕ) (s : Finset V.ι) : ∃ c : ℕ, ∀ {R : Type} [CommRing R], IsNilpotent (p : R) → ∀ (x : V.ι → Fin N → R) (a : V.ι → R),
    (∀ u ∈ s, root x (u, i) ^ m u ∣ (p : R) ^ b u ∧ p * root x (u, i) ^ m u ∣ (coef V e (u, i) * a u) ^ m u) →
    ∀ {M M' : ∀ u, LocalMonoidModule N R (V.𝒦 u)} (φ : ∀ u, (M u).M →ₗ[R] (M' u).M), (∀ u, Nice (M u)) → (∀ u, Nice (M' u)) → (∀ u, IsMonoidEquivariant _ _ (φ u)) →
    (∀ u ∉ s, Bijective (φ u)) → (∀ u ∈ s, Steep _ _ (φ u) i (V.ϖ u) (p ^ k u) (a u)) → IsIsogenyQuasiIsoUpToScalar ((p : R) ^ c) (V.map e x φ) := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨0, fun {R _} _ x _ _ M M' φ h h' hφ bij _ => ?_⟩
    have (u : _) : ∃ ψ, .id = ψ ∘ₗ φ u ∧ .id = φ u ∘ₗ ψ := ⟨(LinearEquiv.ofBijective _ (bij u (by simp))).symm, by ext; simp, by ext; simp⟩
    choose ψ l r using this
    have hψ (u) : IsMonoidEquivariant _ _ (ψ u) := fun g m => (LinearMap.cancel_right (bij u (by simp)).2).1 <| by
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← hφ u g m, ← LinearMap.comp_assoc, ← l]; rfl
    rw [pow_zero]
    exact qIsog_inv ((map_comp e x (good h) (good h') (good h) hφ hψ l).trans (map_id e x (good h))) ((map_comp e x (good h') (good h) (good h') hψ hφ r).trans (map_id e x (good h')))
  | insert u s ns ih =>
    obtain ⟨c, ih⟩ := ih
    refine ⟨c + (k u * 3 + b u * (2 * k u + 1)) * 2 * 2 ^ (Fintype.card (V.ι × Fin N) - 1), fun {R _} nil x a d M M' φ h h' hφ bij st => ?_⟩
    rw [Finset.forall_mem_insert] at d st
    have (v : _) : ∃ (P : LocalMonoidModule N R (V.𝒦 v)) (α β : _), Nice P ∧ IsMonoidEquivariant (M v) P α ∧ IsMonoidEquivariant P (M' v) β ∧ φ v = β ∘ₗ α ∧ (v ∉ s → Bijective α) ∧ (v ≠ u → Bijective β) ∧
        (v ∈ s → Steep _ _ α i (V.ϖ v) (p ^ k v) (a v)) ∧ (v = u → Steep _ _ β i (V.ϖ v) (p ^ k v) (a v)) := by
      obtain rfl | n := eq_or_ne v u
      · exact ⟨_, .id, φ v, h v, fun _ _ => rfl, hφ v, rfl, fun _ => bijective_id, absurd rfl, (absurd · ns), fun _ => st.1⟩
      · exact ⟨_, φ v, .id, h' v, hφ v, fun _ _ => rfl, rfl, fun l => bij v (by simp [l, n]), fun _ => bijective_id, st.2 v, (absurd · n)⟩
    choose P α β hP hα hβ eq bα bβ sα sβ using this
    rw [← map_comp e x (good h) (good hP) (good h') hα hβ eq, pow_add, pow_mul, pow_mul, pow_two]
    refine qIsog_comp (ih nil x a d.2 α h hP hα bα sα) ?_
    obtain ⟨f, f₁, f₂⟩ := (good hP).map_eq e x (good h') hβ
    rw [f₂]
    exact (inv_ind e x nil (good hP) h' hβ bβ (sβ u rfl) d.1.1 d.1.2).kos f (u, i) f₁ ((good h').ops_U e x _)

theorem ac_test (nil : IsNilpotent (p : R)) (h : V.Good M) {u} {a : R} {c : Rˣ} (hc : (M u).A (dg N 0 (V.ϖ u)) = (a * c) • 1) {m : ℕ}
    (d : p * (coef V e (u, (0 : Fin N)) * a) ^ m ∣ root x (u, 0) ^ m) : KillsCohomology₄ (((coef V e (u, (0 : Fin N)) * a) ^ m) ^ 2 ^ (Fintype.card (V.ι × Fin N) - 1)) (V.test M e x) := by
  have key {W : Rep.{0} R (GA K N)} {S : W ⟶ W} {g} (hS : ∀ f, S.hom f = (a * c) • W.ρ g f) {n : ℕ} {l : R} (d : p * (n * a) ^ m ∣ l ^ m) {t} (ht : t = Sh.one.map (n • S - l • 𝟙 _)) :
      KillsCohomology₄ ((n * a) ^ m) (CochainComplex.mappingCone t) := by
    have I := inv_unit nil (((Group.isUnit g).map W.ρ).smul c) d
    have E (y) : (n * a) • (c • W.ρ g) y - l • y = (n • S - l • 𝟙 W).hom y := by rw [op_ap, hS, mul_smul, mul_smul]; rfl
    simp only [E] at I
    exact ht ▸ ac_line (fun y => (I y).1) fun y => (I y).2
  exact ac_kos (X := V.ops M e x) (u, 0) (key (h.hecke_centre (Good.ϖ_le u) hc) d ((h.ops_U e x _).trans (congrArg _ (op_eq e x u 0))))

end ArtinAllFields.EF.An.SmallSlope
