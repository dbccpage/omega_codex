import Gln.GaussianModel.AllRanks.Heights.Defs
import Gln.GaussianModel.AllRanks.SmallDirections.TranslationNorm

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Filter Topology

variable {n : ℕ} {k L : Lin} [Tensor k] [World L] {I : Type*} {l : Filter I} {ε : ℝ}

def Test.chebNorm (φ : Test (Fin n) ℝ) : ℝ := φ.level ^ (n + 1) * Test.cheb φ

theorem Test.chebNorm_nonneg (φ : Test (Fin n) ℝ) : 0 ≤ φ.chebNorm := by unfold chebNorm; positivity

theorem Test.chebNorm_le {φ : Test (Fin n) ℝ} {N : ℕ} (d : φ.level ∣ N) (z : N ≠ 0) : φ.chebNorm ≤ N ^ (n + 1) * Test.cheb φ := by
  unfold chebNorm; gcongr; exact Nat.le_of_dvd z.bot_lt d

variable (n) in
structure Operator extends Test (Fin n) ℝ →ₗ[ℝ] Test (Fin n) ℝ where
  bound : ∃ C ≥ 0, ∀ φ, (toLinearMap φ).chebNorm ≤ C * φ.chebNorm

namespace Operator

instance : CoeFun (Operator n) fun _ => Test (Fin n) ℝ → Test (Fin n) ℝ := ⟨fun f => f.toLinearMap⟩

def smul (t : ℝ) : Operator n := ⟨t • .id, ‖t‖, norm_nonneg t, fun φ => by
  rw [LinearMap.smul_apply, LinearMap.id_apply]
  grw [Test.chebNorm_le (Test.level_smul_dvd t φ) φ.level_ne_zero, map_smul_eq_mul, mul_left_comm, Test.chebNorm]⟩

def mirror : Operator n := ⟨Test.mirror, 1, zero_le_one, fun φ => (Test.chebNorm_le (Test.level_mirror_dvd φ) φ.level_ne_zero).trans <| by
  rw [one_mul, Test.chebNorm]; gcongr; exact Test.cheb_mirror_le φ⟩

def act (g : GL (Fin n) 𝔸) : Operator n := ⟨DistribSMul.toLinearMap ℝ _ g, by
  obtain ⟨D, A, d⟩ := Test.LevelSeminormBound.of_unit g⁻¹
  obtain ⟨C, p, h⟩ := Test.cheb_act_le g
  refine ⟨D ^ (n + 1) * C, by positivity, fun φ => (Test.chebNorm_le (d.dvd (φ := φ) (ψ := g • φ) fun _ => rfl) (mul_ne_zero d.ne_zero φ.level_ne_zero)).trans ?_⟩
  grw [h, Test.chebNorm, Nat.cast_mul, mul_pow, mul_mul_mul_comm]⟩

@[simp] theorem smul_apply (t : ℝ) (φ : Test (Fin n) ℝ) : smul t φ = t • φ := rfl
@[simp] theorem mirror_apply (φ : Test (Fin n) ℝ) : mirror φ = Test.mirror φ := rfl
@[simp] theorem act_apply (g : GL (Fin n) 𝔸) (φ) : act g φ = g • φ := rfl

end Operator

variable (n L) in
structure Scalars where
  auto : Test (Fin n) ℝ → Auto L
  on (φ) : On ∅ (auto φ).1.graph
  auto_add (φ ψ) : auto (φ + ψ) = auto φ * auto ψ
  bound : ∃ C ≥ 0, ∀ φ, (matrixClass (auto φ)).Size (C * φ.chebNorm) 0

namespace Scalars

def rho (ρ : Scalars n L) (φ : Test (Fin n) ℝ) : InvertibleMatrixClass L := matrixClass (ρ.auto φ)

instance : CoeFun (Scalars n L) fun _ => Test (Fin n) ℝ → InvertibleMatrixClass L := ⟨rho⟩

variable (ρ : Scalars n L) (φ ψ : Test (Fin n) ℝ)

def comp (f : Operator n) : Scalars n L := ⟨fun φ => ρ.auto (f φ), fun _ => ρ.on _, by simp [ρ.auto_add], by
  obtain ⟨C, p, h⟩ := ρ.bound
  obtain ⟨D, q, k⟩ := f.bound
  exact ⟨C * D, mul_nonneg p q, fun φ => (h _).mono (by grw [k, mul_assoc]) le_rfl⟩⟩

@[simp] theorem comp_apply (f : Operator n) : (ρ.comp f) φ = ρ (f φ) := rfl

protected theorem add : ρ (φ + ψ) = ρ φ * ρ ψ := (congrArg matrixClass (ρ.auto_add φ ψ)).trans (matrixClass_mul_of_indep ⟨∅, ρ.on φ, by simp⟩)

@[simp] protected theorem zero : ρ 0 = 1 := by rw [rho, show ρ.auto 0 = 1 by simpa using ρ.auto_add 0 0, matrixClass_one]

protected theorem neg : ρ (-φ) = (ρ φ)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← ρ.add])

protected theorem sub : ρ (φ - ψ) = ρ φ / ρ ψ := by rw [sub_eq_add_neg, ρ.add, ρ.neg, div_eq_mul_inv]

protected theorem nsmul : ∀ m : ℕ, ρ (m • φ) = ρ φ ^ m
  | 0 => by simp
  | m + 1 => by rw [succ_nsmul, ρ.add, Scalars.nsmul m, pow_succ]

theorem size_of_level {N : ℕ} (z : N ≠ 0) : ∃ C ≥ 0, ∀ φ : Test (Fin n) ℝ, φ.level ∣ N → (ρ φ).Size (C * Test.cheb φ) 0 :=
  let ⟨C, p, h⟩ := ρ.bound; ⟨C * N ^ (n + 1), by positivity, fun φ d => (h φ).mono (by grw [Test.chebNorm_le d z, mul_assoc]) le_rfl⟩

theorem size_of_gauge : ∃ j, ∃ C ≥ 0, ∀ φ, (ρ φ).Size (C * φ.gauge j) 0 := by
  obtain ⟨C, p, h⟩ := ρ.bound
  obtain ⟨j, D, q, k⟩ := Test.cheb_le_gauge n
  refine ⟨n + 1 + j, C * D, by positivity, fun φ => (h φ).mono ?_ le_rfl⟩
  grw [Test.chebNorm, k, ← φ.le_gauge (le_refl (n + 1 + j)) le_add_self, Test.gauge]; exact le_of_eq (by ring)

end Scalars

variable (n k) in
structure Sight where
  world : Lin
  [isAmbientModel : World world]
  emb : SitedFieldEmbedding k world
  ρ : Scalars n world

attribute [instance] Sight.isAmbientModel

namespace Sight
variable (s : Sight n k) (u u' : InvertibleMatrixClass k) (φ ψ : Test (Fin n) ℝ)

@[reducible] def comp (γ : SitedFieldEmbedding k k) (f : Operator n) : Sight n k := ⟨s.world, s.emb.comp γ, s.ρ.comp f⟩

def gap : ℝ := disc (InvertibleMatrixClass.emb s.emb u) (s.ρ φ)

def sizes : Sizes (InvertibleMatrixClass k) := (InvertibleMatrixClass.sizes s.world).comap (InvertibleMatrixClass.emb s.emb)

theorem gap_comp (γ f) : (s.comp γ f).gap u φ = s.gap (InvertibleMatrixClass.emb γ u) (f φ) := by simp [gap, InvertibleMatrixClass.emb_comp]

theorem gap_nonneg : 0 ≤ s.gap u φ := disc_nonneg ..

@[simp] theorem gap_one : s.gap 1 0 = 0 := by simp [gap]

theorem gap_mul : s.gap (u * u') (φ + ψ) ≤ s.gap u φ + s.gap u' ψ := by rw [gap, map_mul, s.ρ.add]; exact disc_mul ..

theorem gap_inv : s.gap u⁻¹ (-φ) = s.gap u φ := by
  obtain ⟨a, rfl⟩ := u.exists_rep
  rw [gap, gap, ← matrixClass_inv, InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.emb_matrixClass, map_inv, matrixClass_inv, s.ρ.neg, disc_inv]

variable (l) in
def Agrees (u : I → InvertibleMatrixClass k) (φ : Test (Fin n) ℝ) : Prop := Tendsto (fun i => s.gap (u i) φ) l (𝓝 0)

namespace Agrees
variable {s φ ψ} {u u' : I → InvertibleMatrixClass k} (h : s.Agrees l u φ)

theorem _root_.Grand.Sight.agrees_comp {γ f} : (s.comp γ f).Agrees l u φ ↔ s.Agrees l (fun i => InvertibleMatrixClass.emb γ (u i)) (f φ) := by simp only [Agrees, gap_comp]

protected theorem one : s.Agrees l (fun _ => 1) 0 := by simpa only [Agrees, gap_one] using tendsto_const_nhds

include h

theorem agree (h' : s.Agrees l u' φ) : s.sizes.Agree l u u' := fun ε p => by
  filter_upwards [(add_zero (0 : ℝ) ▸ Tendsto.add h h').eventually_le_const p] with i e
  have k := s.gap_mul (u i) (u' i)⁻¹ φ (-φ)
  rw [gap_inv, add_neg_cancel, gap, s.ρ.zero, ← div_eq_mul_inv] at k
  simpa only [sizes, Sizes.comap_apply, InvertibleMatrixClass.sizes_apply, div_one] using size_of_disc (k.trans e)

theorem comp {J : Type*} {l' : Filter J} {f : J → I} (t : Tendsto f l' l) : s.Agrees l' (fun j => u (f j)) φ := Tendsto.comp (g := fun i => s.gap (u i) φ) h t

theorem cauchy : s.sizes.Agree (l ×ˢ l) (u ·.1) (u ·.2) := (h.comp tendsto_fst).agree (h.comp tendsto_snd)

protected theorem mul (h' : s.Agrees l u' ψ) : s.Agrees l (fun i => u i * u' i) (φ + ψ) :=
  squeeze_zero (fun _ => s.gap_nonneg ..) (fun _ => s.gap_mul ..) (add_zero (0 : ℝ) ▸ Tendsto.add h h')

protected theorem inv : s.Agrees l (fun i => (u i)⁻¹) (-φ) := by simpa only [Agrees, gap_inv]

protected theorem pow (m : ℕ) : s.Agrees l (fun i => u i ^ m) (m • φ) := by
  induction m with
  | zero => simpa using .one
  | succ m k => simpa only [pow_succ, succ_nsmul] using k.mul h

theorem within {t : ℝ} (b : (s.ρ φ).Size t 0) : s.sizes.Within l u t := fun _ p =>
  (Tendsto.eventually_le_const p h).mono fun _ e => by simpa [sizes] using b.of_disc e

end Agrees
end Sight

def HasUnits (𝓢 : Set (Sight n k)) : Prop := ∀ (φ : Exponent n), ∀ ε > 0, ∀ t ⊆ 𝓢, t.Finite → ∃ u, ∀ s ∈ t, s.gap u φ ≤ ε

namespace HasUnits
variable {𝓢 t : Set (Sight n k)} (h : HasUnits 𝓢)
include h

theorem mono (l : t ⊆ 𝓢) : HasUnits t := fun φ ε p _ s => h φ ε p _ (s.trans l)

theorem exists_seq (l : t ⊆ 𝓢) (c : t.Countable) : ∃ u : Exponent n → ℕ → InvertibleMatrixClass k, ∀ s ∈ t, ∀ φ, s.Agrees atTop (u φ) φ := by
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 c
  choose u h using fun φ (j : ℕ) => h φ (1 / (j + 1)) (by positivity) (t ∩ f ⁻¹' .Iic j) (Set.inter_subset_left.trans l)
    (.of_injOn (f := f) (t := .Iic j) (fun _ m => m.2) (i.mono Set.inter_subset_left) (Set.finite_Iic j))
  exact ⟨u, fun s m φ => squeeze_zero' (.of_forall fun _ => s.gap_nonneg ..) ((eventually_ge_atTop (f s)).mono fun j e => h φ j s ⟨m, e⟩)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

theorem exists_filter : ∃ l : Filter (Exponent n → InvertibleMatrixClass k), l.NeBot ∧ ∀ s ∈ 𝓢, ∀ φ : Exponent n, s.Agrees l (· φ) φ := by
  classical
  choose u h using fun (j : Finset 𝓢 × ℕ) φ => h φ (1 / (j.2 + 1)) (by positivity) (Subtype.val '' (j.1 : Set 𝓢)) (by simp) (j.1.finite_toSet.image _)
  exact ⟨map u (atTop ×ˢ atTop), inferInstance, fun s m φ => tendsto_map'_iff.2 (squeeze_zero' (.of_forall fun _ => s.gap_nonneg ..)
    (((eventually_ge_atTop {⟨s, m⟩}).prod_inl _).mono fun j e => h j φ s ⟨⟨s, m⟩, e (by simp), rfl⟩) (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd))⟩

end HasUnits
end Grand
