import Gln.ForMathlib.WittVector.UniversalProperty
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Endomorphisms
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Orbit.Diagonal
later_mathlib

open ValuedModule Matrix WittVector
open scoped NNReal

noncomputable section

namespace ModP.SpectralMeasure

open CenteredFamily IsSelfAbsorbing

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {W : GaussianModel K} [W.IsModP p]
  {S : SpectralMeasure W p} {n : ℕ} {δ : Profile} {σ ι : Type} [Fintype σ] [DecidableEq σ]
      [Fintype ι]
  [DecidableEq ι] {x : (S.characters n δ).Sub σ} {y : (S.characters n δ).Sub ι}

local notation "R" => ZMod (p ^ n)
local notation "X" => ValuedModule.Sub (S.characters n δ)
local notation "𝒳" => ValuedModule.Carrier (S.characters n δ)
local notation "𝕎" => WittVector p K
local notation "N" => orbitMap
local notation "π" => (p : R) ^ (n - 1)
local notation "τ" t:max => teichmuller p (t : K)

structure IsTeichmullerAction (φ : 𝕎 →+* (S.characters n δ).End) : Prop where
  orbitMap_eq {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → ℕ) (t : Kˣ) (x : X σ) :
    N (p ^ n • w) t x = x.image φ (diagonal (τ t ^ w ·))

theorem natCast_pow_eq_zero : (p : (S.characters n δ).End) ^ n = 0 := by
  rw [← Nat.cast_pow, ← map_natCast (algebraMap R _), ZMod.natCast_self, map_zero]

section Existence

local notation "Δ" => S.line δ (1 : R)
local notation "γ" t:max => N ![0, p ^ n] t Δ

theorem mem_orbitMap_iff_exists_related (orbit : HasOrbit Δ ![0, p ^ n]) {w : σ → ℕ} {t : Kˣ} {b} :
    b ∈ N (p ^ n • w) t x ↔ ∃ a ∈ x, ∀ i, ![a i, b i] ∈ γ (t ^ w i) := by
  let P (Γ : σ → X (Fin 2)) : X (σ ⊕ σ) := x.comap (selectionMatrix R .inl) ⊓
    Finset.univ.inf fun i => (Γ i).comap (selectionMatrix R ![.inl i, .inr i])
  let D (Γ) := (P Γ).map (selectionMatrix R .inr)
  have mem (Γ b) : b ∈ D Γ ↔ ∃ a ∈ x, ∀ i, ![a i, b i] ∈ Γ i := by
    have row (a i) : Sum.elim a b ∘ ![.inl i, .inr i] = ![a i, b i] := by simp [funext_iff]
    simp [D, P, Sub.mem_map_selectionMatrix, Sum.exists_fun_iff_exists_elim, Sub.mem_finset_inf,
      row]
  have row (i) : IsTranslate ![0, p ^ n * w i] t Δ (γ (t ^ w i)) := by
    simpa [mul_comm (w i)] using orbit.isTranslate (w i)
  have pairs : IsTranslate (Sum.elim 0 (p ^ n • w)) t (P fun _ => Δ) (P fun i => γ (t ^ w i)) :=
    .inf (.comap .zero (isGraded_selectionMatrix _ fun _ => rfl))
      (.finset_inf fun i _ => (row i).comap (isGraded_selectionMatrix _ (by simp)))
  have moved : IsTranslate (p ^ n • w) t (D fun _ => Δ) (D fun i => γ (t ^ w i)) :=
    pairs.map (isGraded_selectionMatrix _ fun _ => rfl)
  have same : D (fun _ => Δ) = x := Sub.ext (by simp [mem, ← funext_iff])
  rw [← mem, ← moved.forth, same]

theorem exists_monoidHom_graph (orbit : HasOrbit Δ ![0, p ^ n]) :
    ∃ f : Kˣ →* (S.characters n δ).End, ∀ t c, c ∈ γ t ↔ f t • c 0 = c 1 := by
  have unit : γ 1 = Δ := orbit.forth
  have comp (s t) (a c : 𝒳) : ![a, c] ∈ γ (s * t) ↔ ∃ b, ![a, b] ∈ γ t ∧ ![b, c] ∈ γ s := by
    have law : N (p ^ n • ![0, 1]) s (γ t) = γ (s * t) := by
      simpa [mul_comm s] using orbit.orbitMap_orbitMap 1
    rw [← law, mem_orbitMap_iff_exists_related orbit]
    simp [Fin.exists_fin_succ_pi, unit]
  have total (t a) : ∃ c ∈ γ t, c 0 = a :=
    let ⟨b, mem, _⟩ := (comp t⁻¹ t a a).1 (by simp [unit])
    ⟨![a, b], mem, rfl⟩
  have unique (t b) (mem : ![0, b] ∈ γ t) : b = 0 := by
    have zero : ![0, 0] ∈ γ t⁻¹ := (by simp : ![(0 : 𝒳), 0] = 0) ▸ zero_mem _
    simpa [unit, eq_comm] using (comp t t⁻¹ 0 b).2 ⟨0, zero, mem⟩
  choose f graph using fun t => exists_graph_eq (total t) (unique t)
  have one : f 1 = 1 := eq_of_smul_eq_smul fun a : 𝒳 => by simpa [unit] using graph 1 ![a, a]
  have mul (s t) : f (s * t) = f s * f t := eq_of_smul_eq_smul fun a : 𝒳 => by
    simpa [graph, mul_smul] using comp s t a (f s • f t • a)
  exact ⟨⟨⟨f, one⟩, mul⟩, graph⟩

variable [NeZero n] (base : HasOrbit (S.line (n := n) δ (p ^ (n - 1))) ![0, 1])
include base

theorem pow_eq_zero_of_add_eq_one {f : Kˣ →* (S.characters n δ).End}
    (graph : ∀ t c, c ∈ γ t ↔ f t • c 0 = c 1) (s t : Kˣ) (sum : (s + t : K) = 1) :
    (f s + f t - 1) ^ n = 0 := by
  have point (t b) : b ∈ N ![0, 1] (t ^ p ^ n) (S.line δ π) ↔ f t • π • b 0 = b 1 := by
    rw [← (base.isTranslate _).forth, mem_orbitMap_iff_exists_related (hasOrbit_diagonal base)]
    simp [graph, Fin.exists_fin_succ_pi]
  set g := f s + f t - 1
  have killed (a : 𝒳) : g • π • a = 0 := by
    have powers : ((s ^ p ^ n : Kˣ) + (t ^ p ^ n : Kˣ) : K) = 1 := by
      simp [← add_pow_char_pow, sum]
    have reflected : f s • π • a = π • a - f t • π • a := by
      simpa [point, onTuples_apply, sub_eq_add_neg] using
        reflection_mem_hom powers _ ((point t ![a, f t • π • a]).2 rfl)
    simp [g, sub_smul, add_smul, reflected]
  have power (k) (a : 𝒳) (zero : (p : R) ^ k • a = 0) : g ^ k • a = 0 := by
    induction k generalizing a with
    | zero => simpa using zero
    | succ k ih =>
      obtain ⟨b, eq⟩ := smul_eq_zero_iff_exists.1 (by rwa [pow_succ', mul_smul] at zero)
      rw [pow_succ, mul_smul, ih _ (by simpa [eq, smul_comm g] using killed b)]
  exact eq_of_smul_eq_smul fun a : 𝒳 => by simp [power n a, ← Nat.cast_pow]

theorem exists_isTeichmullerAction : ∃ φ, IsTeichmullerAction (S := S) (n := n) (δ := δ) φ := by
  have orbit := hasOrbit_diagonal base
  obtain ⟨f, graph⟩ := exists_monoidHom_graph orbit
  obtain ⟨φ, value⟩ :=
    exists_ringHom_teichmuller natCast_pow_eq_zero f (pow_eq_zero_of_add_eq_one base graph)
  refine ⟨φ, ⟨fun w t x => Sub.ext fun b => ?_⟩⟩
  calc _ ↔ ∃ a ∈ x, ∀ i, f (t ^ w i) • a i = b i := by
        simp only [mem_orbitMap_iff_exists_related orbit, graph, cons_val]
    _ ↔ b ∈ x.image φ (diagonal (τ t ^ w ·)) := by
        simp [Sub.mem_image, diagonal_apply, apply_ite φ, value, funext_iff]

end Existence

theorem IsTeichmullerAction.smul_mem {φ : 𝕎 →+* (S.characters n δ).End} (h : IsTeichmullerAction φ)
    {B} (hy : y.family = S.piFiltration n B) (χ : 𝕎) {b} (mem : b ∈ y) : φ χ • b ∈ y := by
  have scaled (t : K) {b} (mem : b ∈ y) : φ (τ t) • b ∈ y := by
    obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t
    · simp
    rw [← orbitMap_of_family_eq hy, h.orbitMap_eq 1 t]
    exact Sub.mem_image.2 ⟨b, mem, by simp [diagonal_apply, apply_ite φ, funext_iff]⟩
  obtain ⟨t, eq⟩ : ∃ t : ℕ → K, φ χ = ∑ i ≤ n, φ (τ (t i)) * (p ^ i : ℕ) := by
    obtain ⟨rest, expansion⟩ := dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff χ n
    exact ⟨_, by simpa [pow_succ, natCast_pow_eq_zero, sub_eq_zero] using congr(φ $expansion)⟩
  simp only [eq, Finset.sum_smul, mul_smul, Nat.cast_smul_eq_nsmul]
  exact sum_mem fun i _ => scaled (t i) (nsmul_mem mem _)

theorem IsTeichmullerAction.image_le {φ} (h : IsTeichmullerAction φ) {A B}
    (hx : x.family = S.piFiltration n A) (hy : y.family = S.piFiltration n B) {G : Matrix ι σ 𝕎}
    (entries : ∀ j i, G j i ≠ 0 → ∃ k : ℕ, (p : 𝕎) ^ k ∣ G j i ∧ ∀ l, A i (l + k) ≤ B j l) :
    x.image φ G ≤ y := by
  refine Sub.le_def.2 fun b mem => ?_
  obtain ⟨a, ha, rfl⟩ := Sub.mem_image.1 mem
  have sum : (fun j => ∑ i, φ (G j i) • a i) = ∑ j, ∑ i, Pi.single j (φ (G j i) • a i) := by
    simp [funext_iff, Pi.single_apply]
  refine sum ▸ sum_mem fun j _ => sum_mem fun i _ => ?_
  obtain zero | ⟨k, ⟨χ, eq⟩, le⟩ := or_iff_not_imp_left.2 (entries j i)
  · simp [zero]
  have shear : single j i ((p : R) ^ k) ∈ x.hom y := by
    rw [mem_hom_iff_leAlong, hx, hy]
    refine .congr (pi_leAlong_pi_of_entries fun i' j' ne => ?_) (mulVec_transpose _)
    obtain ⟨rfl, rfl⟩ : j = j' ∧ i = i' := by simpa using mt (single_apply_of_ne _ _ _ _ _) ne
    simpa using S.filtration_leAlong_pow_mul fun l _ => le l
  have entry : φ (G j i) = (p : R) ^ k • φ χ := by simp [eq, Algebra.smul_def]
  have value : Pi.single j (φ (G j i) • a i) = φ χ • (single j i ((p : R) ^ k)).onTuples 𝒳 a := by
    simp [funext_iff, onTuples_apply, single_apply, ite_and, Pi.single_apply, eq_comm (a := j),
      entry, smul_comm (φ χ)]
  exact value ▸ h.smul_mem hy χ (shear a ha)

end ModP.SpectralMeasure
