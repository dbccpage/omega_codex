import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.SuccessiveIntegration
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PuncturedDisc.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
open C.Rec Loc
open PuncturedDisc₂ (Fn)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K} {Λ : Legs F}
  {J R S : Type} [LinearOrder J] [Fintype J] [NormedCommRing R] [NormedAlgebra ℂ_[p] R]
open Blk (H Spec AvoidsH2Collisions push)

variable (R) in
def xw (w : Emb p K → ℕ) : Kˣ →ₜ* Rˣ := push (algebraMap ℂ_[p] R) (continuous_algebraMap _ _) (algHom (w ·))
theorem xw_eq_algebraMap_prod (w : Emb p K → ℕ) (u) : (xw R w u : R) = algebraMap ℂ_[p] R (∏ τ, cEmb τ u ^ w τ) := by
  rw [xw, Blk.push_apply, algHom_apply]; simp only [zpow_natCast]; rfl
theorem val_mul (δ η : Kˣ →ₜ* Rˣ) (u) : ((δ * η) u : R) = δ u * η u := rfl

def Const (θ : Kˣ →ₜ* Rˣ) (ϑ : Kˣ →ₜ* ℂ_[p]ˣ) : Prop := IsLocallyConstant ϑ ∧ ∀ u : Kˣ, ‖(u : K)‖ = 1 → (θ u : R) = algebraMap ℂ_[p] R (ϑ u)

theorem Const.prod {θ : J → Kˣ →ₜ* Rˣ} {ϑ : J → _} (h : ∀ j, Const (θ j) (ϑ j)) (e) : Const (chr θ e) (chr ϑ e) := by
  induction e using Multiset.induction with
  | empty => exact ⟨.const _, fun _ _ => (map_one (algebraMap ℂ_[p] R)).symm⟩
  | cons j e ih => rw [chr_cons, chr_cons]; exact ⟨(h j).1.mul ih.1, fun u n => by rw [val_mul, val_mul, map_mul, (h j).2 u n, ih.2 u n]⟩

theorem Const.smooth {θ : Kˣ →ₜ* Rˣ} {ϑ} (h : Const θ ϑ) : IsLocallyConstant θ := (IsLocallyConstant.iff_eventually_eq _).2 fun u => by
  rw [← map_mul_left_nhds_one, eventually_map]
  filter_upwards [h.1.eventually_eq 1, ((IsUltrametricDist.isOpen_sphere (0 : K) one_ne_zero).preimage Units.continuous_val).eventually_mem (x := 1) (by simp)] with v a b
  rw [map_mul, mul_eq_left, Units.ext_iff, h.2 v (mem_sphere_zero_iff_norm.1 b), a]; simp

variable [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S] [NormedAlgebra ℂ_[p] S] [IsScalarTower (PadicAlgCl p) ℂ_[p] S]
  (hp : p ≠ 2)
variable (Λ)

theorem shift_mul_xw (θ : Kˣ →ₜ* Rˣ) (w : Emb p K → ℕ) : Blk.Shift w (θ * xw R w) θ := fun u => by
  rw [val_mul, xw_eq_algebraMap_prod, IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] R]; simp only [map_prod, map_pow]; rfl

def Residues (δ : Kˣ →ₜ* Rˣ) (w : Emb p K → ℕ) (b : Kˣ → Fn Λ R) (r : Emb p K → R) : Prop :=
  ∃ h : b ∈ PuncturedDisc₂.Fn.Z1 Λ δ, PuncturedDisc₂.cl Λ δ ⟨b, h⟩ = ∑ σ, ((∏ τ, Λ.per σ τ ^ w τ) • r σ) • (PuncturedDisc₂.frame Λ hp).exp δ σ

variable (R) in
def lw (w : Emb p K → ℕ) : Fn Λ R := ∏ τ, PuncturedDisc₂.Fn.ell Λ R τ ^ w τ
theorem eval_lw_eq_prod_pow (w y) : (lw Λ R w).ev y = algebraMap ℂ_[p] R (∏ τ, Λ.l τ y ^ w τ) := by simp [lw]
theorem smul_lw_eq_cv_mul (w u) : u • lw Λ R w = cv Λ (xw R w) u * lw Λ R w := PuncturedDisc₂.Fn.ext fun y => by
  rw [PuncturedDisc₂.Fn.ev_act, map_mul, eval_cv, xw_eq_algebraMap_prod, eval_lw_eq_prod_pow, eval_lw_eq_prod_pow, ← map_mul]
  simp only [← Finset.prod_mul_distrib, ← mul_pow, Legs.l, ← Cover.q_smul]; rfl
include hp
theorem isLeftRegular_lw (w) : IsLeftRegular (lw Λ R w) := (IsRegular.prod fun τ _ => (PuncturedDisc₂.isRegular_ell Λ R hp τ).pow _).1

theorem Const.splits {θ : Kˣ →ₜ* Rˣ} {ϑ} (h : Const θ ϑ) (ram : ∃ u : Kˣ, ‖(u : K)‖ = 1 ∧ ϑ u ≠ 1) {w : Emb p K → ℕ} (pos : ∀ τ, 0 < w τ) (N) :
    Splits (lw Λ R w) (cv Λ θ) fun b g => ∃ r, IsFlat N θ g r ∧ Residues Λ hp (θ * xw R w) w b r := fun M b cb e => by
  have tw (δ : Kˣ →ₜ* Rˣ) (u f) : PuncturedDisc₂.Fn.tw δ u f = cv Λ δ u * u • f := by ext; simp
  have z : b ∈ PuncturedDisc₂.Fn.Z1 Λ (θ * xw R w) := ⟨cb, fun u v => isLeftRegular_lw Λ hp w (by simp only [e, tw, smul_mul', smul_lw_eq_cv_mul, characterValue_mul₄]; ring)⟩
  obtain ⟨f, g, c, r, cc, e1, e2, o, -, q⟩ := PuncturedDisc₂.exists_normal Λ hp (shift_mul_xw θ w) pos h.1 h.2 ram (N + (∑ τ, w τ) * M) ⟨b, z⟩
  obtain ⟨d, dv⟩ : lw Λ R w ∣ (∏ τ, PuncturedDisc₂.Fn.ell Λ R τ) ^ ∑ τ, w τ := by
    rw [← Finset.prod_pow]; exact Finset.prod_dvd_prod_of_dvd _ _ fun τ m => pow_dvd_pow _ (Finset.single_le_sum (by simp) m)
  refine ⟨f, g, fun u => (∏ τ, PuncturedDisc₂.Fn.ell Λ R τ) ^ N * d ^ M * c u, continuous_const.mul cc, ⟨r, fun σ u n => (o σ u n).trans ?_, z, q⟩, fun u => ?_, fun u => ?_⟩
  · exact ((Asymptotics.isBigO_refl _ _).mul ((l_bdd Λ σ _).pow _)).congr (fun _ => (pow_add ..).symm) (by simp)
  · rw [← tw, e2, pow_add, pow_mul, dv]; ring
  · have : lw Λ R w * _ = _ := e1 u
    simp only [tw, characterValue_mul₄, smul_add, smul_mul', smul_lw_eq_cv_mul] at this ⊢
    linear_combination this

variable {δ : J → Kˣ →ₜ* Rˣ} (x : R →A[ℂ_[p]] ℂ_[p])
  (no : ∀ e : J → ℕ, e ≠ 0 → ∑ j, e j ≤ 2 ^ Fintype.card J → AvoidsH2Collisions (push x.toRingHom x.cont (∏ j, δ j ^ e j)))
include no

theorem exists_kills : ∃ g, x g ≠ 0 ∧ ∀ j (e : Multiset J), e.card < 2 ^ Fintype.card J → Kills (algebraMap R (Fn Λ R) g) (cv Λ (δ j * chr δ e)) := by
  have lin : Blk.IsLin p x.toRingHom := (x.toAlgHom.restrictScalars (PadicAlgCl p)).commutes
  have H (e : Σ n : Fin (2 ^ Fintype.card J), Sym J (n + 1)) := PuncturedDisc₂.exists_killsH2 Λ hp x ((lin.isHom x.cont).spec (chr δ e.2.1)) (by
    have s : ∑ j, e.2.1.count j = e.1 + 1 := (Multiset.sum_count_eq_card (by simp)).trans e.2.2
    rw [chr, Finset.prod_multiset_map_count, Finset.prod_subset (Finset.subset_univ _) fun j _ n => by rw [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 n), pow_zero]]
    exact no _ (fun z => by rw [z] at s; simp at s) (s.trans_le e.1.2))
  choose g ne k using H
  refine ⟨∏ e, g e, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun e _ => ne e, fun j e l z cz hz => ?_⟩
  let t : Σ n : Fin (2 ^ Fintype.card J), Sym J (n + 1) := ⟨⟨_, l⟩, j ::ₘ e, by simp⟩
  obtain ⟨d, q⟩ := Finset.dvd_prod_of_mem g (Finset.mem_univ t)
  have k : PuncturedDisc₂.Fn.KillsH2 Λ (δ j * chr δ e) (g t) := chr_cons δ e j ▸ k t
  generalize δ j * chr δ e = η at *
  obtain ⟨b, cb, h⟩ := k z cz fun u v w => by rw [← hz]; ext; simp
  refine ⟨(d • b ·), cb.const_smul d, fun u v => PuncturedDisc₂.Fn.ext fun y => ?_⟩
  have := congrArg (PuncturedDisc₂.Fn.ev y) (h u v)
  simp [q] at this ⊢
  linear_combination d * this

variable (S) in
theorem exists_integrand_blocks (b : ∀ j, H (δ j)) : ∃ (Φ : Node Λ J → R) (g : R), Adm .univ Φ ∧ x g ≠ 0 ∧
    ∀ (f : R →A[ℂ_[p]] S) (η : J → Kˣ →ₜ* Sˣ) (h : ∀ j, Spec f.toRingHom (δ j) (η j)) (w : Emb p K → ℕ) (θ : J → Kˣ →ₜ* Sˣ) (ϑ : J → _) N, (∀ τ, 0 < w τ) →
    (∀ j, η j = θ j * xw S w) → (∀ j, Const (θ j) (ϑ j)) → (∀ e : Multiset J, 0 < e.card → e.card ≤ 2 ^ Fintype.card J → ∃ u : Kˣ, ‖(u : K)‖ = 1 ∧ chr ϑ e u ≠ 1) →
    ∃ (Ψ : Node Λ J → S) (a : J → Emb p K → S) (c : _), Adm .univ Ψ ∧ (∀ ω, (∀ j, ω.tip j ≠ .root) → Ψ ω = f (Φ ω)) ∧
      (∀ j, (h j).map (b j) = ∑ σ, a j σ • (PuncturedDisc₂.frame Λ hp).exp _ σ) ∧ HasRes N .univ θ (fun ω => (∏ j, ∏ τ, Λ.l τ (ω.y j) ^ w τ) • Ψ ω) c ∧
      ∀ σ : J → Emb p K, f g * ∏ j, a j (σ j) = (∏ j, ∏ τ, Λ.per (σ j) τ ^ w τ) • c σ := by
  obtain ⟨g, ne, kill⟩ := exists_kills Λ hp x no
  choose z hz using fun j => PuncturedDisc₂.cl_surjective Λ (δ j) (b j)
  obtain ⟨Φ, n, adm, H⟩ := exists_integrand S kill z le_rfl
  refine ⟨Φ, ∏ j, g ^ n j, adm, by simp [Finset.prod_eq_zero_iff, ne], fun f η h w θ ϑ N pos e con ram => ?_⟩
  obtain rfl := funext e
  obtain ⟨Ψ, r, adm, same, q, res⟩ := H ⟨f, θ, xw S w, lw Λ S w, N, fun j => Residues Λ hp (θ j * xw S w) w, isLeftRegular_lw Λ hp w,
    fun e => (Const.prod con e).smooth, fun j => (h j).eq, smul_lw_eq_cv_mul Λ w, fun j e l => by
      have := (Const.prod con (j ::ₘ e)).splits Λ hp (ram _ (by simp) (by simpa)) (w := (w · * (e.card + 1))) (by simpa) N
      rw [show lw Λ S (w · * (e.card + 1)) = lw Λ S w ^ (e.card + 1) by simp only [lw, pow_mul, Finset.prod_pow], chr_cons] at this
      intro M b cb z
      obtain ⟨f, g, c, cc, ⟨r, a, q⟩, k⟩ := this M b cb z
      exact ⟨f, g, c, cc, ⟨r, a, by rintro rfl; simpa using q⟩, k⟩⟩
  choose B hB using fun j => (PuncturedDisc₂.exists_basis Λ hp (shift_mul_xw (θ j) w) pos (con j).1 (con j).2
    (by simpa [chr] using ram {j} (by simp) (by simpa using Nat.one_le_two_pow))).2
  simp only [eval_lw_eq_prod_pow, ← map_prod, ← Algebra.smul_def] at res
  refine ⟨Ψ, fun j => (B j).repr ((h j).map (b j)), _, adm, same, fun j => by rw [← hB, (B j).sum_repr], res, fun σ => ?_⟩
  rw [map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_smul]
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨m, q⟩ := q j
  have := (PuncturedDisc₂.map_cl f (h j) (b := g ^ n j • z j) (b' := ⟨_, m⟩) fun _ => rfl).trans q
  rw [map_smul, hz, LinearMap.map_smulₛₗ, ← hB] at this
  replace := congrArg ((B j).repr · (σ j)) this
  beta_reduce at this
  rwa [(B j).repr_sum_self, map_smul] at this
end ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
