import Gln.GaussianModel.ArthurParameters.Spectrum.HeckeDoubleCosetSum

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters
open NumberField IsDedekindDomain Matrix
variable {ι n E : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field E] [NumberField E] {C : Cartan ι} (G : Chevalley C n)
  (v : HeightOneSpectrum (𝓞 E)) (g : ι → ℂˣ) (μ ν : ι → ℤ)

def Spectrum.disc : Chevalley.Disc (v.adicCompletionIntegers E) (v.adicCompletion E) := (exists_disc v).choose

instance : (Spectrum.disc v).IsField := (Spectrum.exists_disc v).choose_spec.1
theorem Spectrum.valued_disc : Valued.v (disc v).τ.1 = WithZero.exp (-1 : ℤ) := (exists_disc v).choose_spec.2

namespace Chevalley
open _root_.ArthurParameters.Spectrum

theorem mem_integral_hyper {x} : x ∈ G.integral v ↔ x.1 ∈ G.hyper (disc v) := by
  rw [hyper_eq, scheme_eq_points]
  rfl

def transl : G.points (v.adicCompletion E) := ⟨G.cochar μ (disc v).τ, G.cochar_mem _ _⟩

theorem coe_transl : (G.transl v μ).1 = G.cochar μ (disc v).τ := rfl
theorem transl_add : G.transl v (μ + ν) = G.transl v μ * G.transl v ν := Subtype.ext (G.cochar_add ..)
@[simp] theorem transl_zero : G.transl v 0 = 1 := Subtype.ext (G.cochar_zero _)

def busemann (x : G.points (v.adicCompletion E)) : ι → ℤ := (G.iwasawa _ (disc v) C.isRegular_reg (G.points_le_scheme x.2)).choose

theorem busemann_spec (x) :
    ∃ u : G.points (v.adicCompletion E), u.1 ∈ G.U _ C.reg ∧ ∃ k ∈ G.integral v, x = u * G.transl v (G.busemann v x) * k := by
  obtain ⟨u, hu, _, p, e⟩ := (G.iwasawa _ (disc v) C.isRegular_reg (G.points_le_scheme x.2)).choose_spec.1
  obtain ⟨k, hk, rfl⟩ := exists_integral G v p
  exact ⟨⟨u, G.U_le_points _ hu⟩, hu, k, hk, Subtype.ext e⟩

variable {G v μ} in
theorem busemann_eq {x u k} {ϖ : (v.adicCompletion E)ˣ} (hk : k ∈ G.integral v) (hu : u ∈ G.U _ C.reg) (val : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ))
    (e : Subtype.val x = u * G.cochar μ ϖ * k.1) : G.busemann v x = μ := by
  have : ⟨_, G.cochar_mem μ ((disc v).τ⁻¹ * ϖ)⟩ ∈ G.integral v := (G.mem_integral_iff v).2 fun a b => by
    simp only [coe_cochar, diagonal_apply]
    split_ifs
    exacts [by simp [HeightOneSpectrum.mem_adicCompletionIntegers, val, valued_disc, ← WithZero.exp_add], zero_mem _]
  refine ((G.iwasawa _ (disc v) C.isRegular_reg (G.points_le_scheme x.2)).choose_spec.2 μ
    ⟨u, hu, _, (G.mem_integral_hyper v).1 (mul_mem this hk), ?_⟩).symm
  rw [e, Subgroup.coe_mul, ← mul_assoc, mul_assoc u _ (G.cochar _ _)]
  simp only [cochar_eq, ← map_mul, Pi.mul_def, ← mul_zpow, mul_inv_cancel_left]

variable {G v} in
theorem busemann_mul {u k : G.points (v.adicCompletion E)} (hu : u.1 ∈ G.U _ C.reg) (hk : k ∈ G.integral v) (x) :
    G.busemann v (u * G.transl v μ * x * k) = μ + G.busemann v x := by
  obtain ⟨u', hu', k', hk', e⟩ := G.busemann_spec v x
  generalize G.busemann v x = ν at *
  refine busemann_eq (mul_mem hk' hk) (mul_mem hu (G.conj_mem_U (p := G.cochar μ (disc v).τ) _ (G.cochar_eq μ (disc v).τ ▸ G.torus_mem_P _ _) hu'))
    (valued_disc v) ?_
  simp only [e, Subgroup.coe_mul, coe_transl, cochar_add, mul_assoc, inv_mul_cancel_left]

@[simp] theorem busemann_transl : G.busemann v (G.transl v μ) = μ := busemann_eq (one_mem _) (one_mem _) (valued_disc v) (by simp [coe_transl])
@[simp] theorem busemann_one : G.busemann v 1 = 0 := G.transl_zero v ▸ G.busemann_transl v 0

variable {G v} in
theorem busemann_mul_integral (x) {k} (hk : k ∈ G.integral v) : G.busemann v (x * k) = G.busemann v x := by
  simpa using busemann_mul 0 (u := 1) (one_mem _) hk x

def planeWave (x : G.points (v.adicCompletion E)) : ℂ := ∏ i, (g i / v.asIdeal.absNorm : ℂ) ^ G.busemann v x i

theorem isPlaneWave : G.IsPlaneWave v g (G.planeWave v g) := fun _ _ _ _ _ hk hu val e => by
  rw [planeWave, busemann_eq hk (G.isUnipotent_iff.1 hu) val e]

variable {G v g} in
theorem IsPlaneWave.eq {f} (h : G.IsPlaneWave v g f) : f = G.planeWave v g := funext fun x =>
  let ⟨u, hu, k, hk, e⟩ := G.busemann_spec v x
  h x u _ _ k hk (G.isUnipotent_iff.2 hu) (valued_disc v) congr($e.1)

@[simp] theorem planeWave_one : G.planeWave v g 1 = 1 := by simp [planeWave]

theorem planeWave_mul_integral (x k) (hk : k ∈ G.integral v) : G.planeWave v g (x * k) = G.planeWave v g x := by
  simp only [planeWave, busemann_mul_integral x hk]

theorem _root_.ArthurParameters.Spectrum.absNorm_ne_zero : v.asIdeal.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot

theorem planeWave_ne_zero (x) : G.planeWave v g x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (div_ne_zero (g i).ne_zero (Nat.cast_ne_zero.2 (absNorm_ne_zero v)))

theorem planeWave_mul {u : G.points (v.adicCompletion E)} (hu : u.1 ∈ G.U _ C.reg) (x) :
    G.planeWave v g (u * G.transl v μ * x) = (∏ i, (g i / v.asIdeal.absNorm : ℂ) ^ μ i) * G.planeWave v g x := by
  rw [planeWave, ← mul_one (_ * x), busemann_mul μ hu (one_mem _), planeWave, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (div_ne_zero (g i).ne_zero (Nat.cast_ne_zero.2 (absNorm_ne_zero v))) _ _

theorem hecke_planeWave (x a) : G.hecke v x (fun y => G.planeWave v g (a * y)) = G.hecke v x (G.planeWave v g) * G.planeWave v g a := by
  obtain ⟨u, hu, k, hk, e⟩ := G.busemann_spec v a
  obtain ⟨s, sum⟩ := hecke_eq_sum G v x
  have : G.hecke v x (fun y => G.planeWave v g (k * y)) = G.hecke v x (G.planeWave v g) := cosetSum_mul_left _ x (G.planeWave_mul_integral v g) ⟨k, hk⟩
  rw [← this, sum, sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_lhs => rw [e, mul_assoc, G.planeWave_mul v g _ hu]
  exact mul_comm _ _

end Chevalley
end ArthurParameters
