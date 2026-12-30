import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Limits
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {J B B' W : Finset (Marked p)} {q : Marked p}
  {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {Z : Zeta Y C} {𝒯 𝒯' : Torus Y L} {η : L.G →* (Qp p)ˣ}
  {R A : Type} [CommRing R] [CommRing A] {f : Y.𝕋 →+* R} {w : Place p}
open Polynomial hiding C

theorem isFrob_frob (K : LimitField p) (w : Place p) : w.IsFrob K (frob K w) :=
  (w.exists_isFrob K).elim fun φ h => Classical.epsilon_spec (p := fun φ : K.toSubgroup => w.IsFrob K φ.1) ⟨⟨φ, h.1⟩, h⟩

theorem Torus.eps_σ (𝒯 : Torus Y L) : eps p 𝒯.σ = 1 := (L.mem_of_Ω 𝒯.σ.2.1 (D.Ω_fixed _ 𝒯.σ_mem.1)).2

theorem Torus.Spans.enl (h : 𝒯.Spans) (e : 𝒯.TorusEnlargement 𝒯') : 𝒯'.Spans := fun w hw f => by
  obtain ⟨c, hc⟩ := h w hw f
  refine ⟨fun j => ∑ i, if Fin.castLE e.le.k i = j then c i else 0, fun g => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simpa only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, e.le.l] using hc g

theorem Fields.TotallyRealLayer.isCyc_one : L.IsCyc 1 := ⟨L.isReal_one, fun _ _ => rfl⟩

theorem Fields.TotallyRealLayer.IsCyc.union (h : L.IsCyc η) (𝒯 : Torus Y L) : 𝒯.S ∪ L.ram η = 𝒯.S :=
  Set.union_eq_left.2 fun _ ⟨g, a, b⟩ => 𝒯.modulus.level.pPlaces_subset <|
    by_contra fun k => b (h.cyc g (Place.eps_eq_one_of_mem_I k a))

theorem Zeta.euler_map (j : R →+* A) (χ : L.G → R) : (Z.euler L f χ w).map j = Z.euler L (j.comp f) (fun g => j (χ g)) w := by
  simp [euler, Polynomial.map_comp, Polynomial.map_map]

theorem Imports.euler_eq (I : Imports Z) (hf : Y.Extends f) (χ : L.G →* Rˣ) (hR : w ∉ D.R) (hg : D.Good w) (hd : w.IsDeep L.K)
    {φ : L.G} (hφ : w.IsFrob L.K φ) (e : χ (frob L.K w) = χ φ) :
    Z.euler L f (χ ·) w = ((Y.rep L f).twist χ φ).charpolyRev := by
  have := congrArg ((compRingHom (Polynomial.C (χ φ : R) * X)).comp (mapRingHom (IsLocalization.lift (S := Y.Loc) hf)))
    (I.H_eq L w hR hg hd φ hφ)
  rw [charpolyRev, RingHom.map_det] at this
  refine Eq.trans (by simp [Zeta.euler, Polynomial.map_map, e, IsLocalization.lift_comp hf]) (this.trans (congrArg _ (Matrix.ext fun i j => ?_)))
  by_cases h : i = j <;> simp [Fam.rep, hf, h] <;> ring

theorem Imports.euler_aux (I : Imports Z) (hf : Y.Extends f) (χ : L.G →* Rˣ) (hR : w ∉ D.R) (hg : D.Good w) (hd : w.IsDeep L.K) :
    (Z.euler L f (χ ·) w).eval 1 = (1 - (Y.rep L f).twist χ (frob L.K w)).det := by
  rw [I.euler_eq hf χ hR hg hd (isFrob_frob _ _) rfl, charpolyRev, ← coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j
  by_cases h : i = j <;> simp [h]

theorem Imports.euler_line [Algebra ℤ_[p] R] (I : Imports Z) (hf : Y.Extends f) {χ η : L.G →* Rˣ} (h : 𝒯.IsTwist χ η)
    (hq : q ∈ 𝒯.Lines) : Z.euler L f (χ ·) q.w = ((Y.rep L f).twist χ (inK _ q.φ)).charpolyRev := by
  have hφ : q.w.IsFrob L.K (inK L.K.toSubgroup q.φ) := hq.1.coe_φ.symm ▸ hq.1.isFrob
  refine I.euler_eq hf χ (fun k => hq.2.1 (𝒯.modulus.R_subset k)) (𝒯.line_good hq _ (Place.mem_prime_self ..)) hq.1.deep hφ ?_
  have m := (hφ.isFrob_iff.1 (isFrob_frob L.K q.w)).1
  have := h.triv ((inK _ q.φ)⁻¹ * frob L.K q.w) (D.Ω_fixed _ (hq.1.moving.toAbsoluteGalois_eq_one_of_mem_inertia m)) fun i => (𝒯.coord i).hom.2.2 _ hq.2.1 _ m
  rwa [_root_.map_mul, map_inv, inv_mul_eq_one, eq_comm] at this

theorem Imports.line [Algebra ℤ_[p] R] [Algebra (Qp p) A] (I : Imports Z) (hf : Y.Extends f) {χ η : L.G →* Rˣ} (h : 𝒯.IsTwist χ η)
    {θ : Sys L.K A} {j : R →+* A} (hH : ∀ w, θ.H w = (Z.euler L f (χ ·) w).map j) :
    ∀ q ∈ 𝒯.Lines, (θ.H q.w).eval 1 = 0 ∧ θ.cof q ∈ (IsUnit.submonoid R).map j := fun q hq => by
  obtain ⟨-, -, a, b⟩ := h.line hf hq
  rw [Sys.cof, hH, I.euler_line hf h hq, derivative_map, eval_one_map, eval_one_map, a]
  exact ⟨j.map_zero, _, b.neg, j.map_neg _⟩

theorem Fields.TotallyRealLayer.IsReal.norm (h : L.IsReal η) (g) : ‖(η g : Qp p)‖ = 1 := by
  obtain ⟨n, hn⟩ := h.order
  refine IsOfFinOrder.norm_eq_one (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos n, ?_⟩)
  exact congrArg Units.val (hn g)

namespace Zeta
variable (Z 𝒯) (s : Seq Y)

theorem sys_H (τ x) (χ : L.G →* (Qp p)ˣ) (w) : (Z.sys L τ x χ).H w = (Z.euler L x.toRingHom (χ ·) w).map (algebraMap _ C) :=
  by rw [euler_map]; rfl

theorem coe_char (h : L.IsReal η) (g) : ((valChar C (fun t => 𝒯.twist (Z.crit 𝒯 t) * η) g : Val p C) : Lim C) =
    Lim.of C fun t => ((𝒯.twist (Z.crit 𝒯 t) * η) g : Qp p) :=
  coe_valChar C (fun t g => by
    simpa only [sub_add_cancel] using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (𝒯.norm_twist (Z.crit 𝒯 t) h g).le norm_one.le)) g

theorem flat_H (h : L.IsReal η) (w) : (Z.flat 𝒯 s η).H w =
    (Z.euler L (s.val C) (valChar C (fun t => 𝒯.twist (Z.crit 𝒯 t) * η) ·) w).map (Val p C).subtype := by
  rw [euler_map]
  exact congrArg (Z.euler L _ · w) (funext fun g => (Z.coe_char 𝒯 h g).symm)

theorem flat_m (T F) : (Z.flat 𝒯 s η).m T F =
    Lim.mk fun t => Z.scale L t * (Z.sys L Y.τ₁ (s.x t.1) (𝒯.twist (Z.crit 𝒯 t) * η)).m T F := rfl

theorem flat_raw_eq_lim_scale_mul (T J) : (Z.flat 𝒯 s η).raw T J =
    Lim.mk fun t => Z.scale L t * (Z.sys L Y.τ₁ (s.x t.1) (𝒯.twist (Z.crit 𝒯 t) * η)).raw T J := rfl

theorem isTwist (h : L.IsReal η) : 𝒯.IsTwist (valChar C fun t => 𝒯.twist (Z.crit 𝒯 t) * η) (valChar C fun _ => η) := by
  have e := coe_valChar C (χ := fun _ => η) fun _ g => (h.norm g).le
  have k := fun t => 𝒯.isTwist (Z.crit 𝒯 t) h
  refine ⟨fun g => Subtype.ext ?_, fun g a => Units.ext (Subtype.ext ?_), fun g a b => Units.ext (Subtype.ext ?_)⟩
  · rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow, e, Z.coe_char 𝒯 h, Z.coe_char 𝒯 h]
    change _ = Lim.of C (fun _ => zq (eps p g : ℤ_[p])) * _
    rw [← _root_.map_mul, ← _root_.map_pow, ← _root_.map_mul]
    exact congrArg _ (funext fun t => (k t).conj g)
  · rw [e, h.triv g a]; exact (Lim.of C).map_one
  · simp only [Z.coe_char 𝒯 h, fun t => (k t).triv g a b]; exact (Lim.of C).map_one

theorem euler_coeff (χ : L.G → R) (n) : (Z.euler L f χ w).coeff n = f ((Z.H L w).coeff n) * χ (frob L.K w) ^ n := by
  rw [euler, comp_C_mul_X_coeff, coeff_map]

theorem euler_sum (χ : L.G → R) (c : ℕ → R) :
    ((Z.euler L f χ w).sum fun n a => a * c n) = ∑ n ∈ (Z.H L w).support, (Z.euler L f χ w).coeff n * c n :=
  sum_eq_of_subset _ (by simp) fun n h => by
    rw [mem_support_iff] at h ⊢
    exact fun k => h (by simp [euler_coeff, k])

theorem flat_coeff (w n) : ((Z.flat 𝒯 s η).H w).coeff n =
    Lim.mk fun t => ((Z.sys L Y.τ₁ (s.x t.1) (𝒯.twist (Z.crit 𝒯 t) * η)).H w).coeff n := by
  simp only [flat, sys, euler_coeff]; rfl

end Zeta

namespace Imports
variable (I : Imports Z) (𝒯) (s : Seq Y)
include I

theorem flat_norm (h : L.IsReal η) : (Z.flat 𝒯 s η).NormRel (𝒯.S ∪ L.ram η) := by
  have k := fun t : Idx => (I.point Y.τ₁ (s.x t.1)).norm L 𝒯 _ (Z.crit_mem 𝒯 t) η h
  refine ⟨(k 0).level, fun w a g b => ?_, fun T a b w c φ d F e => ?_⟩
  · ext n; simp only [Z.flat_coeff, fun t => (k t).H_smul w a g b]
  have s1 : ∀ c : ℕ → Lim C, (((Z.flat 𝒯 s η).H w).sum fun n a => a * c n) =
    ∑ n ∈ (Z.H L w).support, ((Z.flat 𝒯 s η).H w).coeff n * c n := fun c => by simp only [Zeta.flat, Z.euler_sum]
  have s2 : ∀ x χ (c : ℕ → C), (((Z.sys L Y.τ₁ x χ).H w).sum fun n a => a * c n) =
    ∑ n ∈ (Z.H L w).support, ((Z.sys L Y.τ₁ x χ).H w).coeff n * c n := fun _ _ c => by simp only [Zeta.sys, Z.euler_sum]
  rw [s1]
  simp only [Z.flat_m, Z.flat_coeff, ← _root_.map_mul, ← _root_.map_sum]
  refine congrArg _ (funext fun t => ?_)
  rw [(k t).norm T a b w c φ d F e, s2, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => mul_left_comm ..

theorem flat_line (h : L.IsReal η) : ∀ q ∈ 𝒯.Lines, ((Z.flat 𝒯 s η).H q.w).eval 1 = 0 ∧
    (Z.flat 𝒯 s η).cof q ∈ (IsUnit.submonoid _).map (Val p C).subtype := I.line s.extends (Z.isTwist 𝒯 h) (Z.flat_H 𝒯 s h)

variable {𝒯}

theorem flat_mem (h : 𝒯.Full) (hs : s.Generic) (hJ : Y.Probes L J) : (Z.flat 𝒯 s 1).raw 𝒯.S J ∈ Val p C := by
  obtain ⟨f, hf⟩ := Z.exists_bd 𝒯 s
  let _ := f.toAlgebra
  obtain ⟨n, Q, rfl⟩ : ∃ (n : ℕ) (Q : Fin n ↪ Marked p), Finset.univ.map Q = J :=
    ⟨_, J.equivFin.symm.toEmbedding.trans (.subtype _), by rw [← Finset.map_map]; simp [Finset.attach_map_val]⟩
  have m := fun i => 𝒯.testPrime_mem_lines (hJ.1 (Q i) (by simp))
  choose ℓ hℓ using fun i => ((Z.isTwist 𝒯 L.isReal_one).line s.extends (m i)).2.1
  obtain ⟨_, d, hd, -⟩ := I.GaloisNumberTheorem L 𝒯 s 1 h hs one_pos (fun g hg => by
    rw [pow_one, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    simp [D.eps_K g hg.1]) hf _ Q hJ ℓ hℓ
  rw [hd]
  exact mul_mem (prod_mem fun i _ => (I.flat_line 𝒯 s L.isReal_one _ (m i)).2.elim fun a h => h.2 ▸ a.2) (d _).2

end Imports
end ArtinSoluble.D
