import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.Cochain
noncomputable section
set_option linter.unusedSectionVars false
open scoped Topology
namespace ArtinAllFields.Cx.BruhatCochains
open Finset Kron.EulerLocalisation
variable {F R V : Type} [NormedField F] [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ} (χ θ : Fˣ →* R) (ρ : F × Fˣ → V →ₗ[R] V)
  (ev : V →ₗ[R] R) (σ : F × Fˣ → V) (τ : V →ₗ[R] List (F × Fˣ) → R)

def SmoothAffineCochains : Submodule R (V →ₗ[R] List (F × Fˣ) → R) where
  carrier := {m | ∀ w, m w ∈ LocallyConstantCochains _ R ∧ ∀ γ, m (ρ γ w) = χ γ.2 • pull (affineMul γ) (m w)}
  zero_mem' := by simp
  add_mem' a b w := ⟨add_mem (a w).1 (b w).1, by simp [(a w).2, (b w).2]⟩
  smul_mem' r _ a w := ⟨Submodule.smul_mem _ r (a w).1, fun γ => by simp only [LinearMap.smul_apply, (a w).2, pull_smul]; exact smul_comm _ _ _⟩

structure IsKos (I : Ideal R) (a : Fin n → R) (c : R) (m : Finset (Fin n) → V →ₗ[R] List (F × Fˣ) → R) : Prop where
  mem : ∀ k, a k ∈ I
  span : ∀ x, c * (θ x - 1) ∈ Ideal.span (Set.range a)
  co : ∀ J, m J ∈ SmoothAffineCochains χ ρ
  rel : ∀ J w, D (m J w) = ∑ k ∈ Jᶜ, kos a J k • m (insert k J) w
  top : m univ = 0
  res : ∀ w g, m ∅ w [g] - c * ev w ∈ I

structure IsExt : Prop where
  ev_ρ : ∀ γ w, ev (ρ γ w) = χ γ.2 * θ γ.2 * ev w
  ev_σ : ∀ g, ev (σ g) = 1
  ρ_σ : ∀ γ g, ρ γ (σ (affineMul γ g)) = (χ γ.2 * θ γ.2) • σ g
  lc : IsLocallyConstant σ
  sm : ∀ w, τ w ∈ LocallyConstantCochains _ R
  nil : ∀ w, τ w [] = 0
  closed : ∀ w, ev w = 0 → D (τ w) = 0
  eqv : ∀ γ w, ev w = 0 → τ (ρ γ w) = χ γ.2 • pull (affineMul γ) (τ w)

def ext : V →ₗ[R] List (F × Fˣ) → R := τ - ev.smulRight fun s => τ (σ (s.headD (tor 1))) s

theorem ext_apply (w s) : ext ev σ τ w s = τ (w - ev w • σ (s.headD (tor 1))) s := by simp [ext]

def bdry : List Fˣ → R := pull tor (D (ext ev σ τ (σ (tor 1))))

def CoT : Submodule R (List Fˣ → R) where
  carrier := {c | c ∈ LocallyConstantCochains _ R ∧ ∀ x : Fˣ, pull (x * ·) c = θ x • c}
  zero_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, by simp [a.2, b.2]⟩
  smul_mem' r _ a := ⟨Submodule.smul_mem _ r a.1, fun x => by rw [pull_smul, a.2, smul_comm]⟩

theorem pull_tor (x : Fˣ) (c : List (F × Fˣ) → R) : pull (x * ·) (pull tor c) = pull tor (pull (affineMul (tor x)) c) := by
  simp [pull_pull, affineMul, tor]

variable {χ θ ρ ev σ τ} {π : Fˣ}

theorem CoT.infl {c} (hc : c ∈ CoT θ) (γ : F × Fˣ) : pull (affineMul γ) (pull Prod.snd c) = θ γ.2 • pull Prod.snd c := by
  rw [← pull_smul, ← hc.2, pull_pull, pull_pull]; rfl

namespace IsExt
variable (h : IsExt χ θ ρ ev σ τ)
include h

theorem scalar {b} (sm : b ∈ LocallyConstantCochains (F × Fˣ) R) (eqv : ∀ γ, pull (affineMul γ) b = θ γ.2 • b) : ev.smulRight b ∈ SmoothAffineCochains χ ρ := fun w =>
  ⟨Submodule.smul_mem _ _ sm, fun γ => by simp only [LinearMap.smulRight_apply, h.ev_ρ, pull_smul, eqv]; module⟩

theorem ext_mem : ext ev σ τ ∈ SmoothAffineCochains χ ρ := fun w => by
  refine ⟨fun Y _ y₀ s => ?_, fun γ => funext fun s => ?_⟩
  · obtain _ | ⟨g, s⟩ := s
    · exact .of_forall fun _ => rfl
    filter_upwards [(h.lc.comp_continuous g.continuous).eventually_eq y₀, h.sm (w - ev w • σ (g y₀)) Y y₀ (g :: s)] with y h1 h2
    simpa only [ext_apply, List.map_cons, List.headD_cons, show σ (g y) = σ (g y₀) from h1] using h2
  · obtain _ | ⟨g, s⟩ := s
    · simp only [Pi.smul_apply, pull_apply, List.map_nil, ext_apply, h.nil, smul_zero]
    have := congrFun (h.eqv γ (w - ev w • σ (affineMul γ g)) (by simp [h.ev_σ])) (g :: s)
    rw [map_sub (ρ γ), map_smul, h.ρ_σ, smul_smul, mul_comm, ← h.ev_ρ] at this
    simpa only [Pi.smul_apply, pull_apply, ext_apply, List.map_cons, List.headD_cons] using this

theorem exists_bound (hπ : ‖(π : F)‖ < 1) : bdry ev σ τ ∈ CoT θ ∧ ∃ t ∈ SmoothAffineCochains χ ρ, ∀ w, D (t w) = ev w • pull Prod.snd (bdry ev σ τ) := by
  set z := D (ext ev σ τ (σ (tor 1))) with hz
  have Dt : ∀ w, D (ext ev σ τ w) = ev w • z := fun w => by
    have k : ev (w - ev w • σ (tor 1)) = 0 := by simp [h.ev_σ]
    rw [← sub_eq_zero, hz, ← D_smul, ← map_sub, ← map_smul, ← map_sub, ext, LinearMap.sub_apply, LinearMap.smulRight_apply, k, zero_smul,
      sub_zero, h.closed _ k]
  have sm : z ∈ LocallyConstantCochains _ R := LocallyConstantCochains.D (h.ext_mem _).1
  have eqv : ∀ γ, pull (affineMul γ) z = θ γ.2 • z := fun γ => by
    have := Dt (ρ γ (σ (tor 1)))
    rwa [(h.ext_mem _).2, D_smul, D_pull, h.ev_ρ, h.ev_σ, mul_one, mul_smul, ((Group.isUnit γ.2).map χ).smul_left_cancel] at this
  have mem : pull tor z ∈ CoT θ := ⟨LocallyConstantCochains.pull sm (by unfold tor; fun_prop), fun x => by rw [pull_tor, eqv]; rfl⟩
  obtain ⟨b, smb, eqb, Db⟩ := exists_primitive (θ := θ) hπ (sub_mem sm (LocallyConstantCochains.pull mem.1 continuous_snd))
    (fun γ => by rw [map_sub, eqv, CoT.infl mem, smul_sub]) (by rw [map_sub, pull_pull, pull_pull]; exact sub_self _)
    (by simp only [map_sub, D_pull, hz, D_D, map_zero, sub_self])
  refine ⟨mem, _, add_mem h.ext_mem (h.scalar smb eqb), fun w => ?_⟩
  rw [LinearMap.add_apply, map_add, Dt, LinearMap.smulRight_apply, D_smul, Db, bdry, ← hz]; module

theorem exists_kos (hπ : ‖(π : F)‖ < 1) {I : Ideal R} (hI : ∀ x, θ x - 1 ∈ I) (t : Fin (n + 1) → Additive Fˣ) {c₀ : R}
    (per : ∀ H ≥ I, ω 1 (.ofFn t) (bdry ev σ τ) ∈ H → c₀ ∈ H) : ∃ (c : R) (m : _), c - c₀ ∈ I ∧ IsKos χ θ ρ ev I (fun k => θ (t k).toMul - 1) c m := by
  obtain ⟨mz, b, mb, Db⟩ := h.exists_bound hπ
  have cl : D (bdry ev σ τ) = 0 := by rw [bdry, D_pull, D_D, map_zero]
  generalize bdry ev σ τ = z at *
  let a := fun k => θ (t k).toMul - 1
  obtain ⟨e, l, mem, top, rel, hl, val⟩ := exists_koszul a t (G := CoT θ) (fun c hc k => by
    have e : ∀ x : Additive Fˣ, T x c = θ x.toMul • c := fun x => hc.2 x.toMul
    exact ⟨⟨LocallyConstantCochains.prism hc.1 (continuous_const_mul (t k).toMul), fun x => (T_ι (Additive.ofMul x) _ c).trans (by rw [e]; exact prism_smul _ _ _)⟩,
      by rw [e, sub_smul, one_smul]⟩) mz cl univ
  replace rel : ∀ J, D (e J) = ∑ k ∈ Jᶜ, kos a J k • e (insert k J) := fun J => rel J (subset_univ _)
  obtain ⟨r, i, hi, hr⟩ := Ideal.mem_span_singleton_sup.1 <| per (.span {e ∅ [1]} ⊔ I) le_sup_right <| by
    rw [List.ofFn_eq_map]
    refine (ω_perm z 1 ((Multiset.coe_eq_coe.1 hl).map t) (Ideal.span {e ∅ [1]} ⊔ I).toAddSubgroup).1 ?_
    rw [← List.append_nil (l.map t), ← val]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have e0 : ∀ x, e ∅ [x] = θ x * e ∅ [1] := fun x => by simpa [pull_apply] using congrFun ((mem ∅).2 x) [1]
  show ∃ (c : R) (m : _), c - c₀ ∈ I ∧ IsKos χ θ ρ ev I a c m
  let u : Finset (Fin (n + 1)) → R := fun J => if J = univ then 1 else 0
  refine ⟨r * e ∅ [1], fun J => r • (ev.smulRight (pull Prod.snd (e J - u J • z)) - (∑ k ∈ Jᶜ, kos a J k * u (insert k J)) • b),
    by rw [← hr]; simpa, fun k => hI _, fun x => ?_, fun J => ?_, fun J w => ?_, by simp [u, top], fun w g => ?_⟩
  · have : e ∅ [1] * (θ x - 1) = D (e ∅) [1, x] := by simp [D_apply, ArtinSoluble.Z.K.cob_cons, e0 x]; ring
    rw [mul_assoc, this, rel, Finset.sum_apply]
    exact Ideal.mul_mem_left _ _ (sum_mem fun k _ => Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)))
  · have := sub_mem (mem J) (Submodule.smul_mem _ (u J) mz)
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (h.scalar (LocallyConstantCochains.pull this.1 continuous_snd) (CoT.infl this)) (Submodule.smul_mem _ _ mb))
  · simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smulRight_apply, D_smul, map_sub, D_pull, Db, cl, rel, map_sum, pull_smul, map_zero]
    simp only [smul_comm (kos a J _) r, ← smul_sum]
    congr 1
    simp only [smul_sub, sum_sub_distrib, smul_comm (kos a J _) (ev w), ← smul_sum]
    simp only [smul_smul (kos a J _), ← sum_smul, kos_kos]
    module
  · have u0 : u ∅ = 0 := if_neg univ_nonempty.ne_empty.symm
    have m : ∑ k ∈ ∅ᶜ, kos a ∅ k * u (insert k ∅) ∈ I := sum_mem fun k _ => I.mul_mem_right _ (I.mul_mem_left _ (hI _))
    convert I.sub_mem (I.mul_mem_left (r * ev w * e ∅ [1]) (hI g.2)) (I.mul_mem_left (r * b w [g]) m) using 1
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smulRight_apply, Pi.smul_apply, Pi.sub_apply, pull_apply, List.map_cons,
      List.map_nil, e0 g.2, u0, smul_eq_mul]
    ring

theorem period {H : Ideal R} (hI : ∀ x, θ x - 1 ∈ H) {U : Subgroup Fˣ} {ts : List (Additive Fˣ)} (mem : ∀ t ∈ ts, t.toMul ∈ U)
    (inv : ∀ x, ∀ u ∈ U, σ (tor (x * u)) = σ (tor x)) {w : V} (w0 : ev w = 0) (eig : ∀ u ∈ U, ρ (tor u) w = (χ u * θ u) • w) {Q : Type} {s : Finset Q}
    {x : Q → Fˣ} (sum : σ (tor π) - σ (tor 1) = ∑ q ∈ s, (χ (x q) * θ (x q)) • ρ (tor (x q)⁻¹) w) :
    Ideal.Quotient.mk H (ω 1 (.ofMul π :: ts) (bdry ev σ τ)) = -(s.card • Ideal.Quotient.mk H (ω 1 ts (pull tor (τ w)))) := by
  have e1 : ω 1 (.ofMul π :: ts) (bdry ev σ τ) = ω 1 ts (T (Additive.ofMul π) (pull tor (τ (σ (tor 1) - σ (tor π))))) := by
    rw [ω_cons, ← sub_eq_zero, ← map_sub, bdry, ← D_pull]
    have hc : ∀ y, ∀ u ∈ U, ∀ s, pull tor (ext ev σ τ (σ (tor 1))) (y * u :: s) = pull tor (τ (σ (tor 1) - σ (tor y))) (y * u :: s) :=
      fun y u hu s => by simp only [pull_apply, ext_apply, List.map_cons, List.headD_cons, h.ev_σ, one_smul, inv y u hu]
    have hn : pull tor (ext ev σ τ (σ (tor 1))) [] = 0 := by rw [pull_apply, ext_apply]; exact h.nil _
    generalize pull tor (ext ev σ τ (σ (tor 1))) = c at *
    have c0 : ∀ u ∈ U, cone u c = 0 := fun u hu => funext fun s => by simpa [cone_apply] using hc 1 u hu s
    have i0 : pull (Subtype.val : ↥(U : Set Fˣ) → Fˣ) (ι (Additive.ofMul π) c) = 0 := by
      ext (_ | ⟨u, s⟩)
      · rfl
      rw [pull_apply, List.map_cons, ← cone_apply (ι _ c), cone_ι, c0 u u.2]; simp
    refine ω_eq_zero (U := U) U.one_mem (fun t ht _ hx => U.mul_mem (mem t ht) hx) ?_
    rw [show ι (Additive.ofMul π) (D c) = T (Additive.ofMul π) c - c - D (ι (Additive.ofMul π) c) by rw [D_ι]; abel,
      map_sub, map_sub, ← D_pull, i0, map_zero, sub_zero, sub_eq_zero]
    ext (_ | ⟨u, s⟩)
    · exact (sub_self (c [])).trans (h.nil _).symm
    · exact (congrArg₂ (· - ·) (hc π u u.2 _) (congrFun (c0 u u.2) _)).trans (sub_zero _)
  let φ : R →+ R ⧸ H := (Ideal.Quotient.mk H).toAddMonoidHom
  have hT : ∀ y, φ ∘ pull tor (τ ((χ y * θ y) • ρ (tor y⁻¹) w)) = T (Additive.ofMul y⁻¹) (φ ∘ pull tor (τ w)) := fun y => by
    rw [map_smul, h.eqv _ _ w0, smul_smul, mul_right_comm, ← map_mul, show (tor y⁻¹).2 = y⁻¹ from rfl, mul_inv_cancel, map_one, one_mul, pull_smul,
      ← pull_tor]
    exact funext fun s => (map_mul (Ideal.Quotient.mk H) _ _).trans (by rw [(Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (hI y), one_mul]; rfl)
  have hZ : φ ∘ pull tor (τ w) ∈ Z Fˣ (R ⧸ H) U.toAddSubgroup := by
    refine ⟨by rw [comp_D, D_pull, h.closed _ w0]; rfl, fun l hl => ?_⟩
    have := hT l.toMul⁻¹
    rw [inv_inv, eig l.toMul hl, smul_smul, mul_mul_mul_comm, ← map_mul, ← map_mul] at this
    simpa using this.symm
  show φ _ = -(s.card • φ _)
  rw [e1, ← neg_sub, sum, ω_T', ← sum_const]
  simp only [map_sum, map_neg, neg_inj]
  refine sum_congr rfl fun q _ => ?_
  rw [comp_ω, comp_ω, hT, ω_T _ hZ mem, ω_base _ hZ mem 1]
end IsExt
end ArtinAllFields.Cx.BruhatCochains
