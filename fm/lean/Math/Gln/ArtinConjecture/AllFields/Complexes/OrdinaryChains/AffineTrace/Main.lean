import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AffineTrace.HochschildSerre
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AffineTrace.InvariantMeasures
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFields.Cx.AffTr
open Kron PadicInt ArtinSoluble.Z.K
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {Q I R H : Type} [AddCommGroup Q] [TopologicalSpace Q] [NonarchimedeanAddGroup Q] [T2Space Q]
  [CommRing R] {e : Q →+ Fin g → ℚ_[p]} [Group H] [DistribMulAction H Q] [TopologicalSpace H] [IsTopologicalGroup H] [ContinuousSMul H Q]

section
variable (φ : ℤ_[p] →+* R) (c : List I → TameInvariantMeasures e)
def toSets (s : List I) (U : Set Q) : R := if s.length = g + 1 then φ (ev (c s) (ind U)) else 0

theorem kuhn_toSets (U) (v : Finset (Fin g) → I) : kuhn (toSets φ c · U) v = φ (ev (kuhn c v) (ind U)) := by
  rw [← ev.flip_apply, map_kuhn, map_kuhn]; exact kuhn_congr fun _ l _ => if_pos l

theorem isCocycle_toSets (G : Set ((I → I) × (Q → Q) × R)) (cl : ∀ s, s.length = g + 2 → cob c s = 0)
    (h : ∀ γ ∈ G, ∀ s U, IsTest .univ U → γ.2.2 * φ (ev (c (s.map γ.1)) (ind (γ.2.1 '' U))) = φ (ev (c s) (ind U))) :
    Site.IsCocycle ⟨fun _ => True, .univ, fun _ => .univ, G⟩ g (toSets φ c) := by
  have d (s) : IsDist .univ (toSets φ c s) := fun U V u v d => by
    have : (ind (U ∪ V) : Fn p Q) = ind U + ind V := by
      ext z
      by_cases m : z ∈ U
      · simp [ind_apply u, ind_apply v, ind_apply (u.union v), m, d.notMem_of_mem_left m]
      · simp [ind_apply u, ind_apply v, ind_apply (u.union v), m]
    unfold toSets; split_ifs <;> simp [this]
  refine ⟨⟨funext fun _ => if_neg (by simp), fun s _ => d s, fun s U _ _ h => Set.disjoint_univ.1 h ▸ (d s).empty, fun γ m s U _ t => ?_⟩,
    fun s l => funext fun _ => if_neg l, fun s U _ _ => ?_⟩
  · simp only [toSets, List.length_map, mul_ite, h γ m s U t, mul_zero]
  by_cases l : s.length = g + 2
  · have : φ (ev.flip (ind U) (cob c s)) = 0 := by simp [cl s l]
    rw [← this, map_cob, map_cob]; exact cob_congr fun _ _ _ => if_pos (by omega)
  · exact (cob_congr fun _ _ _ => if_neg (by omega)).trans cob_zero
end

variable (C : Chart e) (χ : H →* ℤ_[p])
  (ori : ∀ γ : H, ∃ (A : Matrix (Fin g) (Fin g) ℚ_[p]) (L : AddSubgroup Q), (∀ x, e (γ • x) = A *ᵥ e x) ∧ IsTest .univ (L : Set Q) ∧
    χ γ * A.det * L.relIndex (L.map (DistribSMul.toAddMonoidHom Q γ)) = (L.map (DistribSMul.toAddMonoidHom Q γ)).relIndex L)
  (period : ∀ m (c : List Q → Set Q → ZMod (p ^ m)), Site.IsCocycle ⟨fun _ => True, .univ, fun _ => .univ, .range fun x : Q => ((x + ·), (x + ·), 1)⟩ g c →
    ∃ r, ∀ (L : AddSubgroup Q) (t : Fin g → Q), IsTest .univ (L : Set Q) → (∀ j, t j ∈ L) → ∃ z : ℤ_[p],
      z * L.relIndex C.L = (Matrix.of fun j => e (t j)).det * C.L.relIndex L ∧ ∀ x, kuhn (c · ((x + ·) '' L)) (fun T => ∑ i ∈ T, t i) = toZModPow m z * r)
include ori period

theorem per_smul {c} (eq : c ∈ (transl e).eqv) (cl : ∀ s, s.length = g + 2 → cob c s = 0) (γ : H) {L : AddSubgroup Q}
    (tL : IsTest .univ (L : Set Q)) {t : Fin g → Q} (mem : ∀ j, t j ∈ L) (x : Q) :
    χ γ * ev (per (γ • t ·) c) (pull (.smul γ⁻¹) (ind ((x + ·) '' L))) = ev (per t c) (ind ((x + ·) '' L)) := ext_of_toZModPow.1 fun m => by
  obtain ⟨r, P⟩ := period m _ <| isCocycle_toSets (toZModPow m) c _ cl <| Set.forall_mem_range.2 fun x s U u => by
    simp only [one_mul, eq.2, ev_τ, ind_add u]; congr 2; ext; simp
  have tm {L : AddSubgroup Q} (t : IsTest .univ (L : Set Q)) : IsTest .univ (L.map (DistribSMul.toAddMonoidHom Q γ) : Set Q) :=
    t.image (.smul γ) (Set.mapsTo_univ _ _)
  have : pull (.smul γ⁻¹) (ind ((x + ·) '' L) : Fn p Q) = ind ((γ • x + ·) '' L.map (DistribSMul.toAddMonoidHom Q γ)) := by
    rw [ind_add tL, ind_add (tm tL)]
    refine Eq.trans ?_ (congrArg _ (ind_image tL (.smul γ)).symm)
    ext; simp
  obtain ⟨z, a, b⟩ := P L t tL mem
  obtain ⟨z', a', b'⟩ := P _ (γ • t ·) (tm tL) fun j => ⟨_, mem j, rfl⟩
  rw [this, map_mul, per_eq, per_eq, ← kuhn_toSets, ← kuhn_toSets, b, b', ← mul_assoc, ← map_mul]
  congr 2
  obtain ⟨A, M, hA, tM, o⟩ := ori γ
  have ne {A B : AddSubgroup Q} (a : IsTest .univ (A : Set Q)) (b : IsTest .univ (B : Set Q)) : (A.relIndex B : ℚ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.2 (relIndex_ne a.2 b.1)
  rw [← eq_div_iff (ne tL C.test), mul_div_assoc, ← ratio, ← ratio_mul C.test tM tL] at a
  rw [← eq_div_iff (ne (tm tL) C.test), mul_div_assoc, ← ratio, ← ratio_mul C.test tM (tm tL), ← ratio_mul tM (tm tM) (tm tL)] at a'
  rw [← div_eq_one_iff_eq (ne (tm tM) tM), mul_div_assoc, ← ratio] at o
  have d : (Matrix.of fun j => e (γ • t j)) = (Matrix.of fun j => e (t j)) * Aᵀ := by
    ext; simp [hA, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have k : ratio p (M.map (DistribSMul.toAddMonoidHom Q γ)) (L.map (DistribSMul.toAddMonoidHom Q γ)) = ratio p M L := by
    simp only [ratio, AddSubgroup.relIndex_map_map_of_injective (f := DistribSMul.toAddMonoidHom Q γ) _ _ (MulAction.injective γ)]
  apply PadicInt.ext
  rw [PadicInt.coe_mul, ← one_mul z.1, ← o, a, a', k, d, Matrix.det_mul, Matrix.det_transpose]; ring

theorem main : ∃ tr : List (Q × H) → Set Q → ℤ_[p],
    Site.IsCocycle ⟨fun _ => True, .univ, fun _ => .univ, .range fun γ : Q × H => (fun v => (γ.1 + γ.2 • v.1, γ.2 * v.2), (γ.1 + γ.2 • ·), χ γ.2)⟩ g tr ∧
    (∀ U, Continuous fun v : Fin (g + 1) → Q × H => tr (.ofFn v) U) ∧ kuhn (tr · C.L) (fun T => (∑ i ∈ T, C.t i, 1)) = 1 ∧
    ∀ s U (x : Q), IsTest .univ U → e x = 0 → tr s ((x + ·) '' U) = tr s U := by
  obtain ⟨μ, inv, one⟩ := C.exists_haar
  obtain ⟨c, eq, ct, cl, pe⟩ := C.reg.exists_cocycle inv
  replace one : ev (per C.t c) (ind C.L) = 1 := (sub_eq_zero.1 (pe _ C.sh_ind)).trans one
  have key := per_smul C χ ori period eq cl
  have cp (f) : Continuous fun z : H × TameInvariantMeasures e => ev z.2 (pull (.smul z.1) f) :=
    continuous_pull _ (continuous_fst.fst.smul continuous_snd) (continuous_fst.fst.inv.smul continuous_snd) f continuous_snd
  have χi (γ) : χ γ * χ γ⁻¹ = 1 := by rw [← map_mul]; simp
  have cχ : Continuous χ := by
    have : Continuous fun γ : H => per (γ⁻¹ • C.t ·) c := by
      have (v : Fin (g + 1) → Finset (Fin g)) := ct H (.ofFn fun k => ⟨fun γ => ∑ i ∈ v k, γ⁻¹ • C.t i, by fun_prop⟩)
      simp only [List.map_ofFn] at this
      exact continuous_finsetSum _ fun π _ => (this fun i => {j | (π.symm j).1 < i.1}).zsmul (π.sign : ℤ)
    refine ((cp (ind C.L)).comp₂ continuous_id this).congr fun γ => ?_
    have := congrArg (χ γ * ·) (key γ⁻¹ C.test (t := C.t) (fun _ => C.mem _) 0)
    simpa [← mul_assoc, χi, one] using this
  obtain ⟨ρ, hρ⟩ : ∃ ρ : H → TameInvariantMeasures e →+ TameInvariantMeasures e, ∀ γ μ f, ev (ρ γ μ) f = χ γ⁻¹ * ev μ (pull (.smul γ) f) :=
    ⟨fun γ => χ γ⁻¹ • dual (pull (.smul γ)) fun y h => ⟨γ⁻¹ • y, let ⟨_, _, k, _⟩ := ori γ⁻¹; by simp [k, h], fun f => by ext; simp⟩, fun _ _ _ => rfl⟩
  let A : AffAct Q (TameInvariantMeasures e) H :=
    { toAct := transl e, ρ
      one μ := ev_ext fun f => by rw [hρ, inv_one, map_one, one_mul]; congr 1; ext; simp
      mul a b μ := ev_ext fun f => by rw [hρ, hρ, hρ, mul_inv_rev, map_mul, mul_left_comm, mul_assoc]; congr 3; ext; simp [mul_smul]
      comm a x μ := ev_ext fun f => by rw [hρ, ev_τ, ev_τ, hρ]; congr 2; ext; simp
      contρ := continuous_tameInvariantMeasures_iff.2 fun f => by simp only [hρ]; exact (cχ.comp continuous_fst.inv).mul (cp f) }
  obtain ⟨T, cT, clT, sym, res⟩ := A.extend C.reg eq ct cl fun γ => C.mem_kill fun L t m x => by
    have : per C.t (A.on γ c) = ρ γ (per (γ⁻¹ • C.t ·) c) := by
      rw [per_eq, A.on_eq, ← map_kuhn, kuhn_map]; simp only [Finset.smul_sum]; rfl
    rw [map_sub, LinearMap.sub_apply, this, hρ, ← key γ⁻¹ t m, inv_inv, sub_self]
  refine ⟨toSets (.id _) T, isCocycle_toSets _ _ _ clT (Set.forall_mem_range.2 fun ⟨x, γ⟩ s U u => ?_), fun U => ?_, ?_, fun s U x u h => ?_⟩
  · have : (ind ((x + γ • ·) '' U) : Fn p Q) = sh (-x) (pull (.smul γ⁻¹) (ind U)) := ind_image u ((Homeomorph.smul γ).trans (.addLeft x))
    simp only [RingHom.id_apply, sym, this, A, ev_τ, hρ, ← mul_assoc, χi, one_mul]
    congr 1; ext; simp
  · exact (continuous_tameInvariantMeasures_iff.1 cT (ind U)).congr fun _ => (if_pos List.length_ofFn).symm
  · rw [kuhn_toSets, ← kuhn_map _ (fun x : Q => (x, (1 : H))), funext res]; exact one
  · rw [toSets, ind_add u]; exact if_congr .rfl ((T s).2.2 (-x) (by simp [h]) _) rfl

end ArtinAllFields.Cx.AffTr
