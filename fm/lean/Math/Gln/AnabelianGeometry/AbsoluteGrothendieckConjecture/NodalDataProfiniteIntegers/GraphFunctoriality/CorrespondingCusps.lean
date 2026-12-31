import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CyclotomicCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.ConjugationNaturality

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.LevelTreeComparison AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.Lv AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.MarkedGraphOfGroups (IsPadicPower₄)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def primePowPNat (i : ℕ) : ℕ+ := ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i⟩
def padicComponent : ProfiniteInt₂ →+* ℤ_[p] := PadicInt.lift (f := fun i : ℕ => profiniteIntToZMod (primePowPNat p i)) fun i j h =>
  RingHom.ext fun a => a.2 (primePowPNat p i) (primePowPNat p j) (pow_dvd_pow p h)
theorem toZModPow_padicComponent (i : ℕ) (a : ProfiniteInt₂) : PadicInt.toZModPow i (padicComponent p a) = profiniteIntToZMod (primePowPNat p i) a :=
  RingHom.congr_fun (PadicInt.lift_spec _ i) a

variable {p} {F F' F1 : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
  [TotallyDisconnectedSpace F'] [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
  [TotallyDisconnectedSpace F1]

theorem padicPow_of_profinitePow (hP : ProP p F1) {y w : F1} {u : ProfiniteInt₂} (h : PwA y u w) : IsPadicPower₄ p y (padicComponent p u) w := by
  obtain ⟨uu, hc, h1⟩ := PuncturedLineInertia.ProPGroups.proPPadicPowers_holds p F1 y hP
  refine ⟨uu, hc, h1, (eq_of_forall_open_normal_mul_inv_mem fun N hN hO => ?_).symm⟩
  obtain ⟨i, hi⟩ := hP N hO hN
  have h2 : y ^ p ^ i ∈ N := hi ▸ N.pow_index_mem y
  have h3 := (QuotientGroup.eq_one_iff _).2 (profinitePow_iff_isLevelwisePow.1 h N (primePowPNat p i) hN hO h2)
  have k7 := mk_padicInt_hom_eq_pow_of_modEq p uu hc N hO i (ex u (primePowPNat p i)) (padicComponent p u)
    (by rw [h1, ← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 h2) (by rw [toZModPow_padicComponent]; rfl)
  refine (QuotientGroup.eq_one_iff _).1 ?_
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow] at h3
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, k7, h1, h3]

theorem st_pow_pow {y w : F} {u : ProfiniteInt₂} (h : PwA y u w) (m : ℕ) : PwA (y ^ m) u (w ^ m) := by
  obtain ⟨v, v', h1, h2, h3⟩ := exists_profinitePow_profinitePow_mul (m : ProfiniteInt₂) u h
  have h4 := profinitePow_trans h (profinitePow_natCast w m)
  rw [mul_comm] at h4
  rwa [eq_pow_of_profinitePow_natCast h1, profinitePow_unique h3 h4] at h2

theorem st_mk_symm {n : ℕ} {x : Fin n → F} {x' : Fin n → F'} {φ : F ≃* F'} (hφ : Continuous φ) {u : ProfiniteInt₂ˣ}
    (h : MkA x x' φ u) : MkA x' x φ.symm (u⁻¹ : ProfiniteInt₂ˣ) := by
  intro j
  obtain ⟨f, hf⟩ := h j
  have h1 := profinitePow_conj (φ.symm f) (profinitePow_map (φ.symm : F' →* F) (MarkedGraphOfGroups.as_symm_cont φ hφ) (profinitePow_unit_symm hf))
  refine ⟨(φ.symm f)⁻¹, ?_⟩
  simp only [MonoidHom.coe_coe, map_mul, map_inv, MulEquiv.symm_apply_apply] at h1
  rw [inv_inv]
  rwa [show φ.symm f * ((φ.symm f)⁻¹ * x j * φ.symm f) * (φ.symm f)⁻¹ = x j by group] at h1

theorem st_mark {n n1 : ℕ} {x : Fin n → F} {x' : Fin n → F'} {ψ : F ≃* F'} {a : ProfiniteInt₂ˣ} {U0 : Subgroup F}
    {U : Subgroup F'} {q : U →* F1} {y : Fin n1 → F1} {cb : Fin n1 → Fin n} {tb : Fin n1 → F'} (hM : MkA x x' ψ a)
    (hU : IsOpen (U : Set F')) (hq : Continuous q) (hL : ProfiniteSurfaceGroupLocal.ListsCuspDoubleCosets x' U cb tb) (hI : ProfiniteSurfaceGroupLocal.Img x' q cb tb y)
    (hUe : U = U0.map ψ.toMonoidHom) (c : Fin n) (t : F) (v : U) (hv : (v : F') = ψ (ProfiniteSurfaceGroupLocal.cu U0 t (x c))) :
    ∃ (b : Fin n1) (s : F1), PwA (y b) a (s⁻¹ * q v * s) := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  obtain ⟨f, hf⟩ := hM c
  set w : F' := f⁻¹ * ψ (x c) * f with hw
  have hcc : Cyc w = Cyc (x' c) := procyclic_eq_of_profinitePow_unit hf
  obtain ⟨b', ⟨e0, u, hu, z, hz, e1⟩, -⟩ := hL c (ψ t * f)
  subst e0
  obtain ⟨m, hm0⟩ : ∃ m : ℕ, m = U0.relIndex (Subgroup.zpowers (t * x (cb b') * t⁻¹)) := ⟨_, rfl⟩
  have e5 : ψ (t * x (cb b') * t⁻¹) = u * (tb b' * w * (tb b')⁻¹) * u⁻¹ := by
    have hzw : z * w = w * z := mul_comm_of_mem_cyc₃ (x' (cb b')) hz (profinitePow_mem_procyclic hf)
    calc ψ (t * x (cb b') * t⁻¹) = (ψ t * f) * w * (ψ t * f)⁻¹ := by
          rw [hw, map_mul, map_mul, map_inv]; group
      _ = u * tb b' * (z * w) * (u * tb b' * z)⁻¹ := by rw [e1]; group
      _ = _ := by rw [hzw]; group
  have hm : ProfiniteSurfaceGroupLocal.cu U (tb b') (x' (cb b')) = (tb b' * x' (cb b') * (tb b')⁻¹) ^ m := by
    rw [ProfiniteSurfaceGroupLocal.cu]; congr 1
    rw [← relIndex_cyc_eq_relIndex_zpowers _ U hU, ← cyc_conj_eq_of_cyc_eq _ hcc, relIndex_cyc_eq_relIndex_zpowers _ U hU, hm0,
      ← Subgroup.relIndex_map_map_of_injective (f := ψ.toMonoidHom) U0 _ ψ.injective, MonoidHom.map_zpowers,
      ← Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj u).toMonoidHom) U _ (MulAut.conj u).injective,
      MonoidHom.map_zpowers]
    congr 1
    · exact (cj_eq_self_of_mem hu).trans hUe
    · exact congrArg _ e5.symm
  have hv0 := cu_mem_of_isOpen hU (tb b') (x' (cb b'))
  have hy : q ⟨_, hv0⟩ = y b' := hI b' _ rfl
  have e3 : (v : F') = u * (tb b' * w * (tb b')⁻¹) ^ m * u⁻¹ := by
    rw [hv, ProfiniteSurfaceGroupLocal.cu, ← hm0, map_pow, e5, conj_pow]
  obtain ⟨w0, h0⟩ := exists_profinitePow (⟨_, hv0⟩ : U) a
  have h1 := profinitePow_map U.subtype continuous_subtype_val h0
  have h2 := st_pow_pow (profinitePow_conj (tb b') hf) m
  rw [← hm] at h2
  have h3 : (w0 : F') = _ := profinitePow_unique h1 h2
  refine ⟨b', q ⟨u, hu⟩, ?_⟩
  rw [show v = ⟨u, hu⟩ * w0 * ⟨u, hu⟩⁻¹ from Subtype.ext (e3.trans (by rw [← h3]; rfl)), map_mul, map_mul, map_inv,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right, ← hy]
  exact profinitePow_map q hq h0

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
