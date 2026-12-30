import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Centre.Path
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Specialise

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties
open Matrix MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw MumfordTateTateForms.LG.LevelRing Centre

variable {K₀ : IntermediateField ℚ ℂ} {n g p l : ℕ} [Fact p.Prime] [Fact l.Prime]

def Centre.carried (Φ : Raw K₀ n g) (ι : ℂ ≃+* ℂ_[p]) (s w : Fin n → ℂ) (γ : Mx g ℤ_[l])
    (J : Mx g ℂ_[p]) : AddSubgroup (Mx g ℤ) :=
  .ofSub {φ | ∃ φ', LevelRing.Hom Φ s s φ' ∧
      γ * φ'.map (Int.cast : ℤ → ℤ_[l]) = φ.map (Int.cast : ℤ → ℤ_[l]) * γ ∧
      J * (dRm Φ s φ').map ι = (dRm Φ w φ).map ι * J}
    ⟨0, 0, W.hom_iff.2 ⟨0, by simp⟩, by simp, by simp [dRm]⟩ (by
      rintro φ ⟨φ', h, a, b⟩ ψ ⟨ψ', k, a', b'⟩
      obtain ⟨A, h⟩ := W.hom_iff.1 h
      obtain ⟨B, k⟩ := W.hom_iff.1 k
      refine ⟨φ' - ψ', W.hom_iff.2 ⟨A - B, ?_⟩, ?_, ?_⟩ <;>
        simp only [← sub_eq_add_neg, dRm, Matrix.map_sub _ Int.cast_sub, Matrix.map_sub _ (map_sub ι),
          Matrix.mul_sub, Matrix.sub_mul]
      exacts [congrArg₂ _ h k, congrArg₂ _ a a', congrArg₂ _ b b'])

theorem Centre.intertwine_inv {M : Type} [Monoid M] {u v a b : M} (h : u * v = 1) (k : v * u = 1)
    (e : a * u = u * b) : v * a = b * v := SemiconjBy.units_inv_symm_left (a := ⟨u, v, h, k⟩) e.symm

theorem centreExists (ι : ℂ ≃+* ℂ_[p]) : CentreExists ι := by
  intro K₀ n g Φ Z c l _ hS hF w hw hg
  have std : LG.Std Φ K₀ l := ⟨hF, le_rfl, hS.fin⟩
  have pre := (preRow K₀ n g Φ Z c l hS hF).1
  have gw := C.g0 hw hg
  obtain ⟨Γ, I, hΓ, free, alg⟩ := exists_isBranchRing ι.toRingHom (Φ.y w)
  obtain ⟨τ, hτ⟩ := exists_isPath hΓ hF hw
  obtain ⟨E, hE, span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ)
    {φ | LevelRing.Hom Φ w w φ}).1 (IsNoetherian.noetherian _)
  choose F spec using fun φ : E => endomorphismsSpecialise K₀ n g Φ Z c l hS hF w hw φ.1 (hE φ.2)
  obtain ⟨R, ψ, x, sub, near, algebraic, sum⟩ :=
    hτ.exists_point hΓ hF free alg (Set.finite_iUnion fun φ => (F φ).finite_toSet)
  obtain ⟨s, close, rfl⟩ := W.point std hS ι gw near
  have gs := close.g0 gw
  obtain ⟨γ, t⟩ := C.tr_of_cl std gw close
  obtain ⟨δ, t'⟩ := C.tr_of_cl std gs (close.symm hw)
  obtain ⟨regular, sends⟩ := W.back std ι gs t'
  have tower (ν) (G : Fn n) (hG : (fun v : Φ.T => G v) ∈ LG.LevelRing Φ K₀ (l ^ ν)) :=
    sum G (W.admissible_of_mem_level_ring std gw hG) (hτ.tower_mem hΓ std hG)
  refine ⟨s, γ, W.alg_of std close.1 (by simpa using algebraic), t, ?_⟩
  suffices Submodule.span ℤ E ≤ (carried Φ ι s w γ (Jm Φ ι.toRingHom s (ι ∘ Φ.y w))).toIntSubmodule from
    fun φ hφ => this (span ▸ Submodule.subset_span hφ)
  refine Submodule.span_le.2 fun φ hφ => ?_
  obtain ⟨φ', hφ', deRham, tate⟩ := spec ⟨φ, hφ⟩ R ψ s close.1
    (fun a ha => sub (Set.mem_iUnion.2 ⟨_, ha⟩))
    (fun q => (sum _ (const_mem_admissible (q : ℂ)) (hΓ.const_mem (isIntegral_algebraMap (x := q)))).fst)
    fun G hG => by
      have := (brgRow K₀ n g Φ hF.b_dvd.2.1 fun v => G v).2 ⟨G, hG, fun _ => rfl⟩
      exact regular G this ▸ tower 0 G (regularRing_le_levelRing Φ K₀ _ this)
  refine ⟨φ', hφ', ?_, ?_⟩
  · have inv := C.tr_uniq std gw (C.tr_one std hw) (C.tr_mul std gw t' t)
    exact intertwine_inv (mul_eq_one_comm.1 inv) inv (tate
      (fun G => ι.symm (Φ.val ι.toRingHom w (ι.toRingHom ∘ Φ.y s) G)) δ
      (fun a m => (((C.pt_val std gw near).map ι.symm.toRingHom).sep std a m).1)
      (fun a m i => tower a _ (torsion_mem_tower _ m i)) sends)
  · have inv := (C.padic_period_map_transport_cocycle std (fun y hy => (pre.dom.2.2 y hy).2) hw hg t' t).symm.trans (C.frameMatrix_self std hw)
    obtain ⟨M, hM, transport⟩ := exists_deRham hF pre hw hg φ
    have value (v) (hv : v ∈ Φ.T) (i j) : (M i j).1 v = dRm Φ v φ i j := congrFun₂ (hM v hv) i j
    have : M.map (valHom near) = (dRm Φ s φ').map ι := Matrix.ext fun i j => by
      have := sum _ (M i j).2 (W.mem_eq (hτ.deRham_mem endomorphismsSpecialise hΓ hS hF (hE hφ) i j)
        (funext fun ξ => value _ (hτ.mem ξ) i j))
      rw [value w hw] at this
      exact ι.symm_apply_eq.1 (this.unique (deRham i j))
    exact intertwine_inv (mul_eq_one_comm.1 inv) inv (this ▸ transport _ near)

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties
