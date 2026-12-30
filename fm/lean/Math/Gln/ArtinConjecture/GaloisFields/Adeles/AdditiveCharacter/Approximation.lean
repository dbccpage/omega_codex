import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.MinkowskiInfinitePlace
import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.MinkowskiFinitePlace
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace ArtinGaloisProofs.nondeg
variable {K : Type} [Field K] [NumberField K]

theorem inf_mul (a b : InfiniteAdeleRing K) (w : InfinitePlace K) : (a * b) w = a w * b w := rfl
theorem inf_sub (a b : InfiniteAdeleRing K) (w : InfinitePlace K) : (a - b) w = a w - b w := rfl
theorem inf_one (w : InfinitePlace K) : (1 : InfiniteAdeleRing K) w = 1 := rfl
theorem inf_zero (w : InfinitePlace K) : (0 : InfiniteAdeleRing K) w = 0 := rfl

def at0 (w0 : InfinitePlace K) (y : w0.Completion) : InfiniteAdeleRing K := by
  classical exact show ((w : InfinitePlace K) → w.Completion) from Pi.single w0 y
theorem singleInfinitePlace_self (w0 : InfinitePlace K) (y : w0.Completion) : at0 w0 y w0 = y := by
  classical unfold at0; convert Pi.single_eq_same w0 y
theorem singleInfinitePlace_of_ne {w0 w : InfinitePlace K} (h : w ≠ w0) (y : w0.Completion) : at0 w0 y w = 0 := by
  classical unfold at0; convert Pi.single_eq_of_ne h y

theorem inf_tendsto {s : ℕ → InfiniteAdeleRing K} (h : ∀ w, Tendsto (fun k => ‖s k w‖) atTop (𝓝 0)) :
    Tendsto s atTop (𝓝 0) :=
  tendsto_pi_nhds.2 fun w => tendsto_zero_iff_norm_tendsto_zero.2 (h w)

theorem case_inf (w0 : InfinitePlace K) : ∃ α : ℕ → K, (∀ k, α k ≠ 0) ∧
    Tendsto (fun k => (1 - mk (at0 w0 1) 0) * algebraMap K (RamanujanSelberg.Ad K) (α k)) atTop (𝓝 0) := by
  obtain ⟨ρ, h0, hρ⟩ := rho_inf w0
  obtain ⟨α, hα0, hαw, hαv⟩ := seq (ρ : K) (by exact_mod_cast h0) (fun w => w ≠ w0) hρ
  refine ⟨α, hα0, ad_tendsto (inf_tendsto fun w => ?_) (finiteAdele_tendsto_zero_of_forall_tendsto (fun k => ?_) fun v => ?_)⟩
  · by_cases hw : w = w0
    · subst hw
      simp only [fst_mul, fst_sub, fst_one, mk_fst, inf_mul, inf_sub, inf_one, singleInfinitePlace_self, sub_self, zero_mul,
        norm_zero]
      exact tendsto_const_nhds
    · simp only [fst_mul, fst_sub, fst_one, mk_fst, inf_mul, inf_sub, inf_one, singleInfinitePlace_of_ne hw, sub_zero, one_mul,
        fst_alg, inf_norm]
      exact hαw w hw
  · simp only [snd_mul, snd_sub, snd_one, mk_snd, sub_zero, one_mul, snd_alg]
    exact AutomorphicRepresentationsGL.mem_integralFiniteAdeles.2 fun v => by rw [AutomorphicRepresentationsGL.ev_alg]; exact ((hαv v (SymplecticTransfer.norm_toCompletion_integer_le_one ρ)).1 k)
  · simp only [snd_mul, snd_sub, snd_one, mk_snd, sub_zero, one_mul, snd_alg, AutomorphicRepresentationsGL.ev_alg]
    exact tendsto_zero_iff_norm_tendsto_zero.2 (hαv v (SymplecticTransfer.norm_toCompletion_integer_le_one ρ)).2

theorem case_fin (v : AdelicSymplecticBasics.Pl K) : ∃ α : ℕ → K, (∀ k, α k ≠ 0) ∧
    Tendsto (fun k => (1 - mk 0 (AutomorphicRepresentationsGL.upd v 0 1)) * algebraMap K (RamanujanSelberg.Ad K) (α k)) atTop (𝓝 0) := by
  classical
  obtain ⟨ρ, h0, hρw, hρv⟩ := rho_fin v
  obtain ⟨α, hα0, hαw, hαv⟩ := seq ρ h0 (fun _ => True) (fun w _ => hρw w)
  have ev_s : ∀ u k, AutomorphicRepresentationsGL.ev u (((1 - mk 0 (AutomorphicRepresentationsGL.upd v 0 1)) * algebraMap K (RamanujanSelberg.Ad K) (α k)).2) =
      if u = v then 0 else AdelicSymplecticBasics.toV u (α k) := by
    intro u k
    simp only [snd_mul, snd_sub, snd_one, mk_snd, snd_alg, map_mul, map_sub, map_one, AutomorphicRepresentationsGL.ev_alg]
    split_ifs with h
    · subst h; rw [AutomorphicRepresentationsGL.ev_update_self, sub_self, zero_mul]
    · rw [AutomorphicRepresentationsGL.ev_update_ne h, map_zero, sub_zero, one_mul]
  refine ⟨α, hα0, ad_tendsto (inf_tendsto fun w => ?_) (finiteAdele_tendsto_zero_of_forall_tendsto (fun k => ?_) fun u => ?_)⟩
  · simp only [fst_mul, fst_sub, fst_one, mk_fst, sub_zero, one_mul, fst_alg, inf_norm]
    exact hαw w trivial
  · refine AutomorphicRepresentationsGL.mem_integralFiniteAdeles.2 fun u => ?_
    rw [ev_s]
    split_ifs with h
    · simp
    · exact (hαv u (hρv u h)).1 k
  · simp only [ev_s]
    split_ifs with h
    · exact tendsto_const_nhds
    · exact tendsto_zero_iff_norm_tendsto_zero.2 (hαv u (hρv u h)).2

end ArtinGaloisProofs.nondeg
