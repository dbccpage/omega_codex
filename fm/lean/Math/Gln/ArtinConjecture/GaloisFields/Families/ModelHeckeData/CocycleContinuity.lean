import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.StabilizerConjugation
set_option autoImplicit false
open ArtinSoluble Filter Topology
open DworkFamily.St (AbsGaloisRat Gal Ql)

namespace ArtinGaloisProofs.StabilizerConjugation₂

lemma psi_split {p : ℕ} [Fact p.Prime] {S : ArtinSoluble.R.Setting p} (Y : ArtinSoluble.R.Family S) {g hj hk : 𝔾 p} {j : ZMod p}
    (hg : g ∈ S.kF) (hjk : hj ∈ S.kF) (hkk : hk ∈ S.kF) (hrj : S.rot hj = j) (hrk : S.rot hk = S.act g j) :
    Y.ψ j g * Y.ψ 0 hj = Y.ψ 0 hk * Y.ψ 0 (hk⁻¹ * g * hj) ∧ S.rot (hk⁻¹ * g * hj) = 0 ∧ hk⁻¹ * g * hj ∈ S.kF := by
  have hm : hk⁻¹ * g * hj ∈ S.kF := mul_mem (mul_mem (inv_mem hkk) hg) hjk
  have hkF := mem_F_of_mem_kF S hkk
  have hgF := mem_F_of_mem_kF S hg
  have ha : S.act (hk⁻¹ * g * hj) 0 = 0 := by
    rw [S.act_mul (mul_mem (inv_mem hkF) hgF) (mem_F_of_mem_kF S hjk), S.act_mul (inv_mem hkF) hgF, act_zero S hj, hrj,
      ← hrk, ← act_zero, act_inv S hkF]
  have e1 := Y.ψ_mul 0 g hg hj hjk
  rw [act_zero, hrj] at e1
  have e2 := Y.ψ_mul 0 hk hkk _ hm
  rw [ha, show hk * (hk⁻¹ * g * hj) = g * hj by group] at e2
  exact ⟨e1.symm.trans e2, by rw [← act_zero]; exact ha, hm⟩

section M
variable {B : ArtinGalois.Fam.Base} {Δ : ArtinSoluble.Main.Data B} {c : ArtinGalois.Fam.Coef B} {G : ArtinSoluble.Main.Ground Δ c}
  {Bz : ArtinSoluble.Z.Base B.p} (M : G.Model Bz)

lemma pJ : ((B.p : M.Y.O)) ∈ Ring.jacobson M.Y.O := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast]
  exact CharP.cast_eq_zero _ _

lemma memJ {x : M.Y.O} {n : ℕ} (h : M.eO x ∈ Ideal.span {(B.p : c.O)} ^ n) : x ∈ Ring.jacobson M.Y.O ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  obtain ⟨y, hy⟩ := h
  have e : x = (B.p : M.Y.O) ^ n * M.eO.symm y := by
    apply M.eO.injective
    rw [map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply, hy]
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (pJ M) n)


theorem part1 : ∀ j, ArtinSoluble.IsCont M.Y.O (fun g : M.S.GK => (M.Y.ψ j g : M.Y.O)) := by
  intro j
  refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun n g0 => ?_⟩
  obtain ⟨hj, hjω, hrj⟩ := M.S.rot_surj j
  obtain ⟨hk, hkω, hrk⟩ := M.S.rot_surj (M.S.act g0 j)
  have hjk := mem_kF_of_mem_Komega M.S hjω
  have hkk := mem_kF_of_mem_Komega M.S hkω
  have g0F : (g0 : 𝔾 B.p) ∈ M.S.F := M.S.K_le_F g0.2
  have hU : ∀ᶠ g : M.S.GK in 𝓝 g0, (g0 : 𝔾 B.p)⁻¹ * (g : 𝔾 B.p) ∈ M.S.K1 := by
    have hc : Continuous fun g : M.S.GK => (g0 : 𝔾 B.p)⁻¹ * (g : 𝔾 B.p) :=
      continuous_const.mul continuous_subtype_val
    exact hc.continuousAt.eventually_mem (M.S.K1.isOpen.mem_nhds (by
      show (g0 : 𝔾 B.p)⁻¹ * (g0 : 𝔾 B.p) ∈ (M.S.K1 : Set (𝔾 B.p)); rw [inv_mul_cancel]; exact one_mem _))
  have act_eq : ∀ g : M.S.GK, (g0 : 𝔾 B.p)⁻¹ * (g : 𝔾 B.p) ∈ M.S.K1 → M.S.act g j = M.S.act g0 j := by
    intro g hg
    have e : (g : 𝔾 B.p) = g0 * ((g0 : 𝔾 B.p)⁻¹ * g) := by group
    rw [e, M.S.act_mul g0F (M.S.K_le_F (M.S.K1_le_K hg)), M.S.act_K1 hg]
  have hs : ∀ g : M.S.GK, (g0 : 𝔾 B.p)⁻¹ * (g : 𝔾 B.p) ∈ M.S.K1 →
      M.Y.ψ j g * M.Y.ψ 0 hj = M.Y.ψ 0 hk * M.Y.ψ 0 (hk⁻¹ * g * hj) ∧ M.S.rot (hk⁻¹ * g * hj) = 0 ∧
        hk⁻¹ * (g : 𝔾 B.p) * hj ∈ M.S.kF := fun g hg =>
    psi_split M.Y (M.S.K_le_kF g.2) hjk hkk hrj (by rw [hrk, act_eq g hg])
  have h0 := hs g0 (by simp only [inv_mul_cancel]; exact one_mem _)
  have hX0 := toGal M h0.2.2 h0.2.1
  have ht : Tendsto (fun g : M.S.GK => toAbsoluteGalois B.p (hk⁻¹ * g * hj)) (𝓝 g0)
      (𝓝[(Gal (G.D.kF ⊔ G.A.M) : Set AbsGaloisRat)] (toAbsoluteGalois B.p (hk⁻¹ * g0 * hj))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((toAbsoluteGalois B.p).continuous.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).tendsto g0
    · filter_upwards [hU] with g hg
      have := hs g hg
      exact toGal M this.2.2 this.2.1
  have hψ := ((continuous_id.matrix_elem (0 : Fin 1) (0 : Fin 1)).tendsto _).comp ((G.A.rep.2 _ hX0).tendsto.comp ht)
  have hpk : 0 < ‖(B.p : Ql B.p)‖ ^ n := pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 B.fp.out.ne_zero)) n
  filter_upwards [hU, hψ.eventually_mem (Metric.closedBall_mem_nhds _ hpk)] with g hg hb
  obtain ⟨e1, r1, m1⟩ := hs g hg
  obtain ⟨e0, r0, m0⟩ := h0
  have a1 : M.Y.ψ j g = M.Y.ψ 0 hk * M.Y.ψ 0 (hk⁻¹ * g * hj) * (M.Y.ψ 0 hj)⁻¹ := eq_mul_inv_of_mul_eq e1
  have a0 : M.Y.ψ j g0 = M.Y.ψ 0 hk * M.Y.ψ 0 (hk⁻¹ * g0 * hj) * (M.Y.ψ 0 hj)⁻¹ := eq_mul_inv_of_mul_eq e0
  have key : (M.Y.ψ j g : M.Y.O) - M.Y.ψ j g0 = ((M.Y.ψ 0 hk : M.Y.O) * (((M.Y.ψ 0 hj)⁻¹ : (M.Y.O)ˣ) : M.Y.O)) *
      ((M.Y.ψ 0 (hk⁻¹ * g * hj) : M.Y.O) - M.Y.ψ 0 (hk⁻¹ * g0 * hj)) := by
    rw [a1, a0]; push_cast; ring
  have hd : (M.Y.ψ 0 (hk⁻¹ * g * hj) : M.Y.O) - M.Y.ψ 0 (hk⁻¹ * g0 * hj) ∈ Ring.jacobson M.Y.O ^ n := by
    apply memJ M
    rw [map_sub, ArtinGaloisProofs.GroupRingAugmentation₂.O_dvd c]
    push_cast
    rw [eO_psi_zero_eq_entry M m1 r1, eO_psi_zero_eq_entry M m0 r0, ← dist_eq_norm]
    exact hb
  have hm := Ideal.mul_mem_left _ ((M.Y.ψ 0 hk : M.Y.O) * (((M.Y.ψ 0 hj)⁻¹ : (M.Y.O)ˣ) : M.Y.O)) hd
  rw [key]
  simpa using Submodule.smul_mem_smul hm (Submodule.mem_top : (1 : M.Y.O) ∈ ⊤)

end M
end ArtinGaloisProofs.StabilizerConjugation₂
