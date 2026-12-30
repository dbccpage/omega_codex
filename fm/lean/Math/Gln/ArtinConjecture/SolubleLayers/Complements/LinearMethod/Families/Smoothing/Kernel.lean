import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Summands.KernelEigenvalue
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.StageValue
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.ZetaOperator.Existence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.ZetaOperator.GaloisCriticalValue
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Op.OperatorSummands
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂ auxiliaryObject₂)
open Loc AdelicRules
open ZetaEigenvalues (bd)
variable {p : ℕ} [Fact p.Prime] {Γ δ : Type} [CommGroup Γ] [Fintype Γ] [Fintype δ] [DecidableEq δ]

section
variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {S T : Set (RamanujanSelberg.Pl K)} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {κ : U →* Γ}

end

set_option synthInstance.maxHeartbeats 200000 in
open Fam Classical in
theorem exists_ker {B : Base p} (𝔰 : Source B) {W : Basic} (hW : 0 < W.κ) {L : LimitField p} [B.Over L.toSubgroup] {S : Set (Place p)}
    [Fact (IsLevel L.toSubgroup S)] (s : Bool) {ν : Fam.Ch L} (fix : IsFix ν) (C : Coef p) (hν : ∀ g, (ν g : ℂ_[p]) ∈ C.Br) (unr : Z.UnrOut S ν)
    (st : Stage B ν S) {K : IntermediateField ℚ Qb} [NumberField K] {N} (hK : K = st.K) (hN : N = W.N) {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {κ : U →* Γ}
    (h : IsNebentypus p (auxiliaryObject₂ K st.T ∩ tame p K) κ) {V : FiniteAdelicGeneralLinear₂ K N → Matrix δ δ ℂ_[p]} {k} (lat : ArtinGalois.Z.IsLat B.ι k C.IntegersInComplexPadic V)
    (hk : ∀ σ, Finset.univ.image (k σ) = Finset.univ.image (𝔰.𝒱 W).wt) :
    ∃ (f : _ → Op.Chain K N) (M : Submodule C.Br (Chars (Cl L.toSubgroup S) ℂ_[p] → ℂ_[p])) (Θ : M → (Fam.edge B L S).𝔸 C.Br) (F : Γ → Op.Ker K N M δ δ),
      IsFund f ∧ (∀ m, (Θ m).IsOver) ∧ (Fam.edge B L S).Far fun n d => ∀ (z : Roots p ℂ_[p]) χ, χ = (Fam.edge B L S).θ z n * d → st.Adm W s χ →
        (∀ m, (Fam.edge B L S).val C.Br.subtype (Θ m) χ = m.1 χ) ∧ ∀ γ : Γ →* ℂ_[p]ˣ, ∃ (σ : U →* Matrix δ δ ℂ_[p]) (k : Op.Ker K N ℂ_[p] δ δ),
          (∀ u, σ u = (γ (κ u) : ℂ_[p]) • (V u.1⁻¹)ᵀ) ∧ IsCoc ⟨U, h.neat, σ⟩ k ∧ (∀ t a a' i j, k t a a' i j = ∑ c, γ c * (F c t a a' i j).1 χ) ∧
          ∀ π, Fam.IsBasic B W π → π.G = st.G → π.Unr (st.q true) → Scal ⟨U, h.neat, σ⟩ (f U) k
            (fun w => ((eulerAt K π w).map 𝔰.Q.ι).comp (.C ((Ideal.absNorm w.asIdeal : ℂ_[p]) ^ W.b) * .X)) (st.target (𝔰.values W) s π n χ) := by
  subst hK hN
  obtain rfl : k = fun _ => (𝔰.𝒱 W).wt := funext fun σ => ((lat.1 σ).range_inj (𝔰.𝒱 W).anti).1 (by simpa using Finset.coe_inj.2 (hk σ))
  obtain ⟨X, hX⟩ := st.exists_frame 𝔰
  obtain ⟨Z⟩ := nonempty_zeta (F := fun v : B.PrimesAboveP L => 𝔰.F v.K) (N := W.N) (Nat.succ_pos _) 𝔰.𝔭 X
  obtain ⟨A, hA, hq⟩ := st.exists_aux
  obtain ⟨R, ray⟩ := st.exists_ray A
  obtain ⟨c⟩ := nonempty_conj (b := W.b) (N := W.N) hX rfl _ lat
  have h' : IsNebentypus p A.S κ := h.mono fun w ⟨⟨v, m, u⟩, t⟩ => by
    obtain ⟨w', m, u'⟩ := Or.resolve_left (hA.ge (.inl m)) ((Op.mem_tame u).1 t)
    rwa [IsDedekindDomain.HeightOneSpectrum.ext (Eq.trans u (Eq.symm u'))]
  obtain ⟨r, a, null, far⟩ := exists_vec 𝔰 hW S s fix C hν X h (fun g m i j => C.Oc_le_Br (lat.2.1 g (h.le g m) i j)) c
  obtain ⟨M, Θ, ov, near, mem⟩ := exists_space _ C null
  obtain ⟨x, hx⟩ : ∃ x, up st.K (𝔰.𝔭.b s) / idele A.q' (StandardTests.pi A.q') = x⁻¹ := ⟨_, (inv_inv _).symm⟩
  choose l y m E using fun t a => exists_ker_eq (δ := AllEmbeddings (fun v : B.PrimesAboveP L => v.K) → (𝔰.𝒱 W).d) Z h' R t (a * GeneralLinearGroup.scalar _ x)
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = -Z.sign s * (st.q true).char ^ (W.N + 1).choose 2 := ⟨_, rfl⟩
  have (g : FiniteAdelicGeneralLinear₂ st.K W.N) (y) : ∃ w : C.Br, w.1 = d * c.e g * idelic st.K st.ν' y := by
    obtain ⟨z, e⟩ := st.ν_range _ (recip st.K y).2
    exact CanLift.prf _ (mul_mem (mul_mem (intCast_mem C.Br _) (witt_le C (c.witt _))) (by rw [(idelic_spec st.isChar').2, e]; exact hν _))
  choose w hw using this
  choose G hG using mem
  refine ⟨Z.fund, M, Θ, fun g t a a' i j => ∑ e : Fin (l t a a') × Γ × (B.PrimesAboveP L → Γ) with e.2.1 * ∏ v, e.2.2 v = g,
    w (a' / a) (x ^ W.N * y t a a' e.1) • G (e.2.2, i, j) (st.ρ (recip st.K (x ^ W.N * y t a a' e.1))) (m t a a' e.1 e.2.1), Z.isFund, ov,
    (far.and near).mono fun n _ _ ⟨far, near⟩ z χ hχ adm => ⟨hχ ▸ near z, fun γ => ?_⟩⟩
  obtain ⟨hN, k, wt, crit⟩ := adm
  have pos := Stage.posOn_of_crit hX hW wt crit
  obtain ⟨Φ, cor, cc, val, nl, eig⟩ := far z χ hχ _ (Stage.tw_inc hX hN) pos γ
  have std := h'.level X (𝔰.𝒱 W) γ
  have tw := isTwist_idelic A.finite A.sub (Stage.isChar_mono (st.isChar_tw_unr hN unr) fun v m => hA.ge (.inl m))
  have test := (Frame.isVec_t pos cc cor).isTest std std rfl tw
  obtain ⟨σ, hσ, conj⟩ := c.exists_level h.le (γ.comp κ) (X.level (𝔰.𝒱 W) h.neat (γ.comp κ)).σ fun _ => rfl
  refine ⟨σ, _, hσ, c.isCoc conj (d * idelic st.K (st.tw χ) (x ^ W.N)) (ZetaEigenvalues.scalar_comm x) ⟨Z.isKer test, Z.cob_ker test.reg tw.ray test.null⟩,
    fun t a₁ a' i j => ?_, fun π hπ hG uq => c.scal conj fun η cl => ?_⟩
  · refine (congrArg (_ * ·) (E t a₁ a' (toChar (idelic st.K (st.tw χ))) (fun u m x => by simp [(ray χ hN u m).2]) γ _
      (entryLinearMap _ _ i j ∘ₗ mulRightLinearMap δ ℂ_[p] c.A' ∘ₗ mulLeftLinearMap _ ℂ_[p] c.A) test.null)).trans ?_
    simp only [LinearMap.comp_apply, entryLinearMap_apply, mulRightLinearMap_apply, mulLeftLinearMap_apply, val, Finset.mul_sum,
      mul_left_comm (m _ _ _ _ _ _).1, Summable.tsum_finsetSum fun e _ => (summable_witt (nl (e, i, j)) _).mul_left (γ (∏ v, e v) : ℂ_[p]), tsum_mul_left,
      Submodule.coe_sum, Finset.sum_apply]
    simp only [Finset.sum_filter]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq, Fintype.sum_prod_type, Submodule.coe_smul, Pi.smul_apply, Subring.smul_def, smul_eq_mul, hw, hG]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    have tc (ψ : (FiniteAdeles₈ st.K)ˣ →ₜ* ℂ_[p]ˣ) (y) : toChar ψ y = ψ y := rfl
    simp only [tc, ← st.idelic_tw₀ hN, st.idelic_tw hN, ContinuousMonoidHom.mul_apply, map_mul, Units.val_mul]; ring
  have cr := hX.isCrit hW hπ hG (hG ▸ wt) crit
  obtain ⟨ω, hω, -⟩ := hπ.exists_cc
  obtain ⟨ζ, cen, tr⟩ := X.exists_central cr.wt
  have cen' : IsCentral B.ι π ζ := 𝔰.ι_eq ▸ cen
  refine scalars (ZetaEigenvalues.scalar_comm x) (Z.values s _ A U _ _ std _ tw _ _ cr Φ cc cor η cl) (eig π ζ (st.cen π) cr.wt cen (fun v u => ?_) η cl)
    (tr U h.neat (γ.comp κ) (h.smooth.comp γ) η cl x) ?_
  · rw [cen'.unique (isCentral_of_isCentralCharacter hπ hG hω), Stage.cen_eq hX hG hω, ← hX.eps_inc]; simp
  · have q0 : ((st.q true).char : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (st.q true).char_prime.ne_zero
    rw [Stage.value_eq hX hA hq hπ hG uq cen' StandardTests.unif wt crit (st.isChar_tw_unr hN unr), hx, hd, Stage.target, Stage.aux]
    rw [map_inv, map_pow, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply]
    exact unit_eq _ _ _ _ _ _ q0

end ArtinSoluble.L.Op.OperatorSummands
