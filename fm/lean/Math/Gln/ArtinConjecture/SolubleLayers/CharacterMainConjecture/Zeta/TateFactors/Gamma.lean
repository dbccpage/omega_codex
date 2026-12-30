import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Local
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp

noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactors
open WeilDeligneTheory.F LocalCorrespondence LocalCorrespondence.LF Z Form.FC Matrix
variable {x : WeilDeligneTheory.Pt} {χ : x.Kˣ →* ℂˣ} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {n : ℕ} {t : ℂ}

theorem isStdPsi_iff {ψ : AddChar x.K Circle} : IsStdPsi x.v ψ ↔ ψ = WeilDeligneTheory.psi x := by
  have s : IsStdPsi x.v (WeilDeligneTheory.psi x) := ⟨(psi_good x).1, fun a h => ((psi_std x).2 a h).trans (by simp [eT])⟩
  refine ⟨fun h => DFunLike.ext _ _ fun y => ?_, fun e => e ▸ s⟩
  refine dense_ext h.1 s.1 (fun b => ?_) y
  obtain ⟨m, hm⟩ := triv_of_cont h.1
  obtain ⟨u, c, d⟩ := HeckeSeries₂.approx' (Set.finite_singleton x.v) (fun _ => min (WithZero.exp m) 1) (by simp) fun _ => b
  have c : Valued.v (algebraMap x.k x.K (b - u)) < min (WithZero.exp m) 1 := by
    rw [val_alg, Valuation.map_sub_swap]; exact c ⟨_, rfl⟩
  rw [← sub_add_cancel b u, map_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  exact congrArg₂ _ ((hm _ (lt_min_iff.1 c).1.le).trans ((psi_std x).1 _ (lt_min_iff.1 c).2.le).symm)
    ((h.2 u d).trans (s.2 u d).symm)

def IsNormTwistOfCharacter (a : ArtinMapFamily) (V : WD (lf x.v) n) (t : ℂ) (χ : x.Kˣ →* ℂˣ) : Prop :=
  V.N = 0 ∧ ∀ u, nrm t u • V.ρ u = (χ (a _ u) : ℂ) • 1

theorem nrm_ne {y : LF} (s : ℂ) (u : y.W) : nrm s u ≠ 0 := fun e => q_ne y ((Complex.cpow_eq_zero_iff _ _).1 e).1

theorem localField_q_eq (x : WeilDeligneTheory.Pt) : (lf x.v).q = x.q := (ClassFieldsTheory.H.q_eq x).symm

theorem ord_artin_eq_neg_deg (A : IsArt a) (u : (lf x.v).W) : od (a _ u) = -deg u := by
  have : (1 : ℝ) < (lf x.v).q := by exact_mod_cast one_lt_q _
  exact neg_eq_iff_eq_neg.1 (zpow_right_injective₀ (by linarith) this.ne'
    ((LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od (x := x) (a _ u)).symm.trans ((A _).2.1 u)))

theorem detOn_smul (c : ℂ) (S : Submodule ℂ (Fin n → ℂ)) : detOn (c • 1) S = c ^ Module.finrank ℂ S := by
  rw [detOn, dif_pos fun a h => by simpa using S.smul_mem c h]
  refine (congrArg _ (?_ : _ = c • (1 : S →ₗ[ℂ] S))).trans (by simp)
  ext; simp

variable {V U : WD (lf x.v) 1} {Φ : (lf x.v).W} (h : IsNormTwistOfCharacter a V t χ)
include h

theorem IsNormTwistOfCharacter.rho (u) : V.ρ u = ((nrm t u)⁻¹ * χ (a _ u)) • 1 := by rw [mul_smul, ← h.2, inv_smul_smul₀ (nrm_ne _ _)]

theorem IsNormTwistOfCharacter.invN : V.inertiaInvariantsKerMonodromy = V.inv := by simp [WD.inertiaInvariantsKerMonodromy, h.1]

theorem IsNormTwistOfCharacter.linv (hχ : Continuous χ) (A : IsArt a) (d : deg Φ = -1) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ (s + t) = 1 - sat x χ * (x.q : ℂ) ^ (-s) := by
  have e : 1 - ((lf x.v).q : ℂ) ^ (-(s + t)) • V.ρ Φ = (1 - χ (a _ Φ) * (x.q : ℂ) ^ (-s)) • 1 := by
    rw [sub_smul, one_smul, mul_comm, mul_smul, ← h.2, smul_smul, nrm, d, ← localField_q_eq, ← Complex.cpow_add _ _ (q_ne _)]
    congr 3; push_cast; ring
  have act (u) (z : deg u = 0) (y) : V.ρ u *ᵥ y = (χ (a _ u) : ℂ) • y := by simp [h.rho, nrm, z, smul_mulVec]
  have mem (u : (lf x.v).W) : a _ u ∈ CompletionUnits x.v ↔ deg u = 0 := by rw [mem_completionUnits_iff_ord, ord_artin_eq_neg_deg A, neg_eq_zero]
  rw [WD.WeilDeligneLFactorInv, e, h.invN, detOn_smul, sat]
  split_ifs with c <;> rw [ClassFieldsTheory.H.cond_zero hχ] at c
  · rw [show V.inv = ⊤ from Submodule.eq_top_iff'.2 fun y => mem_inv.2 fun u z => by simp [act u z, c _ ((mem u).2 z)],
      ClassFieldsTheory.H.unr_eq c (LocalCoefficients.Loc.od_uniformizer x), ord_artin_eq_neg_deg A, d]
    simp
  · rw [show V.inv = ⊥ from (Submodule.eq_bot_iff _).2 fun y m => by_contra fun y0 => c fun b hb => ?_]
    · simp
    obtain ⟨u, rfl⟩ := (A (lf x.v)).1 b
    rw [mem] at hb
    exact Units.ext (smul_left_injective ℂ y0 (by simpa [act u hb] using mem_inv.1 m u hb))

theorem IsNormTwistOfCharacter.dual (d : V.IsDual U) : IsNormTwistOfCharacter a U (-t) χ⁻¹ := by
  obtain ⟨B, p, q⟩ := d
  refine ⟨by simpa [h.1] using p, fun u => ?_⟩
  have : ((nrm t u)⁻¹ * χ (a _ u)) • U.ρ u = 1 := B.mul_right_inj.1 (by simpa [h.rho] using q u)
  rw [← this, smul_smul]
  congr 1
  simp [nrm, Complex.cpow_neg]; field_simp

theorem IsNormTwistOfCharacter.eps (hχ : Continuous χ) (L : IsLocalLanglandsData a ε r) (s : ℂ) : V.eps ε Φ (WeilDeligneTheory.psi x) (s + t) = tateEpsilonFactor x χ s := by
  rw [WD.eps, h.invN, div_self, mul_one]
  swap
  · rw [h.rho, smul_smul, detOn_smul]
    exact pow_ne_zero _ (by simp [nrm_ne, Nat.ne_zero_of_lt (one_lt_q (lf x.v))])
  obtain ⟨W, hW⟩ := (Fin1.parameterFacts_holds dic).tws _ _ V (s + t)
  obtain ⟨D, hD⟩ := (llc.2.1.1 (lf x.v)).2.1 (WeilDeligneTheory.psi x) (psi_good x).1 (psi_good x).2
  obtain ⟨⟨_, c, tp, ι, p1, p2, θ, p3, p4, p5, p6⟩, e, e'⟩ := Fin0.modelExistsAtPoint_holds (lf x.v) x (.refl _) ⟨fun _ => rfl, rfl⟩
  dsimp only at e
  obtain rfl := e.symm
  obtain rfl : c = .refl _ := e'
  obtain ⟨mA, mE, -⟩ := MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r L _ ⟨_, _, tp, ι, p1, p2, θ, p3, p4, p5, p6⟩
  have mE := mE D 1 W
  rw [hD, hW] at mE
  refine mE.trans (.trans (congrArg (fun f => WeilDeligneTheory.deligneEpsilon x (WeilDeligneTheory.psi x) (dx x) (WeilDeligneTheory.subgroupExtendByZero₃ f)) (funext fun u => ?_))
    (((WeilDeligneTheory.E.isEps ClassFieldsTheory.deligne41).one x _ (dx x) (χ * WeilDeligneTheory.E.om x s) (psi_good x) inferInstance (hχ.mul (WeilDeligneTheory.E.continuous_normQuasicharacter s))).trans ?_))
  · obtain ⟨u, rfl⟩ := θ.surjective u
    show V.tr (θ.symm (θ u)) * nrm (s + t) (θ.symm (θ u)) = χ (WeilDeligneTheory.weilReciprocityMap x (θ u)) * (x.q : ℂ) ^ (-(od (WeilDeligneTheory.weilReciprocityMap x (θ u)) : ℂ) * s)
    rw [θ.symm_apply_apply, ← show a _ u = WeilDeligneTheory.weilReciprocityMap x (θ u) from Units.ext (mA u), ord_artin_eq_neg_deg L.1, ← localField_q_eq, WD.tr, h.rho,
      show nrm (s + t) u = ((lf x.v).q : ℂ) ^ (deg u * s) * nrm t u by simp [nrm, mul_add, Complex.cpow_add _ _ (q_ne _)]]
    have := nrm_ne t u
    simp; field_simp
  · rw [WeilDeligneTheory.E.tate_mul_normQuasicharacter, tateEpsilonFactor, ← Real.rpow_intCast, ← Complex.cpow_mul_ofReal_nonneg (by positivity)]
    congr 2; push_cast; ring

omit h in
theorem IsNormTwistOfCharacter.gam {V U : WD (lf x.v) n} (h : IsNormTwistOfCharacter a V t χ) (one : n = 1) (hχ : Continuous χ) (L : IsLocalLanglandsData a ε r) (d : V.IsDual U)
    (f : deg Φ = -1) (s : ℂ) : V.eps ε Φ (WeilDeligneTheory.psi x) (s + t) * V.WeilDeligneLFactorInv Φ (s + t) / U.WeilDeligneLFactorInv Φ (1 - (s + t)) = gam x χ s := by
  subst one
  rw [h.eps hχ L, h.linv hχ L.1 f, show 1 - (s + t) = 1 - s + -t by ring, (h.dual d).linv hχ.inv L.1 f]; rfl

omit h in
theorem gamma_eq {π : Form} (one : π.N = 1) {w : RamanujanSelberg.Pl π.K} {χ : (WeilDeligneTheory.ptV π.K w).Kˣ →* ℂˣ} (hχ : Continuous χ)
    (H : ∀ a ε r, IsLocalLanglandsData a ε r → ∀ V, π.IsPar w V → IsNormTwistOfCharacter (x := WeilDeligneTheory.ptV π.K w) a V π.x χ) : π.gamma w = gam _ χ := by
  have ep {p : (ℂ → ℂ) → Prop} (e : ∃ γ, p γ) (u : ∀ γ, p γ → γ = gam _ χ) : Classical.epsilon p = gam _ χ :=
    u _ (Classical.epsilon_spec e)
  refine ep ?_ ?_
  · obtain ⟨a, ε, r, L⟩ := llc.2.2.1
    obtain ⟨V, hV⟩ := π.exists_isPar w
    obtain ⟨U, d⟩ := (Fin1.parameterFacts_holds dic).dual _ _ V
    obtain ⟨Φ, f⟩ := exists_frob (lf w)
    exact ⟨_, a, ε, r, V, U, Φ, _, L, hV, d, f, (isStdPsi_iff (x := WeilDeligneTheory.ptV π.K w)).2 rfl, fun _ => rfl⟩
  · rintro γ ⟨a, ε, r, V, U, Φ, ψ, L, hV, d, f, s, e⟩
    obtain rfl := (isStdPsi_iff (x := WeilDeligneTheory.ptV π.K w)).1 s
    exact funext fun s => (e s).trans ((H a ε r L V hV).gam one hχ L d f s)

end ArtinSoluble.C.Zeta.TateFactors
