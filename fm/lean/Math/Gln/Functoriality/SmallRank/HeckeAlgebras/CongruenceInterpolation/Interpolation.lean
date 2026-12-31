import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.GroupRingForms
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.RankOneIdempotentLifting
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.IwahoriRestriction
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace CgU
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ HeckeOperatorCongruence RootOfUnityEvaluation GroupRingTwist TaylorWilesLevels
namespace IC
variable (c : IC)

theorem localisedEigenspace_congr {ζ ζ' : Ql c.l} (h : ζ = ζ') (hζ : ζ ^ (c.l ^ c.K) = 1) (hζ' : ζ' ^ (c.l ^ c.K) = 1)
    (x' : c.𝒜.X) : c.Pd hζ x' = c.Pd hζ' x' := by subst h; rfl

theorem ζk_zero : c.ζk 0 = 1 := by simp [ζk]

theorem χZ_w (k : ZMod (c.l ^ c.K)) (j : Fin c.a) {y : Fv c.w} (hy : Valued.v y = 1) :
    c.χZ (c.hk k) c.w j y = c.ζk k ^ ((j.val : ZMod (c.l ^ c.K)) * c.γ y).val := by
  simp only [χZ, χA_w, groupRingTameChar, if_pos hy]
  show ParahoricCharacters.ev c.E c.K _ _ = _
  rw [ev_single]; simp

theorem χZ_close (k : ZMod (c.l ^ c.K)) (j : Fin c.a) (y : Fv c.w) (hy : Valued.v y = 1) :
    ‖c.χZ (c.hk k) c.w j y - 1‖ < 1 := by
  rw [c.χZ_w k j hy]; exact root_pow_close (c.hk k) _

theorem reg (k : ZMod (c.l ^ c.K)) (hkc : c.ζk k ^ (c.l ^ c.c) ≠ 1) (i j : Fin c.a) (hij : c.b c.w i ≠ c.b c.w j) :
    ∃ y, Valued.v y = 1 ∧ c.χZ (c.hk k) c.w ⟨c.b c.w i, c.hb i⟩ y ≠ c.χZ (c.hk k) c.w ⟨c.b c.w j, c.hb j⟩ y := by
  obtain ⟨y, hy1, hyγ⟩ := c.γ_onto 1
  refine ⟨y, hy1, ?_⟩
  rw [c.χZ_w k _ hy1, c.χZ_w k _ hy1, hyγ, mul_one, mul_one]
  have hlt : ∀ i, c.b c.w i < c.l ^ c.K := fun i =>
    lt_of_lt_of_le (c.hb i) (c.hac.trans (Nat.pow_le_pow_right (Fact.out : c.l.Prime).pos c.hcK.le))
  simp only [Fin.val_mk, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt i), Nat.mod_eq_of_lt (hlt j)]
  intro heq
  apply hkc
  have hζ0 : c.ζk k ≠ 0 := fun h0 => by
    have := c.hk k; rw [h0, zero_pow (pow_pos (Fact.out : c.l.Prime).pos c.K).ne'] at this; exact zero_ne_one this
  set ζ := c.ζk k
  obtain ⟨d, hd, hdpos, hdlt⟩ : ∃ d, ζ ^ d = 1 ∧ 0 < d ∧ d < c.a := by
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨c.b c.w j - c.b c.w i, ?_, by omega, by have := c.hb j; omega⟩
      have := heq.symm
      rw [show c.b c.w j = c.b c.w i + (c.b c.w j - c.b c.w i) by omega, pow_add] at this
      exact (mul_eq_left₀ (pow_ne_zero _ hζ0)).1 this
    · refine ⟨c.b c.w i - c.b c.w j, ?_, by omega, by have := c.hb i; omega⟩
      have := heq
      rw [show c.b c.w i = c.b c.w j + (c.b c.w i - c.b c.w j) by omega, pow_add] at this
      exact (mul_eq_left₀ (pow_ne_zero _ hζ0)).1 this
  have h1 : orderOf ζ ∣ c.l ^ c.K := orderOf_dvd_of_pow_eq_one (c.hk k)
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow (Fact.out : c.l.Prime)).1 h1
  have h2 : orderOf ζ ∣ d := orderOf_dvd_of_pow_eq_one hd
  have h3 : c.l ^ e < c.l ^ c.c := by
    rw [← he]; exact lt_of_le_of_lt (Nat.le_of_dvd hdpos h2) (lt_of_lt_of_le hdlt c.hac)
  have h4 : e ≤ c.c := ((Nat.pow_lt_pow_iff_right (Fact.out : c.l.Prime).one_lt).1 h3).le
  rw [← orderOf_dvd_iff_pow_eq_one, he]
  exact Nat.pow_dvd_pow _ h4
end IC
end CgU
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace CgU
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ HeckeOperatorCongruence RootOfUnityEvaluation GroupRingTwist TaylorWilesLevels
namespace IC
variable (c : IC)

theorem occurs_of_localisedEigenspace_ne_bot {k : ZMod (c.l ^ c.K)} {x' : c.𝒜.X} (h : c.Pd (c.hk k) x' ≠ ⊥) :
    c.𝒜.OccursAtLevel₂ {c.w} c.b (c.χZ (c.hk k)) x' := by
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 h
  have hz0 : c.C.map (c.evZ (c.hk k)) *ᵥ u ≠ 0 := fun h0 =>
    hu0 (inj_C c.RC _ (by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h0, Matrix.mulVec_zero]))
  have hu' : c.C.map (c.evZ (c.hk k)) *ᵥ u ∈ c.CoordinatePieceAtRoot (c.hk k) x' := hu
  rw [CoordinatePieceAtRoot, Submodule.mem_comap] at hu'
  refine (Submodule.ne_bot_iff _).2 ⟨_, ⟨hu'.1, by rw [← c.baseChangeForms_eval_rootOfUnity]; exact hu'.2⟩, fun h0 => hz0 ?_⟩
  exact cb_injective_of_linearIndependent _ (c.basis_linearIndependent_and_span_eq (Ql c.l) (c.evZ (c.hk k))).1 (by rw [h0, map_zero])

theorem main (hBlk : ParahoricCharacters.IwahoriBlockCharacter) (hRc : T.LocalReciprocityProperties) (g₀ : G) (hg₀ : g₀ ∈ Ine c.P ⊓ Gal c.L) :
    tyI (fun j : Fin c.a => (Finset.univ.filter fun i => c.b c.w i = j).card) (fun _ => (1 : Ol c.l))
      (c.σ g₀).val ≤ Ideal.span {(c.l : Ol c.l) ^ (c.K - c.c)} := by
  have hrc : Valued.v (rc c.w c.P g₀) = 1 := (hRc c.L c.w c.P c.ov).1 g₀ hg₀
  obtain ⟨u, hu, hu0⟩ := c.x_piece
  have hne0 : c.Pd (c.hk 0) c.x ≠ ⊥ := by
    rw [c.localisedEigenspace_congr c.ζk_zero (c.hk 0) c.hz1]
    exact (Submodule.ne_bot_iff _).2 ⟨u, hu, hu0⟩
  let p₀ : c.Pt := ⟨0, ⟨c.x, (c.mem_and_top_le_iSup_eigenspace 0).1, hne0⟩⟩
  refine ParahoricCharacters.famTy c.l c.a c.E c.L c.K c.c c.dd c.ρb c.Tm c.Pt (fun p => c.ζk p.1) (fun p => c.𝒜.r p.2.1)
    (fun p => c.Pd (c.hk p.1) p.2.1) p₀ c.σ g₀ _ (fun j => (j.val : ZMod (c.l ^ c.K)) * c.γ (rc c.w c.P g₀))
    c.fd c.apos c.hcK c.hac c.ovr c.irr (fun p => c.hk p.1) ?_ (fun p => p.2.2.2) (fun p => c.𝒜.cont _)
    ?_ ?_ ?_ c.ζk_zero c.lift c.iso hg₀.2
  · intro z hz
    obtain ⟨k, rfl⟩ := c.root_eq hz
    refine eq_top_iff.2 ((c.top_le_iSup_localisedEigenspace (c.hk k) (c.sF k) (c.mem_and_top_le_iSup_eigenspace k).2).trans (iSup₂_le fun x' hx' => ?_))
    by_cases hne : c.Pd (c.hk k) x' = ⊥
    · rw [hne]; exact bot_le
    · exact le_iSup₂_of_le (⟨k, ⟨x', hx', hne⟩⟩ : c.Pt) rfl le_rfl
  · intro p g hg
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 p.2.2.2
    have hz0 : c.C.map (c.evZ (c.hk p.1)) *ᵥ v ≠ 0 := fun h0 =>
      hv0 (inj_C c.RC _ (by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h0, Matrix.mulVec_zero]))
    have he : c.e.map (c.evZ (c.hk p.1)) *ᵥ (c.C.map (c.evZ (c.hk p.1)) *ᵥ v) =
        c.C.map (c.evZ (c.hk p.1)) *ᵥ v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, c.eC]
    exact c.cg_piece (c.hk p.1) p.2.1 hv hz0 he g hg
  · intro p g hg v hv
    exact c.traceMatrix_mulVec_eq_trace_smul p g hg v hv
  · intro p hpc
    have hpt := IwahoriLevelPoints₂.point c.D c.formsFiniteFreeBaseChange₂ c.h1 hBlk c.𝒜 c.hw c.ov c.hb c.hmono
      (χ := c.χZ (c.hk p.1)) (fun j => ((c.admissible_map_groupRingChar (c.evZ (c.hk p.1))).1 c.w (Finset.mem_singleton_self _)).2.2.2 j)
      (fun j y hy => c.χZ_close p.1 j y hy) (c.reg p.1 hpc) c.hq1 p.2.1 (c.occurs_of_localisedEigenspace_ne_bot p.2.2.2) g₀ hg₀
    have hfun : (fun j => c.χZ (c.hk p.1) c.w j (rc c.w c.P g₀)) =
        fun j : Fin c.a => c.ζk p.1 ^ ((j.val : ZMod (c.l ^ c.K)) * c.γ (rc c.w c.P g₀)).val :=
      funext fun j => c.χZ_w p.1 j hrc
    rw [hfun] at hpt
    exact hpt
end IC
end CgU

open CgU in
theorem interpolationModPower_of (hFm : T.FormsFiniteFreeBaseChange) (hLoc : T.LocalisationIdempotentBaseChange) (hH1 : T.H1) (hRc : T.LocalReciprocityProperties) (hM : PolarisedDeformation.D.HeckeOperatorsExtend) : T.InterpolationModPower := by
  intro l a _ E F L _ T ρb Γ _ U Δ D ι _ _ τ 𝒜 w P b K c x σ hCM hE hl hOver hIrr hAdm hP hq hac hocc hσ
    hiso g hg
  by_cases hKc : K ≤ c
  · rw [Nat.sub_eq_zero_of_le hKc, pow_zero, Ideal.span_singleton_one]; exact le_top
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    rw [TypeIdealGenerators.typeIdeal_eq_span]
    refine (Ideal.span_le.2 ?_).trans bot_le
    rintro r (⟨i, rfl⟩ | ⟨I, f, g', rfl⟩)
    · have h1 : ((σ g).val : Matrix (Fin 0) (Fin 0) (Ol l)).charpoly = 1 := Matrix.det_isEmpty
      simp only [TypeIdealGenerators.charpolyGenerator, h1, Finset.univ_eq_empty, Finset.prod_empty, sub_self, Polynomial.coeff_zero]
      exact Ideal.zero_mem _
    · exact (f 0).elim0
  let ic : IC := IC.mk l a E F L T ρb Γ U Δ D ι τ 𝒜 w P b K c x σ hCM hE hOver hIrr hAdm hP hq hac hocc hσ
    hiso (by omega) ha hFm hLoc hH1 hM
  exact ic.main ParahoricCharacters.blkIw hRc g hg

end
end TameTaylorWilesSystems
end
