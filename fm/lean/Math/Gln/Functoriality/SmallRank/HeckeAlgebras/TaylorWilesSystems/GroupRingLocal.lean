import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements

open AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace TameTaylorWilesSystems.CommonEigenvectors
noncomputable section

section
variable {l : ℕ} [Fact l.Prime] (E : Cf l) (q N : ℕ)

def mI : Ideal (PolarisedDeformation.DiamondGroupRing E q N) := (maximalIdeal (OE E)).comap (PolarisedDeformation.aug E q N)
def lI : Ideal (PolarisedDeformation.DiamondGroupRing E q N) := (maximalIdeal (OE E)).map (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N))

lemma aug_alg (o : OE E) : PolarisedDeformation.aug E q N (algebraMap _ _ o) = o := by
  rw [AlgHom.commutes]; rfl

lemma lI_le_mI : lI E q N ≤ mI E q N := by
  rw [lI, Ideal.map_le_iff_le_comap]
  intro o ho
  show PolarisedDeformation.aug E q N (algebraMap _ _ o) ∈ maximalIdeal _
  rw [aug_alg]; exact ho

lemma l_mem : ((l : ℕ) : PolarisedDeformation.DiamondGroupRing E q N) ∈ lI E q N := by
  have h : ((l : ℕ) : OE E) ∈ maximalIdeal (OE E) := by
    rw [mem_lam]; simpa using norm_natCast_lt_one_and_ne_zero.1
  have := Ideal.mem_map_of_mem (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N)) h
  rwa [map_natCast] at this

lemma sub_aug_mem (x : PolarisedDeformation.DiamondGroupRing E q N) :
    x - algebraMap (OE E) _ (PolarisedDeformation.aug E q N x) ∈ (lI E q N).radical := by
  induction x using AddMonoidAlgebra.induction_on with
  | of d =>
    refine ⟨l ^ N, ?_⟩
    have ha : PolarisedDeformation.aug E q N (AddMonoidAlgebra.of _ _ (Multiplicative.ofAdd d)) = 1 := by simp [PolarisedDeformation.aug]
    have : Nontrivial (PolarisedDeformation.DiamondGroupRing E q N ⧸ lI E q N) := Ideal.Quotient.nontrivial_iff.2 (fun h => by
      have h1 : (1 : PolarisedDeformation.DiamondGroupRing E q N) ∈ mI E q N := lI_le_mI E q N (h ▸ Submodule.mem_top)
      change PolarisedDeformation.aug E q N 1 ∈ maximalIdeal (OE E) at h1
      rw [map_one] at h1
      exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h1))
    have : CharP (PolarisedDeformation.DiamondGroupRing E q N ⧸ lI E q N) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
      rw [← map_natCast (Ideal.Quotient.mk (lI E q N)), Ideal.Quotient.eq_zero_iff_mem]; exact l_mem E q N)
    have e1 : (AddMonoidAlgebra.of (OE E) (Fin q → ZMod (l ^ N)) (Multiplicative.ofAdd d)) ^ l ^ N = 1 := by
      have : (l ^ N) • d = 0 := funext fun i => by simp [nsmul_eq_mul]
      rw [← map_pow, ← ofAdd_nsmul, this, ofAdd_zero, map_one]
    rw [ha, map_one, ← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_sub, map_one]
    have e2 := sub_pow_char_pow (p := l) (Ideal.Quotient.mk (lI E q N)
      (AddMonoidAlgebra.of (OE E) (Fin q → ZMod (l ^ N)) (Multiplicative.ofAdd d))) 1 N
    rw [e2, one_pow, ← map_pow, e1, map_one, sub_self]
  | add x y hx hy =>
    have := Ideal.add_mem _ hx hy
    rwa [map_add, map_add, add_sub_add_comm]
  | smul c x hx =>
    have := Ideal.mul_mem_left _ (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) c) hx
    rwa [map_smul, smul_eq_mul, map_mul, Algebra.smul_def, ← mul_sub]

lemma mI_le_radical_lI : mI E q N ≤ (lI E q N).radical := fun x hx => by
  have h1 : algebraMap (OE E) _ (PolarisedDeformation.aug E q N x) ∈ (lI E q N).radical :=
    Ideal.le_radical (Ideal.mem_map_of_mem _ hx)
  simpa using Ideal.add_mem _ (sub_aug_mem E q N x) h1

variable {E}
theorem groupRing_isLocalRing_complete (fd : FiniteDimensional ℚ_[l] E) :
    ∃ _ : IsLocalRing (PolarisedDeformation.DiamondGroupRing E q N), IsCompleteNoetherianLocal₇ (PolarisedDeformation.DiamondGroupRing E q N) ∧
      ∀ x : PolarisedDeformation.DiamondGroupRing E q N, x ∈ maximalIdeal (PolarisedDeformation.DiamondGroupRing E q N) ↔ ‖(PolarisedDeformation.aug E q N x : Ql l)‖ < 1 := by
  have : IsNoetherianRing (OE E) := noethO fd
  have : IsAdicComplete (maximalIdeal (OE E)) (OE E) := complO' fd
  have : IsNoetherianRing (PolarisedDeformation.DiamondGroupRing E q N) := Algebra.FiniteType.isNoetherianRing (OE E) _
  have : IsPrecomplete (maximalIdeal (OE E)) (PolarisedDeformation.DiamondGroupRing E q N) := LocalLiftingRing.A.prec_fin _
  have : IsAdicComplete (maximalIdeal (OE E)) (PolarisedDeformation.DiamondGroupRing E q N) := {}
  have cJ : IsAdicComplete (lI E q N) (PolarisedDeformation.DiamondGroupRing E q N) := (IsAdicComplete.map_algebraMap_iff _ _).2 this
  have hjac : mI E q N ≤ (⊥ : Ideal (PolarisedDeformation.DiamondGroupRing E q N)).jacobson := (mI_le_radical_lI E q N).trans
    (Ideal.radical_le_jacobson.trans ((Ideal.jacobson_mono (IsAdicComplete.le_jacobson_bot _)).trans_eq
      Ideal.jacobson_idem))
  have unit : ∀ x : PolarisedDeformation.DiamondGroupRing E q N, IsUnit (PolarisedDeformation.aug E q N x) → IsUnit x := fun x hu => by
    obtain ⟨u, hu⟩ := hu
    have hz : 1 - algebraMap (OE E) _ (u⁻¹ : (OE E)ˣ) * x ∈ mI E q N := by
      show PolarisedDeformation.aug E q N _ ∈ maximalIdeal _
      rw [map_sub, map_one, map_mul, aug_alg, ← hu, Units.inv_mul, sub_self]; exact zero_mem _
    have := Ideal.mem_jacobson_bot.1 (hjac hz) (-1)
    rw [show (1 - algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) (u⁻¹ : (OE E)ˣ) * x) * -1 + 1 =
      algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) (u⁻¹ : (OE E)ˣ) * x by ring] at this
    exact isUnit_of_mul_isUnit_right this
  have : Nontrivial (PolarisedDeformation.DiamondGroupRing E q N) := inferInstance
  let hL : IsLocalRing (PolarisedDeformation.DiamondGroupRing E q N) := .of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (PolarisedDeformation.aug E q N a) with h1 | h1
    · exact .inl (unit a h1)
    · exact .inr (unit _ (by rwa [map_sub, map_one]))
  have hm : maximalIdeal (PolarisedDeformation.DiamondGroupRing E q N) = mI E q N := Ideal.ext fun x => by
    rw [mem_maximalIdeal, mem_nonunits_iff, mI, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    exact ⟨fun h hu => h (unit x hu), fun h hu => h (hu.map _)⟩
  refine ⟨hL, ⟨inferInstance, ?_⟩, fun x => ?_⟩
  · obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (mI_le_radical_lI E q N)
      (IsNoetherian.noetherian _)
    rw [hm]
    exact BreuilKisin.PointClosedness.compl_of n ((Ideal.pow_le_pow_right n.le_succ).trans hn) (lI_le_mI E q N)
  · rw [hm, mI, Ideal.mem_comap, mem_lam]
end

theorem groupRingCompleteLocal_holds : TameTaylorWilesSystems.TaylorWilesLevels.GroupRingCompleteLocal := fun _ _ _ q N fd => groupRing_isLocalRing_complete q N fd

end
end TameTaylorWilesSystems.CommonEigenvectors
