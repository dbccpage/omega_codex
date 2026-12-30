import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.LimitPlace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.TwistedDifferences
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.AutomorphismPairs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.StabiliserIndex
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem two_le_prime_atEveryPrime (X : CtxAtEveryPrime p) : 2 ≤ p := by
  have h1 := (Fact.out : p.Prime).two_le
  have h2 : 2 ≤ p := X.hyp.1.1
  omega

theorem beta_scaled_eq_sum_atEveryPrime {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {zn : ℕ → PtAtEveryPrime M} {e : ℕ → Fin (M.d + 1) → ℕ} (hs : SclAtEveryPrime z zn e) (N : ℕ)
    (a : M.B) : (onAtEveryPrime z (zn N)).β a = ∑ j, z.G.θ j * ((p : z.G.CC) ^ e N j * z.G.io (form (z.c j) a)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  change z.G.θ j * z.G.io (form ((zn N).c j) a) = _
  rw [hs N j, form_smul_left₄, map_mul, map_pow, map_natCast]

theorem beta_lim_atEveryPrime {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {zn : ℕ → PtAtEveryPrime M} {e : ℕ → Fin (M.d + 1) → ℕ} (hs : SclAtEveryPrime z zn e)
    {J : Finset (Fin (M.d + 1))} {𝒰 : Ultrafilter ℕ} (hJ : Shr 𝒰 (J : Set (Fin (M.d + 1))) e) {a : ℕ → M.B} {a0 : M.B}
    (ha : Tendsto a 𝒰 (𝓝 a0)) :
    Tendsto (fun N => ((onAtEveryPrime z (zn N)).β (a N) : z.G.CC)) 𝒰 (𝓝 (∑ j ∈ J, z.G.θ j * z.G.io (form (z.c j) a0))) := by
  classical
  have h1 : ∑ j ∈ J, z.G.θ j * z.G.io (form (z.c j) a0) =
      ∑ j, z.G.θ j * ((if j ∈ J then 1 else 0) * z.G.io (form (z.c j) a0)) := by
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [beta_scaled_eq_sum_atEveryPrime hs, h1]
  refine tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (Tendsto.mul ?_
    ((((continuous_gaussField_io z.G).comp (continuous_form₂ (z.c j))).tendsto a0).comp ha))
  split_ifs with hj
  · simp only [(hJ j).1 hj, pow_zero]
    exact tendsto_const_nhds
  · refine (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_).comp ((hJ j).2 hj)
    rw [z.G.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem exists_fix_twisted_sub_eq_neg_sum_atEveryPrime (T : PreAtEveryPrime A) {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {zn : ℕ → PtAtEveryPrime M} {e : ℕ → Fin (M.d + 1) → ℕ}
    {J : Finset (Fin (M.d + 1))} {𝒰 : Ultrafilter ℕ} {g : ℕ → Fin (M.d + 1) → T.KK} {B : Finset T.KK}
    {U : Subgroup (padicInertiaSubgroup p)} {io : ℕ → (T.KK →+* z.G.CC)} {x : ℕ → z.G.CC} {q : ℕ → z.G.De → X.F} {κ : z.G.CC}
    {O : Place (Qb p) T.KK} (hU : z.Grp U) (hs : SclAtEveryPrime z zn e) (hJ : Shr 𝒰 (J : Set (Fin (M.d + 1))) e)
    (hO : TendsToPlace 𝒰 (fun N => io N) O) (hx : Tendsto x 𝒰 (𝓝 κ))
    (hz : ∀ᶠ N in (𝒰 : Filter ℕ), IsZeroWithClass₂AtEveryPrime T.toPre0AtEveryPrime (onAtEveryPrime z (zn N)) (g N) B U (io N) (x N) (q N))
    (γ : RingAut z.G.CC × padicInertiaSubgroup p) (h1 : γ ∈ eventualStabilizer z.G 𝒰 (fun N => io N) B) (h2 : γ ∈ automorphismPairs z.G U) :
    ∃ f : T.E, (f : ArithSemidirectProduct₂AtEveryPrime A).left ∈ M.V ∧ glAtEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) = (γ.2 : padicAbsGaloisGroup p) ∧ FixAtEveryPrime T.toPre0AtEveryPrime O f ∧
      z.G.io (chi p (γ.2 : padicAbsGaloisGroup p)) * γ.1 κ - κ =
        - ∑ j ∈ J, z.G.θ j * z.G.io (form (z.c j) (M.ab (f : ArithSemidirectProduct₂AtEveryPrime A).left)) := by
  let w1 : A.G1 := ⟨γ.2, (A.mem γ.2).mp (hU.2.1 h2.1)⟩
  have h3 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ f : T.E, ((f : ArithSemidirectProduct₂AtEveryPrime A).left ∈ M.V ∧ (f : ArithSemidirectProduct₂AtEveryPrime A).right = w1 ∧
      ∀ a, γ.1 (io N a) = io N (T.act f a)) ∧
      z.G.io (chi p (γ.2 : padicAbsGaloisGroup p)) * γ.1 (x N) - x N = - (onAtEveryPrime z (zn N)).β (M.ab (f : ArithSemidirectProduct₂AtEveryPrime A).left) := by
    filter_upwards [hz, h1] with N a b
    obtain ⟨f, e1, e2, e3, e4⟩ := a.2.2.2.2.2 γ.1 γ.2 h2.1 h2.2 b
    exact ⟨f, ⟨e1, Subtype.ext e2, e3⟩, e4⟩
  obtain ⟨f, hf⟩ := h3.choice
  obtain ⟨f0, a1, a2, a3, a4⟩ := exists_limit_element_preserving_place_atEveryPrime T.toPre0AtEveryPrime M.ex.1 O 𝒰 io hO γ.1 h2.2.1 w1 f (hf.mono fun N h => h.1)
  refine ⟨f0, a1, congrArg Subtype.val a2, a4, ?_⟩
  have hσc : Continuous γ.1 := (AddMonoidHomClass.isometry_of_norm γ.1 h2.2.1).continuous
  have b1 : Tendsto (fun N => z.G.io (chi p (γ.2 : padicAbsGaloisGroup p)) * γ.1 (x N) - x N) 𝒰
      (𝓝 (z.G.io (chi p (γ.2 : padicAbsGaloisGroup p)) * γ.1 κ - κ)) :=
    (tendsto_const_nhds.mul ((hσc.tendsto _).comp hx)).sub hx
  have b2 := (beta_lim_atEveryPrime hs hJ (((ab_mul_and_continuousOn_atEveryPrime M).2.continuousAt (M.ex.1.mem_nhds a1)).tendsto.comp a3)).neg
  exact tendsto_nhds_unique (b1.congr' (hf.mono fun N h => h.2)) b2

theorem limitClassHasPlaceCocycle_of_hypotheses_atEveryPrime (h : InAtEveryPrime p) : LimitClassHasPlaceCocycleAtEveryPrime p := by
  classical
  intro X A T M z zn e J 𝒰 g B U io x q κ O a hD hs hJ hO hx hz
  have hU : z.Grp U := hD.2.2.2.2.1
  have hS := relIndex_eventualStabilizer_ne_zero_atEveryPrime h T hD 𝒰 e io (hz.mono fun N b => ⟨b.2.2.1.1, b.1⟩)
  refine ⟨fun hκ => ⟨_, finiteIndex_map_snd z.G h.emb hU.1 _ hS, ?_⟩, fun H hH hc => ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨f, a1, a2, a3, a4⟩ := exists_fix_twisted_sub_eq_neg_sum_atEveryPrime T hU hs hJ hO hx hz γ hγ.1 hγ.2
    refine ⟨f, a1, a2, a3, fun j hj => ?_⟩
    rw [hκ, twisted_sub_sum_theta_eq_neg_sum z.G hγ.2.2, neg_inj, ← sub_eq_zero, ← Finset.sum_sub_distrib] at a4
    have b := eq_zero_of_sum_theta_mul_eq_zero₂ z.G (a := fun j => if j ∈ J then (a j - chi p (γ.2 : padicAbsGaloisGroup p) * (γ.2 : padicAbsGaloisGroup p) • a j) -
      form (z.c j) (M.ab (f : ArithSemidirectProduct₂AtEveryPrime A).left) else 0) (by
        rw [← a4]
        simp only [apply_ite z.G.io, map_zero, mul_ite, mul_zero]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact Finset.sum_congr rfl fun j _ => by rw [map_sub, mul_sub]) j
    rw [if_pos hj] at b
    exact (sub_eq_zero.mp b).symm
  · refine sub_eq_zero.mp (eq_zero_of_twisted_fixed_finite_index_atEveryPrime z.G h.tw (two_le_prime_atEveryPrime X) hU.1 _
      (Subgroup.relIndex_inf_ne_zero hS (relIndex_comap_snd_ne_zero z.G hH)) _ fun γ h1 h2 => ?_)
    obtain ⟨f, a1, a2, a3, a4⟩ := exists_fix_twisted_sub_eq_neg_sum_atEveryPrime T hU hs hJ hO hx hz γ h1.1 h2
    have b := twisted_sub_sum_theta_eq_neg_sum z.G h2.2 J a
    rw [Finset.sum_congr rfl fun j hj => by rw [hc γ.2 h1.2 f a1 a2 a3 j hj]] at a4
    rw [map_sub]
    linear_combination a4 - b

end

end AbsoluteGrothendieck.W82.Ls
