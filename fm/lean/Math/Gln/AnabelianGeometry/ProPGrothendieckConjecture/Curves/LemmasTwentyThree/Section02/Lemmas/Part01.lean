import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.CurveTowers.A
open scoped Classical
theorem q1_of (ka : A.FieldMapsAct) : Q1 := by
  rintro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π jc ji - - ker cj - fr O
  obtain ⟨G, -⟩ := q2_gh mc
  obtain ⟨T₀, -, ka⟩ := ka p Ω Q M C r x h 𝓘 hp fe mc
  have : T2Space Q := .of_injective_continuous ji jc
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
  have := G.1.2.2.2.1
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  let X : ClosedCurveField p := { Ω := Ω, dim := klT.symm.trans G.1.2.1, ζ := ζ, ep := hζ }
  obtain ⟨D, hD⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one O.isOpen O.one_mem
  obtain ⟨b, hb⟩ := fe.1 D.toOpenSubgroup
  obtain ⟨a, ⟨l, mw, T, U₀, t⟩, ab⟩ := (fr.and_eventually (eventually_ge_atTop b)).exists
  have pw : ∀ y : Q, y ^ p ^ a ∈ O := fun y => by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ab
    rw [pow_add, pow_mul, ← hb]
    exact pow_mem (hD (D.toSubgroup.pow_index_mem y)) _
  obtain ⟨cq, on⟩ := LayerWithFilledCusps.on (X := X) G l
  have sq : Function.Surjective l.q := fun y => by
    obtain ⟨-, ⟨_, _, m⟩, -⟩ := l.fe
    obtain ⟨v, rfl⟩ := m.2.2.1 y
    obtain ⟨u, m, e⟩ := on v
    exact ⟨_, l.lk.2 u v m e⟩
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  obtain ⟨N, hN⟩ := q1_cen ((O.toSubgroup.subgroupOf l.O.toSubgroup).map l.q) (l.q.isOpenMap_of_sigmaCompact sq cq _ (O.isOpen.preimage continuous_subtype_val))
  let N₀ : OpenSubgroup Q := ⟨(N.toSubgroup.comap l.q).map l.O.toSubgroup.subtype, l.O.isOpen.isOpenMap_subtype_val _ (N.isOpen'.preimage cq)⟩
  obtain ⟨U, hU⟩ := exists_openSubgroup_conj_inv_mul_mem jc ji (ker ▸ inferInstance) N₀
  obtain ⟨S, hS⟩ := ((eventually_inv_mul_mem_openSubgroup (X := X) G N₀).and (show ∀ᶠ γ in fixingFiniteSetFilter Ω, _ from ⟨T₀, fun γ o g => ka γ g o⟩)).and (show ∀ᶠ γ in fixingFiniteSetFilter Ω, ∀ z ∈ T, γ z = z from ⟨T, fun _ o => o⟩)
  refine ⟨S, U ⊓ U₀, fun γ e m s P => ?_⟩
  obtain ⟨⟨c1, c2⟩, c3⟩ := hS γ s
  obtain ⟨α, -, xa, -⟩ := c2 P.choose P.choose_spec.1
  obtain ⟨β, hβ, nb⟩ := hU e m.1
  have na := c1 α xa
  have lf : ∀ {φ : MulAut Q}, (∀ y, y⁻¹ * φ y ∈ N₀) → ∀ y : l.O.toSubgroup, ∃ z : l.O.toSubgroup, z = φ y ∧ (l.q y)⁻¹ * l.q z ∈ N := fun n y =>
    let ⟨w, w1, w2⟩ := n y
    ⟨y * w, (inv_mul_eq_iff_eq_mul.1 w2.symm).symm, by rw [map_mul, inv_mul_cancel_left]; exact w1⟩
  choose f f1 f2 using lf na
  choose g g1 g2 using lf nb
  obtain ⟨d, hd⟩ := t γ e m.2 c3 P f g (fun u => (xa u).imp fun v w => ⟨w.1, fun y o => by rw [f1, ← o]; exact w.2.symm⟩) fun y => by rw [g1, hβ]
  obtain ⟨_, ⟨w, wO, rfl⟩, hw⟩ := hN d (sq.forall.2 fun y => by
    have := mul_mem (g2 y) (N.isNormal'.conj_mem _ (inv_mem (f2 y)) d)
    rw [hd] at this
    simpa [mul_assoc] using this)
  refine fun u => (xa u).imp fun v o => ⟨o.1, fun c ⟨k1, k2, k3⟩ y z z' e1 e2 e3 => ?_⟩
  let χ : O.toSubgroup →* Multiplicative ℂ_[p] := .mk' (fun y => .ofAdd (c y)) k2
  have kq := (mw.trans fun _ o => closure_mono (SetLike.coe_subset_coe.2 Subgroup.closure_le_normalClosure) o).trans (q1_ker O pw χ k1 fun y s g => k3 _ (q1_pow mc _ _ (by
    obtain ⟨z, z1, z2⟩ := cj (j g) y s
    rwa [show g * y * g⁻¹ = z from ji (by simp [z2])])))
  replace e2 : α y = z := e1 ▸ o.2.trans e2
  replace e3 : β y = z' := ji ((hβ y).trans e3.symm)
  obtain ⟨i, hi⟩ := fe.1 l.O
  obtain ⟨n, n0, -, yn⟩ := l.O.toSubgroup.exists_pow_mem_of_index_ne_zero (hi ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero) y
  obtain ⟨s, s1, s2⟩ := kq ⟨(g ⟨_, yn⟩)⁻¹ * (w * f ⟨_, yn⟩ * w⁻¹), by simp only [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hd, hw, inv_mul_cancel], rfl⟩
  have : s = (z' ^ n)⁻¹ * (⟨w, wO⟩ * z ^ n * ⟨w, wO⟩⁻¹) := Subtype.ext (s2.trans (by simp [f1, g1, e2, e3]))
  rw [this, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, map_inv, mul_inv_cancel_comm, map_pow, map_pow] at s1
  exact (nsmul_right_injective n0.ne' (congrArg Multiplicative.toAdd s1 : n • c z' = n • c z)).symm
end ProPGrothendieck.CurveTowers.W
