import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower
open scoped Classical
theorem q1_cen {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] (W : Subgroup P) (o : IsOpen (W : Set P)) :
    ∃ N : OpenNormalSubgroup P, ∀ d, (∀ y, y⁻¹ * (d * y * d⁻¹) ∈ N) → ∃ w ∈ W, ∀ y, d * y * d⁻¹ = w * y * w⁻¹ := by
  have : Nonempty (OpenNormalSubgroup P) := ⟨⟨⊤, inferInstanceAs (⊤ : Subgroup _).Normal⟩⟩
  obtain ⟨N, n⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed ((isOpen_iUnion fun z : Subgroup.center P => o.preimage (continuous_mul_const z.1)).isClosed_compl.isCompact)
    (fun N : OpenNormalSubgroup P => ⋂ y, {d | y⁻¹ * (d * y * d⁻¹) ∈ N}) (fun N => isClosed_iInter fun y => N.toOpenSubgroup.isClosed.preimage (f := fun d => y⁻¹ * (d * y * d⁻¹)) (by fun_prop))
    (Set.eq_empty_of_forall_notMem fun d m => m.1 (Set.mem_iUnion.2 ⟨⟨d⁻¹, inv_mem (Subgroup.mem_center_iff.2 fun y => by_contra fun n => by
      obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := y⁻¹ * (d * y * d⁻¹))) fun e =>
        n (eq_mul_inv_iff_mul_eq.1 (inv_mul_eq_one.1 (Set.mem_singleton_iff.1 e).symm))
      exact hN (Set.mem_iInter.1 (Set.mem_iInter.1 m.2 N) y) rfl)⟩, show d * d⁻¹ ∈ W by simp⟩))
    fun N N' => ⟨N ⊓ N', Set.iInter_mono fun _ _ m => m.1, Set.iInter_mono fun _ _ m => m.2⟩
  refine ⟨N, fun d m => ?_⟩
  obtain ⟨z, w⟩ := Set.mem_iUnion.1 (by_contra fun c => (n.le ⟨c, Set.mem_iInter.2 m⟩ :) : d ∈ ⋃ z : Subgroup.center P, (· * z.1) ⁻¹' W)
  refine ⟨d * z, w, fun y => ?_⟩
  rw [mul_assoc d z, ← Subgroup.mem_center_iff.1 z.2]
  group
theorem exists_openSubgroup_conj_inv_mul_mem {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {j : Q →* E} (jc : Continuous j) (ji : Function.Injective j)
    (n : j.range.Normal) (N : OpenSubgroup Q) : ∃ U : OpenSubgroup E, ∀ e ∈ U, ∃ k : MulAut Q, (∀ y, j (k y) = e * j y * e⁻¹) ∧ ∀ y, y⁻¹ * k y ∈ N := by
  choose k hk using fun e : E => show ∃ k : MulAut Q, ∀ y, j (k y) = e * j y * e⁻¹ from
    ⟨((j.ofInjective ji).trans (MulAut.conjNormal e)).trans (j.ofInjective ji).symm, fun y => congrArg Subtype.val ((j.ofInjective ji).apply_symm_apply _)⟩
  have kc : Continuous fun x : E × Q => k x.1 x.2 := (jc.isClosedEmbedding ji).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hk]; fun_prop)
  have o : ∀ y, y⁻¹ * k 1 y ∈ N := fun y => by rw [show k 1 y = y from ji (by simp [hk]), inv_mul_cancel]; exact N.one_mem
  let U : Subgroup E := { carrier := {e | ∀ y, y⁻¹ * k e y ∈ N}, one_mem' := o
                          mul_mem' := fun {e f} a b y => by
                            rw [show k (e * f) y = k e (k f y) from ji (by simp [hk, mul_assoc])]
                            simpa [mul_assoc] using mul_mem (b y) (a (k f y))
                          inv_mem' := fun {e} a => (k e).surjective.forall.2 fun y => by
                            rw [show k e⁻¹ (k e y) = y from ji (by simp [hk, mul_assoc])]
                            simpa using inv_mem (a y) }
  exact ⟨⟨U, U.isOpen_of_mem_nhds ((isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e y => y⁻¹ * k e y ∈ N) fun y _ =>
    (N.isOpen.preimage (continuous_snd.inv.mul kc)).mem_nhds (o y)).mono fun _ m y => m y trivial)⟩, fun e m => ⟨k e, hk e, m⟩⟩
theorem q1_ker {Q A : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group A] [TopologicalSpace A] [T1Space A] {S : Set Q} (O : OpenSubgroup Q) {n : ℕ} (m : ∀ y, y ^ n ∈ O)
    (c : O.toSubgroup →* A) (cc : Continuous c) (z : ∀ y ∈ S, ∀ g, c ⟨_, m (g * y * g⁻¹)⟩ = 1) : (Subgroup.normalClosure ((· ^ n) '' S)).topologicalClosure ≤ c.ker.map O.toSubgroup.subtype := by
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun x o => ?_) (O.isClosed.isClosedMap_subtype_val _ (isClosed_singleton.preimage cc))
  obtain ⟨_, ⟨y, s, rfl⟩, o⟩ := Group.mem_conjugatesOfSet_iff.1 o
  obtain ⟨g, rfl⟩ := isConj_iff.1 o
  exact ⟨_, z y s g, conj_pow⟩
theorem q1_pow {p : ℕ} {k Ω Q : Type} [Field k] [Field Ω] [Algebra k Ω] [Group Q] [TopologicalSpace Q] {M : IntermediateField k Ω} {C 𝓘} {h : ProPGrothendieck.Ge M →* Q} (m : IsHyperbolicCurveProGroup p {p} 𝓘 M C h) (n : ℕ) :
    ∀ y ∈ ⋃₀ 𝓘, y ^ n ∈ ⋃₀ 𝓘 := by
  rintro y ⟨H, a, b⟩
  refine ⟨H, a, ?_⟩
  rw [m.2.2.2.2.2] at a
  obtain ⟨V, -, rfl⟩ := a
  obtain ⟨s, b, rfl⟩ := b
  refine ⟨s ^ n, ?_, map_pow ..⟩
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x o
    have e : (s ^ n).1 x ∈ V := by simpa using add_mem ((V.valuation_le_one_iff _).1 (ih x o).le) o
    have := V.valuation.map_add_lt (b _ e) (ih x o)
    rw [sub_add_sub_cancel] at this
    rwa [pow_succ']
theorem q1_of (ka : FieldMapsAct) : Q1 := by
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
  obtain ⟨a, ⟨l, ⟨𝓜, m1, m2⟩, T, U₀, t⟩, ab⟩ := (fr.and_eventually (eventually_ge_atTop b)).exists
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
  have kq := m2.le.trans (q1_ker O pw χ k1 fun y s g => k3 _ (q1_pow mc _ _ (by
    obtain ⟨z, z1, z2⟩ := cj (j g) y (Set.sUnion_mono m1 s)
    rwa [show g * y * g⁻¹ = z from ji (by simp [z2])])))
  replace e2 : α y = z := e1 ▸ o.2.trans e2
  replace e3 : β y = z' := ji ((hβ y).trans e3.symm)
  obtain ⟨i, hi⟩ := fe.1 l.O
  obtain ⟨n, n0, -, yn⟩ := l.O.toSubgroup.exists_pow_mem_of_index_ne_zero (hi ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero) y
  obtain ⟨s, s1, s2⟩ := kq ⟨(g ⟨_, yn⟩)⁻¹ * (w * f ⟨_, yn⟩ * w⁻¹), by simp only [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hd, hw, inv_mul_cancel], rfl⟩
  have : s = (z' ^ n)⁻¹ * (⟨w, wO⟩ * z ^ n * ⟨w, wO⟩⁻¹) := Subtype.ext (s2.trans (by simp [f1, g1, e2, e3]))
  rw [this, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, map_inv, mul_inv_cancel_comm, map_pow, map_pow] at s1
  exact (nsmul_right_injective n0.ne' (congrArg Multiplicative.toAdd s1 : n • c z' = n • c z)).symm
end ProPGrothendieck.CurveTowers.A
