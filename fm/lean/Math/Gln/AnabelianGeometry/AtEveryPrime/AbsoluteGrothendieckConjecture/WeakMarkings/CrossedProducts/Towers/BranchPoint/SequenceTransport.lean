import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.SequenceTransport
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.FormPullback

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem a_eq_a_mul_inv_a_atEveryPrime (T : Pre0AtEveryPrime A) {d d0 : X.F} (hd : d ∈ T.D) (hd0 : d0 ∈ T.D) (z : T.KK) :
    T.a d z = T.a (d * d0⁻¹) (T.a d0 z) := by
  have h1 : d * d0⁻¹ ∈ T.D := T.D.mul_mem hd (T.D.inv_mem hd0)
  rw [extendedAction_eq_act_of_mem_geomGroup_atEveryPrime T hd, extendedAction_eq_act_of_mem_geomGroup_atEveryPrime T h1, extendedAction_eq_act_of_mem_geomGroup_atEveryPrime T hd0, ← RingAut.mul_apply, ← map_mul]
  congr 2
  exact Subtype.ext (by simp)

theorem eventually_mem_open_of_same_limit_place_atEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) (hO : ∀ d, T.GaussTowerMapsPlace d O O → d = 1) {CC : Type} [NormedField CC]
    (𝒰 : Ultrafilter ℕ) (io io' : ℕ → (T.KK →+* CC)) (hio : TendsToPlace 𝒰 (fun N a => io N a) O)
    (hio' : TendsToPlace 𝒰 (fun N a => io' N a) O) (d : ℕ → X.F)
    (hd : ∀ᶠ N in (𝒰 : Filter ℕ), d N ∈ T.D ∧ ∀ a, io' N a = io N (T.a (d N) a)) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) : ∀ᶠ N in (𝒰 : Filter ℕ), d N ∈ W := by
  obtain ⟨c, -, hc⟩ := isCompact_univ.ultrafilter_le_nhds' (𝒰.map d) Filter.univ_mem
  have hc' : Tendsto d 𝒰 (𝓝 c) := hc
  have hcD : c ∈ T.D := T.D_closed.mem_of_tendsto hc' (hd.mono fun N h => h.1)
  have hact : ∀ a, ∀ᶠ N in (𝒰 : Filter ℕ), T.a (d N) a = T.a c a := fun a => by
    obtain ⟨N', U', hN', -, hfix⟩ := T.cont (T.a c a)
    have h1 : Tendsto (fun N => d N * c⁻¹) 𝒰 (𝓝 (c * c⁻¹)) := hc'.mul_const _
    rw [mul_inv_cancel] at h1
    filter_upwards [hd, h1.eventually (hN'.mem_nhds N'.one_mem)] with N h2 h3
    have h4 : d N * c⁻¹ ∈ T.D := T.D.mul_mem h2.1 (T.D.inv_mem hcD)
    rw [a_eq_a_mul_inv_a_atEveryPrime T h2.1 hcD, extendedAction_eq_act_of_mem_geomGroup_atEveryPrime T h4]
    exact hfix _ h3 (by simp)
  have hmv : T.GaussTowerMapsPlace c O O := by
    refine ⟨hcD, fun a => ?_⟩
    let δ : T.E := ⟨CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl c, hcD⟩
    rw [extendedAction_eq_act_of_mem_geomGroup_atEveryPrime T hcD]
    refine KY.mem_iff_map_mem_of_valuation_inv_lt_one_iff O.1 O.1 (T.act δ : T.KK ≃+* T.KK).toRingHom a ?_
    change _ ↔ O.1.valuation (T.act δ a⁻¹) < 1
    rw [← extendedAction_eq_act_of_mem_geomGroup_atEveryPrime T hcD, hio', hio]
    refine tendsto_congr' ?_
    filter_upwards [hd, hact a⁻¹] with N h1 h2
    rw [h1.2, h2]
  have h1 := hO c hmv
  subst h1
  exact hc'.eventually (hW.mem_nhds W.one_mem)

end

end AbsoluteGrothendieck.WeakMarkings.U.W82.Ls

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_ne_automorphisms_agree_on_generators_atEveryPrime (T : PreAtEveryPrime A) {V : Subgroup X.F} {n : ℕ} (G : GaussField₂ p n)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (hc : TowerFormsPoints.OrbitCountBound (Qb p) (T.M V)) (g : Fin n → T.M V) (hne : g ≠ 0)
    (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (hB : GensAtEveryPrime T.toPre0AtEveryPrime V B U)
    (hgB : ∀ l, (g l : T.KK) ∈ B) :
    ∃ d : ℕ, ∀ (N : Fin n → ℕ) (io : T.KK →+* G.CC), IsEmbeddingOverPadicClosure₃AtEveryPrime T.toPre0AtEveryPrime G io →
      ∑ l, G.θ l * io (algebraMap (Qb p) T.KK (latticeScalingPower p N l) * g l) = 0 →
      ∀ (σ : Fin (d + 1) → RingAut G.CC) (u : Fin (d + 1) → padicInertiaSubgroup p), (∀ i, u i ∈ U ∧ G.IsIsometricAutomorphismOver (σ i) (u i)) →
        ∃ i j, i ≠ j ∧ ∀ b ∈ B, σ i (io b) = σ j (io b) := by
  classical
  letI := gaussFieldAlgebraOverPadicAlgCl G
  obtain ⟨m, f, hf, hsp⟩ : ∃ (m : ℕ) (f : Fin m → T.M V), LinearIndependent (Qb p) f ∧
      Submodule.span (Qb p) (Set.range f) = Submodule.span (Qb p) (Set.range g) := by
    haveI : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range g)) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range g)
    let b := Module.finBasis (Qb p) (Submodule.span (Qb p) (Set.range g))
    refine ⟨_, (Submodule.subtype _) ∘ b, b.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · refine (hne (funext fun l => ?_)).elim
      have : g l ∈ Submodule.span (Qb p) (Set.range f) := hsp ▸ Submodule.subset_span ⟨l, rfl⟩
      simpa using this
    · exact h
  refine ⟨(FunctionFieldAdelesRiemannRoch.sysDeg (Qb p) f).toNat, fun N io hio h0 σ u hσ => ?_⟩
  obtain ⟨hfin, hcard, -⟩ := hc G.CC n m (fun l => latticeScalingPower p N l • g l) G.θ f (algebraicIndependent_theta_over_algClosure G) hf hm (by
    rw [hsp]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨l, rfl⟩
      have : g l = (latticeScalingPower p N l : Qb p)⁻¹ • latticeScalingPower p N l • g l := by rw [smul_smul, inv_mul_cancel₀ (latticeScalingPower_ne_zero N l), one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · rintro _ ⟨l, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
  choose e he1 he2 he3 using fun i => hB.2.2.2 (u i) (hσ i).1
  have hinv : ∀ i, ∀ b ∈ B, T.act (e i)⁻¹ b = b := fun i b hb => by
    conv_lhs => rw [← he3 i b hb]
    rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hK : ∀ i s, σ i (io (T.act (e i)⁻¹ (algebraMap (Qb p) T.KK s))) = G.io (algebraMap (Qb p) ℂ_[p] s) := fun i s => by
    rw [T.semi, hio, (hσ i).2.2.1]
    congr 1
    refine (padicAbsGalois_smul_coe _ _).trans ?_
    have : ((((e i)⁻¹ : T.E) : CrossedProductGroupAtEveryPrime A).right : padicAbsGaloisGroup p) = (u i : padicAbsGaloisGroup p)⁻¹ := by rw [← he2]; simp
    rw [this]
    exact congrArg (algebraMap (Qb p) ℂ_[p]) ((u i : padicAbsGaloisGroup p).apply_symm_apply s)
  let φ : Fin ((FunctionFieldAdelesRiemannRoch.sysDeg (Qb p) f).toNat + 1) → (T.M V →ₐ[Qb p] G.CC) := fun i =>
    { ((σ i).toRingHom.comp (io.comp (T.act (e i)⁻¹ : T.KK ≃+* T.KK).toRingHom)).comp (algebraMap (T.M V) T.KK) with
      commutes' := hK i }
  have hφ : ∀ i a, φ i a = σ i (io (T.act (e i)⁻¹ a)) := fun i a => rfl
  have hmem : ∀ i, φ i ∈ HyperplanePointSet (Qb p) (fun l => latticeScalingPower p N l • g l) G.θ := fun i => by
    change ∑ l, G.θ l * φ i (latticeScalingPower p N l • g l) = 0
    rw [← map_zero (σ i), ← h0, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, hφ, hinv i _ (hgB l), map_mul, map_mul, map_mul, (hσ i).2.2.2, hio,
      (hσ i).2.2.1]
    congr 2
    exact congrArg G.io (smul_algebraMap_latticeScalingPower (u i : padicAbsGaloisGroup p) N l).symm
  obtain ⟨i, j, hij, h⟩ : ∃ i j, i ≠ j ∧ φ i = φ j := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective φ := fun i j h => by_contra fun h' => hcon i j h' h
    have := Set.ncard_le_ncard (s := Set.range φ) (by rintro _ ⟨i, rfl⟩; exact hmem i) hfin
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  refine ⟨i, j, hij, fun b hb => ?_⟩
  have := congrArg (fun ψ => ψ ⟨b, hB.2.1 b hb⟩) h
  simp only [hφ] at this
  rwa [hinv i b hb, hinv j b hb] at this

theorem relIndex_zero_sequence_stabiliser_ne_zero_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {g : Fin (M.d + 1) → T.KK} {B : Finset T.KK}
    {U : Subgroup (padicInertiaSubgroup p)} (hD : DatAtEveryPrime T.toPre0AtEveryPrime z g B U) (𝒰 : Ultrafilter ℕ) (e : ℕ → Fin (M.d + 1) → ℕ)
    (io : ℕ → (T.KK →+* z.G.CC)) (hio : ∀ᶠ N in (𝒰 : Filter ℕ), IsEmbeddingOverPadicClosure₃AtEveryPrime T.toPre0AtEveryPrime z.G (io N) ∧
      ∑ j, z.G.θ j * io N ((p : T.KK) ^ e N j * g j) = 0) :
    (eventualStabilizer z.G 𝒰 (fun N => io N) B).relIndex (automorphismPairs z.G U) ≠ 0 := by
  obtain ⟨-, -, hne, hB, -, hgB⟩ := hD
  haveI := (h.h.gal X A T.toPre0AtEveryPrime M.V M.ex.1).1
  obtain ⟨d, hd⟩ := exists_ne_automorphisms_agree_on_generators_atEveryPrime T z.G (h.ff (T.M M.V)).2.1 (fun j => ⟨g j, hB.2.1 _ (hgB j)⟩)
    (fun h0 => hne (funext fun j => congrArg Subtype.val (congrFun h0 j))) B U hB hgB
  refine relIndex_ne_zero_of_pigeonhole _ _ d fun γ hγ => ?_
  have h1 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ ij ∈ (Set.univ : Set (Fin (d + 1) × Fin (d + 1))),
      ij.1 ≠ ij.2 ∧ ∀ b ∈ B, (γ ij.1).1 (io N b) = (γ ij.2).1 (io N b) := hio.mono fun N a => by
    obtain ⟨i, j, h⟩ := hd (e N) (io N) a.1 (by simpa only [latticeScalingPower, map_pow, map_natCast] using a.2)
      (fun i => (γ i).1) (fun i => (γ i).2) hγ
    exact ⟨(i, j), trivial, h⟩
  obtain ⟨⟨i, j⟩, -, hij⟩ := (Ultrafilter.eventually_exists_mem_iff Set.finite_univ).mp h1
  refine ⟨i, j, hij.exists.choose_spec.1, hij.mono fun N a b hb => ?_⟩
  change (γ j).1.symm ((γ i).1 _) = _
  rw [RingEquiv.symm_apply_eq]
  exact a.2 b hb

end

end AbsoluteGrothendieck.WeakMarkings.U.W82.Ls

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_fix_limit_class_cocycle_eq_atEveryPrime (T : PreAtEveryPrime A) {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {zn : ℕ → PtAtEveryPrime M} {e : ℕ → Fin (M.d + 1) → ℕ}
    {J : Finset (Fin (M.d + 1))} {𝒰 : Ultrafilter ℕ} {g : ℕ → Fin (M.d + 1) → T.KK} {B : Finset T.KK}
    {U : Subgroup (padicInertiaSubgroup p)} {io : ℕ → (T.KK →+* z.G.CC)} {x : ℕ → z.G.CC} {q : ℕ → z.G.De → X.F} {κ : z.G.CC}
    {O : Place (Qb p) T.KK} (hU : z.Grp U) (hs : SclAtEveryPrime z zn e) (hJ : Shr 𝒰 (J : Set (Fin (M.d + 1))) e)
    (hO : TendsToPlace 𝒰 (fun N => io N) O) (hx : Tendsto x 𝒰 (𝓝 κ))
    (hz : ∀ᶠ N in (𝒰 : Filter ℕ), IsZeroWithClassAtEveryPrime T.toPre0AtEveryPrime (onAtEveryPrime z (zn N)) (g N) B U (io N) (x N) (q N))
    (γ : RingAut z.G.CC × padicInertiaSubgroup p) (h1 : γ ∈ eventualStabilizer z.G 𝒰 (fun N => io N) B) (h2 : γ ∈ automorphismPairs z.G U) :
    ∃ f : T.E, (f : CrossedProductGroupAtEveryPrime A).left ∈ M.V ∧ glAtEveryPrime (f : CrossedProductGroupAtEveryPrime A) = (γ.2 : padicAbsGaloisGroup p) ∧ FixAtEveryPrime T.toPre0AtEveryPrime O f ∧
      z.G.io (chi p (γ.2 : padicAbsGaloisGroup p)) * γ.1 κ - κ =
        - ∑ j ∈ J, z.G.θ j * z.G.io (form (z.c j) (M.ab (f : CrossedProductGroupAtEveryPrime A).left)) := by
  let w1 : A.G1 := ⟨γ.2, (A.mem γ.2).mp (hU.2.1 h2.1)⟩
  have h3 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ f : T.E, ((f : CrossedProductGroupAtEveryPrime A).left ∈ M.V ∧ (f : CrossedProductGroupAtEveryPrime A).right = w1 ∧
      ∀ a, γ.1 (io N a) = io N (T.act f a)) ∧
      z.G.io (chi p (γ.2 : padicAbsGaloisGroup p)) * γ.1 (x N) - x N = - (onAtEveryPrime z (zn N)).β (M.ab (f : CrossedProductGroupAtEveryPrime A).left) := by
    filter_upwards [hz, h1] with N a b
    obtain ⟨f, e1, e2, e3, e4⟩ := a.2.2.2.2.2 γ.1 γ.2 h2.1 h2.2 b
    exact ⟨f, ⟨e1, Subtype.ext e2, e3⟩, e4⟩
  obtain ⟨f, hf⟩ := h3.choice
  obtain ⟨f0, a1, a2, a3, a4⟩ := exists_limit_element_fixing_place_atEveryPrime T.toPre0AtEveryPrime M.ex.1 O 𝒰 io hO γ.1 h2.2.1 w1 f (hf.mono fun N h => h.1)
  refine ⟨f0, a1, congrArg Subtype.val a2, a4, ?_⟩
  have hσc : Continuous γ.1 := (AddMonoidHomClass.isometry_of_norm γ.1 h2.2.1).continuous
  have b1 : Tendsto (fun N => z.G.io (chi p (γ.2 : padicAbsGaloisGroup p)) * γ.1 (x N) - x N) 𝒰
      (𝓝 (z.G.io (chi p (γ.2 : padicAbsGaloisGroup p)) * γ.1 κ - κ)) :=
    (tendsto_const_nhds.mul ((hσc.tendsto _).comp hx)).sub hx
  have b2 := (beta_lim_atEveryPrime hs hJ (((ab_mul_and_continuousOn_atEveryPrime M).2.continuousAt (M.ex.1.mem_nhds a1)).tendsto.comp a3)).neg
  exact tendsto_nhds_unique (b1.congr' (hf.mono fun N h => h.2)) b2

theorem limitClassHasPlaceCocycle_of_in_atEveryPrime (h : InAtEveryPrime p) : LimitClassHasPlaceCocycleAtEveryPrime p := by
  classical
  intro X A T M z zn e J 𝒰 g B U io x q κ O a hD hs hJ hO hx hz
  have hU : z.Grp U := hD.2.2.2.2.1
  have hS := relIndex_zero_sequence_stabiliser_ne_zero_atEveryPrime h T hD 𝒰 e io (hz.mono fun N b => ⟨b.2.2.1.1, b.1⟩)
  refine ⟨fun hκ => ⟨_, finiteIndex_map_snd z.G h.emb hU.1 _ hS, ?_⟩, fun H hH hc => ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨f, a1, a2, a3, a4⟩ := exists_fix_limit_class_cocycle_eq_atEveryPrime T hU hs hJ hO hx hz γ hγ.1 hγ.2
    refine ⟨f, a1, a2, a3, fun j hj => ?_⟩
    rw [hκ, twisted_sub_sum_theta_eq_neg_sum z.G hγ.2.2, neg_inj, ← sub_eq_zero, ← Finset.sum_sub_distrib] at a4
    have b := eq_zero_of_sum_theta_mul_eq_zero₂ z.G (a := fun j => if j ∈ J then (a j - chi p (γ.2 : padicAbsGaloisGroup p) * (γ.2 : padicAbsGaloisGroup p) • a j) -
      form (z.c j) (M.ab (f : CrossedProductGroupAtEveryPrime A).left) else 0) (by
        rw [← a4]
        simp only [apply_ite z.G.io, map_zero, mul_ite, mul_zero]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact Finset.sum_congr rfl fun j _ => by rw [map_sub, mul_sub]) j
    rw [if_pos hj] at b
    exact (sub_eq_zero.mp b).symm
  · refine sub_eq_zero.mp (eq_zero_of_twisted_fixed_finite_index_atEveryPrime z.G h.tw (two_le_prime_atEveryPrime X) hU.1 _
      (Subgroup.relIndex_inf_ne_zero hS (relIndex_comap_snd_ne_zero z.G hH)) _ fun γ h1 h2 => ?_)
    obtain ⟨f, a1, a2, a3, a4⟩ := exists_fix_limit_class_cocycle_eq_atEveryPrime T hU hs hJ hO hx hz γ h1.1 h2
    have b := twisted_sub_sum_theta_eq_neg_sum z.G h2.2 J a
    rw [Finset.sum_congr rfl fun j hj => by rw [hc γ.2 h1.2 f a1 a2 a3 j hj]] at a4
    rw [map_sub]
    linear_combination a4 - b

end

end AbsoluteGrothendieck.WeakMarkings.U.W82.Ls

end
