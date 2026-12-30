import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingInduced
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Determinant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Part13

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open ProPGrothendieck.CurveTowers.L (IsOnePartOverDisc AutomorphismPlaceCondition apply_mem_iff_of_pow_eq_one componentAddHom_equivariant componentAddHom_apply_eq_zero_of_fixed)

namespace Components
variable {p : ℕ} [Fact p.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap p Ω κ} {M : GaussModel b F} {a : κ} {ε : ℤˣ} {k₀ k : FinitePadicSubfield p} {τ : Au p → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis p Ω F}
  {Λ : ProPGrothendieck.AbsoluteGenusZero.N.Lw b a ε k} (c : ProPGrothendieck.AbsoluteGenusZero.N.Lc τ T Λ M)

def maps (i : Fin M.n) : Submodule ℤ (c.U →ₗ[ℚ_[p]] Λ.E.toSv.Z) := AddSubgroup.toIntSubmodule
  { carrier := {j | ∃ u J, IsInducedByPoint c.X Λ.E i u J ∧ j = J ∘ₗ c.ι}
    zero_mem' := ⟨0, 0, Uc_zero_zero hG3 hY0 hU0 hE2 c.X Λ.E i, (LinearMap.zero_comp _).symm⟩
    add_mem' := by
      rintro _ _ ⟨u, J, hJ, rfl⟩ ⟨u', J', hJ', rfl⟩
      exact ⟨_, _, Uc_add₂ hG3 hY0 hU0 hE2 c.X Λ.E i hJ hJ', (LinearMap.add_comp _ _ _).symm⟩
    neg_mem' := by
      rintro _ ⟨u, J, hJ, rfl⟩
      exact ⟨_, _, Uc_neg hG3 hY0 hU0 hE2 c.X Λ.E i hJ, (LinearMap.neg_comp _ _).symm⟩ }

theorem comp_mem_maps {i : Fin M.n} {u : PtL a (M.Fb i)} {J : CoverHom Λ.E c.S} (hJ : IsInducedByPoint c.X Λ.E i u J) :
    J ∘ₗ c.ι ∈ maps c i := ⟨u, J, hJ, rfl⟩

theorem constant_of_sum_eq_zero {u : ∀ i, PtL a (M.Fb i)} {J : Fin M.n → CoverHom Λ.E c.S}
    (hJ : ∀ i, IsInducedByPoint c.X Λ.E i (u i) (J i)) (h : ∑ i, J i ∘ₗ c.ι = 0) (i : Fin M.n) :
    u i ∈ Set.range (ct a) :=
  not_not.1 <| nz_holds p Ω κ F b a ε k τ T Λ.E.ok.1 Λ.E.ok.2.1 c.X.pl.1.1 k Λ M c u J hJ
    (LinearMap.ext fun v => by
      simpa only [LinearMap.sum_apply, LinearMap.comp_apply] using LinearMap.congr_fun h v) i

set_option maxHeartbeats 800000 in
theorem iSupIndep_maps : iSupIndep (maps c) := by
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s j hj sum i hi => ?_
  have mem (i : Fin M.n) : (if i ∈ s then j i else 0) ∈ maps c i := by
    split_ifs with h
    exacts [hj i h, Submodule.zero_mem _]
  choose u J hJ eq using mem
  obtain ⟨P, hP⟩ := constant_of_sum_eq_zero c hJ
    (by simpa only [← eq, Finset.sum_ite_mem_eq] using sum) i
  have zero : J i = 0 := Uc_unique hG3 hY0 hU0 c.X Λ.E i (hJ i)
    (hP ▸ Uc_ct_zero hG3 hY0 hU0 hE2 c.X Λ.E i P)
  simpa only [hi, if_true, zero, LinearMap.zero_comp] using eq i

theorem exists_permutation {d : ConstantPreservingAut₃ Ω F} (hd : OnK d 1) (ht : d.σ M.t = M.t) {D : End ℚ_[p] c.U}
    (hD : ∀ v, (D v).1 = ms T d v) :
    ∃ σ : Fin M.n → Fin M.n, (∀ i z, z ∈ M.V (σ i) ↔ d.σ z ∈ M.V i) ∧
      ∀ i, ∀ j ∈ maps c i, j ∘ₗ D ∈ maps c (σ i) := by
  have keeps : PreservesIntegralConstants b M.t d.σ := preservesIntegralConstants_of_OnK_of_Iso (σ := 1) hd (fun _ => rfl) (fun _ => rfl) ht
  have residue (x y : b.O) (h : d.σ (algebraMap Ω F x.1) = algebraMap Ω F y.1) : b.r x = b.r y :=
    congrArg b.r (Subtype.ext ((algebraMap Ω F).injective ((hd x.1).symm.trans h)))
  have transport := isInducedByPoint_transport_comp_comm hU5 hG3 hY0 hU0 hE2 Λ.E Λ.Y c.X d 1 1 1 hd
    (fun _ => rfl) (Wm_one_zero k) ht (Lf_one₂ hN1 Λ.E) keeps residue
  obtain ⟨d', onPoints, onMaps⟩ := transport
  have extension (v : c.U) : d' (c.ι v) = c.ι (D v) := by
    have moved := onPoints _ _ (c.ok.2.1 v)
    simp only [comp_def, PadicSections.G.EquivariantMatrixRingMap.spec T, map_smul, ← hD] at moved
    exact Subtype.ext (funext fun n => Subtype.ext ((moved n).snd.trans (c.ok.2.1 (D v) n).snd.symm))
  refine ⟨SourceComponent M d.σ keeps, fun i z => ?_, ?_⟩
  · rw [sourceComponent_spec M d.σ keeps i, RingEquiv.symm_apply_apply]
  rintro i _ ⟨u, J, hJ, rfl⟩
  have moved := existsUnique_Uc hG3 hY0 hU0 c.X Λ.E _ (ComponentPointTransport M a d keeps residue ⟨i, u⟩).2
  obtain ⟨J', hJ', -⟩ := moved
  refine ⟨_, J', hJ', LinearMap.ext fun v => ?_⟩
  simpa only [LinearMap.comp_apply, Units.val_one, End.one_apply, extension] using
    (LinearMap.congr_fun (onMaps ⟨i, u⟩ J J' hJ hJ') (c.ι v)).symm

theorem comp_ne_zero {i : Fin M.n} {u : PtL a (M.Fb i)} {J : CoverHom Λ.E c.S} (hJ : IsInducedByPoint c.X Λ.E i u J)
    (hu : IsNonconstantPoint a u) : J ∘ₗ c.ι ≠ 0 := fun zero => hu <| by
  have each (m : Fin M.n) : ∃ J', IsInducedByPoint c.X Λ.E m (Pi.single (M := fun i => PtL a (M.Fb i)) i u m) J' ∧
      J' ∘ₗ c.ι = 0 := by
    obtain rfl | ne := eq_or_ne m i
    · exact ⟨J, by rwa [Pi.single_eq_same], zero⟩
    · rw [Pi.single_eq_of_ne ne]
      exact ⟨0, Uc_zero_zero hG3 hY0 hU0 hE2 c.X Λ.E m, LinearMap.zero_comp _⟩
  choose J' hJ' zero' using each
  simpa only [Pi.single_eq_same] using
    constant_of_sum_eq_zero c hJ' (Finset.sum_eq_zero fun m _ => zero' m) i

set_option maxHeartbeats 800000 in
theorem exists_map_of_tail {C : Cy p (Au p) Λ.E.toSv.Z} (hC : Λ.IsCompatibleCyclotomicDatum k₀ C) {z : ConstantPreservingAut₃ Ω F} {x w : F}
    {i : Fin M.n} (hz : IsCommutingOrderPrimeAut τ M.t k z) (tail : IsOnePartOverDisc b z x w (M.V i)) :
    ∃ j ∈ c.lat, j ∈ maps c i ∧ j ≠ 0 ∧ (∀ v : c.U, ms T z v = v → j v = 0) ∧
      ∀ σ ∈ C.I, ∀ s, AutLiesOver b s σ → s.σ M.t = M.t → AutomorphismPlaceCondition s (M.V i) →
        ∀ v v' : c.U, v'.1 = ms T s v → j v' = C.t σ (j v) := by
  have hx : x ∈ M.V i :=
    (ValuationSubring.valuation_le_one_iff _ _).1 (by simpa using (tail.1.2 0 (zero_mem _)).le)
  have reduction := reduction_transcendental_artinSchreier M i tail.1 tail.2.1 tail.2.2.1
  have artinSchreier := exists_artinSchreier_model_field M Λ.E.ok.1 i reduction.1 reduction.2
  obtain ⟨L, _, _, x₀, w₀, e, model, he⟩ := artinSchreier
  have toElliptic := as_holds p κ L a ε x₀ w₀ Λ.E.ok.2.1 ((hM0 p Ω F).2 κ b).2.1 model
  obtain ⟨s₀, u, sx, sw, nonconstant, trace⟩ := toElliptic
  have generated := model.2.2.2.2.2.1
  have pulledBack : IsNonconstantPoint a (modelPointOnPart M a x w x₀ w₀ u i) := by
    rw [modelPointOnPart, dif_pos ⟨e, he⟩]
    exact pointMap_nonconstant a _ nonconstant
  have hJ := modelPointPartHom_spec x w x₀ w₀ c.X Λ.E u i
  have invariants := componentAddHom_apply_eq_zero_of_fixed c generated ⟨e, he⟩ z hz tail s₀ sx sw u trace
  have equivariant := componentAddHom_equivariant c C hC generated ⟨e, he⟩ hx tail.2.1 u
  rw [ProPGrothendieck.CurveTowers.L.componentAddHom_apply] at invariants equivariant
  refine ⟨_, comp_inclusion_mem_lattice c (AddSubgroup.subset_closure ⟨i, _, hJ⟩), comp_mem_maps c hJ,
    comp_ne_zero c hJ pulledBack, ?_, ?_⟩ <;> simp only [LinearMap.comp_apply]
  exacts [invariants, equivariant]

theorem exists_pow (T : PicardTorsionBasis p Ω F) (d : ConstantPreservingAut₃ Ω F) (n : ℕ) :
    ∃ z : ConstantPreservingAut₃ Ω F, z.σ = d.σ ^ n ∧ ms T z = ms T d ^ n := by
  have keeps {s s' : RingAut F} (h : KeepsK (K := Ω) s) (h' : KeepsK (K := Ω) s') :
      KeepsK (K := Ω) (s * s') := fun x =>
    (h' x).elim fun y hy => (h y).imp fun _ => (congrArg s hy).trans
  induction n with
  | zero => exact ⟨⟨1, fun x => ⟨x, rfl⟩, fun x => ⟨x, rfl⟩⟩, rfl, lq_one T rfl⟩
  | succ n ih =>
    obtain ⟨z, hz, eq⟩ := ih
    rw [pow_succ, pow_succ, ← hz, ← eq]
    exact ⟨⟨z.σ * d.σ, keeps z.keep d.keep, keeps d.keep_symm z.keep_symm⟩, rfl, lq_mul T rfl⟩

theorem minimalPeriod_eq {d : RingAut F} {N : ℕ} {x w : F} {i : Fin M.n}
    (tail : IsTail b d N x w (M.V i)) (hd : (d ^ (N / p)) ^ p = 1) {σ : Fin M.n → Fin M.n}
    (hσ : ∀ i z, z ∈ M.V (σ i) ↔ d z ∈ M.V i) : minimalPeriod σ i = N / p := by
  have iterate (n : ℕ) (z : F) : z ∈ M.V (σ^[n] i) ↔ (d ^ n) z ∈ M.V i := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', hσ, ih, pow_succ, RingAut.mul_apply]
  refine dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd (M.ff.2.2.1 ?_)) (tail.stabiliser _ fun z => ?_)
  · ext z
    rw [iterate, apply_mem_iff_of_pow_eq_one _ _ (Fact.out : p.Prime).ne_zero hd tail.keeps]
  · rw [← iterate, iterate_minimalPeriod]
    exact id

theorem hasTailMap {C : Cy p (Au p) Λ.E.toSv.Z} (hC : Λ.IsCompatibleCyclotomicDatum k₀ C) (lattice : IsStableMapLattice b C τ c.lat M.t)
    {d z : ConstantPreservingAut₃ Ω F} {N : ℕ} {x w : F} {i : Fin M.n} (hz : IsCommutingOrderPrimeAut τ M.t k z) (hd : OnK d 1)
    (ht : d.σ M.t = M.t) (power : z.σ = d.σ ^ (N / p)) (tail : IsTail b d.σ N x w (M.V i)) :
    HasTailMap b C c.lat M.t d N (M.V i) := by
  obtain ⟨j, mem, component, nonzero, invariants, equivariant⟩ := exists_map_of_tail c hC hz
    ⟨tail.gauss, tail.mem, tail.equation,
      power ▸ pow_mem (show d.σ ∈ MulAction.stabilizer (RingAut F) x from tail.fixes) _,
      power ▸ tail.shifts, power ▸ tail.keeps⟩
  obtain ⟨D, hD, -⟩ := lattice.2.2.2 1 C.I.one_mem d ⟨1, hd, fun _ => rfl⟩ ht
  obtain ⟨σ, onComponents, onMaps⟩ := exists_permutation c hd ht hD
  have hpow (n : ℕ) (v : c.U) : ((D ^ n) v).1 = (ms T d ^ n) v := by
    simpa using map_aeval (B := ms T d) c.U.subtype hD (Polynomial.X ^ n) v
  have order : (D ^ (N / p)) ^ p = 1 := LinearMap.ext fun v => Subtype.ext <| by
    obtain ⟨s, hs, eq⟩ := exists_pow T d (N / p * p)
    rw [← pow_mul, hpow, ← eq, lq_one T (by rw [hs, pow_mul, ← power, hz.2.1])]
    rfl
  obtain ⟨s, hs, eq⟩ := exists_pow T d (N / p)
  rw [lq_ext (hs.trans power.symm)] at eq
  refine ⟨j, mem, fun m dvd faithful => ?_, equivariant⟩
  obtain ⟨v, hv, hj⟩ := exists_mem_cyclotomicPart_apply_ne_zero (iSupIndep_maps c) onMaps
    (minimalPeriod_eq tail (power ▸ hz.2.1) onComponents) order component nonzero
    (fun v hv => invariants v (by rw [eq, ← hpow, hv])) (by rwa [Nat.div_mul_cancel tail.dvd]) faithful
  exact ⟨v, map_mem_cyclotomicPart c.U.subtype hD hv, hj⟩

end Components

theorem latticesExist : LatticesExist := by
  intro p _ Ω κ F _ _ _ _ b a ε k₁ τ T odd ss hτ F' _ _ τ' T' k₀ t x w d z N P t' n A hτ' ht ht' hz
    hd hdt _ power tail hA
  obtain ⟨M, hM, components, good, -⟩ := q0_holds p Ω κ F b a ε k₁ τ T odd ss hτ t x 0 Fin.elim0 ht
    (ProPGrothendieck.CurveTowers.L.transcendental_of_Gs tail.gauss) (·.elim0) k₀
  obtain ⟨M', hM', -, good', k₂, correspondences⟩ :=
    q0_holds p Ω κ F' b a ε k₁ τ' T' odd ss hτ' t' t' n A ht' ht' hA k₀
  obtain ⟨i, rfl⟩ := components P tail.gauss
  obtain ⟨levels, charts⟩ := q1_holds p Ω κ F b a ε k₁ τ T odd ss hτ
  obtain ⟨k₃, chart⟩ := charts M good
  obtain ⟨k₄, chart'⟩ := (q1_holds p Ω κ F' b a ε k₁ τ' T' odd ss hτ').2 M' good'
  obtain ⟨k₅, -, large⟩ := exists_common_extension_field k₀ ![k₁, k₂, k₃, k₄]
  obtain ⟨k, normal, le, ⟨Λ⟩⟩ := levels k₀ k₅
  obtain ⟨c⟩ := chart k ((large 2).trans le) Λ
  obtain ⟨c'⟩ := chart' k ((large 3).trans le) Λ
  obtain ⟨C, hC⟩ := q2_holds p Ω κ F b a ε k₁ τ T odd ss hτ k₀ k Λ normal
  have hk : k₁.1 ≤ k.1 := (large 0).trans le
  have fixes {s : ConstantPreservingAut₃ Ω F} (hs : OnK s 1) : s.σ t = t → s.σ M.t = M.t :=
    aut_apply_eq_of_mem_closure_of_autLiesOver (σ := 1) hM ⟨1, hs, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩
  have deck : IsCommutingOrderPrimeAut τ M.t k z :=
    ⟨hz.1, hz.2.1, fixes hz.1 hz.2.2.1, fun σ hσ => hz.2.2.2 σ ⟨hσ.1, fun y hy => hσ.2 y (hk hy)⟩⟩
  have inertia {σ : Au p} (hσ : σ ∈ C.I) : IsIsometryFixingField k₀ σ := ((hC.2.2 σ).2.1.1 hσ).1
  have hL := q3_holds p Ω κ F b a ε k₁ τ T odd ss hτ k₀ k Λ C M c hC
  have hL' := q3_holds p Ω κ F' b a ε k₁ τ' T' odd ss hτ' k₀ k Λ C M' c' hC
  obtain ⟨j, mem, nonzero, equivariant⟩ :=
    Components.hasTailMap c hC hL deck hd (fixes hd hdt) power tail
  exact ⟨k, _, _, _, C, c.U, c.lat, c'.U, c'.lat, hk, fun σ => ⟨(hC.2.2 σ).1, (hC.2.2 σ).2.1⟩,
    ⟨hL.1, hL.2.1, hL.2.2.1, fun σ hσ s hs h => hL.2.2.2 σ hσ s hs (aut_apply_eq_of_mem_closure_of_autLiesOver hM hs (inertia hσ) h)⟩,
    ⟨j, mem, nonzero, fun σ hσ s hs h => equivariant σ hσ s hs (aut_apply_eq_of_mem_closure_of_autLiesOver hM hs (inertia hσ) h)⟩,
    ⟨hL'.1, hL'.2.1, hL'.2.2.1,
      fun σ hσ s hs h => hL'.2.2.2 σ hσ s hs (aut_apply_eq_of_mem_closure_of_autLiesOver hM' hs (inertia hσ) h)⟩,
    (q4_holds p Ω κ F' b a ε k₁ τ' T' odd ss hτ' k₀ k Λ C M' c' hC).1,
    correspondences k ((large 1).trans le) Λ c',
    q6_of q1_holds q2_holds q4_holds p Ω κ F b a ε k₁ τ T odd ss hτ F' τ' T' k Λ M M' c c' z deck⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
