import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.OpenImageGenusOne
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.OpenImageHigherGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.ActionOnCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part01.Main

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.SurfaceActionWeightCriterion Polynomial
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Classical
theorem Ob_pass_to_base_covering {p : ℕ} [Fact p.Prime] {X : SenTheoryCharts.ClosedCurveField p} {t : X.Ω} (hp : p ≠ 2) {g : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] {a b : Fin g → Q} {T : BranchedGaloisCover X.Ω Q} {P B} (pp : ProP p Q) (mk : CuspedSurfaceGroupWeights.MarkSys p a b ![(rel a b)⁻¹]) (pz : IsRamifiedOnlyAtPuncture T g (rel a b)⁻¹ P)
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {κ : E →* MulAut Q} {π : E →* X.Au} (cK : Continuous fun z : E × Q => κ z.1 z.2)
    (op : ∀ z, IsOpen {e | π e z = z}) (rg : π.range = X.PointwiseFixingSubgroup {t}) (he : ∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) B) (ob : HasOpenSymplecticImage₂ p a b ![1] ((κ ·) '' {e | X.res (π e) = 1})) (S : Finset X.Ω) :
    HasOpenSymplecticImage₂ p a b ![1] {k | ∃ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃ ∪ S), ∃ τ κ, T.LiesOverWithActionFixing s τ κ B ∧ k = κ} := by
  obtain ⟨-, v, cv, v1, -⟩ := MarkedGraphOfGroups.exists_padicPower pp (rel a b)⁻¹ 0
  have hb : ClosedSurfaceCharacters p ![(rel a b)⁻¹] = ClosedSurfaceCharacters p ![(1 : Q)] := Set.ext fun l => and_congr_right' (by simp [rel, map_list_prod, Function.comp_def])
  obtain ⟨Y, i, i', ρ, τ, o, hd, h2⟩ := doubleExists_holds p Q g 0 a b _ hp pp mk
  let M : MarkedGroupWithDouble p :=
    { Q := Q, g := g, n := 0, a := a, b := b, x := _, u := fun _ => v, Y := Y, i := i, i' := i', r := ρ, t := τ, o := o, pro := pp, mk' := mk
      lop := fun c => ⟨cv, by simp [v1]⟩, dbl := hd, one := h2 }
  have by' : ∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (cyclotomicCharacter X.Ω p (π e).toRingEquiv) τ := fun e => by
    obtain ⟨τ, o⟩ := he e
    obtain ⟨q, hq⟩ := loopCyclotomicPower_holds _ Q T p g P v (π e).toRingEquiv τ _ cv (v1 ▸ pz) ⟨o.1, o.2.1, by simp⟩
    exact ⟨fun _ => q, cK.comp (.prodMk_right e), fun c => ((M.lop c).2 ▸ hq :)⟩
  let G := (X.res.comp π).ker
  let U := (X.PointwiseFixingSubgroup S).comap π
  have cG : IsClosed (G : Set E) := by
    convert isClosed_biInter fun z (_ : z ∈ X.ConstantField₃) => ((MulAction.stabilizer X.Au z).comap π).isClosed_of_isOpen (op z)
    ext; simp [G, res_eq_one_iff_fixes_Cs, mem_Fx_iff_forall_apply_eq]
  have oU : IsOpen (U : Set E) := by
    convert isOpen_biInter_finset fun z (_ : z ∈ S) => op z
    ext; simp [U, mem_Fx_iff_forall_apply_eq]
  have := U.quotient_finite_of_isOpen oU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have k := SurfaceGroupOuterActions.K.Y.Ob_of_relIndex_ne_zero (M := M) by' cK (G := G) (H := U ⊓ G) cG ((U.isClosed_of_isOpen oU).inter cG) (by rw [Subgroup.inf_relIndex_right]; exact Subgroup.FiniteIndex.index_ne_zero)
  change HasOpenSymplecticImage₂ p a b ![_] _ → HasOpenSymplecticImage₂ p a b ![_] _ at k
  simp only [HasOpenSymplecticImage₂, hb] at k
  obtain ⟨N, hN⟩ := k ob
  refine ⟨N, fun v w h1 h2 => (hN v w h1 h2).imp fun _ => And.imp_left ?_⟩
  rintro ⟨e, ⟨m, n⟩, rfl⟩
  obtain ⟨τ, o⟩ := he e
  refine ⟨π e, mem_Fx_iff_forall_apply_eq.2 ?_, τ, _, o, rfl⟩
  rintro c ((rfl | h) | h)
  exacts [mem_Fx_iff_forall_apply_eq.1 (rg.le ⟨e, rfl⟩) _ rfl, mem_Fx_iff_forall_apply_eq.1 (res_eq_one_iff_fixes_Cs.1 n) c h, mem_Fx_iff_forall_apply_eq.1 m c h]
theorem mem_place_iff_of_fixes_pole {k L : Type} [Field k] [Field L] [Algebra k L] {M : IntermediateField k L} {x y : M} {f : k[X]} (e : y ^ 2 = aeval x f) (o : Odd f.natDegree) (tp : k⟮x, y⟯ = ⊤)
    {σ : k → k} {θ : RingAut M} (t1 : ∀ a, θ (algebraMap k M a) = algebraMap k M (σ a)) (t2 : θ x = x) (O : Place k L) (m : x.1 ∉ O.1) (c : M) : (θ c).1 ∈ O.1 ↔ c.1 ∈ O.1 := by
  obtain ⟨S, hS⟩ := unique_pole_of_odd_natDegree e o tp c
  exact (hS ((O.1.comap (algebraMap M L)).comap (θ : M →+* M)) (fun a => by simpa [t1] using O.2.1 (σ a)) (by simpa [t2] using m)).trans (hS (O.1.comap (algebraMap M L)) O.2.1 m).symm
theorem character_eq_one_of_fixes_place {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {T : BranchedGaloisCover k Q} {a b : Fin 1 → Q} {P}
    (pu : IsRamifiedOnlyAtPuncture T 1 (rel a b) P) (O : Place k T.KK) (d) (l : ContinuousPadicCharacter p Q) (hd : ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O) : l.1 d = 1 := by_contra fun n => by
  obtain ⟨f, hf⟩ := pu.2.2 O d (fun h => n (by simp [h])) hd
  have : f⁻¹ * d * f ∈ l.1.ker := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (by simp [rel])) (isClosed_singleton.preimage l.2) ((pu.2.1 _).1 fun z => by
    rw [hf, hd, hf, ← RingAut.mul_apply (T.af f), ← map_mul, ← RingAut.mul_apply, ← map_mul]; group)
  exact n (by simpa using this)
theorem openImageOnBaseCoverings_holds : OpenImageOnBaseCoverings := by
  intro p _ X hp Q _ _ _ _ _ _ T g a b z t B x y P ht hB pp mk kx pn gn xP y0 ey tp rk e1 e2 th S
  have pro := exists_index_eq_pow_of_proP₂ pp
  obtain rfl : z = (rel a b)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [CuspedSurfaceGroupWeights.rel, rel] using mk.2.2.1)
  have fr : ∀ (G : Type) [Group G] [Finite G], IsPGroup p G → ∀ α β : Fin g → G, ∃! t : Q →* G, IsLocallyConstant t ∧ t ∘ a = α ∧ t ∘ b = β := fun G _ _ o α β => by
    refine (existsUnique_congr fun s => and_congr_right' ⟨fun h => ⟨funext h.1, funext h.2.1⟩, ?_⟩).1 (mk.2.2.2 G o α β ![(rel α β)⁻¹] (by simp [CuspedSurfaceGroupWeights.rel, rel]))
    rintro ⟨rfl, rfl⟩
    exact ⟨fun _ => rfl, fun _ => rfl, by simp [ProSigmaSurfaceGroups.rel_comp_map]⟩
  have pz : IsRamifiedOnlyAtPuncture T g (rel a b)⁻¹ P := ⟨gn, pn.1 0, fun O d n h => by simpa using pn.2 O d n h⟩
  have pu : IsRamifiedOnlyAtPuncture T g (rel a b) P := ⟨gn, by simpa only [Cyc, Subgroup.zpowers_inv] using pz.2.1, pz.2.2⟩
  obtain ⟨-, u, cu, u1, -⟩ := MarkedGraphOfGroups.exists_padicPower pp (rel a b) 0
  have tn : ∀ c, X.c c ≠ t := fun c h => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨c, h⟩)
  have nm : t ∉ Finset.univ.image fun i : Fin (2 * g) => X.c ((i : ℕ) + 1) := by simp [tn, -map_add]
  have cB : B.card = 2 * g + 1 := by rw [hB, Finset.card_insert_of_notMem nm, Finset.card_image_of_injective _ fun i j h => Fin.ext (by simpa using h)]; simp
  have hT (O : Place X.Ω T.KK) (d) (m : x.1 ∈ O.1) (hd : ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O) : d = 1 :=
    by_contra fun n => (pu.2.2 O d n hd).elim fun f hf => xP ((hf _).2 (by rwa [(tower_mem_fixedField_top_iff T _).1 x.2]))
  have lf : ∀ (σ : X.Ω ≃+* X.Ω) (u : ℤˣ), (∀ b ∈ B, σ b = b) → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ τ x = x ∧ τ y = (u : ℤ) • y.1 := fun σ w h => by
    obtain ⟨θ, t1, t2, t3⟩ := th σ w h
    obtain ⟨τ, κ, ov, h⟩ := kx σ θ t1 fun O d n hd => mem_place_iff_of_fixes_pole (f := ∏ b ∈ B, (Polynomial.X - C b)) (by simp [ey]) (by simp [natDegree_finsetProd_X_sub_C_eq_card, cB]) tp t1 t2 O fun m => n (hT O d m hd)
    exact ⟨τ, κ, ov, by rw [h, t2], by simp [h, t3, -zsmul_eq_mul]⟩
  obtain ⟨ι, hι, h1⟩ := exists_algHom_map_top_eq_fixedField T .refl
  replace hι : ∀ z : fx X.Ω T.af ⊤, z.1 = ι z := hι
  have xy : X.Ω⟮x.1, y.1⟯ = fx X.Ω T.af ⊤ := by rw [hι x, hι y, ← Set.image_pair, ← adjoin_map, tp, h1]
  obtain ⟨E, _, _, _, _, _, j, κ, π, cj, ij, inn, op, ker, rg, he⟩ := goodReduction_QE_holds p X Q T t {x.1, y.1} ht (by simpa using xy) fun s hs => by
    obtain ⟨τ, κ, ov, t2, t3⟩ := lf s.toRingEquiv 1 (by simpa [hB] using mem_Fx_iff_forall_apply_eq.1 hs t rfl)
    exact ⟨τ, κ, ov.1, ov.2.1, by simpa [t2] using t3⟩
  have cK : Continuous fun z : E × Q => κ z.1 z.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, inn]; fun_prop)
  have ob : HasOpenSymplecticImage₂ p a b ![1] ((κ ·) '' {e | X.res (π e) = 1}) := by
    obtain rfl | hg : g = 1 ∨ 2 ≤ g := by have := mk.2.1; omega
    · have e3 : IsUnramifiedOutside₄ x.1⁻¹ (insert 0 (B.image (·⁻¹))) := by
        simpa using (gaussPointInertiaCentralises_holds _ Q T _).1 _ e2 fun O d c hc h => hT O d (by_contra fun n => by
          have := O.1.valuation.map_sub_lt (valuation_lt_one_iff_eq_zero_or_inv_notMem₂.2 (.inr (by simpa using n)) : O.1.valuation (x⁻¹).1 < 1) h
          rw [sub_sub_cancel, valuation_lt_one_iff_eq_zero_or_inv_notMem₂, ← map_inv₀, map_eq_zero] at this
          exact this.elim (fun h => hc (by simp [h])) fun h => h (O.2.1 _))
      obtain ⟨N, hN⟩ := open_image_genus_one hp ht rfl x.2 hB pro fr cu u1 pu xP e1 (character_eq_one_of_fixes_place pu) (by simpa using y0) (by simpa [hι] using congrArg ι ey) xy
        (by rw [hι x, ← Set.image_singleton, ← adjoin_map, ← rk, ← relfinrank_top_right, ← relfinrank_map_map _ _ ι, h1])
        ((gaussPointInertiaCentralises_holds _ Q T _).1 _ e1 fun O d c _ h => hT O d (by simpa using add_mem ((O.1.valuation_le_one_iff _).1 h.le) (O.2.1 c))) e3 lf cK ij inn op ker rg he
      refine ⟨N, fun v w h1 h2 => ?_⟩
      obtain ⟨_, ⟨e, m, rfl⟩, h⟩ := hN v w (fun l m c d => h1 l ⟨c, by simp⟩ m ⟨d, by simp⟩) fun l c => h2 l ⟨c, by simp⟩
      exact ⟨_, ⟨e, m, rfl⟩, fun l c => h l c.1⟩
    · exact hasOpenSymplecticImage_of_two_le_genus hp ht hB pro ⟨hg, fr⟩ cu u1 pu y0 ey tp rk e1 e2 lf rg he
  exact Ob_pass_to_base_covering hp pp mk pz cK op rg he ob S
end ProPGrothendieck.MarkedSurfaceGroups
