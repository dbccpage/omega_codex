import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.InnerElements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.WeightOneKernel.Elements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q) (O : Subgroup Q) {h r : ℕ} (x : Ix h → Q) (i : Ix h) (e : Fin r → Ix h)
def memCharacterSubdisc (ψ : CharacterSpace₂ p O) : Prop := ∀ u ∈ CommonHomKernel O {l | A.HasWeight₂ O 1 l}, ψ.1 u = 1
def subdiscIdeal : Ideal (AnalyticFunctionAlgebra₂ p O) where
  carrier := {φ | ∀ ψ, memCharacterSubdisc A O ψ → φ.1 ψ = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun a b ψ d => (congrArg₂ (· + ·) (a ψ d) (b ψ d)).trans (add_zero _)
  smul_mem' := fun c _ b ψ d => (congrArg (c.1 ψ * ·) (b ψ d)).trans (mul_zero _)
def subdiscRing : Type := AnalyticFunctionAlgebra₂ p O ⧸ subdiscIdeal A O
instance subdiscRing_ring : CommRing (subdiscRing A O) := Ideal.Quotient.commRing _
instance subdiscRing_alg : Algebra ℂ_[p] (subdiscRing A O) := Ideal.Quotient.algebra _
def subdiscQuotientMap : AnalyticFunctionAlgebra₂ p O →+* subdiscRing A O := Ideal.Quotient.mk _
theorem subdiscQuotientMap_on : Function.Surjective (subdiscQuotientMap A O) := Ideal.Quotient.mk_surjective
theorem subdiscQuotientMap_eq (φ : AnalyticFunctionAlgebra₂ p O) : subdiscQuotientMap A O φ = 0 ↔ ∀ ψ, memCharacterSubdisc A O ψ → φ.1 ψ = 0 := Ideal.Quotient.eq_zero_iff_mem
def subdiscRingLift {B : Type} [CommRing B] [Algebra ℂ_[p] B] (f : AnalyticFunctionAlgebra₂ p O →ₐ[ℂ_[p]] B) (h : ∀ φ : AnalyticFunctionAlgebra₂ p O, (∀ ψ, memCharacterSubdisc A O ψ → φ.1 ψ = 0) → f φ = 0) : subdiscRing A O →ₐ[ℂ_[p]] B := Ideal.Quotient.liftₐ _ f h
abbrev subdiscFractionField : Type := FractionRing (subdiscRing A O)
def toSubdiscFractionField : AnalyticFunctionAlgebra₂ p O →+* subdiscFractionField A O := (algebraMap (subdiscRing A O) _).comp (subdiscQuotientMap A O)
theorem toSubdiscFractionField_eq (φ : AnalyticFunctionAlgebra₂ p O) : toSubdiscFractionField A O φ = 0 ↔ ∀ ψ, memCharacterSubdisc A O ψ → φ.1 ψ = 0 :=
  (map_eq_zero_iff _ (IsFractionRing.injective (subdiscRing A O) _)).trans (subdiscQuotientMap_eq A O φ)
variable [IsDomain (subdiscRing A O)] (σ : A.E → subdiscFractionField A O ≃+* subdiscFractionField A O) (m : A.E → GL (Fin r) (subdiscFractionField A O))
theorem toSubdiscFractionField_isFreeProPOn₅ (f : subdiscFractionField A O) : ∃ a b, toSubdiscFractionField A O b ≠ 0 ∧ toSubdiscFractionField A O a = toSubdiscFractionField A O b * f := by
  obtain ⟨a, b, n, rfl⟩ := IsFractionRing.div_surjective (A := subdiscRing A O) f
  obtain ⟨a, rfl⟩ := (subdiscQuotientMap_on A O) a
  obtain ⟨b, rfl⟩ := (subdiscQuotientMap_on A O) b
  have : toSubdiscFractionField A O b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (subdiscRing A O) _)).2 (nonZeroDivisors.ne_zero n)
  exact ⟨a, b, this, (mul_div_cancel₀ _ this).symm⟩
def subdiscGaloisCompatible : Prop := ∀ g, (∀ φ : AnalyticFunctionAlgebra₂ p O, ∃ φ' : AnalyticFunctionAlgebra₂ p O, σ g (toSubdiscFractionField A O φ) = toSubdiscFractionField A O φ' ∧ ∀ ψ ψ' : CharacterSpace₂ p O, (∀ u, ψ'.1 (g.1.2 u) = X.res g.1.1 • ψ.1 u) → φ'.1 ψ' = X.res g.1.1 • φ.1 ψ) ∧
  ∃ a : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O), (m g).1 = a.map (toSubdiscFractionField A O) ∧ ∀ ψ j k, (a j k).1 ψ = my O x i e g.1.2 ψ.1 j k
def subdiscEvaluationData : DichotomyData ℂ_[p] r :=
  { Λ := subdiscRing A O, F := subdiscFractionField A O, T := {ζ : CharacterSpace₂ p O // Tr ζ ∧ memCharacterSubdisc A O ζ}, Z := A.P, E := A.E,
    ev := fun ζ => subdiscRingLift A O ((Pi.evalAlgHom _ _ ζ.1).comp (AnalyticFunctionAlgebra₂ p O).val) fun _ a => a _ ζ.2.2,
    y := fun ζ V j => A.bz ζ.1.1 (kc O x i ζ.1.1 (e j)) V, 𝓩 := A.𝓩, 𝓔 := ⨅ S : Finset X.Ω, principal {g | g.1.1 ∈ X.PointwiseFixingSubgroup S}, σ := σ, m := m }
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) (A : Cu X Y.Q) {O : Subgroup Y.Q} {h r : ℕ} {x : Ix h → Y.Q} {i : Ix h} {e : Fin r → Ix h}
theorem memCharacterSubdisc_galois_map (ch : SubgroupLayerCondition O) (D : k1_D p O) {s} (g : A.IsCompatibleAutomorphismPair s D.κ) {ψ} (d : memCharacterSubdisc A O ψ) : memCharacterSubdisc A O (D.T ψ) := fun u m =>
  (congrArg D.ρ.symm (d _ ⟨(ch _ g.1 u).2 m.1, fun _ w _ => (_root_.map_eq_zero _).1 (m.2 _ (weightOne_galois_twist A ch g w) (weightOne_galois_twist A ch g w).1)⟩)).trans (map_one _)
include S in
theorem exists_subdiscGaloisCompatible (hs : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) [IsDomain (subdiscRing A O)] (en : EnumeratesComplementOfPair₂ i e) (d0 : ∃ ψ, memCharacterSubdisc A O ψ ∧ ψ.1 (x i) ≠ 1) : ∃ σ m, subdiscGaloisCompatible A O x i e σ m := by
  have qe := characterDiscOfFreeGroup_holds p Y S O h x hs ch
  have wa := (properRingLawsAndGerms_holds p Y S O h x hs ch).1
  have := (qc_holds p Y S O h x hs ch).1
  obtain ⟨_, _, km⟩ := q1_of j_B koszulCocycleRows_holds p Y S O h x hs ch X A r i e en
  choose a _ ha using fun g => (km g).2
  let D : A.E → k1_D p O := fun e => ⟨MulSemiringAction.toRingEquiv (padicAbsGaloisGroup p) ℂ_[p] (X.res e.1.1), e.1.2, norm_padicAbsGalois_smul _, e.2.1,
    e.2.1.continuous_symm_of_equiv_compact_to_t2 (f := e.1.2.toEquiv), ch _ e.2.1⟩
  let t : Y.Q → AnalyticFunctionAlgebra₂ p O := fun u => ⟨_, wa u⟩ - 1
  obtain ⟨ξ, d1, d2⟩ := d0
  have hd : ∀ g, ((a g).map (toSubdiscFractionField A O)).det ≠ 0 := fun g h => by
    have h1 := (toSubdiscFractionField_eq A O _).1 (((toSubdiscFractionField A O).map_det _).trans h)
    refine mul_ne_zero (a := toSubdiscFractionField A O (t (x i))) (b := toSubdiscFractionField A O (t (g.1.2 (x i)))) (fun o => d2 (sub_eq_zero.1 ((toSubdiscFractionField_eq A O _).1 o ξ d1))) (fun o => d2 ?_)
      ((map_mul _ _ _).symm.trans ((toSubdiscFractionField_eq A O _).2 fun ψ d => ?_))
    · have : ξ.1 (g.1.2.symm (g.1.2 (x i))) - 1 = 0 := (toSubdiscFractionField_eq A O _).1 o _ (memCharacterSubdisc_galois_map A ch (D g).one.inv (galois_action_graph_inv g.2) d1)
      simpa [sub_eq_zero] using this
    by_contra hn
    obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 (show (ψ.1 (x i) - 1) * (ψ.1 (g.1.2 (x i)) - 1) ≠ 0 from hn)
    refine q1_det (D g) hs en (fun ψ j z => koszulCocycle_isCocycle_and_comp_eq_koszulVector x i qe.2.2 z j) ψ n1 n2 ?_
    have := (((Pi.evalAlgHom ℂ_[p] _ ψ).comp (AnalyticFunctionAlgebra₂ p O).val).map_det (a g)).symm.trans (h1 ψ d)
    refine Eq.trans ?_ this
    exact congrArg Matrix.det (Matrix.ext fun j k => (ha g ψ j k).symm)
  have hI : ∀ g, subdiscIdeal A O = (subdiscIdeal A O).map ((D g).S : AnalyticFunctionAlgebra₂ p O →+* AnalyticFunctionAlgebra₂ p O) := fun g => le_antisymm (fun φ o => (D g).S.apply_symm_apply φ ▸ Ideal.mem_map_of_mem _
    (show (D g).S.symm φ ∈ subdiscIdeal A O from fun ψ d => (congrArg (D g).inv.ρ (o _ (memCharacterSubdisc_galois_map A ch (D g).inv (galois_action_graph_inv g.2) d))).trans (map_zero _)))
    (Ideal.map_le_iff_le_comap.2 fun φ o ψ d => (congrArg (D g).ρ (o _ (memCharacterSubdisc_galois_map A ch (D g) g.2 d))).trans (map_zero _))
  let τ : A.E → subdiscRing A O ≃+* subdiscRing A O := fun g => Ideal.quotientEquiv _ _ (D g).S (hI g)
  refine ⟨fun g => IsFractionRing.ringEquivOfRingEquiv (τ g), fun g => Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hd g),
    fun g => ⟨fun φ => ⟨(D g).S φ, IsFractionRing.ringEquivOfRingEquiv_algebraMap (τ g) (subdiscQuotientMap A O φ), fun ψ ψ' h => ?_⟩, a g, rfl, ha g⟩⟩
  have : (D g).T ψ' = ψ := Subtype.ext (funext fun u => (RingEquiv.symm_apply_eq _).2 (h u))
  rw [← this]; rfl
end
theorem exists_line_subdiscEvaluationData {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) (A : Cu X Y.Q) {O : Subgroup Y.Q} {hh r : ℕ} {x : Ix hh → Y.Q} {i₀ : Ix hh} {η : Fin r → Ix hh}
    (fr : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) (tg : A.IsProPGroupOfCurve₂) [IsDomain (subdiscRing A O)] (σ m) (ζ : (subdiscEvaluationData A O x i₀ η σ m).T) {l n} {V : Fin n → A.P} (en : EnumeratesComplementOfPair₂ i₀ η) (km : subdiscGaloisCompatible A O x i₀ η σ m)
    (x0 : ζ.1.1 (x i₀) ≠ 1) (lf : A.StableLineWithZeros O l V) : ∃ (γ : _) (P : _) (k : _ → Fin n), (subdiscEvaluationData A O x i₀ η σ m).IsLineWithRows ζ γ P (V ∘ k) := by
  obtain ⟨ζ, ⟨μ, tζ⟩, kζ⟩ := ζ
  have rj := koszulCocycleRows_holds
  have hp := Y.odd
  obtain ⟨qe, wa, -, -, -, -, gl, -⟩ := j_B
  have qe3 := (qe p Y S O hh x fr ch).2.2
  obtain ⟨hl, wv, zo⟩ := lf.hb
  obtain ⟨w0, w1⟩ := (wa p Y S O hh x fr ch).2 l hl
  have ri2 := (rj p Y S O hh x fr ch X A i₀ i₀).2.1
  have ri4 := fun j => (rj p Y S O hh x fr ch X A i₀ j).2.2.2 l hl
  have xO : ∀ i, x i ∈ O := fun i => fr.2.elim fun z o => o.1 i ▸ (z i).2
  have la : ∀ a ∈ O, ∀ b ∈ O, l (a * b) = l a + l b := fun a u b v => by simpa using (hl.1.2.2.2 a u b v).2
  have l0 : l 1 = 0 := by simpa using la 1 (one_mem _) 1 (one_mem _)
  let L : AddSubgroup ℂ_[p] :=
    { carrier := l '' O
      zero_mem' := ⟨1, one_mem _, l0⟩
      add_mem' := by rintro _ _ ⟨a, u, rfl⟩ ⟨b, v, rfl⟩; exact ⟨_, mul_mem u v, la a u b v⟩
      neg_mem' := by rintro _ ⟨a, u, rfl⟩; exact ⟨_, inv_mem u, eq_neg_of_add_eq_zero_left (by rw [← la _ (inv_mem u) _ u, inv_mul_cancel, l0])⟩ }
  have rx : ∀ a ∈ L, ex a ∈ ExponentialSumRing (l '' O) := fun a o => by simpa using exp_mul_C_mem_exponentialRing (L := l '' O) o 1
  have : ∀ z : ℂ_[p], ∃ ψ : CharacterSpace₂ p O, ‖z‖ < (p : ℝ)⁻¹ → ∀ u ∈ O, ψ.1 u = ζ.1 u * NormedSpace.exp (z * l u) := fun z => by
    by_cases o : ‖z‖ < (p : ℝ)⁻¹
    · exact (k2_pt hp hl ζ o).imp fun _ a _ => a
    · exact ⟨ζ, fun a => (o a).elim⟩
  choose Ψ hΨ using this
  have ow := fun z o => isExponentialOnLine_and_eq_one hp hl ζ o tζ (Ψ z) (hΨ z o)
  have gm : ∀ θ φ, IsAnalyticAlongLineWithGrowth l θ φ → ∃ f ∈ ExponentialSumRing (l '' O), coeff 0 f = φ ζ ∧ (f, φ ∘ Ψ) ∈ k2T p := fun θ φ o => by
    obtain ⟨⟨f, a, -⟩, b⟩ := (w1 θ φ o).2.2 ζ ⟨μ, tζ⟩
    exact ⟨f, (b f a).1, (b f a).2.1, a.1, fun z o => (a.2 z _ o (hΨ z o)).symm⟩
  choose γ0 g1 g2 g3 using fun φ : AnalyticFunctionAlgebra₂ p O => gm 0 φ (w0 φ φ.2)
  choose R R1 R2 R3 using fun i (j : Fin r) => gm _ _ ((ri4 (η j)).2 (V i) 1 _ one_pos (zo i) rfl).1
  let γ : AnalyticFunctionAlgebra₂ p O →ₐ[ℂ_[p]] ℂ_[p]⟦X⟧ :=
    { toFun := γ0
      map_one' := seriesOnDisc_fst_eq (g3 1) (one_mem _) fun _ _ => rfl
      map_zero' := seriesOnDisc_fst_eq (g3 0) (zero_mem _) fun _ _ => rfl
      map_mul' := fun a b => seriesOnDisc_fst_eq (g3 _) (mul_mem (g3 a) (g3 b)) fun _ _ => rfl
      map_add' := fun a b => seriesOnDisc_fst_eq (g3 _) (add_mem (g3 a) (g3 b)) fun _ _ => rfl
      commutes' := fun c => seriesOnDisc_fst_eq (g3 _) (C_mem_seriesOnDisc c) fun _ _ => rfl }
  let γ' : subdiscRing A O →ₐ[ℂ_[p]] ℂ_[p]⟦X⟧ := subdiscRingLift A O γ fun φ a => seriesOnDisc_fst_eq (g3 φ) (zero_mem _) fun z o => a _ fun u b => by
    rw [hΨ z o u b.1, kζ u b, b.2 l wv wv.1]; simp
  obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  have bz : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ i, A.bz (Ψ z).1 ((Ψ z).1 - 1) (V i) = 0 := fun z o i => by rw [(ri4 i₀).1 _ _ _ (ow z o).1, Pi.smul_apply, form_eq_zero_of_zero_order_one A (zo _), smul_zero]
  have d0 : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → (Ψ z).1 (x i₀) - 1 ≠ 0 := fun z o v => x0 ((ow z o).2 _ (xO i₀) (sub_eq_zero.1 v))
  obtain ⟨ι, hι⟩ := k2_rows (Matrix.of fun i (j : Fin r) => A.bz (Ψ z0).1 (kc O x i₀ (Ψ z0).1 (η j)) (V i)) fun w o => by
    obtain ⟨c, a, a', -⟩ := (qe3 _ (∑ j, w j • kv i₀ (η j) ((Ψ z0).1 ∘ x - 1)) (Ψ z0).2.1).2 (by
      rw [symplectic_sum_smul_koszulVector]; exact Finset.sum_eq_zero fun j _ => by ring)
    obtain ⟨b, e⟩ := lf.bb _ _ _ _ (ow z0 z2).1 (norm_pos_iff.1 z1) a fun i => (mul_eq_zero.1 (by
      rw [ri2 _ _ _ a (bz z0 z2 i), a', symplectic_sum_smul_koszulVector, q2_y0 A (V i) x i₀ qe3 ri2 (Ψ z0).2.1 (bz z0 z2 i) (d0 z0 z2)]
      refine Eq.trans ?_ ((congrArg (((Ψ z0).1 (x i₀) - 1) * ·) (congrFun o i)).trans (mul_zero _))
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Pi.sub_apply, Pi.one_apply, Function.comp_apply]
      exact Finset.sum_congr rfl fun j _ => by ring)).resolve_left (d0 z0 z2)
    exact q2_inj en (d0 z0 z2) b (a'.symm.trans (funext fun k => e _ (xO k)))
  have iι : Function.Injective ι := fun i j e => by_contra fun o => hι (Matrix.det_zero_of_row_eq o (funext fun k => by simp [e]))
  have : ∀ (s : X.Au) i, ∃ u ∈ O, ∀ g ∈ A.LayerAutomorphismSet O, s • (V i).1 = g • (V i).1 → A.π g = u := fun s i => by
    by_cases o : ∃ g ∈ A.LayerAutomorphismSet O, s • (V i).1 = g • (V i).1
    · obtain ⟨g, a, b⟩ := o
      exact ⟨_, a.2, fun g' a' b' => k2_pi A a'.1 a.1 (b'.symm.trans b)⟩
    · exact ⟨1, one_mem _, fun g a b => (o ⟨g, a, b⟩).elim⟩
  choose q qO hq using this
  obtain ⟨N, NO, ζN⟩ := q2_N fr.1 ζ tζ
  obtain ⟨-, uq, gN, -⟩ := gl p X hp Y.Q A tg
  obtain ⟨n1, -, n2⟩ := gN N
  have n0 : HoldsNearIdentity₃ X fun s => s A.t = A.t := ⟨{A.t}, Set.finite_singleton _, fun s => mem_Fx_singleton_iff.1⟩
  have he : ∀ a : ℂ_[p], ex (-a) * ex a = 1 := fun a => by rw [← expSeries_add₂, neg_add_cancel, expSeries_zero₃]
  refine ⟨γ', .of fun i j => R (ι i) j, ι, k2_le kl_holds (subdiscEvaluationData A O x i₀ η σ m) (ExponentialSumRing (l '' O)) (fun e => seriesGaloisRingEquiv (X.res e.1.1)) (fun e i => ex (-l (q e.1.1 (ι i)))) (fun e i => ex (l (q e.1.1 (ι i)))) _ γ' _ _
    ⟨(subdiscQuotientMap_on A O).forall.2 g2, fun i j => R2 _ j⟩ (fun d => hι (det_eq_zero_on_disc_of_series_det _ (fun z => .of fun i (j : Fin r) => A.bz (Ψ z).1 (kc O x i₀ (Ψ z).1 (η j)) (V (ι i))) (fun i j => R3 _ j) d z0 z2)) ((subdiscQuotientMap_on A O).forall.2 g1) (fun i j => R1 _ j)
    (fun e i => ⟨rx _ (neg_mem ⟨_, qO _ _, rfl⟩), rx _ ⟨_, qO _ _, rfl⟩, he _⟩) ?_ fun i j i' j' f mf h mh f0 h0 ev => ?_⟩
  · refine (k2_fil A).le ((((((k2_nr.1 n0).and (k2_nr.1 n1)).and (k2_nr.1 wv.2)).and (k2_nr.1 (k2_root X μ))).and (eventually_all.2 fun i => k2_nr.1 (n2 (V i)))).comap _ |>.mono ?_)
    rintro ⟨⟨s, κ⟩, G⟩ ⟨⟨⟨⟨st, κ', G', a⟩, b⟩, c⟩, d⟩
    obtain rfl := uq s κ κ' G G'
    have b : ∀ u ∈ O, l (κ u) = cyclotomicScalar (X.res s) * X.res s • l u := fun u o => by rw [b κ G u o, pow_one]; rfl
    have kO := ch κ G.1
    have key : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, (Ψ z).1 (κ u) = X.res s • (Ψ ((X.res s)⁻¹ • (cyclotomicScalar (X.res s) * z))).1 u := fun z o u => by
      by_cases v : u ∈ O
      · rw [hΨ z o _ ((kO u).2 v), hΨ _ ((norm_inv_smul_cyclotomicScalar_mul _ z).symm ▸ o) u v, k2_m, k2_exp, b u v, c _ (tζ u v), ← mul_inv_cancel_left u (κ u), (ζ.2.1.2.2.2 _ v _ (NO (a u))).1, ζN _ (a u), mul_one]
      · rw [(Ψ _).2.2 _ v, (Ψ _).2.2 _ (mt (kO u).1 v)]; exact (map_zero (galoisExtendCompletion _)).symm
    obtain ⟨k1, M, k2, k3⟩ := km ⟨⟨s, κ⟩, G⟩
    refine ⟨fun f => k2_rr' _ ?_ ?_, (subdiscQuotientMap_on A O).forall.2 fun φ => (k1 φ).elim fun φ' o => ⟨subdiscQuotientMap A O φ', o.1, seriesOnDisc_fst_eq (g3 φ') (galoisSeries_mem_seriesOnDisc _ (g3 φ)) fun z v => o.2 _ _ (key z v)⟩, M.map (subdiscQuotientMap A O),
      C (cyclotomicScalar (X.res s))⁻¹ * (ex (l (x i₀)) * C (ζ.1 (x i₀)) - 1) ^ 2, mul_mem (by simpa [expSeries_zero₃] using exp_mul_C_mem_exponentialRing (L := l '' O) L.zero_mem (cyclotomicScalar (X.res s))⁻¹) (pow_mem (sub_mem (exp_mul_C_mem_exponentialRing (Set.mem_image_of_mem l (xO i₀)) _) (one_mem _)) 2),
      fun o => ?_, k2, fun i k => ?_⟩
    · rintro _ ⟨u, v, rfl⟩
      exact ⟨_, (kO u).2 v, b u v⟩
    · rintro _ ⟨u, v, rfl⟩
      have w : κ.symm u ∈ O := (kO _).1 ((κ.apply_symm_apply u).symm ▸ v)
      exact ⟨_, ⟨_, w, rfl⟩, by rw [← b _ w, κ.apply_symm_apply]⟩
    · have t := congrArg (coeff 0) (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 o).resolve_left ((map_ne_zero_iff _ C_injective).2 (inv_ne_zero (cyclotomicScalar_ne_zero _)))))
      rw [map_sub, coeff_mul_C, ex, coeff_rescale] at t
      simp [sub_eq_zero] at t
      exact x0 t
    · obtain ⟨g, u, v⟩ := d (ι i)
      have u' : g ∈ A.LayerAutomorphismSet O := ⟨u.1, NO u.2⟩
      have y := seriesOnDisc_fst_eq (mul_mem (mul_mem (C_mem_seriesOnDisc (cyclotomicScalar (X.res s))) (exp_mem_seriesOnDisc (hl.2 _ (qO s (ι i))))) (sum_mem (t := Finset.univ) fun j _ => mul_mem (R3 (ι i) j) (g3 (M j k))))
        (mul_mem (pow_mem (sub_mem (mul_mem (exp_mem_seriesOnDisc (hl.2 _ (xO i₀))) (C_mem_seriesOnDisc (ζ.1 (x i₀)))) (one_mem _)) 2) (galoisSeries_mem_seriesOnDisc (X.res s) (R3 (ι i) k))) fun z o => by
          have w := q2_row A (V (ι i)) x i₀ qe3 ri2 (Ψ z).2.1 (bz z o _) (d0 z o) fr G st u' v en ch (Ψ _).2.1 (key z o) k
          rw [hΨ z o _ u'.2, hΨ z o _ (xO i₀), ζN _ u.2, one_mul, hq s _ g u' v, mul_comm (ζ.1 _)] at w
          simpa only [Prod.snd_mul, Prod.pow_snd, Pi.pow_apply, Prod.snd_sum, Prod.snd_sub, Prod.snd_one, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Finset.sum_apply, Function.comp_apply, k3] using w
      simp only [Prod.fst_mul, Prod.pow_fst, Prod.fst_sum, Prod.fst_sub, Prod.fst_one] at y
      have hC : C (cyclotomicScalar (X.res s))⁻¹ * C (cyclotomicScalar (X.res s)) = 1 := by rw [← map_mul, inv_mul_cancel₀ (cyclotomicScalar_ne_zero _), map_one]
      show ∑ j, R (ι i) j * γ0 (M j k) = _ * ex (-l (q s (ι i))) * ga (X.res s) (R (ι i) k)
      generalize ∑ j, R (ι i) j * γ0 (M j k) = S at y
      linear_combination C (cyclotomicScalar (X.res s))⁻¹ * ex (-l (q s (ι i))) * y - S * ex (-l (q s (ι i))) * ex (l (q s (ι i))) * hC - S * he (l (q s (ι i)))
  · obtain ⟨c, o, e⟩ := k2_ind j_l1 hp (V (ι i)).2.1 L ((O.isClosed_of_isOpen fr.1).isCompact.image_of_continuousOn hl.1.2.1) mf mh f0 h0
      (fun s => l (q s (ι i)) + -l (q s (ι j)) + -l (q s (ι i')) + l (q s (ι j'))) (k2_nr.2 (((k2_nr.1 n1).and (eventually_comap.1 ((k2_fil A).ge ev))).mono fun s ⟨⟨κ, G, _⟩, y⟩ => by
        have y : ex (-l (q s (ι i))) * ex (l (q s (ι j))) * ga (X.res s) f * h = ex (-l (q s (ι i'))) * ex (l (q s (ι j'))) * f * ga (X.res s) h := y ⟨⟨s, κ⟩, G⟩ rfl
        simp only [expSeries_add₂]
        linear_combination ex (l (q s (ι i))) * ex (-l (q s (ι j))) * y - ga (X.res s) f * h * he (l (q s (ι i))) - ga (X.res s) f * h * ex (-l (q s (ι i))) * ex (l (q s (ι i))) * he (l (q s (ι j)))))
    refine (lf.key (ι ∘ ![i, j, i', j']) c o (k2_nr.2 ((k2_nr.1 e).mono fun s y g v => ?_))).imp (fun a => ⟨iι a.1, iι a.2⟩) fun a => ⟨iι a.1, iι a.2⟩
    rw [hq s _ _ (v 0).1 (v 0).2, hq s _ _ (v 1).1 (v 1).2, hq s _ _ (v 2).1 (v 2).2, hq s _ _ (v 3).1 (v 3).2, ← y, sub_eq_add_neg, sub_eq_add_neg]
    rfl
end ProPGrothendieck.HyperbolicCurves
