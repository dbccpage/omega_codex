import Gln.Functoriality.SmallRank.Adeles.DivisionAlgebra.ArchimedeanData
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Topology
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.CyclicAlgebra
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.Functoriality.SmallRank.Lattices.FundamentalDomains.ShortVectorsLatticeDual
section
open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory
open DefiniteUnitaryGroup (LocalAlgebraAt Ew)
open AdelicSymplecticBasics (Fv)
open AutomorphicComparison (GLv)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraAdeles
theorem of_fd {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [T2Space H] {Γ : Subgroup H} [Countable Γ]
    {D Q : Set H} (hQ : IsCompact Q) (hDQ : D ⊆ Q) (hD : ∀ μ : Measure H, IsFundamentalDomain Γ D μ)
    (μ : Measure H) [h : μ.IsHaarMeasure] : IsTwoSidedHaarMeasure μ :=
  have r := WhittakerFunctionals.right_of_lattice μ (hD μ) ((measure_mono hDQ).trans_lt hQ.measure_lt_top)
  { toIsHaarMeasure := h, toIsMulRightInvariant := r, toIsInvInvariant := SymplecticTransfer.haar_inv_of_right μ }
variable {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
instance lcT {A : Type} [CommRing A] [Algebra E A] [TopologicalSpace A] [IsTopologicalRing A]
    [LocallyCompactSpace A] : LocallyCompactSpace (A ⊗[E] B) :=
  (linHomeo ((Module.finBasis E B).baseChange A).equivFun).isOpenEmbedding.locallyCompactSpace
instance scT {A : Type} [CommRing A] [Algebra E A] [TopologicalSpace A] [IsTopologicalRing A]
    [SecondCountableTopology A] : SecondCountableTopology (A ⊗[E] B) :=
  (linHomeo ((Module.finBasis E B).baseChange A).equivFun).isInducing.secondCountableTopology
variable (w : Pl E)
theorem locallyCompactGroup_localUnits : LG (LocalAlgebraAt B w)ˣ := { toBorelSpace := ⟨rfl⟩ }
theorem cen_w [Algebra.IsCentral E B] : Algebra.IsCentral (Fv E w) (LocalAlgebraAt B w) :=
  ⟨fun x hx => by
    obtain ⟨l, hl⟩ := DefiniteUnitaryGroup.exists_eq_algebraMap_of_central_baseChange x fun y => ((Subalgebra.mem_center_iff.1 hx) y).symm
    exact Algebra.mem_bot.2 ⟨l, hl.symm⟩⟩
theorem fin_w {n : ℕ} (hd : Module.finrank E B = n ^ 2) : Module.finrank (Fv E w) (LocalAlgebraAt B w) = n ^ 2 := by
  rw [Module.finrank_baseChange, hd]
theorem skolemNoether_localSplitting {n : ℕ} (hn : 0 < n) (ψ ψ' : DefiniteUnitaryGroup.Spl B n w) :
    ∃ g : GLv (Fin n) w, ∀ x, spl ψ' x = g * spl ψ x * g⁻¹ := by
  have : Subsingleton (MaximalSpectrum (Ew E w)) := ⟨fun a b => MaximalSpectrum.ext (by
    rw [(Ideal.eq_bot_or_top a.asIdeal).resolve_right a.isMaximal.ne_top,
      (Ideal.eq_bot_or_top b.asIdeal).resolve_right b.isMaximal.ne_top])⟩
  have : Finite (MaximalSpectrum (Ew E w)) := Finite.of_subsingleton
  obtain ⟨g, hg⟩ := SimpleTraceFormula.BrauerLocalSplitting.sn (K := Ew E w) (R := Ew E w) hn (ψ.symm.trans ψ').toAlgHom
  refine ⟨g, fun x => Units.ext ?_⟩
  have := hg (ψ x)
  have h2 : (ψ x.val).map (algebraMap (Ew E w) (Ew E w)) = ψ x.val := by ext; rfl
  rw [h2] at this
  rw [show ((ψ.symm.trans ψ').toAlgHom : _ → _) (ψ x.val) = ψ' x.val by simp] at this
  change ψ' x = g.val * ψ x * (g⁻¹).val
  rw [this, mul_assoc, Units.mul_inv, mul_one]
theorem isTwoSidedHaarMeasure_localDivisionUnits [Algebra.IsCentral E B] {n : ℕ} (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
    (hdiv : ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x) (μ : Measure (LocalAlgebraAt B w)ˣ) [μ.IsHaarMeasure] : IsTwoSidedHaarMeasure μ := by
  have := cen_w (B := B) w
  obtain ⟨tg, lc, t2, sc, -, wc, wo, wu, -⟩ := SimpleTraceFormula.div E w n (LocalAlgebraAt B w) hn hdiv (cen_w w) (fin_w w hd)
  have : BorelSpace (LocalAlgebraAt B w)ˣ := ⟨rfl⟩
  let u : (LocalAlgebraAt B w)ˣ := Units.map (algebraMap (Fv E w) (LocalAlgebraAt B w)).toMonoidHom (SymplecticTransfer.unif w)
  have : Countable (Subgroup.zpowers u) :=
    ((Set.countable_range fun k : ℤ => u ^ k).mono fun g hg => by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hg; exact ⟨k, hk⟩).to_subtype
  refine of_fd (Γ := Subgroup.zpowers u) wc subset_rfl (fun μ => IsFundamentalDomain.mk'
    wo.measurableSet.nullMeasurableSet fun x => ?_) μ
  obtain ⟨k, hk, hu⟩ := wu x
  refine ⟨⟨u ^ k, k, rfl⟩, hk, fun g hg => Subtype.ext ?_⟩
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 g.2
  have := hu j (by show u ^ j * x ∈ _; rw [hj]; exact hg)
  change g.1 = u ^ k
  rw [← hj, this]
end SimpleTraceFormula.DivisionAlgebraAdeles
end
end
section
open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory Filter
open DefiniteUnitaryGroup (LocalAlgebraAt Ew pr)
open AdelicSymplecticBasics (Fv)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraAdeles
variable {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
theorem isOpenEmbedding_val_localUnits [Algebra.IsCentral E B] {n : ℕ} (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) (w : Pl E)
    (hu : ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x) : Topology.IsOpenEmbedding (Units.val : (LocalAlgebraAt B w)ˣ → LocalAlgebraAt B w) := by
  have := cen_w (B := B) w
  have hd' := fin_w (B := B) w hd
  have : Nontrivial (LocalAlgebraAt B w) := Module.nontrivial_of_finrank_pos (R := Fv E w) (by rw [hd']; positivity)
  let DR : DivisionRing (LocalAlgebraAt B w) := DivisionRing.ofIsUnitOrEqZero fun a =>
    (em (a = 0)).elim Or.inr fun h => Or.inl (hu a h)
  obtain ⟨a, a1, a2, a3, H1⟩ := DefiniteUnitaryGroup.exists_abs (k := Fv E w) (D := LocalAlgebraAt B w) hn hd' (DefiniteUnitaryGroup.unit_n (Fv E w) _ hn)
    (Div.exists_reducedCharpoly₂ hn hd') (Div.reducedNorm_mul_divisionAlgebra hn hd')
  let N : NormedDivisionRing (LocalAlgebraAt B w) :=
    { toDivisionRing := DR, __ := a.toNormedRing, norm_mul := a.map_mul }
  have : IsUltrametricDist (LocalAlgebraAt B w) := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm a2
  let NA : NormedAlgebra (Fv E w) (LocalAlgebraAt B w) :=
    { toAlgebra := inferInstance
      norm_smul_le := fun c x => by
        rw [Algebra.smul_def, norm_mul]
        exact (congrArg (· * ‖x‖) (a3 c)).le }
  have := DefiniteUnitaryGroup.properSpace_adicCompletion₂ w
  have e := Div.topEq (K := Fv E w) (D := LocalAlgebraAt B w) _ (modTop (E := E) (B := B) (A := Fv E w))
  have h := (Div.unitsB (D := LocalAlgebraAt B w) (Fv E w)).1
  convert h
def rF : Bˣ →* FiniteAdelicUnits₂ E B :=
  Units.map (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) (B := B)).toRingHom.toMonoidHom
theorem dense_S (S : Finset (Pl E)) : DenseRange fun b : B => fun w : S => pr B w.1 ((1 : Ad E) ⊗ₜ[E] b) := by
  have hs : Function.Surjective fun x : Ad E ⊗[E] B => fun w : S => pr B w.1 x := fun y => by
    classical
    refine ⟨∑ u : S, singleAdelicAlgebra u.1 (y u), funext fun w => ?_⟩
    simp only [map_sum]
    rw [Finset.sum_eq_single w (fun u _ hu => pr_singleAdelicAlgebra_ne (fun h => hu (Subtype.ext h).symm) _) (by simp), pr_singleAdelicAlgebra]
  exact hs.denseRange.comp dense_B (continuous_pi fun w => continuous_auxiliary w.1)
theorem wa (S : Finset (Pl E)) (hoe : ∀ w ∈ S, Topology.IsOpenEmbedding (Units.val : (LocalAlgebraAt B w)ˣ → LocalAlgebraAt B w)) :
    DenseRange fun b : Bˣ => fun w : S => prB w.1 (rF b) := by
  refine dense_iff_inter_open.2 fun U hU ⟨u₀, hu₀⟩ => ?_
  obtain ⟨I, V, hV, hIV⟩ := isOpen_pi_iff.1 hU u₀ hu₀
  let W : Set (∀ w : S, LocalAlgebraAt B w.1) := {y | ∀ a ∈ I, y a ∈ Units.val '' V a}
  have Wo : IsOpen W := by
    have : W = ⋂ a ∈ I, (fun y : ∀ w : S, LocalAlgebraAt B w.1 => y a) ⁻¹' (Units.val '' V a) := by
      ext y; simp [W]
    rw [this]
    exact isOpen_biInter_finset fun a ha =>
      ((hoe a.1 a.2).isOpenMap _ (hV a ha).1).preimage (continuous_apply a)
  obtain ⟨_, ⟨hW, b, rfl⟩⟩ := dense_iff_inter_open.1 (dense_S (B := B) S) W Wo
    ⟨fun w => (u₀ w).val, fun a ha => ⟨u₀ a, (hV a ha).2, rfl⟩⟩
  by_cases hI : I.Nonempty
  · obtain ⟨a, ha⟩ := hI
    have b0 : b ≠ 0 := by
      rintro rfl
      obtain ⟨v, -, hv⟩ := hW a ha
      simp only [TensorProduct.tmul_zero, map_zero] at hv
      exact v.ne_zero hv
    refine ⟨_, hIV fun c hc => ?_, Units.mk0 b b0, rfl⟩
    obtain ⟨v, hv, hv'⟩ := hW c hc
    convert hv
    exact Units.ext hv'.symm
  · refine ⟨_, hIV fun c hc => absurd ⟨c, hc⟩ hI, 1, rfl⟩
end SimpleTraceFormula.DivisionAlgebraAdeles
end
end
section
open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory Filter
open DefiniteUnitaryGroup (LocalAlgebraAt Ew pr)
open AdelicSymplecticBasics (Fv)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraAdeles
variable {n : ℕ} {E : Type} [Field E] [NumberField E]
  {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B] (A : Arch n (E := E) B)
theorem lg_divisionIdeleGroup : LG (DivisionAlgebraAdelicUnits A) := { toBorelSpace := ⟨rfl⟩ }
theorem rF_injective : Function.Injective (rF (E := E) (B := B)) := fun a b h => by
  obtain ⟨v⟩ : Nonempty (Pl E) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 E)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField E)⟩⟩
  have : Nontrivial (Ad E) := (DefiniteUnitaryGroup.ev v).toRingHom.domain_nontrivial
  exact Units.ext (Algebra.TensorProduct.includeRight_injective (R := E) (A := Ad E) (B := B)
    (algebraMap E (Ad E)).injective (congrArg Units.val h))
theorem two_inj (hn : 0 < n) {k l : ℤ} (h : two A ^ k = two A ^ l) : k = l := by
  obtain ⟨i, -⟩ := A.bij.2 (Classical.arbitrary _)
  have h1 := val_two A k 1
  have h2 := val_two A l 1
  rw [mul_one] at h1 h2
  rw [h, h2] at h1
  have := congrFun (congrFun (congrFun (congrArg Prod.fst h1) i) ⟨0, hn⟩) ⟨0, hn⟩
  simp only [map_one, Pi.smul_apply, Matrix.smul_apply, Pi.one_apply, Matrix.one_apply_eq] at this
  have : (2 : ℝ) ^ l = 2 ^ k := by exact_mod_cast (by simpa using this : ((2 : ℝ) ^ l : ℂ) = ((2 : ℝ) ^ k : ℂ))
  exact (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)) this.symm
theorem mem_rationalUnitsLattice_iff (hn : 0 < n) (g : DivisionAlgebraAdelicUnits A) : g ∈ RationalUnitsLattice A ↔ ∃! p : Bˣ × ℤ, g = rationalUnits A p.1 * two A ^ p.2 := by
  have c : ∀ (b : Bˣ) (k : ℤ), two A ^ k * rationalUnits A b = rationalUnits A b * two A ^ k := fun b k =>
    ((two_comm A (rationalUnits A b)).zpow_left k).eq
  constructor
  · intro h
    obtain ⟨k, b, rfl⟩ := (mem_Gam A).1 h
    refine ⟨(b, k), c b k, fun p hp => ?_⟩
    rw [c] at hp
    have h2 := congrArg Prod.snd hp
    have t2 : ∀ m : ℤ, (two A ^ m).2 = 1 := fun m => by
      show MonoidHom.snd _ _ (two A ^ m) = 1; rw [map_zpow]; exact one_zpow m
    simp only [Prod.snd_mul, t2, mul_one] at h2
    have hb : b = p.1 := rF_injective h2
    subst hb
    exact Prod.ext rfl (two_inj A hn (mul_left_cancel hp).symm)
  · rintro ⟨p, rfl, -⟩
    exact (mem_Gam A).2 ⟨p.2, p.1, (c _ _).symm⟩
end SimpleTraceFormula.DivisionAlgebraAdeles
namespace SimpleTraceFormula
open DivisionAlgebraAdeles
theorem sfb : AdelicGroupProperties → DivisionIdeleGroupProperties := fun _ => by
  intro n E _ _ _ B _ _ _ A S hn _ hd hdiv hspl
  have hn0 : 0 < n := by omega
  have lg := lg_divisionIdeleGroup A
  have : Countable (RationalUnitsLattice A) := cnt A
  have : DiscreteTopology (RationalUnitsLattice A) := SymplecticTransfer.disc_of_inter (disc A hn0 hd)
  obtain ⟨K, cK, hK⟩ := cocpt A hn0 hd
  obtain ⟨D, hDm, hDK, hfd⟩ := UnitaryTraceComparison.AdelicTopologyLemmas.exists_fd (RationalUnitsLattice A) cK.measurableSet hK
  exact ⟨exists_fr A hn0 S hspl, lg, fun w => locallyCompactGroup_localUnits w, fun w => inferInstance,
    fun w => ⟨cen_w w, fin_w w hd⟩, fun μ _ => of_fd cK hDK hfd μ,
    fun w hw μ _ => isTwoSidedHaarMeasure_localDivisionUnits w hn0 hd (hdiv w hw) μ, cnt A, disc A hn0 hd, mem_rationalUnitsLattice_iff A hn0,
    ⟨D, hDm, ⟨K, cK, hDK⟩, hfd⟩, fun x y h => Units.ext (ext_localProj fun w => congrArg Units.val (h w)),
    wa S fun w hw => isOpenEmbedding_val_localUnits hn0 hd w (hdiv w hw), fun w ψ ψ' => skolemNoether_localSplitting w hn0 ψ ψ'⟩
end SimpleTraceFormula
end
end
