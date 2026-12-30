import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
open NumberField IsDedekindDomain Filter Polynomial Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg
namespace CuspFormVectorClauses
variable {F : Type} [Field F] [NumberField F]
instance instInfinitePl : Infinite (Pl F) := by
  choose v hv hl using fun p : Nat.Primes => have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 p.2).irreducible
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  refine Infinite.of_injective (fun p : Nat.Primes => (⟨v p, (hv p).isPrime, have := hl p
    Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)}) (by simpa using p.2.ne_zero) _⟩ : Pl F)) fun p q e => ?_
  have e' : v p = v q := congrArg (·.asIdeal) e
  have := (hl p).over.trans (e' ▸ (hl q).over.symm)
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at this
  exact Subtype.ext (by simpa using this)

def fm (B : VectorFormSatakeComparison) {n : ℕ} (c : UnitaryCuspidalRepresentation.Cusp n F) : Form F := ⟨n, c.pos, c.φ, ((B F n c.φ).2.1 ⟨c, rfl⟩).2.1⟩
theorem eventually_exists_hasSatakeParameters (B : VectorFormSatakeComparison) {n : ℕ} (c : UnitaryCuspidalRepresentation.Cusp n F) : ∀ᶠ v in cofinite, ∃ a, Sat v c.φ a := ((B F n c.φ).2.1 ⟨c, rfl⟩).2.2

theorem conv (B : VectorFormSatakeComparison) (S : RealIsobaricSum F) (N : ℕ) (h : ∀ᶠ v in cofinite, ∃ a, S.HasIsobaricSatakeParameters v a ∧ a.card = N) :
    ∃ T : UnitaryCuspidalRepresentation.IsobaricSum₃ N F, (S.Unitary → T.Unitary) ∧ ∀ v a, S.HasIsobaricSatakeParameters v a → T.HasSatake v a := by
  choose c hc using fun i => (B F _ (S.f i).φ).2.2 ⟨(S.f i).pos, (S.f i).cusp,
    h.mono fun v ⟨a, ⟨b, hb, _⟩, _⟩ => ⟨b i, hb i⟩⟩
  obtain ⟨v, a, ⟨b, hb, rfl⟩, ha⟩ := h.exists
  refine ⟨⟨S.r, fun i => (S.f i).n, ?_, c, S.x⟩, id, fun v a ⟨b, hb, e⟩ => ⟨b, fun i => ?_, e⟩⟩
  · rw [← ha, Multiset.card_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Multiset.card_map, (hb i).1]
  · change UnitaryCuspidalRepresentation.HasSatake (c i).φ v (b i)
    rw [hc]; exact ((B F _ _).1 v _).2 (hb i)

theorem p1 (B : VectorFormSatakeComparison) (H : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], IsTotallyReal K ∨ IsCMField K → C1 F K) :
    UnitaryCuspidalRepresentation.VectorFormAutomorphicInduction F := by
  intro K _ _ _ hK N c
  obtain ⟨S, -, hu, hs, -⟩ := H K hK (fm B c)
  obtain ⟨T, h1, h2⟩ := conv B S (N * Module.finrank F K) (by
    filter_upwards [eventually_cofinite_forall_under_eq₂ (F := F) ((e_ae (F := F)).and (eventually_exists_hasSatakeParameters B c))] with v hv
    choose! b hb using fun w hw => (hv w hw).2
    refine ⟨_, hs v b fun w hw => ⟨(hv w hw).1, hb w hw⟩, ?_⟩
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_under_eq₂ v), Multiset.card_sum, ← sum_f v fun w hw => (hv w hw).1,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp [Multiset.card_bind, card_nth, (hb w ((finite_setOf_under_eq₂ (K := K) v).mem_toFinset.1 hw)).1])
  refine ⟨T, h1 hu, fun v α hα => ⟨_, h2 v _ (hs v α fun w hw => ⟨(hα w hw).1, ((B K _ _).1 w _).1 (hα w hw).2⟩), ?_⟩⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_under_eq₂ v)]
  refine Eq.trans ?_ (finprod_mem_eq_finite_toFinset_prod _ (finite_setOf_under_eq₂ v)).symm
  rw [← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_bind, Multiset.prod_bind]
  exact congrArg _ (Multiset.map_congr rfl fun a _ => prod_nth _ (Ideal.inertiaDeg_pos _ _) a)

theorem p6 (B : VectorFormSatakeComparison) (H : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], IsTotallyReal K ∨ IsCMField K → BaseChangeExists F K) :
    UnitaryCuspidalRepresentation.VectorFormBaseChange F := by
  intro K _ _ _ hK N c
  obtain ⟨S, -, hu, hs, -⟩ := H K hK (fm B c)
  obtain ⟨T, h1, h2⟩ := conv B S N ((eventually_cofinite_under₆ (eventually_exists_hasSatakeParameters B c)).mono fun w ⟨a, ha⟩ =>
    ⟨_, hs w a ha, by rw [Multiset.card_map, ha.1]⟩)
  exact ⟨T, h1 hu, fun w α hα => h2 w _ (hs w α (((B F _ _).1 _ _).1 hα))⟩

theorem p2 (B : VectorFormSatakeComparison) (H : C2 F) : UnitaryCuspidalRepresentation.VectorFormTensorProductLift F := by
  intro a b c d
  obtain ⟨S, -, hs, hu⟩ := H (fm B c) (fm B d)
  obtain ⟨T, h1, h2⟩ := conv B S (a * b) (((eventually_exists_hasSatakeParameters B c).and (eventually_exists_hasSatakeParameters B d)).mono fun w ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ =>
    ⟨_, hs w x y hx hy, by simp [Multiset.card_bind, hx.1, hy.1]⟩)
  have t : ∀ {n} (c : UnitaryCuspidalRepresentation.Cusp n F), (∀ᶠ v in cofinite, c.SatakeTemperedAt v) → (fm B c).IsTemperedAtAlmostAllPlaces := fun c h =>
    (h.and (eventually_exists_hasSatakeParameters B c)).mono fun v ⟨h, x, hx⟩ => ⟨x, hx, h x (((B F _ _).1 _ _).2 hx)⟩
  exact ⟨T, fun v α β hα hβ => h2 v _ (hs v α β (((B F _ _).1 _ _).1 hα) (((B F _ _).1 _ _).1 hβ)),
    fun h => h1 (hu (h.imp (t c) (t d))).1⟩

theorem p4 (B : VectorFormSatakeComparison) (H : SymmetricPowerLifts F) : UnitaryCuspidalRepresentation.VectorFormSymmetricPowerLift F := by
  intro c k
  obtain ⟨S, -, hu, hs, -⟩ := H (fm B c) rfl k
  obtain ⟨T, h1, h2⟩ := conv B S (k + 1) ((eventually_exists_hasSatakeParameters B c).mono fun w ⟨x, hx⟩ => by
    obtain ⟨y, z, rfl⟩ := Multiset.card_eq_two.1 hx.1
    exact ⟨_, hs w y z hx, by simp⟩)
  refine ⟨T, h1 hu, fun v x y h => ?_⟩
  have := h2 v _ (hs v y x (by rw [Multiset.pair_comm]; exact ((B F _ _).1 _ _).1 h))
  simpa only [mul_comm] using this

theorem tm (B : VectorFormSatakeComparison) {n : ℕ} (c : UnitaryCuspidalRepresentation.Cusp n F) (h : (fm B c).Tempered) (v) : c.SatakeTemperedAt v :=
  fun α hα => h.2.2.2.1 v α (((B F _ _).1 _ _).1 hα)

theorem p3 (B : VectorFormSatakeComparison) (H : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], TemperednessRankLeFive F K) (H' : TemperednessOfUnitarySupport F) : Part3S F := by
  refine ⟨fun a ha c => tm B c (H F F ?_ _ ha), fun K _ _ _ hS a ha c => tm B c ?_,
    fun a _ c ⟨v, α, h, h'⟩ => tm B c (H' _ (.inl ⟨v, α, ((B F _ _).1 _ _).1 h, h'⟩))⟩
  · infer_instance
  · have : Algebra.IsAlgebraic F (AlgebraicClosure K) := Algebra.IsAlgebraic.trans F K _
    have : IsAlgClosure F (AlgebraicClosure K) := ⟨inferInstance, inferInstance⟩
    have : NumberField (IntermediateField.normalClosure F K (AlgebraicClosure K)) := NumberField.of_module_finite F _
    have : IsGalois F (IntermediateField.normalClosure F K (AlgebraicClosure K)) := ⟨⟩
    exact H K _ hS _ ha

theorem p5 (B : VectorFormSatakeComparison) (H : StrongArtinAllDimensions F) : UnitaryCuspidalRepresentation.VectorFormArtinAutomorphy F := by
  intro N ρ hc hN hI hS
  let ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ := ρ
  have hc' : Continuous ρ' := hc
  obtain ⟨⟨n, hn, φ, hφ⟩, rfl, hs, -⟩ := H N (dual ρ') (dual_cont hc') hN (dual_irr hI) fun c ι h => by
    obtain ⟨u, hu⟩ := hS c ⟨ι, RingHom.ext fun z => (h z).symm⟩
    refine ⟨(u⁻¹ : ℂˣ), ?_⟩
    change (ρ' c⁻¹).valᵀ = _
    have : ρ' c = _ := hu.symm
    rw [map_inv, this, ← map_inv]
    change (Matrix.scalar (Fin N) ((u⁻¹ : ℂˣ) : ℂ))ᵀ = _
    rw [scalar_apply, diagonal_transpose, smul_one_eq_diagonal]
  obtain ⟨c, rfl⟩ := (B F n φ).2.2 ⟨hn, hφ, (unr_ae _ (dual_cont hc')).mono fun v hv => by
    obtain ⟨Φ⟩ := ArtinSatoTate.sanFrob F (AlgebraicClosure F) v
    exact ⟨_, hs v Φ.P Φ.σ Φ.prime Φ.lies.over.symm (hv _ Φ.lies.over.symm) Φ.frob⟩⟩
  refine ⟨c, fun v Q hQ hv hi σ hσ => ((B F _ _).1 _ _).2 ?_⟩
  have := hs v Q σ hQ hv (fun s h => dual_one.2 (hi s h)) hσ
  rwa [show (dual ρ' σ).val = (ρ σ⁻¹).valᵀ from rfl, charpoly_transpose] at this
end CuspFormVectorClauses
open CuspFormVectorClauses in
theorem bA2 : VectorFormOfSatakeForm := fun B T F _ _ _ =>
  have ⟨c2, c3, c4, c5, h⟩ := T F
  ⟨p1 B fun K _ _ _ hK => ((h K).2 hK).1, p2 B c2, p3 B (fun K _ _ _ => (h K).1) c3, p4 B c4, p5 B c5,
    p6 B fun K _ _ _ hK => ((h K).2 hK).2⟩
end RamanujanSelberg
