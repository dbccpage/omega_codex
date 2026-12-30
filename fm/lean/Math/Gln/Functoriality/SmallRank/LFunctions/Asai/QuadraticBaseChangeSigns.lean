import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement02
import Gln.Functoriality.SmallRank.LFunctions.Asai.DirichletMeans
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SplitOrInert
section
open NumberField IsDedekindDomain Filter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A.QuadraticCMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem eventually_forall_mem_placesOver (h : k ≤ k') {p : AutomorphicTensorProduct.Pl k' → Prop} (H : ∀ᶠ w in cofinite, p w) : ∀ᶠ v in cofinite, ∀ w ∈ ov h v, p w := by
  filter_upwards [((Filter.eventually_cofinite.1 H).image (und h)).compl_mem_cofinite] with v hv w hw
  by_contra c
  exact hv ⟨w, c, BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 hw⟩
theorem eventually_cofinite_under₄ (h : k ≤ k') {p : AutomorphicTensorProduct.Pl k → Prop} (H : ∀ᶠ v in cofinite, p v) : ∀ᶠ w in cofinite, p (und h w) := by
  refine Filter.eventually_cofinite.2 (((Filter.eventually_cofinite.1 H).biUnion fun v _ => (ov h v).finite_toSet).subset fun w hw => ?_)
  exact Set.mem_iUnion₂.2 ⟨und h w, hw, BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.2 rfl⟩
theorem sign (C : CycExt k k' 2 s σ η) : ∀ᶠ v in cofinite,
    (cx η v = 1 ∧ ∃ w₁ w₂, w₁ ≠ w₂ ∧ ov C.le v = {w₁, w₂} ∧ ∀ w ∈ ov C.le v, fd C.le w = 1) ∨
    (cx η v = -1 ∧ ∃ w, ov C.le v = {w} ∧ fd C.le w = 2) := by
  filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae η] with v hur
  rcases BaseChangeAndInduction.UnitarityOfLifts.place_cases AutomorphicTensorProduct.places C Nat.prime_two v hur with ⟨-, e, hc, hf⟩ | ⟨w, hw, hf, e⟩
  · obtain ⟨w₁, w₂, ne, e'⟩ := Finset.card_eq_two.1 hc
    exact .inl ⟨e, w₁, w₂, ne, e', hf⟩
  · exact .inr ⟨e.eq_neg_one_of_two_right, w, hw, hf⟩
theorem sign' (C : CycExt k k' 2 s σ η) : ∀ᶠ v in cofinite, cx η v = 1 ∨ cx η v = -1 :=
  (sign C).mono fun v h => h.imp (·.1) (·.1)
theorem norm_heckeUniformizerValue {χ : Hecke k} (u : UH χ) (v : AutomorphicTensorProduct.Pl k) : ‖cx χ v‖ = 1 := by
  show ‖((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)‖ = 1
  rw [Hecke.loc_apply]
  exact u _
theorem hecke_eq {χ χ' : Hecke k} (h : ∀ᶠ v in cofinite, cx χ v = cx χ' v) : χ = χ' := by
  refine LocalCoefficients.BaseChangeRankOne.strong_multiplicity_one_heckeChar ?_
  filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae χ, LocalCoefficients.BaseChangeRankOne.unr_ae χ', h] with v a b c
  exact LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar.ext a b (Units.ext c)
theorem tr_one (π : UC k) (v : AutomorphicTensorProduct.Pl k) : tr {π} v = (sa π v).sum := by simp [tr, saI]
theorem tempered_singleton_iff {π : UC k} : Tm {π} ↔ ∀ᶠ v in cofinite, ∀ a ∈ sa π v, ‖a‖ = 1 := by simp [Tm, saI]
theorem pairing_singleton (a b : UC k) : pr {a} {b} = if a = b then 1 else 0 := by
  simp [pr, Multiset.count_singleton]
theorem norm_sum_le_card_of_norm_eq_one₃ (t : Multiset ℂ) (h : ∀ a ∈ t, ‖a‖ = 1) : ‖t.sum‖ ≤ Multiset.card t := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have := ih fun b m => h b (Multiset.mem_cons_of_mem m)
    have e := h a (Multiset.mem_cons_self a t)
    push_cast
    linarith [norm_add_le a t.sum]
theorem tr_bd (Pk : PlK) {π : UC k} (h : Tm {π}) : ∀ᶠ v in cofinite, ‖tr {π} v‖ ≤ (π.1.1 : ℝ) := by
  filter_upwards [tempered_singleton_iff.1 h, ((Pk k).2.2 π).1] with v a b
  rw [tr_one, ← ((Pk k).2.2 π).2 v b |>.2.1]
  exact norm_sum_le_card_of_norm_eq_one₃ _ a
theorem card_sa (Pk : PlK) (π : UC k) : ∀ᶠ v in cofinite, Multiset.card (sa π v) = π.1.1 :=
  ((Pk k).2.2 π).1.mono fun v b => (((Pk k).2.2 π).2 v b).2.1
theorem ip2 (P : TemperedTraceOrthogonality) {a b : UC k} (ha : Tm {a}) (hb : Tm {b}) :
    HasPlaceMean (fun v => tr {a} v * conj (tr {b} v)) (if a = b then 1 else 0) := by
  have := P k {a} {b} ha hb
  rw [pairing_singleton] at this
  split_ifs at this ⊢ <;> simpa using this
theorem tw (D : Dua) {π : UC k} (h : Tm {π}) {χ : Hecke k} (u : UH χ) :
    ∃ π' : UC k, Tm {π'} ∧ ∀ᶠ v in cofinite, sa π' v = (sa π v).map (cx χ v * ·) := by
  obtain ⟨π', -, e⟩ := (D k).2.2.2.2 π χ u
  refine ⟨π', tempered_singleton_iff.2 ?_, e⟩
  filter_upwards [e, tempered_singleton_iff.1 h] with v a b x hx
  rw [a] at hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  rw [norm_mul, norm_heckeUniformizerValue u, b y hy, one_mul]
theorem dual (D : Dua) (Pk : PlK) {π : UC k} (h : Tm {π}) :
    ∃ π' : UC k, Tm {π'} ∧ ∀ᶠ v in cofinite, sa π' v = (sa π v).map (·⁻¹) := by
  obtain ⟨π', -, e, -⟩ := (D k).1 π
  have e' : ∀ᶠ v in cofinite, sa π' v = (sa π v).map (·⁻¹) := ((Pk k).2.2 π).1.mono fun v b => (e v).2 b
  refine ⟨π', tempered_singleton_iff.2 ?_, e'⟩
  filter_upwards [e', tempered_singleton_iff.1 h] with v a b x hx
  rw [a] at hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  rw [norm_inv, b y hy, inv_one]
theorem tempered_singleton_one₂ (D : Dua) : Tm {UC.one k} :=
  tempered_singleton_iff.2 (Eventually.of_forall fun v a m => by
    rw [((D k).2.2.1.1 v).2, Multiset.mem_singleton] at m
    rw [m, norm_one])
theorem chr (D : Dua) {χ : Hecke k} (u : UH χ) : ∃ π : UC k, Tm {π} ∧ ∀ᶠ v in cofinite, tr {π} v = cx χ v := by
  obtain ⟨π, h, e⟩ := tw D (tempered_singleton_one₂ D) u
  refine ⟨π, h, e.mono fun v a => ?_⟩
  rw [tr_one, a, ((D k).2.2.1.1 v).2]
  simp
theorem orth (P : TemperedTraceOrthogonality) (D : Dua) (M : DirichletMeanRules₂) (Pk : PlK) {χ χ' : Hecke k} (u : UH χ) (u' : UH χ') :
    HasPlaceMean (fun v => cx χ v * conj (cx χ' v)) (if χ = χ' then 1 else 0) := by
  have m1 := (M _ _ (Pk k).1).1
  by_cases c : χ = χ'
  · subst c
    obtain ⟨π, h, e⟩ := chr D u
    have := ip2 P h h
    rw [if_pos rfl] at this ⊢
    exact m1 _ _ _ (e.mono fun v a => by simp only [a]) this
  · obtain ⟨π, h, e⟩ := chr D u
    obtain ⟨π', h', e'⟩ := chr D u'
    have ne : π ≠ π' := fun x => c (hecke_eq (by
      subst x
      filter_upwards [e, e'] with v a b
      rw [← a, ← b]))
    have := ip2 P h h'
    rw [if_neg ne] at this
    rw [if_neg c]
    exact m1 _ _ _ (by filter_upwards [e, e'] with v a b; simp only [a, b]) this
end CyclicBaseChange.A.QuadraticCMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A.QuadraticCMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem mean_up (M : DirichletMeanRules₂) (Pk : PlK) (C : CycExt k k' 2 s σ η) (g : AutomorphicTensorProduct.Pl k' → ℂ) (Gf : AutomorphicTensorProduct.Pl k → ℂ) (m : ℂ) (bg : Bdd g)
    (hg : ∀ᶠ w in cofinite, fd C.le w = 1 → g w = Gf (und C.le w)) :
    HasPlaceMean g m ↔ HasPlaceMean (fun v => Gf v * (1 + cx η v)) m := by
  obtain ⟨m1, -, -, -, -, -, -, m8⟩ := M _ _ (Pk k).1
  have q2 : ∀ v : AutomorphicTensorProduct.Pl k, (2 : ℝ) ≤ SymplecticTransfer.qv v := (Pk k).1.1
  have qp : ∀ w, SymplecticTransfer.qv w = SymplecticTransfer.qv (und C.le w) ^ fd C.le w := fun w => by
    obtain ⟨-, -, -, -, -, P6, -⟩ := AutomorphicTensorProduct.places k k' 2 s σ η C Nat.prime_two (und C.le w)
    exact (P6 w rfl).1
  have hq : ∀ w : AutomorphicTensorProduct.Pl k', (SymplecticTransfer.qv w : ℝ) = (SymplecticTransfer.qv (und C.le w) : ℝ) ∨ (SymplecticTransfer.qv (und C.le w) : ℝ) ^ 2 ≤ (SymplecticTransfer.qv w : ℝ) := fun w => by
    have e : (SymplecticTransfer.qv w : ℝ) = (SymplecticTransfer.qv (und C.le w) : ℝ) ^ fd C.le w := by exact_mod_cast qp w
    have h2 := q2 (und C.le w)
    have h2' : (2 : ℝ) ≤ SymplecticTransfer.qv w := (Pk k').1.1 w
    rcases Nat.lt_or_ge (fd C.le w) 2 with c | c
    · interval_cases hf : fd C.le w
      · rw [e] at h2'; norm_num at h2'
      · left; rw [e, pow_one]
    · right; rw [e]; exact pow_le_pow_right₀ (by linarith) c
  have hS : ∀ v, {w | und C.le w = v} = ((ov C.le v : Finset (AutomorphicTensorProduct.Pl k')) : Set (AutomorphicTensorProduct.Pl k')) := fun v => by
    ext w; simp [BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇]
  have exists_place_above₆ : ∀ v, {w | und C.le w = v}.Finite ∧ {w | und C.le w = v}.ncard ≤ 2 := fun v => by
    obtain ⟨-, -, P3, -⟩ := AutomorphicTensorProduct.places k k' 2 s σ η C Nat.prime_two v
    rw [hS]
    refine ⟨Finset.finite_toSet _, ?_⟩
    rw [Set.ncard_coe_finset]
    by_cases hs : SplitIn C.le v
    · have := hs
      rw [SplitIn, hS, Set.ncard_coe_finset, relfinrank_cyc C Nat.prime_two] at this
      exact this.le
    · obtain ⟨w, hw⟩ := P3.1 hs
      rw [hw]; simp
  have key : ∀ᶠ v in cofinite, (∑ᶠ w ∈ {w | und C.le w = v ∧ (SymplecticTransfer.qv w : ℝ) = (SymplecticTransfer.qv v : ℝ)}, g w) = Gf v * (1 + cx η v) := by
    filter_upwards [sign C, eventually_forall_mem_placesOver C.le hg] with v hs hgv
    rcases hs with ⟨e, w₁, w₂, ne, e', hf⟩ | ⟨e, w₀, e', hf⟩
    · have hS' : {w | und C.le w = v ∧ (SymplecticTransfer.qv w : ℝ) = (SymplecticTransfer.qv v : ℝ)} = (({w₁, w₂} : Finset (AutomorphicTensorProduct.Pl k')) : Set (AutomorphicTensorProduct.Pl k')) := by
        ext w
        simp only [Set.mem_ofPred_eq, Finset.mem_coe]
        rw [← e']
        constructor
        · rintro ⟨a, -⟩; exact BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.2 a
        · intro m
          have a := BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 m
          refine ⟨a, ?_⟩
          have := qp w
          rw [hf w m, pow_one, a] at this
          exact_mod_cast this
      change ∑ᶠ (w) (_ : w ∈ {w | und C.le w = v ∧ (SymplecticTransfer.qv w : ℝ) = (SymplecticTransfer.qv v : ℝ)}), g w = _
      rw [hS', finsum_mem_coe_finset, Finset.sum_pair ne]
      have a₁ : w₁ ∈ ov C.le v := by rw [e']; simp
      have a₂ : w₂ ∈ ov C.le v := by rw [e']; simp
      rw [hgv w₁ a₁ (hf _ a₁), hgv w₂ a₂ (hf _ a₂), BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 a₁, BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 a₂, e]
      ring
    · have hS' : {w | und C.le w = v ∧ (SymplecticTransfer.qv w : ℝ) = (SymplecticTransfer.qv v : ℝ)} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨a, b⟩
        have m : w ∈ ov C.le v := BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.2 a
        rw [e', Finset.mem_singleton] at m
        obtain rfl := m
        have := qp w
        rw [hf, a] at this
        have h3 : (SymplecticTransfer.qv w : ℝ) = (SymplecticTransfer.qv v : ℝ) ^ 2 := by exact_mod_cast this
        have h2 := q2 v
        rw [b] at h3
        nlinarith
      change ∑ᶠ (w) (_ : w ∈ {w | und C.le w = v ∧ (SymplecticTransfer.qv w : ℝ) = (SymplecticTransfer.qv v : ℝ)}), g w = _
      rw [hS', finsum_mem_empty, e]
      ring
  have E := m8 (AutomorphicTensorProduct.Pl k') (fun w => (SymplecticTransfer.qv w : ℝ)) (und C.le) g 2 m (Pk k').1 bg hq exists_place_above₆
  exact ⟨fun h => m1 _ _ _ key (E.1 h), fun h => E.2 (m1 _ _ _ (key.mono fun v e => e.symm) h)⟩
theorem lift (A' : Isob k') (u : AutomorphicTensorProduct.Unit A') : ∃ A : Multiset (UC k'), ∀ w, saI A w = satI A' w := by
  induction A' using Multiset.induction_on with
  | empty => exact ⟨0, fun w => by simp [saI, satI]⟩
  | cons a t ih =>
    obtain ⟨T, hT⟩ := ih fun π m => u π (Multiset.mem_cons_of_mem m)
    refine ⟨(⟨a.1, a.2, u a (Multiset.mem_cons_self a t)⟩ : UC k') ::ₘ T, fun w => ?_⟩
    have := hT w
    simp only [saI, satI] at this ⊢
    rw [Multiset.cons_bind, Multiset.cons_bind, this]
    rfl
theorem bc1 (hb : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (P : TemperedTraceOrthogonality) (M : DirichletMeanRules₂) (Pk : PlK) [IsCMField k'] (hF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) (C : CycExt k k' 2 s σ η)
    {ρ : UC k} (h : Tm {ρ}) (h1 : HasPlaceMean (fun v => tr {ρ} v * conj (tr {ρ} v) * (1 + cx η v)) 1) :
    ∃ ρ' : UC k', ∀ᶠ w in cofinite, sa ρ' w = (sa ρ (und C.le w)).map (· ^ fd C.le w) := by
  obtain ⟨A', uA, W⟩ := hb k k' C.le hF (Or.inr inferInstance) {(⟨ρ.1, ρ.2.1⟩ : CF k)}
    (fun π m => by rw [Multiset.mem_singleton.1 m]; exact ρ.2.2)
  obtain ⟨A, hA⟩ := lift A' uA
  have W' : ∀ᶠ w in cofinite, saI A w = (sa ρ (und C.le w)).map (· ^ fd C.le w) := W.mono fun w e => by
    rw [hA, e]
    simp [satI, sa]
  have un : ∀ᶠ w in cofinite, ∀ x ∈ saI A w, ‖x‖ = 1 := by
    filter_upwards [W', eventually_cofinite_under₄ C.le (tempered_singleton_iff.1 h)] with w a b x hx
    rw [a] at hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    rw [norm_pow, b y hy, one_pow]
  have tA : Tm A := un
  have bA : ∀ᶠ w in cofinite, ‖tr A w‖ ≤ (ρ.1.1 : ℝ) := by
    filter_upwards [W', un, eventually_cofinite_under₄ C.le (card_sa Pk ρ)] with w a b c
    refine (norm_sum_le_card_of_norm_eq_one₃ _ b).trans ?_
    rw [a, Multiset.card_map, c]
  have bg : Bdd fun w => tr A w * conj (tr A w) := ⟨(ρ.1.1 : ℝ) * ρ.1.1, by
    filter_upwards [bA] with w a
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul a a (norm_nonneg _) (Nat.cast_nonneg _)⟩
  have hI := P k' A A tA tA
  have hg : ∀ᶠ w in cofinite, fd C.le w = 1 →
      tr A w * conj (tr A w) = (fun v => tr {ρ} v * conj (tr {ρ} v)) (und C.le w) := by
    filter_upwards [W'] with w a f
    have e : tr A w = tr {ρ} (und C.le w) := by
      rw [tr_one, tr, a]
      simp only [f, pow_one, Multiset.map_id']
    simp only [e]
  have e1 := (mean_up M Pk C _ (fun v => tr {ρ} v * conj (tr {ρ} v)) _ bg hg).1 hI
  have e2 : (pr A A : ℂ) = 1 := (M _ _ (Pk k).1).2.2.2.2.1 _ _ _ e1 h1
  have e3 : pr A A = 1 := by exact_mod_cast e2
  obtain ⟨a, rfl⟩ := singleton_of_pairing_self_eq_one A e3
  exact ⟨a, W'.mono fun w e => by simpa [saI] using e⟩
theorem sum_tw (t : Multiset ℂ) (c : ℂ) : (t.map (c * ·)).sum = c * t.sum := by
  rw [Multiset.sum_map_mul_left, Multiset.map_id']
theorem sum_inv (t : Multiset ℂ) (h : ∀ a ∈ t, ‖a‖ = 1) : (t.map (·⁻¹)).sum = conj t.sum := by
  rw [map_multiset_sum]
  exact congrArg _ (Multiset.map_congr rfl fun a m => Complex.inv_eq_conj (h a m))
theorem sd_iff (P : TemperedTraceOrthogonality) (M : DirichletMeanRules₂) (Pk : PlK) (C : CycExt k k' 2 s σ η) {ρ R D X : UC k} {ρ' : UC k'} {χ : Hecke k}
    (h : Tm {ρ}) (hR : Tm {R}) (hD : Tm {D}) (hX : Tm {X})
    (eR : ∀ᶠ v in cofinite, sa R v = (sa ρ v).map (cx χ v * ·)) (eD : ∀ᶠ v in cofinite, sa D v = (sa ρ v).map (·⁻¹))
    (eX : ∀ᶠ v in cofinite, sa X v = (sa R v).map (cx η v * ·)) (ne : X ≠ D)
    (h1 : HasPlaceMean (fun v => tr {ρ} v * conj (tr {ρ} v) * (1 + cx η v)) 1)
    (e' : ∀ᶠ w in cofinite, sa ρ' w = (sa ρ (und C.le w)).map (· ^ fd C.le w)) :
    IsTwistedSelfDual ρ' (fun w => cx χ (und C.le w) ^ fd C.le w) ↔ IsTwistedSelfDual ρ (cx χ) := by
  constructor
  · intro S
    have S' : ∀ᶠ w in cofinite, (sa ρ' w).map ((cx χ (und C.le w) ^ fd C.le w) * ·) = (sa ρ' w).map (·⁻¹) := S
    obtain ⟨m1, m2, -, -, m5, -, -, -⟩ := M _ _ (Pk k).1
    have sp : ∀ᶠ v in cofinite, cx η v = 1 → sa R v = sa D v := by
      filter_upwards [sign C, eventually_forall_mem_placesOver C.le (e'.and S'), eR, eD] with v hs hw a b e
      rcases hs with ⟨-, w₁, w₂, -, e2, hf⟩ | ⟨e1, -⟩
      · have m : w₁ ∈ ov C.le v := by rw [e2]; simp
        obtain ⟨x, y⟩ := hw w₁ m
        have f := hf w₁ m
        have u := BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 m
        simp only [f, u, pow_one, Multiset.map_id'] at x y
        rw [x] at y
        rw [a, b, y]
      · rw [e1] at e; norm_num at e
    have hT := ip2 P hR hD
    have hψ : HasPlaceMean (fun v => cx η v * (tr {R} v * conj (tr {D} v))) 0 := by
      have := ip2 P hX hD
      rw [if_neg ne] at this
      refine m1 _ _ _ ?_ this
      filter_upwards [eX] with v a
      rw [tr_one X, a, sum_tw, tr_one R, mul_assoc]
    have bT : ∀ᶠ v in cofinite, ‖tr {R} v * conj (tr {D} v)‖ ≤ (R.1.1 : ℝ) * D.1.1 := by
      filter_upwards [tr_bd Pk hR, tr_bd Pk hD] with v a b
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul a b (norm_nonneg _) (Nat.cast_nonneg _)
    have bψ : Bdd fun v => cx η v * (tr {R} v * conj (tr {D} v)) := ⟨(R.1.1 : ℝ) * D.1.1, by
      filter_upwards [bT, sign' C] with v a b
      have : ‖cx η v‖ = 1 := by rcases b with b | b <;> simp [b]
      rw [norm_mul, this, one_mul]
      exact a⟩
    have hs := m2 _ _ _ _ ⟨_, bT⟩ bψ hT hψ
    have hc : HasPlaceMean (fun v => tr {R} v * conj (tr {D} v) + cx η v * (tr {R} v * conj (tr {D} v))) 1 := by
      refine m1 _ _ _ ?_ h1
      filter_upwards [sign' C, sp, eD, tempered_singleton_iff.1 h] with v s p d n
      rcases s with s | s
      · have e1 := p s
        have e2 : tr {D} v = conj (tr {ρ} v) := by rw [tr_one, d, sum_inv _ n, tr_one]
        have e3 : tr {R} v = tr {D} v := by rw [tr_one, tr_one, e1]
        rw [e3, e2, s, Complex.conj_conj]
        ring
      · rw [s]; ring
    have e := m5 _ _ _ hs hc
    have eRD : R = D := by
      by_contra c
      rw [if_neg c] at e
      simp at e
    subst eRD
    filter_upwards [eR, eD] with v a b
    exact a.symm.trans b
  · intro S
    have S' : ∀ᶠ v in cofinite, (sa ρ v).map (cx χ v * ·) = (sa ρ v).map (·⁻¹) := S
    show ∀ᶠ w in cofinite, (sa ρ' w).map ((cx χ (und C.le w) ^ fd C.le w) * ·) = (sa ρ' w).map (·⁻¹)
    filter_upwards [e', eventually_cofinite_under₄ C.le S'] with w a b
    have := congrArg (Multiset.map (· ^ fd C.le w)) b
    rw [Multiset.map_map, Multiset.map_map] at this
    rw [a, Multiset.map_map, Multiset.map_map]
    convert this using 2
    · simp [mul_pow]
    · simp
end CyclicBaseChange.A.QuadraticCMBaseChange
end
end
