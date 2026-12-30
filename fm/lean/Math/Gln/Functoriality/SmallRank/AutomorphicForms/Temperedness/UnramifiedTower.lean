import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.MaassBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.PrincipalSeriesQuadraticStep
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Cuspidality
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.SplitLocalIdentities
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.RamanujanFromBaseChange
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
theorem up_unr (I : In) (F : Fl) (bt : BaseChangeAlongTowers) (tm : Term) (kp : Keep) (dw : WildClassBreaks) (c₀ M N : ℕ)
    (wy : ∀ (k : Fld) [NumberField k] [IsCMField k], Base k → (∀ v : AutomorphicTensorProduct.Pl k, Small M v → Split v) →
      ∀ (w : AutomorphicTensorProduct.Pl k) (a : Cl (ptV k w)), Split w → Cu a → dm a ≤ c₀ → ∃ (Q : CF k) (Y : Isob k) (z : ℂ) (R : _), Q.rk = N ∧
      Q.f.Unitary ∧ Unit Y ∧ IsWeakTensorProduct₂ (dualI {Q}) {Q} Y ∧ supp (localComponentClass Q.f w) = tw (nu _ z) a ::ₘ R ∧ PS R)
    {k : Fld} [NumberField k] [IsCMField k] (R : Finset (AutomorphicTensorProduct.Pl k)) (A : Isob k) (fk : FiniteDimensional ℚ k) (gk : GalOver k k)
    (B : Base k) (sm : ∀ v : AutomorphicTensorProduct.Pl k, Small M v → Split v) (u : Unit A) (rA : rank A ≤ c₀) (sR : ∀ v ∈ R, Split v) :
    Up R ∅ k A fun _ _ _ D => UnrS D := by
  obtain ⟨k₂, _, _, h, A₂, a1, a2, a3, a4, a5, a6, a7⟩ := loop I bt tm kp dw c₀ M N wy (R.sup (fun v => mu (isobaricSupport A v)) + 1)
    k R ∅ k A B sm u rA sR (Finset.disjoint_empty_right _) (fun v m => by simp at m) fk gk
    fun v m => .inr (Nat.lt_succ_of_le (Finset.le_sup (f := fun v => mu (isobaricSupport A v)) m))
  have g := (towerF _ k k₂ a2).2.2.2
  refine up_trans I a2 fk gk a3 a4 a6 (kill I F k₂ a1 (ovF h R) (ovF h ∅) (k ⊔ k₂) A₂ a5 ?_ ?_ ?_
    inferInstance (g.1 k₂ k le_rfl inferInstance fk gk a3).1 ?_)
  · exact fun w m => split_of_split_placeBelow h w (sR _ (mem_placesOver_finset_iff.1 m))
  · exact Finset.disjoint_left.2 fun w _ b => by simpa using mem_placesOver_finset_iff.1 b
  · exact fun w m => by simpa using mem_placesOver_finset_iff.1 m
  · exact fun w m => a7 w (mem_placesOver_finset_iff.1 m)
theorem principalSeriesOverTower_of_core (C : Core) (O : TensorProductIngredients) : PrincipalSeriesOverTower := fun k _ _ Bk A R uA => by
  have I := C.gl
  have F := O.fl
  obtain ⟨M, N, wy⟩ := wildClassAuxiliaryPair_holds C.gl O.gb O.te (w2' C O) O.tens O.ct O.b7u (TensorLocalData.exactOf C.gl segment_irreducible_product_holds (segment_global_statement_of_inputs C.gl)) (sameType_of C.gl)
    (archimedean_jpss_data_exists_arch_factor_unique C.gl) (rank A)
  have gal : ∀ (K : Fld) [NumberField K], GalOver K K := fun K _ =>
    ⟨le_rfl, fun g hg x hx => (Gal K).mul_mem ((Gal K).mul_mem hg hx) ((Gal K).inv_mem hg)⟩
  obtain ⟨k₁, _, _, s, σ, ξ, Cy, ok, -, hB, -⟩ := F.quad k k (R ∪ (small_fin k M).toFinset) ∅ Bk.1 inferInstance (gal k)
  have T1 : Tower (ovr (↑R : Set (AutomorphicTensorProduct.Pl k))) k k₁ := Tower.step k k k₁ 2 s σ ξ Cy (Tower.refl k) Nat.prime_two ok.1 fun v => by
    by_cases hv : v ∈ R
    · exact .inr (.inl (hB v (Finset.mem_union_left _ hv)).1)
    · exact (ok.2 v).elim .inl fun u => .inr (.inr ⟨u, disjoint_ovr_singleton_of_notMem (by simpa using hv)⟩)
  obtain ⟨A₁, u₁, e₁, -⟩ := I.bc k k₁ 2 s σ ξ Cy Nat.prime_two Bk.1 ok.1 A uA
  have B₁ : Base k₁ := (towerF _ k k₁ T1).2.2.2.2 Bk
  obtain ⟨k', _, _, h, A', a1, a2, -, -, a5, a6, a7⟩ := up_unr I F O.bct O.term O.keep O.dw _ M N wy (ovF Cy.le R) A₁ inferInstance
    (gal k₁) B₁ (fun v m => (hB _ (Finset.mem_union_right _ ((small_fin k M).mem_toFinset.2 (small_placeBelow_of_small Cy.le m)))).2 v rfl) u₁
    ((I.wops k k₁ Cy.le A A A₁ A₁).2 e₁).2.1.le (fun v m => (hB _ (Finset.mem_union_left _ (mem_placesOver_finset_iff.1 m))).2 v rfl)
  have e : ovr (↑(ovF Cy.le R ∪ ∅) : Set (AutomorphicTensorProduct.Pl k₁)) = ovr (↑R : Set (AutomorphicTensorProduct.Pl k)) := by simpa [ovF] using ovr_ovF_union_eq Cy.le R ∅
  rw [e] at a2
  have T := (towerF _ k k₁ T1).2.1 k' a2
  refine ⟨k', inferInstance, inferInstance, Cy.le.trans h, A', (towerF _ k k' T).2.2.2.2 Bk, T, a5,
    ((I.wops k k₁ Cy.le A A A₁ A₁).2 e₁).2.2.2.2.2 k' h A' a6, fun w m => ?_⟩
  have m' : und Cy.le (und h w) ∈ R := by rw [← AutomorphicTensorProduct.placeUnder_trans]; exact m
  exact ⟨split_of_split_placeBelow h w ((hB _ (Finset.mem_union_left _ m')).2 _ rfl), a7 w (mem_placesOver_finset_iff.2 m')⟩
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
def UUm (k k' : Fld) : Prop := ∀ [NumberField k] [IsCMField k] [NumberField k'], IsUnramifiedCMField k → ∀ (h : k ≤ k') (A : Isob k) (A' : Isob k'),
  Unit A → Unit A' → WBC h A A' → ∀ w, (∀ c ∈ isobaricSupport A (und h w), Ex c 0) → ∀ c ∈ isobaricSupport A' w, Ex c 0
theorem unitary_unramified_step_of_tower (I : In) (F : Fl) {B : Set (Ideal Zb)} {k k' : Fld} (t : Tower B k k') : UUm k k' := by
  induction t with
  | refl =>
    intro _ _ _ hk h A A' hA hA' w0 w
    have e0 : A = A' := I.smo k A A' hA hA' (w0.mono fun w e => by
      have e' : und h w = w := AutomorphicTensorProduct.placeUnder_refl₃ w
      rw [e, e', fd_refl h w]; simp)
    subst e0
    have e : und h w = w := AutomorphicTensorProduct.placeUnder_refl₃ w
    rw [e]; exact id
  | @step k₁ k₂ i1 i2 i3 i4 d s σ η C t hd hu hv ih =>
    intro _ _ _ hk h A A2 hA hA2 w0 w hx
    have h1 : k ≤ k₁ := (F.tower _ _ _ t).1
    have hk1 : IsUnramifiedCMField k₁ := (baseChange_of_tower I F t hk).1
    obtain ⟨A1, hA1, w1⟩ := ((baseChange_of_tower I F t hk).2 h1).2.1 A hA
    obtain ⟨A3, hA3, w13, x13⟩ := I.bc k₁ k₂ d s σ η C hd hk1 hu A1 hA1
    have e : A3 = A2 := I.smo k₂ A3 A2 hA3 hA2
      (((isWeakBaseChange_trans I h1 C.le w1 w13).and w0).mono fun w ⟨a, b⟩ => a.trans b.symm)
    subst e
    obtain ⟨v1, hv1⟩ : ∃ v1, und C.le w = v1 := ⟨_, rfl⟩
    have hund : und h w = und h1 v1 := by rw [← hv1]; exact AutomorphicTensorProduct.placeUnder_trans h1 C.le w
    rw [hund] at hx
    have g1 := ih hk h1 A A1 hA hA1 w1 v1 hx
    by_cases hs : SplitIn C.le v1
    · obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn F.places C hd hv1 hs
      rw [x13 v1 w e he]
      intro c hc
      obtain ⟨a, ma, rfl⟩ := Multiset.mem_map.1 hc
      exact hasCentralExponent_pull (TP_of_split_place F.places C hd hv1 hs he).symm (cuspidal_isobaricSupport I A1 v1 a ma).pos (g1 a ma)
    · obtain ⟨w', hw'⟩ := (not_splitIn_iff_placesOver_eq_singleton F.places C hd v1).1 hs
      have hw1 : BaseChangeAndInduction.ov C.le v1 = {w} := by
        have : w ∈ BaseChangeAndInduction.ov C.le v1 := AutomorphicTensorProduct.mem_placesOver₅.2 hv1
        rw [hw', Finset.mem_singleton] at this; rw [hw', this]
      obtain ⟨Bf, hB1, hB2, hB3, hB4, hB5⟩ := I.locBC2 k₁ k₂ d s σ η C hd hk1 hu v1 w hw1
      rw [hB1 A1 A3 hA1 hA3 w13]
      intro c hc
      obtain ⟨a, ma, mb⟩ := Multiset.mem_bind.1 hc
      exact ex_one_iff.2 ((hB5 a (cuspidal_isobaricSupport I A1 v1 a ma)).1 (ex_one_iff.1 (g1 a ma)) c mb)
theorem unitary_sum_reaches_unramified (C : Core) (O : TensorProductIngredients) : UpU := fun k _ _ hk B k' _ h A A' w t hA hA' w0 =>
  unitary_unramified_step_of_tower C.gl O.fl t hk h A A' hA hA' w0 w
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
theorem allUnitaryChars_of_unramified {x : Pt} {S : Multiset (Cl x)} (u : UnrS S) (e : ∀ c ∈ S, Ex c 0) : AllUnitaryChars S := fun c m => by
  obtain ⟨z, rfl⟩ := u c m
  refine ⟨nu x z, nu_cont z, fun a => ?_, rfl⟩
  have := ex_one_iff.1 (e _ m) a
  rwa [centralChar_charClass (nu_cont z)] at this
variable {k : Fld} [NumberField k]
theorem sat_ne (I : In) {ρ : CF k} {v : AutomorphicTensorProduct.Pl k} (s : (ρ.f.loc v).Sph) {α : ℂ} (hα : α ∈ sat (ρ.f.loc v)) : α ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hs, -, -, -⟩ := I.glob k ρ.rk ρ.f v ρ.2
  obtain ⟨-, Z, hZ, -⟩ := hs s
  rw [hZ] at hα
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hα
  intro e
  have q0 : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [one_lt_q v])
  exact q0 ((Complex.cpow_eq_zero_iff _ _).1 e).1
variable [IsCMField k]
theorem pow_P (I : In) (t : AutomorphicTensorProduct.T1) (hk : Base k) (A : Isob k) (uA : Unit A) (w₀ : AutomorphicTensorProduct.Pl k) (pA : AllUnitaryChars (isobaricSupport A w₀)) (j : ℕ) :
    ∃ P, Unit P ∧ AllUnitaryChars (isobaricSupport P w₀) ∧ ∀ w, SphI A w → SphI A (cv w) → SphI P w ∧ ∀ α ∈ satI A w, α ^ (j + 1) ∈ satI P w := by
  induction j with
  | zero => exact ⟨A, uA, pA, fun w a _ => ⟨a, fun α m => by simpa using m⟩⟩
  | succ j ih =>
    obtain ⟨P, uP, pP, sP⟩ := ih
    obtain ⟨B, -, hs, -⟩ := t k P A hk uP uA
    have key : ∀ w, SphI A w → SphI A (cv w) → SphI B w ∧ satI B w = tens (satI P w) (satI A w) := fun w a b =>
      hs w (fun π m => (Multiset.mem_add.1 m).elim ((sP (cv w) b (by rwa [conjPlace_conjPlace₂])).1 π) (b π)) (sP w a b).1 a
    have W : IsWeakTensorProduct₂ P A B := by
      filter_upwards [sph_ev I A, (Function.Involutive.injective conjPlace_conjPlace₂).tendsto_cofinite.eventually (sph_ev I A)] with w a b
      exact (key w a b).2
    obtain ⟨uB, pB⟩ := b70 I k w₀ P A B uP uA pP pA W
    refine ⟨B, uB, pB, fun w a b => ⟨(key w a b).1, fun α m => ?_⟩⟩
    rw [(key w a b).2, pow_succ]
    exact Multiset.mem_bind.2 ⟨_, (sP w a b).2 α m, Multiset.mem_map_of_mem _ m⟩
theorem norm_satake_eq_one_of_allUnitaryChars (I : In) (t : AutomorphicTensorProduct.T1) (hk : Base k) (A : Isob k) (uA : Unit A) (w₀ : AutomorphicTensorProduct.Pl k) (pA : AllUnitaryChars (isobaricSupport A w₀)) (w : AutomorphicTensorProduct.Pl k)
    (a : SphI A w) (b : SphI A (cv w)) (α : ℂ) (m : α ∈ satI A w) : ‖α‖ = 1 := by
  have key : ∀ j : ℕ, ‖α‖ ^ (2 * j) < SymplecticTransfer.qv w ∧ ‖α⁻¹‖ ^ (2 * j) < SymplecticTransfer.qv w := fun j => by
    rcases j with _ | j
    · simpa using one_lt_q w
    obtain ⟨P, uP, -, sP⟩ := pow_P I t hk A uA w₀ pA j
    obtain ⟨s, p⟩ := sP w a b
    obtain ⟨ρ, hρ, hm⟩ := Multiset.mem_bind.1 (p α m)
    have := ((I.exp k ρ.rk ρ.f w ρ.2 (uP ρ hρ)).1 (s ρ hρ)).1 _ hm
    rw [norm_pow, ← inv_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm (j + 1)] at this
    exact this
  have ne : α ≠ 0 := by
    obtain ⟨ρ, hρ, hm⟩ := Multiset.mem_bind.1 m
    exact sat_ne I (a ρ hρ) hm
  have c := le_one_of_pow fun j => (key j).1
  have d := le_one_of_pow fun j => (key j).2
  rw [norm_inv] at d
  exact le_antisymm c ((inv_le_one₀ (norm_pos_iff.2 ne)).1 d)
omit [IsCMField k] in
theorem unitary_unramified_over_tower (C : Core) (O : TensorProductIngredients) (t : AutomorphicTensorProduct.T1) : TemperedOfUnitarySupport := fun k _ _ Bk π uπ ⟨v, hv⟩ => by
  have I := C.gl
  have uπ' : Unit ({π} : Isob k) := unit_one.2 uπ
  obtain ⟨k', _, _, h, A', B', T, uA', e, hR⟩ := principalSeriesOverTower_of_core C O k Bk {π} {v} uπ'
  obtain ⟨w₀, hw₀⟩ := AutomorphicTensorProduct.exists_placeUnder_eq h v
  have sup : isobaricSupport ({π} : Isob k) v = supp (localComponentClass π.f v) := by simp [isobaricSupport]
  have ex : ∀ c ∈ isobaricSupport A' w₀, Ex c 0 := unitary_sum_reaches_unramified C O k Bk.1 _ k' h {π} A' w₀ T uπ' uA' e (by rw [hw₀, sup]; exact hv)
  have pA : AllUnitaryChars (isobaricSupport A' w₀) := allUnitaryChars_of_unramified (hR w₀ (by simp [hw₀])).2 ex
  have G : ∀ᶠ w in cofinite, SphI A' w ∧ SphI A' (cv w) ∧ satI A' w = (satI {π} (und h w)).map (· ^ fd h w) :=
    (sph_ev I A').and (((Function.Involutive.injective conjPlace_conjPlace₂).tendsto_cofinite.eventually (sph_ev I A')).and e)
  refine Filter.eventually_cofinite.2 (((Filter.eventually_cofinite.1 G).image (und h)).union
    (Filter.eventually_cofinite.1 (sph_ev I ({π} : Isob k)))|>.subset fun u hu => ?_)
  by_contra c
  simp only [Set.mem_union, not_or] at c
  have su : SphI ({π} : Isob k) u := not_not.1 c.2
  obtain ⟨w, rfl⟩ := AutomorphicTensorProduct.exists_placeUnder_eq h u
  have gw : SphI A' w ∧ SphI A' (cv w) ∧ satI A' w = (satI {π} (und h w)).map (· ^ fd h w) := by
    by_contra g
    exact c.1 ⟨w, g, rfl⟩
  refine hu ⟨su, fun α m => ?_⟩
  have := norm_satake_eq_one_of_allUnitaryChars I t B' A' uA' w₀ pA w gw.1 gw.2.1 (α ^ fd h w) (by rw [gw.2.2]; exact Multiset.mem_map_of_mem _ m)
  rw [norm_pow] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (AutomorphicTensorProduct.fd_pos h w).ne').1 this
end CMBaseChange
end
end
