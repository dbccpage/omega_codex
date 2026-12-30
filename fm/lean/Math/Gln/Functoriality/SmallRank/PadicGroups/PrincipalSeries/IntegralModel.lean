import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalCoefficientSystems
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.CompositeField
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.HermitianMatricesLocalRing
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionRamification
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CongruenceSubgroupCharacter
import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.AlgebraicModularForms
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)
open TensorProductLifting.W (Near chi)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

theorem n0_of {x : Pt} {φ : WeilDeligneTheory.Par x} (h : ((SymmetricPowerDeduction.Loc.sup φ).map Prod.fst).Nodup) : ∀ a ∈ φ, a.1.2 = 0 := by
  intro a ha
  obtain ⟨φ, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [SymmetricPowerDeduction.Loc.sup, Multiset.cons_bind, Multiset.map_add, Multiset.nodup_add, Multiset.map_map] at h
  have := h.1
  change (Multiset.map (fun _ => (WeilDeligneTheory.locOf x).cu a.1) (Multiset.range (a.1.2 + 1))).Nodup at this
  rw [Multiset.map_const', Multiset.card_range, Multiset.nodup_iff_count_le_one] at this
  have := this ((WeilDeligneTheory.locOf x).cu a.1)
  rw [Multiset.count_replicate_self] at this
  omega

theorem not_nodup {x : Pt} {φ : WeilDeligneTheory.Par x} (h0 : φ ≠ 0) {m : ℕ} (hm : 1 < m) :
    ¬ ((SymmetricPowerDeduction.Loc.sup (∑ i ∈ Finset.range m, SymmetricPowerDeduction.Loc.shift (i : ℝ) φ)).map Prod.fst).Nodup := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  have : ∀ t : ℝ, (WeilDeligneTheory.locOf x).cu a.1 ∈ (SymmetricPowerDeduction.Loc.sup (SymmetricPowerDeduction.Loc.shift t φ)).map Prod.fst := fun t => by
    simp only [SymmetricPowerDeduction.Loc.sup, SymmetricPowerDeduction.Loc.shift, Multiset.mem_map, Multiset.mem_bind]
    exact ⟨_, ⟨_, ⟨a, ha, rfl⟩, 0, Multiset.mem_range.2 (Nat.succ_pos _), rfl⟩, rfl⟩
  intro h
  rw [Finset.sum_range_succ, Finset.sum_range_succ, SymmetricPowerDeduction.Loc.sup, Multiset.add_bind, Multiset.add_bind,
    Multiset.map_add, Multiset.map_add, Multiset.nodup_add] at h
  exact Multiset.disjoint_left.1 h.2.2 (Multiset.mem_add.2 (.inr (this _))) (this _)

section loc
variable {E : Type} [Field E] [NumberField E] {w u : Pl E} {n : ℕ}
theorem Spread.iso {σ σ' : Rp (AutomorphicComparison.GLv (Fin n) w)} (h : Spread σ) (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') : Spread σ' := by
  obtain ⟨p, ψ, β, S, y, y0, h⟩ := h
  obtain ⟨e, he⟩ := e
  exact ⟨p, ψ, β, S, e y, by simpa using y0, fun g hg => by rw [← he, h g hg, map_smul]⟩

theorem norm_le_norm_iff_valuation_le (x y : Ew E w) : ‖x‖ ≤ ‖y‖ ↔ Valued.v x ≤ Valued.v y := Valued.toNormedField.norm_le_iff

theorem spread_c (e : Ew E w ≃+* Ew E u) (he : ∀ x, Valued.v (e x) = Valued.v x) {p ψ β}
    (S : TensorProductLifting.W.Setup (m := n) p ψ β) (σ : Rp (AutomorphicComparison.GLv (Fin n) u)) (y : σ.Y) (y0 : y ≠ 0)
    (h : ∀ g', ∃ g : GL (Fin n) (Ew E w), g'.val = ((g⁻¹).val.map e)ᵀ ∧
      (Near ‖p‖ g → σ.π g' y = chi ψ β g • y)) : Spread σ := by
  have le : ∀ x y, ‖e x‖ ≤ ‖e y‖ ↔ ‖x‖ ≤ ‖y‖ := fun x y => by rw [norm_le_norm_iff_valuation_le, norm_le_norm_iff_valuation_le, he, he]
  have le1 : ∀ x, ‖e x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := fun x => by simpa using le x 1
  have ge1 : ∀ x, 1 ≤ ‖e x‖ ↔ 1 ≤ ‖x‖ := fun x => by simpa using le 1 x
  refine ⟨e p, ψ.compAddMonoidHom e.symm.toAddMonoidHom, fun i => -e (β i), ⟨by simpa using S.p0,
    not_le.1 fun h => not_le.2 S.p1 ((ge1 p).1 h), fun x hx => S.triv _ ((le1 _).1 (by simpa using hx)),
    ?_, fun i => ?_, fun i j hij => ?_⟩, y, y0, fun g' hg => ?_⟩
  · obtain ⟨z, h1, h2⟩ := S.cond
    refine ⟨e z, by simpa using h1, fun y hy => ?_⟩
    obtain ⟨y, rfl⟩ := e.surjective y
    exact (le _ _).2 (h2 y (not_le.1 fun h => not_le.2 hy ((le1 y).2 h)))
  · simpa using (le1 _).2 (S.bd i)
  · have : (-e (β i) - -e (β j)) * e p ^ 2 = e ((β j - β i) * p ^ 2) := by
      rw [map_mul, map_sub, map_pow]; ring
    rw [this]
    exact le_antisymm ((le1 _).2 (S.sep j i hij.symm).le) ((ge1 _).2 (S.sep j i hij.symm).ge)
  · obtain ⟨g, e1, e2⟩ := h g'
    have a : Near ‖p‖ g⁻¹ := fun i j => (le _ _).1 (by
      have := hg j i
      rw [e1] at this
      simpa [Matrix.one_apply, apply_ite e, eq_comm] using this)
    have b : Near ‖p‖ g := by simpa using a.inv (norm_nonneg p) S.p1
    rw [e2 b]
    congr 1
    have c := S.chi_mul b a
    rw [mul_inv_cancel, TensorProductLifting.W.chi_one] at c
    rw [eq_inv_of_mul_eq_one_left c.symm, chi, chi, ← AddChar.map_neg_eq_inv]
    simp [e1, map_sum]
end loc

variable {E : Fld} [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {n : ℕ}
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S)

theorem sn (N : ReducedNormProperties n E B) (φ : E →+* ℂ) (ψ ψ' : B →+* Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ a, ψ (algebraMap E B a) = Matrix.scalar _ (φ a))
    (h' : ∀ a, ψ' (algebraMap E B a) = Matrix.scalar _ (φ a)) :
    ∃ X : GL (Fin n) ℂ, ∀ b, ψ' b * X = X * ψ b := by
  let _ := φ.toAlgebra
  obtain ⟨Ψ, a⟩ := N.cx φ ψ h
  obtain ⟨Ψ', a'⟩ := N.cx φ ψ' h'
  obtain ⟨X, hX⟩ := inner (Ψ.symm.trans Ψ')
  exact ⟨X, fun b => by
    have := hX (Ψ (1 ⊗ₜ b))
    rwa [AlgEquiv.trans_apply, Ψ.symm_apply_apply, a, a', one_smul, one_smul] at this⟩

noncomputable def complexMatrixEmbedding {w : Pl E} (ψ : Spl B n w) (f : Ew E w →+* ℂ) : B →+* Matrix (Fin n) (Fin n) ℂ :=
  (RingHom.mapMatrix f).comp (ψ.toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := E) (A := Ew E w) (B := B)).toRingHom)
theorem complexMatrixEmbedding_algebraMap {w : Pl E} (ψ : Spl B n w) (f : Ew E w →+* ℂ) (a : E) :
    complexMatrixEmbedding ψ f (algebraMap E B a) = Matrix.scalar _ (f (algebraMap E _ a)) := by
  have : (1 : Ew E w) ⊗ₜ[E] algebraMap E B a = algebraMap (Ew E w) _ (algebraMap E _ a) := by
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.TensorProduct.one_def]
  change (ψ (1 ⊗ₜ _)).map f = _
  rw [this, ψ.commutes]
  ext i j
  simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, apply_ite f]
theorem map_splitMatrixComponent_eq_complexMatrixEmbedding {w : Pl E} (ψ : Spl B n w) (f : Ew E w →+* ℂ) (b : unitary B) :
    (Matrix.GeneralLinearGroup.map f (splitPlaceProjection C ψ (jG B C b))).val = complexMatrixEmbedding ψ f b := rfl

variable (T : Finset (Pl E)) (hT : ∀ w ∈ T, w ∉ S) (p : ∀ w, Ew E w) (hp : ∀ w ∈ T, ‖p w‖ < 1)
noncomputable def CongruenceLevelSubgroup₂ : Subgroup (FiniteAdelicUnitaryGroup₄ B C) where
  carrier := {g | g ∈ Z.F.K ∧ ∀ w hw, Near ‖p w‖ (splitPlaceProjection C (Z.F.ψ w (hT w hw)) g)}
  one_mem' := ⟨one_mem _, fun w hw i j => by simp⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun w hw => by
    rw [map_mul]; exact (a.2 w hw).mul (norm_nonneg _) (hp w hw).le (b.2 w hw)⟩
  inv_mem' a := ⟨inv_mem a.1, fun w hw => by
    rw [map_inv]; exact (a.2 w hw).inv (norm_nonneg _) (hp w hw)⟩

theorem near_cont {w : Pl E} (ψ : Spl B n w) (i j) (H : FrameFacts Z.F) :
    Continuous fun g : FiniteAdelicUnitaryGroup₄ B C => ‖((splitPlaceProjection C ψ g).val - 1) i j‖ :=
  (((Units.continuous_val.comp (H.continuous_splitMatrixComponent ψ)).sub continuous_const).matrix_elem i j).norm

theorem Kl_cpt : IsCompact (CongruenceLevelSubgroup₂ Z T hT p hp : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
  refine Z.H.K_cpt.inter_right (t := {g | ∀ w hw, Near ‖p w‖ (splitPlaceProjection C (Z.F.ψ w (hT w hw)) g)}) ?_
  simp only [Near, Set.setOf_forall]
  exact isClosed_iInter fun w => isClosed_iInter fun hw => isClosed_iInter fun i => isClosed_iInter
    fun j => isClosed_le (near_cont Z _ i j Z.H) continuous_const

include Z in
theorem near_nhd {w : Pl E} (ψ : Spl B n w) {r : ℝ} (hr : 0 < r) : {g : FiniteAdelicUnitaryGroup₄ B C | Near r (splitPlaceProjection C ψ g)} ∈ 𝓝 1 := by
  simp only [Near, Set.setOf_forall, Filter.iInter_mem]
  exact fun i j => (near_cont Z ψ i j Z.H).continuousAt.preimage_mem_nhds (t := Set.Iic r)
    (Iic_mem_nhds (by simpa using hr))

theorem Kl_open (h0 : ∀ w ∈ T, p w ≠ 0) : IsOpen (CongruenceLevelSubgroup₂ Z T hT p hp : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
  have := Z.H.top
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.inter_mem (Z.H.K_open.mem_nhds (one_mem _)) ?_)
  have : {g | ∀ w hw, Near ‖p w‖ (splitPlaceProjection C (Z.F.ψ w (hT w hw)) g)} =
      ⋂ w : T, {g | Near ‖p w‖ (splitPlaceProjection C (Z.F.ψ w (hT w w.2)) g)} := by ext; simp
  exact (congrArg (· ∈ 𝓝 (1 : FiniteAdelicUnitaryGroup₄ B C)) this).mpr
    (Filter.iInter_mem.2 fun w => near_nhd Z _ (norm_pos_iff.2 (h0 _ w.2)))

theorem near_K {w : Pl E} (hw : w ∉ S) (hc : conjPlace E w ≠ w) {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) {g : FiniteAdelicUnitaryGroup₄ B C}
    (hg : g ∈ LocalUnitarySubgroup₂ B C w) (h : Near r (splitPlaceProjection C (Z.F.ψ w hw) g)) : g ∈ Z.F.K := by
  have b : ∀ g : GL (Fin n) (Ew E w), Near r g → SymplecticTransfer.IsIntegralMatrix₃ w g.val := fun g h i j => by
    have : g.val i j = (g.val - 1) i j + (1 : Matrix _ _ _) i j := by simp
    rw [this]
    exact TensorProductLifting.W.norm_add_le_of_le₆ ((h i j).trans hr.le) (by rw [Matrix.one_apply]; split_ifs <;> simp)
  exact (Z.Q.KL (Z.idx w hw hc) g hg).2 (SymplecticTransfer.mem_integralGLSubgroup.2 ⟨b _ h, b _ (h.inv h0 hr)⟩)

theorem iw_eq_one_iff_prG_eq_one {w : Pl E} (ψ : Spl B n w) {g : FiniteAdelicUnitaryGroup₄ B C} : splitPlaceProjection C ψ g = 1 ↔ prG C w g = 1 := by
  refine ⟨fun h => Units.ext (ψ.injective ?_), fun h => by simp [splitPlaceProjection, h]⟩
  rw [Units.val_one, map_one]; exact congrArg Units.val h

set_option maxHeartbeats 800000 in
theorem Kl_small (q : ∀ w, Ew E w) (hq : ∀ w ∈ T, ‖q w‖ < 1) (T₀ : Set (Pl E))
    (h₀ : ∀ w ∈ T₀, w ∈ T ∨ conjPlace E w ∈ T) {N : Set (FiniteAdelicUnitaryGroup₄ B C)} (hN : N ∈ 𝓝 1) :
    ∃ a, 2 ≤ a ∧ ∀ g ∈ Z.F.K, g ∈ TrivialComponentsSubgroup B C T₀ᶜ →
      (∀ w hw, Near ‖q w ^ a‖ (splitPlaceProjection C (Z.F.ψ w (hT w hw)) g)) → g ∈ N := by
  have := Z.H.t2
  have lt : ∀ a, ∀ w ∈ T, ‖q w ^ (a + 2)‖ < 1 := fun a w hw => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hq w hw) (by omega)
  let V : ℕ → Set (FiniteAdelicUnitaryGroup₄ B C) := fun a => CongruenceLevelSubgroup₂ Z T hT (fun w => q w ^ (a + 2)) (lt a) ∩
    ((Z.F.K ⊓ TrivialComponentsSubgroup B C T₀ᶜ : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) : Set (FiniteAdelicUnitaryGroup₄ B C))
  have anti : Antitone V := antitone_nat_of_succ_le fun a g hg => ⟨⟨hg.1.1, fun w hw i j =>
    (hg.1.2 w hw i j).trans (by
      simp only [norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg _) (hq w hw).le (by omega))⟩, hg.2⟩
  have cp : ∀ a, IsCompact (V a) := fun a => (Kl_cpt Z T hT _ _).inter (Z.H.cptA _)
  obtain ⟨a, ha⟩ := CompatibilityTheory.exists_subset_nhds_of_isCompact' (U := N) anti.directed_ge cp
    (fun a => (cp a).isClosed) fun g hg => by
      have : g = 1 := by
        have h := Set.mem_iInter.1 hg
        have b : ∀ w ∈ T, prG C w g = 1 := fun w hw => (iw_eq_one_iff_prG_eq_one (Z.F.ψ w (hT w hw))).1 (Units.ext
          (sub_eq_zero.1 (Matrix.ext fun i j => norm_le_zero_iff.1 (ge_of_tendsto'
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (hq w hw)).comp
              (Filter.tendsto_add_atTop_nat 2)) fun a => by
              simpa using (h a).1.2 w hw i j))))
        refine Z.H.ext_unitaryComponent fun u => ?_
        rw [map_one]
        by_cases hu : u ∈ T₀
        · rcases h₀ u hu with h' | h'
          · exact b u h'
          · have := unitaryComponent_conjPlace_eq_one_of_eq_one Z (b _ h')
            exact (fun v (e : v = u) (h : prG C v g = 1) => (e ▸ h : prG C u g = 1)) _ (cPl_cPl u) this
        · exact mem_trivialComponentsSubgroup_iff.1 (h 0).2.2 u hu
      exact this ▸ hN
  exact ⟨a + 2, by omega, fun g h1 h2 h3 => ha ⟨⟨h1, h3⟩, h1, h2⟩⟩

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)
open TensorProductLifting.W (Near chi)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

variable {k : Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} {l' : ℕ} [Fact l'.Prime] (Z : Setup n B C S) {ι' : Ql l' ≃+* ℂ}
  {c : Coef B n C S l'}

theorem exists_constituent_descent_of_steinberg (hSt : StAt B n S) (hL : Loc k n) (H : ClozelHarrisTaylorBaseChangeAt c ι') (ch : ∀ v w, c.IsCh ι' v w fun _ => 1)
    {Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)} (h1 : Pi.cj (IsCMField.complexConj k).toRingEquiv = Pi.dual)
    (h2 : Pi.Wt (c.wt ι')) (h3 : ∀ w ∈ S, AutomorphicRepresentationsGL.IsSt (Pi.loc w)) (T₀ : Set (Pl k))
    (h4 : ∀ w ∉ T₀, w ∉ S → (Pi.loc w).Sph) : ∃ π, Const (RationalPoints B C) (c.τ ι') π ∧ Same' (ι := ι') π Pi ∧
      HasNonzeroFixedVector (c.τ ι') π (Z.F.K ⊓ TrivialComponentsSubgroup B C T₀ : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) := by
  obtain ⟨π, a1, a2, a3, a4⟩ := H.four Pi h1 h2 fun v hv w hw => by
    have hv' := (c.St_spec v).2 (.inl hv)
    have hw' : w ∈ S := by rcases hw with rfl | rfl; exacts [hv', (Z.D.spl _ hv').2]
    obtain ⟨s, s1, s2⟩ := hSt w hw'
    exact ⟨_, _, s, ch _ _, s1, (hL Pi _).1, (s2 _ (hL Pi w).1.1).2 (h3 w hw')⟩
  exact ⟨π, a1, a3, descend Z hL a1 a2 a3 a4 T₀ h4⟩

theorem up1 (hSt : StAt B n S) (hL : Loc k n) (ch : ∀ v w, c.IsCh ι' v w fun _ => 1) {π Pi}
    (h : IsCuspidalBaseChange c ι' π Pi) {w} (hw : w ∈ S) : AutomorphicRepresentationsGL.IsSt (Pi.loc w) := by
  obtain ⟨s, s1, s2⟩ := hSt w hw
  obtain ⟨σ, a, b⟩ : ∃ σ, Pi.IsLoc w σ ∧ IsUnramifiedTwist s σ := by
    rcases (c.St_spec w).1 hw with h' | h'
    · exact h.2.2.2.2 w h' w (.inl rfl) _ (ch _ _) s s1
    · exact h.2.2.2.2 _ h' w (.inr (cPl_cPl w).symm) _ (ch _ _) s s1
  exact (s2 _ (hL Pi w).1.1).1 ((b.trans (.of_iso ((hL Pi w).2 σ a))).symm)

variable (T : Finset (Pl k)) (hT : ∀ w ∈ T, w ∉ S) (p : ∀ w, Ew k w) (hp : ∀ w ∈ T, ‖p w‖ < 1)
  (ψ : ∀ w, AddChar (Ew k w) ℂ) (β : ∀ w, Fin n → Ew k w) (hs : ∀ w ∈ T, TensorProductLifting.W.Setup (p w) (ψ w) (β w))
noncomputable def congruenceLevelCharacter : CongruenceLevelSubgroup₂ Z T hT p hp →* ℂˣ := MonoidHom.toHomUnits
  { toFun := fun g => ∏ w : T, chi (ψ w) (β w) (splitPlaceProjection C (Z.F.ψ w (hT w w.2)) g)
    map_one' := by simp [TensorProductLifting.W.chi_one]
    map_mul' := fun a b => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun w _ => by
        rw [Subgroup.coe_mul, map_mul, (hs _ w.2).chi_mul (a.2.2 _ w.2) (b.2.2 _ w.2)] }
theorem coe_congruenceLevelCharacter (g) : (congruenceLevelCharacter Z T hT p hp ψ β hs g : ℂ) =
    ∏ w : T, chi (ψ w) (β w) (splitPlaceProjection C (Z.F.ψ w (hT w w.2)) g) := rfl
theorem congruenceLevelCharacter_eq_one (g : CongruenceLevelSubgroup₂ Z T hT p hp) (h : ∀ w ∈ T, prG C w g.1 = 1) : congruenceLevelCharacter Z T hT p hp ψ β hs g = 1 :=
  Units.ext (Finset.prod_eq_one fun w _ => by rw [(iw_eq_one_iff_prG_eq_one _).2 (h _ w.2), TensorProductLifting.W.chi_one])
theorem isOpen_ker_congruenceLevelCharacter : IsOpen {g | congruenceLevelCharacter Z T hT p hp ψ β hs g = 1} := by
  have := Z.H.top
  refine Subgroup.isOpen_of_mem_nhds (congruenceLevelCharacter Z T hT p hp ψ β hs).ker (g := 1) (Filter.mem_of_superset
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (Filter.iInter_mem.2 fun w : T =>
      near_nhd Z (Z.F.ψ w (hT w w.2)) (mul_pos (norm_pos_iff.2 (hs _ w.2).p0)
        (norm_pos_iff.2 (hs _ w.2).p0)))) fun g hg => Units.ext (Finset.prod_eq_one fun w _ => ?_))
  exact (hs _ w.2).small _ fun i => by simpa using Set.mem_iInter.1 hg w i i

variable (hc : ∀ w ∈ T, conjPlace k w ≠ w ∧ conjPlace k w ∉ T) {ι : Type} [Fintype ι] [DecidableEq ι]
  {τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ} {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)}
include hc in
theorem loc_chi (hπ : Const (RationalPoints B C) τ π) {v} (hv : v ∈ π) (v0 : v ≠ 0)
    (h : v ∈ Iso' (act τ) (CongruenceLevelSubgroup₂ Z T hT p hp) (congruenceLevelCharacter Z T hT p hp ψ β hs)) {w} (hw : w ∈ T) {u : Pl k}
    (hu : LocalUnitarySubgroup₂ B C u = LocalUnitarySubgroup₂ B C w) {ψ' : Spl B n u} {σ} (hσ : Comp τ π ψ' σ) : ∃ y ≠ 0, ∀ g ∈ LocalUnitarySubgroup₂ B C w,
      Near ‖p w‖ (splitPlaceProjection C (Z.F.ψ w (hT w hw)) g) →
      σ.π (splitPlaceProjection C ψ' g) y = chi (ψ w) (β w) (splitPlaceProjection C (Z.F.ψ w (hT w hw)) g) • y := by
  have := Z.H.t2
  let i : (CongruenceLevelSubgroup₂ Z T hT p hp ⊓ LocalUnitarySubgroup₂ B C u : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) →* CongruenceLevelSubgroup₂ Z T hT p hp := Subgroup.inclusion inf_le_left
  obtain ⟨φ, -, e⟩ := Z.H.tr hπ hσ (CongruenceLevelSubgroup₂ Z T hT p hp ⊓ LocalUnitarySubgroup₂ B C u) inf_le_right
    ((Kl_cpt Z T hT p hp).inter (Z.H.cptV u) |>.of_isClosed_subset (by
      convert ((Kl_cpt Z T hT p hp).inter (Z.H.cptV u)).isClosed using 1
      ext g; exact ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩) fun g h => ⟨h.1, h.1.1, h.2⟩)
    ((congruenceLevelCharacter Z T hT p hp ψ β hs).comp i) ((isOpen_ker_congruenceLevelCharacter Z T hT p hp ψ β hs).preimage
      (continuous_subtype_val.subtype_mk _)) hv fun g => h (i g)
  obtain ⟨_, ⟨a, -, y, hy, rfl⟩, u0⟩ := ex_ne v0 e
  refine ⟨y, fun e => u0 (by simp [e]), fun g hg hn => ?_⟩
  have one : ∀ w' ∈ T, w' ≠ w → prG C w' g = 1 := fun w' h h' =>
    mem_Gv'.1 hg w' h' fun e => (hc w hw).2 (e ▸ h)
  have : g ∈ CongruenceLevelSubgroup₂ Z T hT p hp := ⟨near_K Z (hT w hw) (hc w hw).1 (norm_nonneg _) (hp w hw) hg hn,
    fun w' hw' => by
      by_cases e : w' = w
      · subst e; exact hn
      · rw [(iw_eq_one_iff_prG_eq_one _).2 (one w' hw' e)]; intro i j; simp⟩
  rw [hy ⟨g, this, hu ▸ hg⟩]
  congr 1
  refine Finset.prod_eq_single (⟨w, hw⟩ : T) (fun w' _ e => ?_) (by simp)
  exact (congrArg _ ((iw_eq_one_iff_prG_eq_one _).2 (one _ w'.2 fun e' => e (Subtype.ext e')))).trans TensorProductLifting.W.chi_one

include hc in
theorem spread_T (hπ : Const (RationalPoints B C) τ π) {v} (hv : v ∈ π) (v0 : v ≠ 0)
    (h : v ∈ Iso' (act τ) (CongruenceLevelSubgroup₂ Z T hT p hp) (congruenceLevelCharacter Z T hT p hp ψ β hs)) {w} (hw : w ∈ T) {σ}
    (hσ : Comp τ π (Z.F.ψ w (hT w hw)) σ) : Spread σ := by
  obtain ⟨y, y0, hy⟩ := loc_chi Z T hT p hp ψ β hs hc hπ hv v0 h hw rfl hσ
  refine ⟨_, _, _, hs w hw, y, y0, fun g hg => ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_mem_Gv_iw_eq Z.H (hc w hw).1 (Z.F.ψ w (hT w hw)) g
  exact hy x hx hg

include hc in
theorem exists_splitting_conjPlace_spread (Ts : SplitPlaceProperties) (hπ : Const (RationalPoints B C) τ π) {v} (hv : v ∈ π) (v0 : v ≠ 0)
    (h : v ∈ Iso' (act τ) (CongruenceLevelSubgroup₂ Z T hT p hp) (congruenceLevelCharacter Z T hT p hp ψ β hs)) {w} (hw : w ∈ T) :
    ∃ ψ' : Spl B n (conjPlace k w), ∀ σ, Comp τ π ψ' σ → Spread σ := by
  obtain ⟨e, he, h'⟩ := Ts n k B C w
  obtain ⟨ψ', h'⟩ := h' (Z.F.ψ w (hT w hw))
  refine ⟨ψ', fun σ hσ => ?_⟩
  obtain ⟨y, y0, hy⟩ := loc_chi Z T hT p hp ψ β hs hc hπ hv v0 h hw (localUnitarySubgroup_conjPlace w) hσ
  refine spread_c e he.1 (hs w hw) σ y y0 fun g' => ?_
  obtain ⟨x, hx, rfl⟩ := exists_mem_Gv_iw_eq Z.H (by rw [cPl_cPl]; exact (hc w hw).1.symm) ψ' g'
  refine ⟨splitPlaceProjection C (Z.F.ψ w (hT w hw)) x, ?_, hy x (localUnitarySubgroup_conjPlace (B := B) (C := C) w ▸ hx)⟩
  rw [← map_inv]
  have : dag B (adc C) ((x⁻¹ : FiniteAdelicUnitaryGroup₄ B C).1 : Ad k ⊗[k] B) = x.1 := Units.mul_inv_eq_one.1 (x⁻¹).2
  exact (congrArg (fun z => ψ' (pr B _ z)) this).symm.trans (h' _)

include hc in
theorem up2 (Tk : DefiniteUnitaryStatements) (hSt : StAt B n S) (hn : n.Prime) (hL : Loc k n)
    (rc : ∀ (x : Pt) (n : ℕ) (σ : Rp (AutomorphicComparison.GLv (Fin n) x.v)), σ.Good → SymmetricPowerDeduction.Loc.parameterDim (AutomorphicRepresentationsGL.rec' x _ σ) = n)
    (H : ClozelHarrisTaylorBaseChangeAt c ι') (ch : ∀ v w, c.IsCh ι' v w fun _ => 1) (T0 : T.Nonempty) {π}
    (hπ : Const (RationalPoints B C) (c.τ ι') π) {v} (hv : v ∈ π) (v0 : v ≠ 0)
    (h : v ∈ Iso' (act (c.τ ι')) (CongruenceLevelSubgroup₂ Z T hT p hp) (congruenceLevelCharacter Z T hT p hp ψ β hs)) :
    (∀ w ∉ T, conjPlace k w ∉ T → ∀ g ∈ Z.F.K ⊓ LocalUnitarySubgroup₂ B C w, act (c.τ ι') g v = v) ∧
    ∃ Pi, Same' (ι := ι') π Pi ∧ Pi.cj (IsCMField.complexConj k).toRingEquiv = Pi.dual ∧ Pi.Wt (c.wt ι') ∧
      (∀ w ∈ S, AutomorphicRepresentationsGL.IsSt (Pi.loc w)) ∧ (∀ w ∉ T, conjPlace k w ∉ T → w ∉ S → (Pi.loc w).Sph) ∧
      ∀ w, w ∈ T ∨ conjPlace k w ∈ T → Spread (Pi.loc w) := by
  have fx : ∀ w ∉ T, conjPlace k w ∉ T → ∀ g ∈ Z.F.K ⊓ LocalUnitarySubgroup₂ B C w, act (c.τ ι') g v = v := fun w a b g hg => by
    have one : ∀ u ∈ T, prG C u g = 1 := fun u hu =>
      mem_Gv'.1 hg.2 u (fun e => a (e ▸ hu)) fun e => b (e ▸ hu)
    have := h ⟨g, hg.1, fun u hu => by rw [(iw_eq_one_iff_prG_eq_one _).2 (one u hu)]; intro i j; simp⟩
    rwa [congruenceLevelCharacter_eq_one Z T hT p hp ψ β hs _ one, Units.val_one, one_smul] at this
  refine ⟨fx, ?_⟩
  rcases H.three π hπ fun u hu => by
      have hu' := (c.St_spec u).2 (.inl hu)
      rw [Z.KD_eq_inf_Gv hu']
      exact ⟨v, hv, v0, fx u (fun a => hT u a hu') fun a => hT _ a (Z.D.spl u hu').2⟩ with
    ⟨Pi, a⟩ | ⟨m, n', m1, e, Pi, a⟩
  · refine ⟨Pi, a.2.1, a.1, a.2.2.1, fun w hw => up1 hSt hL ch a hw,
      fun w h1 h2 h3 => ascend Z hL hπ a h3 ⟨v, hv, v0, fx w h1 h2⟩, ?_⟩
    rintro w (hw | hw)
    · obtain ⟨σ, b1, b2⟩ := a.2.1 w (hT w hw) (hc w hw).1 (Z.F.ψ w (hT w hw))
      exact (spread_T Z T hT p hp ψ β hs hc hπ hv v0 h hw b1).iso ((hL Pi w).2 σ b2)
    · obtain ⟨u, rfl⟩ : ∃ u, w = conjPlace k u := ⟨_, (cPl_cPl w).symm⟩
      rw [cPl_cPl] at hw
      obtain ⟨ψ', h'⟩ := exists_splitting_conjPlace_spread Z T hT p hp ψ β hs hc Tk.spl hπ hv v0 h hw
      obtain ⟨σ, b1, b2⟩ := a.2.1 _ (Z.cS (hT u hw)) (by rw [cPl_cPl]; exact (hc u hw).1.symm) ψ'
      exact (h' σ b1).iso ((hL Pi _).2 σ b2)
  · exfalso
    obtain ⟨w, hw⟩ := T0
    obtain ⟨σ, σ₀, b1, b2, b3⟩ := a.1 w (hT w hw) (hc w hw).1 (Z.F.ψ w (hT w hw))
    obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over k w
    have := Tk.w1.1 (pt w P hP ho) n σ b1.1 (spread_T Z T hT p hp ψ β hs hc hπ hv v0 h hw b1)
    rw [b3 P hP ho] at this
    refine not_nodup (fun z => ?_) m1 this
    have d := rc (pt w P hP ho) n' σ₀ b2.1
    rw [z] at d
    exact hn.ne_zero (by rw [e, ← d]; rfl)

omit [Fact l'.Prime] in
theorem iso_fin {Γ ι : Type} [Group Γ] [TopologicalSpace Γ] [Fintype ι] [DecidableEq ι] {Δ J : Subgroup Γ}
    (τ : Γ →* Matrix ι ι ℂ) (η : J →* ℂˣ)
    (fc : ∃ X : Finset Γ, ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ k ∈ J, x = γ * a * k) :
    FiniteDimensional ℂ (SmoothAlgebraicForms Δ τ ⊓ Iso' (act τ) J η :) := by
  obtain ⟨X, hX⟩ := fc
  let r : (SmoothAlgebraicForms Δ τ ⊓ Iso' (act τ) J η :) →ₗ[ℂ] (X → ι → ℂ) :=
    ⟨⟨fun f a => f.1 a, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine FiniteDimensional.of_injective r ((injective_iff_map_eq_zero r).2 fun f hf => ?_)
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨γ, h1, a, h2, k, h3, rfl⟩ := hX x
  have := congrFun (f.2.2 ⟨k, h3⟩⁻¹) (γ * a * k)
  change τ k⁻¹ *ᵥ f.1 (γ * a * k * k⁻¹) = (η ⟨k, h3⟩⁻¹ : ℂ) • f.1 _ at this
  rw [mul_inv_cancel_right, smoothAlgebraicForms_left_invariant f.2.1 γ h1, show f.1 a = 0 from congrFun hf ⟨a, h2⟩,
    Matrix.mulVec_zero] at this
  exact (smul_eq_zero.1 this.symm).resolve_left (Units.ne_zero _)

include Z in
theorem exists_finset_doubleCoset_reps_of_isOpen {J : Subgroup (FiniteAdelicUnitaryGroup₄ B C)} (h : IsOpen (J : Set (FiniteAdelicUnitaryGroup₄ B C))) :
    ∃ X : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ x, ∃ γ ∈ RationalPoints B C, ∃ a ∈ X, ∃ k ∈ J, x = γ * a * k := by
  have := Z.H.top
  obtain ⟨X, hX⟩ := Z.fc
  obtain ⟨Y, hY⟩ := Z.H.K_cpt.elim_finite_subcover (fun y => (y⁻¹ * ·) ⁻¹' J)
    (fun y => h.preimage (continuous_const.mul continuous_id)) fun y _ => Set.mem_iUnion.2 ⟨y, by simp⟩
  refine ⟨(X ×ˢ Y).image fun q => q.1 * q.2, fun x => ?_⟩
  obtain ⟨γ, h1, a, h2, b, h3, rfl⟩ := hX x
  obtain ⟨y, hy, h4⟩ := Set.mem_iUnion₂.1 (hY h3)
  exact ⟨γ, h1, a * y, Finset.mem_image.2 ⟨(a, y), Finset.mem_product.2 ⟨h2, hy⟩, rfl⟩, _, h4, by group⟩

theorem hecke_inv (i : HeckeOperatorIndex₃ Z.F) (T₀ : Set (Pl k)) (h1 : i.1.1 ∉ T₀) (h2 : conjPlace k i.1.1 ∉ T₀) {V : Type}
    [AddCommMonoid V] (f : FiniteAdelicUnitaryGroup₄ B C → V) (hf : ∀ x, ∀ u ∈ Z.F.K ⊓ TrivialComponentsSubgroup B C T₀, f (x * u) = f x) {u}
    (hu : u ∈ Z.F.K ⊓ TrivialComponentsSubgroup B C T₀) : ∑ j ∈ Z.Q.J i, f (u * j) = ∑ j ∈ Z.Q.J i, f j := by
  have le : LocalUnitarySubgroup₂ B C i.1.1 ≤ TrivialComponentsSubgroup B C T₀ := fun g hg => mem_trivialComponentsSubgroup_iff.2 fun w hw =>
    mem_Gv'.1 hg w (fun e => h1 (e ▸ hw)) fun e => h2 (e ▸ hw)
  obtain ⟨a, ha, b1, b2, -⟩ := Z.H.dec' i.1.1 u
  rw [← reps_perm (Z.Q.reps i) f (fun x y hy => hf x y ⟨hy.1, le hy.2⟩) (u := a) ⟨b2 hu.1, ha⟩]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← hf (a * j) (u * a⁻¹) ⟨Z.F.K.mul_mem hu.1 (Z.F.K.inv_mem (b2 hu.1)),
    (TrivialComponentsSubgroup B C T₀).mul_mem hu.2 ((TrivialComponentsSubgroup B C T₀).inv_mem (le ha))⟩,
    Z.H.cm _ _ (mul_mem ha (Z.J_mem i j hj)) _ b1]
  congr 1; group

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)
open TensorProductLifting.W (Near chi)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

variable {k : Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} {l' : ℕ} [Fact l'.Prime] (Z : Setup n B C S) {ι' : Ql l' ≃+* ℂ}
  {c : Coef B n C S l'} {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)

theorem continuous_highestWeightRep_entry {d : ℕ} {a} {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : IsHighestWeightRep a ξ) {X : Type} [TopologicalSpace X]
    (G : X → GL (Fin n) (Ql l)) (cv : Continuous fun x => (G x).val) (i j) : Continuous fun x =>
      ι.symm (ξ (Matrix.GeneralLinearGroup.map ι.toRingHom (G x)) i j) := by
  obtain ⟨⟨N, P, hP⟩, -⟩ := h
  have : ∀ g : GL (Fin n) (Ql l), ι.symm (ξ (Matrix.GeneralLinearGroup.map ι.toRingHom g) i j) =
      MvPolynomial.eval (fun q : Fin n × Fin n => g.val q.1 q.2)
        (MvPolynomial.map ι.symm.toRingHom (P i j)) / g.val.det ^ N := fun g => by
    rw [eq_div_iff (pow_ne_zero _ g.det_ne_zero)]
    apply ι.injective
    have h1 := hP (Matrix.GeneralLinearGroup.map ι.toRingHom g) i j
    have h2 : ι g.val.det = (Matrix.GeneralLinearGroup.map ι.toRingHom g).val.det :=
      RingHom.map_det ι.toRingHom g.val
    rw [map_mul, map_pow, h2, RingEquiv.apply_symm_apply, h1, MvPolynomial.eval_map]
    refine ((MvPolynomial.eval₂_comp_left ι.toRingHom _ _ _).trans ?_).symm
    rw [show ι.toRingHom.comp ι.symm.toRingHom = RingHom.id ℂ from RingHom.ext ι.apply_symm_apply]
    rfl
  have c1 : Continuous fun x => fun q : Fin n × Fin n => (G x).val q.1 q.2 :=
    continuous_pi fun q => cv.matrix_elem q.1 q.2
  have c2 := (MvPolynomial.continuous_eval (MvPolynomial.map ι.symm.toRingHom (P i j))).comp c1
  exact (c2.div (cv.matrix_det.pow N) fun g => pow_ne_zero _ (G g).det_ne_zero).congr fun x => (this _).symm

include Z in
theorem cont_xi {d : ℕ} {a} {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : IsHighestWeightRep a ξ) {w : Pl k} (ψ : Spl B n w)
    (e : Ew k w →+* Ql l) (he : Continuous e) (i j) : Continuous fun g : FiniteAdelicUnitaryGroup₄ B C =>
      ι.symm (ξ (Matrix.GeneralLinearGroup.map (ι.toRingHom.comp e) (splitPlaceProjection C ψ g)) i j) :=
  continuous_highestWeightRep_entry ι h (fun g => Matrix.GeneralLinearGroup.map e (splitPlaceProjection C ψ g))
    ((Units.continuous_val.comp (Z.H.continuous_splitMatrixComponent ψ)).matrix_map he) i j

set_option maxHeartbeats 800000 in
include Z in
theorem exists_padic_coefficientSystem_intertwiner (Te : PadicEmbeddingsAndAuxiliaryPrimes) (lS : ∀ w ∈ S, (l : 𝓞 k) ∉ w.asIdeal) (hρ : ∀ v g, c.ρ v g = 1) :
    ∃ (τl : FiniteAdelicUnitaryGroup₄ B C →* Matrix (∀ j, Fin (c.d j)) (∀ j, Fin (c.d j)) ℂ)
      (Y Y' : Matrix (∀ j, Fin (c.d j)) (∀ j, Fin (c.d j)) ℂ), Y * Y' = 1 ∧
      (∀ γ ∈ RationalPoints B C, c.τ ι' γ * Y = Y * τl γ) ∧
      (∀ g ∈ TrivialComponentsSubgroup B C {w | (l : 𝓞 k) ∈ w.asIdeal}, τl g = 1) ∧
      ∀ a b, Continuous fun g => ι.symm (τl g a b) := by
  obtain ⟨pl, ext, c1, c2, -, c4⟩ := (Te k).1 l
  let t : (k →+* Ql l') → (k →+* Ql l) := fun τ => ι.symm.toRingHom.comp (ι'.toRingHom.comp τ)
  have pS : ∀ τ, pl τ ∉ S := fun τ h => lS _ h ((c4 _).2 ⟨τ, rfl⟩)
  let al : (k →+* Ql l') → (FiniteAdelicUnitaryGroup₄ B C →* GL (Fin n) ℂ) := fun τ =>
    (Matrix.GeneralLinearGroup.map (ι.toRingHom.comp (ext (t τ)))).comp (splitPlaceProjection C (Z.F.ψ _ (pS (t τ))))
  choose X hX using fun τ : k →+* Ql l' => sn Z.N (ι'.toRingHom.comp τ)
    (complexMatrixEmbedding (Z.F.ψ _ (pS (t τ))) (ι.toRingHom.comp (ext (t τ))))
    (complexMatrixEmbedding (c.sp τ) (ι'.toRingHom.comp (c.ext τ)))
    (fun a => by rw [complexMatrixEmbedding_algebraMap]; exact congrArg _ ((congrArg ι (c2 _ a)).trans (ι.apply_symm_apply _)))
    fun a => by rw [complexMatrixEmbedding_algebraMap]; exact congrArg _ (congrArg ι' (c.ext_eq _ a))
  let ξ : ∀ j : c.J, GL (Fin n) ℂ →* Mat (c.d j) ℂ := fun j => Sum.rec (fun τ => c.ξ τ.1) (fun _ => 1) j
  let Ξ := piHom fun j : c.J => (ξ j).comp (Pi.evalMonoidHom (fun _ : c.J => GL (Fin n) ℂ) j)
  let A : FiniteAdelicUnitaryGroup₄ B C →* (c.J → GL (Fin n) ℂ) := MonoidHom.pi fun j => Sum.rec (fun τ => al τ.1) (fun _ => 1) j
  let A' : FiniteAdelicUnitaryGroup₄ B C →* (c.J → GL (Fin n) ℂ) := MonoidHom.pi fun j => Sum.rec (fun τ =>
    (Matrix.GeneralLinearGroup.map (ι'.toRingHom.comp (c.ext τ.1))).comp (splitPlaceProjection C (c.sp τ.1))) (fun _ => 1) j
  let X' : c.J → GL (Fin n) ℂ := fun j => Sum.rec (fun τ => X τ.1) (fun _ => 1) j
  have e : ∀ g, c.τ ι' g = Ξ (A' g) := fun g => by
    ext a b
    refine Finset.prod_congr rfl ?_
    rintro (τ | v) -
    · rfl
    · exact congrFun (congrFun ((congrArg (RingHom.mapMatrix (io ι')) (hρ v g)).trans (map_one _)) _) _
  refine ⟨Ξ.comp A, Ξ X', Ξ X'⁻¹, by rw [← map_mul]; simp, fun γ hγ => ?_, fun g hg => ?_, fun a b => ?_⟩
  · obtain ⟨b, rfl⟩ := (range_jG_eq_rationalPoints (B := B) (C := C)).ge hγ
    rw [e, MonoidHom.comp_apply, ← map_mul, ← map_mul]
    congr 1
    funext j
    rcases j with τ | v
    · exact Units.ext (hX τ.1 b)
    · rfl
  · rw [MonoidHom.comp_apply, ← map_one Ξ]
    congr 1
    funext j
    rcases j with τ | v
    · change Matrix.GeneralLinearGroup.map _ (splitPlaceProjection C _ g) = 1
      rw [(iw_eq_one_iff_prG_eq_one _).2 (mem_trivialComponentsSubgroup_iff.1 hg _ ((c4 _).2 ⟨_, rfl⟩)), map_one]
    · rfl
  · change Continuous fun g => ι.symm (∏ j, ξ j (A g j) (a j) (b j))
    simp only [map_prod]
    refine continuous_finset_prod _ ?_
    rintro (τ | v) -
    · exact cont_xi Z ι (c.hw τ.1) _ _ (c1 _) _ _
    · exact continuous_const (y := ι.symm ((1 : Mat (c.dρ v) ℂ) (a (.inr v)) (b (.inr v))))

section amf
variable {A A' : Type} [Group A] [Group A'] {d : ℕ}
noncomputable def heckeW (Δ : Subgroup (A × A')) (U : Subgroup A) (K : Subgroup A') (ρ : K →* GL (Fin d) (Ol l))
    (J : Finset A) (hJ : ∀ f : A → Fin d → Ol l, (∀ x, ∀ u ∈ U, f (x * u) = f x) →
      ∀ u ∈ U, ∑ j ∈ J, f (u * j) = ∑ j ∈ J, f j) : Module.End (Ol l) (TensorProductLifting.forms Δ U K ρ) where
  toFun f := ⟨fun x => ∑ y ∈ J, f.1 (x * (y, 1)), fun γ hγ x u hu k => by
    beta_reduce
    rw [Matrix.mulVec_sum, ← hJ (fun y => (ρ k)⁻¹.val *ᵥ f.1 (x * (y, 1))) (fun y u hu => by
      have := f.2 1 (one_mem _) (x * (y, 1)) u hu 1
      simp only [one_mul, map_one, inv_one, Units.val_one, Matrix.one_mulVec, OneMemClass.coe_one] at this
      rw [← this, mul_assoc, Prod.mk_mul_mk (a₁ := y), one_mul]) u hu]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← f.2 γ hγ _ 1 (one_mem _) k]
    simp [mul_assoc]⟩
  map_add' _ _ := Subtype.ext (funext fun x => by simp [Finset.sum_add_distrib])
  map_smul' _ _ := Subtype.ext (funext fun x => by simp [Finset.smul_sum])
end amf

noncomputable def Setup.me (T₀ : Set (Pl k)) (h : ∀ w ∈ T₀, conjPlace k w ∈ T₀) :
    TrivialComponentsSubgroup B C T₀ × TrivialComponentsSubgroup B C T₀ᶜ ≃* FiniteAdelicUnitaryGroup₄ B C :=
  MulEquiv.ofBijective ((TrivialComponentsSubgroup B C T₀).subtype.noncommCoprod (TrivialComponentsSubgroup B C T₀ᶜ).subtype fun a b =>
    Z.H.comm fun w => (em (w ∈ T₀)).imp (mem_trivialComponentsSubgroup_iff.1 a.2 w) (mem_trivialComponentsSubgroup_iff.1 b.2 w)) ⟨by
      rw [injective_iff_map_eq_one]
      rintro ⟨a, b⟩ e
      change a.1 * b.1 = 1 at e
      have : a.1 = 1 := Z.H.ext_unitaryComponent fun w => by
        by_cases h : w ∈ T₀
        · rw [mem_trivialComponentsSubgroup_iff.1 a.2 w h, map_one]
        · have := congrArg (prG C w) e
          rwa [map_mul, mem_trivialComponentsSubgroup_iff.1 b.2 w h, mul_one] at this
      rw [this, one_mul] at e
      exact Prod.ext (Subtype.ext this) (Subtype.ext e), fun g => by
      obtain ⟨a, h1, h2⟩ := Z.H.dec T₀ h g
      exact ⟨(⟨g * a⁻¹, mem_trivialComponentsSubgroup_iff.2 fun w hw => by simp [h1 w hw]⟩, ⟨a, mem_trivialComponentsSubgroup_iff.2 h2⟩), inv_mul_cancel_right g a⟩⟩
theorem Setup.me_apply_eq_mul (T₀ : Set (Pl k)) (h) (x) : Z.me T₀ h x = x.1.1 * x.2.1 := rfl

theorem norm_root {x : Ql l} {N : ℕ} (h0 : N ≠ 0) (h : x ^ N = 1) : x ∈ Ol l := mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
  have : ‖x‖ ^ N = 1 := by rw [← norm_pow, h, norm_one]
  exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) h0).1 this).le)

theorem ex_mu {H I : Type} [Group H] [Fintype I] [DecidableEq I] (τ : H →* Matrix I I ℂ) {d : ℕ} (e : Fin d ≃ I)
    (h : ∀ g a b, ‖ι.symm (τ g a b) - (1 : Matrix I I (Ql l)) a b‖ < 1) :
    ∃ μ : H →* GL (Fin d) (Ol l), (∀ g a b, io ι ((μ g).val a b) = τ g (e a) (e b)) ∧
      ∀ g, Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) (μ g) = 1 := by
  have m : ∀ g a b, ι.symm (τ g a b) ∈ Ol l := fun g a b => by
    rw [← sub_add_cancel (ι.symm (τ g a b)) ((1 : Matrix I I (Ql l)) a b)]
    refine add_mem (mem_padicClosureIntegers_iff_norm_le_one₂.2 (h g a b).le) ?_
    rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  let μ : H →* Mat d (Ol l) :=
    { toFun := fun g => Matrix.of fun a b => ⟨_, m g (e a) (e b)⟩
      map_one' := by ext a b; simp [Matrix.one_apply, apply_ite ι.symm, apply_ite Subtype.val]
      map_mul' := fun g g' => by
        ext a b
        simp [Matrix.mul_apply, ← e.sum_comp] }
  refine ⟨μ.toHomUnits, fun g a b => by simp [μ], fun g => Units.ext (Matrix.ext fun a b => ?_)⟩
  have := res_zero (x := μ g a b - (1 : Mat d (Ol l)) a b) (by
    simpa [μ, Matrix.one_apply, apply_ite Subtype.val] using h g (e a) (e b))
  rw [map_sub, sub_eq_zero] at this
  simpa [Matrix.one_apply, apply_ite (IsLocalRing.residue (Ol l))] using this

end DefiniteUnitaryGroup
end
