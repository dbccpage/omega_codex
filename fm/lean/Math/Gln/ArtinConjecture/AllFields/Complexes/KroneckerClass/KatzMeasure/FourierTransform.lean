import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.ImaginaryQuadraticField
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.PositiveCharacter
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.PartialFourierTransform
noncomputable section
namespace ArtinAllFields.Kron.KroneckerKatzMeasure
open Matrix NumberField Filter Topology ArtinSoluble.Z.K.Ad
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt psi schwartz coset gauss herm Induces)
open scoped Nat
open MeasureTheory
variable {E J : Type} [Field E] [NumberField E] [Fintype J] {P : Set (Pl E)} {O U : Set (J → Af E)}

abbrev dg : (J → E) →+ J → Af E := ArtinSoluble.Z.K.Ad.diag

theorem pair_eq (f : J → E) (y) : pair f y = y ⬝ᵥ dg f := dotProduct_comm ..

theorem idem_sq : idem P * idem P = idem P := by simpa using idem_idem (P := P) 1
theorem idem_add : idem P + idem Pᶜ = 1 := ev_ext fun w => by by_cases h : w ∈ P <;> simp [ev_idem, h]
theorem idem_c : idem P * idem Pᶜ = 0 := ev_ext fun w => by by_cases h : w ∈ P <;> simp [ev_idem, h]
theorem idem_c' : idem Pᶜ * idem P = 0 := by rw [mul_comm, idem_c]

local instance : MeasurableSpace (J → Af E) := borel _
local instance : BorelSpace (J → Af E) := ⟨rfl⟩

variable (P) in
def slice (U : Set (J → Af E)) (l : J → Af E) : Set (J → Af E) := box Pᶜ 0 1 ∩ (fun y => idem P • y + idem Pᶜ • l) ⁻¹' U

variable (P) in
def four (U : Set (J → Af E)) (l : J → E) : ℂ := ∫ y in slice P U (dg l), psi E (-(idem P * (y ⬝ᵥ dg l))) ∂haar E J

theorem compact_slice (c : IsCompact U) (l) : IsCompact (slice P U l) :=
  isCompact_inter P 0 1 (c.image (continuous_const_smul (idem P))) ((isClopen_box _ _ one_ne_zero).1.inter (c.isClosed.preimage (by fun_prop)))
    fun y h => ⟨h.1, _, h.2, by simp [smul_smul, idem_sq, idem_c]⟩

theorem four_dist : IsDist O (four P) := fun U V u v d => funext fun l => by
  rw [four, slice, Set.preimage_union, Set.inter_union_distrib_left]
  have c : Continuous fun y => psi E (-(idem P * (y ⬝ᵥ dg l))) := by fun_prop
  exact setIntegral_union ((d.preimage _).mono Set.inter_subset_right Set.inter_subset_right) (compact_slice v.1 _).measurableSet
    (c.continuousOn.integrableOn_compact (compact_slice u.1 _)) (c.continuousOn.integrableOn_compact (compact_slice v.1 _))

theorem four_zero {l} (h : ∀ y ∈ U, idem Pᶜ • y ≠ idem Pᶜ • dg l) : four P U l = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun y m => (h _ m.2 (by simp [smul_smul, idem_sq, idem_c'])).elim

theorem four_box (x : J → Af E) {N : ℕ} (N0 : N ≠ 0) : four P (box .univ x (N : E)) = fun l => schwartz P x N (dg l) := funext fun l => by
  by_cases hl : dg l ∈ box Pᶜ x N
  swap
  · rw [schwartz_zero hl]; exact setIntegral_eq_zero_of_forall_eq_zero fun y m => by simp [slice, glue_mem, hl] at m
  rw [schwartz_eq N0 hl, ← (measurePreserving_sub_right (haar E J) (idem P • x)).setIntegral_preimage_emb (Homeomorph.subRight _).measurableEmbedding]
  have : slice P (box .univ x (N : E)) (dg l) = (· - idem P • x) ⁻¹' grp J P N := Set.ext fun y => by
    have : y - idem P • x ∈ grp J P N ↔ y ∈ box P x N ∧ y ∈ box Pᶜ 0 1 := mem_grp.trans
      (and_congr ((box_congr (by simp +contextual [ev_idem])).trans sub_mem_box) (box_congr (by simp +contextual [ev_idem])))
    simp [slice, glue_mem, hl, this, and_comm]
  simp only [four, this, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, mul_add, mul_sub, idem_idem, add_sub_cancel]

variable [DecidableEq J]

theorem schwartz_pi (x l : J → Af E) (N : ℕ) : schwartz P x N l = ∏ i, schwartz P (fun _ : Unit => x i) N fun _ => l i := by
  have sum (f : J → Af E) : psi E (∑ i, f i) = ∏ i, psi E (f i) := map_prod (psi E).toMonoidHom (fun i => Multiplicative.ofAdd (f i)) .univ
  have : l ∈ coset P x N ↔ ∀ i, (fun _ => l i) ∈ coset P (fun _ : Unit => x i) N := by
    refine ⟨fun h i => ⟨fun _ => h.1 i, fun u hu => ?_⟩, fun h => ⟨fun i => (h i).1 (), fun u hu => ?_⟩⟩
    · have := h.2 (Pi.single i (u ())) (mem_box.2 fun j w m => by
        obtain rfl | n := eq_or_ne j i
        · simpa using mem_box.1 hu () w m
        · simp [n])
      rw [single_dotProduct] at this; simpa [dotProduct] using this
    · rw [dotProduct, Finset.mul_sum, sum]
      exact Finset.prod_eq_one fun i _ => by simpa [dotProduct] using (h i).2 (fun _ => u i) fun _ => hu i
  classical
  simp only [schwartz, Set.indicator_apply, this, Fintype.prod_ite_zero, Finset.prod_mul_distrib, ← sum]
  simp [dotProduct, Finset.mul_sum]

theorem act_mul (γ δ : GL J E) (y) : act P γ (act P δ y) = act P (γ * δ) y := by
  simp only [act, add_vecMul, smul_vecMul, mulVec_add, mulVec_smul, smul_add, smul_smul, idem_sq, idem_c, idem_c', zero_smul, add_zero, zero_add,
    vecMul_vecMul, mulVec_mulVec, _root_.mul_inv_rev, Units.val_mul, Matrix.map_mul]

theorem act_one (y) : act P (1 : GL J E) y = y := by simp [act, ← add_smul, idem_add]

variable (P) in
def actHomeomorph (γ : GL J E) : (J → Af E) ≃ₜ (J → Af E) :=
  have c (γ : GL J E) : Continuous (act P γ) := by unfold act; fun_prop
  ⟨⟨act P γ, act P γ⁻¹, fun _ => by simp [act_mul, act_one], fun _ => by simp [act_mul, act_one]⟩, c _, c _⟩

theorem diagonalEmbedding_mulVec (A : Matrix J J E) (l) : dg (A *ᵥ l) = A.map (algebraMap E (Af E)) *ᵥ dg l :=
  funext ((algebraMap E (Af E)).map_mulVec A l)

theorem pair_act (γ : GL J E) (f y) : idem P * pair f (act P γ y) = idem P * pair (γ⁻¹.val *ᵥ f) y := by
  simp only [pair_eq, act, diagonalEmbedding_mulVec, dotProduct_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul, mul_add, ← mul_assoc, idem_sq, idem_c, zero_mul, add_zero]

theorem pair_act' (γ : GL J E) (f y) : idem Pᶜ * pair f (act P γ y) = idem Pᶜ * pair (f ᵥ* γ.val) y := by
  rw [← mulVec_transpose]
  simp only [pair_eq, act, diagonalEmbedding_mulVec, dotProduct_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul, mul_add, ← mul_assoc, idem_sq, idem_c', zero_mul, zero_add,
    transpose_map, vecMul_transpose]

variable (P) in
def lmap (A : Matrix J J E) (y : J → Af E) : J → Af E := idem P • (y ᵥ* A.map (algebraMap E (Af E))) + idem Pᶜ • y

theorem lmap_mul (A B : Matrix J J E) (y) : lmap P B (lmap P A y) = lmap P (A * B) y := by
  simp only [lmap, add_vecMul, smul_vecMul, smul_add, smul_smul, idem_sq, idem_c, idem_c', zero_smul, add_zero, zero_add, vecMul_vecMul, Matrix.map_mul]

theorem lmap_one (y) : lmap P (1 : Matrix J J E) y = y := by simp [lmap, ← add_smul, idem_add]

variable (P) in
theorem exists_mod (A : Matrix J J E) (h : A.det ≠ 0) : ∃ c : ℝ, 0 ≤ c ∧ (∀ S, c * (haar E J).real (lmap P A ⁻¹' S) = (haar E J).real S) ∧
    ∀ S (g : _ → ℂ), c * ∫ y in lmap P A ⁻¹' S, g (lmap P A y) ∂haar E J = ∫ y in S, g y ∂haar E J := by
  have c (A : Matrix J J E) : Continuous (lmap P A) := by unfold lmap; fun_prop
  obtain ⟨e, he⟩ : ∃ e : (J → Af E) ≃ₜ+ (J → Af E), lmap P A = e :=
    ⟨⟨⟨⟨lmap P A, lmap P A⁻¹, fun y => by rw [lmap_mul, mul_nonsing_inv _ h.isUnit, lmap_one], fun y => by
      rw [lmap_mul, nonsing_inv_mul _ h.isUnit, lmap_one]⟩, fun x y => by simp only [lmap, add_vecMul, smul_add]; abel⟩, c _, c _⟩, rfl⟩
  have : LocallyCompactSpace (J → Af E) := (isCompact_box 0 1).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((isClopen_box _ _ one_ne_zero).2.mem_nhds (mem_box_self _ _))
  have : (haar E J).Regular := Measure.regular_addHaarMeasure
  have m : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [he]
  refine ⟨addEquivAddHaarChar e, NNReal.coe_nonneg _, fun S => ?_, fun S g => ?_⟩ <;> conv_rhs => rw [← addEquivAddHaarChar_smul_map (haar E J) e]
  · rw [measureReal_nnreal_smul_apply, Measure.real, Measure.real, m.map_apply]
  · rw [Measure.restrict_smul, integral_smul_nnreal_measure, m.setIntegral_map, NNReal.smul_def, Complex.real_smul]

variable {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData E p} {χ : Eˣ →* Witt p}

theorem four_act (q : IsQuad X χ) (γ : GL J E) (U l) :
    FinitePlace.mk (pr X) γ.val.det * four X.conn (act X.conn γ '' U) (γ.val *ᵥ l) = four X.conn U l := by
  choose! c pos vol int using exists_mod (J := J) X.conn
  have one : (haar E J).real (grp J X.conn 1) = 1 := by rw [haar_grp one_ne_zero]; simp
  have mul (A B : Matrix J J E) (a : A.det ≠ 0) (b : B.det ≠ 0) : c (A * B) = c A * c B := by
    have := vol (A * B) (by simp [a, b]) (grp J X.conn 1)
    refine mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (this.trans one)) ?_
    rw [this, ← vol B b, ← vol A a, Set.preimage_preimage, funext (lmap_mul A B)]; ring
  have sc (a : E) (a0 : a ≠ 0) (n : ℕ) (e : FinitePlace.mk (pr X) a = ((p : ℝ) ^ n)⁻¹) :
      c (diagonal fun _ => a) = FinitePlace.mk (pr X) a ^ Fintype.card J := by
    have e : ‖ArtinSoluble.Z.K.Katz.pe X (sg X) (algebraMap E _ a)‖ = ‖ArtinSoluble.Z.K.Katz.pe X (sg X) (algebraMap E _ (p ^ n : ℕ))‖ := by
      rw [ArtinSoluble.Z.K.Katz.padicEmbHom_algebraMap, ← finitePlace_mk_prime q.rank q.split, e]; simp [norm_p]
    have v := ((norm_pe_le_iff_val_le X _ _).1 e.le).antisymm ((norm_pe_le_iff_val_le X _ _).1 e.ge)
    simp only [ArtinSoluble.Z.K.Katz.padicEmbHom_algebraMap, ← finitePlace_mk_prime q.rank q.split, val_alg] at e v
    have pre : lmap X.conn (diagonal fun _ : J => a) ⁻¹' grp J X.conn (p ^ n) = grp J X.conn 1 := Set.ext fun y => by
      simp only [Set.mem_preimage, SetLike.mem_coe, mem_grp]
      refine and_congr ((box_congr (l := algebraMap E (Af E) a • y) (by simp +contextual [lmap, ev_idem, -algebraMap_smul, mul_comm])).trans ?_)
        (box_congr (by generalize diagonal (fun _ : J => a) = A; simp +contextual [lmap, ev_idem]))
      simp only [mem_box, conn_eq q.rank, Set.mem_singleton_iff, forall_eq, ← v, Pi.zero_apply, sub_zero, Pi.smul_apply, smul_eq_mul, _root_.map_mul, val_alg,
        Nat.cast_one, _root_.map_one]
      exact forall_congr' fun i => mul_le_iff_le_one_right (by simpa [zero_lt_iff])
    have := vol (diagonal fun _ => a) (by simp [a0]) (grp J X.conn (p ^ n))
    rwa [pre, one, mul_one, haar_grp (NeZero.ne _), conn_eq q.rank, finprod_mem_singleton, ← e] at this
  have := char_eq_one (fun A => c A / FinitePlace.mk (pr X) A.det) (fun A => by
      by_cases h : A.det = 0; simp [h]; exact div_nonneg (pos A h) (apply_nonneg _ _))
    (fun A B a b => by simp only [mul A B a b, det_mul, _root_.map_mul, mul_div_mul_comm]) (fun a a0 => by
      simp only [det_diagonal, Finset.prod_const, _root_.map_pow, Finset.card_univ]
      refine (div_eq_one_iff_eq (pow_pos (FinitePlace.pos_iff.2 a0) _).ne').2 ?_
      obtain ⟨n, e⟩ := mk_zpow a0 (pr X)
      rw [absNorm_prime₂ q.rank q.split] at e
      obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
      · have := mul (diagonal fun _ => a) (diagonal fun _ => a⁻¹) (by simp [a0]) (by simp [a0])
        rw [diagonal_mul_diagonal, mul_inv_cancel₀ a0, sc 1 one_ne_zero 0 (by simp), sc _ (inv_ne_zero a0) n (by rw [map_inv₀, e]; simp),
          _root_.map_one, one_pow, map_inv₀, inv_pow] at this
        exact eq_of_mul_inv_eq_one this.symm
      · exact sc a a0 n (e.trans (by simp))) γ.det_ne_zero
  rw [← eq_of_div_eq_one this, four, four, ← int _ γ.det_ne_zero (slice _ U _)]
  have : slice X.conn (act X.conn γ '' U) (dg (γ.val *ᵥ l)) = lmap X.conn γ.val ⁻¹' slice X.conn U (dg l) := Set.ext fun y =>
    and_congr (box_congr (by simp +contextual [lmap, ev_idem])) <| (Set.mem_image_equiv (f := (actHomeomorph X.conn γ).toEquiv)).trans <|
      iff_of_eq <| congrArg (· ∈ U) <| show act _ _ _ = _ by
        simp only [act, lmap, inv_inv, add_vecMul, smul_vecMul, mulVec_add, mulVec_smul, smul_add, smul_smul, idem_sq, idem_c, idem_c', zero_smul, add_zero,
          zero_add, ← diagonalEmbedding_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [this]
  simp only [lmap, diagonalEmbedding_mulVec, dotProduct_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul, mul_add, ← mul_assoc, idem_sq, idem_c, zero_mul, add_zero]

end ArtinAllFields.Kron.KroneckerKatzMeasure
