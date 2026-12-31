import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.AdditiveCharacter
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.PadicEmbeddings

noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real
namespace ArtinSoluble.Z.K.Ad
variable {k : Type} [Field k] [NumberField k] {n : Type} [Fintype n] {w : Pl k} {P : Set (Pl k)}
variable {m : ℕ} {x : n → Af k}
open MeasureTheory

theorem isSchwartz_schwartz (P : Set (Pl k)) (x : n → Af k) (hm : m ≠ 0) :
    IsCompact (coset P x m) ∧ IsOpen (coset P x m) ∧ IsSchwartz (coset P x m) (schwartz P x m) := by
  have ne := Nat.cast_ne_zero (R := k).2 hm
  obtain ⟨c, o, -⟩ := perp (boxGrp n univ (m : k)) (isCompact_box _ _) (isClopen_box _ _ ne).2
  have e : coset P x m = box Pᶜ x m ∩ (idem P • ·) ⁻¹' {u | ∀ t ∈ boxGrp n univ (m : k), psi k (u ⬝ᵥ t) = 1} :=
    Set.ext fun l => and_congr_right' (forall₂_congr fun u _ => by rw [smul_dotProduct, dotProduct_comm]; rfl)
  have cl : IsClopen (coset P x m) := e ▸ (isClopen_box _ _ ne).inter (.preimage ⟨c.isClosed, o⟩ (continuous_const_smul _))
  have cp := isCompact_inter P x m c cl.1 fun _ h => e.le h
  refine ⟨cp, cl.2, ?_, .intro cp fun _ h => indicator_of_notMem h _, fun _ h => indicator_of_notMem h _⟩
  exact (LocallyConstant.indicator ⟨_, (IsLocallyConstant.const _).mul
    (psi_spec.1.comp_continuous (f := fun l => -(idem P * (x ⬝ᵥ l))) (by fun_prop))⟩ cl).2

local instance : MeasurableSpace (n → Af k) := borel _
local instance : BorelSpace (n → Af k) := ⟨rfl⟩

variable (k n) in
def haar : Measure (n → Af k) := .addHaarMeasure ⟨⟨_, isCompact_box 0 1⟩, 0,
  mem_interior_iff_mem_nhds.2 ((isClopen_box _ _ one_ne_zero).2.mem_nhds (mem_box_self _ _))⟩

instance : (haar k n).IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _

variable (n P m) in
def grp : AddSubgroup (n → Af k) := boxGrp n P m ⊓ boxGrp n univ 1

theorem mem_grp {y} : y ∈ grp n P m ↔ y ∈ box P 0 m ∧ y ∈ box Pᶜ 0 1 := and_congr_right fun a => ⟨fun b i w _ => b i w trivial,
  fun b i w _ => (em (w ∈ P)).elim (fun h => (a i w h).trans (v_dvd (one_dvd (m : 𝓞 k)))) (b i w)⟩

theorem isClopen_grp (hm : m ≠ 0) : IsClopen (grp n P m : Set (n → Af k)) :=
  (isClopen_box _ _ (Nat.cast_ne_zero.2 hm)).inter (isClopen_box _ _ one_ne_zero)

theorem haar_grp (hm : m ≠ 0) : (haar k n).real (grp n P m) = (∏ᶠ w ∈ P, FinitePlace.mk w (m : k)) ^ Fintype.card n := by
  have r := relIndex_box (n := n) P hm
  let G := boxGrp n (univ : Set (Pl k)) 1
  have me : MeasurableEmbedding G.subtype := .subtype_coe (isClopen_box _ _ one_ne_zero).2.measurableSet
  have := Measure.IsAddLeftInvariant.comap (haar k n) me
  have : ((boxGrp n P m).addSubgroupOf G).FiniteIndex := ⟨Nat.cast_ne_zero.1 (right_ne_zero_of_mul_eq_one r)⟩
  have e := ((boxGrp n P m).addSubgroupOf G).index_mul_measure (me.measurable (isClopen_box P 0 (Nat.cast_ne_zero.2 hm)).2.measurableSet)
    ((haar k n).comap G.subtype)
  rw [me.comap_apply, me.comap_apply, ← AddSubgroup.coe_map, AddSubgroup.addSubgroupOf_map_subtype, image_univ, ← AddMonoidHom.coe_range,
    G.range_subtype, show haar k n G = 1 from Measure.addHaarMeasure_self, ← ENNReal.toReal_eq_one_iff, ENNReal.toReal_mul,
    ENNReal.toReal_natCast] at e
  exact (left_inv_eq_right_inv r e).symm

theorem integrableOn (hm : m ≠ 0) {f : (n → Af k) → ℂ} (c : Continuous f) : IntegrableOn f (grp n P m) (haar k n) :=
  c.continuousOn.integrableOn_compact ((isCompact_box 0 1).of_isClosed_subset (isClopen_grp hm).1 inter_subset_right)

theorem idem_idem (a : Af k) : idem P * (idem P * a) = idem P * a := ev_ext fun w => by by_cases h : w ∈ P <;> simp [ev_idem, h]

theorem glue_mem {y l : n → Af k} {m : k} : idem P • y + idem Pᶜ • l ∈ box univ x m ↔ y ∈ box P x m ∧ l ∈ box Pᶜ x m := by
  simp only [mem_box, ← forall_and]
  exact forall₂_congr fun i w => by by_cases h : w ∈ P <;> simp [val_eq, ev_idem, h]

theorem box_congr {y l : n → Af k} {m : k} (h : ∀ i, ∀ w ∈ P, ev w (y i) = ev w (l i)) : y ∈ box P x m ↔ l ∈ box P x m := by
  simp +contextual only [mem_box, val_eq, map_sub, h]

theorem schwartz_eq (hm : m ≠ 0) {l} (hl : l ∈ box Pᶜ x m) :
    schwartz P x m l = ∫ y in grp n P m, psi k (-(idem P * ((x + y) ⬝ᵥ l))) ∂haar k n := by
  have ms := (isClopen_grp (n := n) (P := P) hm).2.measurableSet
  have e : ∀ x y, psi k (-(idem P * ((x + y) ⬝ᵥ l))) = psi k (-(idem P * (x ⬝ᵥ l))) * (psi k (idem P * (y ⬝ᵥ l)))⁻¹ := fun x y => by
    rw [add_dotProduct, mul_add, neg_add, AddChar.map_add_eq_mul, ← AddChar.map_neg_eq_inv]
  by_cases h : l ∈ coset P x m
  · rw [schwartz, indicator_of_mem h, setIntegral_congr_fun ms (g := fun _ => psi k (-(idem P * (x ⬝ᵥ l)))) fun y hy => ?_,
      setIntegral_const, haar_grp hm, Complex.real_smul, Complex.ofReal_pow]
    have := h.2 _ (glue_mem.2 ⟨hy.1, mem_box_self 0 _⟩)
    rw [smul_zero, add_zero, smul_dotProduct, smul_eq_mul, idem_idem] at this
    simp only [e, this, inv_one, mul_one]
  · obtain ⟨u, hu, ne⟩ := not_forall₂.1 (not_and.1 h hl)
    have mem : idem P • u ∈ grp n P m := mem_grp.2 ⟨(box_congr (l := u) (by simp +contextual [ev_idem])).2 fun i w _ => hu i w trivial,
      (box_congr (by simp +contextual [ev_idem])).2 (mem_box_self 0 _)⟩
    rw [schwartz, indicator_of_notMem h, ← integral_indicator ms]
    refine (eq_zero_of_mul_eq_self_right (inv_ne_one.2 ne) ?_).symm
    rw [← integral_mul_const]
    refine (congrArg _ (funext fun y => ?_)).trans (integral_add_right_eq_self _ (idem P • u))
    classical simp only [indicator_apply, SetLike.mem_coe, add_mem_cancel_right mem, ← add_assoc, e (x + y), smul_dotProduct, smul_eq_mul, idem_idem, ite_zero_mul]

theorem schwartz_zero {l} (hl : l ∉ box Pᶜ x m) : schwartz P x m l = 0 := indicator_of_notMem (s := coset P x m) (a := l) (mt And.left hl) _

theorem fourierSupp_schwartz (hw : w ∈ P) (hm : m ≠ 0) {Y : Set (n → w.adicCompletion k)}
    (h : ∀ y ∈ box univ x (m : k), (fun i => y i w) ∈ Y) : FourierSupp w Y (schwartz P x m) := fun ν hν => funext fun l => by
  suffices ∑ t ∈ ν.support, ν t * schwartz P x m (l - t) = 0 by simpa [conv, Finsupp.sum] using this
  have z : ∀ t ∈ ν.support, ∀ i, ∀ v ∉ P, ev v (t i) = 0 := fun t ht i v hv => (hν.1 t ht).1 i v (ne_of_mem_of_not_mem hw hv).symm
  have b : ∀ t ∈ ν.support, (l - t ∈ box Pᶜ x m ↔ l ∈ box Pᶜ x m) := fun t ht => box_congr fun i v hv => by simp [z t ht i v hv]
  by_cases hl : l ∈ box Pᶜ x m
  swap
  · exact Finset.sum_eq_zero fun t ht => by rw [schwartz_zero (mt (b t ht).1 hl), mul_zero]
  rw [Finset.sum_congr rfl fun t ht => by rw [schwartz_eq hm ((b t ht).2 hl), ← integral_const_mul],
    ← integral_finsetSum _ fun t _ => integrableOn hm (by fun_prop)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have m : (fun i => ev w ((idem P • (x + y) + idem Pᶜ • x) i)) ∈ Y :=
    h _ (glue_mem.2 ⟨sub_mem_box.1 (by rw [add_sub_cancel_left]; exact hy.1), mem_box_self x _⟩)
  have := congrArg (· * psi k (-(idem P * ((x + y) ⬝ᵥ l)))) (hν.2 (x + y) (show (fun i => ev w ((x + y) i)) ∈ Y by simpa [ev_idem, hw] using m))
  simp only [Finset.sum_mul, zero_mul, mul_assoc, ← AddChar.map_add_eq_mul] at this
  refine (Finset.sum_congr rfl fun t ht => congrArg (ν t * psi k ·) ?_).trans this
  have : idem P • t = t := funext fun i => ev_ext fun v => by by_cases h : v ∈ P <;> simp [ev_idem, h, z t ht]
  conv_rhs => rw [← this]
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring

theorem exists_fourier (P : Set (Pl k)) : ∃ T : ((n → Af k) → ℂ) →ₗ[ℂ] (n → Af k) → ℂ,
    ∀ x (m : ℕ), m ≠ 0 → T ((box univ x (m : k)).indicator 1) = schwartz P x m := by
  classical
  let V : Submodule ℂ ((n → Af k) → ℂ) :=
    ⟨⟨⟨{f | Integrable f (haar k n)}, Integrable.add⟩, integrable_zero ..⟩, fun c _ h => Integrable.smul c h⟩
  obtain ⟨I, hI⟩ := LinearMap.exists_extend (p := V) ⟨⟨fun f => ∫ y, f.1 y ∂haar k n, fun f g => integral_add f.2 g.2⟩, fun c f => integral_smul c f.1⟩
  let A (l : n → Af k) := LinearMap.mulLeft ℂ ((box Pᶜ 0 1).indicator fun y => psi k (-(idem P * (y ⬝ᵥ l)))) ∘ₗ
    LinearMap.funLeft ℂ ℂ fun y : n → Af k => idem P • y + idem Pᶜ • l
  refine ⟨.pi fun l => I ∘ₗ A l, fun x m hm => funext fun l => ?_⟩
  by_cases hl : l ∈ box Pᶜ x m
  swap
  · rw [schwartz_zero hl]; exact (congrArg I (funext fun y => by simp [A, glue_mem, hl])).trans I.map_zero
  have ms := (isClopen_grp (n := n) (P := P) hm).2.measurableSet
  rw [schwartz_eq hm hl, ← integral_indicator ms, ← integral_sub_right_eq_self _ (idem P • x)]
  refine (congrArg I (funext fun y => ?_)).trans (LinearMap.congr_fun hI ⟨_, ((integrableOn hm
    (f := fun y => psi k (-(idem P * ((x + y) ⬝ᵥ l)))) (by fun_prop)).integrable_indicator ms).comp_sub_right (idem P • x)⟩)
  have : y - idem P • x ∈ grp n P m ↔ y ∈ box P x m ∧ y ∈ box Pᶜ 0 1 := mem_grp.trans
    (and_congr ((box_congr (by simp +contextual [ev_idem])).trans sub_mem_box) (box_congr (by simp +contextual [ev_idem])))
  simp [A, indicator_apply, glue_mem, hl, this, mul_add, mul_sub, idem_idem, ite_and, -neg_add_rev]

end ArtinSoluble.Z.K.Ad
