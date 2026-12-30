import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesSurjectivity.TriangularElements
import Gln.ArtinConjecture.AllFields.IwahoriLevel.IwahoriSubgroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.PrincipalSeriesSurjectivity
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc _root_.ArtinAllFieldsProofs.ChartPrincipalSeriesMap Topology

variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R} (X : Side p K) {δ : Fin N → (Af K)ˣ →* Rˣ}

theorem localMatrix_part_primeSet (a : GA K N) (j : ι) : evG (g j).w (part (pQ g) a) = evG (g j).w a := by rw [evalGL_part, if_pos ⟨j, rfl⟩]

theorem part_primeSet_mem_iwahoriLevel {q : GA K N} (h : q ∈ iwQ p N g) : part (pQ g) q ∈ iwQ p N g :=
  mem_iwahoriLevel_iff_localMatrix.2 fun j => by rw [localMatrix_part_primeSet]; exact mem_iwahoriLevel_iff_localMatrix.1 h j

theorem mem_iwahoriLevel_and_weight_eq_one_of_trivial {c : GA K N} (h : ∀ j, evG (g j).w c = 1) : c ∈ iwQ p N g ∧ Up g c ∧ wtB X δ g c = 1 := by
  refine ⟨mem_iwahoriLevel_iff_localMatrix.2 fun j => by rw [h]; exact one_mem _, fun j => by rw [h]; exact Matrix.blockTriangular_one, ?_⟩
  have e : part (pQ g) c = part (pQ g) 1 := ga_ext fun v => by
    rw [evalGL_part, evalGL_part, map_one]
    split_ifs with m
    · obtain ⟨j, rfl⟩ := m; exact h j
    · rfl
  rw [← borelWeight_one X (δ := δ) (g := g) (N := N)]
  simp only [wtB, e]

variable (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I)
include hc hd

theorem borelWeight_eq_one_of_mem_iwahoriLevel {c : GA K N} (h : c ∈ iwQ p N g) (u : Up g c) : wtB X δ g c = 1 := by
  obtain ⟨t, ht⟩ := exists_tri X u
  rw [borelWeight_eq_of_isTriangular X ht, wt_unit X hc hd fun j i => ?_, Units.val_one]
  obtain ⟨-, -, d⟩ := (ArtinAllFields.Loc.mem_iwahori_iff₇ (tame hc j)).1 (mem_iwahoriLevel_iff_localMatrix.1 h j)
  obtain ⟨w, hw, e⟩ := d i
  convert hw
  exact Units.ext ((tri_diag X ht hc j i).trans e)

theorem borelWeight_eq_of_mul_eq_mul {q q' b b' : GA K N} (hq : q ∈ iwQ p N g) (hq' : q' ∈ iwQ p N g) (hb : Up g b) (hb' : Up g b')
    (e : q * b = q' * b') : wtB X δ g b = wtB X δ g b' := by
  have e' : q'⁻¹ * q = b' * b⁻¹ := by rw [eq_mul_inv_iff_mul_eq, mul_assoc, e, inv_mul_cancel_left]
  have m := mul_mem (inv_mem hq') hq
  have u : Up g (q'⁻¹ * q) := e' ▸ hb'.mul hb.inv
  have : b' = (q'⁻¹ * q) * b := by rw [e', inv_mul_cancel_right]
  rw [this, borelWeight_mul X u hb, borelWeight_eq_one_of_mem_iwahoriLevel X hc hd m u, one_mul]

theorem phi_eq {x q b : GA K N} (hq : q ∈ iwQ p N g) (hb : Up g b) (e : x = q * b) : baseFn X g δ x = wtB X δ g b := by
  obtain ⟨t, ht⟩ := exists_tri X hb
  have h : ∃ (q b : GA K N) (t : Fin N → (Af K)ˣ), q ∈ iwQ p N g ∧ X.IsTri (part (pQ g) b) t ∧ x = q * b := ⟨q, b, t, hq, ht, e⟩
  rw [baseFn, dif_pos h]
  obtain ⟨hq', ht', e'⟩ := h.choose_spec.choose_spec.choose_spec
  rw [← borelWeight_eq_of_isTriangular X ht']
  exact borelWeight_eq_of_mul_eq_mul X hc hd hq' hq (up_of_tri X ht') hb (e'.symm.trans e)

omit hc hd in
theorem phi_zero {x : GA K N} (h : ∀ q ∈ iwQ p N g, ∀ b, Up g b → x ≠ q * b) : baseFn X g δ x = 0 := by
  rw [baseFn, dif_neg]
  rintro ⟨q, b, t, hq, ht, e⟩
  exact h q hq b (up_of_tri X ht) e

theorem phi_left {q : GA K N} (hq : q ∈ iwQ p N g) (x : GA K N) : baseFn X g δ (q * x) = baseFn X g δ x := by
  by_cases h : ∃ q₀ ∈ iwQ p N g, ∃ b, Up g b ∧ x = q₀ * b
  · obtain ⟨q₀, hq₀, b, hb, rfl⟩ := h
    rw [phi_eq X hc hd hq₀ hb rfl, phi_eq X hc hd (mul_mem hq hq₀) hb (mul_assoc q q₀ b).symm]
  · simp only [not_exists, not_and] at h
    rw [phi_zero X h, phi_zero X fun q₁ h₁ b hb e => h (q⁻¹ * q₁) (mul_mem (inv_mem hq) h₁) b hb (by rw [mul_assoc, ← e, inv_mul_cancel_left])]

theorem phi_right {b : GA K N} (hb : Up g b) (x : GA K N) : baseFn X g δ (x * b) = baseFn X g δ x * wtB X δ g b := by
  by_cases h : ∃ q₀ ∈ iwQ p N g, ∃ b₀, Up g b₀ ∧ x = q₀ * b₀
  · obtain ⟨q₀, hq₀, b₀, hb₀, rfl⟩ := h
    rw [phi_eq X hc hd hq₀ hb₀ rfl, phi_eq X hc hd hq₀ (hb₀.mul hb) (mul_assoc q₀ b₀ b), borelWeight_mul X hb₀ hb]
  · simp only [not_exists, not_and] at h
    rw [phi_zero X h, zero_mul,
      phi_zero X fun q₁ h₁ b' hb' e => h q₁ h₁ (b' * b⁻¹) (hb'.mul hb.inv) (by rw [← mul_assoc, ← e, mul_inv_cancel_right])]

theorem phi_off (x : GA K N) : baseFn X g δ (part (pQ g) x) = baseFn X g δ x := by
  conv_rhs => rw [← part_mul_compl (pQ g) x]
  have h : ∀ j, evG (g j).w (part (pQ g)ᶜ x) = 1 := fun j => by rw [evalGL_part, if_neg (fun m => m ⟨j, rfl⟩)]
  rw [phi_right X hc hd (mem_iwahoriLevel_and_weight_eq_one_of_trivial X (δ := δ) h).2.1, (mem_iwahoriLevel_and_weight_eq_one_of_trivial X (δ := δ) h).2.2, mul_one]

omit hd in
theorem eventually_mem_iwahoriLevel_nhds_one : ∀ᶠ x in 𝓝 (1 : GA K N), x ∈ iwQ p N g := by
  simp only [mem_iwahoriLevel_iff_localMatrix]
  refine Filter.eventually_all.2 fun j => ?_
  exact (continuous_evalGL (g j).w).continuousAt.eventually ((ArtinAllFields.Loc.isOpen_iwahori₈ (tame hc j)).mem_nhds (by rw [map_one]; exact one_mem _))

theorem isPs_phi : Par.IsPs X (pQ g) δ (baseFn X g δ : GA K N → Rep.trivial R Unit R) where
  off := phi_off X hc hd
  eqv {b t} h a := by
    have hq : X.IsTri (part (pQ g) b) fun i => part (pQ g) (t i) :=
      Par.noBlk_tri.1 (by simpa using Par.tri_part (Par.noBlk_tri (g := (1 : GA K 0)).2 h) (pQ g))
    rw [phi_right X hc hd (up_of_tri X hq), borelWeight_eq_of_isTriangular X hq, Par.wt_part, Set.inter_self, mul_comm]
  sm := (eventually_mem_iwahoriLevel_nhds_one hc).mono fun x hx a => phi_left X hc hd hx a

theorem baseVec_val : (baseVec X g δ).1 = (baseFn X g δ : GA K N → Rep.trivial R Unit R) := by
  rw [baseVec, dif_pos ((Par.mem_ps finite_primeSet).2 (isPs_phi X hc hd))]

omit hc hd

def Phi (X : Side p K) (g : ι → Gen K) (δ : Fin N → (Af K)ˣ →* Rˣ) : (GA K N ⧸ iwQ p N g →₀ R) →ₗ[R] GA K N → R :=
  Finsupp.linearCombination R fun x y => baseFn X g δ (x.out⁻¹ * y)

include hc hd

theorem Phi_single (x y : GA K N) : Phi X g δ (Finsupp.single (x : GA K N ⧸ iwQ p N g) 1) y = baseFn X g δ (x⁻¹ * y) := by
  rw [Phi, Finsupp.linearCombination_single, one_smul]
  obtain ⟨q, e⟩ := QuotientGroup.mk_out_eq_mul (iwQ p N g) x
  rw [e, mul_inv_rev, mul_assoc, phi_left X hc hd (inv_mem q.2)]

theorem Phi_smul (a : GA K N) (c : GA K N ⧸ iwQ p N g →₀ R) (y : GA K N) :
    Phi X g δ (c.mapDomain (a • ·)) y = Phi X g δ c (a⁻¹ * y) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => simp [Finsupp.mapDomain_add, h, h']
  | single x r =>
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    rw [Finsupp.mapDomain_single, ← Finsupp.smul_single_one _ r, ← Finsupp.smul_single_one _ r, map_smul, map_smul,
      Pi.smul_apply, Pi.smul_apply]
    exact congrArg (r • ·) ((Phi_single X hc hd (a * x) y).trans (by rw [Phi_single X hc hd, mul_inv_rev, mul_assoc]))

theorem comb_val (c : GA K N ⧸ iwQ p N g →₀ R) (y : GA K N) :
    ((Finsupp.linearCombination R fun x : GA K N ⧸ iwQ p N g => (ps X (pQ g) δ).ρ x.out (baseVec X g δ)) c).1 y = Phi X g δ c y := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' =>
    rw [map_add, map_add, Pi.add_apply, ← h, ← h']; rfl
  | single x r =>
    rw [Finsupp.linearCombination_single, Phi, Finsupp.linearCombination_single]
    exact congrArg (r • ·) (congrFun (baseVec_val X hc hd) (x.out⁻¹ * y))

theorem toPs_val (c : perm R (iwQ p N g)) (y : GA K N) : ((toPs X g δ).hom c).1 y = Phi X g δ c y := by
  have h : ∃ φ : perm R (iwQ p N g) ⟶ ps X (pQ g) δ,
      ⇑φ.hom = ⇑(Finsupp.linearCombination R fun x : GA K N ⧸ iwQ p N g => (ps X (pQ g) δ).ρ x.out (baseVec X g δ)) :=
    ⟨Rep.ofHom ⟨Finsupp.linearCombination R fun x : GA K N ⧸ iwQ p N g => (ps X (pQ g) δ).ρ x.out (baseVec X g δ),
      fun a => LinearMap.ext fun c => Subtype.ext (funext fun y => ((comb_val X hc hd _ y).trans (Phi_smul X hc hd a c y)).trans
        (comb_val X hc hd c (a⁻¹ * y)).symm)⟩, rfl⟩
  rw [toPs, lin, dif_pos h]
  exact (congrArg (fun z => z.1 y) (congrFun h.choose_spec c)).trans (comb_val X hc hd c y)

end ArtinAllFieldsProofs.PrincipalSeriesSurjectivity
