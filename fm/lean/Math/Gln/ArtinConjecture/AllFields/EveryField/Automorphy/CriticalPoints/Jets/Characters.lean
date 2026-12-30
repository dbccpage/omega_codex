import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalGroup
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.GaloisWeilCharacters
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalJets
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (Dom IntegerSubring₂ InV PrimeOutsideSet Pins IsPin)
open scoped Matrix
open ArtinSoluble.L (HasDeg)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {E 𝒦 : PField p}

theorem moves_mul {g c : 𝔾 p} (h : D.Moves g) (m : c ∈ D.F) : D.Moves (g * c) := by
  have a {x y} : x * y ∈ D.B.LimitFieldOfE ↔ (x ∈ D.B.LimitFieldOfE ↔ y ∈ D.B.LimitFieldOfE) := Subgroup.mul_mem_iff_of_index_two D.B.index_EL_eq_two
  have b {x y} : x * y ∈ D.B.E₀ ↔ (x ∈ D.B.E₀ ↔ y ∈ D.B.E₀) := Subgroup.mul_mem_iff_of_index_two D.B.index_E₀
  have k {c} (m : c ∈ D.F) (e : c ∈ D.B.LimitFieldOfE) : c ∈ D.B.E₀ := D.k_le_E₀ ⟨m, D.E_eq.ge e⟩
  have n : complexConjugation p ∉ D.B.LimitFieldOfE := fun e => D.c_notMem ⟨D.c_mem, D.E_eq.ge e⟩
  have e : c ∈ D.B.LimitFieldOfE ↔ c ∈ D.B.E₀ := ⟨k m, by simpa [a, b, n, D.B.complexConjugation_notMem_E₀, not_imp_not] using k (mul_mem m D.c_mem)⟩
  exact ⟨by rw [map_mul, h.1, D.sgn_F c m, one_mul], by rw [a, b, e, h.2, not_iff]⟩

theorem carry_pin (v : WildPrime D.K) {e : 𝒦.fixingSubgroup ≃ₜ* Dec (base D v).1} (h : IsPin D e) :
    ∃ e' : 𝒦.fixingSubgroup ≃ₜ* Dec v.1, IsPin D e' ∧ ∀ s, (e' s).1.1 = carry D v * (e s).1.1 * (carry D v)⁻¹ := by
  let f := MulEquiv.ofBijective (Lo.pull v) ⟨fun a b e => by simpa [Lo.pull_val] using congrArg (·.1.1) e, Lo.pull_onto⟩
  let e' := e.trans (⟨f.symm, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := f.toEquiv) Lo.pull_cont, Lo.pull_cont⟩ : _ ≃ₜ* Dec v.1)
  have k (s) : (e' s).1.1 = carry D v * (e s).1.1 * (carry D v)⁻¹ := eq_mul_inv_of_mul_eq (Lo.pull_iff.1 (f.apply_symm_apply _))
  obtain ⟨g, pl, mv, fl, eq⟩ := h
  obtain ⟨m, c⟩ := Lo.carry_spec v
  have d (s) : D.B.dec (g * (carry D v)⁻¹) s = carry D v * D.B.dec g s * (carry D v)⁻¹ := by simp [D.B.dec_apply, mul_assoc]
  refine ⟨e', ⟨_, by rw [D.B.place_mul, inv_inv, pl, c], moves_mul mv (inv_mem m), .trans ?_ fl, fun s => by rw [k, eq, d]⟩, k⟩
  refine congrArg IntermediateField.fixedField (Subgroup.ext fun s => show D.B.dec _ s ∈ D.F ↔ D.B.dec _ s ∈ D.F from ?_)
  rw [d, mul_mem_cancel_right (inv_mem m), mul_mem_cancel_left m]

theorem carried {Y} (U : Pins D Y 𝒦) : ∃ U : Pins D Y 𝒦, Carried U := by
  let π (v : InV D) : InV D := ⟨base D v, (Lo.base_mem_VV_iff v.1).2 v.2⟩
  choose e pin eq using fun v : InV D => carry_pin v.1 (U.pin (π v))
  refine ⟨⟨e, pin, fun v => ?_, U.stable, π⟩, fun v => ⟨rfl, fun s => ?_⟩⟩
  · obtain ⟨g, m, h⟩ := U.mem (π v)
    exact ⟨_, U.stable g m _ (inv_mem (Lo.carry_spec v.1).1), fun s => by rw [eq, h]; simp [D.B.dec_apply, mul_assoc]⟩
  dsimp only
  rw [eq, eq, show carry D (π v) = 1 from if_pos (Lo.base_base _), inv_mul_cancel_right, one_mul, inv_one, mul_one]
  exact congrArg (fun u => _ * (U.e u s).1.1) (show π v = π (π v) from Subtype.ext (Lo.base_base _).symm)

variable {v : D.K.Prime} {e : 𝒦.fixingSubgroup ≃ₜ* Dec v} {B : Dom E} (b : B.Pt)

theorem pin_eps (h : IsPin D e) (s) : D.K.ε (e s).1 = EveryFieldAutomorphy.epsL s.1 := h.elim fun _ h => (congrArg (eps p) (h.2.2.2 s)).trans D.B.eps_dec

open L.Blk (exists_weil_iff gal deg) in
theorem pin_frob (h : IsPin D e) {s} (f : v.place.IsFrob D.K.G (e s).1.1) : HasDeg s.1 (EveryFieldAutomorphy.resDeg 𝒦) := by
  rw [h.resDeg]
  obtain ⟨g, pl, -, -, he⟩ := h
  obtain ⟨t, d⟩ := L.Blk.deg_surjective (p := p) 1
  have q := pl ▸ An.Find.isFrobQ_dec D.B g ((exists_weil_iff _ 1).1 ⟨t, rfl, d⟩)
  obtain ⟨y, m, i⟩ := (Place.Aux.resDeg_dvd_iff q D.K.K (v.place.resDeg D.K.G)).1 dvd_rfl
  have k := mul_mem i ((Place.IsFrob.isFrob_iff ⟨m, _, q, i⟩).1 f).1
  generalize v.place.resDeg D.K.G = r at k
  rw [mul_assoc, mul_inv_cancel_left, he, ← map_pow, ← map_inv, ← map_mul, ← pl, D.B.dec_mem_I] at k
  obtain ⟨w, a, z⟩ := (exists_weil_iff _ _).2 k
  exact (exists_weil_iff _ _).1 ⟨t ^ r * w, by simp [a], by unfold deg at *; simp [d, z]⟩

theorem nonunit_iff {a : B} : ¬ IsUnit a ↔ ‖b.f a‖ < 1 := ⟨b.lt a, fun l u => u.exists_right_inv.elim fun c e =>
  (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) l (b.le c)).ne (by rw [← norm_mul, ← map_mul, e]; simp)⟩

theorem tors_one (δ : Dec v →* B) (c : IsCont B δ) (sm : ∀ g, ¬ IsUnit (δ g - 1)) {g : Dec v} (h : ↑g ∈ Tors v) (one : b.f (δ g) = 1) : δ g = 1 := by
  obtain ⟨m, m0, e⟩ := h.2.exists_pow_eq_one
  suffices δ (g ^ m) = 1 by
    have k := geom_sum_mul (δ g) m
    rw [← map_pow, this, sub_self] at k
    exact sub_eq_zero.1 ((mul_eq_zero.1 k).resolve_left fun z => m0.ne' (by simpa [one] using congrArg b.f z))
  let i : v.D →ₜ* Dec v := ⟨⟨⟨fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩, rfl⟩, fun _ _ => rfl⟩, by dsimp; fun_prop⟩
  obtain ⟨x, rfl⟩ : ∃ x, i x = g := ⟨⟨g.1, g.2, g.1.2⟩, rfl⟩
  have k : toCl v.D Set.univ (x ^ m) = 1 := by rw [map_pow, ← cl_coe]; exact e
  refine RankInduction₂.Rep.krull fun a => ?_
  let f := ((Ideal.Quotient.mk (maximalIdeal B ^ (a + 1))).toMonoidHom.comp (δ.comp i.toMonoidHom)).toHomUnits
  have K (x) : x ∈ f.ker ↔ δ (i x) - 1 ∈ maximalIdeal B ^ (a + 1) := Units.ext_iff.trans Ideal.Quotient.eq
  rw [Ideal.Quotient.eq, ← map_pow, ← K]
  refine (show clKer v.D .univ ≤ f.ker from sInf_le ⟨Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, Abelianization.commutator_subset_ker _, ⟨a + 1, fun y => ?_⟩, by simp⟩)
    ((QuotientGroup.eq_one_iff _).1 k)
  · exact (isCont_self_iff.1 (c.comp (map_continuous i)) (a + 1) 1).mono fun z h => (K z).2 (by simpa only [map_one] using h)
  · rw [K, map_pow, map_pow]; exact Iwasawa.pow_pow_sub_one_mem B.p_nonunit (sm _) _

theorem exists_char (pin : IsPin D e) (δ : 𝒦.fixingSubgroup →* B) (c : IsCont B δ) {h : ℤ} {z : B.Pt → _}
    (mk : ∀ b s, HasDeg s.1 (EveryFieldAutomorphy.resDeg 𝒦) → b.f (δ s) = EveryFieldAutomorphy.toQ (EveryFieldAutomorphy.epsL s.1) ^ h * z b) :
    ∃ χ : Dec v →* B, IsCont B χ ∧ (∀ s, χ (if up v then e s else (e s)⁻¹) = δ s) ∧ ∀ (g : Dec v) (b : B.Pt),
      (g.1.1 ∈ v.place.I → b.f (χ (if up v then g else g⁻¹)) = EveryFieldAutomorphy.toQ (D.K.ε g.1) ^ h) ∧
      (g.1 = frob v → b.f (χ (if up v then g else g⁻¹)) = EveryFieldAutomorphy.toQ (D.K.ε g.1) ^ h * z b) := by
  obtain ⟨χ, c, eq⟩ : ∃ χ : Dec v →* B, IsCont B χ ∧ ∀ g, χ (if up v then g else g⁻¹) = δ (e.symm g) := by
    have c := c.comp (map_continuous e.symm)
    cases up v
    exacts [⟨⟨⟨fun g => δ (e.symm g⁻¹), by simp⟩, by simp [mul_comm]⟩, c.comp continuous_inv, by simp⟩, ⟨δ.comp e.symm.toMonoidHom, c, fun _ => rfl⟩]
  refine ⟨χ, c, by simp [eq], fun g b => ?_⟩
  have k (g : Dec v) (f : v.place.IsFrob D.K.G g.1.1) : b.f (δ (e.symm g)) = EveryFieldAutomorphy.toQ (D.K.ε g.1) ^ h * z b := by
    obtain ⟨s, rfl⟩ := e.surjective g
    rw [e.symm_apply_apply, pin_eps pin, mk b s (pin_frob pin f)]
  rw [eq]
  refine ⟨fun i => ?_, fun f => k g (f ▸ isFrob_frob v)⟩
  obtain ⟨φ, f⟩ : ∃ φ : Dec v, v.place.IsFrob D.K.G φ.1.1 := ⟨⟨_, frob_mem v⟩, isFrob_frob v⟩
  refine (((Group.isUnit (e.symm φ)).map δ).map b.f).mul_left_cancel ?_
  rw [← map_mul, ← map_mul, ← map_mul, k φ f, k _ (f.isFrob_iff.2 (by rw [Subgroup.coe_mul, Subgroup.coe_mul, inv_mul_cancel_left]; exact ⟨i, g.1.2⟩))]
  simp only [EveryFieldAutomorphy.toQ, Subgroup.coe_mul, map_mul, Units.val_mul, PadicInt.coe_mul, mul_zpow]; ring

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalJets
