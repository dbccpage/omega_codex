import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
noncomputable section
namespace TotallyRealModularity.Pg
variable {l : ℕ} [Fact l.Prime]

theorem dual_mono {H H' : Subgroup G} {R : Rep 2 (Ol l)} {r : Rep 2 (ZMod l)} (h : DualRed H R r) (le : H' ≤ H) :
    DualRed H' R r := by
  obtain ⟨i, X, e⟩ := h
  exact ⟨i, X, fun g hg => e g (le hg)⟩

theorem red_one {H : Subgroup G} {R : Rep 2 (Ol l)} {r : Rep 2 (ZMod l)} (h : DualRed H R r) {g : G} (hg : g ∈ H)
    (h1 : r g = 1) : red R g = 1 := by
  obtain ⟨i, X, e⟩ := h
  apply Units.ext
  rw [e g hg, h1]
  simp

theorem red_tr {H : Subgroup G} {R : Rep 2 (Ol l)} {r : Rep 2 (ZMod l)} (h : DualRed H R r) {g : G} (hg : g ∈ H)
    (h0 : (r g).val.trace = 0) : (red R g).val.trace = 0 := by
  obtain ⟨i, X, e⟩ := h
  have t := EllipticTateModule.BigImagePersistence.tr_inv (r g) h0
  rw [e g hg, Matrix.trace_units_conj]
  rw [Matrix.trace_fin_two] at t ⊢
  simp only [Matrix.map_apply, Matrix.transpose_apply]
  rw [← map_add, t, map_zero]

theorem norm_lt {x : Ol l} (h : residue (Ol l) x = 0) : ‖(x : Ql l)‖ < 1 := by
  by_contra hn
  have h1 : ‖(x : Ql l)‖ = 1 := le_antisymm (mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2) (not_lt.1 hn)
  have h0 : (x : Ql l) ≠ 0 := fun e => by simp [e] at h1
  have hu : IsUnit x := IsUnit.of_mul_eq_one
    (⟨(x : Ql l)⁻¹, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [norm_inv, h1, inv_one])⟩ : Ol l) (Subtype.ext (mul_inv_cancel₀ h0))
  exact (IsLocalRing.residue_eq_zero_iff x).1 h hu

theorem eps_neg {g : G} (h : eb l g = -1) : ‖eps l g + 1‖ < 1 := by
  obtain ⟨e, h1, h2⟩ := eps_res (l := l) g
  have h3 : (modCyclotomicCharacter l g : ZMod l) = -1 := h
  rw [h3, map_neg, map_one] at h2
  have := norm_lt (x := e + 1) (by rw [map_add, h2, map_one, neg_add_cancel])
  rwa [show ((e + 1 : Ol l) : Ql l) = eps l g + 1 by rw [← h1]; rfl] at this

theorem box_up {F K : Fld} (fK : FiniteDimensional ℚ K) (h : F ≤ K) {P : Ideal Zb} {R : Rep 2 (Ol l)}
    (hB : TameTaylorWilesSystems.Box 2 1 F P R) : TameTaylorWilesSystems.Box 2 1 K P R := by
  obtain ⟨c, M, d, bd⟩ := hB
  have le : loc K P ≤ loc F P := inf_le_inf_left _ (Gal_anti h)
  exact ⟨PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) fK le ⟨1, by simp⟩ c, M, PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fK le ⟨1, by simp⟩ d, bd⟩

theorem uni_of {R : Rep 2 (Ol l)} {g : G} (h : ((gen R g).val - 1) ^ 2 = 0) : ((R g).val - 1) ^ 2 = 0 := by
  have e : ((gen R g).val - 1) ^ 2 = (algebraMap (Ol l) (Ql l)).mapMatrix (((R g).val - 1) ^ 2) := by
    rw [map_pow, map_sub, map_one]; rfl
  rw [e] at h
  exact Matrix.map_injective (f := algebraMap (Ol l) (Ql l)) Subtype.val_injective (h.trans (Matrix.map_zero _ (map_zero _)).symm)

theorem go_sup {F A B : Fld} (ha : GalOver F A) (hb : ∀ g ∈ Gal F, ∀ h ∈ Gal B, g * h * g⁻¹ ∈ Gal B) :
    GalOver F (A ⊔ B) := by
  refine ⟨ha.1.trans le_sup_left, fun g hg h hh => ?_⟩
  rw [mem_Gal_sup] at hh ⊢
  exact ⟨ha.2 g hg h hh.1, hb g hg h hh.2⟩

theorem conj_mem_galois_imaginaryQuadratic {E : Fld} (h : ImaginaryQuadratic E) (g : G) {x : G} (hx : x ∈ Gal E) : g * x * g⁻¹ ∈ Gal E := by
  simpa using h.conj g⁻¹ hx

theorem unramIn_sup {A B : Fld} (ha : UnramIn l A) (hb : UnramIn l B) : UnramIn l (A ⊔ B) := fun P hP hl g hg =>
  mem_Gal_sup.2 ⟨ha P hP hl hg, hb P hP hl hg⟩

theorem unramIn_of_SplC {E : Fld} (h : EllipticTateModule.SplC l E) : UnramIn l E := fun P hP hl g hg => h P hP hl (Ine_le_Dec P hg)

theorem near_of {F : Fld} {R : Rep 2 (Ol l)} (h : IsRep (Gal F) R) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ g ∈ Gal F ⊓ Gal N, ∀ i j, ‖((gen R g).val - 1) i j‖ ≤ ‖(l : Ql l)‖ := by
  obtain ⟨U, hU, b⟩ := LocalLiftingRing.IsRep.near h (norm_pos_iff.2 (norm_natCast_lt_one_and_ne_zero (l := l)).2)
  obtain ⟨N, f, s⟩ := nhds_Gal hU
  exact ⟨N, f, fun g hg i j => (b g (s hg.2) hg.1 i j).le⟩

theorem le_gal {a b : Fld} (h : Gal b ≤ Gal a) : a ≤ b := fun x hx => by
  have e : x ∈ IntermediateField.fixedField (Gal b) :=
    (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => mem_Gal.1 (h hg) x hx
  rwa [show Gal b = b.fixingSubgroup from rfl, InfiniteGalois.fixedField_fixingSubgroup] at e

theorem conj_neg {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) {d : ℕ} {δ : Qb} (hd : 0 < d) (h : δ ^ 2 = -(d : Qb)) : c δ = -δ := by
  obtain ⟨φ, hφ⟩ := hc
  have e : (c δ) ^ 2 = δ ^ 2 := by rw [← map_pow, h]; simp
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 e).resolve_left fun e1 => ?_
  have h1 := hφ δ
  rw [e1] at h1
  have h2 : φ δ ^ 2 = -(d : ℂ) := by rw [← map_pow, h]; simp
  obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 h1.symm
  rw [hx] at h2
  have h3 : (x ^ 2 : ℝ) = -(d : ℝ) := by exact_mod_cast h2
  have h4 : (0 : ℝ) < d := by exact_mod_cast hd
  nlinarith [sq_nonneg x]

theorem le_real {B K E : Fld} (hB : TR B) (hK : TR K) (hE : ImaginaryQuadratic E) (le : B ≤ K ⊔ E) : B ≤ K := by
  obtain ⟨c, hc⟩ := PolarisedDeformation.hu.conj_ex
  have cB := PolarisedDeformation.hf.tr_conj hB hc
  have cK := PolarisedDeformation.hf.tr_conj hK hc
  obtain ⟨d, δ, hd, h2, rfl⟩ := hE
  refine le_gal fun g hg => ?_
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (g δ) ^ 2 = δ ^ 2 by rw [← map_pow, h2]; simp) with e | e
  · exact Gal_anti le (mem_Gal_sup.2 ⟨hg, mem_Gal_adjoin.2 e⟩)
  · have : c * g ∈ Gal B := Gal_anti le (mem_Gal_sup.2 ⟨mul_mem cK hg, mem_Gal_adjoin.2 (by
      rw [AlgEquiv.mul_apply, e, map_neg, conj_neg hc hd h2, neg_neg])⟩)
    simpa using mul_mem (inv_mem cB) this

theorem irr_mono {k : Type} [Field k] {H H' : Subgroup G} {ρ : Rep 2 k} (h : Irr H ρ) (le : H ≤ H') : Irr H' ρ :=
  fun V hV => h V fun g hg => hV g (le hg)

end TotallyRealModularity.Pg
