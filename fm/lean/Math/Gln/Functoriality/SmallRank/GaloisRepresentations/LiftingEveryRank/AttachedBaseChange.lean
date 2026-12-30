import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
namespace HalfExponentBaseChange
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

def sq (K : Fld) [NumberField K] (P : Ideal Zb) (e : ℤ) : ℂ := (GaloisComparison.qq K P : ℂ) ^ ((e : ℂ) / 2)

lemma qc_ne (K : Fld) [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) : (GaloisComparison.qq K P : ℂ) ≠ 0 := by
  have := hP
  exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne'

lemma sq_ne (K : Fld) [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) (e : ℤ) : sq K P e ≠ 0 := by
  unfold sq
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => qc_ne K hP h.1

lemma sq_add (K : Fld) [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) (e e' : ℤ) :
    sq K P (e + e') = sq K P e * sq K P e' := by
  unfold sq
  rw [← Complex.cpow_add _ _ (qc_ne K hP)]
  congr 1
  push_cast
  ring

lemma sq_two (K : Fld) [NumberField K] (P : Ideal Zb) (a : ℤ) : sq K P (2 * a) = (GaloisComparison.qq K P : ℂ) ^ a := by
  unfold sq
  rw [show (((2 * a : ℤ) : ℂ) / 2) = (a : ℂ) by push_cast; ring, Complex.cpow_intCast]

lemma sq_pow {P : Ideal Zb} {f : ℕ} (hq : GaloisComparison.qq K' P = GaloisComparison.qq K P ^ f) (hP : P.IsMaximal) (e : ℤ) :
    sq K P e ^ f = sq K' P e := by
  unfold sq
  rw [hq, ← Complex.cpow_nat_mul]
  have h1 : (1 : ℝ) < (GaloisComparison.qq K P : ℝ) := by have := hP; exact_mod_cast WeilDeligneTheory.one_lt_residueCard₁₃ K P
  have h0 : (0 : ℝ) < (GaloisComparison.qq K P : ℝ) := zero_lt_one.trans h1
  rw [Complex.cpow_def_of_ne_zero (qc_ne K hP), Nat.cast_pow,
    Complex.cpow_def_of_ne_zero (pow_ne_zero _ (qc_ne K hP))]
  have : Complex.log ((GaloisComparison.qq K P : ℂ) ^ f) = f * Complex.log (GaloisComparison.qq K P : ℂ) := by
    rw [← Complex.natCast_log, ← Nat.cast_pow, ← Complex.natCast_log, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  rw [this]
  congr 1
  ring

def tF (π : Cusp K (Fin n)) (e : ℤ) (P : Ideal Zb) : Multiset ℂ :=
  if hP : P.IsMaximal then (AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)).map fun α => sq K P e * α else 0

lemma hp_eq (π : Cusp K (Fin n)) (e : ℤ) {P : Ideal Zb} (hP : P.IsMaximal) :
    hp π e P hP = AutomorphicRepresentationsGL.polyOf (tF π e P) := by
  simp only [hp, tF, sq, hP, dite_true, AutomorphicRepresentationsGL.polyOf, Multiset.map_map, Function.comp_def]

lemma isAttachedHalfExponent_iff {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} :
    IsAttachedHalfExponent π ι e R ↔ IsRep (Gal K) R ∧ AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ (Sph π) ∧ AutomorphicRepresentationsGL.HasFr K ι (gen R) (tF π e) := by
  constructor
  · rintro ⟨r, B, h⟩
    exact ⟨r, ⟨B, fun P m o => (h P m o).1⟩, B, fun P m o =>
      ⟨ka.unram_gen.2 (h P m o).2.1, fun φ hφ => ((h P m o).2.2 φ hφ).trans (hp_eq π e m)⟩⟩
  · rintro ⟨r, ⟨B, s⟩, B', f⟩
    refine ⟨r, B ∪ B', fun P m o => ⟨s P m fun p hp => o p (Finset.mem_union_left _ hp), ?_⟩⟩
    have f := f P m fun p hp => o p (Finset.mem_union_right _ hp)
    exact ⟨ka.unram_gen.1 f.1, fun φ hφ => (f.2 φ hφ).trans (hp_eq π e m).symm⟩

theorem att_two_mul_iff (π : Cusp K (Fin n)) (ι : Ql l ≃+* ℂ) (e' : ℤ) (R : Rep n (Ol l)) :
    IsAttachedHalfExponent π ι (2 * e') R ↔ PolarisedDeformation.IsAttachedIntegerExponent π ι e' R := by
  have : ∀ P hP, hp π (2 * e') P hP = PolarisedDeformation.hp π e' P hP := fun P hP => by
    simp only [hp, PolarisedDeformation.hp]
    rw [show (((2 * e' : ℤ) : ℂ) / 2) = (e' : ℂ) by push_cast; ring]
    simp only [Complex.cpow_intCast]
  simp only [IsAttachedHalfExponent, PolarisedDeformation.IsAttachedIntegerExponent, this]

lemma tF_map_pow_eq_iff_satake_eq (hK : K ≤ K') (π : Cusp K (Fin n)) (π' : Cusp K' (Fin n)) (e : ℤ) (P : Ideal Zb) (hP : P.IsMaximal) :
    (tF π e P).map (· ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ K K' P) = tF π' e P ↔
      AutomorphicTensorProduct.sat (π'.loc (pt K' P hP).v) = (AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)).map (· ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ K K' P) := by
  have := hP
  obtain ⟨f, -, hq⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hK P
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.relativeResidueDegree_eq_of_pow hq]
  simp only [tF, hP, dite_true, Multiset.map_map, Function.comp_def]
  have e1 : ∀ α : ℂ, (sq K P e * α) ^ f = sq K' P e * α ^ f := fun α => by
    rw [mul_pow, sq_pow hq hP]
  simp only [e1]
  rw [show (fun α : ℂ => sq K' P e * α ^ f) = (fun x => sq K' P e * x) ∘ (· ^ f) from rfl,
    ← Multiset.map_map, (Multiset.map_injective (mul_right_injective₀ (sq_ne K' hP e))).eq_iff, eq_comm]

theorem baseChange_iff_isAttachedHalfExponent {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {e : ℤ} {R : Rep n (Ol l)} (hn : 0 < n) (h : IsAttachedHalfExponent π ι e R)
    (π' : Cusp K' (Fin n)) (hK : K ≤ K') : IsWeakBaseChangeOf π π' ↔ IsAttachedHalfExponent π' ι e R := by
  obtain ⟨r, -, f⟩ := isAttachedHalfExponent_iff.1 h
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l K ι (gen R) (tF π e) inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre r) f
  have fb := F.2.2.2.1 K' hK inferInstance
  have F' := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l K' ι (gen R) _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre (r.mono (Gal_anti hK))) fb
  constructor
  · rintro ⟨h', hn', w⟩
    refine isAttachedHalfExponent_iff.2 ⟨r.mono (Gal_anti hK), ka.sph_AE π', F'.2.1 _ ?_⟩
    refine (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance w).imp fun B hB P m o => (tF_map_pow_eq_iff_satake_eq hK π π' e P m).2 ?_
    exact (ka.satake_baseChange_iff_at_prime h' π π' hn' P m _ rfl).1 (hB P m o m)
  · intro h'
    obtain ⟨-, -, f'⟩ := isAttachedHalfExponent_iff.1 h'
    have u := F'.2.2.1 _ f'
    refine ⟨hK, hn, ?_⟩
    filter_upwards [AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof u] with w hw
    exact (ka.satake_baseChange_iff_at_prime hK π π' hn _ (WeilDeligneTheory.ptV K' w).max w (ka.place_point_of_place w)).2 ((tF_map_pow_eq_iff_satake_eq hK π π' e _ (WeilDeligneTheory.ptV K' w).max).1 hw)

lemma charpoly_eq_of_isAttachedHalfExponent {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R R' : Rep n (Ol l)} (h : IsAttachedHalfExponent π ι e R)
    (h' : IsAttachedHalfExponent π ι e R') : ∀ g ∈ Gal K, (gen R g).val.charpoly = (gen R' g).val.charpoly := fun g hg => by
  obtain ⟨r, -, f⟩ := isAttachedHalfExponent_iff.1 h
  obtain ⟨r', -, f'⟩ := isAttachedHalfExponent_iff.1 h'
  refine ka.charpoly_eq_of_trace_pow_eq₂ ι.toRingHom fun k => ?_
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob ka.cheb inferInstance (f := fun g => ((gen R g).val ^ k).trace)
    (f' := fun g => ((gen R' g).val ^ k).trace) (((continuous_pow k).matrix_trace).comp_continuousOn r.2)
    (((continuous_pow k).matrix_trace).comp_continuousOn r'.2) ?_ hg
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and f f') fun P _ hP φ hφ => ?_
  exact ι.toRingHom.injective ((ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (hP.1.2 φ hφ) k).trans
    (ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (hP.2.2 φ hφ) k).symm)

lemma trace_eq_of_isAttachedHalfExponent {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R R' : Rep n (Ol l)} (h : IsAttachedHalfExponent π ι e R)
    (h' : IsAttachedHalfExponent π ι e R') : ∀ g ∈ Gal K, (gen R g).val.trace = (gen R' g).val.trace := fun g hg => by
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, charpoly_eq_of_isAttachedHalfExponent h h' g hg, ← Matrix.trace_eq_neg_charpoly_nextCoeff]

theorem uniq {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} (hn : 0 < n) (h : IsAttachedHalfExponent π ι e R)
    (R' : Rep n (Ol l)) (h' : IsAttachedHalfExponent π ι e R') :
    (∀ g ∈ Gal K, (gen R g).val.charpoly = (gen R' g).val.charpoly) ∧
    (Irr (Gal K) (gen R) → Iso (Gal K) (gen R) (gen R')) ∧
    (Irr (Gal K) (red R) → ∃ X : GL (Fin n) (Ol l), ∀ g ∈ Gal K, R' g = cj X R g) := by
  have tr := trace_eq_of_isAttachedHalfExponent h h'
  have iso : Irr (Gal K) (gen R) → Iso (Gal K) (gen R) (gen R') := fun i =>
    brauer_nesbitt hn h.1.1.gen h'.1.1.gen i (ka.irr_of_tr hn h'.1.1.gen h.1.1.gen i fun g hg => (tr g hg).symm) tr
  refine ⟨charpoly_eq_of_isAttachedHalfExponent h h', iso, fun i => ?_⟩
  have L := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.lat n l K inferInstance).2 (Gal K) R R' h.1.1 h'.1.1
  have L0 := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.lat n l K inferInstance).2 (Gal K) R R h.1.1 h.1.1 ⟨1, fun g _ => by simp⟩
  obtain ⟨X, hX⟩ := (L (iso (L0.2 i))).1 i
  exact ⟨X, hX⟩

theorem isAttachedHalfExponent_of_iso {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ}
    {R R₂ : Rep n (Ol l)} (h : IsAttachedHalfExponent π ι e R) (r : IsRep (Gal K) R₂)
    (i : Iso (Gal K) (gen R) (gen R₂)) : IsAttachedHalfExponent π ι e R₂ := by
  obtain ⟨-, B, hB⟩ := h
  refine ⟨r, B, fun P hP hO => ?_⟩
  obtain ⟨s, u, f⟩ := hB P hP hO
  obtain ⟨X, hX⟩ := i
  refine ⟨s, fun g hg => gen_inj ?_, fun φ hφ => ?_⟩
  · change gen R₂ g = gen (fun _ => 1) g
    rw [hX g hg.2, show gen R g = 1 by simp [gen, u g hg]]
    simp [gen]
  · rw [hX _ (inv_mem hφ.1), Units.val_mul, Units.val_mul, charpoly_conj]
    exact f φ hφ

theorem eq_of_attached_of_unitary (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) {π π' : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} (hn : 0 < n)
    (u : π.Unitary) (u' : π'.Unitary) (h : IsAttachedHalfExponent π ι e R) (h' : IsAttachedHalfExponent π' ι e R) : π' = π := by
  obtain ⟨r, -, f⟩ := isAttachedHalfExponent_iff.1 h
  obtain ⟨-, -, f'⟩ := isAttachedHalfExponent_iff.1 h'
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l K ι (gen R) (tF π e) inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre r) f
  have E := F.2.2.1 _ f'
  have := hS K {AutomorphicTensorProduct.cf π' hn} {AutomorphicTensorProduct.cf π hn} (by simpa [AutomorphicTensorProduct.Unit] using u') (by simpa [AutomorphicTensorProduct.Unit] using u) ?_
  · exact eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 (Multiset.singleton_inj.1 this))).2
  filter_upwards [AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof E] with w hw
  simp only [tF, (WeilDeligneTheory.ptV K w).max, dite_true] at hw
  have := (Multiset.map_injective (mul_right_injective₀ (sq_ne K (WeilDeligneTheory.ptV K w).max e))) hw
  have key : ∀ v : AutomorphicTensorProduct.Pl K, (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v = v →
      AutomorphicTensorProduct.sat (π.loc (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v) =
        AutomorphicTensorProduct.sat (π'.loc (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v) →
      AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf π' hn} v = AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf π hn} v := by
    rintro v rfl h
    simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
    exact h.symm
  exact key w (ka.place_point_of_place w) this

lemma tF_map_mul_zpow_neg (π : Cusp K (Fin n)) (e a : ℤ) :
    (fun P => (tF π e P).map (· * (GaloisComparison.qq K P : ℂ) ^ (-a))) = tF π (e - 2 * a) := by
  funext P
  unfold tF
  split_ifs with hP
  · simp only [Multiset.map_map, Function.comp_def]
    congr 1; funext α
    rw [sub_eq_add_neg, ← mul_neg, sq_add K hP, sq_two]
    ring_nf
  · simp

theorem isAttachedHalfExponent_twist_cyclotomic {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} (h : IsAttachedHalfExponent π ι e R) (a : ℤ)
    {θ : G → (Ol l)ˣ} (hθ : ∀ g, ((θ g : Ol l) : Ql l) = eps l g ^ a) : IsAttachedHalfExponent π ι (e - 2 * a) (TensorProductLifting.tw R θ) := by
  obtain ⟨r, s, f⟩ := isAttachedHalfExponent_iff.1 h
  have F := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l K ι (gen R) (tF π e) inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre r) f).2.2.2.2.1 a
  have eq : gen (TensorProductLifting.tw R θ) = AutomorphicRepresentationsGL.twE (gen R) a := funext (ka.gen_tw hθ)
  refine isAttachedHalfExponent_iff.2 ⟨⟨fun x hx y hy => gen_inj ?_, ?_⟩, s, ?_⟩
  · have := F.1.1 x hx y hy
    rw [← eq] at this
    exact this.trans (map_mul (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l))) _ _).symm
  · rw [eq]; exact F.1.2
  · rw [eq, ← tF_map_mul_zpow_neg]; exact F.2.2

theorem tw_clause {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} (h : IsAttachedHalfExponent π ι e R) (c : ℤ)
    (θ : G → (Ol l)ˣ) (hθ : ∀ g, eps l g ^ c * ((θ g : Ol l) : Ql l) = 1) : IsAttachedHalfExponent π ι (e + 2 * c) (TensorProductLifting.tw R θ) := by
  have h1 : ∀ g, ((θ g : Ol l) : Ql l) = eps l g ^ (-c) := fun g => by
    rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right (hθ g)
  have := isAttachedHalfExponent_twist_cyclotomic h (-c) h1
  rwa [mul_neg, sub_neg_eq_add] at this

end HalfExponentBaseChange
end AutomorphyLifting.E
