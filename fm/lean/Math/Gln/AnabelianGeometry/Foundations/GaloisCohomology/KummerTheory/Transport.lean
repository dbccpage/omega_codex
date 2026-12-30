import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.TransportStatement
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaIndex.IteratedCongruencesKummer

noncomputable section

namespace PadicSections
namespace G
namespace KummerCharacterTransport

open HE LFunctionModPrime KummerReductionSourceData

section
variable {K Om : Type} [Field K] [Field Om] [Algebra K Om]

theorem aut_apply (φ : Om ≃ₐ[K] AlgebraicClosure K) (g : Om ≃ₐ[K] Om) (x : AlgebraicClosure K) :
    φ.autCongr g x = φ (g (φ.symm x)) := rfl

theorem mem_kO_iff_algEquiv_mem (φ : Om ≃ₐ[K] AlgebraicClosure K) (p : ℕ) (x : Om) :
    x ∈ kO Om p ↔ φ x ∈ kO (AlgebraicClosure K) p := by
  unfold kO
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun n => and_congr_right fun _ => ?_
  rw [← map_pow, φ.injective.eq_iff]

theorem val_lt_iff (φ : Om ≃ₐ[K] AlgebraicClosure K) (w : ValuationSubring (AlgebraicClosure K))
    (a : Om) : (w.comap φ.toRingHom).valuation a < 1 ↔ w.valuation (φ a) < 1 := by
  have h := valuation_comap_le_iff₂ φ.toRingHom w 1 a
  rw [map_one, map_one] at h
  rw [← not_le, ← not_le, h]
  rfl

theorem inO_comap_iff_autCongr (φ : Om ≃ₐ[K] AlgebraicClosure K) (w : ValuationSubring (AlgebraicClosure K))
    (g : Om ≃ₐ[K] Om) : InO g (w.comap φ.toRingHom) ↔ InO (φ.autCongr g) w := by
  unfold InO
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun b => ?_, fun b hb => ?_⟩
    · have := h1 (φ.symm b)
      simp only [ValuationSubring.mem_comap] at this
      rw [aut_apply]
      convert this using 2 <;> first | rfl | exact (φ.apply_symm_apply b).symm
    · have hb' : φ.symm b ∈ w.comap φ.toRingHom := by
        rw [ValuationSubring.mem_comap]; simpa using hb
      have := (val_lt_iff φ w _).1 (h2 _ hb')
      rw [aut_apply]
      simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · have := h1 (φ a)
      simp only [ValuationSubring.mem_comap]
      rw [aut_apply] at this
      simpa using this
    · rw [ValuationSubring.mem_comap] at ha
      have := h2 (φ a) ha
      rw [aut_apply] at this
      rw [val_lt_iff]
      simpa using this

end

section
variable {K Om : Type} [Field K] [Field Om] [Algebra K Om]

theorem aut_symm_apply (φ : Om ≃ₐ[K] AlgebraicClosure K) (h : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (x : Om) : (φ.autCongr.symm h) x = φ.symm (h (φ x)) := by
  have := congrArg (fun f : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K => f (φ x))
    (φ.autCongr.apply_symm_apply h)
  simp only [aut_apply, AlgEquiv.symm_apply_apply] at this
  rw [← this, AlgEquiv.symm_apply_apply]

theorem comap_ne_top (φ : Om ≃ₐ[K] AlgebraicClosure K) {w : ValuationSubring (AlgebraicClosure K)}
    (hw : w ≠ ⊤) : w.comap φ.toRingHom ≠ ⊤ := by
  intro h
  apply hw
  rw [eq_top_iff]
  intro z _
  have : φ.symm z ∈ w.comap φ.toRingHom := by rw [h]; trivial
  rw [ValuationSubring.mem_comap] at this
  simpa using this

theorem comap_comap_K (φ : Om ≃ₐ[K] AlgebraicClosure K) (w : ValuationSubring (AlgebraicClosure K)) :
    (w.comap φ.toRingHom).comap (algebraMap K Om) = w.comap (algebraMap K (AlgebraicClosure K)) := by
  ext a
  simp only [ValuationSubring.mem_comap]
  show φ (algebraMap K Om a) ∈ w ↔ _
  rw [AlgEquiv.commutes]

theorem comap_symm (φ : Om ≃ₐ[K] AlgebraicClosure K) (w : ValuationSubring Om) :
    (w.comap φ.symm.toRingHom).comap φ.toRingHom = w := by
  ext a
  simp only [ValuationSubring.mem_comap]
  show φ.symm (φ a) ∈ w ↔ _
  rw [AlgEquiv.symm_apply_apply]

end

theorem tr_holds : ClosureIsomorphismTransport := by
  intro p _ kk K Om _ _ _ _ _ φ om Q l io ep y ga
  have F1 : ∀ g : Om ≃ₐ[K] Om, (φ.autCongr g (φ y) = φ y ↔ g y = y) := by
    intro g; rw [aut_apply, φ.symm_apply_apply, φ.injective.eq_iff]
  have F2 : ∀ g : Om ≃ₐ[K] Om, (∀ x ∈ kO (AlgebraicClosure K) p, φ.autCongr g x = x) ↔
      (∀ x ∈ kO Om p, g x = x) := by
    intro g
    constructor
    · intro h x hx
      have := h (φ x) ((mem_kO_iff_algEquiv_mem φ p x).1 hx)
      rw [aut_apply, φ.symm_apply_apply, φ.injective.eq_iff] at this
      exact this
    · intro h x hx
      rw [aut_apply, h _ ((mem_kO_iff_algEquiv_mem φ p _).2 (by simpa using hx)), φ.apply_symm_apply]
  have F3 : ∀ g : Om ≃ₐ[K] Om,
      chi om io (fun x => ep (φ.symm x)) (φ y) (φ.autCongr g) = chi om io ep y g := by
    intro g
    unfold chi
    rw [aut_apply, φ.symm_apply_apply, ← map_div₀]
    simp only [AlgEquiv.symm_apply_apply]
  have Fs : ∀ h : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, φ.autCongr (φ.autCongr.symm h) = h :=
    fun h => φ.autCongr.apply_symm_apply h
  refine ⟨fun S' ka => ?_, fun ka => ?_, fun b hb => ?_⟩
  · show _ ↔ _
    simp only [ContinuousModLCharacterSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c1, c2, ⟨E, hE, hEk⟩, c4, c5⟩
      refine ⟨fun h' hn => ?_, fun h1 h2 hh1 hh2 => ?_, ⟨E.map φ.toAlgHom, ?_, fun h' hfix => ?_⟩,
        fun w' hw' hS h' hin => ?_, fun g' h' hg' hh' => ?_⟩
      · rw [← Fs h']
        apply c1
        rintro ⟨ha, hb⟩
        apply hn
        rw [← Fs h']
        exact ⟨(F1 _).2 ha, (F2 _).2 hb⟩
      · obtain ⟨g1, rfl⟩ : ∃ g, φ.autCongr g = h1 := ⟨_, Fs h1⟩
        obtain ⟨g2, rfl⟩ : ∃ g, φ.autCongr g = h2 := ⟨_, Fs h2⟩
        rw [← map_mul]
        exact c2 _ _ ⟨(F1 _).1 hh1.1, (F2 _).1 hh1.2⟩ ⟨(F1 _).1 hh2.1, (F2 _).1 hh2.2⟩
      · exact (IntermediateField.equivMap E φ.toAlgHom).toLinearEquiv.finiteDimensional
      · rw [← Fs h']
        apply hEk
        intro x hx
        rw [aut_symm_apply, hfix (φ x) ⟨x, hx, rfl⟩, φ.symm_apply_apply]
      · rw [← Fs h']
        refine c4 (w'.comap φ.toRingHom) (comap_ne_top φ hw') (by rw [comap_comap_K]; exact hS) _ ?_
        rw [inO_comap_iff_autCongr, Fs]; exact hin
      · obtain ⟨g, rfl⟩ : ∃ g, φ.autCongr g = g' := ⟨_, Fs g'⟩
        obtain ⟨h, rfl⟩ : ∃ g, φ.autCongr g = h' := ⟨_, Fs h'⟩
        rw [← map_inv, ← map_mul, ← map_mul, F3]
        exact c5 _ _ ((F2 _).1 hg') ⟨(F1 _).1 hh'.1, (F2 _).1 hh'.2⟩
    · rintro ⟨c1, c2, ⟨E, hE, hEk⟩, c4, c5⟩
      refine ⟨fun g hn => ?_, fun g1 g2 hg1 hg2 => ?_, ⟨E.map φ.symm.toAlgHom, ?_, fun g hfix => ?_⟩,
        fun w hw hS g hin => ?_, fun g h hg hh => ?_⟩
      · apply c1
        rintro ⟨ha, hb⟩
        exact hn ⟨(F1 _).1 ha, (F2 _).1 hb⟩
      · rw [map_mul]
        exact c2 _ _ ⟨(F1 _).2 hg1.1, (F2 _).2 hg1.2⟩ ⟨(F1 _).2 hg2.1, (F2 _).2 hg2.2⟩
      · exact (IntermediateField.equivMap E φ.symm.toAlgHom).toLinearEquiv.finiteDimensional
      · apply hEk
        intro x hx
        rw [aut_apply, hfix (φ.symm x) ⟨x, hx, rfl⟩, φ.apply_symm_apply]
      · have hw' : w.comap φ.symm.toRingHom ≠ ⊤ := by
          intro h
          apply hw
          rw [← comap_symm φ w, h]
          ext a; simp
        refine c4 (w.comap φ.symm.toRingHom) hw' ?_ _ ?_
        · rw [← comap_comap_K φ (w.comap φ.symm.toRingHom), comap_symm]; exact hS
        · rw [← inO_comap_iff_autCongr φ (w.comap φ.symm.toRingHom), comap_symm]; exact hin
      · rw [map_mul, map_mul, map_inv, ← F3]
        exact c5 _ _ ((F2 _).2 hg) ⟨(F1 _).2 hh.1, (F2 _).2 hh.2⟩
  · funext g
    simp only [TwistedConjugationOperator, LinearMap.smul_apply, LinearMap.funLeft_apply, Pi.smul_apply, smul_eq_mul,
      map_mul, map_inv, F3]
  · obtain ⟨⟨-, -, ⟨hbij, h1, hadd⟩, hy, hga⟩, hk⟩ := hb
    refine ⟨⟨inferInstance, inferInstance, ⟨⟨fun _ _ => trivial, fun x hx x' hx' hxx => ?_,
      fun z _ => ?_⟩, by simpa using h1, fun x hx x' hx' => ?_⟩, ?_, fun x hx => ?_⟩, fun x => ?_⟩
    · have := hbij.injOn ((mem_kO_iff_algEquiv_mem φ p _).2 (by simpa using hx))
        ((mem_kO_iff_algEquiv_mem φ p _).2 (by simpa using hx')) hxx
      exact φ.symm.injective this
    · obtain ⟨x, hx, rfl⟩ := hbij.surjOn (Set.mem_univ z)
      exact ⟨φ x, (mem_kO_iff_algEquiv_mem φ p x).1 hx, by simp⟩
    · have hx1 : φ.symm x ∈ kO Om p := (mem_kO_iff_algEquiv_mem φ p _).2 (by simpa using hx)
      have hx2 : φ.symm x' ∈ kO Om p := (mem_kO_iff_algEquiv_mem φ p _).2 (by simpa using hx')
      simp only [map_add, map_mul]
      exact hadd _ hx1 _ hx2
    · rw [← map_pow, hy, AlgEquiv.commutes]
    · have hx1 : φ.symm x ∈ kO Om p := (mem_kO_iff_algEquiv_mem φ p _).2 (by simpa using hx)
      rw [aut_apply, hga _ hx1, map_pow, φ.apply_symm_apply]
    · simp only [AlgEquiv.commutes]
      rw [← hk x, ← AlgEquiv.commutes φ.symm]

end KummerCharacterTransport
end G
end PadicSections
