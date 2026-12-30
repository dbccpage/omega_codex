import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.Statement
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.QuadraticDatum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.QuadraticStep
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.SingleIsobaricComponent
open ArtinGalois.Fam ArtinGalois.Fam.HeckePolysInterpolate
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

section fields
variable {B : Base} {D : Datum B} (A : F0 D)

theorem eq_K2 {L : Fld} (h : A.IsCharFieldExtension L) : L = ArtinGaloisProofs.DescentQuadraticField.K2 A :=
  calc L = IntermediateField.fixedField L.fixingSubgroup := (InfiniteGalois.fixedField_fixingSubgroup L).symm
    _ = IntermediateField.fixedField (ArtinGaloisProofs.DescentQuadraticField.K2 A).fixingSubgroup := by
        congr 1; ext g; exact (h g).trans (ArtinGaloisProofs.DescentQuadraticField.gal_K2 A g).symm
    _ = _ := InfiniteGalois.fixedField_fixingSubgroup _

theorem lies_unique {K : Fld} [NumberField K] {P : Ideal Zb} {w w' : RamanujanSelberg.Pl K} (h : Lies P w) (h' : Lies P w') :
    w = w' :=
  HeightOneSpectrum.ext (h.2.symm.trans h'.2)

theorem p_mem {K : Fld} [NumberField K] {P : Ideal Zb} {w : RamanujanSelberg.Pl K} (h : Lies P w) (p : ℕ) :
    (p : 𝓞 K) ∈ w.asIdeal ↔ (p : Zb) ∈ P := by
  rw [← h.2]
  show algebraMap (𝓞 K) Zb (p : 𝓞 K) ∈ P ↔ _
  rw [map_natCast]

theorem below [NumberField (ArtinGaloisProofs.DescentQuadraticField.K2 A)] {w' : RamanujanSelberg.Pl (ArtinGaloisProofs.DescentQuadraticField.K2 A)} {P : Ideal Zb} (hP : Lies P w') :
    ∃ (w : RamanujanSelberg.Pl D.K) (e : ℕ) (g : AbsGaloisRat), Lies P w ∧ LiesOverWithResidueDegree w' w e ∧ IsFrob (ArtinGaloisProofs.DescentQuadraticField.K2 A) P g ∧ 0 < e := by
  have := hP.1
  have hm : (P.under (𝓞 D.K)).IsMaximal := Ideal.IsMaximal.under (𝓞 D.K) P
  let w : RamanujanSelberg.Pl D.K := ⟨P.under (𝓞 D.K), hm.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField D.K)⟩
  have hw : Lies P w := ⟨hP.1, rfl⟩
  obtain ⟨f, hf⟩ := CharactersWithLocalConditions.exists_frob D.K P
  obtain ⟨w'', h1, -, h3, h4⟩ := ArtinGaloisProofs.DescentQuadraticField.frob_K2 A w P f hw hf
  obtain rfl := lies_unique hP h1
  rcases A.ωpm f with e | e
  · exact ⟨w, 1, f, hw, (h3 e).2, (h3 e).1, one_pos⟩
  · exact ⟨w, 2, f ^ 2, hw, (h4 e).2, (h4 e).1, two_pos⟩

end fields

section comb
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']

theorem multiset_map_finset_sum₁₂ {ι : Type} (s : Finset ι) (m : ι → Multiset ℂ) (f : ℂ → ℂ) :
    (∑ i ∈ s, m i).map f = ∑ i ∈ s, (m i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) m s

def comb (S : RamanujanSelberg.RealIsobaricSum K) (T : Fin S.r → RamanujanSelberg.RealIsobaricSum K') : RamanujanSelberg.RealIsobaricSum K' where
  r := ∑ i, (T i).r
  f k := (T (finSigmaFinEquiv.symm k).1).f (finSigmaFinEquiv.symm k).2
  x k := S.x (finSigmaFinEquiv.symm k).1

theorem r_pos (S : RamanujanSelberg.RealIsobaricSum K) (h : 0 < S.rank) : 0 < S.r := by
  rcases Nat.eq_zero_or_pos S.r with h0 | h0
  · exfalso
    have : IsEmpty (Fin S.r) := by rw [h0]; infer_instance
    simp [RamanujanSelberg.RealIsobaricSum.rank] at h
  · exact h0

theorem comb_r (S : RamanujanSelberg.RealIsobaricSum K) (T : Fin S.r → RamanujanSelberg.RealIsobaricSum K') (h : ∀ i, 0 < (T i).r) : S.r ≤ (comb S T).r := by
  show S.r ≤ ∑ i, (T i).r
  calc S.r = ∑ _i : Fin S.r, 1 := by simp
    _ ≤ ∑ i, (T i).r := Finset.sum_le_sum fun i _ => h i

theorem q_eq {w : RamanujanSelberg.Pl K} {w' : RamanujanSelberg.Pl K'} {e : ℕ} (h : Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal ^ e) :
    RamanujanSelberg.q w' = RamanujanSelberg.q w ^ e := by
  unfold RamanujanSelberg.q; rw [h]; push_cast; rfl

theorem zero_notMem_isobaric_satake (S : RamanujanSelberg.RealIsobaricSum K) {w : RamanujanSelberg.Pl K} {a : Multiset ℂ} (h : S.HasIsobaricSatakeParameters w a) : (0 : ℂ) ∉ a := by
  obtain ⟨b, hb, rfl⟩ := h
  intro h0
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 h0
  obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 hi
  have hq : (0 : ℝ) < RamanujanSelberg.q w ^ (-S.x i) := Real.rpow_pos_of_pos (by
    unfold RamanujanSelberg.q
    have : Ideal.absNorm w.asIdeal ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    exact_mod_cast Nat.pos_of_ne_zero this) _
  have hq' : ((RamanujanSelberg.q w ^ (-S.x i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have : z = 0 := (mul_eq_zero.1 hz0).resolve_right hq'
  subst this
  exact ArtinGaloisProofs.WeakTransferDataEquality.sat_zero (S.f i).cusp.ne (hb i) hz

theorem comb_sat (S : RamanujanSelberg.RealIsobaricSum K) (T : Fin S.r → RamanujanSelberg.RealIsobaricSum K') (hu : ∀ i, (T i).Unitary) {w : RamanujanSelberg.Pl K}
    {w' : RamanujanSelberg.Pl K'} {e : ℕ} (hq : RamanujanSelberg.q w' = RamanujanSelberg.q w ^ e) {a : Multiset ℂ} (b : Fin S.r → Multiset ℂ)
    (ha : a = ∑ i, (b i).map fun z : ℂ => z * ((RamanujanSelberg.q w ^ (-S.x i) : ℝ) : ℂ))
    (hT : ∀ i, (T i).HasIsobaricSatakeParameters w' ((b i).map (· ^ e))) : (comb S T).HasIsobaricSatakeParameters w' (a.map (· ^ e)) := by
  choose c hc hce using hT
  refine ⟨fun k => c (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2, fun k => hc _ _, ?_⟩
  have hce' : ∀ i, (b i).map (· ^ e) = ∑ j, c i j := fun i => by
    rw [hce i]; refine Finset.sum_congr rfl fun j _ => ?_; rw [hu i j]; simp
  have hq0 : (0 : ℝ) ≤ RamanujanSelberg.q w := Nat.cast_nonneg _
  have hrp : ∀ i, ((RamanujanSelberg.q w' ^ (-S.x i) : ℝ) : ℂ) = ((RamanujanSelberg.q w ^ (-S.x i) : ℝ) : ℂ) ^ e := fun i => by
    rw [hq, ← Complex.ofReal_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq0, ← Real.rpow_mul hq0, mul_comm]
  let F : (Σ i : Fin S.r, Fin (T i).r) → Multiset ℂ := fun p =>
    (c p.1 p.2).map fun z : ℂ => z * ((RamanujanSelberg.q w' ^ (-S.x p.1) : ℝ) : ℂ)
  show a.map (· ^ e) = ∑ k : Fin (∑ i, (T i).r), F (finSigmaFinEquiv.symm k)
  rw [Equiv.sum_comp finSigmaFinEquiv.symm F, Fintype.sum_sigma, ha, multiset_map_finset_sum₁₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ = ∑ j, (c i j).map (fun z : ℂ => z * ((RamanujanSelberg.q w' ^ (-S.x i) : ℝ) : ℂ))
  rw [← multiset_map_finset_sum₁₂, ← hce', Multiset.map_map, Multiset.map_map, hrp]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp [mul_pow]

end comb
end ArtinGaloisProofs.SingleIsobaricComponent
