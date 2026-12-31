import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.BijectiveInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
set_option autoImplicit false
open scoped Classical
open Matrix NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.e_e53
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.Aut ArtinGalois.E ArtinGalois.BaseChangeIntermediate
variable {F : Type} [Field F] [NumberField F] {r : LocalCorrespondence.Rec}

theorem badOf {P : RamanujanSelberg.Pl F → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∃ bad : Finset ℕ, ∀ l : ℕ, l.Prime → l ∉ bad → ∀ v : RamanujanSelberg.Pl F, (l : 𝓞 F) ∈ v.asIdeal → P v := by
  refine ⟨(eventually_cofinite.1 h).toFinset.biUnion fun v => (Ideal.absNorm v.asIdeal).primeFactors, fun l hl hb v hv => ?_⟩
  by_contra hP
  refine hb (Finset.mem_biUnion.2 ⟨v, (Set.Finite.mem_toFinset _).2 hP, Nat.mem_primeFactors.2 ⟨hl, ?_, ?_⟩⟩)
  · have h1 := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hv)
    rw [Ideal.absNorm_span_singleton, show ((l : 𝓞 F)) = algebraMap ℤ (𝓞 F) l by simp, Algebra.norm_algebraMap,
      Int.natAbs_pow, Int.natAbs_natCast] at h1
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hl).1 h1
    have := two_le_q v
    rcases i with - | i
    · simp only [lf, LocalCorrespondence.LF.q] at this
      change 2 ≤ Ideal.absNorm v.asIdeal at this
      rw [pow_zero] at hi
      omega
    · exact hi ▸ dvd_pow_self l (Nat.succ_ne_zero i)
  · simp [Ideal.absNorm_eq_zero_iff, v.ne_bot]

theorem wdN {x : LocalCorrespondence.LF} (hΦ : ∃ Φ : x.W, deg Φ = -1) (hq : 2 ≤ x.q) {n : ℕ} (V : WD x n) (hn : n = 1) : V.N = 0 := by
  subst hn
  obtain ⟨k, hk⟩ := V.nil
  ext i j
  have h : ∀ k, (V.N ^ k) 0 0 = (V.N 0 0) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]
  have h0 : (V.N 0 0) ^ k = 0 := by rw [← h k, hk]; rfl
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, pow_eq_zero_iff'.1 h0 |>.1]; rfl

theorem rhoOne {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) (hn : n = 1) {w} (h : chr V w = 1) : V.ρ w = 1 := by
  subst hn
  have h1 : (V.ρ w).det = 1 := by rw [← chrApp, h]; rfl
  rw [Matrix.det_fin_one] at h1
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h1]; rfl

theorem notUnr (hs : LocalCorrespondence.LocalDataNonempty) {η : Fam F} (hn : η.n = 1) {v : RamanujanSelberg.Pl F} (h : ¬ (η.fin v).Unr) :
    ∃ w, deg w = 0 ∧ chr (η.fin v) w ≠ 1 := by
  by_contra hc
  push_neg at hc
  refine h ⟨wdN (hs.1 _).2.2 (two_le_q v) _ hn, eq_top_iff.2 fun x _ => ?_⟩
  simp only [WD.inv, Submodule.mem_iInf]
  intro w hw
  rw [rhoOne _ hn (hc w hw)]
  simp

variable (hm : Main) (ho : Ops) (hL : ∃ a ε, LocalCorrespondence.IsLocalLanglandsData a ε r)
include hm ho hL

theorem formDat {f : RamanujanSelberg.Form F} (hf : Sph f.φ) {φ : Fam F} (h : OfForm r f φ) : f.n = φ.n ∧ HasDat φ (cuspFormDatum f) := by
  obtain ⟨a, ε, hl⟩ := hL
  have hS : OfSum r (ArtinGalois.Par.single f) φ := ((ho.1 a ε r hl F F).2.2.2.2.2 f φ).2 h
  obtain ⟨hn, hd, -⟩ := ((hm.comp a ε r hl F) (ArtinGalois.Par.single f) fun _ => hf).2 φ hS
  have e : isobaricSumDatum (ArtinGalois.Par.single f) = cuspFormDatum f := by
    funext v m
    show ∑ i : Fin 1, ((RamanujanSelberg.q v ^ (-((0 : ℝ) * m)) : ℝ) : ℂ) * cuspFormDatum f v m = _
    simp
  exact ⟨h.choose, e ▸ hd⟩

theorem dualPair (ht : ArtinGalois.InducedDatumApproximation.Tw) {f : RamanujanSelberg.Form F} (hf : Sph f.φ) (hn : f.n = 1) {c : Fam F} (hc : OfForm r f c) :
    ∃ (g : RamanujanSelberg.Form F) (ĉ : Fam F), Sph g.φ ∧ g.n = 1 ∧ Dual c ĉ ∧ OfForm r g ĉ ∧ EqAtAlmostAllPlaces (cuspFormDatum f * cuspFormDatum g) 1 := by
  obtain ⟨g, hg, hgn, hga⟩ := (ht F).2.1 f hf
  obtain ⟨a, ε, hl⟩ := hL
  obtain ⟨ĉ, hĉ⟩ := ((ho.1 a ε r hl F F).1 c c).2.1
  have hcn : c.n = 1 := (formDat hm ho ⟨a, ε, hl⟩ hf hc).1.symm.trans hn
  have hof : OfForm r g ĉ := (hm.compTw a ε r hl F f g c ĉ hc hg).1 hĉ hga
  refine ⟨g, ĉ, hg, hgn.trans hn, hĉ, hof, ?_⟩
  obtain ⟨η, hη⟩ := ((ho.1 a ε r hl F F).1 c ĉ).1
  obtain ⟨hn', hd⟩ := famDual hcn hĉ
  have hdat : HasDat η (cuspFormDatum f * cuspFormDatum g) :=
    ((ho.2.1 a ε r hl F F).2.2.1 c ĉ η hη).2.2 _ _ (formDat hm ho ⟨a, ε, hl⟩ hf hc).2 (formDat hm ho ⟨a, ε, hl⟩ hg hof).2
  refine ae_eq_of_hasDatum hm.llc.2.1 hdat (Eventually.of_forall fun v w m _ _ => ?_)
  rw [family_tr_eq_chr_mul_of_ten hn' hη v w, hd, ← chrTr hcn]
  simp

end ArtinGaloisProofs.e_e53
