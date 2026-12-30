import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.HassePrinciple.Cochains
set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.B3has2
open Filter NumberField ClassFieldsTheory.K ArtinSoluble ArtinSoluble.Brauer ArtinSoluble.Brauer.Artin
open CharactersWithLocalConditions (Fld Gal placeUnderMaximalIdeal₃)
open WeilDeligneTheory (Pt IdeleGroup₄ principalIdele₄ AbG)

theorem hasseR {U : Subgroup GQ} {χ : GQ → T} {a : Gm} {n : ℕ} {σ : GQ} (o : Ok U χ a) (y : Gen U χ n σ)
    (h0 : ∀ v, Artin.s U v χ a = 0)
    (hr : ∀ (φ : Qb →+* ℂ) (c : GQ), (∀ z, φ (c z) = starRingEnd ℂ (φ z)) → c ∈ U → χ c ≠ 0 →
      ∃ b : Gm, b + c • b = a) :
    IsNorm U χ n σ a := by
  obtain ⟨k, _, x, ω, u, h, rfl, rfl⟩ := setup o
  obtain ⟨L, _, hL, c⟩ := cut x
  let _ := ClassFieldsTheory.I.alg hL.1
  have hN : WeilDeligneTheory.principalIdele₄ k u ∈ WeilDeligneTheory.NmI k L := by
    refine ⟨fun w P hP ho z l e => ?_, fun w c' hc' hcL => ?_⟩
    · obtain rfl : (pt k ⟨P, hP⟩).v = w := IsDedekindDomain.HeightOneSpectrum.ext ho
      subst e
      exact ((hy.lg (pt k ⟨P, hP⟩) z l hL _ _ ω c (h.spec hy.1 hL c).1).1 (CharactersWithLocalConditions.loc _ u)).1
        ((s_eq x h ⟨P, hP⟩ u).symm.trans (h0 _))
    · obtain ⟨φ, hφw, hφc⟩ := hc'
      have hreal : ComplexEmbedding.IsReal (φ.comp (algebraMap k Qb)) := by
        rw [← InfinitePlace.isReal_mk_iff, hφw]; exact w.2
      have hck : c' ∈ Gal k := CharactersWithLocalConditions.mem_Gal.2 fun z hz => φ.injective (by
        rw [hφc]
        have := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) ⟨z, hz⟩
        simpa [ComplexEmbedding.conjugate_coe_eq] using this)
      have hχ : χ c' ≠ 0 := fun h => hcL ((c ⟨c', hck⟩).1 h)
      obtain ⟨b, hb⟩ := hr φ c' hφc hck hχ
      have hemb : w.1.embedding = φ.comp (algebraMap k Qb) := by
        rw [← hφw]
        rcases InfinitePlace.embedding_mk_eq (φ.comp (algebraMap k Qb)) with h | h
        · exact h
        · rw [h]; exact ComplexEmbedding.isReal_iff.1 hreal
      have e1 : (((principalIdele₄ k u).1.1 w : ℝ) : ℂ) = φ ((u : k) : Qb) := by
        change ((InfinitePlace.embedding_of_isReal w.2 (u : k) : ℝ) : ℂ) = _
        rw [InfinitePlace.embedding_of_isReal_apply, hemb]
        rfl
      have e2 : φ ((u : k) : Qb) = φ b.val * starRingEnd ℂ (φ b.val) := by
        have := congrArg Gm.val hb
        simp only [Gm.val_add, Gm.val_smul, val_gm] at this
        rw [← this, map_mul, hφc]
      rw [Complex.mul_conj] at e2
      have e3 : ((principalIdele₄ k u).1.1 w : ℝ) = Complex.normSq (φ b.val) := by exact_mod_cast e1.trans e2
      rw [e3]
      exact Complex.normSq_pos.2 ((map_ne_zero φ).2 b.val_ne)
  obtain ⟨b, hb⟩ := ClassFieldsTheory.hasseF k L hL.1 hL ⟨σ, y.mem, fun g hg => by
      obtain ⟨j, -, e⟩ := exists_unit y.pos (y.kill g hg)
      exact ⟨j, by simpa using (c ⟨_, (y.shift hg e 0).1⟩).1 (y.shift hg e 0).2⟩⟩
    (ClassFieldsTheory.secondInequality_holds k L hL.2.1 (galois_of_abelian hL)) u hN
  obtain ⟨_, r, rs, hr', rk⟩ := ClassFieldsTheory.I.gal_res (galois_of_abelian hL)
  have e := norm_eq y r rs (fun g => (rk g).trans (c g).symm) b
  rw [hb] at e
  refine ⟨gm (.mk0 b fun h => by simp [-map_pow, h, y.pos.ne'] at e), fun g hg h => fix_gm _ g ((c ⟨g, hg⟩).1 h),
    Gm.ext (.trans ?_ (congrArg L.val e.symm))⟩
  rw [Gm.val_sum, map_prod]
  exact Finset.prod_congr rfl fun j _ => (hr' ((⟨σ, y.mem⟩ : Gal k) ^ j) b).symm

end ArtinGaloisProofs.B3has2
