import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.UniversalRing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniversalSolutionDeterminant
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {E : PField p}

theorem det_res1 {R : Type} [CommRing R] [IsLocalRing R] {M : Mat n R} (h : IsResiduallyTrivial M) : M.det - 1 ∈ maximalIdeal R := by
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) R := M
  have h' : ∀ i k, M' i k - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i k ∈ maximalIdeal R := fun i k =>
    (mem_maximalIdeal _).2 (h i k)
  have hM : M'.map (Ideal.Quotient.mk (maximalIdeal R)) = 1 := by
    ext i k
    rw [Matrix.map_apply, Ideal.Quotient.eq.2 (h' i k), Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have := congrArg Matrix.det hM
  rw [Matrix.det_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
  exact Ideal.Quotient.eq.1 (this.trans (map_one _).symm)

theorem res1_of_map {R R' : Type} [CommRing R] [CommRing R'] (q : R →+* R') {M : Mat n R} (h : IsResiduallyTrivial (M.map q)) : IsResiduallyTrivial M := by
  intro i k hu
  apply h i k
  have : ((M.map q) - 1) i k = q ((M - 1) i k) := by
    rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, Matrix.map_apply, ← Matrix.map_one q (map_zero _) (map_one _), Matrix.map_apply]
  rw [this]; exact hu.map q

theorem isUnit_of_res1 {R : Type} [CommRing R] [IsLocalRing R] {M : Mat n R} (h : IsResiduallyTrivial M) : IsUnit M.det := by
  by_contra hu
  have h1 := det_res1 h
  have h2 : M.det ∈ maximalIdeal R := (mem_maximalIdeal _).2 hu
  have : (1 : R) ∈ maximalIdeal R := by simpa using Ideal.sub_mem _ h2 h1
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem det_x (L : Dom E) (c : Cmp F n L) (hc : ∀ v, IsLift (c v)) (S : F.Lev) [ArtinSoluble.CA.IsCNL (U c S)] :
    (∀ g h, ((uSol c S).x (g * h)).det = ((uSol c S).x g).det * ((uSol c S).x h).det) ∧
    (∀ g, ((uSol c S).x g).det - 1 ∈ maximalIdeal (U c S)) ∧ IsCont (U c S) (fun g => ((uSol c S).x g).det) ∧
    (∀ g ∈ inertiaOff F.G S.set, ((uSol c S).x g).det = 1) ∧
    ∀ (v : WildPrime F) (g : Dec v.1), ((uSol c S).x ↑g).det = algebraMap L (U c S) ((c v g).det) := by
  classical
  have hne : solIdeal c S ≠ ⊤ := by
    intro e
    have : Subsingleton (U c S) := Ideal.Quotient.subsingleton_iff.2 e
    exact not_subsingleton (U c S) this
  have hbot : (⊥ : Ideal (U c S)) ≠ ⊤ := bot_ne_top
  have hs := (univ L c hc S hne).2.2 ⊥ hbot
  set q : U c S →+* U c S ⧸ (⊥ : Ideal (U c S)) := Ideal.Quotient.mk ⊥ with hq
  have qinj : Function.Injective q := fun a b hab => by
    have := Ideal.Quotient.eq.1 hab
    rw [Ideal.mem_bot, sub_eq_zero] at this; exact this
  set P := uSol c S with hP
  have qdet : ∀ M : Mat n (U c S), (M.map q).det = q M.det := fun M => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hres : ∀ g, IsResiduallyTrivial (P.x g) := fun g => res1_of_map q (hs.rep.res g)
  refine ⟨fun g h => qinj ?_, fun g => det_res1 (hres g), ?_, fun g hg => qinj ?_, fun v g => ?_⟩
  · have := congrArg Matrix.det (hs.rep.mul g h)
    simp only [Sol.map, Matrix.det_mul, qdet] at this
    rw [this, map_mul]
  · let e := RingEquiv.quotientBot (U c S)
    have : Nontrivial (U c S ⧸ (⊥ : Ideal (U c S))) := e.toEquiv.nontrivial
    have : IsLocalRing (U c S ⧸ (⊥ : Ideal (U c S))) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
    have : IsLocalHom e.toRingHom := ⟨fun a ha => by simpa using ha.map e.symm.toRingHom⟩
    have he : ∀ a, e (q a) = a := fun a => rfl
    have hc' : IsCont (U c S ⧸ (⊥ : Ideal (U c S))) (fun g => ((P.x g).map q).det) :=
      IsCont.det fun i k => (hs.rep.cont.apply i).apply k
    have := hc'.localHom e.toRingHom
    simpa [qdet, he] using this
  · have := congrArg Matrix.det (hs.unr g hg)
    simp only [Sol.map, qdet, Matrix.det_one] at this
    rw [this, map_one]
  · have fr := congrArg Matrix.det (hs.frame v g)
    simp only [Sol.map, Matrix.det_mul, qdet, ← map_mul] at fr
    have fr' := qinj fr
    have hj : IsUnit (P.j v).det := isUnit_of_res1 (res1_of_map q (hs.j_res v))
    rw [mul_comm] at fr'
    have := hj.mul_left_cancel fr'
    rw [this]
    simp only [hP, uSol, solOf, cmpMap]
    rw [RingHom.map_det, RingHom.mapMatrix_apply]

theorem chi_one (L : Dom E) (S : F.Lev) (χ₀ : F.G → L) (h₀mul : ∀ g h, χ₀ (g * h) = χ₀ g * χ₀ h)
    (h₀unr : ∀ g ∈ inertiaOff F.G S.set, χ₀ g = 1) : χ₀ 1 = 1 := by
  classical
  have hfin : (Place.char '' S.set).Finite := S.isLevel.finite
  have hinf : (Set.range fun ℓ : {ℓ : ℕ // ℓ.Prime} => ((fun _ : ℕ => (ℓ : ℕ)) : (↑NatHyperfilter : Filter ℕ).Germ ℕ)).Infinite := by
    have : Infinite {ℓ : ℕ // ℓ.Prime} := Nat.infinite_setOf_prime.to_subtype
    refine Set.infinite_range_of_injective ?_
    intro a b h
    obtain ⟨_, e⟩ := (Filter.Germ.coe_eq.1 h).exists
    exact Subtype.ext (by simpa using e)
  obtain ⟨x, ⟨ℓ, rfl⟩, hxT⟩ := (hinf.diff hfin).nonempty
  obtain ⟨v, hv⟩ := QPlace.exists_char_eq ℓ.2
  have hw : Place.ofSeq p (fun _ => v) ∉ S.set := fun hmem =>
    hxT ⟨_, hmem, by rw [Place.char_ofSeq]; simp only [hv]⟩
  exact h₀unr 1 ⟨_, hw, one_mem _⟩

end ArtinAllFieldsProofs.UniversalSolutionDeterminant
