import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SquareIntegrableGeneric
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.WhittakerUniqueness
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SphericalWhittaker
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.ModulusCharacter
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SeparationLemma
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.GelfandKazhdan
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem sqInt_generic (ca : CasselmanCriterionGL v) {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (δ : SqInt v ι)
    {ψ : AddChar (Fv F v) Circle} (hc : Continuous ψ) (h1 : ψ ≠ 1) : ∃ l ≠ 0, IsWhittakerFunctionalSqInt ψ δ l := by
  obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty (Fin m ≃o ι) := ⟨_, ⟨monoEquivOfFin ι rfl⟩⟩
  let r := rI v e.toEquiv
  suffices H : CasselmanExponentBound (δ.π.comp r.toMonoidHom) by
   obtain ⟨l, l0, hl⟩ := generic (π := δ.π.comp r.toMonoidHom) (B := δ.ip) hc h1
    (fun x => (δ.smooth x).preimage (continuous_reindexGL₅ _)) H ⟨δ.ip_symm, fun x => by
      by_cases z : x = 0
      · simp [z]
      · exact (δ.ip_pos x z).le⟩ (fun z => by
      have := δ.irr.1
      obtain ⟨x, hx⟩ := exists_ne (0 : δ.V)
      simpa [z] using δ.ip_pos x hx) fun g => δ.ip_inv _
   refine ⟨l, l0, fun u hu x => ?_⟩
   obtain ⟨u, rfl⟩ := r.surjective u
   exact (hl u ((rI_unitriangular_iff_uniT e u).1 hu) x).trans (by rw [supA_rI])
  intro c
  have ht : (r (tμ m v (om m c))).val = diagonal fun a => (unif v ^ (om m c ∘ e.symm) a).val :=
    Matrix.ext fun a b => by simp [r, reindexGL_val₄, tμ, diagonalGL_val, diagonal_apply]
  obtain ⟨κ, k1, k2⟩ := G1.exists_modulus_radical_generalLinear ι _ _ ht
  obtain ⟨p, p1, p2, p3⟩ := ca ι δ _ _ κ ht k1
  refine ⟨p, p1, fun x hx => ?_, fun y => Submodule.span_mono ?_ (p3 y)⟩
  · refine (pow_le_pow_left₀ (norm_nonneg _) (p2 x hx).2 2).trans_eq ?_
    rw [Real.sq_sqrt κ.coe_nonneg, k2, ← Equiv.prod_comp e.toEquiv]
    simp only [← Equiv.prod_comp e.toEquiv, Function.comp, OrderIso.coe_toEquiv, OrderIso.symm_apply_apply]
    rw [Finset.prod_congr rfl (g := fun a => if a ∈ Finset.Iio c then (qv v)⁻¹ ^ (m - c) else 1) fun a _ => by
      rw [Finset.prod_congr rfl (g := fun b => if a ∈ Finset.Iio c ∧ b ∈ Finset.Ici c then (qv v)⁻¹ else 1)
        fun b _ => by
          simp only [om, Finset.mem_Iio, Finset.mem_Ici, Fin.lt_def, Fin.le_def]
          by_cases x : (a : ℕ) < c <;> by_cases y : (b : ℕ) < c <;> simp [x, y, not_lt.1, not_le.2]]
      split_ifs with x
      · simp only [x, true_and, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Fin.card_Ici]
      · simp [x]]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Fin.card_Iio, ← pow_mul, ← pow_mul, mul_comm]
  · rintro _ ⟨u, hu, y', rfl⟩
    obtain ⟨u, rfl⟩ := r.surjective u
    exact ⟨u, mem_unipotentRadicalGL.2 fun a b l => by
      simpa [r, reindexGL_val₄, one_apply] using mem_unipotentRadicalGL.1 hu (e a) (e b) (by simpa using l), y', rfl⟩
theorem genericWithUniqueness_of_casselmanCriterion (ia : InIrrAdm v) (ca : CasselmanCriterionGL v) {n} (𝔣 : Fam n v) {ψ : AddChar (Fv F v) Circle}
    (hc : Continuous ψ) (h1 : ψ ≠ 1) : GenericWithUniqueness 𝔣 ψ := fun i =>
  let ⟨l, a, b⟩ := sqInt_generic ca (𝔣.δ i) hc h1
  ⟨l, a, b, fun l' h => whittakerUniqueGL_holds v _ ψ hc h1 _ _ ((sepAdm F n v ia).2 𝔣 i) (𝔣.δ i).irr
    ⟨_, (𝔣.δ i).ip_pos, (𝔣.δ i).ip_symm, (𝔣.δ i).ip_inv⟩ l l' b h a⟩
theorem inWhAll (F : Type) [Field F] [NumberField F] (n : ℕ) (ia : ∀ v : Pl F, InIrrAdm v)
    (ca : ∀ v : Pl F, CasselmanCriterionGL v) : GenericAtAllFinitePlaces F n := fun v _ 𝔣 hc h1 => genericWithUniqueness_of_casselmanCriterion (ia v) (ca v) 𝔣 hc h1
end LocalHarmonicAnalysis.GelfandKazhdan
