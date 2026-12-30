import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TwistParameter
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredients
noncomputable section
namespace ArtinSoluble.X.D10
open Filter ArtinSoluble.Z ArtinSoluble.Z.Form ArtinSoluble.Z.Form.FC
variable {p : ℕ} [Fact p.Prime] {π : Form}
open CyclicBaseChange.A.UnitaryCuspFormDual

theorem euler_eq_ofRoots_satake {P} (h : π.IsCusp P) : ∀ᶠ w in cofinite, 0 ∉ RamanujanSelberg.satR P w ∧ (RamanujanSelberg.satR P w).card = π.N ∧
    π.euler w = ofRoots ((RamanujanSelberg.satR P w).map (· * ((LocalCorrespondence.lf w).q : ℂ) ^ (-π.x : ℂ))) := by
  obtain _ | ⟨⟨w⟩⟩ := isEmpty_or_nonempty (RamanujanSelberg.Pl π.K)
  · exact .of_forall isEmptyElim
  obtain ⟨_, a, ε, r, _, L, -⟩ := π.exists_isPar w
  filter_upwards [TwistParameter.ae_sat P L] with w ⟨z, c, e⟩
  obtain ⟨Φ, d⟩ := exists_frob (LocalCorrespondence.lf w)
  refine ⟨z, c, Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton 0).infinite_compl.mono fun t n => ?_)⟩
  rw [Set.mem_setOf, ((TwistParameter.par_iff L h).2 (iso_refl _)).eval_euler d, e Φ d _ (mul_ne_zero n (Complex.cpow_ne_zero_iff.2 (.inl (q_ne _))))]
  simp only [ofRoots, Polynomial.eval_multiset_prod, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun _ _ => by simp; ring)

theorem exists_dual (π : Form) : ∃ π', ArtinGalois.ZZ.IsDual π π' ∧ ∀ g, π'.wt g = (π.wt g).image (-·) := by
  obtain ⟨P, h⟩ := π.exists_isCusp
  have i (σ) : P.dual.inf σ = ((π.weights σ).image (-·)).val.map fun k : ℤ => (k : ℂ) - (-π.x : ℝ) := by
    rw [inf_dual, h.inf, Finset.image_val_of_injOn neg_injective.injOn, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun _ _ => by simp; ring
  refine ⟨ofCusp _ h.unitary.dual π.odd _ _ i, ⟨rfl, ?_⟩, fun _ => rfl⟩
  filter_upwards [(PadicHeckeCharacter.tendsto_place_cofinite₃ (K := π.K)).eventually ((euler_eq_ofRoots_satake h).and ((euler_eq_ofRoots_satake (isCusp_ofCusp _ h.unitary.dual π.odd _ _ i)).and (CompletedLFunctionTheory.MatchedContragredients.ae_dual P)))]
    with v ⟨a, b, c⟩
  refine ⟨_, a.2.2, b.2.2.trans (congrArg _ ((congrArg _ c).trans ?_))⟩
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ => by simp [Complex.cpow_neg, mul_comm]

theorem ofRoots_top (a : Multiset ℂ) : (ofRoots a).coeff a.card = (-1) ^ a.card * a.prod := by
  have := Polynomial.coeff_multiset_prod_of_natDegree_le (a.map fun α => 1 - Polynomial.C α * .X) 1
    (Multiset.forall_mem_map_iff.2 fun _ _ => by compute_degree)
  rw [Multiset.card_map, mul_one, Multiset.map_map] at this
  rw [ofRoots, this, ← Multiset.prod_map_neg]
  exact congrArg _ (Multiset.map_congr rfl fun _ _ => by simp [Polynomial.coeff_one])

theorem exists_cc (ι : ℂ →+* ℂ_[p]) (π : Form) :
    ∃ (α : Form) (ω : GQ → ℂ_[p]), ArtinGalois.Z.IsCC ι π ω ∧ α.G = π.G ∧ α.IsPadicAvatar ι ω ∧ ∀ g, α.wt g = {∑ k ∈ π.wt g, k} := by
  obtain ⟨P, h⟩ := π.exists_isCusp
  obtain ⟨η, c⟩ := P.exists_cc
  have al : LocalCoefficients.Alg (unit η (-(π.N * π.x))) (-fun σ => ∑ k ∈ π.weights σ, k) := alg_iff.2 fun σ => by
    have : (π.weights σ).card = π.N := by obtain ⟨g, rfl⟩ := C.Zeta.emb_onto π.K σ; exact PartialLFunctionIdentity.card_wt π g
    simp [unit_inf, inf_cc c, h.inf, this]
  obtain ⟨ω, av⟩ := exists_padicAvatar ι al
  have A := (isHecke_ofHecke al).isPadicAvatar_iff.2 av
  refine ⟨_, ω, ⟨av.char, ?_⟩, by rfl, A, fun _ => rfl⟩
  have un (w : RamanujanSelberg.Pl π.K) : ‖(SymplecticTransfer.unif w).val‖ = ((LocalCorrespondence.lf w).q : ℝ)⁻¹ := by rw [SymplecticTransfer.norm_unif]; rfl
  obtain ⟨_, s⟩ := RankinSelbergTheory.C4.ae_hecke P
  filter_upwards [(PadicHeckeCharacter.tendsto_place_cofinite₃ (K := π.K)).eventually ((euler_eq_ofRoots_satake h).and s), PartialLFunctionIdentity.ae_unr A,
    show ∀ᶠ v in almostAll, v.char ≠ p from (tendsto_comap (f := QPlace.char)).eventually (eventually_ne_atTop p)] with v ⟨⟨_, n, e⟩, s, _⟩ u ne φ f
  rw [av.frob ne ((av.unr_iff ne).2 u) f (un _), Form.H, Polynomial.coeff_map, ← map_neg, show π.euler (π.pl v) = _ from e]
  generalize C.Zeta.pl π.K v = w at n s ⊢
  have := ofRoots_top ((RamanujanSelberg.satR P w).map (· * ((LocalCorrespondence.lf w).q : ℂ) ^ (-π.x : ℂ)))
  have pr : (RamanujanSelberg.satR P w).prod = η.loc w (SymplecticTransfer.unif w) := by
    have G : BaseChangeAndInduction.Glob := BaseChangeAndInduction.CuspFormLocalComponents₂.glob' RankinSelbergTheory.Main.all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨a, b⟩ := sph_cc G π.odd.pos c w s
    exact Multiset.singleton_inj.1 (b.symm.trans (sat_char G η w a))
  rw [Multiset.card_map, n] at this
  rw [this, unit_loc, un, Multiset.prod_map_mul, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (Nat.cast_nonneg _)]
  simp [pr, n, (show Odd π.N from π.odd).neg_one_pow, Complex.cpow_neg, Complex.cpow_nat_mul]

end ArtinSoluble.X.D10
