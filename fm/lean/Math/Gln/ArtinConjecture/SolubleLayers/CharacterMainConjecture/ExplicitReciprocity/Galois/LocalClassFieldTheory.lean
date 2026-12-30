import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.ClassFieldTheory.ProPCompletion
open PadicHodge Filter Topology
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]

theorem exists_isSymbol (U : Unif p K) : ∃ g, IsSymbol U g :=
  have X : Model K := Classical.ofNonempty
  (X.surj _).imp fun _ => X.isSymbol U

variable (K) in
theorem exists_ab (hp : p ≠ 2) (h : ∃ ζ : K, IsPrimitiveRoot ζ p) :
    ∃ (𝒢 : Type) (_ : CommGroup 𝒢) (_ : TopologicalSpace 𝒢) (_ : IsFiniteZpModule p 𝒢), Nonempty (Ab K 𝒢) :=
  h.elim fun _ => Model.exists_ab Classical.ofNonempty hp

namespace Ab
variable (A : Ab K 𝒢)
include A

theorem two_le_finrank : 2 ≤ Module.finrank ℚ_[p] K := by
  by_contra! h
  have e : Module.finrank ℚ_[p] K = 1 := by have := Module.finrank_pos (R := ℚ_[p]) (M := K); omega
  have := A.eps.norm_sub_one (A.art (-1))
  rw [show A.eps.toC (A.art (-1)) = -1 from (ClassFieldTheory₂.on_unit _ _ _).symm.trans ((A.epsArtin Classical.ofNonempty _ 0 (by simp)).trans (by simp [algChar, e])),
    show (-1 - 1 : ℂ_[p]) = -algebraMap ℚ_[p] _ (2 : ℕ) by rw [map_natCast]; norm_num, norm_neg, norm_algebraMap', Padic.norm_natCast_lt_one_iff] at this
  exact A.odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
theorem exists_free : ∃ γ : Fin 2 → 𝒢, IsFreeFamily p γ := by
  obtain ⟨γ, δ, π, ρ, h1, h2, h3, h4⟩ := ClassFieldTheory₂.exists_two K A.two_le_finrank
  obtain ⟨π, rfl⟩ := A.gal_univ _ π
  obtain ⟨ρ, rfl⟩ := A.gal_univ _ ρ
  exact ⟨![A.gal γ, A.gal δ], Fin.forall_fin_two.2 ⟨⟨π, h1, Fin.forall_fin_two.2 ⟨by simp, fun _ => h2⟩⟩, ρ, h4, Fin.forall_fin_two.2 ⟨fun _ => h3, by simp⟩⟩⟩
theorem eps_mem (g : 𝒢) : A.eps.toC g ∈ CompletedUnramifiedIntegers p K := by
  obtain ⟨g, rfl⟩ := A.gal_surj g
  exact ⟨Subring.le_topologicalClosure _ (Subring.subset_closure (.inl ⟨emb K 1, algebraMap ℚ_[p] K (cyclotomicCharacter (Qp p) p g.1.toRingEquiv).1,
    congrArg (fun u : (Qp p)ˣ => algebraMap (Qp p) ℂ_[p] u) (A.eps_gal g).symm⟩)), (A.eps.norm_toC _).le⟩
theorem hasIntegerWeights_eps : HasIntegerWeights (A.eps.on A.art) 1 :=
  ((IsUltrametricDist.isOpen_sphere (0 : K) one_ne_zero).eventually_mem (by simp)).mono fun a h => by
    simpa using A.epsArtin Classical.ofNonempty a 0 (by simpa using h)
theorem eps_ne_one : A.eps ≠ 1 := fun h => by
  simpa using P.wt_of_finOrder (μ := epsL) (s := 1) K.fixingSubgroup_isOpen fun g hg => by rw [← A.eps_gal ⟨g, hg⟩, h]; exact .one
theorem hasIntegerWeights_of_finite {θ : Char p 𝒢} (h : IsOfFinOrder θ) : HasIntegerWeights (θ.on A.art) 0 := by
  refine ClassFieldTheory₂.hasWts_iff.2 ?_
  filter_upwards [((ClassFieldTheory₂.near p (min ‖(p : Qp p)‖ 1) (lt_min P.Log.norm_p_pos one_pos) (min_le_right _ _)).comap (θ.comp A.art).toMonoidHom
    (θ.comp A.art).continuous).mem_nhds_one] with a ha
  have ha := lt_min_iff.1 (show ‖(θ (A.art a) : Qp p) - 1‖ < min _ _ from ha)
  exact Units.ext ((P.eq_one_of_padicLog_eq_zero ha.1 ((P.padicLogarithm_eq_zero_iff (ClassFieldTheory₂.norm_of_near ha.2)).2
    (MonoidHom.isOfFinOrder (⟨⟨fun χ => (χ (A.art a) : Qp p), rfl⟩, fun _ _ => rfl⟩ : Char p 𝒢 →* Qp p) h))).trans (by simp [ClassFieldTheory₂.algebraicCharacterUnits_val]))
theorem exists_hasIntegerWeights (k : Emb p K → ℤ) : ∃ χ : Char p 𝒢, HasIntegerWeights (χ.on A.art) k := by
  obtain ⟨r, h1, h2⟩ := ClassFieldTheory₂.exists_retract p
  refine (A.artin_universal (r.comp (ClassFieldTheory₂.algebraicCharacterUnits k)) fun _ => h1 _).imp fun χ e => ClassFieldTheory₂.hasWts_iff.2 ?_
  filter_upwards [((ClassFieldTheory₂.principalUnits₃ p).comap (ClassFieldTheory₂.algebraicCharacterUnits k).toMonoidHom (ClassFieldTheory₂.algebraicCharacterUnits k).continuous).mem_nhds_one] with a ha
  exact (DFunLike.congr_fun e a).trans (h2 _ ha)
theorem exists_unr (U : Unif p K) {c : Qp p} (hc : ‖c - 1‖ < 1) : ∃ χ : Char p 𝒢, χ.on A.art U.π = c ∧
    (∀ a : K, ‖a‖ = 1 → χ.on A.art a = 1) ∧ ∀ g, ‖χ.toC g - 1‖ ≤ ‖c - 1‖ := by
  have X : Model K := Classical.ofNonempty
  lift c to (Qp p)ˣ using Ne.isUnit (by rintro rfl; simp at hc)
  obtain ⟨f, hf⟩ := X.exists_unr U (ClassFieldTheory₂.norm_of_near hc)
  obtain ⟨η, hη⟩ := X.exists_hom f
  have e (a : Kˣ) (n : ℤ) (h : ‖(a : K)‖ = ‖U.π‖ ^ n) : η a = c ^ n := let ⟨g, m⟩ := X.surj a; (hη g a m).trans (hf g a n m h)
  have mem (V : OpenSubgroup (Qp p)ˣ) (h : c ∈ V) (a : Kˣ) : η a ∈ V := let ⟨n, hn⟩ := U.exists_zpow a.ne_zero; e a n hn ▸ zpow_mem h n
  obtain ⟨χ, rfl⟩ := A.artin_universal η (mem (ClassFieldTheory₂.principalUnits₃ p) hc)
  have on (a : Kˣ) (n : ℤ) (h) := (ClassFieldTheory₂.on_unit χ A.art a).trans (congrArg (fun u : (Qp p)ˣ => algebraMap (Qp p) ℂ_[p] u) (e a n h))
  exact ⟨χ, (on (.mk0 _ U.ne) 1 (by simp)).trans (by rw [zpow_one]; rfl), fun a h => 
    (on (.mk0 a (by rintro rfl; simp at h)) 0 (h.trans (zpow_zero _).symm)).trans (by simp),
    fun g => (ClassFieldTheory₂.norm_sub_one χ g).trans_le (ClassFieldTheory₂.norm_le_of_near (norm_nonneg _) hc fun r h h1 =>
      A.artin_dense.induction_on g ((OpenSubgroup.isClosed _).preimage (map_continuous χ)) (mem _ h))⟩
theorem hasWts_iff {χ : Char p 𝒢} {μ : Γ p → (Qp p)ˣ} (h : ∀ g : K.fixingSubgroup, μ g = χ (A.gal g)) {k : Emb p K → ℤ} :
    HasIntegerWeights (χ.on A.art) k ↔ ∀ s, P.wt μ s = k (emb K s) := by
  have X : Model K := Classical.ofNonempty
  refine ClassFieldTheory₂.hasWts_iff.trans (X.eventually_eq_algebraicCharacterUnits_iff (r := χ.comp A.art) ⟨fun a ha b hb => ?_, continuousOn_iff_continuous_restrict.2
    ((Units.continuous_val.comp (map_continuous (χ.comp A.gal))).congr fun g => congrArg Units.val (h g).symm)⟩
    fun g a m => (congrArg χ (A.art_eq_gal_of_mem_R X m)).trans (h g).symm)
  lift a to K.fixingSubgroup using ha; lift b to K.fixingSubgroup using hb
  simp only [← Subgroup.coe_mul, h, map_mul]

end Ab
end ArtinSoluble.C.Rec
