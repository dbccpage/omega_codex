import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.UnramifiedFrobenius
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ModTwoClasses.CocycleDescent
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.DeterminantCongruence.ProductDeterminants
noncomputable section
open Classical Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.KroneckerDeterminants
open Matrix GroupRingUnramifiedFrobenius
theorem ev_sum {O G R ι : Type} [CommRing O] [Group G] [CommRing R] [Algebra O R] {d : ℕ} (ρ : G →* GL (Fin d) R) (s : Finset ι) (c : ι → O) (a : ι → G) :
    ev ρ (∑ i ∈ s, MonoidAlgebra.single (a i) (c i)) = ∑ i ∈ s, algebraMap O R (c i) • (ρ (a i)).val := by
  have : ∀ u, ev ρ u = MonoidAlgebra.lift O _ G ((Units.coeHom _).comp ρ) u := fun u => by rw [MonoidAlgebra.lift_apply]; rfl
  rw [this, map_sum]
  simp only [MonoidAlgebra.lift_single, algebraMap_smul]; rfl
theorem aug {O G ι : Type} [CommRing O] [Group G] (s : Finset ι) (c : ι → O) (a : ι → G) :
    ((∑ i ∈ s, MonoidAlgebra.single (a i) (c i) : MonoidAlgebra O G).coeff.sum fun _ c => c) = ∑ i ∈ s, c i := by
  have : ∀ u : MonoidAlgebra O G, (u.coeff.sum fun _ c => c) = MonoidAlgebra.lift O O G 1 u := fun u => by rw [MonoidAlgebra.lift_apply]; simp
  rw [this, map_sum]; simp
theorem sup {O G ι : Type} [CommRing O] [Group G] (s : Finset ι) (c : ι → O) (a : ι → G) (g : G)
    (h : g ∈ (∑ i ∈ s, MonoidAlgebra.single (a i) (c i) : MonoidAlgebra O G).coeff.support) : ∃ i ∈ s, a i = g := by
  by_contra h0
  push Not at h0
  refine Finsupp.mem_support_iff.1 h ?_
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => by simp [h0 i hi]
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] {l : ℕ} [Fact l.Prime]
omit [CompactSpace H] in
theorem pw {N De : Subgroup H} [N.Normal] {F : H ⧸ N} (h : Fre l (De.map (QuotientGroup.mk' N)) F) (U : OpenNormalSubgroup H) (hU : N ≤ U.toSubgroup)
    {g : H} (hg : g ∈ De) : ∃ k, g ^ l ^ k ∈ U.toSubgroup := by
  let U' : OpenNormalSubgroup (H ⧸ N) := ⟨⟨U.toSubgroup.map (QuotientGroup.mk' N), QuotientGroup.isOpenMap_coe _ U.isOpen⟩,
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N)⟩
  obtain ⟨k, hk⟩ := h.2.2.2.1 U' ⟨_, _, ⟨g, hg, rfl⟩, rfl⟩
  have := congrArg Subtype.val hk
  rw [Subgroup.coe_pow, ← map_pow, ← map_pow] at this
  obtain ⟨x, hx, e⟩ := (QuotientGroup.eq_one_iff _).1 this
  have := U.toSubgroup.mul_mem hx (hU (QuotientGroup.eq.1 e))
  exact ⟨k, by simpa using this⟩
theorem exists_mul_eq_of_characters_trivial {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {De : Subgroup H} [De.Normal] {F : H} (hF : Dense ((De ⊔ Subgroup.zpowers F : Subgroup H) : Set H))
    (U : OpenNormalSubgroup H) (x : H) (h : ∀ φ : H →* kˣ, (∀ g ∈ De, φ g = 1) → (∀ g ∈ U.toSubgroup, φ g = 1) → φ x = 1) : ∃ y ∈ De, ∃ z ∈ U.toSubgroup, y * z = x := by
  let T := De ⊔ U.toSubgroup
  have o : IsOpen (T : Set H) := Subgroup.isOpen_mono le_sup_right U.isOpen
  have := T.quotient_finite_of_isOpen o
  have cy : IsCyclic (H ⧸ T) := by
    refine ⟨⟨QuotientGroup.mk' T F, fun q => ?_⟩⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective T q
    let C := (Subgroup.zpowers (QuotientGroup.mk' T F)).comap (QuotientGroup.mk' T)
    have tc : T ≤ C := fun g hg => by
      show QuotientGroup.mk' T g ∈ Subgroup.zpowers _
      rw [show QuotientGroup.mk' T g = 1 from (QuotientGroup.eq_one_iff g).2 hg]; exact one_mem _
    have cl := C.isClosed_of_isOpen (Subgroup.isOpen_mono tc o)
    have le : De ⊔ Subgroup.zpowers F ≤ C := sup_le (le_sup_left.trans tc) (Subgroup.zpowers_le.2 (Subgroup.mem_zpowers _))
    exact cl.closure_subset_iff.2 le (hF g)
  have : x ∈ T := by
    by_contra hx
    letI : CommGroup (H ⧸ T) := IsCyclic.commGroup
    have : NeZero ((Monoid.exponent (H ⧸ T) : ℕ) : k) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (H ⧸ T) k (a := QuotientGroup.mk' T x) fun e => hx ((QuotientGroup.eq_one_iff x).1 e)
    have z : ∀ g ∈ T, φ.comp (QuotientGroup.mk' T) g = 1 := fun g hg => by
      rw [MonoidHom.comp_apply, show QuotientGroup.mk' T g = 1 from (QuotientGroup.eq_one_iff g).2 hg, map_one]
    exact hφ (h _ (fun g hg => z g (Subgroup.mem_sup_left hg)) fun g hg => z g (Subgroup.mem_sup_right hg))
  have : x ∈ ((De ⊔ U.toSubgroup : Subgroup H) : Set H) := this
  rw [Subgroup.mul_normal] at this
  exact this
theorem sk [TotallyDisconnectedSpace H] (hS : GroupRingUnitsOnProduct) {O : Type} [CommRing O] [Algebra ℤ_[l] O] {si : O ≃+* O} (hO : IsUnramifiedWithFrobenius l O si) [Algebra O (PadicAlgCl l)]
    [IsScalarTower ℤ_[l] O (PadicAlgCl l)] (N : Fin 2 → Subgroup H) [∀ i, (N i).Normal] (hN : ∀ i, IsClosed (N i : Set H)) {De : Subgroup H} {F : H}
    (h : ∀ i, Fre l (De.map (QuotientGroup.mk' (N i))) (QuotientGroup.mk' (N i) F)) {R : Type} [CommRing R] [Algebra O R] (hl : IsNilpotent (l : R)) {d d' : ℕ}
    (M : H →* Matrix (Fin d) (Fin d) R) (W : H →* Matrix (Fin d') (Fin d') R) (oM : IsOpen {g | M g = 1}) (oW : IsOpen {g | W g = 1})
    (hM : ∀ g ∈ N 0, M g = 1) (hW : ∀ g ∈ N 1, W g = 1) : ∃ U V : OpenNormalSubgroup H, N 0 ≤ U.toSubgroup ∧ N 1 ≤ V.toSubgroup ∧
      ∀ (s s' : Finset H) (c c' : H → O) (a b a' b' : H → H), (∀ i ∈ s, a i ∈ De ∧ b i ∈ De) → (∀ i ∈ s', a' i ∈ De ∧ b' i ∈ De) → IsUnit (∑ i ∈ s, c i) →
      (∀ e e' (σ : H →* Matrix (Fin e) (Fin e) (PadicAlgCl l)) (σ' : H →* Matrix (Fin e') (Fin e') (PadicAlgCl l)), (∀ g ∈ U.toSubgroup, σ g = 1) → (∀ g ∈ V.toSubgroup, σ' g = 1) →
        (∑ i ∈ s, algebraMap O (PadicAlgCl l) (c i) • σ (a i) ⊗ₖ σ' (b i)).det = (∑ i ∈ s', algebraMap O (PadicAlgCl l) (c' i) • σ (a' i) ⊗ₖ σ' (b' i)).det) →
      (∑ i ∈ s, algebraMap O R (c i) • M (a i) ⊗ₖ W (b i)).det = (∑ i ∈ s', algebraMap O R (c' i) • M (a' i) ⊗ₖ W (b' i)).det := by
  have := fun i => QuotientCocycleDescent.totallyDisconnectedSpace_quotient_of_isClosed₂ (N i) (hN i)
  let M' := QuotientGroup.lift (N 0) M hM
  let W' := QuotientGroup.lift (N 1) W hW
  let r := reindexAlgEquiv R R (finProdFinEquiv (m := d) (n := d'))
  let ρ₀ : (∀ i, H ⧸ N i) →* Matrix (Fin (d * d')) (Fin (d * d')) R := ⟨⟨fun g => r (M' (g 0) ⊗ₖ W' (g 1)), by simp⟩, fun x y => by
    simp only [Pi.mul_apply, map_mul, mul_kronecker_mul]⟩
  let j : ∀ i : Fin 2, H →* ∀ i, H ⧸ N i := fun i => (MonoidHom.mulSingle (fun i => H ⧸ N i) i).comp (QuotientGroup.mk' (N i))
  have jc : ∀ i, Continuous (j i) := fun i => (continuous_mulSingle i).comp QuotientGroup.continuous_mk
  have j0 : ∀ x y, (j 0 x * j 1 y) 0 = QuotientGroup.mk' _ x := fun x y => by simp [j]
  have j1 : ∀ x y, (j 0 x * j 1 y) 1 = QuotientGroup.mk' _ y := fun x y => by simp [j]
  have o : IsOpen (ρ₀.toHomUnits.ker : Set (∀ i, H ⧸ N i)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (IsOpen.mem_nhds
      (((QuotientGroup.isOpenMap_coe _ oM).preimage (continuous_apply (A := fun i => H ⧸ N i) 0)).inter ((QuotientGroup.isOpenMap_coe _ oW).preimage (continuous_apply (A := fun i => H ⧸ N i) 1)))
      ⟨⟨1, map_one M, rfl⟩, ⟨1, map_one W, rfl⟩⟩) ?_)
    rintro g ⟨⟨x, hx, e⟩, ⟨y, hy, e'⟩⟩
    refine Units.ext ?_
    show r (M' (g 0) ⊗ₖ W' (g 1)) = 1
    rw [← show _ = g 0 from e, ← show _ = g 1 from e']
    show r (M x ⊗ₖ W y) = 1
    rw [show M x = 1 from hx, show W y = 1 from hy, one_kronecker_one, map_one]
  obtain ⟨T, -, hT⟩ := hS l O si hO (fun i => H ⧸ N i) _ _ h R _ ρ₀.toHomUnits hl o
  let U : Fin 2 → OpenNormalSubgroup H := fun i => ⟨⟨T.toSubgroup.comap (j i), T.isOpen.preimage (jc i)⟩, Subgroup.Normal.comap inferInstance _⟩
  have hU : ∀ i, N i ≤ (U i).toSubgroup := fun i g hg => by
    show j i g ∈ T.toSubgroup
    rw [MonoidHom.comp_apply, show QuotientGroup.mk' (N i) g = 1 from (QuotientGroup.eq_one_iff g).2 hg, map_one]; exact one_mem _
  have fi : ∀ i, (U i).toSubgroup.FiniteIndex := fun i => by
    have := (U i).toSubgroup.quotient_finite_of_isOpen (U i).isOpen
    exact Subgroup.finiteIndex_of_finite_quotient
  refine ⟨U 0, U 1, hU 0, hU 1, fun s s' c c' a b a' b' h1 h2 h3 h4 => ?_⟩
  have e : ∀ (s : Finset H) (c : H → O) (a b : H → H), (ev ρ₀.toHomUnits (∑ i ∈ s, MonoidAlgebra.single (j 0 (a i) * j 1 (b i)) (c i))).det =
      (∑ i ∈ s, algebraMap O R (c i) • M (a i) ⊗ₖ W (b i)).det := fun s c a b => by
    rw [ev_sum, ← det_reindexAlgEquiv R (R := R) (finProdFinEquiv (m := d) (n := d')), map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    show _ • r (M' (_ : H ⧸ N 0) ⊗ₖ W' (_ : H ⧸ N 1)) = _
    rw [j0, j1]; rfl
  have de : ∀ x ∈ De, ∀ y ∈ De, ∀ i, (j 0 x * j 1 y) i ∈ De.map (QuotientGroup.mk' (N i)) := fun x hx y hy =>
    Fin.forall_fin_two.2 ⟨⟨x, hx, (j0 x y).symm⟩, ⟨y, hy, (j1 x y).symm⟩⟩
  rw [← e, ← e]
  refine hT _ _ (fun g hg => ?_) (by rwa [aug]) fun n τ hτ => ?_
  · simp only [Finset.mem_union] at hg
    rcases hg with hg | hg <;> obtain ⟨i, hi, rfl⟩ := sup _ _ _ _ hg
    exacts [de _ (h1 i hi).1 _ (h1 i hi).2, de _ (h2 i hi).1 _ (h2 i hi).2]
  · rw [ev_sum, ev_sum]
    simp only [map_mul, Units.val_mul]
    exact ProductDeterminants.prod_det (U 0).toSubgroup (U 1).toSubgroup (((Units.coeHom _).comp τ).comp (j 0)) (((Units.coeHom _).comp τ).comp (j 1))
      (fun g hg => congrArg Units.val (hτ hg)) (fun g hg => congrArg Units.val (hτ hg))
      (fun g g' => (Pi.mulSingle_commute (by decide : (0 : Fin 2) ≠ 1) _ _).map ((Units.coeHom _).comp τ)) _ _ _ _ _ _ _ _ h4
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.KroneckerDeterminants
