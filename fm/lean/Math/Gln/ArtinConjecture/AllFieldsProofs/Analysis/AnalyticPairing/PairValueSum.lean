import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.HolderOverconvergence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.BoundaryVector.Fubini
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing.AsmValue
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.EF.An.Overconvergence (ev_lev)
open Vec.OverconvergentVectorExistence (compactSubgroupGL)
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] (F : Model 𝔈 K) {s : Bool}

variable (K) in
theorem isPoint : IsPoint (algebraMap (NormalClosureIntegers K) ℂ_[p]) := by
  obtain ⟨ϖ, h⟩ := IsDiscreteValuationRing.exists_irreducible (NormalClosureIntegers K)
  refine ⟨1, ‖ϖ.1‖, norm_nonneg _, not_le.1 fun l => h.not_dvd_one (NormalClosureIntegers.dvd_iff.2 (by simpa using l)), fun k a m => ?_⟩
  rw [h.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, NormalClosureIntegers.dvd_iff] at m
  rw [show ‖algebraMap (NormalClosureIntegers K) ℂ_[p] a‖ = ‖a.1‖ from norm_algebraMap' ℂ_[p] a.1]; simpa using m

theorem cen_mem (z) : Vec.cen N F z ∈ compactSubgroupGL K N := Vec.GroupRingFactorisation.cen_mem (N := N) (F := F) z

theorem coset_box (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∃ h', ∀ g ∈ Vec.cpt K N, ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N,
    IsBox F h' (coset F 𝔉 j g a b) := by
  filter_upwards [𝔉.eventually_subgroup] with j ⟨U, e, o, _, sub, hz⟩
  have one : ((1, 1) : GL (Fin N) K × GL (Fin N) K) ∈ 𝔉.U j := by simpa using (e (1, 1)).1 (one_mem U)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (o.mem_nhds one)
  obtain ⟨h₁, -, le₁⟩ := basis_lev.1.mem_iff.1 hA
  obtain ⟨h₂, -, le₂⟩ := basis_lev.1.mem_iff.1 hB
  have sub₁ : ((lev K N (max h₁ h₂) : Subgroup (GL (Fin N) K)) : Set (GL (Fin N) K)) ⊆ lev K N h₁ := basis_lev.antitone (le_max_left h₁ h₂)
  have sub₂ : ((lev K N (max h₁ h₂) : Subgroup (GL (Fin N) K)) : Set (GL (Fin N) K)) ⊆ lev K N h₂ := basis_lev.antitone (le_max_right h₁ h₂)
  refine ⟨max h₁ h₂, fun g hg a ha b hb => ⟨fun k hk => ?_, fun k hk z u hu u' hu' => ?_⟩⟩
  · have ⟨m₁, m₂⟩ := Set.mem_prod.1 (sub hk)
    refine ⟨?_, ?_⟩
    · have := (compactSubgroupGL K N).mul_mem ha m₁
      rwa [mul_inv_cancel_left] at this
    · have := (compactSubgroupGL K N).mul_mem ((compactSubgroupGL K N).mul_mem ((compactSubgroupGL K N).mul_mem ((compactSubgroupGL K N).inv_mem hg) m₂) hb) hg
      show k.2 ∈ compactSubgroupGL K N
      simpa [mul_assoc] using this
  · have hg2 : g * k.2 ∈ compactSubgroupGL K N := by
      have := (compactSubgroupGL K N).mul_mem ((compactSubgroupGL K N).mul_mem (Set.mem_prod.1 (sub hk)).2 hb) hg
      simpa [mul_assoc] using this
    have hw : g * k.2 * u'⁻¹ * (g * k.2)⁻¹ ∈ lev K N (max h₁ h₂) := Circ.conj_lev hg2 (inv_mem hu')
    have m : (u, g * k.2 * u'⁻¹ * (g * k.2)⁻¹) ∈ U :=
      (e _).2 (hAB (Set.mk_mem_prod (le₁ (sub₁ hu)) (le₂ (sub₂ (inv_mem hw)))))
    have k' : (a⁻¹ * k.1, (g * k.2 * g⁻¹ * b⁻¹)⁻¹) ∈ U := (e _).2 (by simpa [coset] using hk)
    have := (e _).1 (U.mul_mem (U.mul_mem (hz z) k') m)
    show (a⁻¹ * (Vec.cen N F z * k.1 * u), g * (Vec.cen N F z⁻¹ * k.2 * u') * g⁻¹ * b⁻¹) ∈ 𝔉.U j
    refine Set.mem_of_eq_of_mem (Prod.ext_iff.2 ⟨?_, ?_⟩) this
    · simp only [Prod.fst_mul, mul_assoc]
      rw [← mul_assoc a⁻¹, ← (Vec.OverconvergentVectorExistence.cen_comm F z a⁻¹).eq, mul_assoc]
    · have hc (y : GL (Fin N) K) := (Vec.OverconvergentVectorExistence.cen_comm F z y).inv_left.eq
      simp only [Prod.snd_mul]
      rw [map_inv, mul_inv_rev, mul_inv_rev (Vec.cen N F z), inv_inv, ← mul_assoc _ _ (Vec.cen N F z)⁻¹, ← hc,
        mul_assoc _ k.2 u', ← mul_assoc g (Vec.cen N F z)⁻¹, ← hc g]
      group

section
variable {h : ℕ} {C : Set (GL (Fin N) K × GL (Fin N) K)}

theorem box_iff (hC : IsBox F h C) {u v} (hu : u ∈ lev K N h) (hv : v ∈ lev K N h) (k : GL (Fin N) K × GL (Fin N) K) :
    (k.1 * u, k.2 * v) ∈ C ↔ k ∈ C :=
  ⟨fun m => by simpa using hC.mem _ m 1 _ (inv_mem hu) _ (inv_mem hv), fun m => by simpa using hC.mem _ m 1 _ hu _ hv⟩

theorem box_fibre (hC : IsBox F h C) (x : GL (Fin N) K) : IsClopen (Prod.mk x ⁻¹' C) :=
  BoundaryVector.clopen (mem_of_superset (basis_lev.1.mem_of_mem (i := h) trivial) fun u hu y hy => by
    simpa using (box_iff F hC (one_mem _) hu (x, y)).2 hy)

theorem fibre_lc (hC : IsBox F h C) : IsLocallyConstant fun x => Prod.mk x ⁻¹' C :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => (ev_lev x h).mono <| by
    rintro _ ⟨u, hu, rfl⟩
    ext y; simpa using box_iff F hC hu (one_mem _) (x, y)

theorem dom_indicator {χ} {A : Set (GL (Fin N) K)} (c : IsClopen A) (le : A ⊆ Vec.cpt K N) {φ} (hφ : φ ∈ BoundaryVector.dom N s χ) :
    A.indicator φ ∈ BoundaryVector.dom N s χ := by
  obtain ⟨h, b, u⟩ := hφ
  have cc : IsCc (A.indicator (1 : GL (Fin N) K → ℂ_[p])) :=
    ⟨(LocallyConstant.charFn ℂ_[p] c).2, .intro Vec.RationalInterpolation.isCompact_cpt fun x n => Set.indicator_of_notMem (fun m => n (le m)) _⟩
  have le1 (x : Matrix (Fin N) (Fin N) K) : ‖ext0 (A.indicator (1 : GL (Fin N) K → ℂ_[p])) x‖ ≤ 1 := by
    by_cases m : IsUnit x
    · obtain ⟨x, rfl⟩ := m
      rw [LocalModelProperties.extendByZeroFromUnits_val]
      by_cases m : x ∈ A <;> simp [m]
    · simp [LocalModelProperties.extendByZeroFromUnits_of_not_isUnit _ m]
  obtain ⟨h', k, l⟩ := ((under_cc (s := s) (LocalModelProperties.isCc_extendByZeroFromUnits cc) le1).and (eventually_ge_atTop h)).exists
  refine ⟨h', _, BoundedFunctionSets.of_eq (BoundedFunctionSets.under_doms_smul k (u.under_doms_mono l)) fun x => ?_⟩
  rw [LocalModelProperties.extendByZeroFromUnits_val]
  by_cases m : x ∈ A <;> simp [m]

variable [HasQuad K] [Fact (7 ≤ p)]

variable (s) in
theorem doubleVector_finset_sum {J : Type} (t : Finset J) {C : J → Set (GL (Fin N) K × GL (Fin N) K)} {h : ℕ} (hC : ∀ i, IsBox F h (C i)) {x : Vec.Pt K}
    (alg : IsAlg x.χ) {m} {D : Emb p K → ℤ} (big : ∀ σ, (N : ℤ) + D σ ≤ integerWeights x.χ σ) (g : GL (Fin N) K)
    (Ω : J → GL (Fin N) K × GL (Fin N) K → ℂ_[p]) (hΩ : ∀ i, Ω i = (C i).indicator fun k => monom m D (k.1 * g * k.2)) (α β) :
    tn F s (fun k => tn F (!s) (fun k' => ∑ i ∈ t, Ω i (k, k')) x β) x α =
      ∑ i ∈ t, tn F s (fun k => tn F (!s) (fun k' => Ω i (k, k')) x β) x α := by
  obtain ⟨T, hT⟩ := BoundaryVector.exists_form (N := N) F s x α
  obtain ⟨T', hT'⟩ := BoundaryVector.exists_form (N := N) F (!s) x β
  let V := Submodule.pi .univ (fun _ : GL (Fin N) K => BoundaryVector.dom N (!s) x.χ) ⊓ (BoundaryVector.dom N s x.χ).comap (T'.compLeft _)
  have val {φ : GL (Fin N) K → GL (Fin N) K → ℂ_[p]} (hφ : φ ∈ V) :
      tn F s (fun k => tn F (!s) (φ k) x β) x α = T (T'.compLeft _ φ) :=
    (congrArg (fun f => tn F s f x α) (funext fun k => hT' _ (hφ.1 k trivial))).trans (hT _ hφ.2)
  have cpt : BoundaryVector.IsLevelStableSet h F (Vec.cpt K N) := ⟨subset_rfl, fun k hk z u hu =>
    (compactSubgroupGL K N).mul_mem ((compactSubgroupGL K N).mul_mem (cen_mem F z) hk) (Circ.iw_le_cptG (lev_le hu))⟩
  let Ω₀ := (Vec.cpt K N ×ˢ Vec.cpt K N).indicator fun k => monom m D (k.1 * g * k.2)
  have mem (i) : (fun k k' => Ω i (k, k')) ∈ V := by
    have fib (k) : (fun k' => Ω i (k, k')) = (Prod.mk k ⁻¹' C i).indicator fun k' => Ω₀ (k, k') := by
      ext k'
      by_cases c : (k, k') ∈ C i <;> simp [hΩ, c, Ω₀, Set.indicator_of_mem ((hC i).le _)]
    have le (k) : Prod.mk k ⁻¹' C i ⊆ Vec.cpt K N := fun k' c => ((hC i).le c).2
    refine ⟨fun k _ => ?_, ?_⟩
    · show (fun k' => Ω i (k, k')) ∈ _
      rw [fib]
      exact dom_indicator (box_fibre F (hC i) k) (le k) ((BoundaryVector.fubini F cpt cpt alg big m g T' rfl).1 k)
    obtain ⟨l, -, hl⟩ := (Vec.RationalInterpolation.isCompact_cpt : IsCompact (Vec.cpt K N)).elim_nhds_subcover (fun k => {k₁ | Prod.mk k₁ ⁻¹' C i = Prod.mk k ⁻¹' C i})
      fun k _ => (fibre_lc F (hC i)).eventually_eq k
    let S : Finset (Set (GL (Fin N) K)) := l.image fun k => Prod.mk k ⁻¹' C i
    let A (B : Set (GL (Fin N) K)) := Vec.cpt K N ∩ (fun k => Prod.mk k ⁻¹' C i) ⁻¹' {B}
    refine Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (funext fun k => ?_) (Submodule.sum_mem _ fun B (_ : B ∈ S) =>
      dom_indicator (A := A B) ?_ Set.inter_subset_left
        (BoundaryVector.fubini F cpt cpt alg big m g (T' ∘ₗ LinearMap.mulLeft ℂ_[p] (B.indicator 1)) rfl).2))
    · simp only [LinearMap.compLeft_apply, Function.comp_apply, Finset.sum_apply]
      by_cases hk : k ∈ Vec.cpt K N
      · rw [Finset.sum_eq_single (Prod.mk k ⁻¹' C i)]
        · rw [Set.indicator_of_mem (show k ∈ A _ from ⟨hk, rfl⟩), fib]
          simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
          congr 1; ext k'
          by_cases c : (k, k') ∈ C i <;> simp [c, Ω₀]
        · exact fun B _ ne => Set.indicator_of_notMem (fun c => ne c.2.symm) _
        · intro n
          obtain ⟨k₀, hk₀, e⟩ := Set.mem_iUnion₂.1 (hl hk)
          exact absurd (Finset.mem_image.2 ⟨k₀, hk₀, e.symm⟩) n
      · rw [Finset.sum_eq_zero fun B _ => Set.indicator_of_notMem (fun c : k ∈ A B => hk c.1) _, fib,
          Set.eq_empty_of_forall_notMem (s := Prod.mk k ⁻¹' C i) fun k' c => hk ((hC i).le c).1, Set.indicator_empty]
        exact map_zero T'
    · have o : IsClopen (Vec.cpt K N) := BoundaryVector.clopen (mem_of_superset (basis_lev.1.mem_of_mem (i := h) trivial) fun u hu a ha => by
        simpa using cpt.mem a ha 1 u hu)
      exact o.inter ((fibre_lc F (hC i)).isClopen_fiber B)
  have all : (∑ i ∈ t, fun k k' => Ω i (k, k')) ∈ V := V.sum_mem fun i _ => mem i
  calc
    _ = tn F s (fun k => tn F (!s) ((∑ i ∈ t, fun k k' => Ω i (k, k')) k) x β) x α := by
      congr 1; funext k; congr 2; ext k'; simp only [Finset.sum_apply]
    _ = _ := by
      rw [val all, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => (val (mem i)).symm

end
end ArtinAllFieldsProofs.AnalyticPairing.AsmValue
