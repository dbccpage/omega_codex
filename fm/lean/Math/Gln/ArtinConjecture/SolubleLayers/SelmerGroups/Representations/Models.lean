import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Presentations
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.TransferToAllCoefficients
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.CocycleCount

open IsLocalRing Matrix

namespace ArtinSoluble

open Net Model

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : LimitField p} {S Z : Set (Place p)} {A B R R' ι σ : Type}
  [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing B] [IsNoetherianRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]
  [CommRing R] [Algebra A R] [CommRing R'] [Fintype ι] [DecidableEq ι] [Fintype σ] {ρ : MatRep K.toSubgroup ι R}

theorem IsBalanced.exists_model (hZ : IsBalanced E K S Z) {H : Subgroup K.toSubgroup} (hH : QuotientIsVirtuallyProP p H)
    (hI : inertiaOff K.toSubgroup S ⊆ H) :
    ∃ (n : ℕ) (D : Stage H → Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ K.toSubgroup)) (u : _),
      (Eqns.symbol (inertiaOff K.toSubgroup S) Z).IsModel p D u := by
  let H' : Subgroup K.toSubgroup := ⨅ s : Stage H, s.U.toSubgroup
  have : H'.Normal := Subgroup.normal_iInf_normal fun _ => inferInstance
  have le : H ≤ H' := le_iInf fun s => s.le
  have : Nonempty (Place p) := ⟨E.v⟩
  obtain ⟨N, h1, h2⟩ := hH
  obtain ⟨c, D, u, -, h, -⟩ := (counts_balanced hZ (inertiaOff_le (H := H') hZ.level.pPlaces_subset (hI.trans le))).exists_model
    (virtProP_inf_eps ⟨N, iInf_le (fun s : Stage H => s.U.toSubgroup) ⟨0, N, h1⟩, fun U h => h2 U (le.trans h)⟩
      (by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun s => s.U.isClosed) continuous_epsOn) continuous_epsOn inf_le_right
  let f : Stage H → Stage (H' ⊓ (epsOn K.toSubgroup).ker) := fun s => ⟨s.k, s.U, inf_le_left.trans (iInf_le _ s)⟩
  exact ⟨_, D ∘ f, u ∘ f, fun s X _ π a => h (f s) X π ⟨a.1, a.2, a.3⟩⟩

theorem IsBalanced.selIdeal_eq_lim (hZ : IsBalanced E K S Z) {H : Subgroup K.toSubgroup} [DecidableEq σ]
    {D : Stage H → Matrix σ σ (MonoidAlgebra ℤ K.toSubgroup)} {u}
    (hD : (Eqns.symbol (inertiaOff K.toSubgroup S) Z).IsModel p D u) (hρ : ρ.IsRep A S) (hH : H ≤ MonoidHom.ker ρ) :
    ρ.selmerDetIdeal A S Z = Ideal.span {(ρ.limMat A (stages H) D).det} := 
  Presents.symbolIdeal_eq (hD.presents (bounded_of_primeSet _ hZ.isPrimeSet) hρ.cont hρ.p_mem hH (F := ρ.H1 A S Z)
    fun _ _ _ _ _ _ => Eqns.sol_symbol)

namespace MatRep.IsRep

theorem exists_presents_Z1 (hρ : ρ.IsRep A S) (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) :
    ∃ (m n : ℕ) (D : Matrix (Fin m) (Fin n) R) (u u' : _), Presents (ρ.Z1 A S) D u ∧
      Presents ((ρ.tate A).H1 A S S) Dᵀ u' ∧ n = m + (K.toSubgroup.index / 2 + 1) * Fintype.card ι := by
  simpa only [zero_mul, add_zero] using (counts_cocycle_symbol hK hS (inertiaOff_le (H := MonoidHom.ker ρ) hS.2 hρ.unr)).presents
    continuous_epsOn (Eqns.bounded_cocycle _) (bounded_of_primeSet _ hS.1) hρ.p_mem hρ.cont (hρ.tate hS.2).cont
    (tate_eq hρ.p_mem ρ) (ρ.Z1 A S) ((ρ.tate A).H1 A S S) (fun _ _ _ _ _ _ => Eqns.sol_cocycle)
    fun _ _ _ _ _ _ => Eqns.sol_symbol

theorem exists_presents_dual (hρ : ρ.IsRep A S) (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S)
    (hZ : IsStable K Z) (hZS : Z ⊆ S) (h1 : Z.Nonempty) (h2 : (S \ Z).Nonempty) {v : σ → Place p} (hv : IsReps K Z v) :
    ∃ (m n : ℕ) (D : Matrix (Fin m) (Fin n) R) (u u' : _), Presents (ρ.H1 A S Z) D u ∧
      Presents ((ρ.tate A).H1 A S (S \ Z)) Dᵀ u' ∧
      n + (∑ i, Dual.pDeg K (v i)) * Fintype.card ι = m + K.toSubgroup.index / 2 * Fintype.card ι := 
  have := h1.to_type
  (counts_H1 hK hS (inertiaOff_le (H := MonoidHom.ker ρ) hS.2 hρ.unr) hZ hZS h1 h2 hv).presents continuous_epsOn
    (Eqns.bounded_symbol _ (mem_iff_reps hZ hv)) (bounded_of_primeSet _ (hS.1.diff hZ)) hρ.p_mem hρ.cont (hρ.tate hS.2).cont
    (tate_eq hρ.p_mem ρ) _ _ (fun _ _ _ _ _ _ => Eqns.sol_symbol) fun _ _ _ _ _ _ => Eqns.sol_symbol

theorem exists_presents_H1 (hρ : ρ.IsRep A S) (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S)
    (hZ : IsStable K Z) (hZS : Z ⊆ S) (h1 : Z.Nonempty) :
    ∃ (m n : ℕ) (D : Matrix (Fin m) (Fin n) R) (u : _), Presents (ρ.H1 A S Z) D u := by
  obtain rfl | h := hZS.eq_or_ssubset
  · obtain ⟨m, n, D, -, u, -, P, -⟩ := (hρ.tate hS.2).exists_presents_Z1 hK hS
    rw [tate_tate] at P
    exact ⟨_, _, _, _, P⟩
  · obtain ⟨_, v, hv⟩ := IsPrimeSet.exists_reps ⟨hZ, hS.finite.subset (Set.image_mono hZS)⟩
    obtain ⟨m, n, D, u, -, P, -⟩ := hρ.exists_presents_dual hK hS hZ hZS h1 (Set.nonempty_of_ssubset h) hv
    exact ⟨_, _, _, _, P⟩

theorem exists_square (hρ : ρ.IsRep A S) (hZ : IsBalanced E K S Z) :
    ∃ (n : ℕ) (D : Matrix (Fin n) (Fin n) R) (u u' : _), Presents (ρ.H1 A S Z) D u ∧
      Presents ((ρ.tate A).H1 A S (S \ Z)) Dᵀ u' := by
  have : Nonempty (Place p) := ⟨E.v⟩
  have hS := hZ.level
  obtain ⟨m, n, D, u, u', P, P', e⟩ := (counts_balanced hZ (inertiaOff_le (H := MonoidHom.ker ρ) hS.2 hρ.unr)).presents
    continuous_epsOn (bounded_of_primeSet _ hZ.isPrimeSet) (bounded_of_primeSet _ (hS.1.diff hZ.stable)) hρ.p_mem hρ.cont
    (hρ.tate hS.2).cont (tate_eq hρ.p_mem ρ) (ρ.H1 A S Z) ((ρ.tate A).H1 A S (S \ Z)) (fun _ _ _ _ _ _ => Eqns.sol_symbol)
    fun _ _ _ _ _ _ => Eqns.sol_symbol
  obtain rfl := add_right_cancel e
  exact ⟨_, D, u, u', P, P'⟩

theorem exists_presents_local (hρ : ρ.IsRep A S) (w : Place p) :
    ∃ (m n : ℕ) (D : Matrix (Fin m) (Fin n) R) (u : _) (u' : Matrix ι (Fin m) R),
      Presents ((ρ.res (inf_le_right : w.D ⊓ K.toSubgroup ≤ _)).cocycleFam A ∅) D u ∧
      (∀ (M : Type) [AddCommGroup M] [Module R M],
        Set.BijOn (mvec u') {y : Fin m → M | mvec Dᵀ y = 0} (localInv ((ρ.tate A).tensor M) w)) ∧
      n = m + (1 + Dual.pDeg K w) * Fintype.card ι := by
  have : CompactSpace ↥(w.D ⊓ K.toSubgroup) := isCompact_iff_compactSpace.1 (w.isClosed_D.inter K.isClosed).isCompact
  have le : w.D ⊓ K.toSubgroup ≤ _ := inf_le_right
  obtain ⟨m, n, D, u, u', P, P', e⟩ := (counts_local (K := K) (w := w)).presents continuous_epsOn (Eqns.bounded_cocycle _)
    bounded_invEqns hρ.p_mem (hρ.res le).cont (((hρ.mono (Set.subset_univ _)).tate (Set.subset_univ _)).res le).cont
    (fun φ g => tate_eq hρ.p_mem ρ φ (Subgroup.inclusion le g)) ((ρ.res le).cocycleFam A ∅)
    (fun M _ _ _ _ => (localInv ((ρ.tate A).tensor M) w).comap (LinearMap.proj ())) (fun _ _ _ _ _ _ => Eqns.sol_cocycle)
    fun _ _ _ _ _ _ => sol_invEqns.trans ⟨fun a g hg => a ⟨g, hg, g.2⟩, fun a g => a ⟨g, g.2.2⟩ g.2.1⟩
  refine ⟨m, n, D, u, u' (), P, fun M _ _ => ?_, by simpa using e⟩
  let _ := Module.compHom M (algebraMap A R)
  have : IsScalarTower A R M := .of_algebraMap_smul fun _ _ => rfl
  exact ((Equiv.funUnique Unit (ι → M)).bijective.bijOn_preimage (t := localInv ((ρ.tate A).tensor M) w)).comp (P' M)

section Extend

variable (B) [Algebra A B] [IsLocalHom (algebraMap A B)] [Algebra B R] [IsScalarTower A B R]

theorem isContCocycle_extend (hρ : ρ.IsRep A S) (hS : IsPrimeSet K S) {M : Type} [AddCommGroup M] [Module R M]
    [Module A M] [Module B M] [IsScalarTower A R M] [IsScalarTower B R M] {h : K.toSubgroup → ι → M} :
    IsContCocycle B (ρ.tensor M) (inertiaOff K S) h ↔ IsContCocycle A (ρ.tensor M) (inertiaOff K S) h := by
  have : IsScalarTower A B M := .to₁₂₄ A B R M
  refine ⟨fun a => ⟨a.mul, ?_, a.unr⟩, fun a => ⟨a.mul, a.cont.extend (IsCont.jacobson_le _), a.unr⟩⟩
  obtain ⟨L, le, hL⟩ : ∃ L : LimitField p, L.toSubgroup ≤ K ∧ TotallyComplex L.toSubgroup := by
    have : 1 ≠ complexConjugation p := fun h => by simpa [← h] using eps_complexConjugation (p := p)
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (K.isOpen.inter (isOpen_ne (x := complexConjugation p))) ⟨K.one_mem, this⟩
    exact ⟨N.1, fun _ h => (hN h).1, fun g h => (hN (N.2.conj_mem _ h g⁻¹)).2 (by group)⟩
  have hT := (isLevel_pPlaces _).union (hS.mono le)
  have r := (hρ.res le).mono (T := pPlaces p ∪ S) Set.subset_union_right
  have c : IsCont A fun g => h (Subgroup.inclusion le g) := by
    obtain ⟨c, D, u, -, k, -⟩ := (counts_cocycle_symbol hL hT (inertiaOff_le (H := MonoidHom.ker (ρ.res le)) hT.2 r.unr)).exists_model
      (virtProP_inf_eps (r.cont.virtProP r.p_mem) r.cont.isClosed_ker' continuous_epsOn) continuous_epsOn inf_le_right
    have P := k.presents (Eqns.bounded_cocycle _) r.cont r.p_mem inf_le_left (F := (ρ.res le).Z1 A (pPlaces p ∪ S))
      (fun _ _ _ _ _ _ => Eqns.sol_cocycle) M
    have P' := k.presents (Eqns.bounded_cocycle _) (r.extend B).cont (r.extend B).p_mem inf_le_left
      (F := (ρ.res le).Z1 B (pPlaces p ∪ S)) (fun _ _ _ _ _ _ => Eqns.sol_cocycle) M
    simp only [limMat, limRow, r.cont.lim_extend r.p_mem B] at P P'
    exact ((Set.ext_iff.1 (P'.image_eq.symm.trans P.image_eq) fun g => h (Subgroup.inclusion le g)).1
      ⟨fun g g' => a.mul (Subgroup.inclusion le g) (Subgroup.inclusion le g'), a.cont.comp (continuous_inclusion le),
        fun g ⟨w, hw, hg⟩ => a.unr _ ⟨w, fun h => hw (.inr h), hg⟩⟩).cont
  let U := L.toSubgroup.subgroupOf K.toSubgroup
  have : DiscreteTopology (K.toSubgroup ⧸ U) := QuotientGroup.discreteTopology (L.isOpen.preimage continuous_subtype_val)
  obtain ⟨t, ht, m⟩ : ∃ t : K.toSubgroup → K.toSubgroup, IsLocallyConstant t ∧ ∀ g, (t g)⁻¹ * g ∈ U :=
    ⟨_, (IsLocallyConstant.of_discrete (Quotient.out : K.toSubgroup ⧸ U → _)).comp_continuous QuotientGroup.continuous_mk,
      fun g => QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩
  have := ht.continuous
  refine ((IsCont.of_isLocallyConstant (ht.comp h)).add (hρ.cont.tensor this
    (c.comp (f := fun g => ⟨↑((t g)⁻¹ * g), m g⟩) (by fun_prop)))).congr fun g => ?_
  exact (a.mul (t g) ((t g)⁻¹ * g)).symm.trans (by rw [mul_inv_cancel_left])

theorem cocycles_extend (hρ : ρ.IsRep A S) (hS : IsPrimeSet K S) : ρ.cocycles B S = ρ.cocycles A S :=
  Submodule.ext fun _ => hρ.isContCocycle_extend B hS

omit [IsAdicComplete (maximalIdeal B) B] in
theorem tate_extend (hρ : ρ.IsRep A S) : ρ.tate B = ρ.tate A := congrArg ρ.dual.twist (epsChar_extend hρ.p_mem)

theorem isSymbol_extend (hρ : ρ.IsRep A S) (hS : IsPrimeSet K S) (hZ : IsStable K Z) {M : Type} [AddCommGroup M]
    [Module R M] [Module A M] [Module B M] [IsScalarTower A R M] [IsScalarTower B R M] {b : _ → ι → M} :
    IsSymbol B (ρ.tensor M) (inertiaOff K S) Z b ↔ IsSymbol A (ρ.tensor M) (inertiaOff K S) Z b :=
  ⟨fun a => ⟨a.zero, a.add, a.equiv, a.unr, fun _ hz =>
      ((hρ.isContCocycle_extend B hS).1 (a.cocycle (fun g => hZ g g.2) hz)).cont⟩,
    fun a => ⟨a.zero, a.add, a.equiv, a.unr, fun _ hz =>
      ((hρ.isContCocycle_extend B hS).2 (a.cocycle (fun g => hZ g g.2) hz)).cont⟩⟩

theorem presents_Z1_extend (hρ : ρ.IsRep A S) (hS : IsPrimeSet K S) {m : Type} {D : Matrix m σ R} {u}
    (P : Presents (ρ.Z1 A S) D u) : Presents (ρ.Z1 B S) D u := by
  intro M _ _ _ _
  let _ := Module.compHom M (algebraMap A R)
  have : IsScalarTower A R M := .of_algebraMap_smul fun _ _ => rfl
  convert P M using 1
  exact Set.ext fun _ => hρ.isContCocycle_extend B hS

theorem presents_H1_extend (hρ : ρ.IsRep A S) (hS : IsPrimeSet K S) (hZ : IsStable K Z) {m : Type} {D : Matrix m σ R} {u}
    (P : Presents (ρ.H1 A S Z) D u) : Presents (ρ.H1 B S Z) D u := by
  intro M _ _ _ _
  let _ := Module.compHom M (algebraMap A R)
  have : IsScalarTower A R M := .of_algebraMap_smul fun _ _ => rfl
  convert P M using 1
  exact Set.ext fun _ => hρ.isSymbol_extend B hS hZ

theorem selmerDetIdeal_extend (hρ : ρ.IsRep A S) (hZ : IsBalanced E K S Z) : ρ.selmerDetIdeal B S Z = ρ.selmerDetIdeal A S Z := by
  obtain ⟨n, D, u, -, P, -⟩ := hρ.exists_square hZ
  exact (hρ.presents_H1_extend B hZ.level.toIsPrimeSet hZ.stable P).symbolIdeal_eq.trans P.symbolIdeal_eq.symm

theorem selmerDetGenerator_extend (hρ : ρ.IsRep A S) (hZ : IsBalanced E K S Z) : ρ.selmerDetGenerator B S Z = ρ.selmerDetGenerator A S Z := by
  rw [selmerDetGenerator, hρ.selmerDetIdeal_extend B hZ, selmerDetGenerator]

end Extend

theorem span_selDet (hρ : ρ.IsRep A S) (hZ : IsBalanced E K S Z) : Ideal.span {ρ.selmerDetGenerator A S Z} = ρ.selmerDetIdeal A S Z := by
  obtain ⟨n, D, u, -, P, -⟩ := hρ.exists_square hZ
  exact (Classical.epsilon_spec (p := fun ξ => ρ.selmerDetIdeal A S Z = Ideal.span {ξ}) ⟨_, P.symbolIdeal_eq⟩).symm

variable (R') in
theorem selmerDetIdeal_base [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'] (hρ : ρ.IsRep A S) (hZ : IsBalanced E K S Z) :
    (ρ.base R').selmerDetIdeal A S Z = (ρ.selmerDetIdeal A S Z).map (algebraMap R R') := by
  obtain ⟨n, D, u, -, P, -⟩ := hρ.exists_square hZ
  rw [selmerDetIdeal, (P.base_symbol R').symbolIdeal_eq, selmerDetIdeal, P.symbolIdeal_eq, Ideal.map_span, Set.image_singleton,
    RingHom.map_det]
  rfl

theorem selmerDetIdeal_map [Algebra B R'] (hρ : ρ.IsRep A S) (hZ : IsBalanced E K S Z) (φ : A →+* B) [IsLocalHom φ]
    (f : R →+* R') (hf : ∀ a, f (algebraMap A R a) = algebraMap B R' (φ a)) :
    (ρ.map f).selmerDetIdeal B S Z = (ρ.selmerDetIdeal A S Z).map f := by
  algebraize [φ, f, f.comp (algebraMap A R)]
  have : IsScalarTower A B R' := .of_algebraMap_eq hf
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom φ›
  exact ((hρ.base R').selmerDetIdeal_extend B hZ).trans (hρ.selmerDetIdeal_base R' hZ)

theorem selmerDetGenerator_map [Algebra B R'] [IsLocalRing R'] (hρ : ρ.IsRep A S) (hZ : IsBalanced E K S Z) (φ : A →+* B) [IsLocalHom φ]
    (f : R →+* R') (hf : ∀ a, f (algebraMap A R a) = algebraMap B R' (φ a)) :
    Associated ((ρ.map f).selmerDetGenerator B S Z) (f (ρ.selmerDetGenerator A S Z)) := by
  have e := hρ.selmerDetIdeal_map hZ φ f hf
  rw [← hρ.span_selDet hZ, Ideal.map_span, Set.image_singleton] at e
  exact Fitting.associated_of_span_eq
    ((Classical.epsilon_spec (p := fun ξ => (ρ.map f).selmerDetIdeal B S Z = Ideal.span {ξ}) ⟨_, e⟩).symm.trans e)

variable (R') in
theorem selmerDetGenerator_base [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'] [IsLocalRing R'] (hρ : ρ.IsRep A S)
    (hZ : IsBalanced E K S Z) : Associated ((ρ.base R').selmerDetGenerator A S Z) (algebraMap R R' (ρ.selmerDetGenerator A S Z)) :=
  hρ.selmerDetGenerator_map hZ (.id A) _ fun a => (IsScalarTower.algebraMap_apply A R R' a).symm

theorem selmerDetGenerator_localHom {ρ : MatRep K.toSubgroup ι A} (hρ : ρ.IsRep A S) (hZ : IsBalanced E K S Z) (φ : A →+* B)
    [IsLocalHom φ] : Associated ((ρ.map φ).selmerDetGenerator B S Z) (φ (ρ.selmerDetGenerator A S Z)) := hρ.selmerDetGenerator_map hZ φ φ fun _ => rfl

end MatRep.IsRep

end ArtinSoluble
