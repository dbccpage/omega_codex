import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingLocalDuality

open Function Module LinearMap

namespace ArtinSoluble.Tate
open Selmer

section LinAlg

variable {κ W W' C C' : Type} [Field κ] [AddCommGroup W] [Module κ W] [AddCommGroup W'] [Module κ W']
  [AddCommGroup C] [Module κ C] [AddCommGroup C'] [Module κ C'] [FiniteDimensional κ W] [FiniteDimensional κ C]
  [FiniteDimensional κ C']

theorem finrank_ker_flip (B : W →ₗ[κ] C' →ₗ[κ] κ) :
    finrank κ (ker B) + finrank κ C' = finrank κ (ker B.flip) + finrank κ W := by
  have h1 := B.finrank_range_add_finrank_ker
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq (range B)
  rw [dualCoannihilator_range_eq_ker_flip] at h2
  rw [← h1, ← h2, add_comm, add_comm _ (finrank κ (ker B.flip))]
  exact add_assoc _ _ _

theorem finrank_comap (f : C →ₗ[κ] W) (L : Submodule κ W) :
    finrank κ (L.comap f) + finrank κ ↥(range f ⊔ L) = finrank κ C + finrank κ L := by
  have h1 := (f ∘ₗ (L.comap f).subtype).finrank_range_add_finrank_ker
  rw [range_comp, Submodule.range_subtype, Submodule.map_comap_eq, ker_comp,
    (Submodule.comapSubtypeEquivOfLe (ker_le_comap f)).finrank_eq] at h1
  have h2 := f.finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (range f) L
  omega

theorem pt_of_count (B : W →ₗ[κ] W' →ₗ[κ] κ) (f : C →ₗ[κ] W) (f' : C' →ₗ[κ] W') (h0 : ∀ c c', B (f c) (f' c') = 0) {N : ℕ}
    (h1 : finrank κ C + N = finrank κ ((ker B.flip).comap f') + finrank κ W)
    (h2 : finrank κ C' + finrank κ (ker B) = finrank κ ((ker B).comap f) + N) :
    range f ⊔ ker B = ker (B.compl₂ f') ∧ ∀ L : Submodule κ W, ker B ≤ L →
      finrank κ (L.comap f) + N = finrank κ ((L.map B).dualCoannihilator.comap f') + finrank κ L := by
  have a1 := finrank_ker_flip (B.compl₂ f')
  rw [show ker (B.compl₂ f').flip = (ker B.flip).comap f' from rfl] at a1
  have a2 := finrank_comap f (ker B)
  have e : range f ⊔ ker B = ker (B.compl₂ f') := Submodule.eq_of_le_of_finrank_eq
    (sup_le (by rintro _ ⟨c, rfl⟩; exact LinearMap.ext (h0 c)) fun x hx => LinearMap.ext fun c => LinearMap.congr_fun hx (f' c))
    (by omega)
  refine ⟨e, fun L hL => ?_⟩
  have b1 := finrank_ker_flip (B.compl₂ f' ∘ₗ L.subtype)
  rw [show ker (B.compl₂ f' ∘ₗ L.subtype).flip = (L.map B).dualCoannihilator.comap f' by
      ext; rw [mem_ker, LinearMap.ext_iff]; simp,
    ker_comp, ← e] at b1
  have b2 := finrank_comap L.subtype (range f ⊔ ker B)
  rw [Submodule.range_subtype, sup_left_comm, sup_eq_left.2 hL] at b2
  have b3 := finrank_comap f L
  omega

end LinAlg

variable {p : ℕ} {K : LimitField p} {S Z : Set (Place p)} {A R M κ ι σ : Type} [CommRing A] [CommRing R] [Algebra A R]
  [Field κ] [Algebra A κ] [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module A M] [Module R M] {v : σ → Place p}

section Ring
variable {ρ : MatRep K.toSubgroup ι R}

omit [Algebra A R] in
theorem loc_mem {J h} (hh : IsContCocycle A (ρ.tensor M) J h) (w : Place p) : IsContCocycle A ((ρ.loc w).tensor M) ∅ (loc w h) :=
  ⟨fun a b => hh.mul (toK a) (toK b), hh.cont.comp (continuous_inclusion (inf_le_right : w.D ⊓ K.toSubgroup ≤ _)), nofun⟩

theorem invariants_loc (w : Place p) : (ρ.loc w).lin.invariants = localInv ρ.lin w :=
  Submodule.ext fun _ => ⟨fun h g hg => h ⟨g, hg, g.2⟩, fun h g => h (toK g) g.2.1⟩

theorem mem_trivialOn_iff {J h} (hh : IsContCocycle A ρ.lin J h) (hv : IsReps K Z v) :
    h ∈ trivialOn ρ.lin Z ↔ ∀ i, loc (v i) h ∈ ρ.localOneCoboundaries (v i) := by
  refine ⟨fun H i => (H _ (hv.mem i)).imp fun x hx => funext fun g => (hx (toK g) g.2.1).symm, fun H z hz => ?_⟩
  obtain ⟨i, g, hg, rfl⟩ := hv.surj z hz
  obtain ⟨x, hx⟩ := H i
  exact ⟨_, hh.trivial_smul (z := v i) (x := x) (fun d hd => (congrFun hx ⟨d, hd, d.2⟩).symm) ⟨g, hg⟩⟩

variable (A ρ S v) in
noncomputable def locAll : ρ.cocycles A S →ₗ[R] ∀ i, ρ.localOneCocycles A (v i) :=
  ⟨⟨fun h i => ⟨loc (v i) h.1, loc_mem h.2 _⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable [Fact p.Prime] [CA.IsCNL A] [Fintype σ]

noncomputable def pairAll (hρ : ρ.IsRep A S) (v : σ → Place p) :
    (∀ i, ρ.localOneCocycles A (v i)) →ₗ[R] (∀ i, (ρ.tate A).localOneCocycles A (v i)) →ₗ[R] R :=
  ∑ i, ((hρ.isTate (v i)).form R).compl₁₂ (proj i) (proj i)

theorem pairAll_apply (hρ : ρ.IsRep A S) (x y) : pairAll hρ v x y = ∑ i, (hρ.isTate (v i)).form R (x i) (y i) := by
  simp [pairAll]

theorem sum_pair [IsScalarTower A R M] (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v)
    (hρ : ρ.IsRep A S) {h h'} (hh : IsContCocycle A (ρ.tensor M) (inertiaOff K S) h)
    (hh' : IsContCocycle A (ρ.tate A).lin (inertiaOff K S) h') : ∑ i, pair A (loc (v i) h) (loc (v i) h') = 0 := by
  refine (IsTate.isC2_cup ⟨hρ.p_mem, hρ.cont, rfl⟩ hh hh').sum_localInvariant_eq_zero hK hS hv fun w hw a b j _ _ hj => ?_
  have hj : j ∈ inertiaOff K S := ⟨w, hw, hj⟩
  simp [show mvec (ρ a) (0 : ι → M) = 0 from (matVecLin M (ρ a)).map_zero,
    cup_eq hh', hh.mul, hh'.mul, hh.unr j hj, hh'.unr j hj, (hρ.tate hS.pPlaces_subset).unr j hj]

end Ring

variable [Fact p.Prime] [CA.IsCNL A] [Fintype σ] {ρ : MatRep K.toSubgroup ι κ}

theorem mem_ker_pairAll (hρ : ρ.IsRep A S) {x} : x ∈ ker (pairAll hρ v) ↔ ∀ i, (x i).1 ∈ ρ.localOneCoboundaries (v i) := by
  classical
  simp only [mem_ker, LinearMap.ext_iff, pairAll_apply, LinearMap.zero_apply]
  refine ⟨fun H i => (hρ.isTate _).mem_range_cobd (x i).2 fun y hy => ?_, fun H y => Finset.sum_eq_zero fun i _ => ?_⟩
  · have := H (Pi.single i ⟨y, hy⟩)
    rwa [Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, map_zero], Pi.single_eq_same] at this
  · obtain ⟨a, ha⟩ := H i
    rw [IsTate.form_apply, ← ha, (hρ.isTate _).pair_cobd a (y i).2]

theorem mem_ker_flip_pairAll (hρ : ρ.IsRep A S) {x} :
    x ∈ ker (pairAll hρ v).flip ↔ ∀ i, (x i).1 ∈ (ρ.tate A).localOneCoboundaries (v i) := by
  classical
  simp only [mem_ker, LinearMap.ext_iff, flip_apply, pairAll_apply, LinearMap.zero_apply]
  refine ⟨fun H i => (hρ.isTate _).symm.mem_range_cobd (x i).2 fun y hy => ?_, fun H y => Finset.sum_eq_zero fun i _ => ?_⟩
  · have := H (Pi.single i ⟨y, hy⟩)
    rw [(hρ.isTate _).pair_flip hy (x i).2, neg_eq_zero]
    rwa [Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, map_zero₂], Pi.single_eq_same] at this
  · obtain ⟨a, ha⟩ := H i
    rw [IsTate.form_apply, ← ha, (hρ.isTate _).pair_cobd' (y i).2 a]

variable (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v) (hρ : ρ.IsRep A S)
include hK hS hv

set_option maxHeartbeats 1000000 in
theorem poitouTate_aux :
    range (locAll S A v ρ) ⊔ ker (pairAll hρ v) = ker ((pairAll hρ v).compl₂ (locAll S A v (ρ.tate A))) ∧
    ∀ L, ker (pairAll hρ v) ≤ L →
      finrank κ (L.comap (locAll S A v ρ)) + (Fintype.card σ + K.toSubgroup.index / 2) * Fintype.card ι =
        finrank κ ((L.map (pairAll hρ v)).dualCoannihilator.comap (locAll S A v (ρ.tate A))) + finrank κ L := by
  have hρ' := hρ.tate hS.pPlaces_subset
  have := finite_cocycles hK hS hρ
  have := finite_cocycles hK hS hρ'
  have : ∀ i, FiniteDimensional κ (ρ.localOneCocycles A (v i)) := fun i => (hρ.isTate (v i)).finrank_contCocycles.1
  have sha : ∀ (ρ : MatRep K.toSubgroup ι κ) (N : Submodule κ (∀ i, ρ.localOneCocycles A (v i))),
      (∀ {x}, x ∈ N ↔ ∀ i, (x i).1 ∈ ρ.localOneCoboundaries (v i)) → finrank κ (N.comap (locAll S A v ρ)) = finrank κ (ρ.selmerCocyclesTrivialOn A S S) := by
    intro ρ N hN
    rw [show N.comap (locAll S A v ρ) = (trivialOn ρ.lin S).comap (ρ.cocycles A S).subtype from
      Submodule.ext fun h => hN.trans (mem_trivialOn_iff h.2 hv).symm, ← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype]
  refine pt_of_count (pairAll hρ v) (locAll S A v ρ) (locAll S A v (ρ.tate A)) (fun c c' => ?_) ?_ ?_
  · simp only [pairAll_apply, IsTate.form_apply]
    exact sum_pair (h := c.1) (h' := c'.1) hK hS hv hρ c.2 c'.2
  · have e : ∀ i, finrank κ (ρ.localOneCocycles A (v i)) =
        finrank κ (localInv (ρ.tate A).lin (v i)) + (1 + Dual.pDeg K (v i)) * Fintype.card ι := fun i => by
      rw [← invariants_loc]; exact (hρ.isTate (v i)).finrank_contCocycles.2
    obtain ⟨d, hd⟩ := two_dvd_index hK
    rw [sha _ _ (mem_ker_flip_pairAll hρ), finrank_cocycles hK hS hρ hv, finrank_pi_fintype]
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, sum_pDeg_level hS hv, hd]
    simp; ring
  · let f : ker (pairAll hρ v) ≃ₗ[κ] ∀ i, ρ.localOneCoboundaries (v i) :=
      { toFun x i := ⟨_, (mem_ker_pairAll hρ).1 x.2 i⟩
        invFun x := ⟨fun i => ⟨x i, let ⟨a, e⟩ := (x i).2; e ▸ (hρ.isTate _).cobd_mem a⟩, (mem_ker_pairAll hρ).2 fun i => (x i).2⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have e : ∑ i, (finrank κ (ρ.localOneCoboundaries (v i)) + finrank κ (localInv ρ.lin (v i))) = Fintype.card σ * Fintype.card ι :=
      Finset.sum_const_nat fun i _ => by
        rw [← invariants_loc, ← show ker (cobd (ρ.loc (v i)).lin) = (ρ.loc (v i)).lin.invariants by
          ext; simp only [mem_ker, funext_iff (α := Loc _ _), cobd_apply, Pi.zero_apply, sub_eq_zero]; rfl,
          finrank_range_add_finrank_ker, finrank_fintype_fun_eq_card]
    rw [sha _ _ (mem_ker_pairAll hρ), finrank_cocycles hK hS hρ' hv, MatRep.tate_tate, f.finrank_eq, finrank_pi_fintype]
    rw [Finset.sum_add_distrib] at e
    linarith

include hρ in
theorem exists_global (x : ∀ i, ρ.localOneCocycles A (v i)) (h0 : ∀ h' ∈ (ρ.tate A).cocycles A S, ∑ i, pair A (x i).1 (loc (v i) h') = 0) :
    ∃ h ∈ ρ.cocycles A S, ∀ i, (x i).1 - loc (v i) h ∈ ρ.localOneCoboundaries (v i) := by
  obtain ⟨_, ⟨h, rfl⟩, b, hb, e⟩ := Submodule.mem_sup.1 ((poitouTate_aux hK hS hv hρ).1.ge
    (mem_ker.2 (LinearMap.ext fun h' => (pairAll_apply hρ x _).trans (h0 h'.1 h'.2))))
  rw [eq_sub_of_add_eq' e] at hb
  exact ⟨h, h.2, (mem_ker_pairAll hρ).1 hb⟩

theorem finrank_condition (L : Submodule κ (∀ i, ρ.localOneCocycles A (v i))) 
    (hL : ∀ x : ∀ i, ρ.localOneCocycles A (v i), (∀ i, (x i).1 ∈ ρ.localOneCoboundaries (v i)) → x ∈ L) :
    finrank κ (L.comap (locAll S A v ρ)) + (Fintype.card σ + K.toSubgroup.index / 2) * Fintype.card ι =
      finrank κ ((L.map (pairAll hρ v)).dualCoannihilator.comap (locAll S A v (ρ.tate A))) + finrank κ L :=
  (poitouTate_aux hK hS hv hρ).2 L fun x hx => hL x ((mem_ker_pairAll hρ).1 hx)

end ArtinSoluble.Tate
