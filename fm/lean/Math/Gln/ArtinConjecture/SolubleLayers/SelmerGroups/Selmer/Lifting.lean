import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Dimensions
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.Freeness

open Matrix Function

namespace ArtinSoluble.Selmer

variable {p : ℕ} {A R k I ι σ m n : Type} [CommRing A] [CommRing R] [Algebra A R] [Field k] [Algebra R k]

variable (k) in
abbrev red (h : I → ι → R) : I → ι → k := fun t => algebraMap R k ∘ h t

variable (k) in
def Lifts [Fintype n] (D : Matrix m n R) : Prop :=
  ∀ v, D.map (algebraMap R k) *ᵥ v = 0 → ∃ u, D *ᵥ u = 0 ∧ algebraMap R k ∘ u = v

theorem comp_mulVec [Fintype n] (D : Matrix m n R) (u : n → R) :
    algebraMap R k ∘ (D *ᵥ u) = D.map (algebraMap R k) *ᵥ (algebraMap R k ∘ u) := funext (RingHom.map_mulVec _ _ _)

theorem Lifts.transpose [Fintype m] [Fintype n] [IsLocalHom (algebraMap R k)] (hs : Surjective (algebraMap R k))
    {D : Matrix m n R} (h : Lifts k D) : Lifts k Dᵀ := by
  classical
  obtain ⟨r, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (LinearMap.ker (D.map (algebraMap R k)).mulVecLin))
  choose N h1 h2 using fun j => h (b j) (hb.le (Submodule.subset_span ⟨j, rfl⟩))
  have h0 : D * (of N)ᵀ = 0 := Matrix.ext fun i j => congrFun (h1 j) i
  obtain ⟨C, L, e⟩ := Bundle.exists_homotopy (algebraMap R k) D _ h0 fun v hv => by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hb.ge hv)
    exact ⟨c, by ext; simp [mulVec, dotProduct, ← h2, mul_comm]⟩
  have e := congrArg (fun X => (D * X)ᵀ) e
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, h0, Matrix.zero_mul, add_zero, Matrix.mul_one, transpose_mul] at e
  intro v hv
  obtain ⟨u, rfl⟩ := hs.comp_left v
  refine ⟨u - Cᵀ *ᵥ Dᵀ *ᵥ u, by simp only [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e, sub_self], ?_⟩
  rw [map_comp_sub, comp_mulVec, comp_mulVec, hv, mulVec_zero, sub_zero]

variable [Algebra A k]

theorem lifts_iff [Fintype n] {D : Matrix m n R} {F : Families A R I ι} {F' : Families A k I ι} {u} (P : Presents F D u)
    (P' : Presents F' (D.map (algebraMap R k)) fun t => (u t).map (algebraMap R k)) :
    Lifts k D ↔ ∀ y ∈ F' k, ∃ x ∈ F R, red k x = y := by
  refine ⟨fun h y hy => ?_, fun h v hv => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := (P' k).surjOn hy
    obtain ⟨x, hx, rfl⟩ := h v hv
    exact ⟨_, (P R).mapsTo hx, funext fun t => comp_mulVec (u t) x⟩
  · obtain ⟨y, hy, e⟩ := h _ ((P' k).mapsTo hv)
    obtain ⟨x, hx : D *ᵥ x = 0, rfl⟩ := (P R).surjOn hy
    exact ⟨x, hx, (P' k).injOn ((comp_mulVec D x).symm.trans (by ext; simp [hx])) hv
      ((funext fun t => comp_mulVec (u t) x).symm.trans e)⟩

variable [IsScalarTower A R k] [Fintype ι] [DecidableEq ι]

theorem red_cobd {G : Type} [Group G] (ρ : MatRep G ι R) (x : ι → R) :
    red k (cobd ρ.lin x) = cobd (ρ.base k).lin (algebraMap R k ∘ x) :=
  funext fun g => (map_comp_sub (algebraMap R k) (ρ g *ᵥ x) x).trans (by rw [comp_mulVec]; rfl)

variable [Fact p.Prime] [CA.IsCNL A] [Fintype σ] [IsLocalHom (algebraMap R k)] {K : LimitField p} {S Z : Set (Place p)}
  {ρ : MatRep K.toSubgroup ι R} {v : σ → Place p}

theorem exists_lift_tate (hs : Surjective (algebraMap R k)) (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S)
    (hZ : IsStable K Z) (hZS : Z ⊆ S) (hρ : ρ.IsRep A S) (hv : IsReps K Z v) (o : σ)
    (h0 : (ρ.base k).selmerCocyclesTrivialOn A S Z ≤ LinearMap.range (cobd (ρ.base k).lin))
    (hi : ∀ i, ∀ y ∈ localInv (ρ.base k).lin (v i), ∃ x ∈ localInv ρ.lin (v i), algebraMap R k ∘ x = y) :
    ∀ y ∈ ((ρ.base k).tate A).selmerCocyclesTrivialOn A S (S \ Z), ∃ x ∈ (ρ.tate A).selmerCocyclesTrivialOn A S (S \ Z), red k x = y := by
  have sZ : ∀ g : K.toSubgroup, ∀ z ∈ Z, g • z ∈ Z := fun g => hZ g g.2
  have ho := hv.mem o
  have key : ∀ y ∈ (ρ.base k).H1 A S Z k, ∃ x ∈ ρ.H1 A S Z R, red k x = y := by
    intro b (hb : IsSymbol A (ρ.base k).lin _ _ b)
    obtain ⟨y, hy⟩ := h0 ⟨hb.cocycle sZ ho, hb.mem_trivialOn sZ ho⟩
    have hy : ∀ g : K.toSubgroup, b (v o, g • v o) = (ρ.base k).lin g y - y := fun g => (congrFun hy g).symm
    choose x hx ex using fun i => hi i (b (v i, v o) - y) fun g hg => by
      have := hb.cocycle_eq sZ ho (hv.mem i) g
      rw [hy, hg] at this
      rw [map_sub]; linear_combination -this
    obtain ⟨c, hc, e⟩ := IsContCocycle.exists_symbol (ρ.cocycles A S).zero_mem hρ.cobd (mem_iff_of_reps hv hZ)
      (fun i j g => hv.inj i j g g.2) x fun i g hg => (sub_eq_zero.2 (hx i g hg)).symm
    have hl : ∀ g x, algebraMap R k ∘ ρ.lin g x = (ρ.base k).lin g (algebraMap R k ∘ x) := fun g => comp_mulVec (ρ g)
    have hc' : IsSymbol A (ρ.base k).lin (inertiaOff K S) Z (red k c) :=
      hc.map ((IsScalarTower.toAlgHom A R k).toLinearMap.compLeft ι) hl
    have e : ∀ i (g : K.toSubgroup), red k c (v i, g • v o) = b (v i, v o) + ((ρ.base k).lin g y - y) := fun i g => by
      rw [red, e, Pi.zero_apply, zero_sub, neg_sub, map_comp_sub, hl, ex, ex, hb.self, zero_sub, map_neg]; abel
    refine ⟨c, hc, hc'.ext hb sZ ho (fun g => by rw [e, hy, hb.self, zero_add]) fun z hz => ?_⟩
    obtain ⟨i, g, rfl⟩ := (mem_iff_of_reps hv hZ z).1 hz
    exact ⟨g⁻¹, by simpa using e i 1⟩
  have hρ' := hρ.tate hS.pPlaces_subset
  rw [MatRep.tate_base]
  intro y hy
  rcases (S \ Z).eq_empty_or_nonempty with h2 | h2
  · obtain rfl := hZS.antisymm (Set.diff_eq_empty.1 h2)
    obtain ⟨m, n, D, u, u', P, P', -⟩ := hρ'.exists_presents_Z1 hK hS
    rw [MatRep.tate_tate] at P'
    obtain ⟨x, hx, e⟩ := (lifts_iff P (P.base_cocycle k)).1 (((lifts_iff P' (P'.base_symbol k)).2 key).transpose hs) y hy.1
    exact ⟨x, ⟨hx, fun _ h => (h.2 h.1).elim⟩, e⟩
  obtain ⟨m, n, D, u, u', P', P, -⟩ := hρ.exists_presents_dual hK hS hZ hZS ⟨_, ho⟩ h2 hv
  have hZ' := hS.toIsPrimeSet.diff hZ
  have sZ' : ∀ g : K.toSubgroup, ∀ z ∈ S \ Z, g • z ∈ S \ Z := fun g => hZ'.stable g g.2
  obtain ⟨r, w, hw⟩ := hZ'.exists_reps
  obtain ⟨j, -⟩ := hw.surj _ h2.some_mem
  choose a ha using fun i => hy.2 _ (hw.mem i)
  obtain ⟨b, hb, e⟩ := IsContCocycle.exists_symbol hy.1 (hρ'.base k).cobd (mem_iff_of_reps hw hZ'.stable)
    (fun i j g => hw.inj i j g g.2) a ha
  obtain ⟨c, hc, rfl⟩ := (lifts_iff P (P.base_symbol k)).1 (((lifts_iff P' (P'.base_symbol k)).2 key).transpose hs) b hb
  obtain ⟨x, hx : algebraMap R k ∘ x = _⟩ := hs.comp_left (a j)
  refine ⟨_, Submodule.add_mem _ ⟨IsSymbol.cocycle hc sZ' (hw.mem j), IsSymbol.mem_trivialOn hc sZ' (hw.mem j)⟩
    (hρ'.range_cobd_le _ ⟨x, rfl⟩), funext fun g => ?_⟩
  refine Eq.trans (b := red k c (w j, g • w j) + red k (cobd (ρ.tate A).lin x) g) (map_comp_add _ _ _) ?_
  rw [e, red_cobd, hx, cobd_apply, sub_add_cancel]

end ArtinSoluble.Selmer
