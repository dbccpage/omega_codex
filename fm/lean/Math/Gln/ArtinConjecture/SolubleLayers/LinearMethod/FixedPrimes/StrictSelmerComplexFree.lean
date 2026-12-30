import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.KolyvaginClassDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Lifting
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.OverLocalRing
namespace ArtinSoluble.L.Fix
open Lines Matrix Function Selmer IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {E : ImagQuad p} {S Z : Set (Place p)} {A R ι ν : Type} [CommRing A] [CA.IsCNL A]
  [CommRing R] [IsLocalRing R] [Algebra A R] [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ν] [DecidableEq ν]
  {W : MatRep K.toSubgroup ν R} {Q : ι → Marked p} {ℓ : ι → ν → R}

local notation "𝕜" => ResidueField R

local instance instIsLocalHomResidueFieldRingHomAlgebraMap : IsLocalHom (algebraMap R 𝕜) := inferInstanceAs (IsLocalHom (residue R))

theorem lifts_quotient {m n : Type} [Fintype m] [Fintype n] {D : Matrix m n R} (h : Lifts 𝕜 D) (I : Ideal R) (v : n → R ⧸ I)
    (hv : mvec D v = 0) : ∃ u, D *ᵥ u = 0 ∧ (fun j => Submodule.mkQ I (u j)) = v := by
  classical
  obtain ⟨r, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (LinearMap.ker (D.map (algebraMap R 𝕜)).mulVecLin))
  choose N h1 h2 using fun j => h (b j) (hb.le (Submodule.subset_span ⟨j, rfl⟩))
  have h0 : D * (of N)ᵀ = 0 := Matrix.ext fun i j => congrFun (h1 j) i
  obtain ⟨C, L, e⟩ := Bundle.exists_homotopy (residue R) D _ h0 fun v hv => by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 (hb.ge hv)
    exact ⟨c, by ext; simp [mulVec, dotProduct, ← h2, mul_comm]⟩
  obtain ⟨u, rfl⟩ := (Submodule.mkQ_surjective I).comp_left v
  have e := congrArg (D * ·) e
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, h0, Matrix.zero_mul, add_zero, Matrix.mul_one] at e
  refine ⟨u - C *ᵥ D *ᵥ u, by simp only [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e, sub_self], funext fun j => ?_⟩
  have hv : mvec D (fun j => Submodule.mkQ I (u j)) = 0 := hv
  simp only [Pi.sub_apply, map_sub, ← matVec_eq_mulVec, map_matVec, hv]
  simp [mvec]

variable (hL : W.Lined A E S Z Q ℓ) (hQ : Rigid A (W.base (ResidueField R)) S Q fun i => algebraMap R (ResidueField R) ∘ ℓ i)
include hL

theorem lift_inv (i : ι) : ∀ y ∈ localInv ((W.tate A).base 𝕜).lin (Q i).w,
    ∃ x ∈ localInv (W.tate A).lin (Q i).w, algebraMap R 𝕜 ∘ x = y := fun y hy => by
  choose e he using fun i => (hL.line i).exists_fixed
  have hT := Bundle.lined_tate hL he
  obtain ⟨x, h1, h2⟩ := (hT.line i).exists_fixed
  have := Bundle.eq_smul_of_fixed ((Bundle.lined_base hT 𝕜).line i) (e := algebraMap R 𝕜 ∘ x)
    ⟨by rw [← RingHom.map_dotProduct, h1, map_one], by rw [MatRep.map_apply, ← comp_mulVec, h2]⟩
    (hy _ (Bundle.φ_smul (hL.new.deep i)))
  obtain ⟨a, ha⟩ := residue_surjective ((algebraMap R 𝕜 ∘ e i) ⬝ᵥ y)
  refine ⟨a • x, Submodule.smul_mem _ _ (Bundle.mem_localInv_of hT.rep (hL.new.deep i) (by rw [Bundle.ρ_τ hT, one_mulVec]) h2), ?_⟩
  rw [this, ← ha]; ext; simp

include hQ

theorem lift_class : ∀ y ∈ (W.base 𝕜).selmerCocyclesTrivialOn A (S ∪ primes K Q) S, ∃ x ∈ W.selmerCocyclesTrivialOn A (S ∪ primes K Q) S, red 𝕜 x = y := by
  have hS := hL.bal.level
  have := exists_lift_tate (k := 𝕜) residue_surjective (E.complex.mono hL.bal.le) (Bundle.level hS Q)
    (isPrimeSet_primes K.toSubgroup Q).stable Set.subset_union_right ((hL.rep.tate hS.pPlaces_subset).mono Set.subset_union_left)
    hL.new.isReps (Classical.arbitrary ι) (by rw [← MatRep.tate_base]; exact hQ.dual) (lift_inv hL)
  rwa [MatRep.tate_base, MatRep.tate_tate, Set.union_diff_cancel_right fun w h => hL.new.disjoint hS.stable h.2 h.1] at this

theorem lift_symbol (I : Ideal R) : ∀ y ∈ W.H1 A (S ∪ primes K Q) S (R ⧸ I),
    ∃ x ∈ W.H1 A (S ∪ primes K Q) S R, ∀ t n, Submodule.mkQ I (x t n) = y t n := by
  have hS := hL.bal.level
  have hZ := (isPrimeSet_primes K.toSubgroup Q).stable
  have hρ := (hL.rep.tate hS.pPlaces_subset).mono (Set.subset_union_left (t := primes K Q))
  have hv := hL.new.isReps
  obtain ⟨o⟩ := ‹Nonempty ι›
  have sZ : ∀ g : K.toSubgroup, ∀ z ∈ primes K Q, g • z ∈ primes K Q := fun g => hZ g g.2
  have ho := hv.mem o
  have h0 := hQ.dual
  rw [MatRep.tate_base] at h0
  have key : ∀ y ∈ ((W.tate A).base 𝕜).H1 A (S ∪ primes K Q) (primes K Q) 𝕜,
      ∃ x ∈ (W.tate A).H1 A (S ∪ primes K Q) (primes K Q) R, red 𝕜 x = y := by
    have hi := lift_inv hL
    generalize W.tate A = ρ at *
    intro b (hb : IsSymbol A (ρ.base 𝕜).lin _ _ b)
    obtain ⟨y, hy⟩ := h0 ⟨hb.cocycle sZ ho, hb.mem_trivialOn sZ ho⟩
    have hy : ∀ g : K.toSubgroup, b ((Q o).w, g • (Q o).w) = (ρ.base 𝕜).lin g y - y := fun g => (congrFun hy g).symm
    choose x hx ex using fun i => hi i (b ((Q i).w, (Q o).w) - y) fun g hg => by
      have := hb.cocycle_eq sZ ho (hv.mem i) g
      rw [hy, hg] at this
      rw [map_sub]; linear_combination -this
    obtain ⟨c, hc, e⟩ := IsContCocycle.exists_symbol (ρ.cocycles A _).zero_mem hρ.cobd (mem_iff_of_reps hv hZ)
      (fun i j g => hv.inj i j g g.2) x fun i g hg => (sub_eq_zero.2 (hx i g hg)).symm
    have hl : ∀ g x, algebraMap R 𝕜 ∘ ρ.lin g x = (ρ.base 𝕜).lin g (algebraMap R 𝕜 ∘ x) := fun g => comp_mulVec (ρ g)
    have hc' : IsSymbol A (ρ.base 𝕜).lin (inertiaOff K (S ∪ primes K Q)) (primes K Q) (red 𝕜 c) :=
      hc.map ((IsScalarTower.toAlgHom A R 𝕜).toLinearMap.compLeft ν) hl
    have e : ∀ i (g : K.toSubgroup), red 𝕜 c ((Q i).w, g • (Q o).w) = b ((Q i).w, (Q o).w) + ((ρ.base 𝕜).lin g y - y) := fun i g => by
      rw [red, e, Pi.zero_apply, zero_sub, neg_sub, map_comp_sub, hl, ex, ex, hb.self, zero_sub, map_neg]; abel
    refine ⟨c, hc, hc'.ext hb sZ ho (fun g => by rw [e, hy, hb.self, zero_add]) fun z hz => ?_⟩
    obtain ⟨i, g, rfl⟩ := (mem_iff_of_reps hv hZ z).1 hz
    exact ⟨g⁻¹, by simpa using e i 1⟩
  have hd : (S ∪ primes K Q) \ primes K Q = S := Set.union_diff_cancel_right fun w h => hL.new.disjoint hS.stable h.2 h.1
  obtain ⟨m, n, D, u, u', P', P, -⟩ := hρ.exists_presents_dual (E.complex.mono hL.bal.le) (Bundle.level hS Q) hZ
    Set.subset_union_right ⟨_, ho⟩ (hd.symm ▸ ⟨_, hS.pPlaces_subset E.v_mem⟩) hv
  rw [hd, MatRep.tate_tate] at P
  intro y hy
  obtain ⟨v, hv, rfl⟩ := (P (R ⧸ I)).surjOn hy
  obtain ⟨x, hx, rfl⟩ := lifts_quotient (((lifts_iff P' (P'.base_symbol 𝕜)).2 key).transpose residue_surjective) I v hv
  exact ⟨_, (P R).mapsTo hx, fun t n => map_matVec _ _ _ _⟩

theorem exists_strict (I : Ideal R) {z : Place p} (hz : z ∈ S) (hp : z ∉ pPlaces p) {e : ν → R}
    (he : ∀ g : K.toSubgroup, g • z = z → ∀ n, (W g *ᵥ e) n - e n ∈ I) :
    ∃ h ∈ W.selmerCocyclesTrivialOn A (S ∪ primes K Q) S, (∀ g n, h g n ∈ I) ∧ ∃ e' : ν → R, (∀ n, e' n - e n ∈ I) ∧
      ∀ g : K.toSubgroup, g • z = z → h g = W g *ᵥ e' - e' := by
  have hS := hL.bal.level
  have sS : ∀ g : K.toSubgroup, ∀ z ∈ S, g • z ∈ S := fun g => hS.stable g g.2
  obtain ⟨r, v, hv, i, rfl⟩ : ∃ (r : ℕ) (v : Fin r → Place p), IsReps K S v ∧ ∃ i, v i = z := by
    obtain ⟨r, v, hv⟩ := hS.toIsPrimeSet.exists_reps
    obtain ⟨i, g, hg, e⟩ := hv.surj z hz
    refine ⟨r, fun i => g • v i, ⟨fun i => hS.stable g hg _ (hv.mem i), fun w hw => ?_, fun i j k hk e => ?_⟩, i, e⟩
    · obtain ⟨j, k, hk, e⟩ := hv.surj w hw
      exact ⟨j, k * g⁻¹, mul_mem hk (inv_mem hg), by simpa [mul_smul]⟩
    · exact hv.inj i j (g⁻¹ * k * g) (mul_mem (mul_mem (inv_mem hg) hk) hg) (by simp [mul_smul, e])
  obtain ⟨o, g, -, hg⟩ := hv.surj _ (hS.pPlaces_subset E.v_mem)
  have ho : o ≠ i := by
    rintro rfl
    exact hp ((Place.Aux.char_smul g _).symm.trans (hg ▸ E.v_mem))
  obtain ⟨y, hy, ey⟩ := IsContCocycle.exists_symbol (W.Z1 A (S ∪ primes K Q) (R ⧸ I)).zero_mem
    (hL.rep.mono Set.subset_union_left).cobd (mem_iff_of_reps hv hS.stable) (fun i j g => hv.inj i j g g.2)
    (fun j => if j = i then fun n => Submodule.mkQ I (e n) else 0) fun j g hg => by
      split_ifs with h
      · subst h
        funext n
        rw [Pi.sub_apply, MatRep.tensor_apply, ← map_matVec, ← map_sub]
        exact ((Submodule.Quotient.mk_eq_zero I).2 (he g hg n)).symm
      · rw [map_zero, sub_zero]; rfl
  obtain ⟨b, hb : IsSymbol _ _ _ _ _, eb⟩ := lift_symbol hL hQ I y hy
  refine ⟨_, ⟨hb.cocycle sS (hv.mem o), hb.mem_trivialOn sS (hv.mem o)⟩, fun g n => ?_, b (v i, v o), fun n => ?_, fun g hg => ?_⟩
  · refine (Submodule.Quotient.mk_eq_zero I).1 ((eb _ n).trans ?_)
    rw [ey, if_neg ho, map_zero]; simp
  · refine (Submodule.Quotient.eq I).1 ((eb _ n).trans ?_)
    have := ey i o 1
    rw [one_smul, if_neg ho, map_zero] at this
    simp [this]
  · exact (hb.cocycle_eq sS (hv.mem o) hz g).trans (by rw [hg]; rfl)

end ArtinSoluble.L.Fix
