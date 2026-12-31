import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.Versality.ContinuousHomomorphisms

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YVersal1
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal Module Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {A k : Type} [CommRing A] [IsCNL A] [Field k] [CharP k p] [Algebra A k]
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {M : MatRep F.G κ k} {M' : MatRep F.G κ' k}

def Gone (M : MatRep F.G κ k) (S : F.Lev) : Prop := ∀ z ∈ S.set, localInv M.lin z = ⊥

def Reg (M : MatRep F.G κ k) (S T : F.Lev) : Prop := ∀ v ∈ T.primes \ S.primes, (M (frob v) - 1).det ≠ 0

abbrev Arr (A : Type) [CommRing A] [Algebra A k] (M : MatRep F.G κ k) (S : F.Lev) : Submodule k (F.G → κ → k) :=
  M.selmerCocyclesTrivialOn A S.set (S.set \ E.P)

theorem det_ne_iff {B : Matrix κ κ k} : (B - 1).det ≠ 0 ↔ ∀ x, B *ᵥ x = x → x = 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff, not_exists]
  refine forall_congr' fun x => ?_
  rw [sub_mulVec, one_mulVec, sub_eq_zero]
  tauto

theorem inv_eq_bot_iff {z : Place p} :
    localInv M.lin z = ⊥ ↔ ∀ x, (∀ g : F.G, g • z = z → M g *ᵥ x = x) → x = 0 := by
  rw [Submodule.eq_bot_iff]; rfl

theorem inv_smul {z : Place p} (h : localInv M.lin z = ⊥) (g : F.G) : localInv M.lin (g • z) = ⊥ := by
  rw [inv_eq_bot_iff] at h ⊢
  intro x hx
  have : M g⁻¹ *ᵥ x = 0 := h _ fun d hd => by
    have := hx (g * d * g⁻¹) (by simp [mul_smul, hd])
    rw [mulVec_mulVec, ← map_mul, show d * g⁻¹ = g⁻¹ * (g * d * g⁻¹) by group, map_mul,
      ← mulVec_mulVec, this]
  have := congrArg (M g *ᵥ ·) this
  simpa [← map_mul] using this

theorem exists_rep (z : Place p) : ∃ g : F.G, g • (F.prime z).place = z :=
  ⟨⟨F.mover z, F.mover_mem z⟩⁻¹, inv_smul_eq_iff.2 (F.mover_smul z).symm⟩

theorem prime_mem {z : Place p} (hz : z ∈ S.set) : F.prime z ∈ S.primes := S.prime_mem_primes.2 hz

theorem gone_of (h : ∀ v ∈ S.primes, localInv M.lin v.place = ⊥) : Gone M S := fun z hz => by
  obtain ⟨g, e⟩ := exists_rep (F := F) z
  exact e ▸ inv_smul (h _ (prime_mem hz)) g

theorem frob_smul (v : F.Prime) : (frob v : F.G) • v.place = v.place := (isFrob_frob v).mem_D

theorem gone_up (h : Gone M S) (hr : Reg M S T) : Gone M T :=
  gone_of fun v hv => by
    by_cases hS : v ∈ S.primes
    · exact h _ (S.mem_primes.1 hS)
    · exact inv_eq_bot_iff.2 fun x hx => det_ne_iff.1 (hr v (Finset.mem_sdiff.2 ⟨hv, hS⟩)) x (hx _ (frob_smul v))

theorem fix_free (h : Gone M S) (x : κ → k) (hx : ∀ g, M g *ᵥ x = x) : x = 0 := by
  obtain ⟨z, hz⟩ := E.nonempty_Pbar
  exact inv_eq_bot_iff.1 (h z (S.isLevel.pPlaces_subset (E.Pbar_subset_pPlaces hz))) x fun g _ => hx g

theorem stable_P (T : F.Lev) : IsStable F.G (T.set \ E.P) :=
  Selmer.stable_diff T.isLevel.stable (E.isPrimeSet_P F.le).stable

theorem balanced (T : F.Lev) : IsBalanced E F.K T.set (T.set \ E.P) :=
  ⟨F.le, T.isLevel, stable_P T, fun _ h => ⟨T.isLevel.pPlaces_subset (E.Pbar_subset_pPlaces h), fun h' => E.disjoint.ne_of_mem h' h rfl⟩, subset_rfl⟩

theorem finite_cocycles (hM : M.IsRep A S.set) : FiniteDimensional k (M.cocycles A S.set) :=
  Selmer.finite_cocycles (E.complex.mono F.le) S.isLevel hM

theorem finiteDimensional_selmerCocycles₂ (hM : M.IsRep A S.set) (Z : Set (Place p)) : FiniteDimensional k (M.selmerCocyclesTrivialOn A S.set Z) :=
  have := finite_cocycles hM
  Submodule.finiteDimensional_of_le inf_le_left

theorem finrank_levelArrows (hM : M.IsRep A S.set) (h : Gone M S) :
    finrank k (Arr A M S) = Fintype.card κ + selmerCorank A S M := by
  have hZ := balanced S
  obtain ⟨n, v, hv⟩ := hZ.isPrimeSet.exists_reps
  obtain ⟨m, D, u, u', P, -⟩ := hM.exists_square hZ
  have := Selmer.finrank_H1 hZ.stable (E.nonempty_Pbar.mono hZ.lower) hM hv (P.equiv k).finiteDimensional
  rw [Finset.sum_eq_zero fun i _ => by rw [h _ (hZ.upper (hv.mem i)).1, finrank_bot], add_zero] at this
  exact this

theorem levelArrows_eq_of_regular (hM : M.IsRep A S.set) (le : S ≤ T) (hr : Reg M S T) : Arr A M T = Arr A M S := by
  have hP : ∀ {w : Place p}, w ∈ E.P → w ∈ S.set := fun h => S.isLevel.pPlaces_subset (E.P_subset h)
  ext h
  constructor
  · rintro ⟨hc, ht⟩
    refine ⟨⟨hc.mul, hc.cont, ?_⟩, fun z hz => ht z ⟨le hz.1, hz.2⟩⟩
    rintro g ⟨w, hw, hg⟩
    by_cases hT : w ∈ T.set
    swap; exact hc.unr g ⟨w, hT, hg⟩
    obtain ⟨x, hx⟩ := ht w ⟨hT, fun h => hw (hP h)⟩
    rw [hx g (Place.I_le_D _ hg)]
    simp [hM.unr g ⟨w, hw, hg⟩]
  · rintro ⟨hc, ht⟩
    refine ⟨MatRep.cocycles_mono le hc, fun z hz => ?_⟩
    by_cases hS : z ∈ S.set
    · exact ht z ⟨hS, hz.2⟩
    obtain ⟨g, e⟩ := exists_rep (F := F) z
    set v := F.prime z
    have hv : v.place ∉ S.set := fun h => hS (e ▸ (S.isLevel.stable g g.2 _ h))
    have hdet := hr v (Finset.mem_sdiff.2 ⟨prime_mem hz.1, fun h => hv (S.mem_primes.1 h)⟩)
    set φ := frob v
    let x : κ → k := (M φ - 1)⁻¹ *ᵥ h φ
    have hxφ : M φ *ᵥ x - x = h φ := by
      rw [show M φ *ᵥ x - x = (M φ - 1) *ᵥ x by rw [sub_mulVec, one_mulVec], mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), one_mulVec]
    have kc : IsContCocycle A M.lin (inertiaOff F.G S.set) (h - cobd M.lin x) :=
      (M.cocycles A S.set).sub_mem hc (hM.cobd x)
    have zero : ∀ d : F.G, d • v.place = v.place → h d = M.lin d x - x := fun d hd => sub_eq_zero.1 <|
      (Subgroup.mem_map_iff_mem F.G.subtype_injective (x := d)).1 <|
        (isFrob_frob v).D_le (isClosed_map_subtype (H := kc.zeros) kc.cont.isClosed_zero)
          (fun y hy => ⟨⟨y, hy.2⟩, kc.unr _ ⟨v.place, hv, hy.1⟩, rfl⟩)
          ⟨φ, sub_eq_zero.2 hxφ.symm, rfl⟩ ⟨hd, d.2⟩
    exact ⟨_, fun d hd => hc.trivial_smul zero g d (by rw [e]; exact hd)⟩

theorem finrank_selmerCorank_up (hM : M.IsRep A S.set) (h : Gone M S) (le : S ≤ T) (hr : Reg M S T) :
    selmerCorank A T M = selmerCorank A S M := by
  have e1 := finrank_levelArrows hM h
  have e2 := finrank_levelArrows (hM.mono le) (gone_up h hr)
  rw [levelArrows_eq_of_regular hM le hr] at e2
  omega

theorem push {Z : Set (Place p)} (P : (κ' → k) →ₗ[k] κ → k) (hP : ∀ g x, P (M' g *ᵥ x) = M g *ᵥ P x)
    {h : F.G → κ' → k} (hh : h ∈ M'.selmerCocyclesTrivialOn A S.set Z) : (fun g => P (h g)) ∈ M.selmerCocyclesTrivialOn A S.set Z := by
  refine ⟨IsContCocycle.map hh.1 (P.restrictScalars A) hP, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := hh.2 z hz
  refine ⟨P x, fun g hg => ?_⟩
  show P (h g) = _
  rw [hx g hg, map_sub]
  exact congrArg (· - P x) (hP g x)

end ArtinAllFieldsProofs.YVersal1
