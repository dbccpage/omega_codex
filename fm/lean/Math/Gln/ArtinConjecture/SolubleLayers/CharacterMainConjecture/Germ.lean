import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.TrivialPrimeCount
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.InitialForms

noncomputable section
namespace ArtinSoluble.C
open Iwasawa Expansion System PowerSeries

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K L : LimitField p} {S T : Set (Place p)} {w : Place p} {W κ ι : Type}
  [CommRing W] [Field κ] [Algebra W κ] {χ ψ : K.toSubgroup →* κˣ}

structure IsCh (T : Set (Place p)) (χ : K.toSubgroup →* κˣ) : Prop where
  level : IsLevel K T
  isOpen : IsOpen (χ.ker : Set K.toSubgroup)
  pow_eq : ∃ n : ℕ, χ ^ p ^ n = 1
  unr : ∀ w ∉ T, TrivOn χ w.I

open Classical in
variable (W) in
def pt (T : Set (Place p)) (χ : K.toSubgroup →* κˣ) : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] κ :=
  if h : ∃ f : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] κ, Smooth f ∧ ∀ g, f (of W (toCl _ T g)) = χ g then h.choose
  else (Algebra.ofId W κ).comp (aug W _)

theorem isLevel_min {M : Type} [CommGroup M] {χ : K.toSubgroup →* M} (hT : IsLevel K T) (nt : ∀ w ∈ pPlaces p, ¬ TrivOn χ w.D) :
    IsLevel K.toSubgroup {w ∈ T | ¬ TrivOn χ w.D} :=
  ⟨⟨fun g hg w hw => ⟨hT.stable g hg w hw.1, fun t => hw.2 (t.of_mem (mem_prime_comm ⟨g, hg, rfl⟩))⟩,
    hT.finite.subset (Set.image_mono fun _ h => h.1)⟩, fun w hw => ⟨hT.pPlaces_subset hw, nt w hw⟩⟩

namespace IsCh

theorem mono (h : IsCh S χ) (hT : IsLevel K T) (k : S ⊆ T) : IsCh T χ := ⟨hT, h.isOpen, h.pow_eq, fun w hw => h.unr w fun a => hw (k a)⟩

theorem one (hT : IsLevel K T) : IsCh T (1 : K.toSubgroup →* κˣ) := ⟨hT, by simp, ⟨0, by simp⟩, fun _ _ _ _ => rfl⟩

theorem mul (h : IsCh T χ) (k : IsCh T ψ) : IsCh T (χ * ψ) := by
  obtain ⟨n, hn⟩ := h.pow_eq
  obtain ⟨m, hm⟩ := k.pow_eq
  refine ⟨h.level, Subgroup.isOpen_mono (H₁ := χ.ker ⊓ ψ.ker) (fun g hg => ?_) (h.isOpen.inter k.isOpen), ⟨n + m, ?_⟩,
    fun w hw g hg => by simp [h.unr w hw g hg, k.unr w hw g hg]⟩
  · simp [show χ g = 1 from hg.1, show ψ g = 1 from hg.2]
  · rw [mul_pow χ, pow_add, pow_mul χ, hn, pow_mul' ψ, hm]; ext; simp

theorem pow (h : IsCh T χ) (n : ℕ) : IsCh T (χ ^ n) := by
  induction n with
  | zero => rw [pow_zero χ]; exact one h.level
  | succ n ih => rw [pow_succ χ]; exact ih.mul h

theorem res (h : IsCh T χ) (hL : L.toSubgroup ≤ K.toSubgroup) : IsCh T (χ.comp (Subgroup.inclusion hL)) :=
  ⟨h.level.mono hL, h.isOpen.preimage (continuous_inclusion hL), h.pow_eq.imp fun _ e => MonoidHom.ext fun g => by exact DFunLike.congr_fun e (Subgroup.inclusion hL g),
    fun w hw _ hg => h.unr w hw _ hg⟩

theorem min (h : IsCh T χ) (nt : ∀ w ∈ pPlaces p, ¬ TrivOn χ w.D) : IsCh {w ∈ T | ¬ TrivOn χ w.D} χ :=
  ⟨isLevel_min h.level nt, h.isOpen, h.pow_eq, fun w hw g hg => by
    by_cases t : TrivOn χ w.D
    exacts [t g (w.I_le_D hg), h.unr w (fun a => hw ⟨a, t⟩) g hg]⟩

theorem isLocallyConstant (h : IsCh T χ) : IsLocallyConstant χ := (IsLocallyConstant.iff_exists_open _).2 fun g =>
  ⟨_, h.isOpen.preimage (continuous_mul_const g⁻¹), by simp, fun x hx => by simpa [mul_inv_eq_one] using hx⟩

theorem exists_field (h : IsCh T χ) : ∃ L : LimitField p, L.toSubgroup ≤ K.toSubgroup ∧ ∀ g : K.toSubgroup, ↑g ∈ L ↔ χ g = 1 :=
  ⟨⟨χ.ker.map K.toSubgroup.subtype, K.isOpen.isOpenMap_subtype_val _ h.isOpen⟩, Subgroup.map_subtype_le _,
    fun _ => Subgroup.mem_map_iff_mem K.toSubgroup.subtype_injective⟩

theorem trivOn_iff (h : IsCh T χ) (hw : w ∉ T) {φ : K.toSubgroup} (hφ : w.IsFrob K φ) : TrivOn χ w.D ↔ χ φ = 1 := by
  obtain ⟨L, -, hL⟩ := h.exists_field
  exact ⟨fun k => k φ hφ.mem_D, fun k g hg => (hL g).1 (hφ.D_le (H := L) L.isClosed
    (fun x hx => (hL ⟨x, hx.2⟩).2 (h.unr w hw _ hx.1)) ((hL φ).2 k) ⟨hg, g.2⟩)⟩

theorem exists_lift (h : IsCh T χ) : ∃ ν : Cl K.toSubgroup T →* κˣ, IsOpen (ν.ker : Set (Cl K.toSubgroup T)) ∧ ∀ g, ν (toCl _ T g) = χ g :=
  ⟨QuotientGroup.lift (clKer K.toSubgroup T) χ (sInf_le ⟨h.isOpen, Abelianization.commutator_subset_ker χ,
    h.pow_eq.imp fun _ e g => by simpa using DFunLike.congr_fun e g, fun w hw g hg => h.unr w hw g hg⟩), h.isOpen, fun _ => rfl⟩

theorem congr (h : IsCh T χ) {g g' : K.toSubgroup} (e : toCl _ T g = toCl _ T g') : χ g = χ g' := by
  obtain ⟨ν, -, hν⟩ := h.exists_lift
  rw [← hν, e, hν]

theorem eq_one (h : IsCh T χ) {g : K.toSubgroup} (e : toCl _ T g = 1) : χ g = 1 := by simpa using h.congr (g' := 1) e

theorem of_cl (hT : IsLevel K T) (ν : Cl K.toSubgroup T →* κˣ) {n : ℕ} (h : ∀ g, ν g ^ p ^ n = 1) :
    IsCh T (ν.comp (toCl _ T).toMonoidHom) := by
  have := zpFinite hT
  refine ⟨hT, (Subgroup.isOpen_mono (H₂ := ν.ker) ?_ (IsFiniteZpModule.isOpen_range_pow (Cl K.toSubgroup T) n)).preimage (toCl _ T).continuous,
    ⟨n, MonoidHom.ext fun _ => h _⟩, fun w hw g hg => ?_⟩
  · rintro _ ⟨g, rfl⟩; simpa using h g
  · change ν (toCl _ T g) = 1
    rw [← cl_coe, cl_eq_one_of_mem_I hw hg, map_one]

variable (W) in
theorem pt_spec (h : IsCh T χ) : Smooth (pt W T χ) ∧ ∀ g, pt W T χ (of W (toCl _ T g)) = χ g := by
  obtain ⟨ν, o, hν⟩ := h.exists_lift
  obtain ⟨f, hf, e, -⟩ := exists_smooth W ν ⟨_, o⟩ fun _ h => h
  have : ∃ f : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] κ, Smooth f ∧ ∀ g, f (of W (toCl _ T g)) = χ g := ⟨f, hf, by simp [e, hν]⟩
  rw [pt, dif_pos this]; exact this.choose_spec

theorem smooth (h : IsCh T χ) : Smooth (pt W T χ) := (h.pt_spec W).1
theorem pt_of (h : IsCh T χ) (g) : pt W T χ (of W (toCl _ T g)) = χ g := (h.pt_spec W).2 g

theorem eq_pt [PComplete p W] (h : IsCh T χ) (f : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] κ) (e : ∀ g, f (of W (toCl _ T g)) = χ g) :
    f = pt W T χ :=
  have := zpFinite h.level
  h.smooth.ext ((toCl_surjective _ _).forall.2 fun g => by rw [e, h.pt_of])

theorem pt_lower [PComplete p W] (h : IsCh S χ) (hT : IsLevel K T) (k : S ⊆ T) :
    (pt W S χ).comp (lower K.toSubgroup W k) = pt W T χ := (h.mono hT k).eq_pt _ fun g => by simp [h.pt_of]

end IsCh

theorem Smooth.exists_isFiniteOrderClassCharacter_of_smooth [PComplete p W] (hT : IsLevel K T) {f : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] κ} (hf : Smooth f) :
    ∃ χ : K.toSubgroup →* κˣ, IsCh T χ ∧ f = pt W T χ := by
  obtain ⟨U, hU⟩ := hf
  obtain ⟨n, hn⟩ := Cl.exists_pow_mem U
  have h := IsCh.of_cl hT (f.toMonoidHom.comp (of W)).toHomUnits (n := n) fun g => Units.ext (by simpa using hU _ (hn g))
  exact ⟨_, h, h.eq_pt f fun _ => rfl⟩

variable [Algebra ℤ_[p] W] {F F' : ∀ T, Iwasawa W (Cl K.toSubgroup T)}

def germ (F : ∀ T, Iwasawa W (Cl K.toSubgroup T)) (T : Set (Place p)) (χ : K.toSubgroup →* κˣ) := tay p (pt W T χ) (F T)

variable [CharZero κ]

theorem padic_injective {R : Type} [CommRing R] [CharZero R] (j : ℤ_[p] →+* R) : Function.Injective j :=
  (injective_iff_map_eq_zero j).2 fun x hx => by
    by_contra h
    rw [PadicInt.unitCoeff_spec h, map_mul, ((Units.isUnit _).map j).mul_right_eq_zero, ← Nat.cast_pow, map_natCast] at hx
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.1 hx)

variable (W κ) in
theorem padic_ne_zero {x : ℤ_[p]} (h : x ≠ 0) : algebraMap W κ (algebraMap ℤ_[p] W x) ≠ 0 :=
  (map_ne_zero_iff _ (padic_injective ((algebraMap W κ).comp (algebraMap ℤ_[p] W)))).2 h

variable [CA.IsCNL W] [PComplete p W]

open Classical in
theorem IsSys.step (hF : IsSys F) (h : IsCh S χ) (hw : w ∉ S) {φ : K.toSubgroup} (hφ : w.IsFrob K φ)
    (hy : PolyFn.lin (coord p W κ (toCl _ S φ)) ≠ 0) {m : ℕ} {d}
    (hd : Lead (nTriv E (S ∪ w.prime K) χ + m) (germ F (S ∪ w.prime K) χ) d) :
    ∃ d', Lead (nTriv E S χ + m) (germ F S χ) d' ∧ Associated (restr p κ (Cl.map le_rfl Set.subset_union_left) d)
      ((if χ φ = 1 then PolyFn.lin (coord p W κ (toCl _ S φ)) else 1) * d') := by
  have hT := h.level.union (w.isPrimeSet_prime K)
  have := zpFinite h.level
  have := zpFinite hT
  obtain ⟨u, hu⟩ := (hF S h.level w hw φ hφ).symm
  obtain ⟨c, hc, ac⟩ : ∃ c, Lead (if χ φ = 1 then 1 else 0) (tay p (pt W S χ) (of W (toCl _ S φ) - 1)) c ∧
      Associated c (if χ φ = 1 then PolyFn.lin (coord p W κ (toCl _ S φ)) else 1) := by
    split_ifs with e
    · exact ⟨_, h.smooth.lead_of (by simp [h.pt_of, e]), .refl _⟩
    · refine ⟨_, .zero _, associated_one_iff_isUnit.2 ?_⟩
      rw [h.smooth.constantCoeff_tay]
      exact (Ne.isUnit (by simpa [h.pt_of, sub_eq_zero])).map _
  replace hc := hc.mul (.zero (tay p (pt W S χ) (-u)))
  replace ac := (associated_mul_unit_left c _ ((u.isUnit.neg.map (tay p (pt W S χ))).map constantCoeff)).trans ac
  have h1 := lead_map (restr p κ (Cl.map (le_refl K.toSubgroup) (Set.subset_union_left (s := S)))).toRingHom hd
  rw [germ, ← h.pt_lower hT Set.subset_union_left, ← h.smooth.tay_push, ← hu, nTriv_insert h.level hw] at h1
  obtain ⟨d', h2, e⟩ := lead_cancel (n := nTriv E S χ + m) (a := germ F S χ) (d := restr p κ (Cl.map le_rfl Set.subset_union_left) d) hc
    (ac.ne_zero_iff.2 (by split_ifs <;> simp [hy])) (by
      convert h1 using 1
      · simp [h.trivOn_iff hw hφ, add_assoc]
      · rw [germ, ← map_mul, ← map_mul]; congr 1; ring
      all_goals rfl)
  exact ⟨d', h2, e ▸ ac.mul_right _⟩

theorem coord_ne_zero {G : Type} [CommGroup G] [TopologicalSpace G] {g : G} {l : Dir p G} (h : l g ≠ 1) :
    PolyFn.lin (coord p W κ g) ≠ 0 := fun e => padic_ne_zero W κ (x := (l g).toAdd) h (congrArg (PolyFn.ev l) e)

theorem Chain.dvd (c : Chain K.toSubgroup S T) (hF : IsSys F) (h : IsCh S χ) {m : ℕ}
    (hd : X ^ (nTriv E T χ + m) ∣ germ F T χ) : X ^ (nTriv E S χ + m) ∣ germ F S χ := by
  induction c with
  | refl => exact hd
  | step hS hw hφ hl _ ih =>
    obtain ⟨b, hb⟩ := ih (h.mono (hS.union (Place.isPrimeSet_prime _ _)) Set.subset_union_left) hd
    obtain ⟨_, ⟨b, hb, -⟩, -⟩ := hF.step h hw hφ (coord_ne_zero hl) ⟨b, hb, rfl⟩
    exact ⟨b, hb⟩

theorem Chain.same (c : Chain K.toSubgroup S T) (hF : IsSys F) (hF' : IsSys F') (h : IsCh S χ) (k : IsCh S ψ)
    (e : ∀ g, ψ g = 1 ↔ χ g = 1) (hd : Same (nTriv E T χ) (germ F T χ) (germ F' T ψ)) :
    Same (nTriv E S χ) (germ F S χ) (germ F' S ψ) := by
  induction c with
  | refl => exact hd
  | @step S T hS w hw φ hφ l hl _ ih =>
    have hT := hS.union (w.isPrimeSet_prime _)
    obtain ⟨c, d, hc, hd, a⟩ := ih (h.mono hT Set.subset_union_left) (k.mono hT Set.subset_union_left) hd
    rw [← nTriv_congr e] at hd
    obtain ⟨c', hc', a1⟩ := hF.step (m := 0) h hw hφ (coord_ne_zero hl) hc
    obtain ⟨d', hd', a2⟩ := hF'.step (m := 0) k hw hφ (coord_ne_zero hl) hd
    rw [nTriv_congr e] at hd'
    refine ⟨c', d', hc', hd', (a1.symm.trans ((a.map _).trans a2)).of_mul_left ?_ ?_⟩
    · by_cases h : χ φ = 1 <;> simp [e, h, Associated.refl]
    · split_ifs; exacts [coord_ne_zero hl, one_ne_zero]

theorem IsSys.pt_eq_zero (hF : IsSys F) (h : IsCh T χ) (hw : w ∈ T) (hp : w ∉ pPlaces p) (t : TrivOn χ w.D) : pt W T χ (F T) = 0 := by
  have k : IsCh (T \ w.prime K) χ := ⟨⟨h.level.toIsPrimeSet.diff (w.isPrimeSet_prime _).stable,
    fun v hv => ⟨h.level.pPlaces_subset hv, by rintro ⟨g, -, rfl⟩; exact hp (by simpa using hv)⟩⟩, h.isOpen, h.pow_eq, fun v hv g hg => by
      by_cases a : v ∈ w.prime K
      exacts [t.of_mem a g (v.I_le_D hg), h.unr v (fun b => hv ⟨b, a⟩) g hg]⟩
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  rw [← Set.diff_union_of_subset (prime_subset h.level.stable hw), ← k.pt_lower (k.level.union (w.isPrimeSet_prime _)) Set.subset_union_left]
  refine ((hF _ k.level w (fun a => a.2 (w.mem_prime_self _)) ⟨φ, hφ.mem⟩ hφ).map (pt W _ χ)).eq_zero_iff.2 ?_
  simp [k.pt_of, t ⟨φ, hφ.mem⟩ hφ.mem_D]

end ArtinSoluble.C
