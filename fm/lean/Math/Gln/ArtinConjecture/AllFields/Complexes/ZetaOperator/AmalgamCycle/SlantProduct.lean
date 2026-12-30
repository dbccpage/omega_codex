import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamTraceSection
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.AmalgamCycle
open Ch ArtinAllFields.Cx AmalgamFibre Shuffle
open ArtinSoluble.Z.K (map_cob cob_map cob_smul cob_congr cob_mem cob_sub cob_cob cob_cons)
attribute [-simp] Subgroup.coe_subtype
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}

section
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {χ : (Af K)ˣ →* Rˣ} {F G : List (CoveringVertex n K) → M}

theorem valid_units : (unitSys X S χ).Valid :=
  ⟨by simp, by simp [mul_assoc], by simp, fun _ => (LinearMap.mulLeft R _).isLinear, by simp, by simp [mul_assoc], by simp, by simp, by simp, by simp⟩

def sl (F : List (CoveringVertex n K) → M) (s : List (SubspaceFlagVertex K n)) : (unitSys X S χ).Ch →ₗ[R] M := Sys.desc _ fun t c => c • ez F s t

theorem IsTwistedInvariantCochain.post (h : IsTwistedInvariantCochain X S χ F) (f : M →ₗ[R] N) : IsTwistedInvariantCochain X S χ fun s => f (F s) := ⟨by simp [h.nil], fun g m s => by rw [← map_smul, h.inv g m]⟩
protected theorem IsTwistedInvariantCochain.cob (h : IsTwistedInvariantCochain X S χ F) : IsTwistedInvariantCochain X S χ (cob F) := ⟨rfl, fun g m s => by simp only [cob_map, ← cob_smul, h.inv g m]⟩
theorem IsTwistedInvariantCochain.sub (h : IsTwistedInvariantCochain X S χ F) (k : IsTwistedInvariantCochain X S χ G) : IsTwistedInvariantCochain X S χ fun s => F s - G s :=
  ⟨by simp [h.nil, k.nil], fun g m s => by rw [smul_sub, h.inv g m, k.inv g m]⟩

theorem IsTwistedInvariantCochain.sl_of (h : IsTwistedInvariantCochain X S χ F) (s t c) : sl F s ((unitSys X S χ).of t c) = c • ez F s t :=
  Sys.IsCo.desc_of (Φ := unitSys X S χ) (η := fun t c => c • ez F s t) ⟨by simp, fun _ => ⟨by simp [add_smul], by simp [mul_smul]⟩, by simp, fun u t c _ _ => by
    have := eilenbergZilber_list_map id (u.1 * ·) F s t
    rw [List.map_id] at this
    change (χ (toH S u) * c) • ez F s (t.map (u.1 * ·)) = _
    rw [this, mul_comm, mul_smul, ← ez_fun_smul]; simp only [h.inv _ u.2]⟩ trivial

theorem IsTwistedInvariantCochain.map_sl {G} (h : IsTwistedInvariantCochain X S χ F) (k : IsTwistedInvariantCochain X S χ G) (f : M →ₗ[R] N) (π : SubspaceFlagVertex K n → SubspaceFlagVertex K n) (e : ∀ r, f (F r) = G (r.map (Prod.map π id))) (s)
    (w : (unitSys X S χ).Ch) : f (sl F s w) = sl G (s.map π) w := by
  induction w using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of t c _ => simp only [h.sl_of, k.sl_of, map_smul, map_eilenbergZilber₂, e]; rw [← eilenbergZilber_list_map, List.map_id]

theorem IsTwistedInvariantCochain.post_sl (h : IsTwistedInvariantCochain X S χ F) (f : M →ₗ[R] N) (s) (w : (unitSys X S χ).Ch) : f (sl F s w) = sl (fun r => f (F r)) s w := by
  simpa using h.map_sl (h.post f) f id (by simp) s w

theorem IsTwistedInvariantCochain.sl_mem (h : IsTwistedInvariantCochain X S χ F) {P : Submodule R M} {s} (k : ∀ r, r.map Prod.fst ⊆ s → F r ∈ P) (w : (unitSys X S χ).Ch) : sl F s w ∈ P := by
  induction w using Sys.Ch.ind with
  | add x y a b => rw [map_add]; exact add_mem a b
  | of t c _ => rw [h.sl_of]; exact P.smul_mem _ (ez_mem_of_forall_mem fun r _ _ a _ => k r fun i => (a i).1)

theorem IsTwistedInvariantCochain.d_sl [DifferentialGrading M] (h : IsTwistedInvariantCochain X S χ F) (D : IsDifferentialGraded R M) (cl : ∀ r, d (F r) = cob F r) (s) (w : (unitSys X S χ).Ch) :
    d (sl F s w) = cob (sl F · w) s - (-1 : ℤ) ^ s.length • sl F s (d w) := by
  induction w using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b, ArtinSoluble.Z.K.cob_add, smul_add]; abel
  | of t c m =>
    simp only [valid_units.d_of m, map_cob, h.sl_of, D.d_smul, map_eilenbergZilber₂, cl, cob_smul]
    rw [eilenbergZilber_coboundary₃ h.nil, smul_sub, smul_comm]

variable {a : GA K n × GA K 1} {T : Set (Fin (n + 1))} {κ : X.KroneckerData R} {e : List (CoveringVertex n K) → (cover X S χ a T).Ch}

instance normal_fib : (fibGrp X S a).Normal := MonoidHom.normal_ker _

variable (X S χ) in
def gen (s : List (CoveringVertex n K)) := (unitSys X S χ).of (s.map Prod.snd) 1

theorem of_one (t) (c : R) : c • (unitSys X S χ).of t 1 = (unitSys X S χ).of t c := by rw [← ((unitSys X S χ).isCo_of.lin t).smul c 1 trivial]; simp

theorem uInv_gen : IsTwistedInvariantCochain X S χ (gen (n := n) X S χ) := ⟨by simp [gen], fun u m s => by
  rw [gen, gen, of_one, ← valid_units.of_act ⟨u, m⟩ (s := s.map Prod.snd) (a := (1 : R)) trivial]; simp [Function.comp_def]⟩

theorem toUnits_eq : toUnits S χ a T κ = C κ χ T (fibGrp X S a) (gen X S χ) :=
  congrArg (Sys.desc _) (funext₂ fun s φ => by simp only [cupCoveringVertex, cup, gen, of_one, List.map_map]; rfl)

theorem sl_gen (v : SubspaceFlagVertex K n) (w : (unitSys X S χ).Ch) : sl (gen X S χ) [v] w = w := by
  have k (t) : ∀ (F : List (CoveringVertex n K) → (unitSys X S χ).Ch) u, ez F [v] (u :: t) = F ((u :: t).map (v, ·)) := by
    induction t <;> intro F u <;> rw [eilenbergZilber_cons_cons₂] <;> simp [*]
  induction w using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of t c _ => cases t <;> simp [uInv_gen.sl_of, k, gen, of_one, Function.comp_def]

theorem admissible_univ {s : List (AmalgamVertex n K)} (h : AmalgamFibre.Ok X S a T s) : AmalgamFibre.Ok X S a .univ s := fun x m => ⟨trivial, (h x m).2⟩

theorem sub_univ (s) : (cover X S χ a T).sub s ≤ (cover X S χ a .univ).sub s := by
  by_cases h : AmalgamFibre.Ok X S a T s; simp [h, admissible_univ h]; simp [h]

theorem isMap_inc : (cover X S χ a T).IsMap (cover X S χ a .univ) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun s _ _ m => by rw [List.map_id]; exact sub_univ s m, by simp⟩

theorem inc_of {s φ} (m : φ ∈ (cover X S χ a T).sub s) : inc _ (cover X S χ a .univ) ((cover X S χ a T).of s φ) = Sys.of _ s φ := by
  simp [isMap_inc.map_of m]

variable (lev : IsLev p S)
include lev

theorem sec_univ (h : IsSec S χ a T κ e) (s) : toUnits S χ a .univ κ (inc _ _ (e s)) = gen X S χ s := by
  rw [← h.sec _ _ uInv_gen.nil uInv_gen.inv, toUnits_eq]
  induction e s using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of t φ m => rw [inc_of m]; exact ((uInv_gen.toInv lev).C_of lev (sub_univ _ m)).trans ((uInv_gen.toInv lev).C_of lev m).symm

theorem inc_deck (g : grp X S a) (x : (cover X S χ a T).Ch) : inc _ (cover X S χ a .univ) (Sys.deck _ _ g x) = Sys.deck _ _ g (inc _ _ x) := by
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of t φ m => rw [inc_of m, deck_of lev, deck_of lev]; exact inc_of ((valid_uni χ a T lev).sub_act g _ _ m)

theorem sec_uInv (h : IsSec S χ a T κ e) : IsTwistedInvariantCochain X S χ e := ⟨h.nil, fun u m s => by
  let g : grp X S a := ⟨⟨0, 1, u⟩, Subgroup.subset_closure ⟨by
    have k b : rad b (0 : Fin n → K) = 1 := Units.ext (radMat_zero b)
    simp [IsInt, Fixes, k], by simp [Fixes], fixes_one.2 m⟩⟩
  refine Eq.trans (by simp only [g, one_smul]; rfl) ((h.eqv g s).trans ?_)
  induction e s using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of t φ m => rw [deck_of lev]; exact (valid_cov lev).of_act (⟨g, rfl⟩ : fibGrp X S a) m⟩

end

variable {M : Type} [AddCommGroup M] [Module (Cyc R q) M] [DifferentialGrading M] {χ : (Af K)ˣ →* (Cyc R q)ˣ} {F : List (CoveringVertex n K) → M} {ω : Fix R q (unitSys X S χ).Ch}

variable (F ω) in
def fam (s : List (SubspaceFlagVertex K n)) : Fix R q M := fun k => ((-1 : ℤ) ^ k) ^ (s.length + 1) • sl F s (ω k)

theorem IsTwistedInvariantCochain.d_fam (h : IsTwistedInvariantCochain X S χ F) (D : IsDifferentialGraded (Cyc R q) M) (cl : ∀ r, d (F r) = cob F r) (c : d ω = 0) (s) : d (fam F ω s) = cob (fam F ω) s := ext fun k => by
  have e : cob (fam F ω) s k = ((-1 : ℤ) ^ k) ^ s.length • cob (sl F · (ω k)) s := by
    rw [cob_at, ← cob_smul]; exact cob_congr fun t _ l => by rw [← l]; rfl
  have z : sl F s (d ω k) = 0 := by simp [c]
  rw [e]
  rcases k with _ | k
  · rw [d_zero] at z ⊢; simp [fam, h.d_sl D cl, z]
  · simp only [d_succ, map_add, map_zsmul, map_smul] at z
    simp only [d_succ, fam, map_zsmul, h.d_sl D cl]
    rw [smul_comm (per R q k), eq_neg_of_add_eq_zero_right z]
    rcases neg_one_pow_eq_or ℤ k with a | a <;> rcases neg_one_pow_eq_or ℤ s.length with b | b <;> simp [pow_succ, a, b] <;> abel

theorem IsTwistedInvariantCochain.fam_deg (h : IsTwistedInvariantCochain X S χ F) (D : IsDifferentialGraded (Cyc R q) M) {e i : ℤ} (dg : ∀ r, F r ∈ DifferentialGrading.X (r.length - 1 + e)) (m : ω ∈ DifferentialGrading.X i) (s) :
    fam F ω s ∈ DifferentialGrading.X (s.length - 1 + (e + i)) := mem_iff.2 fun k => zsmul_mem (Sys.mem_of_deg _ (fun t c _ l => by
  rw [h.sl_of]; exact D.smul_mem _ (ez_mem_of_forall_mem fun r _ u _ _ => by convert dg r using 2; omega)) (mem_iff.1 m k)) _

end ArtinAllFields.Zeta.AmalgamCycle
