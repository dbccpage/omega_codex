import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AffineTrace.TranslationCohomology
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AffineTrace.WildLattice
noncomputable section
open scoped Pointwise CompactlySupported Classical
namespace ArtinAllFields.Cx.AffTr
open Kron Filter Topology PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {g : ℕ} {Q X : Type} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [T2Space Q]

theorem tendsto_red {l : Filter X} {u : X → ℤ_[p]} {a} : Tendsto u l (𝓝 a) ↔ ∀ m, ∀ᶠ x in l, toZModPow m (u x) = toZModPow m a := by
  have h : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  simp only [← RingHom.sub_mem_ker_iff, ker_toZModPow, ← norm_le_pow_iff_mem_span_pow]
  simp [(Metric.nhds_basis_closedBall_pow (inv_pos.2 (one_pos.trans h)) (inv_lt_one_of_one_lt₀ h)).tendsto_right_iff, dist_eq_norm]

variable (p Q) in
abbrev Fn := C_c(Q, ℤ_[p])

theorem red_congr (μ : Fn p Q →ₗ[ℤ_[p]] ℤ_[p]) {f f' : Fn p Q} {m} (h : ∀ z, toZModPow m (f z) = toZModPow m (f' z)) :
    toZModPow m (μ f) = toZModPow m (μ f') := by
  simp only [← RingHom.sub_mem_ker_iff, ker_toZModPow, Ideal.mem_span_singleton] at h ⊢
  choose k h using h
  have ne : (p : ℤ_[p]) ^ m ≠ 0 := by simp [hp.out.ne_zero]
  refine ⟨μ ⟨⟨k, ((continuous_const_mul _).isClosedEmbedding (mul_right_injective₀ ne)).continuous_iff.2 ((f - f').continuous.congr h)⟩,
    (f - f').hasCompactSupport.mono fun z n => (h z).trans_ne (mul_ne_zero ne n)⟩, ?_⟩
  rw [← map_sub, ← smul_eq_mul, ← map_smul]
  exact congrArg μ (DFunLike.ext _ _ h)

def pull (a : Q ≃ₜ Q) : Fn p Q →ₗ[ℤ_[p]] Fn p Q :=
  ⟨⟨fun f => ⟨⟨f ∘ a, f.continuous.comp a.continuous⟩, f.hasCompactSupport.comp_homeomorph a⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
@[simp] theorem pull_apply (a) (f : Fn p Q) (z) : pull a f z = f (a z) := rfl
def sh (x : Q) : Fn p Q →ₗ[ℤ_[p]] Fn p Q := pull (.addLeft x)
@[simp] theorem sh_apply (x) (f : Fn p Q) (z) : sh x f z = f (x + z) := rfl
theorem sh_comm (x y) (f : Fn p Q) : sh x (sh y f) = sh y (sh x f) := by ext; simp [add_left_comm]

def ind (U : Set Q) : Fn p Q := if h : IsTest .univ U then
  ⟨⟨U.indicator 1, h.isClopen.continuous_indicator continuous_const⟩, .intro h.1 fun _ h => Set.indicator_of_notMem h _⟩ else 0
theorem ind_apply {U : Set Q} (h : IsTest .univ U) (z) : (ind U : Fn p Q) z = if z ∈ U then 1 else 0 := by rw [ind, dif_pos h]; rfl
theorem ind_image {U : Set Q} (h : IsTest .univ U) (a : Q ≃ₜ Q) : (ind (a '' U) : Fn p Q) = pull a.symm (ind U) := by
  ext; rw [ind_apply (h.image a (Set.mapsTo_univ _ _)), a.image_eq_preimage_symm, pull_apply, ind_apply h]; rfl
theorem ind_add {U : Set Q} (h : IsTest .univ U) (x : Q) : (ind ((x + ·) '' U) : Fn p Q) = sh (-x) (ind U) := ind_image h (.addLeft x)

variable [TopologicalSpace X] (e : Q →+ Fin g → ℚ_[p])

def TameInvariantMeasures : Submodule ℤ_[p] (Fn p Q → ℤ_[p]) where
  carrier := {μ | IsLinearMap ℤ_[p] μ ∧ ∀ y, e y = 0 → ∀ f, μ (sh y f) = μ f}
  zero_mem' := ⟨LinearMap.isLinear 0, by simp⟩
  add_mem' a b := ⟨(a.1.mk' + b.1.mk').isLinear, fun y h f => by simp [a.2 y h, b.2 y h]⟩
  smul_mem' r _ a := ⟨(r • a.1.mk').isLinear, fun y h f => by simp [a.2 y h]⟩

variable {e}
def ev : TameInvariantMeasures e →ₗ[ℤ_[p]] Fn p Q →ₗ[ℤ_[p]] ℤ_[p] := ⟨⟨fun μ => μ.2.1.mk', fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem ev_ext {μ ν : TameInvariantMeasures e} (h : ∀ f, ev μ f = ev ν f) : μ = ν := Subtype.ext (funext h)

def dual (φ : Fn p Q →ₗ[ℤ_[p]] Fn p Q) (h : ∀ y, e y = 0 → ∃ z, e z = 0 ∧ ∀ f, φ (sh y f) = sh z (φ f)) : TameInvariantMeasures e →+ TameInvariantMeasures e :=
  .mk' (fun μ => ⟨ev μ ∘ₗ φ, LinearMap.isLinear _, fun y k f => let ⟨z, k, H⟩ := h y k; (congrArg μ.1 (H f)).trans (μ.2.2 z k _)⟩) fun _ _ => rfl
@[simp] theorem ev_dual (φ h) (μ : TameInvariantMeasures e) (f) : ev (dual φ h μ) f = ev μ (φ f) := rfl

theorem continuous_tameInvariantMeasures_iff {μ : X → TameInvariantMeasures e} : Continuous μ ↔ ∀ f, Continuous fun x => ev (μ x) f := continuous_induced_rng.trans continuous_pi_iff

section
variable (a : X → Q ≃ₜ Q) (c : Continuous fun z : X × Q => a z.1 z.2) (c' : Continuous fun z : X × Q => (a z.1).symm z.2) (f : Fn p Q)
include c c'
theorem eventually_pull (x m) : ∀ᶠ y in 𝓝 x, ∀ z, toZModPow m (f (a y z)) = toZModPow m (f (a x z)) := by
  have k (u : X × Q → Q) (c : Continuous u) (h : ∀ w, u (x, w) = w) : ∀ᶠ y in 𝓝 x, ∀ w ∈ tsupport f, toZModPow m (f (u (y, w))) = toZModPow m (f w) :=
    f.hasCompactSupport.eventually_forall_of_forall_eventually fun w _ => by
      simpa [h, sub_eq_zero] using tendsto_red.1 ((show Continuous fun z : X × Q => f (u z) - f z.2 by fun_prop).tendsto (x, w)) m
  filter_upwards [k (fun z => a z.1 ((a x).symm z.2)) (c.comp₂ continuous_fst (a x).symm.continuous.snd') (by simp),
    k (fun z => a x ((a z.1).symm z.2)) ((a x).continuous.comp c') (by simp)] with y h h' z
  by_cases u : a x z ∈ tsupport f
  · simpa using h _ u
  by_cases v : a y z ∈ tsupport f
  · simpa using (h' _ v).symm
  rw [image_eq_zero_of_notMem_tsupport u, image_eq_zero_of_notMem_tsupport v]

theorem continuous_pull {μ : X → TameInvariantMeasures e} (h : Continuous μ) : Continuous fun x => ev (μ x) (pull (a x) f) :=
  continuous_iff_continuousAt.2 fun x => tendsto_red.2 fun m => by
    filter_upwards [eventually_pull a c c' f x m, tendsto_red.1 ((continuous_tameInvariantMeasures_iff.1 h (pull (a x) f)).tendsto x) m] with y u v
    exact (red_congr _ (f := pull (a y) f) (f' := pull (a x) f) u).trans v
end

variable (e)
def transl : Act Q (TameInvariantMeasures e) where
  τ x := dual (sh x) fun y h => ⟨y, h, sh_comm x y⟩
  zero μ := ev_ext fun f => congrArg (ev μ) (by ext; simp)
  add x y μ := ev_ext fun f => congrArg (ev μ) (by ext; simp [add_assoc])
  cont := continuous_tameInvariantMeasures_iff.2 fun f => continuous_pull (fun z : Q × TameInvariantMeasures e => .addLeft z.1) (continuous_fst.fst.add continuous_snd)
    (continuous_fst.fst.neg.add continuous_snd) f continuous_snd
theorem ev_τ (x μ f) : ev ((transl e).τ x μ) f = ev μ (sh x f) := rfl
theorem ev_T (x μ f) : ev ((transl e).T x μ) f = ev μ (sh x f - f) := (map_sub (ev μ) _ _).symm

def kill (s : Set Q) : AddSubgroup (TameInvariantMeasures e) where
  carrier := {μ | ∀ f, (∀ t ∈ s, sh t f = f) → ev μ f = 0}
  zero_mem' _ _ := rfl
  add_mem' a b f h := by simp [a f h, b f h]
  neg_mem' a f h := by simp [a f h]

variable {e}
theorem reg_kill {n} (t : Fin n → Q) (s : Set Q) (H : ∀ i, ∃ S : Fn p Q →ₗ[ℤ_[p]] Fn p Q, (∀ f, sh (t i) (S f) - S f = f) ∧
    ∀ y, (e y = 0 ∨ y ∈ s ∨ ∃ j ≠ i, t j = y) → ∀ f, S (sh y f) = sh y (S f)) : (transl e).Reg (kill e (s ∪ .range t)) t (kill e s) := by
  induction n generalizing s with
  | zero => rw [Set.range_eq_empty, Set.union_empty]; exact .nil t
  | succ n ih =>
    rw [Fin.range_fin_succ, Set.union_insert, ← Set.insert_union]
    refine .cons t _ _ ?_ (ih _ _ fun i => (H i.succ).imp fun S h => ⟨h.1, fun y k => h.2 y ?_⟩)
    swap
    · obtain k | (rfl | k) | ⟨j, ne, k⟩ := k
      exacts [.inl k, .inr (.inr ⟨0, i.succ_ne_zero.symm, rfl⟩), .inr (.inl k), .inr (.inr ⟨j.succ, by simpa, k⟩)]
    obtain ⟨S, d, c⟩ := H 0
    have st (s x μ) (h : μ ∈ kill e s) : (transl e).τ x μ ∈ kill e s := fun f k => h (sh x f) fun t m => by rw [sh_comm, k t m]
    have fix {f} (k : ∀ t ∈ s, sh t f = f) (t) (m : t ∈ s) : sh t (S f) = S f := by rw [← c t (.inr (.inl m)), k t m]
    refine ⟨st _, st _, fun μ h f k => h f fun t m => k t (.inr m), fun μ f k => by rw [ev_T, k _ (.inl rfl), sub_self, map_zero],
      fun μ h f k => by rw [← d f, ← ev_T]; exact h _ (fix k), dual S fun y h => ⟨y, h, c y (.inl h)⟩,
      continuous_tameInvariantMeasures_iff.2 fun f => continuous_tameInvariantMeasures_iff.1 continuous_id (S f), fun μ h f k => ?_⟩
    rw [map_sub, LinearMap.sub_apply, ev_T, ev_dual, ← map_sub]
    refine h _ (Set.forall_mem_insert.2 ⟨?_, fun u m => ?_⟩)
    · rw [map_sub, sub_eq_sub_iff_sub_eq_sub, d]
    · rw [map_sub, k u m, fix (fun v m => by rw [map_sub, sh_comm, k v m]) u m]

theorem finite_out (f : Fn p Q) {L : AddSubgroup Q} (o : IsOpen (L : Set Q)) : (Function.support fun q : Q ⧸ L => f q.out).Finite :=
  have := QuotientAddGroup.discreteTopology o
  (f.hasCompactSupport.image (QuotientAddGroup.continuous_mk (N := L))).finite_of_discrete.subset fun q h => ⟨q.out, subset_tsupport _ h, q.out_eq⟩

namespace Chart
variable (C : Chart e)

theorem support (f : Fn p Q) {F : Q → ℤ_[p]} (h : ∀ x, (∀ a, f (x - C.ι a) = 0) → F x = 0) : HasCompactSupport F :=
  .intro (IsCompact.add f.hasCompactSupport (isCompact_range C.ι.continuous)) fun x n =>
    h x fun a => image_eq_zero_of_notMem_tsupport fun m => n ⟨_, m, _, ⟨a, rfl⟩, sub_add_cancel ..⟩

theorem reg : (transl e).Reg (kill e (.range C.t)) C.t ⊥ := by
  rw [← Set.empty_union (.range C.t), ← show kill e ∅ = ⊥ from bot_unique fun μ h => ev_ext fun f => h f (by simp)]
  refine reg_kill _ _ fun i => ?_
  obtain ⟨σ, hσ⟩ := exists_sum p
  have cn : Continuous (C.n · i) := (continuous_apply i).comp C.n.2
  obtain ⟨l, hl⟩ : ∃ l : Fn p Q →ₗ[ℤ_[p]] C(Q, C(ℤ_[p], ℤ_[p])), ∀ f x a, l f x a = f (x - C.ι ((C.n x i - a) • Pi.single i 1)) :=
    have c : Continuous fun z : Q × ℤ_[p] => z.1 - C.ι ((C.n z.1 i - z.2) • Pi.single i 1) :=
      continuous_fst.sub (C.ι.continuous.comp ((cn.fst'.sub continuous_snd).smul continuous_const))
    ⟨⟨⟨fun f => .curry (f.1.comp ⟨_, c⟩), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fn p Q →ₗ[ℤ_[p]] Fn p Q, ∀ f x, S f x = σ (l f x) (C.n x i) := by
    have H (f) : ∃ F : Fn p Q, ∀ x, F x = σ (l f x) (C.n x i) :=
      have s : HasCompactSupport fun x => σ (l f x) (C.n x i) := C.support f fun x h => by
        rw [show l f x = 0 from ContinuousMap.ext fun a => (hl ..).trans (h _), σ.map_zero]; rfl
      ⟨⟨⟨_, (σ.continuous.comp (l f).continuous).eval cn⟩, s⟩, fun _ => rfl⟩
    choose S h using H
    exact ⟨⟨⟨S, fun _ _ => by ext; simp [h]⟩, fun _ _ => by ext; simp [h]⟩, h⟩
  refine ⟨S, fun f => ?_, fun y h f => ?_⟩ <;> ext x
  · have n : C.n (C.t i + x) i = C.n x i + 1 := by simp [t, C.n_ι]
    have : l f (C.t i + x) = l f x := by
      ext; rw [hl, hl, n, add_sub_right_comm _ 1, add_smul, one_smul, map_add, t]; congr 1; abel
    simp [hS, this, n, hσ, hl]
  · have n : C.n (y + x) i = C.n x i := by
      obtain h | ⟨⟨⟩⟩ | ⟨j, ne, rfl⟩ := h
      · rw [C.n_ker y h]
      · simp [t, C.n_ι, ne.symm]
    have : l f (y + x) = l (sh y f) x := by ext; simp [hl, n, add_sub_assoc]
    simp [hS, this, n]

structure Sub (L : AddSubgroup Q) : Prop where
  isOpen : IsOpen (L : Set Q)
  le : L ≤ C.L
  mem : ∀ a, C.ι a ∈ L

theorem exists_sub {f : Fn p Q} (h : ∀ t ∈ Set.range C.t, sh t f = f) (m) :
    ∃ L, C.Sub L ∧ ∀ x y, x - y ∈ L → toZModPow m (f x) = toZModPow m (f y) := by
  let M : AddSubgroup Q :=
    { carrier := {y | ∀ z, toZModPow m (f (y + z)) = toZModPow m (f z)}
      zero_mem' := by simp
      add_mem' a b z := by rw [add_assoc, a, b]
      neg_mem' a z := by rw [← a, add_neg_cancel_left] }
  have o : IsOpen (M : Set Q) := M.isOpen_of_mem_nhds <| (eventually_pull .addLeft continuous_add (continuous_fst.neg.add continuous_snd) f 0 m).mono
    fun y h z => by simpa using h z
  exact ⟨M ⊓ C.L, ⟨o.inter C.test.2, inf_le_right, fun a => ⟨C.ι_mem (M.isClosed_of_isOpen o) (fun i z => by rw [← sh_apply, h _ ⟨i, rfl⟩]) a, C.mem a⟩⟩,
    fun x y k => by simpa using k.1 y⟩

theorem mem_kill {μ : TameInvariantMeasures e} (H : ∀ L : AddSubgroup Q, IsTest .univ (L : Set Q) → (∀ i, C.t i ∈ L) → ∀ x, ev μ (ind ((x + ·) '' L)) = 0) :
    μ ∈ kill e (.range C.t) := fun f h => ext_of_toZModPow.1 fun m => by
  obtain ⟨L, s, k⟩ := C.exists_sub h m
  have t : IsTest .univ (L : Set Q) := ⟨C.test.1.of_isClosed_subset (L.isClosed_of_isOpen s.1) s.2, s.1, by simp⟩
  rw [red_congr (f' := ∑ q ∈ (finite_out f s.1).toFinset, f q.out • ind ((q.out + ·) '' L))]
  · simp only [map_sum (ev μ), map_smul, H L t fun _ => s.3 _, smul_zero, Finset.sum_const_zero]
  intro z
  rw [k z (z : Q ⧸ L).out (QuotientAddGroup.eq_iff_sub_mem.1 (by simp))]
  congr 1
  simp only [ind_add t]
  simp [ind_apply t, ← QuotientAddGroup.eq]

theorem sh_ind : ∀ t ∈ Set.range C.t, sh t (ind C.L : Fn p Q) = ind C.L := by
  rintro _ ⟨i, rfl⟩; ext; simp [ind_apply C.test, t, add_mem_cancel_left (C.mem _)]

theorem exists_haar : ∃ μ : TameInvariantMeasures e, (∀ x, (transl e).τ x μ - μ ∈ kill e (.range C.t)) ∧ ev μ (ind C.L) = 1 := by
  have : Nonempty {L // C.Sub L} := ⟨C.L, C.test.2, le_rfl, C.mem⟩
  have : IsCodirectedOrder {L // C.Sub L} :=
    ⟨fun a b => ⟨⟨a.1 ⊓ b.1, a.2.1.inter b.2.1, inf_le_left.trans a.2.2, fun x => ⟨a.2.3 x, b.2.3 x⟩⟩, fun _ h => h.1, fun _ h => h.2⟩⟩
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (atBot : Filter {L // C.Sub L})
  have H (f : Fn p Q) : ∃ a, Tendsto (fun L : {L // C.Sub L} => (∑ᶠ q : Q ⧸ L.1, f q.out) * Ring.inverse (L.1.relIndex C.L : ℤ_[p])) 𝒰 (𝓝 a) :=
    ⟨_, (𝒰.map _).le_nhds_lim⟩
  choose I hI using H
  have lin : IsLinearMap ℤ_[p] I :=
    ⟨fun f f' => tendsto_nhds_unique (hI _) (((hI f).add (hI f')).congr fun L => by
      rw [← add_mul, ← finsum_add_distrib (finite_out f L.2.1) (finite_out f' L.2.1)]; rfl),
    fun r f => tendsto_nhds_unique (hI _) (((hI f).const_mul r).congr fun L => by rw [← mul_assoc, mul_finsum]; rfl)⟩
  have inv (x) {f : Fn p Q} (h : ∀ t ∈ Set.range C.t, sh t f = f) : I (sh x f) = I f := ext_of_toZModPow.1 fun m => by
    obtain ⟨M, s, k⟩ := C.exists_sub h m
    obtain ⟨L, a, b, l⟩ := ((tendsto_red.1 (hI f) m).and ((tendsto_red.1 (hI (sh x f)) m).and (le (eventually_le_atBot ⟨M, s⟩)))).exists
    rw [← a, ← b, map_mul, map_mul, map_finsum _ (finite_out f L.2.1), map_finsum _ (finite_out _ L.2.1)]
    congr 1
    exact finsum_eq_of_bijective _ (Equiv.addLeft (x : Q ⧸ L.1)).bijective fun q =>
      k (x + q.out) _ (l ((QuotientAddGroup.eq_iff_sub_mem (N := L.1)).1 (by simp)))
  obtain ⟨R, hR⟩ : ∃ R : Fn p Q →ₗ[ℤ_[p]] Fn p Q, ∀ f x, R f x = f (x - C.ι (C.n x)) :=
    ⟨⟨⟨fun f => ⟨⟨fun x => f (x - C.ι (C.n x)), by fun_prop⟩, C.support f fun _ h => h _⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have fix {f : Fn p Q} (h : ∀ t ∈ Set.range C.t, sh t f = f) : R f = f := DFunLike.ext _ _ fun x => ext_of_toZModPow.1 fun m => by
    obtain ⟨M, s, k⟩ := C.exists_sub h m
    rw [hR]; exact k _ _ (by simp [s.3])
  refine ⟨⟨fun f => I (R f), (lin.mk' ∘ₗ R).isLinear, fun y h f => ?_⟩, fun x f h => ?_, ?_⟩
  · refine (congrArg I ?_).trans (inv y (Set.forall_mem_range.2 fun i => ?_)) <;> ext x
    · simp [hR, C.n_ker y h, add_sub_assoc]
    · rw [sh_apply, hR, hR, t, C.n_ι, map_add]; congr 1; abel
  · change I (R (sh x f)) - I (R f) = 0
    rw [fix h, fix fun t m => by rw [sh_comm, h t m], inv x h, sub_self]
  · change I (R _) = 1
    rw [fix C.sh_ind]
    refine tendsto_nhds_unique (hI _) (tendsto_const_nhds.congr fun L => ?_)
    have u : IsUnit (L.1.relIndex C.L : ℤ_[p]) :=
      isUnit_iff.2 (norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 (C.index _ L.2.1 L.2.3)))
    have fin := finite_out (ind C.L : Fn p Q) L.2.1
    have : (Function.support fun q : Q ⧸ L.1 => (ind C.L : Fn p Q) q.out) = C.L.map (QuotientAddGroup.mk' L.1) := Set.ext fun q => by
      have := SetLike.ext_iff.1 (AddSubgroup.comap_map_eq_self ((QuotientAddGroup.ker_mk' L.1).trans_le L.2.2)).symm q.out
      rw [AddSubgroup.mem_comap] at this
      simpa [ind_apply C.test] using this
    rw [← Ring.mul_inverse_cancel _ u, finsum_eq_sum _ fin, Finset.sum_eq_card_nsmul (b := 1) (by simp [ind_apply C.test]), nsmul_one]
    congr 2
    rw [← Set.ncard_eq_toFinset_card _ fin, this]
    exact (congrArg (AddSubgroup.relIndex · C.L) (QuotientAddGroup.ker_mk' L.1)).symm.trans (AddSubgroup.relIndex_ker ..)

end Chart
end ArtinAllFields.Cx.AffTr
