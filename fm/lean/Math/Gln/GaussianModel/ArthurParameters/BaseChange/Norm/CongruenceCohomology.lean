import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.Lang
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Norms
open NumberField Matrix Chevalley Module Filter Topology IsUltrametricDist
open GaussianFoundations.Ideles (Place mem_integers norm_nat_le)
variable {ι n F : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [Field F] [NumberField F] {w : Place F} {l p M : ℕ}

section
variable {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A] [NormedRing B] [IsUltrametricDist B]

theorem tendsto_pow_pow {x : B} (hp : ‖(p : B)‖ < 1) (hx : ‖x - 1‖ < 1) : Tendsto (x ^ p ^ ·) atTop (𝓝 1) := by
  have pow (k : ℕ) : ‖x ^ k - 1‖ ≤ ‖x - 1‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show x ^ (k + 1) - 1 = (x ^ k - 1) * (x - 1) + ((x ^ k - 1) + (x - 1)) by rw [pow_succ]; noncomm_ring]
      grw [norm_add_le_max, norm_add_le_max, norm_mul_le, ih, max_self, mul_le_of_le_one_left (norm_nonneg _) hx.le, max_self]
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun j => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (max_lt hx hp)))
  induction j with
  | zero => simpa using hx.le
  | succ j ih =>
    rw [pow_succ, pow_mul, ← geom_sum_mul, pow_succ']
    refine norm_mul_le_of_le ?_ ih
    simpa using (norm_add_le_max (∑ i ∈ .range p, ((x ^ p ^ j) ^ i - 1)) p).trans
      (max_le_max_right _ (norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (x - 1)) fun i _ => pow_mul x .. ▸ pow _))

theorem exists_root {H : Subgroup A} (c : IsCompact (H : Set A)) {g} (m : g ∈ H) (lim : Tendsto (g ^ p ^ ·) atTop (𝓝 1)) (pos : 0 < l) (co : p.Coprime l) :
    ∃ r ∈ H, r ^ l = g := by
  have := (lim.comp (tendsto_id.const_mul_atTop' (Nat.totient_pos.2 pos))).const_div' g
  rw [div_one] at this
  refine (c.image (continuous_pow l)).isClosed.mem_of_tendsto this (.of_forall fun j => ?_)
  obtain ⟨k, e⟩ := ((Nat.ModEq.pow_totient co).pow j).dvd
  refine ⟨g ^ k, zpow_mem m k, ?_⟩
  dsimp only [Function.comp, id]
  rw [← zpow_natCast, ← _root_.zpow_mul', ← e, _root_.zpow_sub, zpow_natCast, zpow_natCast, one_pow, pow_one, pow_mul, div_eq_mul_inv]

theorem exists_fixed [CompactSpace A] [TotallyDisconnectedSpace A] (prime : l.Prime) (root : ∀ g : A, ∃ r, r ^ l = g) {θ : A →* A} (cont : Continuous θ)
    (order : ∀ g, θ^[l] g = g) {c} (e : twistedNorm θ c l = 1) : ∃ x, c * θ x = x := by
  classical
  by_contra! no
  obtain ⟨U, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isCompact_range (f := fun x => (c * θ x)⁻¹ * x) (by fun_prop)).isClosed.isOpen_compl fun ⟨x, e⟩ => no x (inv_mul_eq_one.1 e)
  obtain ⟨V, mem⟩ : ∃ V : Subgroup A, ∀ x, x ∈ V ↔ ∀ k, θ^[k] x ∈ U.1.1 :=
    ⟨⨅ k, U.1.1.comap (.mk' θ^[k] (iterate_map_mul θ k)), fun _ => Subgroup.mem_iInf⟩
  have : V.Normal := ⟨fun x m g => (mem _).2 fun k => by simpa using U.2.conj_mem _ ((mem x).1 m k) (θ^[k] g)⟩
  have := V.quotient_finite_of_isOpen (V.isOpen_of_mem_nhds (g := 1) ((eventually_all.2 fun k : Fin l =>
    ((cont.iterate k).tendsto' 1 1 (by simp)).eventually_mem U.1.mem_nhds_one).mono fun x h => (mem x).2 fun k =>
      Function.IsPeriodicPt.iterate_mod_apply (order x) k ▸ h ⟨_, k.mod_lt prime.pos⟩))
  have := Fintype.ofFinite (A ⧸ V)
  have := Fact.mk prime
  let Φ : Function.End (A ⧸ V) := fun x => c * QuotientGroup.map V V θ (fun x m => (mem _).2 fun k => (mem x).1 m (k + 1)) x
  have semi : Function.Semiconj QuotientGroup.mk (c * θ ·) Φ := fun _ => rfl
  have count := Equiv.Perm.card_fixedPoints_modEq (f := Φ) (p := l) (n := 1) (funext <| QuotientGroup.forall_mk.2 fun x => by
    rw [pow_one]; exact (semi.iterate_right l x).symm.trans (by rw [iterate_twisted, e, order, one_mul]; rfl))
  have : IsEmpty (Function.fixedPoints Φ) := Subtype.isEmpty_of_false (QuotientGroup.forall_mk.2 fun x h =>
    sub ((mem _).1 (QuotientGroup.eq.1 ((semi x).trans h)) 0) ⟨x, rfl⟩)
  obtain ⟨g, o⟩ := exists_prime_orderOf_dvd_card (G := A ⧸ V) l (Nat.modEq_zero_iff_dvd.1 (by simpa only [Fintype.card_eq_zero] using count))
  refine prime.ne_one (o.symm.trans (orderOf_eq_one_iff.2 (Finite.injective_iff_surjective (f := (· ^ l)).2 ?_ (by simp [← o]))))
  exact QuotientGroup.forall_mk.2 fun x => let ⟨r, e⟩ := root x; ⟨r, congrArg _ e⟩

end

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion F w
local notation "O" => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F w

def ball (N : K) : Gauge ι K where
  toFun _ := { carrier := {x | ‖x‖ ≤ min ‖N‖ 1}, zero_mem' := by simp, neg_mem' := by simp, add_mem' p q := (norm_add_le_max ..).trans (max_le p q) }
  mul p q := (norm_mul_le_of_le p (le_trans q (min_le_right ..))).trans_eq (mul_one _)

def cong (N : K) : Subgroup (G.points K) := (G.group (ball N)).subgroupOf _

variable {G} {N : w.adicCompletion F}

theorem mem_cong (h : ‖N‖ ≤ 1) {g} : g ∈ cong G N ↔ ∀ a b, ‖g.1 a b - (1 : Matrix n n K) a b‖ ≤ ‖N‖ :=
  (and_iff_right (G.points_le_scheme g.2)).trans (by rw [← min_eq_left h]; rfl)

theorem norm_one_apply (a b : n) : ‖(1 : Matrix n n K) a b‖ ≤ 1 := by rw [one_apply]; split_ifs <;> simp

theorem mem_cong_unit (h : ‖N‖ = 1) {g} : g ∈ cong G N ↔ ∀ a b, ‖g.1 a b‖ ≤ 1 := by
  simp only [mem_cong h.le, h, ← mem_integers, sub_eq_add_neg, add_mem_cancel_right (neg_mem (mem_integers.2 (norm_one_apply ..)))]

theorem cong_mono {N' : K} (le : ‖N‖ ≤ ‖N'‖) : cong G N ≤ cong G N' := fun _ m => ⟨m.1, fun a b => le_trans (m.2 a b) (min_le_min_right _ le)⟩

theorem norm_le_of_cong {g} (m : g ∈ cong G N) : ∀ a b, ‖g.1 a b‖ ≤ 1 :=
  (mem_cong_unit (N := (1 : K)) norm_one).1 ((mem_cong norm_one.le).2 fun a b => le_trans (m.2 a b) (by simp))

theorem isCompact_cong (h : ‖N‖ ≤ 1) : IsCompact (cong G N : Set (G.points K)) := by
  refine (G.isCompact_integral w).of_isClosed_subset ?_ fun g m => (G.mem_integral_iff w).2 fun a b => mem_integers.2 (norm_le_of_cong m a b)
  change IsClosed {g | g ∈ cong G N}
  simp only [mem_cong h, Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le ((continuous_entry a b).sub continuous_const).norm continuous_const

structure IsTame (θ : K →+* K) (l M : ℕ) : Prop where
  prime : l.Prime
  norm (x) : ‖θ x‖ = ‖x‖
  order (x) : θ^[l] x = x
  unit : ‖(l : K)‖ = 1
  moves : ∃ x, ‖x‖ ≤ 1 ∧ ‖(M : K)‖ ≤ ‖θ x - x‖

namespace IsTame
variable {θ : w.adicCompletion F →+* w.adicCompletion F} (h : IsTame θ l M)
include h

theorem continuous : Continuous θ := (AddMonoidHomClass.isometry_of_norm θ h.norm).continuous

def int : O →+* O := θ.restrict _ _ fun x => by simp [mem_integers, h.norm]

theorem int_order (x) : h.int^[l] x = x := Subtype.ext ((Function.Semiconj.iterate_right (f := Subtype.val) (ga := h.int) (fun _ => rfl) l x).trans (h.order _))

theorem exists_char : ∃ p : ℕ, ‖(p : K)‖ < 1 ∧ p.Coprime l := by
  obtain ⟨p, prime, m⟩ := Arithmetic.exists_below w
  have : ‖(p : K)‖ < 1 := by simpa using (GaussianFoundations.Ideles.norm_int_lt_iff w p).2 m
  exact ⟨p, this, (Nat.coprime_primes prime h.prime).2 fun e => this.ne (e ▸ h.unit)⟩

theorem exists_residue (unit : ‖(M : K)‖ = 1) : ∃ (k : Type) (_ : Field k) (_ : Finite k) (r : O →+* k) (τ : k →+* k),
    Function.Surjective r ∧ (∀ x y, r x = r y ↔ ‖x.1 - y.1‖ < 1) ∧ Function.Semiconj r h.int τ ∧ orderOf τ = l := by
  have mem (x : O) : x ∈ IsLocalRing.maximalIdeal O ↔ ‖x.1‖ < 1 := (Valuation.mem_maximalIdeal_iff ..).trans Valued.toNormedField.norm_lt_one_iff.symm
  have eq (x y : O) : IsLocalRing.residue O x = IsLocalRing.residue O y ↔ ‖x.1 - y.1‖ < 1 := Ideal.Quotient.eq.trans (mem _)
  obtain ⟨τ, semi⟩ : ∃ τ : _ →+* _, Function.Semiconj (IsLocalRing.residue O) h.int τ :=
    ⟨Ideal.quotientMap _ h.int fun x m => (mem _).2 ((h.norm x).trans_lt ((mem x).1 m)), fun _ => rfl⟩
  have := Fact.mk h.prime
  refine ⟨IsLocalRing.ResidueField O, inferInstance, AddSubgroup.quotient_finite_of_isOpen (IsLocalRing.maximalIdeal O).toAddSubgroup ?_, _, τ,
    IsLocalRing.residue_surjective, eq, semi, orderOf_eq_prime (RingHom.ext (IsLocalRing.residue_surjective.forall.2 fun x => ?_)) fun e => ?_⟩
  · convert isOpen_lt (continuous_subtype_val (p := (· ∈ O))).norm (continuous_const (y := (1 : ℝ))); exact Set.ext mem
  · exact (semi.iterate_right l x).symm.trans (congrArg _ (h.int_order x))
  · obtain ⟨x, le, big⟩ := h.moves
    exact (unit.ge.trans big).not_gt ((eq (h.int ⟨x, mem_integers.2 le⟩) ⟨x, mem_integers.2 le⟩).1 (by rw [semi, e]; rfl))

theorem exists_fixed_small (lt : ‖N‖ < 1) {c} (m : c ∈ cong G N) (e : twistedNorm (G.mapPoints θ) c l = 1) : ∃ x ∈ cong G N, c * G.mapPoints θ x = x := by
  have := isCompact_iff_compactSpace.1 (isCompact_cong (G := G) lt.le)
  have : TotallyDisconnectedSpace (Matrix n n K) := inferInstanceAs (TotallyDisconnectedSpace (n → n → K))
  have : TotallyDisconnectedSpace (G.points K) := ⟨G.isClosedEmbedding_points.isEmbedding.isTotallyDisconnected (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let Θ : cong G N →* cong G N := ((G.mapPoints θ).comp (Subgroup.subtype _)).codRestrict _ fun g => (mem_cong lt.le).2 fun a b => by
    simpa [one_apply] using (h.norm _).trans_le ((mem_cong lt.le).1 g.2 a b)
  have semi : Function.Semiconj (cong G N).subtype Θ (G.mapPoints θ) := fun _ => rfl
  refine (exists_fixed h.prime (fun g => ?_) (θ := Θ) (((continuous_mapPoints h.continuous).comp continuous_subtype_val).subtype_mk _)
    (fun g => Subtype.ext ((semi.iterate_right l g).trans (iterate_mapPoints_eq G h.order _))) (c := ⟨c, m⟩)
    (Subtype.ext ((map_twistedNorm _ semi _ _).trans e))).elim fun x e => ⟨x, x.2, congr($(e).1)⟩
  obtain ⟨p, small, co⟩ := h.exists_char
  refine (exists_root (isCompact_cong lt.le) g.2 (G.isClosedEmbedding_points.tendsto_nhds_iff.2 ?_) h.prime.pos co).elim fun r e => ⟨⟨r, e.1⟩, Subtype.ext e.2⟩
  let a : NormedAddCommGroup (Matrix n n K) := Matrix.normedAddCommGroup
  let : NormedRing (Matrix n n K) := { a, Matrix.instRing with norm_mul_le := fun X Y => (Matrix.norm_le_iff (by positivity)).2 fun _ _ =>
    (norm_sum_le_of_forall_le_of_nonneg (by positivity) fun _ _ => norm_mul_le_of_le X.norm_entry_le_entrywise_sup_norm Y.norm_entry_le_entrywise_sup_norm) }
  have : IsUltrametricDist (Matrix n n K) := inferInstanceAs (IsUltrametricDist (n → n → K))
  exact tendsto_pow_pow (x := g.1.1.1) ((Matrix.norm_lt_iff one_pos).2 fun a b => by by_cases h : a = b <;> simp [Matrix.natCast_apply, h, small])
    ((Matrix.norm_lt_iff one_pos).2 fun a b => ((mem_cong lt.le).1 g.2 a b).trans_lt lt)

theorem exists_fixed {c} (m : c ∈ cong G (M : K)) (e : twistedNorm (G.mapPoints θ) c l = 1) : ∃ x ∈ cong G (M : K), c * G.mapPoints θ x = x := by
  obtain lt | unit := (norm_nat_le w M).lt_or_eq
  · exact h.exists_fixed_small lt m e
  obtain ⟨k, _, _, r, τ, onto, eq, semi, o⟩ := h.exists_residue unit
  let i := G.mapPoints (O).subtype
  obtain ⟨c, rfl⟩ : ∃ x, i x = c := exists_mapPoints Subtype.val_injective fun a b => ⟨⟨_, mem_integers.2 (norm_le_of_cong m a b)⟩, rfl⟩
  have up (g) : i (G.mapPoints h.int g) = G.mapPoints θ (i g) := ext_entries fun _ _ => rfl
  have res (g) : G.mapPoints r (G.mapPoints h.int g) = G.mapPoints τ (G.mapPoints r g) := ext_entries fun _ _ => semi _
  obtain ⟨x, fix⟩ := lang G (o ▸ h.prime) (c := G.mapPoints r c) <| by
    rw [o, ← map_twistedNorm _ res, (map_eq_one_iff i (mapPoints_injective Subtype.val_injective)).1 ((map_twistedNorm i up c l).trans e), map_one]
  obtain ⟨x, rfl⟩ : ∃ y, G.mapPoints r y = x :=
    let ⟨y, m, e⟩ := G.points_le (H := (G.points O).map (GeneralLinearGroup.map r))
      (fun _ => onto.forall.2 fun c => ⟨⟨_, G.x_mem _ c, G.map_x ..⟩, _, G.x_mem _ c, G.map_x ..⟩) x.2
    ⟨⟨y, m⟩, Subtype.ext e⟩
  have one : G.mapPoints r (x⁻¹ * c * G.mapPoints h.int x) = G.mapPoints r 1 := by simp [res, mul_assoc, fix]
  obtain ⟨N, ϖ⟩ : ∃ N : K, ‖N‖ = _ := ⟨_, GaussianFoundations.Ideles.norm_uniformiser w⟩
  have lt := GaussianFoundations.Ideles.norm_lt_one_iff.2 ϖ.le
  have small {g} (e : G.mapPoints r g = G.mapPoints r 1) : i g ∈ cong G N := (mem_cong lt.le).2 fun a b => by
    rw [ϖ, ← GaussianFoundations.Ideles.norm_lt_one_iff, ← Matrix.map_one (O).subtype rfl rfl]
    exact (eq (g.1 a b) ((1 : Matrix n n O) a b)).1 congr($(e).1 a b)
  obtain ⟨y, my, fix⟩ := h.exists_fixed_small lt (c := (i x)⁻¹ * i c * (G.mapPoints θ (i x)⁻¹)⁻¹) (by simpa only [map_mul, map_inv, inv_inv, up] using small one)
    (by rw [twistedNorm_conj, e, iterate_mapPoints_eq G h.order]; simp)
  refine ⟨i x * y, mul_mem ((mem_cong_unit unit).2 fun a b => mem_integers.1 (x.1 a b).2) (cong_mono (lt.le.trans unit.ge) my), ?_⟩
  rwa [map_inv, inv_inv, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, ← map_mul] at fix

end IsTame
end ArthurParameters.Change.Norms
