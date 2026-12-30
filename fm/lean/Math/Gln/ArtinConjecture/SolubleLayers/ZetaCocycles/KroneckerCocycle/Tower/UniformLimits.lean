import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Tower.Tubes
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GoodReduction
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  {U U' Z Z' : Set (n → Af k)} {F F' : (n → Af k) → ℂ_[p]} {R : Subring ℂ_[p]} {L : Submodule ℤ (n × X.Φ → ℂ)}

open TowerAvatar
theorem IsTube.exists_stable (h : X.IsTube U) {S : Smoothing k n} (hS : S.Good X) :
    X.IsTube {x | ∀ t ∈ S.trans, x + t ∈ U} := by
  classical
  obtain ⟨s, a, b⟩ := (compact_trans hS).elim_nhds_subcover _ fun t _ => uniform h t
  have key : X.IsTube (U ∩ ⋂ t ∈ s, (· + t) ⁻¹' U) := s.induction_on (by simpa) fun t s _ i => by
    rw [Finset.set_biInter_insert, inter_left_comm]; exact (h.translate t).inter i
  convert key using 1
  refine Subset.antisymm (fun x hx => ⟨add_zero x ▸ hx 0 ⟨fun _ _ _ => rfl, S.Λ.zero_mem⟩, mem_iInter₂.2 fun t h => hx t (a t h)⟩) fun x hx t ht => ?_
  obtain ⟨u, hu, e⟩ := mem_iUnion₂.1 (b ht)
  exact (e x).2 (mem_iInter₂.1 hx.2 u hu)

namespace TowerAvatar
variable {x : n → Af k} {G G' : (n × X.Φ → ℂ) → ℂ} {V V' : Set (n × X.Φ → ℂ)} {c : Chart X.ι L}
theorem lat (h : IsReg L V G) : IsLat L := h.choose_spec.1.lat
theorem Reg.subset (h : Reg X V G) (s : V' ⊆ V) : Reg X V' G := h.imp fun _ h => ⟨h.1, h.2.subset s⟩
theorem Reg.both : Reg X V G → Reg X V G' → Reg X V (G + G') ∧ Reg X V (G * G') := fun ⟨_, s, a⟩ ⟨_, t, b⟩ =>
  have l := (lat a).inf (s.trans t.symm)
  ⟨⟨_, tors_inf' s t, (a.mono l inf_le_left).add (b.mono l inf_le_right)⟩, _, tors_inf' s t, (a.mono l inf_le_left).mul (b.mono l inf_le_right)⟩
theorem Reg.const (hL : tors L = X.M n) (c : Chart X.ι L) (a : ℂ) : Reg X c.gen fun _ => a := ⟨L, hL, c.isAff.isReg_const a⟩

theorem exists_down {L'} (s : tors L = X.M n) (t : tors L' = X.M n) (l : IsLat L') (le : L' ≤ L) (c : Chart X.ι L) :
    ∃ d : Chart X.ι L', c.gen = d.gen ∧ X.tube c = X.tube d := ⟨c.down l le, rfl, by rw [tube, tube, c.tube_down l le (t.trans s.symm)]⟩

variable (X) in
abbrev ex (G : (n × X.Φ → ℂ) → ℂ) := X.extend fun y => X.ι (G (emb X.Φ y))

theorem Reg.ev (h : Reg X c.gen G) (hL : tors L = X.M n) (hx : x ∈ X.tube c) : ∀ᶠ y in fl X x, emb X.Φ y ∈ c.tube ∧ ex X G x = X.ι (G (emb X.Φ y)) := by
  obtain ⟨L', t, h⟩ := h
  have m := (ev_tube hL).1 hx
  obtain ⟨y, a, b⟩ := (m.and (cauchy t x)).exists
  have : ∀ᶠ z in fl X x, X.ι (G (emb X.Φ y)) = X.ι (G (emb X.Φ z)) := (m.and b).mono fun z e => by
    rw [← h.periodic e.2 (c.tube_subset_gen a) (by simpa using c.tube_subset_gen e.1)]; simp
  exact m.and (this.mono fun z => (tendsto_const_nhds.congr' this).limUnder_eq.trans)

variable (X) in
def Alg (U : Set (n → Af k)) (F : (n → Af k) → ℂ_[p]) : Prop :=
  ∃ L, tors L = X.M n ∧ ∃ (c : Chart X.ι L) (G : _), IsReg L c.gen G ∧ U ⊆ X.tube c ∧ ∀ x ∈ U, F x = ex X G x

theorem Reg.alg (h : Reg X c.gen G) (hL : tors L = X.M n) (s : U ⊆ X.tube c) (e : ∀ x ∈ U, ∀ᶠ y in fl X x, F x = X.ι (G (emb X.Φ y))) : Alg X U F := by
  obtain ⟨L', t, h⟩ := h
  have l := c.pol.lat.inf (hL.trans t.symm)
  obtain ⟨d, a, b⟩ := exists_down hL (tors_inf' hL t) l inf_le_left c
  exact ⟨_, tors_inf' hL t, d, G, a ▸ h.mono l inf_le_right, b ▸ s, fun x hx => (tendsto_const_nhds.congr' (e x hx)).limUnder_eq.symm⟩
theorem Reg.alg_ex (h : Reg X c.gen G) (hL : tors L = X.M n) (s : U ⊆ X.tube c) : Alg X U (ex X G) :=
  h.alg hL s fun _ hx => (h.ev hL (s hx)).mono fun _ => (·.2)

theorem limit_iff : X.IsLimit U F ↔ ∀ ε > 0, ∃ f, Alg X U f ∧ ∀ x ∈ U, ‖F x - f x‖ ≤ ε := forall₂_congr fun _ _ =>
  ⟨fun ⟨L, t, c, G, r, s, e⟩ => ⟨_, ⟨L, t, c, G, r, s, fun _ _ => rfl⟩, e⟩,
    fun ⟨f, ⟨L, t, c, G, r, s, q⟩, e⟩ => ⟨L, t, c, G, r, s, fun x h => by simpa only [q x h] using e x h⟩⟩

theorem Alg.const (h : X.IsTube U) (a : ℂ) : Alg X U fun _ => X.ι a := let ⟨_, t, c, e⟩ := h; (Reg.const t c a).alg t e.le (by simp)
theorem Alg.limit (h : Alg X U F) : X.IsLimit U F := limit_iff.2 fun _ e => ⟨F, h, by simp [e.le]⟩
theorem limit_mono (h : X.IsLimit U F) (s : Z ⊆ U) (e : EqOn F F' Z) : X.IsLimit Z F' := fun ε hε =>
  let ⟨L, t, c, G, r, u, b⟩ := h ε hε; ⟨L, t, c, G, r, s.trans u, fun x hx => e hx ▸ b x (s hx)⟩

theorem Alg.both : Alg X U F → Alg X U F' → Alg X U (F + F') ∧ Alg X U (F * F') := by
  rintro ⟨L, t, c, G, r, s, e⟩ ⟨L', t', c', G', r', s', e'⟩
  obtain ⟨d, a, b⟩ := exists_inter t t' c c'
  refine ((Reg.subset ⟨L, t, r⟩ (b.le.trans inter_subset_left)).both (Reg.subset ⟨L', t', r'⟩ (b.le.trans inter_subset_right))).imp ?_ ?_ <;>
    exact fun h => h.alg (tors_inf' t t') (a ▸ subset_inter s s') fun x hx =>
      ((Reg.ev ⟨L, t, r⟩ t (s hx)).and (Reg.ev ⟨L', t', r'⟩ t' (s' hx))).mono fun y h => by simp [e x hx, e' x hx, h.1.2, h.2.2]

theorem Mor.alg {f : (n' → k) → n → k} {g} (m : Mor X f g) (h : Alg X U F) {Z F'} (hZ : ∀ x ∈ Z, g x ∈ U ∧ F' x = F (g x)) : Alg X Z F' := by
  obtain ⟨L, t, c, G, r, s, e⟩ := h
  obtain ⟨L', t', c', a, b⟩ := m.chart L t c
  obtain ⟨G', r', b⟩ := b G ⟨L, t, r⟩
  have ev (x hx) := (m.tendsto x).eventually (Reg.ev ⟨L, t, r⟩ t (s (hZ x hx).1))
  exact r'.alg t' (fun x hx => (ev_tube t').2 ((ev x hx).mono fun y h => (a y).2 h.1)) fun x hx => (ev x hx).mono fun y h => by
    rw [(hZ x hx).2, e _ (hZ x hx).1, b, h.2]

theorem exists_etale (x : n → Af k) : ∃ y ∈ zeroAt X.conn, ∀ U, X.IsTube U → (x ∈ U ↔ y ∈ U) := by
  classical
  let t (i) := idem X.conn * x i
  have e (i w) : t i w = (if w ∈ X.conn then 1 else 0) * x i w := rfl
  have z : t ∈ zeroAt X.connᶜ := fun i w h => by rw [e, if_neg h, zero_mul]
  exact ⟨x + -t, fun i w h => show x i w + -t i w = 0 by simp [e, h], fun U h => ⟨(h.add_mem · (neg_zeroAt z)), fun a => by simpa using h.add_mem a z⟩⟩

theorem subset_of_etale (h : X.IsTube U) (h' : X.IsTube U') (s : U ∩ zeroAt X.conn ⊆ U') : U ⊆ U' := fun x hx =>
  let ⟨_, a, b⟩ := exists_etale (X := X) x; (b _ h').2 (s ⟨(b _ h).1 hx, a⟩)

theorem inter_nonempty : X.IsTube U → X.IsTube U' → U.Nonempty → U'.Nonempty → (U ∩ U').Nonempty := by
  rintro ⟨L, t, c, rfl⟩ ⟨L', t', c', rfl⟩ ⟨x, a⟩ ⟨y, b⟩
  obtain ⟨z, h⟩ := X.tube_inter t t' c c' ⟨_, (mem_tube_iff_frequently.1 a).exists.choose_spec⟩ ⟨_, (mem_tube_iff_frequently.1 b).exists.choose_spec⟩
  obtain ⟨z, rfl⟩ := t.le h.1.1
  exact ⟨_, (co_mem_tube t c z).2 h.1, (co_mem_tube t' c' z).2 h.2⟩

theorem exists_max (t : tors L = X.M n) (r : IsReg L c.gen G) (h : X.IsTube U) (hn : U.Nonempty) (s : U ⊆ X.tube c) :
    ∃ y ∈ U ∩ zeroAt X.conn, ∀ x ∈ X.tube c, ‖ex X G x‖ ≤ ‖ex X G y‖ := by
  obtain ⟨H, θ, o, hθ, e⟩ : ∃ H θ, IsPol L H ∧ θ ∈ theta L H ∧ ∀ z ∈ c.tube, ‖X.ι (G z)‖ = ‖X.ι (normalisedValue H θ z)‖ := by
    obtain ⟨m, θ, a, b⟩ := (c.pol.isReg_iff c.int.mem).1 r
    refine ⟨_, _, succ_nsmul c.H m ▸ c.pol.nsmul m.succ_ne_zero, mul_mem_theta a c.int.mem, fun z hz => ?_⟩
    rw [b z (c.tube_subset_gen hz), ← Pi.pow_apply, ← normalizedValue_div (H := m • c.H), normalisedValue_pow, normalisedValue_mul]; simp [hz.2]
  obtain ⟨z, ⟨i, hi⟩, mx⟩ := X.exists_max t o hθ
  obtain ⟨z, rfl⟩ := t.le ⟨_, pow_ne_zero i two_ne_zero, hi⟩
  suffices ∃ y ∈ U ∩ zeroAt X.conn, ‖X.ι (normalisedValue H θ (emb X.Φ z))‖ ≤ ‖ex X G y‖ from this.imp fun y h => ⟨h.1, fun x hx => by
    obtain ⟨u, a, b⟩ := (Reg.ev ⟨L, t, r⟩ t hx).exists
    rw [b, e _ a]; exact (mx _ ⟨u, rfl⟩).trans h.2⟩
  by_cases z0 : normalisedValue H θ (emb X.Φ z) = 0
  · obtain ⟨y, a, b⟩ := exists_etale (X := X) hn.some
    exact ⟨y, ⟨(b _ h).1 hn.some_mem, a⟩, by simp [z0]⟩
  let d : Chart X.ι L := ⟨H, (normalisedValue H θ (emb X.Φ z))⁻¹ • θ, o, Submodule.smul_mem _ _ hθ, fun x hx => by
    simpa [normalisedValue_smul] using inv_mul_le_one_of_le₀ (mx x (t.le hx)) (norm_nonneg _)⟩
  obtain ⟨x, hx⟩ := inter_nonempty h ⟨L, t, d, rfl⟩ hn ⟨_, (co_mem_tube t d z).2 ⟨t.ge ⟨z, rfl⟩, by simp [d, normalisedValue_smul, z0]⟩⟩
  obtain ⟨y, a, b⟩ := exists_etale (X := X) x
  rw [b _ (h.inter ⟨L, t, d, rfl⟩)] at hx
  obtain ⟨u, ⟨m, b⟩, q⟩ := ((Reg.ev ⟨L, t, r⟩ t (s hx.1)).and ((ev_tube t).1 hx.2)).exists
  exact ⟨y, ⟨hx.1, a⟩, le_of_eq (by rw [b, e _ m]; simpa [d, normalisedValue_smul, inv_mul_eq_one₀, z0] using q.2)⟩

theorem add_le {a b : ℂ_[p]} {ε} (h : ‖a‖ ≤ ε) (h' : ‖b‖ ≤ ε) (c) (e : c = a + b := by ring) : ‖c‖ ≤ ε :=
  e ▸ (IsUltrametricDist.norm_add_le_max a b).trans (max_le h h')
theorem rev {a b : ℂ_[p]} {ε} (h : ‖a - b‖ ≤ ε) : ‖b - a‖ ≤ ε := by rwa [norm_sub_rev]

theorem converges {α : Type} {l : Filter α} [l.NeBot] {f : α → ℂ_[p]} (h : ∀ ε > 0, ∃ a, ∀ᶠ i in l, ‖f i - a‖ ≤ ε) : Tendsto f l (𝓝 (limUnder l f)) :=
  Cauchy.le_nhds_lim (Metric.uniformity_basis_dist_le.cauchy_iff.2 ⟨inferInstance, fun ε e => (h ε e).elim fun a h =>
    ⟨{z | ‖z - a‖ ≤ ε}, h, fun x a y b => (dist_eq_norm x y).trans_le (add_le a (rev b) _)⟩⟩)

theorem mulVec_zeroAt {S} (h : x ∈ zeroAt S) (A : Matrix n' n (Af k)) : A *ᵥ x ∈ zeroAt S := fun i w hw =>
  Finset.sum_induction _ (fun a : Af k => a w = 0) (fun a b c d => show a w + b w = 0 by simp [c, d]) rfl fun j _ => mul_eq_zero_of_right (A i j w) (h j w hw)

theorem approx (t : tors L = X.M n) {d : Chart X.ι L} (r : IsReg L d.gen G) (s : X.tube c ⊆ X.tube d) {B ε : ℝ} (hB : ∀ x ∈ X.tube c, ‖ex X G x‖ ≤ B)
    (hε : 0 < ε) : ∃ G', IsReg L c.gen G' ∧ ∀ x ∈ X.tube c, ‖ex X G x - ex X G' x‖ ≤ ε := by
  have s' : c.tube ⊆ d.tube := fun z h => by obtain ⟨z, rfl⟩ := t.le h.1; rw [← co_mem_tube t] at h ⊢; exact s h
  have hp : ‖X.ι p‖ < 1 := by rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  let C (b : Bool) : Chart X.ι L := cond b d ⟨_, _, c.pol, c.int.smul hp.le⟩
  obtain ⟨m, g, hg, e⟩ : ∃ (m : ℕ) (g : Bool → _), (∀ i, IsInt X.ι L (m • c.H - (C i).H) (g i)) ∧ c.θ ^ m = ∑ i, g i * (C i).θ := by
    obtain ⟨m, s, g, hg, e⟩ := X.nullstellensatz t c C (subset_iUnion_of_subset false fun z => mul_ne_zero (NeZero.ne (p : ℂ))) (subset_iUnion_of_subset true s')
    exact ⟨m, fun i => (if i ∈ s then 1 else 0 : ℂ) • g i, fun i => (hg i).smul (by split_ifs <;> simp), by simpa [-Fintype.univ_bool] using e⟩
  obtain ⟨u, fu, hu⟩ : ∃ u, c.IsFn u ∧ ∀ z ∈ c.gen, 1 - p * u z = g true z * d.θ z / c.θ z ^ m :=
    ⟨fun z => g false z * c.θ z / c.θ z ^ m, ⟨m, g false * c.θ, by simpa [C] using (hg false).mul c.int, fun _ _ => rfl⟩, fun z (h : _ ≠ _) => by
      have := congrFun e z
      simp [C] at this
      field_simp; linear_combination this⟩
  obtain ⟨j, θ, hθ, q⟩ := (d.pol.isReg_iff d.int.mem).1 r
  obtain ⟨w, fw, hw⟩ : ∃ w, c.IsFn w ∧ ∀ z, 1 - p * w z = (1 - p * u z) ^ j := by
    refine Nat.rec ⟨_, c.isFn_const (a := 0) (by simp), by simp⟩ (fun j ⟨w, a, b⟩ => ?_) j
    exact ⟨_, (a.add fu).add ((c.isFn_const (a := -p) (by simpa using hp.le)).mul (a.mul fu)), fun z => by simp [pow_succ, ← b]; ring⟩
  obtain ⟨G₁, r₁, e₁⟩ : ∃ G₁, IsReg L c.gen G₁ ∧ ∀ z ∈ c.tube, G₁ z = G z * (1 - p * w z) := by
    refine ⟨_, (c.pol.isReg_iff c.int.mem).2 ⟨j * m, θ * g true ^ j, ?_, fun _ _ => rfl⟩, fun z h => ?_⟩
    · simpa only [← smul_add, add_sub_cancel, mul_smul] using mul_mem_theta hθ (pow_mem_theta (H := m • c.H - d.H) (hg true).mem j)
    have : d.θ z ≠ 0 := d.tube_subset_gen (s' h)
    rw [hw, hu z (c.tube_subset_gen h), q z this]; simp only [Pi.mul_apply, Pi.pow_apply, div_pow, mul_pow, pow_mul']; field_simp
  obtain ⟨N, hN⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).const_mul B).eventually (ge_mem_nhds (a := ε) (by simpa))).exists
  obtain ⟨G', r', e'⟩ : ∃ G', IsReg L c.gen G' ∧ ∀ z ∈ c.tube, G z - G' z = G z * (p * w z) ^ N := by
    refine Nat.rec ⟨_, c.isAff.isReg_const 0, by simp⟩ (fun j ⟨f, a, b⟩ => ?_) N
    exact ⟨_, r₁.add ((fw.isReg.smul p).mul a), fun z h => by simp [e₁ z h]; linear_combination p * w z * b z h⟩
  refine ⟨G', r', fun x hx => le_trans ?_ hN⟩
  obtain ⟨y, a, b⟩ := ((Reg.ev ⟨L, t, r⟩ t (s hx)).and (Reg.ev ⟨L, t, r'⟩ t hx)).exists
  rw [a.2, b.2, ← map_sub, e' _ b.1, map_mul, ← a.2, map_pow, map_mul, norm_mul, norm_pow, norm_mul]
  grw [fw.norm_le b.1, mul_one, hB x hx]
end TowerAvatar

theorem IsTube.comap (h : X.IsTube U) (A : Matrix n n' k) (hA : Function.Injective A.mulVec) :
    X.IsTube ((A.map (algebraMap k (Af k)) *ᵥ ·) ⁻¹' U) ∧
      ∀ R, ∀ F ∈ X.sec R U, (fun x => F (A.map (algebraMap k _) *ᵥ x)) ∈ X.sec R ((A.map (algebraMap k _) *ᵥ ·) ⁻¹' U) :=
  ⟨(mor_mat A hA).isTube h, fun _ _ hF => ⟨limit_iff.2 fun ε e => (limit_iff.1 hF.1 ε e).elim fun _ h =>
    ⟨_, (mor_mat A hA).alg h.1 fun _ hx => ⟨⟨hx.1, mulVec_zeroAt hx.2 _⟩, rfl⟩, fun _ hx => h.2 _ ⟨hx.1, mulVec_zeroAt hx.2 _⟩⟩,
    fun _ hx => hF.2 _ ⟨hx.1, mulVec_zeroAt hx.2 _⟩⟩⟩

theorem IsLimit.translate (h : X.IsLimit U F) (t : n → Af k) : X.IsLimit ((· + t) ⁻¹' U) fun x => F (x + t) := by
  refine limit_iff.2 fun ε hε => ?_
  obtain ⟨L, hL, c, G, r, s, e⟩ := h ε hε
  have R : Reg X c.gen G := ⟨L, hL, r⟩
  obtain ⟨u, hu⟩ := ((((continuous_sub_right t).tendsto' t 0 (sub_self t)).eventually (small hL)).comap X.co).exists
  refine ⟨fun x => ex X G (x + t), (mor_add u).alg (R.alg_ex hL subset_rfl) fun x hx => ?_, fun x => e _⟩
  have m := add_tube hL (s hx) hu.frequently
  obtain ⟨y, v, a, b, d⟩ := exists_add_of_frequently_approxFilter (R.ev hL (s hx)) hu.frequently (R.ev hL m)
  simp only [add_add_sub_cancel, map_add] at m d a
  exact ⟨m, by rw [a.2, d.2, r.periodic b (c.tube_subset_gen a.1) (c.tube_subset_gen d.1)]⟩

theorem IsTube.const_mem (h : X.IsTube U) {c : ℂ_[p]} (hc : c ∈ R) : (fun _ => c) ∈ X.sec R U := by
  refine ⟨limit_mono (limit_iff.2 fun ε e => ?_) inter_subset_left fun _ _ => rfl, fun _ _ => hc⟩
  obtain ⟨a, ha⟩ := X.j.surjective.exists.1 ((UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt c e)
  exact ⟨_, .const h a, fun _ _ => (dist_eq_norm c (X.ι a)).ge.trans ha.le⟩

theorem IsLimit.add (h : X.IsLimit U F) (h' : X.IsLimit U F') : X.IsLimit U (F + F') := limit_iff.2 fun ε e =>
  let ⟨_, a, b⟩ := limit_iff.1 h ε e; let ⟨_, a', b'⟩ := limit_iff.1 h' ε e
  ⟨_, (a.both a').1, fun x h => add_le (b x h) (b' x h) _ (add_sub_add_comm ..)⟩

theorem IsLimit.bounded (h : X.IsLimit U F) : ∃ r, ∀ x ∈ U, ‖F x‖ ≤ r := by
  obtain rfl | ne := U.eq_empty_or_nonempty
  · simp
  obtain ⟨L, t, c, G, r, s, e⟩ := h 1 one_pos
  obtain ⟨y, -, m⟩ := TowerAvatar.exists_max t r ⟨L, t, c, rfl⟩ (ne.mono s) subset_rfl
  exact ⟨_, fun x h => (norm_le_insert' _ _).trans (add_le_add (m x (s h)) (e x h))⟩

theorem IsLimit.mul (h : X.IsLimit U F) (h' : X.IsLimit U F') : X.IsLimit U (F * F') := limit_iff.2 fun ε e => by
  obtain ⟨r, hr⟩ := h.bounded
  obtain ⟨δ, d, hd⟩ := exists_pos_mul_lt e r
  obtain ⟨f', a', b'⟩ := limit_iff.1 h' δ d
  obtain ⟨r', hr'⟩ := a'.limit.bounded
  obtain ⟨δ', d', hd'⟩ := exists_pos_mul_lt e r'
  obtain ⟨f, a, b⟩ := limit_iff.1 h δ' d'
  exact ⟨_, (a.both a').2, fun x h => add_le ((norm_mul_le_of_le (hr x h) (b' x h)).trans hd.le)
    ((norm_mul_le_of_le (hr' x h) (b x h)).trans hd'.le) (F x * F' x - f x * f' x)⟩

theorem IsLimit.continuousOn (h : X.IsLimit U F) : ContinuousOn F U := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨ε, hε, sub⟩ := Metric.uniformity_basis_dist_le.mem_iff.1 hu
  obtain ⟨L, t, c, G, r, s, e⟩ := h ε hε
  exact ⟨ex X G, fun x hx => (EventuallyEq.continuousAt (y := ex X G x) ((near (Reg.ev ⟨L, t, r⟩ t (s hx))).mono fun y h =>
    (tendsto_const_nhds.congr' (h.mono fun _ => (·.2))).limUnder_eq)).continuousWithinAt, fun x hx => sub ((dist_eq_norm _ _).trans_le (e x hx))⟩

theorem IsTube.norm_le (h : X.IsTube U) (hn : U.Nonempty) (hF : X.IsLimit Z F) (hs : U ∩ zeroAt X.conn ⊆ Z) {r : ℝ}
    (hr : ∀ x ∈ U ∩ zeroAt X.conn, ‖F x‖ ≤ r) : ∀ x ∈ Z, ‖F x‖ ≤ r := by
  refine fun x hx => le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨L, t, c, G, g, s, e⟩ := hF _ (half_pos hε)
  obtain ⟨y, hy, m⟩ := TowerAvatar.exists_max t g h hn (subset_of_etale h ⟨L, t, c, rfl⟩ (hs.trans s))
  linarith [norm_le_insert' (F x) (ex X G x), norm_le_insert (F y) (ex X G y), e x hx, e y (hs hy), m x (s hx), hr y hy]

theorem IsTube.exists_extension (h : X.IsTube U) (hF : X.IsLimit (U ∩ zeroAt X.conn) F) :
    ∃ F', X.IsLimit U F' ∧ EqOn F F' (U ∩ zeroAt X.conn) := by
  have : ∀ ε > 0, ∃ f, Alg X U f ∧ ∀ x ∈ U ∩ zeroAt X.conn, ‖F x - f x‖ ≤ ε := fun ε hε =>
    let ⟨L, t, c, G, g, s, e⟩ := hF ε hε; ⟨_, ⟨L, t, c, G, g, subset_of_etale h ⟨L, t, c, rfl⟩ s, fun _ _ => rfl⟩, e⟩
  choose! f a b using this
  have key (x) (hx : x ∈ U) (ε : ℝ) (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ‖f δ x - f ε x‖ ≤ ε := mem_of_superset (Ioc_mem_nhdsGT e) fun δ d =>
    h.norm_le (F := fun x => f δ x - f ε x) ⟨x, hx⟩ (limit_mono ((a δ d.1).both ((Alg.const h (-1)).both (a ε e)).2).1.limit subset_rfl
      fun _ _ => by simp [sub_eq_add_neg]) inter_subset_left (fun y hy => add_le (b ε e y hy) (rev ((b δ d.1 y hy).trans d.2)) _) x hx
  have le (x hx ε e) := le_of_tendsto ((converges fun ε e => ⟨_, key x hx ε e⟩).sub_const _).norm (key x hx ε e)
  exact ⟨_, limit_iff.2 fun ε e => ⟨_, a ε e, fun x hx => le x hx ε e⟩, fun x hx => eq_of_forall_dist_le fun ε e =>
    (dist_eq_norm _ _).trans_le (add_le (b ε e x hx) (rev (le x hx.1 ε e)) _)⟩
end ArtinSoluble.Z.K.CMTypeData
