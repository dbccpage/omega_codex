import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.CellPresentation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerCechCohomology.TubeDescent
noncomputable section
open Matrix NumberField Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Katz
open WeilPairingLegendre (der etr)
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n] [DecidableEq n]
variable {X} {Z : Set (n → Af k)} {δ : kˣ} {x u : n → k} {G : (n × X.Φ → ℂ) → ℂ} {ε : ℝ}

theorem norm_apply_prod_pow_sub_le {A J : Type} [CommMonoid A] [Fintype J] (τ : A → ℂ_[p]) (M : Submonoid A) {g : J → A} {c : J → ℂ_[p]} (h0 : 0 ≤ ε) (hg : ∀ j, g j ∈ M)
    (hc : ∀ j, ‖c j‖ ≤ 1) (e : J → ℕ) (h : ∀ j, ∀ m ∈ M, ‖τ (m * g j) - c j * τ m‖ ≤ ε) : ‖τ (∏ j, g j ^ e j) - (∏ j, c j ^ e j) * τ 1‖ ≤ ε := by
  let S : Submonoid (A × ℂ_[p]) := ⟨⟨{a | a.1 ∈ M ∧ ‖a.2‖ ≤ 1 ∧ ∀ m ∈ M, ‖τ (m * a.1) - a.2 * τ m‖ ≤ ε}, fun a b => ⟨mul_mem a.1 b.1, umul a.2.1 b.2.1,
    fun m h => (congrArg norm (by simp [mul_assoc]; ring)).trans_le (ule (b.2.2 _ (mul_mem h a.1)) (umul b.2.1 (a.2.2 m h)))⟩⟩, by simp [h0]⟩
  simpa [Prod.fst_prod, Prod.snd_prod] using (S.prod_mem (t := .univ) fun j _ => S.pow_mem (x := (g j, c j)) ⟨hg j, hc j, h j⟩ (e j)).2.2 1 (one_mem _)

variable [hZ : Fact (X.IsFin Z)]

theorem eventually_forall_mem_tube {P : (n → Af k) → Prop} (h : ∀ᶠ x in nf X Z, P x) : ∀ᶠ N : ChartAround X Z in atBot, ∀ x ∈ X.tube N.c, P x := h

variable (X Z) in
def stalkMon : Submonoid ((n → Af k) → ℂ_[p]) where
  carrier := X.stalk ⊤ Z
  one_mem' := let N := Classical.arbitrary (ChartAround X Z); ⟨_, N.isTube, N.sub, N.isTube.const_mem trivial⟩
  mul_mem' := fun ⟨_, t, s, f, _⟩ ⟨_, t', s', f', _⟩ =>
    have mono {U V : Set (n → Af k)} {F} (h : X.IsLimit U F) (s : V ⊆ U) : X.IsLimit V F := fun ε e =>
      let ⟨L, t, c, G, r, a, b⟩ := h ε e; ⟨L, t, c, G, r, s.trans a, fun x m => b x (s m)⟩
    ⟨_, t.inter t', subset_inter s s', .mul (mono f fun _ h => ⟨h.1.1, h.2⟩) (mono f' fun _ h => ⟨h.1.2, h.2⟩), fun _ _ => trivial⟩

variable (hX : X.mixed = ∅)
include hX

theorem near_iff {P : (n → Af k) → Prop} : X.Near Z P ↔ ∀ᶠ x in nf X Z, P x := by
  simp only [CMTypeData.Near, core_eq hX]
  refine ⟨?_, fun h => let ⟨N, e⟩ := (eventually_forall_mem_tube h).exists; ⟨_, N.isTube, N.sub, e⟩⟩
  rintro ⟨_, ⟨L, t, c, rfl⟩, s, h⟩
  exact eventually_of_mem (ChartAround.mem ⟨t, c, s⟩) h

theorem gr_near {P : Prop} {r} (h : G ∈ NearWittFunctions X Z δ P r) (e : P) : ∃ T ∈ X.stalk (Witt p) Z, ∀ᶠ x in nf X Z, ‖T x - X.padicAvatar₂ G x‖ ≤ (p : ℝ)⁻¹ ^ r := by
  obtain ⟨N, w, reg, nat, bd⟩ := ((eventually_forall_mem_tube (eventually_inf_principal.1 (eventually_bind.1 (h.2 e)))).and ((eventually_isReg_of_mem_boundedRing h.1).and (bounded_of_mem_semilocalLevelRing h.1))).exists
  have U := N.isTube
  have lim : X.IsLimit (X.core (X.tube N.c)) (X.padicAvatar₂ G) := (core_eq hX (X.tube N.c)).symm ▸ CMTypeData.isLimit_tube_avatar N.tors _ nat
  obtain ⟨m, c, T, hT, near⟩ := U.exists_witt ⟨lim, fun _ _ => trivial⟩ (fun x m => bd x m.1) (pow_pos (inv_pos.2 (Nat.cast_pos.2 hp.out.pos)) r)
  obtain ⟨ρ, r1, r2⟩ := TowerCechCohomology.exists_retraction (p := p)
  have mem : ∑ i, ρ (c i) • T i ∈ X.sec (Witt p) (X.tube N.c) := Finset.sum_induction _ (· ∈ X.sec _ _)
    (fun _ _ a b => ⟨a.1.add b.1, fun x m => add_mem (a.2 x m) (b.2 x m)⟩) (U.const_mem (zero_mem _))
    fun i _ => ⟨(U.const_mem (r1 _ (hT i).1)).1.mul (hT i).2.1, fun x m => mul_mem (r1 _ (hT i).1) ((hT i).2.2 x m)⟩
  refine ⟨_, ⟨_, U, N.sub, mem⟩, eventually_of_mem N.mem fun x m => ?_⟩
  have l := mem.1.add ((U.const_mem (Subring.mem_top (-1))).1.mul lim)
  rw [core_eq hX] at l near
  refine le_of_eq_of_le (by simp [sub_eq_add_neg]) (U.norm_le ⟨x, m⟩ l inter_subset_left (fun x m => ?_) x m)
  obtain ⟨y, ⟨w, hw, a⟩, -, b⟩ := ((w x m.1 m.2).and (N.value reg m.1)).exists
  rw [← b, norm_sub_rev] at a
  have := (r2 _ (pow_mem (natCast_mem _ p) r)).2.2
  rw [norm_pow, WeilPairingLegendre.norm_p] at this
  replace := this _ (ultrametric_norm_sub_trans a (near x m.1))
  rw [map_sub, norm_sub_rev, (r2 w hw).1] at this
  simpa [(r2 _ ((hT _).2.2 x m)).2.1, sub_eq_add_neg] using ultrametric_norm_sub_trans this a

theorem residue_near {μ} (hμ : X.IsResidue Z μ) {a a' : Fin (dim k n) → (n → Af k) → ℂ_[p]} {T} (P : X.IsParam Z a) (b : Bd X G Z) (e0 : 0 ≤ ε) (lt : ε < 1)
    (hT : T ∈ X.stalk (Witt p) Z) (ha : ∀ i, a' i ∈ X.stalk (Witt p) Z) (nT : ∀ᶠ x in nf X Z, ‖T x - X.padicAvatar₂ G x‖ ≤ ε)
    (na : ∀ᶠ x in nf X Z, ∀ i, ‖a' i x - a i x‖ ≤ ε) : ∃ w ∈ Witt p, ‖w - μ (X.padicAvatar₂ G) a‖ ≤ ε := by
  have top {T} (h : T ∈ X.stalk (Witt p) Z) : T ∈ stalkMon X Z := let ⟨U, t, s, f, _⟩ := h; ⟨U, t, s, f, fun _ _ => trivial⟩
  have ev := ((near_iff hX).1 P.2).and na
  have one {u v : ℂ_[p]} (h : ‖u - v‖ ≤ ε) (e : ‖v‖ = 1) : ‖u‖ = 1 := by
    simpa [e, h.trans lt.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm ((h.trans_lt lt).trans_eq e.symm).ne
  have P' : X.IsParam Z a' := ⟨fun i => top (ha i), (near_iff hX).2 (ev.mono fun x h =>
    ⟨fun i => ultrametric_norm_le_of_norm_sub_le ((h.2 i).trans lt.le) (h.1.1 i), fun o => (h.1.2 o).imp fun i => one (h.2 i)⟩)⟩
  have Q : X.IsParam Z (a' * a) := ⟨fun i => (stalkMon X Z).mul_mem (P'.1 i) (P.1 i), (near_iff hX).2 (ev.mono fun x h =>
    ⟨fun i => umul (ultrametric_norm_le_of_norm_sub_le ((h.2 i).trans lt.le) (h.1.1 i)) (h.1.1 i), fun o => (h.1.2 o).imp fun i e => by simp [e, one (h.2 i) e]⟩)⟩
  have tr {a a' F} (P : X.IsParam Z a) (P' : X.IsParam Z a') (Q : X.IsParam Z (a' * a)) (h : F ∈ stalkMon X Z) :
      F * ∏ i, a' i ∈ stalkMon X Z ∧ μ (F * ∏ i, a' i) (a' * a) = μ F a := by
    refine ⟨mul_mem h (prod_mem fun i _ => P'.1 i), ?_⟩
    rw [← det_diagonal]
    refine hμ.transform _ _ P Q _ h _ (fun i j => ?_) ((near_iff hX).2 (by simp [mulVec_diagonal]))
    let N := Classical.arbitrary (ChartAround X Z)
    rw [diagonal_apply]; split; exacts [P'.1 i, ⟨_, N.isTube, N.sub, N.isTube.const_mem trivial⟩]
  obtain ⟨m1, e1⟩ := tr P P' Q (b.stalk hX).1
  obtain ⟨m2, e2⟩ := tr P' P (mul_comm a' a ▸ Q) (top hT)
  refine ⟨_, hμ.witt _ P' ha _ hT, ?_⟩
  rw [← e1, ← e2, mul_comm a, sub_eq_neg_add, ← neg_one_mul, ← hμ.linear _ Q _ m1 _ m2]
  refine hμ.bound _ Q _ ?_ ε e0 ((near_iff hX).2 ?_)
  · obtain ⟨U, t, s, f, -⟩ := m1
    obtain ⟨U', t', s', f', -⟩ := m2
    have mono {U V : Set (n → Af k)} {F} (h : X.IsLimit U F) (s : V ⊆ U) : X.IsLimit V F := fun ε e =>
      let ⟨L, t, c, G, r, a, b⟩ := h ε e; ⟨L, t, c, G, r, s.trans a, fun x m => b x (s m)⟩
    exact ⟨_, t.inter t', subset_inter s s', .add (mono ((t.const_mem (Subring.mem_top (-1))).1.mul f) fun _ h => ⟨h.1.1, h.2⟩)
      (mono f' fun _ h => ⟨h.1.2, h.2⟩), fun _ _ => trivial⟩
  filter_upwards [ev, nT, (near_iff hX).1 (b.stalk hX).2] with x h nT b
  have (s : Finset _) : ‖∏ i ∈ s, a i x‖ ≤ 1 ∧ ‖∏ i ∈ s, a' i x - ∏ i ∈ s, a i x‖ ≤ ε := by
    induction s using Finset.cons_induction with
    | empty => simpa
    | cons i s _ ih => simp only [Finset.prod_cons]; exact ⟨umul (h.1.1 i) ih.1, ultrametric_norm_mul_sub_mul_le lt.le (h.1.1 i) ih.1 (h.2 i) ih.2⟩
  simpa [neg_add_eq_sub] using ultrametric_norm_mul_sub_mul_le lt.le b (ultrametric_norm_le_of_norm_sub_le ((this .univ).2.trans lt.le) (this .univ).1) nT ((norm_sub_rev _ _).trans_le (this .univ).2)

variable [Nonempty n] {μ : ((n → Af k) → ℂ_[p]) → (Fin (dim k n) → (n → Af k) → ℂ_[p]) → ℂ_[p]} {t : Frac (n × X.Φ) →ₛₗ[X.ι] ℂ_[p]}
  (hμ : X.IsResidue Z μ) (ht : X.HasValues Z μ t)
include hμ ht

theorem IsCell.witt {γ} (C : IsCell X Z γ x u) (e : ∀ i, ∀ σ ∈ X.Φ, ‖X.ι (σ (x i))‖ ≤ ‖X.ι (σ γ)‖) :
    (∏ a : n × X.Φ, X.ι (a.2.1 γ) / X.Ω a.2) * t (cell X γ x u 0 0) ∈ Witt p := by
  obtain ⟨δ, rfl⟩ : ∃ δ : kˣ, δ.1⁻¹ = γ := ⟨.mk0 _ (inv_ne_zero C.ne), inv_inv γ⟩
  obtain ⟨Δ, l1, ev⟩ := C.params hX
  obtain ⟨E, δ', gr, -, l2⟩ := C.char hX
  have : ∀ᶠ r in atTop, ∃ w ∈ Witt p, ‖w - X.ι (Δ r) * t (simple X δ x (E r))‖ ≤ 1 * (p : ℝ)⁻¹ ^ r := by
    filter_upwards [ev, eventually_ne_atTop 0] with r ⟨a, ga, P⟩ ne
    replace P := P _ (bounded_of_mem_semilocalLevelRing (gr r).1)
    obtain ⟨T, t1, t2⟩ := gr_near hX (gr r) trivial
    choose a' a1 a2 using fun i => gr_near hX (ga (X.ord n i)) fun i σ m => by simpa using norm_mul_le_of_le (le_refl ‖X.ι (σ δ)‖) (e i σ m)
    rw [one_mul, ← smul_eq_mul, ← t.map_smulₛₗ, ← P.value hX C ht]
    exact residue_near hX hμ (P.param hX) (bounded_of_mem_semilocalLevelRing (gr r).1) (by positivity) (pow_lt_one₀ (by positivity) WeilPairingLegendre.inv_p_lt ne) t1 a1 t2 (eventually_all.2 a2)
  obtain ⟨w, hw⟩ := this.choice
  have := (squeeze_zero_norm' (hw.mono fun _ h => h.2) (WeilPairingLegendre.geom p 1)).add (l1.mul (l2 t).1)
  simp only [sub_add_cancel, zero_add] at this
  exact (Subring.isClosed_topologicalClosure _).mem_of_tendsto this (hw.mono fun _ h => h.1)

set_option maxHeartbeats 600000 in
theorem IsCell.estimate (C : IsCell X Z δ.1⁻¹ x u) {d s Δ : ℂ} (d0 : d ≠ 0) (s0 : s ≠ 0) (s1 : ‖X.ι s‖ ≤ 1) (f : Fits X d δ) (f' : Fits X (d / s) δ)
    (hu : ∀ j, ‖X.ι d * (X.Ω j.2 * X.ι (emb X.Φ u j))‖ ≤ 1) {b : n × X.Φ → ℂ_[p]} (hb : ∀ j, ‖b j‖ ≤ 1)
    (zeta : ∀ j, ∃ F c, HasBoundedDerivatives X Z d F ∧ ‖X.ι c - b j‖ ≤ ‖X.ι s‖ ∧ ∀ l ∈ locus X δ x, c + s * F l = d * star (l j))
    {a} (P : ∀ F, Bd X F Z → IsCellPresentation X Z δ x (Δ • simple X δ x F) F a) (e e' : n × X.Φ → ℕ) :
    ‖t ((Δ * ∏ j, d ^ e j * d ^ e' j) • cell X δ.1⁻¹ x u e e') -
      (∏ j, b j ^ e' j) * ((∏ j, (X.ι d * (X.Ω j.2 * X.ι (emb X.Φ u j))) ^ e j) * t (Δ • cell X δ.1⁻¹ x u 0 0))‖ ≤ ‖X.ι s‖ := by
  obtain ⟨E, -, -, sm, lim⟩ := C.char hX
  replace sm := sm d f hu
  let I (α) := ∃ F a, HasBoundedDerivatives X Z d F ∧ IsCellPresentation X Z δ x α F a
  have bd {α} : I α → ‖t α‖ ≤ 1 := fun ⟨F, a, s, P⟩ => P.value hX C ht ▸ hμ.bound _ (P.param hX) _ (s.bd.stalk hX).1 1 zero_le_one (s.bd.stalk hX).2
  let M : Submonoid (Frac (n × X.Φ)) := ⟨⟨{m | ∀ α, I α → I (m * α)}, fun a b α h => by rw [mul_assoc]; exact a _ (b _ h)⟩, by simp⟩
  let g (j : n × X.Φ) : Frac (n × X.Φ) := fun _ w => d * w j
  have mem (j) : g j ∈ M := fun α ⟨F, a, s, P⟩ =>
    have r := (SemilocalLevelRing X Z δ).prod_mem (t := .univ) fun i _ => P.rg i
    ⟨_, _, ((s.deriv hX j).mul (.rg f r)).add (s.mul (.rg f (neg_mem (smul_der_mem_boundedRing hX f r j)))),
      ((P.deriv hX d0 f s j).smul d).of_eq (fun _ _ => (mul_assoc ..).symm) fun _ => by simp; ring⟩
  let T (m : Frac (n × X.Φ)) : Frac (n × X.Φ) →ₛₗ[X.ι] ℂ_[p] := t.comp (LinearMap.mulLeft ℂ (Δ • m))
  have eT (m α) : T m α = X.ι Δ * t (m * α) := by simp [T]
  clear_value T
  have h1 := norm_apply_prod_pow_sub_le (T · (cell X δ.1⁻¹ x u 0 0)) M (norm_nonneg (X.ι s)) mem hu e fun j m hm => by
    rw [mul_assoc]
    refine le_of_tendsto' ((lim _).1.sub (((lim _).2 j).const_mul _)).norm fun r => ?_
    have Q := P _ (sm r).bd
    have := bd (hm ((Δ / s) • (g j * simple X δ x (E r) - d • simple X δ x (der (Pi.single j 1) (E r))))
      ⟨_, _, (sm r).mul (.rg f (neg_mem (smul_der_mem_boundedRing hX f' ((SemilocalLevelRing X Z δ).prod_mem (t := .univ) fun i _ => Q.rg i) j))),
        ((Q.deriv hX d0 f (sm r) j).add ((P _ ((sm r).deriv hX j).bd).sq.smul (-s⁻¹)) (d / s)).of_eq (fun _ _ => by simp [g]; ring) fun _ => by simp; ring⟩)
    refine (congrArg norm ?_).trans_le (umul this le_rfl)
    have := (map_ne_zero X.ι).2 s0
    simp [eT, mul_sub, mul_assoc]; field_simp
  obtain ⟨m, hm⟩ : ∃ m, m = ∏ j, g j ^ e j := ⟨_, rfl⟩
  let cF : ((n × X.Φ → ℂ) → ℂ) →ₐ[ℂ] Frac (n × X.Φ) := (Algebra.ofId ℂ _).compLeft _
  have eF (F l w) : cF F l w = F l := rfl
  clear_value cF
  have le {F} (s : HasBoundedDerivatives X Z d F) : ‖T (m * cF F) (cell X δ.1⁻¹ x u 0 0)‖ ≤ 1 := le_of_tendsto' (lim _).1.norm fun r => by
    have := bd ((M.prod_mem (t := .univ) fun j _ => pow_mem (mem j) (e j)) _ ⟨_, _, s.mul (sm r), P _ (s.mul (sm r)).bd⟩)
    rw [← hm, mul_smul_comm, t.map_smulₛₗ] at this
    rwa [eT, mul_assoc, show cF F * simple X δ x (E r) = simple X δ x (F * E r) by ext; simp [eF, simple_apply, mul_left_comm]]
  choose F c sF near val using zeta
  have h2 := norm_apply_prod_pow_sub_le (fun F => T (m * cF F) (cell X δ.1⁻¹ x u 0 0)) ⟨⟨{F | HasBoundedDerivatives X Z d F}, HasBoundedDerivatives.mul⟩, .rg f (one_mem _)⟩ (g := fun j => (fun _ => c j) + s • F j)
    (norm_nonneg (X.ι s)) (fun j => (HasBoundedDerivatives.rg f (const_mem_semilocalLevelRing (ultrametric_norm_le_of_norm_sub_le ((near j).trans s1) (hb j)))).add ((HasBoundedDerivatives.rg f (const_mem_semilocalLevelRing s1)).mul (sF j))) hb e' fun j G hG => by
      refine (congrArg norm ?_).trans_le (ule (umul (le hG) (near j)) (umul (le (HasBoundedDerivatives.mul hG (sF j))) le_rfl))
      rw [show G * ((fun _ => c j) + s • F j) = c j • G + s • (G * F j) by ext; simp; ring]
      simp [eT, mul_add, add_mul]; ring
  replace h1 := umul (a := ∏ j, b j ^ e' j) (by
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => norm_pow (b j) _ ▸ pow_le_one₀ (norm_nonneg _) (hb j)) h1
  rw [map_one, mul_one] at h2
  rw [mul_sub, ← hm] at h1
  refine (congrArg norm (congrArg₂ _ ?_ (by simp [eT]))).trans_le (ultrametric_norm_sub_trans h2 h1)
  rw [eT, ← smul_eq_mul (X.ι Δ), ← t.map_smulₛₗ]
  refine congrArg t (funext₂ fun l w => ?_)
  by_cases h : l ∈ locus X δ x
  · simp [hm, g, eF, val _ l h, cell, mul_pow, Finset.prod_mul_distrib]; ring
  obtain ⟨y, rfl⟩ | e := em (∃ y, emb X.Φ y = l)
  · simp [cell, X.emb_injective.extend_apply, mt (mem_image_of_mem _) h]
  · simp [cell, Function.extend_apply' _ _ _ e]

theorem moments (e e' : n × X.Φ → ℕ) (R : ℝ) (hε : 0 < ε) : ∃ η > 0, ∀ γ x u, IsCell X Z γ x u →
    (∀ σ ∈ X.Φ, ‖X.ι (σ γ)‖⁻¹ ≤ η ∧ ‖X.ι (star (σ γ))‖ ≤ η) → (∀ a, ‖X.ι (emb X.Φ u a)‖ ≤ R ∧ ‖X.ι (star (emb X.Φ x a))‖ ≤ R) →
    ‖(∏ a : n × X.Φ, X.ι (a.2.1 γ) / X.Ω a.2) * (t (cell X γ x u e e') - (∏ a, (X.Ω a.2 * X.ι (emb X.Φ u a)) ^ e a *
      (kappa X a.2 * X.ι (star (emb X.Φ x a))) ^ e' a) * t (cell X γ x u 0 0))‖ ≤ ε := by
  have ex {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝 0, P r) : ∃ d, d ≠ 0 ∧ ‖X.ι d‖ ≤ 1 ∧ P ‖X.ι d‖ :=
    let ⟨r, e⟩ := ((WeilPairingLegendre.geom p 1).eventually ((eventually_le_nhds one_pos).and h)).exists
    ⟨p ^ r, by simp [hp.out.ne_zero], by simpa [WeilPairingLegendre.norm_p] using e⟩
  have sm {J : Type} [Finite J] (c : J → ℝ) : ∀ᶠ r in 𝓝 0, ∀ j, r * c j ≤ 1 :=
    eventually_all.2 fun j => (tendsto_id.mul_const (c j)).eventually_le_const (by simp)
  have pos {d} (h : d ≠ 0) : 0 < ‖X.ι d‖ := by simpa
  obtain ⟨d, d0, d1, d2, d3⟩ := ex ((sm (‖X.Ω ·‖ * R)).and (sm (‖kappa X ·‖ * R)))
  have D := pos (d := ∏ j, d ^ e j * d ^ e' j) (by simp [Finset.prod_eq_zero_iff, d0])
  obtain ⟨s, s0, s1, s2⟩ := ex (eventually_le_nhds (mul_pos D hε))
  choose q q0 zeta using exists_zeta X Z
  obtain ⟨η, n0, n1, n2, n3, n4⟩ := ex ((sm (‖X.ι d‖ * ‖X.Ω ·‖)).and ((sm (‖X.ι (d / s)‖ * ‖X.Ω ·‖)).and (sm fun j => ‖X.ι (d / s / q j)‖)))
  refine ⟨_, pos n0, fun γ x u C hγ hR => le_of_mul_le_mul_left (le_trans ?_ s2) D⟩
  obtain ⟨δ, rfl⟩ : ∃ δ : kˣ, δ.1⁻¹ = γ := ⟨.mk0 _ (inv_ne_zero C.ne), inv_inv γ⟩
  have hδ (σ : X.Φ) : ‖X.ι (σ.1 δ)‖ ≤ ‖X.ι η‖ := by simpa using (hγ σ σ.2).1
  have fits {d} (h : ∀ σ, ‖X.ι η‖ * (‖X.ι d‖ * ‖X.Ω σ‖) ≤ 1) : Fits X d δ := fun σ => by grw [norm_mul, hδ, ← mul_assoc, mul_comm, h]
  obtain ⟨Δ, lim, ev⟩ := C.params hX
  rw [← norm_mul]
  refine le_of_tendsto ((lim.mul_const _).const_mul _).norm (ev.mono fun r ⟨a, _, P⟩ => ?_)
  refine (congrArg norm ?_).trans_le (C.estimate hX hμ ht d0 s0 s1 (fits n2) (fits n3) (fun j => by grw [norm_mul, norm_mul, (hR j).1, d2])
    (b := fun j => X.ι d * (kappa X j.2 * X.ι (star (emb X.Φ x j)))) (fun j => by grw [norm_mul, norm_mul, (hR j).2, d3]) (fun j => ?_) P e e')
  · simp only [t.map_smulₛₗ, map_mul, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib, smul_eq_mul]; ring
  obtain ⟨F, sF, h⟩ := zeta j d δ (fits n2) fun σ => (ResidueDiscFormalGroup.mul_le d1).trans ((hδ σ).trans n1)
  obtain ⟨h1, h2⟩ := h _ ⟨x, C.self, rfl⟩
  obtain ⟨c, c1, c2⟩ : ∃ c, ‖X.ι c‖ ≤ 1 ∧ d = s * c * (q j * star (j.2.1 δ)) :=
    ⟨star (j.2.1 δ.1⁻¹) * (d / s / q j), by grw [map_mul, norm_mul, (hγ _ j.2.2).2, n4], by
      have := q0 j
      have : star (j.2.1 δ) ≠ 0 := by simp
      rw [map_inv₀, star_inv₀]; field_simp⟩
  refine ⟨_, d * star (emb X.Φ x j) - s * c * F (emb X.Φ x), (HasBoundedDerivatives.rg (fits n2) (const_mem_semilocalLevelRing c1)).mul sF, ?_, forall_mem_image.2 fun y m => ?_⟩
  · rw [norm_sub_rev]
    exact (congrArg norm (by simp only [c2, map_mul, map_sub]; ring)).trans_le (umul c1 (umul h2 le_rfl))
  · have := h1 _ ((mem_cell X).1 m)
    rw [add_sub_cancel] at this
    simp [this, c2]; ring

end ArtinSoluble.Z.K.Katz
