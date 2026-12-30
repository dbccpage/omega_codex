import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ProductWithLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.CommutingTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Graded.Main

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set Seeds
open Grand.Variety hiding Term
open QuaternionForms hiding red ulim
open Grand.Limit (IsConvex)
open Submodule (span subset_span span_le)
open scoped Pointwise Grand.Volume

section
variable {K F E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] {Λ : ℝ}

theorem excess_place {s : F} {A B : Set F} (f : (A ∪ B).Finite) (γ : 𝔖) (ap : ∀ a ∈ A ∪ B, s ⫫ γ • a) :
    excess K Λ ((s * γ • ·) '' A) ((γ • ·) '' B) = excess K Λ (tens {s} A) (od '' B) := by
  have := f.to_subtype
  obtain ⟨α, β, -, off, l₁, l₂⟩ := exists_place s ((↑) : ↥(A ∪ B) → F) countable_empty
  obtain ⟨g, x, y⟩ := Apart.exists_glue (y := γ • ((↑) : ↥(A ∪ B) → F)) (g := β) (h := β * α * γ⁻¹) (pi_apart.2 fun a : ↥(A ∪ B) => (ap a a.2).symm).symm
    (by simpa [mul_smul] using off.smul β)
  replace y (a m) : g • γ • a = od a := (congrFun (y.trans (.trans (by simp [mul_smul]) l₂)) ⟨a, m⟩).trans (move_apply ..)
  rw [← excess_copy (K := K) (Λ := Λ) g ((s * γ • ·) '' A), image_image, image_image, tens_eq, image2_singleton_left]
  exact congrArg₂ _ (image_congr fun a m => by rw [smul_mul', x, l₁, y a (.inl m)]; rfl) (image_congr fun a m => y a (.inr m))

theorem twist_mem {d} (X : Variety K E d) (θ : X.F →+* X.F) (const : ∀ c, θ (emb K _ c) = emb K _ (ev c))
    (pad : ∀ ε > 0, ∀ᶠ i in late, ∃ y, ‖y‖ ≤ ε ∧ ∀ D, ∀ a ∈ X.pad D i, ∃ u : Kˣ, y ∣ θ a - ev a * emb K _ u) {D s} (m : s ∈ X.𝒜 D) : termMap late θ s ∈ X.𝒜 D := by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
  rw [termMap_mk]
  refine X.mk_mem_iff.2 (X.tendsto_sections.2 ⟨by simp, fun t p ε q => ?_⟩)
  have q : 0 < ε / 3 := by positivity
  refine ((X.tendsto_sections.1 (X.mk_mem_iff.1 m)).2 t p _ q).mono fun n h => (h.and (pad _ q)).mono fun i ⟨h, y, small, pad⟩ => ?_
  have left := pad (t • X.H); have b := pad (D + (2 * t) • X.H)
  have f := (X.finite_pad (t • X.H) i).union (X.finite_pad (D + (2 * t) • X.H) i)
  unfold Pads.defect at h ⊢
  generalize X.pad (t • X.H) i = A, X.pad (D + (2 * t) • X.H) i = B, s n = s at *
  have := f.to_subtype
  obtain ⟨⟨S, c, one⟩, T, c', two⟩ := And.intro (exists_lies s) (exists_lies (θ s))
  obtain ⟨γ, off⟩ := exists_copy_off ((↑) : ↥(A ∪ B) → X.F) (c.union (c'.preimage TestsBoundedBy.even.injective))
  obtain ⟨⟨g, e⟩, z, sub⟩ := And.intro (exists_move_on TestsBoundedBy.even (f.image (γ • ·)).countable) (countable_iff_exists_subset_range.1 f.countable)
  replace e (a m) : (g * γ) • a = ev (γ • a) := (mul_smul ..).trans (e _ ⟨a, m, rfl⟩).symm
  obtain ⟨_, ⟨v, rfl⟩, -, conj⟩ := Serves.out (K := K) γ ∅ z countable_empty nofun
  have copy {a} (m : a ∈ A ∪ B) : ∃ u : Kˣ, emb K _ (ev v.1) * y ∣ θ (γ • a) - ev (γ • a) * emb K _ u := by
    obtain ⟨⟨u, k⟩, j, rfl⟩ := And.intro (m.elim (left _) (b _)) (sub m)
    refine ⟨v.map ev.toMonoidHom * u * v⁻¹.map ev.toMonoidHom, ((mul_dvd_mul_left _ k).mul_right (emb K _ (ev v⁻¹.1))).trans (dvd_of_eq ?_)⟩
    rw [show γ • z j = emb K _ v * z j * emb K _ v⁻¹.1 by rw [show emb K X.F v * z j = γ • z j * emb K X.F v from conj j, mul_assoc, ← map_mul]; simp]
    have (x : X.F) : emb K _ (ev v⁻¹.1) * (emb K _ (ev v.1) * x) = x := by rw [← mul_assoc, ← map_mul, ← map_mul]; simp
    simp only [map_mul, const, show ∀ c, ev (emb K X.F c) = emb K _ (ev c) by simp, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, mul_sub, sub_mul, mul_assoc, this]
  rw [← excess_place f γ fun a m => one.apart (off.apply ⟨a, m⟩) (disjoint_compl_right.mono_left subset_union_left)] at h
  rw [← excess_place f (g * γ) fun a m => e a m ▸ two.apart (lies_move _ (off.apply ⟨a, m⟩)) ((disjoint_compl_right (a := T)).mono_right (by rintro _ ⟨_, o, rfl⟩ k; exact o (.inr k)))]
  grw [excess_triangle _ (θ '' ((s * γ • ·) '' A)), excess_triangle (θ '' _) (θ '' ((γ • ·) '' B)), excess_image_le ev θ const, h,
    excess_le_norm (y := θ s * (emb K _ (ev v.1) * y)), excess_le_norm (y := emb K _ (ev v.1) * y), rank_mul_le_right, rank_mul_le_right, small]
  · linarith
  · exact forall_mem_image.2 <| forall_mem_image.2 fun a m => let ⟨u, k⟩ := copy (.inr m)
      mem_sup_ideal.2 ⟨_, Submodule.smul_mem _ (MulOpposite.op u.1) (subset_span ⟨a, m, e a (.inr m)⟩), k⟩
  refine forall_mem_image.2 fun a m => let ⟨u, k⟩ := copy (.inl m); mem_sup_ideal.2 ⟨_, Submodule.smul_mem _ (MulOpposite.op u⁻¹.1) (subset_span ⟨_, ⟨a, m, rfl⟩, rfl⟩),
    dvd_sub_comm.1 (((mul_dvd_mul_left _ k).mul_right (emb K _ u⁻¹.1)).trans (dvd_of_eq ?_))⟩
  simp [e a (.inl m), mul_sub, sub_mul, mul_assoc, ← map_mul (emb K X.F)]

end

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d}

theorem isTight_of_ratio {m} {a : X.F} (h : Powers.IsRatio ((X.chart m).pads X.k) {a}) : IsTight (X.self.embed a) := by
  obtain ⟨g, e : ev a = _⟩ := exists_move_eq TestsBoundedBy.even a
  suffices IsTight (X.self.embed (ev a)) by simpa [e] using this.copy g⁻¹
  intro ε p T c
  obtain ⟨D, poly, h⟩ := h _ (half_pos p)
  obtain ⟨v, h⟩ := (h.mono fun i ⟨σ, k, u, g, y, l, h⟩ => let ⟨b, n, dvd⟩ := mem_sup_ideal.1 (h a rfl)
    show ∃ v : X.Fˣ × X.F × 𝔖, v.1.1 ∈ span X.kᵐᵒᵖ ((X.chart m).variety.pad D i ∪ 1) ∧ v.2.1 ∈ span X.kᵐᵒᵖ ((v.2.2 • ·) '' (X.chart m).variety.pad (D + D) i) ∧
      ‖ev a * od v.1.1 - v.2.1‖ ≤ ε / 2 from ⟨(u.unit, b, g), k, n, (norm_le_of_dvd dvd).trans l⟩).choice
  replace h := tendsto_snd_pairFilter.eventually h
  have pad {D} (q : IsPolytope D) := (((X.chart m).axioms.tendsto_pad D).mono_right (Model.sections_le_systems q)).comp tendsto_snd_pairFilter
  have k := X.isConvex (poly.sup .zero)
  have one : mk₂ (fun q => od (v q.2).1.1) ∈ allDegreeSections X := ⟨_, k, (mk_mem_secs_iff_tendsto k).2 <| by
    simpa using! Model.systems_move (Model.systems_span (B := fun q => {(v q.2).1.1}) (Model.systems_union ((pad poly).mono_right (Model.systems_mono fun _ => le_sup_left))
      (Model.tendsto_systems.2 fun _ p => .of_forall fun _ => (Model.isSystem_one p).mono le_rfl fun _ => le_sup_right)) (h.mono fun _ h => ⟨toFinite _, by simpa using h.1⟩)) TestsBoundedBy.odd⟩
  have k := X.isConvex (poly.add poly)
  have two : mk₂ (fun q => (v q.2).2.1) ∈ allDegreeSections X := ⟨_, k, (mk_mem_secs_iff_tendsto k).2 <|
    Model.systems_span (Model.systems_copy (pad (poly.add poly)) fun q => (v q.2).2.2) (h.mono fun _ h => ⟨toFinite _, by simpa using h.2.1⟩)⟩
  have near : ‖mk₂ ((fun _ => ev a) * (fun q => od (v q.2).1.1) - fun q => (v q.2).2.1)‖ ≤ ε / 2 := le_of_tendsto (tendsto_mk₂ _) (h.mono fun _ h => h.2.2)
  have unit := (Pi.isUnit_iff.2 fun q : ℕ × ℕ => (v q.2).1.isUnit.map od).map (mk₂ : (ℕ × ℕ → X.F) →+* _)
  have ap : X.self.embed (ev a) ⫫ mk₂ fun q => od (v q.2).1.1 := by convert evenEmbedding_apart_oddEmbedding (X.self.embed a) (mk₂ fun q => (v q.2).1.1); exacts [hom_move .., (move_mk₂ ..).symm]
  rw [map_sub, map_mul] at near
  generalize (mk₂ fun q => od (v q.2).1.1) = σ at *
  obtain ⟨S, n, on⟩ := exists_lies (X.self.embed (ev a))
  obtain ⟨γ, off⟩ := exists_copy_off σ (c.union n)
  obtain ⟨g, x, y⟩ := ap.exists_glue (g := 1) (h := γ) (by rw [one_smul]; exact on.apart off (disjoint_compl_right.mono_left subset_union_right))
  refine ⟨(unit.map (MulSemiringAction.toRingHom _ _ g)).unit, copy_mem_allDegreeSections g one, (y ▸ off).mono (by simp), _, copy_mem_allDegreeSections g two, ?_⟩
  rw [← one_smul 𝔖 (X.self.embed _), ← x]
  show ‖g • σ * _ - _‖ ≤ _
  rw [← smul_mul', ← smul_sub, rank_smul, ← ap.commute.eq]; exact near.trans (half_le_self p.le)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι] (B : Fibred 𝓖 X ι)

namespace Fibred

def core : Subring X.F := True.field (range (emb B.Ω X.F) ∪ ⋃ i, range (B.T.f i))

theorem small_mem {a} (m : a ∈ range (emb B.Ω X.F)) : a ∈ B.core := subset_field _ (.inl m)
theorem factor_mem (i s) : B.T.f i s ∈ B.core := subset_field _ (.inr (mem_iUnion.2 ⟨i, s, rfl⟩))

theorem copy_mem (g : 𝔖) (a) : a ∈ B.core → g • a ∈ B.core :=
  copy_mem_field (by rintro g _ (⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, a, rfl⟩); exacts [.inl ⟨g • a, map_smul ..⟩, .inr (mem_iUnion.2 ⟨i, g • a, map_smul ..⟩)]) g

structure IsPlain : Prop where
  add (a b) : B.T.z (a + b) = B.T.z a * B.T.z b
  chart (w) : ∃ m φ, (X.chart m).x φ = B.T.z w ∧ ∀ V ∈ (X.chart m).variety.sections 0, ∃ q, IsUnit q ∧ {q} ∈ V ∧ B.T.z w * q ∈ B.core
  pad (m) {ε : ℝ} : 0 < ε → ∀ᶠ i in late, ∃ y : X.F, ‖y‖ ≤ ε ∧ ∀ D, ∀ a ∈ (X.chart m).variety.pad D i, ∃ w, ∃ f ∈ B.core, y ∣ a - B.T.z w * f
  ratio : ∀ a ∈ B.core, Powers.IsRatio ((X.chart B.stage).pads X.k) {a}

variable {B}

theorem IsPlain.tight (h : B.IsPlain) (a) (m : a ∈ B.core) : IsTight (X.self.embed a) := isTight_of_ratio (h.ratio a m)

theorem IsPlain.exists_twist [NeZero d] (h : B.IsPlain) {k : ℕ} (κ : Matrix (Fin k) (Fin k) ℚ →+* X.k) (c : AddChar B.T.E (Matrix (Fin k) (Fin k) ℚ))
    (low : ∀ w i j, i ≤ j → c w i j = (1 : Matrix (Fin k) (Fin k) ℚ) i j) : letI e a := X.self.embed (od (emb X.k X.F (κ a)))
    ∃ θ : PartialClassEmbedding.Twist X, (∀ s, ‖θ.1 s‖ = ‖s‖) ∧ (∀ s i j, i ≤ j → e (.single i i 1) * (θ.1 s - ev s) * e (.single j j 1) = 0) ∧
      ∀ w, ∀ f ∈ B.core, θ.1 (X.self.embed (B.T.z w * f)) = X.self.embed (B.T.z w * ev f) * e (c w) := by
  obtain ⟨j, tower⟩ := Variety.exists_lift (emb B.L X.F) (emb X.k X.F) fun a => B.le (B.const ⟨a, rfl⟩)
  obtain ⟨θ, old, new⟩ := B.T.exists_twist h.add ((j.toRingHom.comp κ).toMonoidHom.compAddChar c)
  let e := (od.comp (emb X.k X.F).toRingHom).comp κ
  replace new (w) : θ (B.T.z w) = B.T.z w * e (c w) := (new w).trans (congrArg (_ * od ·) (tower _))
  have fix (w) : ev (B.T.z w) = B.T.z w := B.T.scalar ..
  have core (f) (m : f ∈ B.core) := old f (field_mono (union_subset_union_left _ B.le) m)
  have term (w f) (m : f ∈ B.core) : θ (B.T.z w * f) = B.T.z w * ev f * e (c w) := by rw [map_mul, new, core f m]; exact (commute_evenEmbedding_oddEmbedding ..).symm.right_comm _
  have tri := unipotent (e := fun i => e (.single i i 1)) (by rw [← map_sum, Matrix.sum_single_one, map_one]) (fun _ _ => (commute_evenEmbedding_oddEmbedding ..).symm) (by simp [← map_mul]) θ B.T.top <| by
    rw [union_right_comm]
    rintro a (m | ⟨w, rfl⟩) i j l; · simp [old a (subset_field _ m)]
    rw [new, fix, ← mul_sub_one, ← (Apart.of_fixed (B.T.scalar · w)).commute.left_comm, mul_assoc, ← e.map_one, ← map_sub, ← map_mul, ← map_mul]
    simp [low w i j l]
  let Θ : X.self.Fn →+* X.self.Fn := termMap late (termMap late θ)
  have mk (z) : Θ (mk₂ z) = mk₂ (θ <| z ·) := by simp [Θ, mk₂_apply]
  have chart {m D s} (k : s ∈ (X.self.variety m).𝒜 D) := twist_mem (X.self.variety m) θ (fun a => (core _ (B.small_mem (B.const ⟨a, rfl⟩))).trans (hom_move ..).symm)
    (fun ε q => (h.pad m (half_pos q)).mono fun i ⟨y, l, h⟩ => by
      obtain ⟨v, a, b, n⟩ := exists_gcd (θ y) (ev y)
      refine ⟨v, by simp only [norm_hom] at n; linarith, fun D s k => ?_⟩
      obtain ⟨w, f, m, dvd⟩ := h D s ((((X.chart m).pad_map (K := X.k) (K' := X.k) (.id _) D i).trans (image_id _)).le k)
      refine ⟨(((c.val_isUnit w).map κ).map od).unit, (((Dvd.intro _ a).trans (map_dvd θ dvd)).sub (((Dvd.intro _ b).trans (map_dvd ev dvd)).mul_right (e (c w)))).trans (dvd_of_eq ?_)⟩
      rw [map_sub, map_sub, term w f m, map_mul, fix, sub_mul, sub_sub_sub_cancel_right]
      exact congrArg (θ s - ev s * ·) (hom_move (emb X.k X.F) ..).symm) k
  refine ⟨⟨Θ, fun D s m => ?_⟩, norm_hom Θ, mk₂_surjective.forall.2 fun z i j l => ?_, fun w f m => (mk fun _ => B.T.z w * f).trans (by rw [term w f m]; exact map_mul X.self.embed ..)⟩
  · have exact {D Q} (q : X.Near D Q) {s : X.self.Ring} (m : ∀ n, s n ∈ (X.self.variety n).𝒜 (Q n)) : termwise X (Θ (X.self.fn s)) ∈ X.self.wideSec D :=
      (termMap_mk ..).symm.subst (motive := (· ∈ secs X D)) (fn_mem_secs_of_near q (s := (termMap late θ <| s ·)) (chart <| m ·))
    obtain rfl | ⟨V, Q, q, l, m⟩ := m
    · simp
    refine sections_mono₂ l (PartialClassEmbedding.mem_wide_of_units q.1 fun t p => ?_)
    have big := X.isBig_first.smul p
    obtain ⟨N, n⟩ := X.exists_near big.convex
    obtain ⟨τ, a, b, u⟩ := Model.Over.exists_terms q n big.pos ((Tests.Tower.mem_sec (T := X.self.tower) q).2 m)
    exact ⟨_, exact n a, (u.map Θ).map _, by simpa only [map_mul] using! exact (q.add n) b⟩
  show mk₂ (fun _ => _) * (Θ _ - move _ (mk₂ z)) * mk₂ (fun _ => _) = 0
  rw [mk, move_mk₂, ← map_sub, ← map_mul, ← map_mul]
  exact (congrArg _ (funext fun q => tri (z q) i j l)).trans (map_zero _)

def IsPlain.torus [NeZero d] (h : B.IsPlain) : PartialClassEmbedding.Torus X B.core where
  W := B.T.E
  x := ⟨B.T.z, let ⟨m, φ, e, _⟩ := h.chart 0; (e ▸ (X.chart m).x.val_isUnit φ).mul_eq_left.1 (by rw [← h.add, add_zero]), h.add⟩
  central w _ := (Apart.of_fixed fun g => (map_smul X.self.embed g _).symm.trans (congrArg _ (B.T.scalar g w))).commute
  mem w := let ⟨m, φ, e, _⟩ := h.chart w; ⟨_, (mk_mem_secs_iff_tendsto (z := fun _ => B.T.z w) (X.isConvex (isPolytope_unit φ))).2 fun _ v =>
    mem_map.2 (univ_mem' fun _ => e ▸ (X.chart m).variety.x_mem_sections (fun _ => le_rfl) (Model.sections_le_systems (isPolytope_unit φ) v))⟩
  const c := B.small_mem (B.const ⟨c, rfl⟩)
  even := B.copy_mem _ _
  pad := h.pad
  unit w {U ε} big p := by
    obtain ⟨⟨m, -, -, quot⟩, δ, z, clear⟩ := And.intro (h.chart w) (X.self.terms_cleared (Limit.Divisors.unit_mem (zero_mem _)) big.1 big.3 (half_pos p))
    obtain ⟨q, u, ⟨σ, sec, y, large, small, h⟩, mem⟩ := quot _ (Model.self_sections (X := X) m _ ▸ clear m 0 .zero fun x => by simpa using (mul_pos z (X.weak_pos x)).le)
    obtain ⟨⟨β, k, dvd⟩, γ, e : od σ = _⟩ := And.intro (mem_sup_ideal.1 (h _ ⟨q, rfl, rfl⟩)) (exists_move_eq TestsBoundedBy.odd σ)
    have near := (norm_le_of_dvd dvd).trans small
    refine ⟨ev (B.T.z w * q), B.copy_mem _ _ mem, od σ, ?_, β, zero_add U ▸ k, ?_, ?_⟩
    · simpa [mem_sup_ideal, sub_eq_zero, e] using Model.Over.IsCleared.copy_mem (y := 0) γ (Submodule.mem_sup_left sec)
    · have := (norm_sub_norm_le ..).trans near
      rw [rank_unit_mul ((u.map _).map _), norm_hom] at this; linarith
    grw [map_mul, show ev (B.T.z w) = _ from B.T.scalar .., map_mul, AddChar.coe_mk, mul_assoc, ← mul_sub, rank_mul_le_right, show X.self.embed (ev q) = ev _ from hom_move .., near]
    linarith
  twist := h.exists_twist

structure Flows.IsLabel (Φ : B.Flows) (g : ι → GL (Fin n) 𝔸) (π : P → P) (φ : X.F →ₒ X.F) : Prop extends X.Scales X φ π 1 where
  small (a) : φ (emb B.Ω _ a) = emb B.Ω _ a
  factor (i s) : φ (B.T.f i s) = B.T.f i (OpHom.ofFEmb (Sht.act _ (g i)) s)
  flow {t} : 0 < t → ∀ a, φ (Φ.hom t a) = Φ.hom t (φ a)
  bound : ∃ C ≥ 0, ∀ p, Limit.majorant (π p) ≤ C * Limit.majorant p

theorem Flows.core_mem (Φ : B.Flows) {t a} (p : 0 < t) : a ∈ B.core → Φ.hom t a ∈ B.core :=
  map_mem_field _ (by rintro _ (⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, a, rfl⟩); exacts [B.small_mem (Φ.small p a), Φ.factor p i a ▸ B.factor_mem _ _])

theorem _root_.FormsAsCovers.Summit.Model.Scales.secs {φ π t D D' s} (h : X.Scales X φ π t) (c : IsConvex D) (c' : IsConvex D') (le : ∀ p, t * D (π p) ≤ D' p) (m : s ∈ secs X D) :
    twice φ s ∈ secs X D' := by
  obtain ⟨s, rfl⟩ := mk₂_surjective s
  exact twice_mk φ s ▸ (mk_mem_secs_iff_tendsto c').2 (by simpa [Function.comp_def] using (h.systems c c' le).comp ((mk_mem_secs_iff_tendsto c).1 m))

theorem IsPlain.isCell [NeZero d] (h : B.IsPlain) {Φ : B.Flows} {Λ : Set (X.F →ₒ X.F)} (k : ∀ φ ∈ Λ, ∃ g π, Φ.IsLabel g π φ) : IsCell B.core (twice '' Λ) := by
  refine ⟨⟨h.torus⟩, h.tight, B.copy_mem, forall_mem_image.2 fun φ m s ⟨D, c, sec⟩ => ?_, fun c => forall_mem_image.2 fun φ m => ?_⟩ <;> obtain ⟨g, π, k⟩ := k φ m
  · obtain ⟨⟨C, z, bound⟩, M, le⟩ := And.intro k.bound (Limit.Divisors.exists_le c)
    have c' := Limit.Divisors.smul_mem (P := P) (mul_nonneg (abs_nonneg M) z) Limit.Divisors.majorant_mem
    refine ⟨_, c', k.secs c c' (fun p => ?_) sec⟩
    have := Limit.majorant_pos (π p)
    exact (one_mul _).trans_le ((le_of_abs_le (le _)).trans ((mul_le_mul (le_abs_self M) (bound p) this.le (abs_nonneg M)).trans_eq (mul_assoc ..).symm))
  exact (twice_mk φ fun _ => emb X.k _ c).trans (by rw [← B.tower, k.small]; rfl)

end Fibred
end FormsAsCovers.Summit.Diagonal.True
