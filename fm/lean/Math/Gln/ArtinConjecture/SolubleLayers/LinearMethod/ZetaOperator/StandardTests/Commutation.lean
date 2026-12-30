import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTests.Equivariance
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Operator
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.StandardTests
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ cpt finitePlaceInclusion₂)
open C.Rec (Pole)
open Loc AdelicRules

section
variable {G I B C : Type} [Group G] [AddCommMonoid B] [AddCommMonoid C] {U : Subgroup G} {c : G → B} {s : Finset I} {y : I → G}
variable (U c s y) in
structure Reps : Prop where
  inj : Set.InjOn (fun i => (y i : G ⧸ U)) s
  all : ∀ x, c x ≠ 0 → ∃ i ∈ s, (y i : G ⧸ U) = x

theorem Reps.finsum (h : Reps U c s y) (F : G → C) (g : I → C) (z : ∀ x, c x = 0 → F x = 0) (e : ∀ i (u : U), F (y i * u) = g i) :
    ∑ᶠ x : G ⧸ U, F x.out = ∑ i ∈ s, g i := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := s.image fun i => (y i : G ⧸ U)) _ fun x n => by simpa using h.all _ (mt (z _) n), Finset.sum_image h.inj]
  exact Finset.sum_congr rfl fun i _ => by obtain ⟨u, k⟩ := QuotientGroup.mk_out_eq_mul U (y i); rw [k, e]

theorem Reps.single (h : Reps U c s y) (x : G) {g : I → B} (z : ∀ i, (y i)⁻¹ * x ∉ U → g i = 0) (e : ∀ i (u : U), y i * u = x → g i = c x) : ∑ i ∈ s, g i = c x := by
  simp only [← QuotientGroup.eq] at z
  obtain ⟨i, m, k⟩ | n := em (∃ i ∈ s, (y i : G ⧸ U) = x)
  · rw [Finset.sum_eq_single_of_mem i m fun j l n => z j fun e => n (h.inj l m (e.trans k.symm)), e i ⟨_, QuotientGroup.eq.1 k⟩ (by simp)]
  · rw [Not.imp_symm (h.all x) n, Finset.sum_eq_zero fun i m => z i fun e => n ⟨i, m, e⟩]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem Reps.compact (h : Reps U c s y) (k : IsCompact (U : Set G)) : HasCompactSupport c :=
  .of_support_subset_isCompact (s.isCompact_biUnion fun i _ => k.image (continuous_const_mul (y i))) fun x n => by simpa [QuotientGroup.eq] using h.all x n

theorem exists_reps (o : IsOpen (U : Set G)) (k : HasCompactSupport c) (f : G → G) (h : ∀ x, c x ≠ 0 → (f x)⁻¹ * x ∈ U) : ∃ s, Reps U c s f := by
  have := QuotientGroup.discreteTopology o
  simp only [← QuotientGroup.eq] at h
  obtain ⟨s, e, i⟩ := Set.exists_image_eq_and_injOn (Function.support c) fun x => (f x : G ⧸ U)
  have e := e.trans (Set.image_congr h)
  lift s to Finset G using Set.Finite.of_finite_image
    ((k.image (QuotientGroup.continuous_mk (N := U))).finite_of_discrete.subset (e.trans_subset (Set.image_mono subset_closure))) i
  exact ⟨s, i, fun x n => e.ge ⟨x, n, rfl⟩⟩
end

theorem sum_nebentypusIndicator_left_eq_right {M R B I : Type} [Monoid M] [CommRing R] [AddCommGroup B] [Module R B] {U : Subgroup Mˣ} (ϰ : U →* Rˣ) {c : Mˣ → B} {s s' : Finset I} {y}
    (a : Reps U c s y) (b : Reps U (c ·⁻¹) s' y) (f : M →* M) (fy : ∀ i, (y i).map f = y i) {x} (fx : f x = x)
    (e : ∀ (u : U) z, u.1.map f = u → c (z * u) = (ϰ u)⁻¹.val • c z ∧ c (z * u)⁻¹ = (ϰ u).val • c z⁻¹) :
    ∑ i ∈ s, ext0 (nebentypusIndicator U ϰ) ((y i)⁻¹.val * x) • c (y i) = ∑ i ∈ s', ext0 (nebentypusIndicator U ϰ) (x * (y i).val) • c (y i)⁻¹ := by
  obtain ⟨x, rfl⟩ | n := em (IsUnit x)
  · have fx : x.map f = x := Units.ext fx
    have z (x : Mˣ) (n : x ∉ U) := ext0_nebentypusIndicator_eq_zero ϰ (x := x) fun ⟨u, e⟩ => n (Units.ext e ▸ u.2)
    simp only [← Units.val_mul]
    rw [a.single x (fun i n => by rw [z _ n, zero_smul]) fun i u k => ?_,
      b.single x⁻¹ (fun i n => by rw [z _ fun m => n (by simpa using inv_mem m), zero_smul]) fun i u k => ?_, inv_inv]
    · rw [← k, (e u _ (by simp [eq_inv_mul_of_mul_eq k, fx, fy])).2, show x * y i = (u⁻¹ : U) by simp [eq_inv_mul_of_mul_eq k], ext0_nebentypusIndicator_val, ϰ.map_inv, inv_inv]
    · rw [← k, (e u _ (by simp [eq_inv_mul_of_mul_eq k, fx, fy])).1, inv_mul_cancel_left, ext0_nebentypusIndicator_val]
  · rw [Finset.sum_eq_zero fun i _ => ?_, Finset.sum_eq_zero fun i _ => ?_] <;> rw [ext0_nebentypusIndicator_eq_zero ϰ fun ⟨u, e⟩ => n (by simpa [e, -Units.isUnit] using u.1.isUnit), zero_smul]

variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} {R δ I : Type} [CommRing R] [Fintype δ] [DecidableEq δ]
  {𝔭 : Periods Q} {X : Frame Q K 𝒦} {L : Level K N R δ} {A : Aux p K} {ϰ : L.U →* Rˣ} {χ : (FiniteAdeles₈ K)ˣ →* R} {w : RamanujanSelberg.Pl K} {S : Set (RamanujanSelberg.Pl K)}

theorem cor_mul {c} (h : IsCor L L c) (u : L.U) (z) : c (z * u.1) = L.σ u⁻¹ * c z ∧ c (z * u.1)⁻¹ = c z⁻¹ * L.σ u :=
  ⟨by simpa using (h.eqv 1 u⁻¹ (z * u.1)).symm, by simpa using (h.eqv u 1 (z * u.1)⁻¹).symm⟩

theorem part_localEmbedding_eq_self (h : w ∈ S) (g : GL (Fin N) _) : part S (finitePlaceInclusion₂ w g) = finitePlaceInclusion₂ w g := by rw [← component_localEmbedding₃ g, localEmbedding_cpt_eq_part, part_part, Set.inter_singleton_of_mem h]
theorem part_localEmbedding_of_notMem (h : w ∉ S) (g : GL (Fin N) _) : part S (finitePlaceInclusion₂ w g) = 1 := by rw [← component_localEmbedding₃ g, localEmbedding_cpt_eq_part, part_part, Set.inter_singleton_of_notMem h, part_empty]
theorem localEmbedding_inv (g : GL (Fin N) _) : finitePlaceInclusion₂ w g⁻¹ = (finitePlaceInclusion₂ w g)⁻¹ := (MonoidHom.mk' (finitePlaceInclusion₂ w) localEmbedding_mul₅).map_inv g

section
variable (h : L.IsStd p S ϰ) (hw : w ∈ tame p K \ S)
include h hw
theorem exists_jF₀ {g} (m : g ∈ RamanujanSelberg.KO w N) : ∃ u : L.U, u.1 = finitePlaceInclusion₂ w g ∧ L.σ u = 1 := by
  obtain ⟨u, e, k⟩ := h.full (finitePlaceInclusion₂ w g) fun v => by
    obtain rfl | n := eq_or_ne v w
    exacts [by rwa [component_localEmbedding₃], by rw [cpt_jF_of_ne n]; exact one_mem _]
  rw [part_localEmbedding_eq_self hw] at e
  exact ⟨u, e, by rw [h.σ_eq u (by rw [e, part_localEmbedding_eq_self hw.1]), k]; exact one_smul _ _⟩

open Classical in
theorem exists_cor (y) : ∃ c, IsCor L L c ∧ (∀ η, L.IsCo η → hecke L.U c η = sph w y η) ∧ (∀ g, c (finitePlaceInclusion₂ w g) = (if MemDoubleCoset₃ (RamanujanSelberg.KO w N) g y then 1 else 0 : R) • 1) ∧
    Reps L.U c (orb y) (finitePlaceInclusion₂ w ·.out) ∧ Reps L.U (c ·⁻¹) (orb y⁻¹) (finitePlaceInclusion₂ w ·.out) := by
  obtain ⟨c, v, z⟩ : ∃ c : FiniteAdelicGeneralLinear₂ K N → Matrix δ δ R, (∀ x (u : L.U), u.1 = part {w}ᶜ x → c x = (if MemDoubleCoset₃ (RamanujanSelberg.KO w N) (cpt w x) y then 1 else 0 : R) • L.σ u⁻¹) ∧
      ∀ x, part {w}ᶜ x ∉ L.U → c x = 0 := by
    refine ⟨fun x => (if MemDoubleCoset₃ (RamanujanSelberg.KO w N) (cpt w x) y then 1 else 0 : R) • Function.extend Subtype.val (L.σ ·⁻¹) 0 (part {w}ᶜ x), fun x u e => ?_, fun x n => ?_⟩
    · simp only [← e, Subtype.val_injective.extend_apply]
    · exact (congrArg _ (Function.extend_val_apply' n)).trans (smul_zero _)
  have sp {x} (n : c x ≠ 0) : part {w}ᶜ x ∈ L.U ∧ MemDoubleCoset₃ (RamanujanSelberg.KO w N) (cpt w x) y :=
    have m := Not.imp_symm (z x) n
    ⟨m, by_contra fun d => n (by rw [v x ⟨_, m⟩ rfl, if_neg d, zero_smul])⟩
  have reps (c : FiniteAdelicGeneralLinear₂ K N → Matrix δ δ R) (y) (sp : ∀ x, c x ≠ 0 → part {w}ᶜ x ∈ L.U ∧ MemDoubleCoset₃ (RamanujanSelberg.KO w N) (cpt w x) y) : Reps L.U c (orb y) (finitePlaceInclusion₂ w ·.out) := by
    refine ⟨fun a _ b _ e => ?_, fun x n => ⟨_, mem_orb.2 (sp x n).2, ?_⟩⟩
    · have := h.le _ (QuotientGroup.eq.1 e) w
      rwa [← localEmbedding_inv, ← localEmbedding_mul₅, component_localEmbedding₃, ← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
    obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) (cpt w x)
    obtain ⟨u, k, -⟩ := exists_jF₀ h hw g.2
    rw [e, localEmbedding_mul₅, ← k, QuotientGroup.mk_mul_of_mem _ u.2, ← QuotientGroup.mk_mul_of_mem _ (sp x n).1, localEmbedding_cpt_eq_part, part_mul_compl]
  have j := fun g => v (finitePlaceInclusion₂ w g) 1 (part_localEmbedding_of_notMem (by simp) g).symm
  simp only [component_localEmbedding₃, inv_one, L.σ.map_one] at j
  have a := reps c y @sp
  obtain ⟨pt, coe_pt⟩ : ∃ pt : L.U → L.U, ∀ u, (pt u).1 = part {w}ᶜ u.1 := ⟨fun u => ⟨_, h.prod _ _ u.2⟩, fun _ => rfl⟩
  have C : IsCor L L c := by
    refine ⟨a.compact L.neat.compact, fun u u' x => ?_⟩
    have e : part {w}ᶜ (u.1 * x * u'.1) = (pt u).1 * part {w}ᶜ x * (pt u').1 := by simp only [MonoidHom.map_mul, coe_pt]
    have s (u : L.U) : L.σ u = L.σ (pt u) := by
      obtain ⟨v, e, k⟩ := exists_jF₀ h hw (h.le _ u.2 w)
      rw [← one_mul (L.σ (pt ..)), ← k, ← L.σ.map_mul]
      exact congrArg _ (Subtype.ext (by rw [Subgroup.coe_mul, e, coe_pt, localEmbedding_cpt_eq_part, part_mul_compl]))
    by_cases m : part {w}ᶜ x ∈ L.U
    · obtain ⟨q, hq⟩ : ∃ q : L.U, q.1 = part {w}ᶜ x := ⟨⟨_, m⟩, rfl⟩
      rw [← hq, ← Subgroup.coe_mul, ← Subgroup.coe_mul] at e
      rw [v x q hq, v _ _ e.symm, s u, s u', Matrix.mul_smul, Matrix.smul_mul, ← L.σ.map_mul, ← L.σ.map_mul]
      exact congrArg₂ _ (if_congr (MemDoubleCoset₃.iff ⟨_, h.le _ u.2 w, _, h.le _ u'.2 w, by simp only [MonoidHom.map_mul]⟩) rfl rfl) (congrArg _ (by group))
    · rw [z x m, z _ (by rwa [e, L.U.mul_mem_cancel_right (Subtype.prop _), L.U.mul_mem_cancel_left (Subtype.prop _)]), mul_zero, zero_mul]
  refine ⟨c, C, fun η m => funext₂ fun s x => ?_, j, a, reps _ _ fun x n => ?_⟩
  · rw [sph, finsum_mem_eq_finite_toFinset_sum _ (finite_orb y), hecke, a.finsum (fun g => η s (x * g) ᵥ* c g) (fun g => η s (x * finitePlaceInclusion₂ w g.out) ᵥ* c (finitePlaceInclusion₂ w g.out))
      (fun _ z => by rw [z, vecMul_zero]) fun g u => by
        rw [(cor_mul C u _).1, ← mul_assoc, m.right, vecMul_vecMul, ← mul_assoc, ← L.σ.map_mul, mul_inv_cancel, L.σ.map_one, one_mul]]
    exact Finset.sum_congr rfl fun g m => by rw [j, if_pos (memDoubleCoset_out_of_mem_orbit m), one_smul, vecMul_one]
  · simpa only [MonoidHom.map_inv, inv_inv] using (sp n).imp L.U.inv_mem MemDoubleCoset₃.inv

end

variable (h : L.IsStd p A.S ϰ)
include h

theorem isReg_sum [Algebra (Witt p) R] (s : Finset I) (r : I → R) (y : I → FiniteAdelicGeneralLinear₂ K N) : IsReg A.cut A.S fun x => ∑ i ∈ s, r i * A.fn ϰ ((y i).val * x) := by
  have t := fun i => (isReg h).translate (y i) 1
  simp only [Units.val_one, mul_one] at t
  choose C k m using fun i => (t i).compact
  refine ⟨A.finite, A.sub, lc_sum _ fun i => (t i).smooth.comp (r i * ·), fun x => Finset.sum_congr rfl fun i _ => congrArg _ ((t i).off_p x),
    ⟨_, s.isCompact_biUnion fun i _ => k i, fun x n => ?_⟩, fun x n => ?_, A.supp, A.q', A.notMem, fun v v0 => (IsKilledAway.sum (fun i => (fq A ϰ v0).left ?_ (r i) (y i)) s).kill⟩
  · obtain ⟨i, a, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    exact Set.mem_iUnion₂_of_mem a (m i x (right_ne_zero_of_mul n))
  · obtain ⟨i, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    exact (t i).unit x (right_ne_zero_of_mul n)
  · rintro a _ ⟨y, rfl⟩; exact ⟨a *ᵥ y, (mul_vecMulVec _ _ _).symm⟩

theorem comm [Algebra (Witt p) R] [Algebra (Z2 p) R] [TopologicalSpace R] [IsRing p R] (Z : Zeta F N 𝔭 X) {t : Pole p (Idx F N) → Matrix δ δ R}
    (ht : X.IsTest L L A.cut A.S χ (A.fn ϰ) t) {c} (hc : IsCor L L c) {s s' : Finset I} {y} (a : Reps L.U c s y) (b : Reps L.U (c ·⁻¹) s' y)
    (tm : ∀ i, part (tame p K)ᶜ (y i) = 1) {r r' : I → R} (hr : ∀ i, c (y i) = r i • 1) (hr' : ∀ i, c (y i)⁻¹ = r' i • 1)
    (e : ∀ x, ∑ i ∈ s, (χ (part A.Sᶜ (y i)⁻¹.det) * A.fn ϰ ((y i)⁻¹.val * x)) • c (y i) = ∑ i ∈ s', (χ (part A.Sᶜ (y i).det) * A.fn ϰ (x * (y i).val)) • c (y i)⁻¹) :
    NullHtpy L L fun η => hecke L.U c (Z.std A ϰ χ t η) - Z.std A ϰ χ t (hecke L.U c η) := by
  have reg := isReg_sum h s (fun i => r i * χ (part A.Sᶜ (y i)⁻¹.det)) (y ·)⁻¹
  have act (i u) : X.act (y i * u)⁻¹ 1 t = X.act u⁻¹ 1 t ∧ X.act 1 (y i * u) t = X.act 1 u t := by
    have e : part (tame p K)ᶜ (y i * u) = part (tame p K)ᶜ u := by rw [MonoidHom.map_mul, tm, one_mul]
    constructor <;> rw [Frame.act, Frame.act, ← X.mulMat_part]
    · rw [MonoidHom.map_inv, e, ← MonoidHom.map_inv, X.mulMat_part]
    · rw [e, X.mulMat_part]
  obtain ⟨D, H⟩ := Z.op_hecke ht hc reg ht.null fun x α => by
    have e := congrArg (· * t α) (e x)
    simp only [hr, hr', Finset.sum_mul, Matrix.smul_mul, Matrix.one_mul] at e
    refine ((b.finsum (fun y => (χ (part A.Sᶜ y.det) * A.fn ϰ (x * y.val)) • (c y⁻¹ * X.act 1 y t α)) _
      (fun _ z => by simp only [z, zero_mul, smul_zero]) fun i u => ?_).trans e.symm).trans ?_
    · have := ht.eqv 1 u (x * (y i).val) α
      simp only [act, (cor_mul hc u _).2, hr', Subgroup.coe_one, Units.val_one, one_mul, L.σ.map_one, mul_one, MonoidHom.map_mul, Units.val_mul, mul_assoc x,
        Matrix.smul_mul] at this ⊢
      linear_combination (norm := module) (r' i * χ (part A.Sᶜ (y i).det)) • this
    · rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun _ _ => by rw [Pi.inv_apply]; module
  have E := Z.hecke_op ht hc reg ht.null fun x α => by
    rw [Finset.sum_smul]
    refine a.finsum (fun y => (χ (part A.Sᶜ y⁻¹.det) * A.fn ϰ (y⁻¹.val * x)) • (X.act y⁻¹ 1 t α * c y)) _ (fun _ z => by simp only [z, mul_zero, smul_zero]) fun i u => ?_
    have := ht.eqv u⁻¹ 1 ((y i)⁻¹.val * x) α
    rw [(act i u).1, (cor_mul hc u _).1, hr, _root_.mul_inv_rev]
    simp only [Subgroup.coe_one, Subgroup.coe_inv, Units.val_one, one_mul, L.σ.map_one, mul_one, MonoidHom.map_mul, Units.val_mul, mul_assoc _ _ x,
      Matrix.mul_smul, Pi.inv_apply] at this ⊢
    linear_combination (norm := module) (r i * χ (part A.Sᶜ (y i)⁻¹.det)) • this
  refine ⟨-D, fun η m => ?_⟩
  obtain ⟨m, e⟩ := H η m
  refine ⟨⟨by simp [m.nil], by simp [m.left], fun u s a => by simp [m.right, neg_vecMul]⟩, ?_⟩
  have n (f : AdelicCochain K N R δ) : ArtinSoluble.Z.K.cob (-f) = -ArtinSoluble.Z.K.cob f := funext fun t => by
    induction t generalizing f with
    | nil => exact neg_zero.symm
    | cons a t ih => exact (congrArg (-f t - ·) (ih fun s => f (a :: s))).trans (neg_sub' _ _).symm
  rw [LinearMap.neg_apply, LinearMap.neg_apply, n, ← neg_add, ← e, neg_sub, ← E]

variable (hw : w ∈ tame p K \ A.S)
include hw

theorem exists_level_eq_localEmbedding {g} (m : g ∈ RamanujanSelberg.KO w N) : ∃ u : L.U, u.1 = finitePlaceInclusion₂ w g ∧ pt h A.S u = 1 ∧ L.σ u = 1 :=
  (exists_jF₀ h hw m).imp fun _ e => ⟨e.1, Subtype.ext (by rw [coe_pt, e.1]; exact part_localEmbedding_of_notMem hw.2 _), e.2⟩

theorem gelfand (y) (x : AdelicMatrix K N) : ∑ g ∈ orb y, A.fn ϰ ((finitePlaceInclusion₂ w g.out⁻¹).val * x) = ∑ g ∈ orb y⁻¹, A.fn ϰ (x * (finitePlaceInclusion₂ w g.out).val) := by
  obtain ⟨f, c, a, b⟩ : ∃ f : _ → AdelicMatrix K N, Continuous f ∧ (∀ z, (f z).map (AdelicRules.ev w) = z) ∧ ∀ v ≠ w, ∀ z, (f z).map (AdelicRules.ev v) = x.map (AdelicRules.ev v) :=
    ⟨fun z => x + (z - x.map (AdelicRules.ev w)).map (sg w), continuous_const.add ((continuous_sub_right _).matrix_map (continuous_adeleSingle₃ w)),
      fun z => by rw [ev_add, map_single_map_eval_self, add_sub_cancel], fun v n z => by rw [ev_add, map_single_map_eval_of_ne n, add_zero]⟩
  obtain ⟨e, l, r⟩ : f (x.map (AdelicRules.ev w)) = x ∧ (∀ (g : GL (Fin N) _) (z : Matrix (Fin N) (Fin N) (w.adicCompletion K)), f (g.val * z) = (finitePlaceInclusion₂ w g).val * f z) ∧
      ∀ (g : GL (Fin N) _) (z : Matrix (Fin N) (Fin N) (w.adicCompletion K)), f (z * g.val) = f z * (finitePlaceInclusion₂ w g).val := by
    refine ⟨?_, fun g z => ?_, fun g z => ?_⟩ <;> refine mat_ext fun v => ?_ <;> obtain rfl | n := eq_or_ne v w <;>
      first | (simp only [a, Matrix.map_mul, ← val_cpt, component_localEmbedding₃]; done) | simp only [b v n, Matrix.map_mul, ← val_cpt, cpt_jF_of_ne n, Units.val_one, one_mul, mul_one]
  have B : IsBiInvariant fun z => A.fn ϰ (f z) := by
    refine ⟨(IsLocallyConstant.mul (isLocallyConstant_ext0_nebentypusIndicator ϰ L.neat.isOpen L.neat.compact h.smooth _ (continuous_adelicProj₂ A.S) (fun x => by rw [adelicProj_adelicProj, Set.inter_self])
      (tendsto_proj_of_finite A.finite)) outside_smooth).comp_continuous c, fun g m z => ?_, fun g m z => ?_⟩ <;> obtain ⟨u, e, k, -⟩ := exists_level_eq_localEmbedding h hw m <;>
      simp only [l, r, ← e, fn_left h, fn_right h, k, ϰ.map_one, inv_one, Units.val_one, one_mul]
  simpa only [T, l, r, e] using B.gelfand y (x.map (AdelicRules.ev w))

end ArtinSoluble.L.Op.StandardTests
