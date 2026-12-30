import Gln.GaussianModel.AllRanks.ModeratePlaces.SectionMeanPoles
import Gln.GaussianModel.AllRanks.Variety.LimitDimensions

noncomputable section

namespace Grand.Place

open GaussianFoundations.Laurent QuaternionForms Filter Topology MulOpposite Variety
open Submodule (span subset_span)

variable {K F L I E : Type} [OpField K] [OpField F] [Consts K F] [CField L] [AddCommGroup E] {U : Ultrafilter I} {κ : I → ℕ}

variable (K F U κ) in
def nulls : Ideal (I → F) where
  carrier := {z | Tendsto (fun i => κ i * excess K (κ i) {z i} ∅) U (𝓝 0)}
  zero_mem' := by simp [excess_eq_zero]
  add_mem' {z w} p q := squeeze_zero (fun _ => mul_nonneg (by simp) excess_nonneg) (fun i => by
    grw [← mul_add, ← excess_union, Pi.add_apply, excess_le_of_span (S' := {z i} ∪ {w i}) (T' := ∅)
      (Set.singleton_subset_iff.2 (add_mem (subset_span (by simp)) (subset_span (by simp)))) (by simp)]) (add_zero (0 : ℝ) ▸ Tendsto.add p q)
  smul_mem' b z p := squeeze_zero (fun _ => mul_nonneg (by simp) excess_nonneg)
    (fun i => mul_le_mul_of_nonneg_left (by simpa using excess_lmul (b i) {z i} ∅) (by simp)) p

variable (F) in
def coeff : (I → K) →+* I → F := (emb K F).toRingHom.compLeft I

@[simp] theorem coeff_apply (x : I → K) (i) : coeff F x i = emb K F (x i) := rfl

theorem nulls_mul {z : I → F} (n : z ∈ nulls K F U κ) (x : I → K) : z * coeff F x ∈ nulls K F U κ :=
  squeeze_zero (fun _ => mul_nonneg (by simp) excess_nonneg) (fun i => mul_le_mul_of_nonneg_left (excess_le_of_span
    (Set.singleton_subset_iff.2 (Submodule.mem_span_singleton.2 ⟨op (x i), rfl⟩)) (by simp)) (by simp)) n

theorem smul_nulls {z : I → F} (n : z ∈ nulls K F U κ) (g : 𝔖) : g • z ∈ nulls K F U κ :=
  Tendsto.congr (fun i => congrArg _ (by simpa using (excess_copy g {z i} ∅).symm)) n

theorem sub_apart_pi {c c' : I → F} {f : Frame} (p : c ⫫ f) (q : c' ⫫ f) : c - c' ⫫ f := (prod_apart.2 ⟨p, q⟩).of (by simp +contextual [smul_sub])

theorem fixed_of_frame {α : Type*} [MulAction 𝔖 α] {z : α} {f : Frame} {g : 𝔖} (l : Lies (Set.range f) z) (e : g • f = f) : g • z = z :=
  l.fixed (Set.forall_mem_range.2 fun n => congrArg (fun f : Frame => f n) e)

variable [Countable I]

theorem mk_copy (g : 𝔖) (c : I → F) : UltraPower.mk U (g • c) = g • UltraPower.mk U c := (UltraPower.smul_mk ..).symm

variable (K F L U) in
structure InPower where
  hom : L →ₒ UltraPower F U
  const {c : L} : c ∈ consts L → ∃ x : I → K, UltraPower.mk U (coeff F x) = hom c

structure Free (K F) [OpField K] [OpField F] [Consts K F] (U : Ultrafilter I) (κ : I → ℕ) where
  A : I → F
  frame : Frame
  lies : Lies (Set.range frame) A
  small (i) : κ i * ‖A i‖ ≤ 1
  free {x : I → K} : A * coeff F x ∈ nulls K F U κ ↔ UltraPower.mk U x = 0

namespace Free

variable (A : Free K F U κ) (j : InPower K F L U) {b : L} {c : I → F} {x y : I → K}

theorem mul_null (p : c ⫫ A.frame) (z : UltraPower.mk U c = 0) : c * A.A ∈ nulls K F U κ := by
  refine squeeze_zero (fun _ => mul_nonneg (by simp) excess_nonneg) (fun i => ?_) (by simpa [z] using UltraPower.tendsto_rank U c)
  grw [excess_le_norm (y := c i * A.A i) (by simp), (((A.lies.of_frame p).apply i).symm.apply i).symm.rank_mul, mul_left_comm, A.small, mul_one]

def Rel (b : L) (x y : UltraPower K U) : Prop := ∃ c x' y', c ⫫ A.frame ∧ UltraPower.mk U c = j.hom b ∧ UltraPower.mk U x' = x ∧ UltraPower.mk U y' = y ∧
  c * A.A * coeff F x' - A.A * coeff F y' ∈ nulls K F U κ

variable {A j} in
theorem Rel.null (r : A.Rel j b (UltraPower.mk U x) (UltraPower.mk U y)) (p : c ⫫ A.frame) (e : UltraPower.mk U c = j.hom b) :
    c * A.A * coeff F x - A.A * coeff F y ∈ nulls K F U κ := by
  obtain ⟨c', x', y', p', e', ex, ey, n⟩ := r
  convert add_mem (add_mem n (nulls_mul (A.mul_null (sub_apart_pi p p') (by simp [e, e'])) x))
    (sub_mem (Ideal.mul_mem_left _ c' ((A.free (x := x - x')).2 (by simp [ex]))) ((A.free (x := y - y')).2 (by simp [ey]))) using 1
  simp only [map_sub]; noncomm_ring

theorem exists_rep (p : b ⫫ A.frame) : ∃ c, UltraPower.mk U c = j.hom b ∧ c ⫫ A.frame :=
  p.exists_fresh (UltraPower.mk_surjective U _) fun g f c e => by rw [mk_copy, e, ← map_smul, f]

@[reducible] def stage : Stage L where
  K := UltraPower K U
  frame := A.frame
  Rel := A.Rel j
  one := ⟨1, 1, 1, .of_fixed (by simp [funext_iff]), by simp⟩
  zero p := let ⟨c, e, p⟩ := A.exists_rep j p; ⟨c, 0, 0, p, e, by simp⟩
  sub := by
    rintro b b' _ _ _ ⟨c, x, y, p, e, rfl, rfl, n⟩ r
    obtain ⟨c', -, y', p', e', -, rfl, -⟩ := id r
    exact ⟨c - c', x, y - y', sub_apart_pi p p', by simp [e, e'], rfl, by simp, by convert sub_mem n (r.null p' e') using 1; rw [map_sub]; noncomm_ring⟩
  mul := by
    rintro b b' _ _ _ r ⟨c', x, y, p', e', rfl, rfl, n⟩
    obtain ⟨c, -, z, p, e, -, rfl, -⟩ := id r
    exact ⟨c * c', x, z, (prod_apart.2 ⟨p, p'⟩).of (by simp +contextual [funext_iff]), by simp [e, e'], rfl, rfl, by
      convert add_mem (Ideal.mul_mem_left _ c n) (r.null p e) using 1; noncomm_ring⟩
  right := by
    rintro b _ _ ⟨c, x, y, p, e, rfl, rfl, n⟩ z
    obtain ⟨z, rfl⟩ := UltraPower.mk_surjective U z
    exact ⟨c, x * z, y * z, p, e, by simp, by simp, by simpa [sub_mul, mul_assoc] using nulls_mul n z⟩
  unique := by
    rintro _ _ ⟨c, x, y, p, e, -, rfl, n⟩
    exact A.free.1 (by simpa using sub_mem (nulls_mul (A.mul_null p (by simpa using e)) x) n)
  const {c} m p := by
    obtain ⟨x, e, p⟩ := p.exists_fresh (j.const m) fun g f x e => by rw [← f, map_smul j.hom, ← e, ← mk_copy]; congr 1; ext; simp
    have q : coeff F x ⫫ A.frame := p.of fun g f => funext fun i => by simpa using congrArg (emb K F) (congrFun f i)
    refine ⟨UltraPower.mk U x, p.of fun g f => by rw [← mk_copy, f], ?_, _, 1, x, q, e, by simp, rfl, ?_⟩
    · exact (tendsto_nhds_unique (UltraPower.tendsto_rank U x) (by simpa [e] using UltraPower.tendsto_rank U (coeff F x))).le
    · simp [show coeff F x * A.A = A.A * coeff F x from funext fun i => (((A.lies.of_frame q).apply i).symm.apply i).symm.commute]
  smul := by
    rintro g b _ _ f ⟨c, x, y, p, e, rfl, rfl, n⟩
    refine ⟨g • c, g • x, g • y, f ▸ p.smul g, by rw [mk_copy, e, map_smul], mk_copy .., mk_copy .., ?_⟩
    have e := fixed_of_frame A.lies f
    convert smul_nulls n g using 1; ext i; simp [smul_sub, show g • A.A i = A.A i from congrFun e i]

end Free

theorem exists_sections [GaussianFoundations.Unbounded (U : Filter I)] (j : InPower K F L U) {X : (Val E → ℝ) → Submodule (UltraPower K U)ᵐᵒᵖ (Variety.Ambient K F U κ)}
    {s : Set (Val E → ℝ)} {H} (count : s.Countable) (m : H ∈ s) (fg : ∀ P ∈ s, (X P).FG) (le : ∀ P ∈ s, X P ≤ X H) (one : Rk (X H) ⊥ = 1) (f' : Frame) :
    ∃ S : Sections L E, (∀ P ∈ s, S.Fixed P ∧ .ofReal ‖S.Γ P‖ = Rk (X P) ⊥) ∧
      (∀ P ∈ s, ∀ R ∈ s, ∀ R' ∈ s, X P ≤ X R ⊔ X R' → ∃ x y, S.Γ P = S.Γ R * x + S.Γ R' * y) ∧
      ∀ P ∈ s, ∀ R ∈ s, ∀ b c, UltraPower.mk U c = j.hom b →
        (∀ g : 𝔖, g • c ⫫ f' → ∀ ξ ∈ X P, UltraPower.mk U (g • c) • ξ ∈ X R) → S.Maps b P R := by
  obtain ⟨ξ, e⟩ := exists_eq_span (fg H m) Variety.Ambient.saturated_bot one.le
  let T : UltraPower K U →ₗ[(UltraPower K U)ᵐᵒᵖ] Variety.Ambient K F U κ := ⟨⟨(op · • ξ), by simp [add_smul]⟩, by simp [mul_smul]⟩
  have hT (x) : T x = op x • ξ := rfl
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun x z => by
    simpa [← e, one, rkOf] using Bezout.Rk_span_le (Y := ⊥) (show op x • ξ ∈ ⊥ from z)
  have (P : Val E → ℝ) : ∃ p : UltraPower K U, p * p = p ∧ (P ∈ s → (img p).map T = X P) := by
    by_cases m : P ∈ s
    swap; · exact ⟨0, by simp [m]⟩
    have k : ((X P).comap T).map T = X P := Submodule.map_comap_eq_self fun x n => (Submodule.mem_span_singleton.1 (e ▸ le P m n)).elim fun a e => ⟨a.unop, e⟩
    obtain ⟨p, i, e⟩ := saturated_iff_img.1 (saturated_iff_fg.2 (Submodule.fg_of_fg_map_injective T inj (k.symm ▸ fg P m)))
    exact ⟨p, i, fun _ => e ▸ k⟩
  choose Γ idem eq using this
  have mem {P} (m : P ∈ s) {η} : η ∈ X P ↔ ∃ x, T (Γ P * x) = η := by
    rw [← eq P m]; exact ⟨fun ⟨_, a, e⟩ => let ⟨x, k⟩ := mem_img.1 a; ⟨x, k ▸ e⟩, fun ⟨_, e⟩ => ⟨_, mem_img.2 (dvd_mul_right ..), e⟩⟩
  have gen {P} (m : P ∈ s) : T (Γ P) ∈ X P := (mem m).2 ⟨1, by simp⟩
  obtain ⟨z, rfl⟩ := Variety.Ambient.mk_surjective K U κ ξ
  let c (i) := cut K F (κ i)
  have null {w} : c * w ∈ nulls K F U κ ↔ Variety.Ambient.mk K U κ w = 0 := Variety.Ambient.mk_eq_zero.symm
  have := count.to_subtype
  obtain ⟨f, l⟩ := exists_frame (c * z, fun P : s => Γ P)
  let A : Free K F U κ := ⟨c * z, f, l.of fun _ => congrArg Prod.fst, fun i => by
      grw [Pi.mul_apply, rank_mul_le_left]; simpa [c] using mul_norm_cut_le (K := K) (n := κ i) (1 : F),
    fun {x} => by rw [mul_assoc, null, ← map_eq_zero_iff T inj, hT, Variety.Ambient.op_smul]; rfl⟩
  let S : Sections L E := ⟨A.stage j, Γ, idem⟩
  have fixed {P} (m : P ∈ s) : S.Fixed P := fun {g} e => congrArg (·.2 ⟨P, m⟩) (fixed_of_frame l e)
  refine ⟨S, fun P m => ⟨fixed m, ?_⟩, fun P p R r R' r' l => ?_, fun P p R r b w e maps => ?_⟩
  · rw [← eq P m, ← Submodule.map_bot T, Rk.map_eq inj, Rk_img]; rfl
  · obtain ⟨_, a, _, b, e⟩ := Submodule.mem_sup.1 (l (gen p))
    obtain ⟨x, rfl⟩ := (mem r).1 a
    obtain ⟨y, rfl⟩ := (mem r').1 b
    exact ⟨x, y, inj (e.symm.trans (map_add ..).symm)⟩
  let J := GaussianFoundations.TestsBoundedBy.even
  obtain ⟨V, cV, lV⟩ := exists_lies w
  obtain ⟨g, d⟩ := GaussianFoundations.Site.exists_disjoint cV (((Set.countable_range f).preimage J.injective).union (Set.countable_range f'))
  obtain ⟨d, d'⟩ := Set.disjoint_union_left.1 d
  obtain ⟨k, q⟩ := exists_move_eq J (g • w)
  have away : k • g • w ⫫ f := q ▸ apart_frame_iff.2 ((lies_move J (lV.image g)).mono (Set.image_subset_iff.2 d.subset_compl_left))
  have rep : UltraPower.mk U (k • g • w) = j.hom ((k * g) • b) := by simp only [mk_copy, e, map_smul, mul_smul]
  have term (i) : (k • g • w) i = ev ((g • w) i) := q ▸ map_move J (fun w : I → F => w i) (fun _ _ => rfl) _
  obtain ⟨y, h⟩ := (mem r).1 (maps g (apart_frame_iff.2 ((lV.image g).mono d'.subset_compl_left)) _ (gen p))
  refine .of (g := k * g) (y := y) (fixed p) (fixed r) (away.of fun g f => j.hom.injective (by rw [map_smul _ g, ← rep, ← mk_copy, f])) ?_
  obtain ⟨x', ex⟩ := UltraPower.mk_surjective U (Γ P)
  obtain ⟨y', ey⟩ := UltraPower.mk_surjective U (Γ R * y)
  rw [hT, hT, ← ex, ← ey, Variety.Ambient.op_smul, Variety.Ambient.op_smul, Variety.Ambient.mk_smul, eq_comm, ← sub_eq_zero, ← map_sub, ← null] at h
  refine ⟨_, x', y', away, rep, ex, ey, ?_⟩
  convert h using 1
  ext i
  simp only [A, Pi.mul_apply, Pi.sub_apply, term, coeff_apply, mul_sub, mul_assoc, c, fun s t u : F => (commute_evenEmbedding_oddEmbedding s t).left_comm u]

end Grand.Place
