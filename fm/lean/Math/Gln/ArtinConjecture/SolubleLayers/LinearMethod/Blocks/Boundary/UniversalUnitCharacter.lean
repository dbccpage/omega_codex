import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.SpectralNorms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.RadicialBoundaryPoint
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.ProjectiveModuleBases
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.InertiaComparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.PositiveTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VectorBundleRank
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Blk.BlockBoundary
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {Φ : weil K} {A : Fam K} {s : ℝ} {c : ℕ}
open Submodule
open scoped Classical

namespace Red
variable {χ : Kˣ →ₜ* A.Rˣ} (r : Red Φ χ A.δ)
include r
theorem near (h : Near c A.δ) : Near c χ :=
  StrictBoundaryNorm.near_map (f := .id _) h continuous_id fun u m => by rw [r.eq u (Pow.norm_of_sub_one m)]; rfl
theorem centre (h : HasCentre₂ A s) : HasCentre₂ (.mk χ) s := by
  simpa only [HasCentre₂, Grows, StrictBoundaryNorm.tOf_eq, r.eq _ (Pow.norm_of_sub_one StrictBoundaryNorm.gen_lt)] using h
theorem map {B : Fam K} {f : A.R →+* B.R} (hf) (e : ∀ u : Kˣ, ‖(u : K)‖ = 1 → f (A.δ u) = B.δ u) : Red Φ (push f hf χ) B.δ :=
  ⟨Units.ext (by simp [r.one]), fun u h => Units.ext (by rw [push_apply, r.eq u h, e u h])⟩
theorem unique (hΦ : IsFrob Φ) {χ'} (r' : Red Φ χ' A.δ) : χ = χ' := DFunLike.ext _ _ fun u => by
  obtain ⟨k, v, h, rfl⟩ := exists_split hΦ u; simp [r.one, r'.one, r.eq v h, r'.eq v h]
end Red

theorem Red.pos {R : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] {χ δ : Kˣ →ₜ* Rˣ} (r : Red Φ χ δ) {σ} (h : Pos δ σ) : Pos χ σ := by
  rwa [Pos, wt_congr ((LocalCharacterWeights.eventually_norm p K).mono r.eq)]

theorem compl {ρ : ContinuousWeilRep K A.R Unit} (h : Cut ρ s) (t) : IsCompl (pos ρ s t) (pos ρ s !t) := by cases t; exacts [h.isCompl.symm, h.isCompl]

theorem pos_far (A : Fam K) (n : ℕ) (t) : pos (ofChar A.δ) (-(2 * n : ℕ)) t = pos (ofChar A.δ) 0 t := by
  simpa [Int.bodd_two] using pos_add (ρ := ofChar A.δ) (s := 0) (t := t) (-(2 * n))

structure Base (Φ : weil K) extends Fam K where
  c : ℕ
  two : 2 ≤ c
  good : Good (StrictBoundaryNorm.gen K) c toFam
  gen : Gen (StrictBoundaryNorm.gen K) toFam
  one : δ (recip Φ) = 1
  lift : ∀ {A : Fam K}, Good (StrictBoundaryNorm.gen K) c A → A.δ (recip Φ) = 1 → ∃ f, Spec f δ A.δ ∧ ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1
  cut : ∀ {A : Fam K} [Nontrivial A.R] {s}, HasCentre₂ A s → Near c A.δ → Cut (ofChar A.δ) s
  proj : ∃ (n : ℕ) (x : Fin n → H δ) (φ : Fin n → H δ →ₗ[R] R), ∀ m, ∑ i, φ i m • x i = m
  bc : ∀ {A : Fam K} {f} (k : Spec f δ A.δ), IsBC k.map

theorem spec_one {B : Fam K} {f} (k : Spec f A.δ B.δ) {u} (h : A.δ u = 1) : B.δ u = 1 := Units.ext (by rw [← k.eq, h]; exact map_one f)

theorem nonempty_base (hp : p ≠ 2) (hΦ : IsFrob Φ) : Nonempty (Base Φ) := by
  obtain ⟨U, tip⟩ := StrictBoundaryNorm.near_and_centre_eq_of_strict (K := K) hp
  obtain ⟨c₁, cut⟩ := U.exists_cut hp; obtain ⟨c₂, model⟩ := U.exists_split_model hp
  obtain ⟨a, ha⟩ := tip c₁; obtain ⟨b, hb⟩ := tip c₂
  obtain ⟨c, la, lb, c2, c0⟩ : ∃ c, a ≤ c ∧ b ≤ c ∧ 2 ≤ c ∧ c ≠ 0 := ⟨a + b + 2, by omega⟩
  let ι := {A : Fam K // Good (StrictBoundaryNorm.gen K) c A ∧ A.δ (recip Φ) = 1}
  have : Nonempty ι := by
    obtain ⟨δ, -, n, -⟩ := exists_far (K := K) hp .one 0 c
    obtain ⟨χ, r⟩ := exists_red hΦ δ
    obtain ⟨B, e, g⟩ := exists_good (A := .mk χ) c0 (r.near (A := .mk δ) n)
    exact ⟨B, g, spec_one e.spec r.one⟩
  obtain ⟨S, f, sp, good, gen, ext, le⟩ := exists_univ (ι := ι) hp (cyc_gen K) (Nat.pos_of_ne_zero c0) Subtype.val (·.2.1) fun u => ⟨0, fun i => by
    obtain ⟨k, v, h, rfl⟩ := exists_split hΦ u; simpa [i.2.2] using i.2.1.unit v h⟩
  have := nontrivial_of_ne _ _ (norm_pos_iff.1 good.pos)
  obtain ⟨N, x, e, ee, h⟩ := model _ _ _ _ (hb (good.mono lb).strict).1
  have self := h _ _ _ (.refl _)
  simp only [Function.comp_def, Over.map_id] at self
  refine ⟨S, c, c2, good, gen, Units.ext (ext _ _ fun i => by simp [(sp i).eq, i.2.2]), fun {A} a b => ⟨_, sp ⟨A, a, b⟩, fun x l => ?_⟩,
    fun {A _ s} ct n => ?_, ⟨N, x, (exists_dual self).imp fun _ k => k.2 ee⟩, fun k => isBaseChange_of_presentation ee self (h _ _ _ k.over)⟩
  · simpa using (le x 0).1 (by simpa) ⟨A, a, b⟩
  obtain ⟨B, e, g⟩ := exists_good c0 n
  have := e.g.domain_nontrivial
  obtain ⟨near, eq⟩ := ha (g.mono la).strict
  have c := cut _ _ _ _ near
  rw [eq, StrictBoundaryNorm.ctr, ← size_gen hp] at c
  obtain ⟨_, -, a⟩ := ct.holder g.at e.spec.hom.cont (map_tOf e.spec)
  obtain ⟨_, -, b⟩ := g.at.holder ct e.inv.hom.cont (map_tOf e.inv)
  exact cut_of_retract c e.spec.over e.inv.over e.left a b

namespace Base
variable (S : Base Φ)

instance : Nontrivial S.R := nontrivial_of_ne _ _ (norm_pos_iff.1 S.good.pos)

theorem exists_spec (hΦ : IsFrob Φ) [Nontrivial A.R] (n : Near S.c A.δ) : ∃ χ f, Red Φ χ A.δ ∧ Spec f S.δ χ := by
  obtain ⟨χ, r⟩ := exists_red hΦ A.δ
  obtain ⟨B, e, g⟩ := exists_good (A := .mk χ) (Nat.ne_zero_of_lt S.two) (r.near n)
  obtain ⟨f, k, -⟩ := S.lift g (spec_one e.spec r.one)
  exact ⟨χ, _, r, e.inv.comp k⟩

theorem same (hΦ : IsFrob Φ) [Nontrivial A.R] (ct : HasCentre₂ A s) (n : Near S.c A.δ) {χ} (r : Red Φ χ A.δ) :
    ∃ E : H χ ≃ₗ[A.R] H A.δ, (∀ x y, Same Φ s x y ↔ E x = y) ∧ ∀ t, (pos (ofChar χ) s t).map E.toLinearMap = pos (ofChar A.δ) s t :=
  exists_same (S.cut (r.centre ct) (r.near n)) hΦ fun g => by ext; simp [r.eq _ ((norm_recip_eq (w := ofI g)).2 (by simp))]

def IsTransport₂ (A : Fam K) (m : H S.δ) (y : H A.δ) : Prop := ∀ {B : Fam K} {g} (k : Spec g A.δ B.δ) {s χ f} (l : Spec f S.δ χ),
  HasCentre₂ B s → Red Φ χ B.δ → Same Φ s (l.map m) (k.map y)

variable {S} in
theorem IsTransport₂.map {m y} (h : S.IsTransport₂ A m y) {B : Fam K} {g} (k : Spec g A.δ B.δ) : S.IsTransport₂ B m (k.map y) := by
  intro _ _ k' _ _ _ l a r
  rw [k'.map_map k (k'.comp k) fun _ => rfl]; exact h _ l a r

theorem existsUnique_is (hΦ : IsFrob Φ) [Nontrivial A.R] (n : Near S.c A.δ) (m) : ∃! y, S.IsTransport₂ A m y := by
  obtain ⟨B, e, g⟩ := exists_good (Nat.ne_zero_of_lt S.two) n
  have := e.g.domain_nontrivial
  obtain ⟨χ, f, r, l⟩ := S.exists_spec hΦ g.strict.near
  obtain ⟨E, hE, -⟩ := S.same hΦ g.at g.strict.near r
  refine ⟨e.inv.map (E (l.map m)), ?_, fun y h => ?_⟩
  · intro C _ k s χ' f' l' ct r'
    have k' := k.comp e.inv
    obtain rfl := r'.unique hΦ (r.map k'.hom.cont fun u _ => k'.eq u)
    obtain ⟨_, -, b⟩ := g.at.holder ct k'.hom.cont (map_tOf k')
    rw [k.map_map e.inv k' fun _ => rfl, ← (k'.hom.spec χ).map_map l l' (RingHom.congr_fun (S.gen.ext (B := .mk (push _ k'.hom.cont χ)) ((k'.hom.spec χ).comp l) l'))]
    exact ((hE _ _).2 rfl).map _ _ b
  · rw [(hE _ _).1 (h e.spec l g.at r), e.inv.map_map e.spec (.refl _) e.left, Spec.map_id]

theorem exists_unit {j} (h : 1 - j ∈ S.I) : ∀ᶠ c in atTop, ∀ {A : Fam K} [Nontrivial A.R] {f}, Spec f S.δ A.δ → Near c A.δ → IsUnit (f j) := by
  have : ∀ x ∈ S.I, ∀ a, ∀ᶠ c in atTop, ∀ (A : Fam K) f, Spec f S.δ A.δ → Good (StrictBoundaryNorm.gen K) c A → ‖f (a * x)‖ ≤ ‖A.t (StrictBoundaryNorm.gen K)‖ := fun x h => by
    induction h using span_induction with intro a
    | zero => exact .of_forall (by simp)
    | add _ _ _ _ h k => filter_upwards [h a, k a] with c h k A f l g; rw [mul_add, map_add]; exact add_le (h A f l g) (k A f l g)
    | smul b _ _ h => rw [smul_eq_mul, ← mul_assoc]; exact h _
    | mem x h =>
      obtain ⟨N, hN⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one S.good.scale.lt).mul_const a).norm.eventually_le_const (u := 1) (by simp)).exists
      filter_upwards [eventually_ge_atTop S.c, eventually_ge_atTop (N + 1)] with c c1 c2 A f l g
      obtain ⟨f', l', le⟩ := S.lift (g.mono c1) (spec_one l S.one)
      obtain rfl := S.gen.ext l l'
      have ft : ∀ u, f (S.t u) = A.t u := by simp [Fam.t, l.eq]
      have le := le _ hN
      rw [map_mul, map_pow, ft, StrictBoundaryNorm.scale_pow_mul g.scale, mul_comm] at le
      have : ‖f x‖ ≤ ‖A.t (StrictBoundaryNorm.gen K)‖ ^ (N + 1) := by
        obtain rfl | ⟨d, k, rfl⟩ := h
        · rw [map_natCast]; exact (g.mono c2).prime
        · rw [ft]; exact (g.mono c2).ker d k
      grw [map_mul, norm_mul_le, this, _root_.pow_succ, ← mul_assoc, le, one_mul]
  filter_upwards [this _ h 1, eventually_ne_atTop 0] with c h c0 A _ f l n
  obtain ⟨B, e, g⟩ := exists_good c0 n
  simpa [e.left] using (isUnit_one_sub_of_norm_lt_one ((h B _ (e.spec.comp l) g).trans_lt g.scale.lt)).map e.g

def part (t : Bool) : Submodule S.R (H S.δ) := pos (ofChar S.δ) (S.centre (StrictBoundaryNorm.gen K)) t

theorem part_compl (t) : IsCompl (S.part t) (S.part !t) := compl (S.cut S.good.at S.good.strict.near) t

theorem basis {ι : Type} [Fintype ι] [DecidableEq ι] {t} {j : S.R} {x : ι → S.part t} (h : IsChart j x) [Nontrivial A.R] (ct : HasCentre₂ A s) (n : Near S.c A.δ)
    {f} (l : Spec f S.δ A.δ) (u : IsUnit (f j)) :
    LinearIndependent A.R (fun i => l.map (x i)) ∧ span A.R (.range fun i => l.map (x i)) = pos (ofChar A.δ) s t := by
  obtain ⟨_, -, b⟩ := S.good.at.holder ct l.hom.cont (map_tOf l)
  have mem : ∀ t, ∀ m ∈ S.part t, l.map m ∈ pos (ofChar A.δ) s t := fun t m h => by have := l.over.map_pos b h; rwa [add_sub_cancel] at this
  exact h.basis (S.bc l) u (S.part_compl t) (compl (S.cut ct n) t) (mem _) (mem _)

variable (hp : p ≠ 2) (hΦ : IsFrob Φ) (F : Frame K)
include hp hΦ F

theorem rank {t r} {j : S.R} {x : Fin r → S.part t} (h : IsChart j x) {ζ : Kˣ} (hζ : IsOfFinOrder ζ) {z : Unr p} (ez : z.1 = ζ.1.1) {k : ℕ}
    (m : 1 - j ∈ Ideal.span {(S.δ ζ : S.R) - algebraMap _ S.R z ^ k} ⊔ S.I) : Fintype.card (cmType K t) = r := by
  obtain ⟨a, b, hb, eq⟩ := Ideal.mem_span_singleton_sup.1 m
  obtain ⟨c, u, le⟩ := ((S.exists_unit (j := 1 - b) (by simpa)).and (eventually_ge_atTop S.c)).exists
  obtain ⟨δ, n, near, lev, ps, val⟩ := exists_far hp hζ k c
  obtain ⟨χ, f, rd, l⟩ := S.exists_spec (A := .mk δ) hΦ (near.mono le)
  have ct := rd.centre (at_of_level hp lev); have near := rd.near near
  dsimp only at χ f rd
  have ps := fun σ => rd.pos (ps σ)
  obtain ⟨li, sp⟩ := S.basis h ct (near.mono le) l (by
    have : f (S.δ ζ - algebraMap _ S.R z ^ k) = 0 := by
      rw [map_sub, map_pow, l.eq, l.hom.comm, rd.eq ζ ((Units.coeHom K).isOfFinOrder hζ).norm_eq_one, val, ← ez]; exact sub_self _
    rw [show j = 1 - b - a * (S.δ ζ - algebraMap _ S.R z ^ k) by linear_combination eq, map_sub, map_mul, this, mul_zero, sub_zero]
    exact u (A := .mk χ) l near)
  have av := (near.mono (S.two.trans le)).avoids
  obtain ⟨e, he⟩ := F.exists_basis_exp hp ps (fun m _ => (av m).2) fun m => (av m).1
  have mem : ∀ {σ t}, side σ = t → e σ ∈ pos (ofChar χ) (-(2 * n : ℕ)) t := by
    rintro σ _ rfl; rw [he]; exact (pos_far (.mk χ) n _).ge (F.exp_mem_pos hp (ps σ))
  have := eq_of_compl (X := span ℂ_[p] (.range (e ∘ (Subtype.val : cmType K t → _)))) (compl (S.cut ct (near.mono le)) t)
    (span_le.2 (Set.range_subset_iff.2 fun σ => mem (Finset.mem_filter.1 σ.2).2)) (e.span_eq.ge.trans (span_le.2 (Set.range_subset_iff.2 fun σ =>
      ((side σ).eq_or_eq_not t).elim (fun h => mem_sup_left (subset_span ⟨⟨σ, by simpa [cmType]⟩, rfl⟩)) fun h => mem_sup_right (mem h))))
  rw [← finrank_span_eq_card (e.linearIndependent.comp (Subtype.val : cmType K t → _) Subtype.val_injective), this, ← sp]
  exact (finrank_span_eq_card (R := ℂ_[p]) li).trans (Fintype.card_fin r)

theorem exists_free (t) : ∃ (j : S.R) (x : cmType K t → S.part t), IsChart j x ∧ 1 - j ∈ S.I := by
  obtain ⟨ζ, f, f0, eζ, dec⟩ := exists_zeta K
  have fin := isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.sub_pos_of_lt (Nat.one_lt_pow f0.ne' (Fact.out : p.Prime).one_lt), eζ⟩
  obtain ⟨z, ez⟩ : ∃ z : Unr p, z.1 = ζ.1.1 := ⟨⟨_, Algebra.subset_adjoin ⟨f, f0, by
    have : ζ ^ p ^ f = ζ := by rw [← pow_sub_one_mul (NeZero.ne _), eζ, one_mul]
    simpa using congrArg (·.1.1) this⟩⟩, rfl⟩
  have prim : IsPrimitiveRoot z (orderOf ζ) := by
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff, ez, IsPrimitiveRoot.coe_submonoidClass_iff, IsPrimitiveRoot.coe_units_iff]; exact .orderOf ζ
  have un : IsUnit (orderOf ζ : S.R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (orderOf_dvd_of_pow_eq_one eζ)) (by
    rw [Nat.cast_sub NeZero.one_le]
    simpa using (isUnit_one_sub_of_norm_lt_one ((norm_pow_le' _ f0).trans_lt (pow_lt_one₀ (norm_nonneg _) S.coef.norm_p f0.ne'))).neg)
  refine exists_glue (t := S.δ ζ) (F := .X ^ orderOf ζ - 1) (z := (algebraMap _ S.R z ^ ·)) (s := .range (orderOf ζ))
    (by simpa [Polynomial.map_prod] using congrArg (Polynomial.map (algebraMap _ S.R)) (X_pow_sub_C_eq_prod prim fin.orderOf_pos (one_pow _)))
    (by simp [← Units.val_pow_eq_pow_val, ← map_pow]) (by simpa [Polynomial.derivative_X_pow] using un.mul ((S.δ ζ).isUnit.pow _)) fun k => ?_
  have rk := fun r j x h => S.rank hp hΦ F (t := t) (r := r) (j := j) (x := x) h fin ez (k := k)
  have loc := unit_or hp (cyc_gen K) S.good S.gen (J := Ideal.span {(S.δ ζ : S.R) - algebraMap _ S.R z ^ k} ⊔ S.I) le_sup_right fun u => by
    obtain ⟨i, u, h, rfl⟩ := exists_split hΦ u
    obtain ⟨n, v, hv, rfl⟩ := dec u h
    exact ⟨(z ^ k) ^ n, v, hv, mem_sup_left (Ideal.mem_span_singleton.2 (by simpa [S.one, ← sub_mul] using sub_dvd_pow_sub_pow ..))⟩
  generalize Ideal.span {(S.δ ζ : S.R) - algebraMap _ S.R z ^ k} ⊔ S.I = J at rk loc ⊢
  obtain rfl | ne := eq_or_ne J ⊤; · exact ⟨0, 0, isChart_zero, trivial⟩
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have := IsLocalRing.of_isUnit_or_isUnit_one_sub_self loc
  obtain ⟨n, x, φ, h⟩ := S.proj
  obtain ⟨j, hj, r, x, ch⟩ := exists_chart (Ideal.comap (Ideal.Quotient.mk J) (IsLocalRing.maximalIdeal _)) (Ideal.one_notMem _)
    (x := fun i => projectionOnto _ _ (S.part_compl t) (x i)) (φ := fun i => φ i ∘ₗ (S.part t).subtype)
    fun m => by simpa using congrArg (projectionOnto _ _ (S.part_compl t)) (h m)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective.exists.1 (IsUnit.exists_left_inv (not_not.1 hj))
  have m : 1 - a * j ∈ J := Ideal.Quotient.eq.1 ha.symm
  exact ⟨_, _, (ch.mul a).equiv (Fintype.equivFinOfCardEq (rk _ _ _ (ch.mul a) m)), m⟩

theorem exists_basis : ∃ c ≥ S.c, ∃ m : Emb p K → H S.δ, ∀ {A : Fam K} [Nontrivial A.R] {s}, HasCentre₂ A s → Near c A.δ → ∀ {f} (l : Spec f S.δ A.δ) t,
    LinearIndepOn A.R (l.map ∘ m) (cmType K t) ∧ span A.R (l.map ∘ m '' cmType K t) = pos (ofChar A.δ) s t := by
  choose j x ch m using S.exists_free hp hΦ F
  obtain ⟨c, u, le⟩ := ((eventually_all.2 fun t => S.exists_unit (m t)).and (eventually_ge_atTop S.c)).exists
  obtain ⟨m, hm⟩ : ∃ m : Emb p K → H S.δ, ∀ t σ, x t σ = m σ := ⟨fun σ => x (side σ) ⟨σ, by simp [cmType]⟩, fun t ⟨σ, h⟩ => by
    obtain rfl := (Finset.mem_filter.1 h).2; rfl⟩
  refine ⟨c, le, m, fun ct n _ l t => ?_⟩
  have := S.basis (ch t) ct (n.mono le) l (u t l n)
  simp only [hm] at this
  rw [Set.image_eq_range]; exact this

end Base
end ArtinSoluble.L.Blk.BlockBoundary
