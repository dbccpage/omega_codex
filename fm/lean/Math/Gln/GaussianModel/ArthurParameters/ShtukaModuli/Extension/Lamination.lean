import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Gluing
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Defs
import Gln.GaussianModel.Ramanujan.Laminations.Symbols.FreeEmbedding
import Gln.GaussianModel.Ramanujan.Laminations.Germs.Pullback

set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier.Extend
open RamanujanBound Variety Filter
variable {k : Type} [Field k] [IsAlgClosed k] [hp : Fact (ringChar k).Prime] {X : Variety k} [X.Projective]
  {Γ V : Type} [Group Γ] [AddCommGroup V] [Module k V] {C : X.Covering Γ} {I : Ideal X.A} [X.Homog I] (le : C.I ≤ I) {g : X.G} {j : ℕ}
  {M N B : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] [Ring B] [Algebra X.A B]
open Covering Symbols TensorProduct

instance [h : C.Small] : (C.shrink I le).Small := ⟨fun y γ => have ⟨T, a⟩ := h.out y γ; let U := T.restrict _ (isClosed_zeros I)
  ⟨⟨U.pts, And.right, U.closed, U.spec, U.unique⟩, fun x z l δ e => ⟨a x (le.trans z) l δ e, z⟩⟩⟩

def shrinkArrow : (C.shrink I le).Arrow C :=
  ⟨.id X, .id Γ, 1, (pow_one _).trans_le (Ideal.mul_le_inf.trans (inf_le_left.trans ((Ideal.map_id _).trans_le le))), by simp⟩

def res : C.Germs M →ₗ[X.A] (C.shrink I le).Germs M := (shrinkArrow le).pull (LinearMap.id : M →ₗ[X.A] M)

theorem res_toGerms (m : M) : res le (C.toGerms m) = (C.shrink I le).toGerms m := Arrow.pull_toGerms ..
theorem res_shift (γ) (φ : C.Germs M) : res le (C.shift γ φ) = (C.shrink I le).shift γ (res le φ) := rfl
theorem res_mul (φ ψ : C.Germs B) : res le (φ * ψ) = res le φ * res le ψ := (shrinkArrow le).pull_mul _ (fun _ _ => rfl) ..
theorem res_mapGerms (l : M →ₗ[X.A] N) (φ) : res le (C.mapGerms l φ) = (C.shrink I le).mapGerms l (res le φ) := 
  (shrinkArrow le).pull_mapGerms (LinearMap.id : M →ₗ[X.A] M) (LinearMap.id : N →ₗ[X.A] N) (u := l) (v := l) (fun _ => rfl) φ

theorem res_bind {σ : M →ₗ[X.A] C.Germs N} {τ : M →ₗ[X.A] _} (h : ∀ m, τ m = res le (σ m)) (φ) : res le (C.bind σ φ) = (C.shrink I le).bind τ (res le φ) :=
  (shrinkArrow le).pull_bind (LinearMap.id : M →ₗ[X.A] M) (LinearMap.id : N →ₗ[X.A] N) h φ

theorem res_subst {U : Type} [AddCommGroup U] [Module k U] (σ : U →ₗ[k] C.Germs (X.A ⊗[k] V)) (τ : U →ₗ[k] (C.shrink I le).Germs (X.A ⊗[k] V))
    (h : ∀ u, res le (σ u) = τ u) (φ) : res le (C.bind (σ.liftBaseChange X.A) φ) = (C.shrink I le).bind (τ.liftBaseChange X.A) (res le φ) := by
  refine res_bind le (fun x => ?_) φ
  induction x with
  | tmul a u => simp only [LinearMap.liftBaseChange_tmul, map_smul, h]
  | add _ _ a b => simp only [map_add, a, b]

abbrev up (q : Spot (C.shrink I le)) : Spot C := ⟨q.pt, q.sheet, le.trans q.mem, q.isMax⟩

theorem toGerms_near {q : Spot C} {m : M} : C.toGerms m ∈ q.near j ↔ m ∈ q.pt.near (q.pt.ideal ^ j • ⊤) :=
  ⟨fun h => Point.near_mono (Submodule.smul_mono_left (sup_le (Ideal.pow_right_mono q.mem j) le_rfl)) (Point.one_tmul_mem.1 (mem_near.1 h j)),
    fun h => mem_near.2 fun _ => Point.one_tmul_mem.2 (Point.near_mono (Submodule.smul_mono_left le_sup_right) h)⟩

theorem near_iff {q : Spot C} {s : X.Form} (ne : s.val ∉ q.pt.ideal) {φ} {r : M} (h : s.val • φ - C.toGerms r ∈ q.near j) (a : X.A) (m) :
    a • φ - C.toGerms m ∈ q.near j ↔ a • r - s.val • m ∈ q.pt.near (q.pt.ideal ^ j • ⊤) := by
  rw [← toGerms_near, ← Submodule.add_mem_iff_right _ (Submodule.smul_mem _ a h) (y := C.toGerms _),
    show _ + C.toGerms _ = s.val • (a • φ - C.toGerms m) by simp only [map_sub, map_smul]; module]
  exact ⟨Submodule.smul_mem _ _, near_cancel s.mem ne⟩

theorem fraction_near {q : Spot C} {M : X.Mod} {φ} (h : φ ∈ C.formal M g) {s : X.Form} {m} (d : m ∈ M.deg (g + s.deg))
    (e : (s.val • φ - C.toGerms m) q.pt j q.sheet = 0) : s.val • φ - C.toGerms m ∈ q.near j :=
  mem_near_of_germ (sub_mem (smul_mem_formal s.mem h (add_comm ..)) (toGerms_mem d)) (e ▸ zero_mem _)

theorem mapGerms_near (l : M →ₗ[X.A] N) {q : Spot C} {φ} (h : φ ∈ q.near j) : C.mapGerms l φ ∈ q.near j :=
  mem_near.2 fun n => Submodule.smul_top_le_comap_smul_top _ (l.lTensor _) (mem_near.1 h n)

theorem res_mem {M : X.Mod} {φ} (h : φ ∈ C.formal M g) : res le φ ∈ (C.shrink I le).formal M g := (shrinkArrow le).pull_mem (M' := M) (fun _ _ => id) h

theorem res_near {M : X.Mod} {φ} (h : φ ∈ C.formal M g) {q : Spot (C.shrink I le)} : res le φ ∈ q.near j ↔ φ ∈ (up le q).near j := by
  obtain ⟨s, ne, m, d, e⟩ := h q.pt j q.sheet
  replace e : (s.val • φ - C.toGerms m) q.pt j q.sheet = 0 := sub_eq_zero.2 e.apply
  have : res le (s.val • φ - C.toGerms m) q.pt j q.sheet = 0 :=
    (congrArg _ (show (s.val • φ - C.toGerms m) ((Map.id X).pt q.pt) (1 * j) q.sheet = 0 by rwa [Map.pt_id, one_mul])).trans 
      ((shrinkArrow le).pullAt q.pt j (LinearMap.id : M →ₗ[X.A] M)).map_zero
  rw [map_sub, map_smul, res_toGerms] at this
  simpa using (near_iff ne (fraction_near (res_mem le h) d this) 1 0).trans (near_iff (q := up le q) ne (fraction_near h d e) 1 0).symm

attribute [irreducible] res

namespace NestedBallCover
variable [C.Small] (H : NestedBallCover C (X.zeros I)) (nice : Nice C.Z)
include H nice

variable (V g j) in
theorem control (q : Spot C) : ∃ (r : Spot (C.shrink I le)) (i : ℕ), ∀ φ ∈ C.formal (X.const V) g, φ ∈ (up le r).near i → φ ∈ q.near j := by
  obtain ⟨P, ball, mem⟩ := H.cover _ q.mem 1
  refine H.linked P ball (fun y => ∀ q : Spot C, q.pt = y → ∀ j, ∃ (r : Spot (C.shrink I le)) (i : ℕ), ∀ φ ∈ C.formal (X.const V) g,
    φ ∈ (up le r).near i → φ ∈ q.near j) ?_ ?_ _ ⟨_, mem⟩ q.isMax q rfl j
  · rintro _ z - q rfl j
    exact ⟨⟨_, q.sheet, z.2, q.isMax⟩, j, fun _ _ => id⟩
  rintro x z y l _ l' max ih q rfl j
  replace z := P.base_subset z
  obtain ⟨n, deep⟩ := exists_pow_le_thick C.I j
  obtain ⟨δ, sheet⟩ := mul_right_surjective (C.move x q.pt) q.sheet
  let p : Spot C := ⟨y, δ * C.move x y, mem_zeros_of_le z l, max⟩
  obtain ⟨o, order⟩ := Symbols.exists_order (q := p) (n := n) (g := g) (V := V)
  refine (ih p rfl o).imp fun r => Exists.imp fun i ih φ h near => ?_
  obtain ⟨s, ne, m, d, e⟩ := h q.pt (n + j) q.sheet
  obtain ⟨t, ht, small⟩ := Point.one_tmul_eq_zero.1 ((e x z l' n le_self_add δ sheet).symm.trans
    (smul_eq_zero_of_right s.val (order φ h (ih φ h near) x z l n le_rfl δ rfl)))
  suffices m ∈ q.pt.near (q.pt.ideal ^ j • ⊤) by
    simpa using (near_iff ne (fraction_near h d (sub_eq_zero.2 (e.mono le_add_self).apply)) 1 0).2 (by simpa using this)
  rw [← (X.constBasis V).linearCombination_repr m]
  refine Submodule.sum_mem _ fun i _ => Point.map_near (near_of_cartier (n := j) (J := q.pt.ideal) (nice.2 _ q.mem) fun θ c => l' ?_)
    (.toSpanSingleton X.A _ (X.constBasis V i)) fun _ a => Point.le_near (Submodule.smul_mem_smul (thick_le_pow a) trivial)
  obtain ⟨u, eq⟩ := exists_mul_eq_pow t.val j
  have : t.val * (X.constBasis V).repr m i ∈ C.I ^ n := by simpa using Submodule.smul_top_le_comap_smul_top _ ((X.constBasis V).coord i) small
  have := z (c.mem_zero (deep (Ideal.mul_mem_left _ u this)))
  rw [← mul_assoc, eq, c] at this
  exact (x.isPrime.mem_or_mem this).resolve_left ht

theorem injective {φ ψ} (p : φ ∈ C.formal (X.const V) g) (q : ψ ∈ C.formal (X.const V) g) (e : res le φ = res le ψ) : φ = ψ :=
  eq_of_near p q fun r j => have ⟨_, _, h⟩ := H.control V le g j nice r; h _ (sub_mem p q) ((res_near le (sub_mem p q)).1 (by simp [e]))

variable (rad : X.vanishing C.Z = C.I)
include rad

theorem scalar {φ} (h : φ ∈ (C.shrink I le).formal X.O g) : ∃ ψ ∈ C.formal X.O g, ∀ (q : Spot (C.shrink I le)) j (a m : X.A),
    a • φ - (C.shrink I le).toGerms m ∈ q.near j → a • ψ - C.toGerms m ∈ (up le q).near j := by
  obtain ⟨f, L, jets⟩ := exists_jets h
  obtain ⟨f', L, same⟩ := H.extend nice (nice.mono (isClosed_zeros I) (zeros_anti le)) (zeros_anti le) (f := f) L
  refine (L.exists_germs nice rad).imp fun ψ => And.imp_right fun jets' q j a m near => ?_
  obtain ⟨⟨s, hs, r, p, i⟩, t, ht, r', p', i'⟩ := And.intro (jets q j) (jets' (up le q) j)
  have := Point.near_mono (T := q.pt.ideal ^ j • ⊤) (by simpa [vanishing] using thick_le_pow)
    ((nice.mono (Point.isMax_iff_isClosed.1 q.isMax) (Set.singleton_subset_iff.2 (le.trans q.mem))).near ((i.same ((same _).at q.mem)).compat i') q.pt)
  refine (near_iff ht p' a m).2 (Point.near_of_smul hs ?_)
  convert sub_mem (Submodule.smul_mem _ t.val ((near_iff hs p a m).1 near)) (Submodule.smul_mem _ a this) using 1
  simp only [smul_eq_mul]; ring

theorem surjective {φ} (h : φ ∈ (C.shrink I le).formal (X.const V) g) : ∃ ψ ∈ C.formal (X.const V) g, res le ψ = φ := by
  classical
  have this (i) : ∃ ψ ∈ C.formal (X.const V) g, ∀ (q : Spot (C.shrink I le)) j (a : X.A) m, a • φ - (C.shrink I le).toGerms m ∈ q.near j →
      a • ψ - C.toGerms ((X.constBasis V).repr m i • X.constBasis V i) ∈ (up le q).near j := by
    obtain ⟨ψ, mem, e⟩ := H.scalar le nice rad (mapGerms_hom_mem (N := X.O) ⟨(X.constBasis V).coord i, coord_mem i⟩ h)
    refine ⟨_, mapGerms_hom_mem (N := X.const V) ⟨.toSpanSingleton X.A _ (X.constBasis V i), (smul_constBasis_mem · i)⟩ mem, fun q j a m p => ?_⟩
    replace p := mapGerms_near ((X.constBasis V).coord i) p
    rw [map_sub, map_smul, mapGerms_toGerms] at p
    replace p := mapGerms_near (.toSpanSingleton X.A _ (X.constBasis V i)) (e q j _ _ p)
    rwa [map_sub, map_smul, mapGerms_toGerms] at p
  choose ψ mem jet using this
  have approx (q : Spot (C.shrink I le)) (j) : ∃ s : X.Form, s.val ∉ q.pt.ideal ∧ ∃ m ∈ (X.const V).deg (g + s.deg),
      s.val • φ - (C.shrink I le).toGerms m ∈ q.near j :=
    have ⟨s, ne, m, d, e⟩ := h q.pt j q.sheet; ⟨s, ne, m, d, fraction_near h d (sub_eq_zero.2 e.apply)⟩
  have (q : Spot C) (j) : ∃ F : Finset _, ∀ F' ⊇ F, ∑ i ∈ F', ψ i - ∑ i ∈ F, ψ i ∈ q.near j := by
    obtain ⟨r, n, c⟩ := H.control V le g j nice q
    obtain ⟨s, ne, m, -, e⟩ := approx r n
    refine ⟨((X.constBasis V).repr m).support, fun F sub => ?_⟩
    rw [← Finset.sum_sdiff_eq_sub sub]
    exact sum_mem fun i z => c _ (mem i) (near_cancel s.mem ne (by simpa [Finsupp.notMem_support_iff.1 (Finset.mem_sdiff.1 z).2] using jet i _ _ _ _ e))
  choose F tail using this
  obtain ⟨Ψ, formal, lim⟩ := exists_of_jets (g := g) (fun _ _ => 1) (fun q _ => q.pt.ideal.one_notMem) (fun q j => ∑ i ∈ F q j, ψ i) fun S =>
    ⟨_, Submodule.sum_mem _ (t := S.sup fun p => F p.1 p.2) fun i _ => mem i, fun q j m => by
      rw [Form.val_one, one_smul]; exact tail q j _ (S.le_sup (f := fun p => F p.1 p.2) m)⟩
  refine ⟨Ψ, formal, eq_of_near (res_mem le formal) h fun q j => ?_⟩
  obtain ⟨s, ne, m, d, e⟩ := approx q j
  have := (res_near le (q := q) (j := j) (sub_mem (smul_mem_formal s.mem formal (add_comm ..)) (toGerms_mem d))).2 <| by
    have p := sum_mem (t := F (up le q) j ∪ ((X.constBasis V).repr m).support) fun i _ => jet i _ _ _ _ e
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← map_sum, ← Finsupp.sum_of_support_subset _ Finset.subset_union_right
      (fun i a => a • X.constBasis V i) (by simp), ← Finsupp.linearCombination_apply, Module.Basis.linearCombination_repr] at p
    convert add_mem (Submodule.smul_mem _ s.val (sub_mem (lim (up le q) j) (tail _ j (_ ∪ ((X.constBasis V).repr m).support) Finset.subset_union_left))) p using 1
    rw [Form.val_one]; module
  rw [map_sub, map_smul, res_toGerms] at this
  exact near_cancel s.mem ne (by convert sub_mem this e using 1; module)

theorem equivariant {φ ψ γ} {l : V →ₗ[k] V} (m : φ ∈ C.formal (X.const V) g) (e : res le φ = ψ)
    (h : (C.shrink I le).shift γ ψ = (C.shrink I le).mapGerms (l.baseChange X.A) ψ) : C.shift γ φ = C.mapGerms (l.baseChange X.A) φ := by
  subst e
  exact H.injective le nice (shift_mem γ m) (mapGerms_const_mem l m) ((res_shift le γ φ).trans (h.trans (res_mapGerms le _ φ).symm))

set_option maxHeartbeats 800000 in
theorem lamination {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {p} {F : Fld p} (L : (C.shrink I le).Lamination 𝒞 F) :
    Nonempty (C.Lamination 𝒞 F) := by
  choose e mem eq using fun B => H.surjective le nice rad (L.e_mem B)
  refine ⟨⟨L.U, L.deg, e, mem, fun d => H.injective le nice (mem _) (add_mem (mem _) (mem _)) (by simp only [map_add, eq, L.e_sup d]),
    fun γ B => H.injective le nice (shift_mem γ (mem _)) (mem _) (by simp only [res_shift, eq, L.e_shift])⟩, L.c, L.c', L.frameDeg, L.c_ne, L.c'_ne,
    fun ι D o => ?_, fun ι D o => ?_⟩
  · obtain ⟨S⟩ := L.symbols ι D o
    choose σ m q using fun u => H.surjective le nice rad (S.σ_mem u)
    obtain ⟨τ, rfl⟩ : ∃ τ : L.U →ₗ[k] C.Germs (X.A ⊗[k] S.R), ⇑τ = σ := ⟨⟨⟨σ, fun _ _ => H.injective le nice (m _) (add_mem (m _) (m _)) (by simp only [map_add, q])⟩,
      fun c _ => H.injective le nice (m _) (Submodule.smul_mem _ c (m _)) (by simp only [LinearMap.map_smul_of_tower, q, RingHom.id_apply])⟩, rfl⟩
    refine ⟨S.toRandomOps, τ, m, fun γ u => H.equivariant le nice rad (m u) (q u) (S.σ_shift γ u), fun B =>
      H.injective le nice (subst_mem τ m (mem B)) (toGerms_mem (M := X.const _) (tmul_mem_constDeg (by simpa using L.c.mem) _)) ?_⟩
    exact (res_subst le τ S.σ q (e B)).trans (by rw [eq, S.σ_e, res_toGerms])
  obtain ⟨S, deg⟩ := L.label ι D o
  obtain ⟨⟨φ, a, p⟩, ψ, b, q⟩ := And.intro (H.surjective le nice rad S.frame_mem) (H.surjective le nice rad S.coord_mem)
  have const (s : X.Form) (r : S.R) := C.toGerms_mem (M := X.const _) (tmul_mem_constDeg s.mem r)
  refine ⟨⟨S.D', S.lies, S.T, S.R, S.ρ, S.ρ_algebraMap, S.col, S.rules, S.rank_col, S.g, S.g_col, φ, ψ, S.deg, a, b,
    fun γ => H.injective le nice (shift_mem γ a) (mul_mem_formal (const 1 _) a (zero_add _)) ?_,
    fun γ => H.injective le nice (shift_mem γ b) (mul_mem_formal b (const 1 _) (add_zero _)) ?_,
    H.injective le nice (mul_mem_formal a b (add_sub_cancel ..)) (const _ _) ?_, H.injective le nice (mul_mem_formal b a (sub_add_cancel ..)) (const _ _) ?_⟩, deg⟩
  · rw [res_shift, res_mul, res_toGerms, p, S.frame_shift]
  · rw [res_shift, res_mul, res_toGerms, q, S.coord_shift]
  · rw [res_mul, res_toGerms, p, q, S.frame_coord]
  · rw [res_mul, res_toGerms, p, q, S.coord_frame]

end NestedBallCover
end ArthurParameters.Carrier.Extend
