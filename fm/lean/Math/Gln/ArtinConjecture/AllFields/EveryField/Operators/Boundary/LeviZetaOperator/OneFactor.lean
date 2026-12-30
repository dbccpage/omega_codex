import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaPairing
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ZetaCoefficients.WeakHypothesis
import Gln.ArtinConjecture.AllFields.EveryField.Operators.FaceDefs
import Gln.ArtinConjecture.AllFields.Chains.CorrespondenceProduct
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.Bd.Lev
open Ch ArtinAllFields.Cx Lc Filter Function Topology
open Box (firstComponents secondComponents)
open Kron (IsTest IsDist)
attribute [-simp] Matrix.coe_units_inv
variable {p N n n' : ℕ} [Fact p.Prime] {K R W V ι ι' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup V] [Module R V] [Fintype ι] [Fintype ι']

namespace OneFactor
open _root_.ArtinAllFields.Cx.Tr
open _root_.ArtinAllFields.Cx.ZetaPairing hiding pull pair_mem isPairing zeta_eq
variable (X : Side p K) {S T : Set (Pl K)} {χ : Kˣ →* R} {π : Submodule R (GA K N → W)} {f : GA K N → W} {A : Set (Pos K)} [NeZero N] {c : Ker N N K R} {la : (Af K)ˣ → R}

variable (S χ π A) in
theorem isCocycle_zetaShape_correspondence : (X.shapeCorrespondence (X.zetaShape N S S χ) A (coef T (cong p K N) π)).Valid ∧ ∀ {g c}, (X.site' (X.zetaShape N S S χ)).IsCocycle g c →
    (X.shapeCorrespondence (X.zetaShape N S S χ) A (coef T (cong p K N) π)).IsCocycle (X.sys (coef T (cong p K N) π) A) Prod.fst forget g (push c) := by
  have o : X.IsOver (X.zetaShape N S S χ) (coef T (cong p K N) π) (X.sys (coef T (cong p K N) π) A) (.id _) id (X.sys (coef T (cong p K N) π) A) :=
    ⟨isShape_z X S S χ, X.valid_sys, X.valid_sys, fun _ _ => rfl, rfl, rfl, fun _ _ m => BorelIwasawa.coef_left m _⟩
  simpa only [Side.correspondenceSystemOf_sys, Side.shapeCorrespondenceOver, Prod.map_id, List.map_id] using! And.intro o.valid fun {g c} => o.isCocycle (g := g) (c := c)

section
variable (S χ la A) in
def pull (𝒮 : Submodule R (GA K N → W)) := Sys.pairing ((scal N X S).sys (fib K N N) (X.sys 𝒮 A)) (X.sys 𝒮 A) (X.shapeCorrespondence (X.zetaShape N S S χ) A 𝒮) (pair X S la)
  ((scal N X S).lift _ _ (dimX K N) (X.fund N N) Vx.g · 1)

variable {X} (h : IsZData p S χ (cong p K N) (cong p K N) stdTest la) (le : T ⊆ S) (hA : X.IsSupp S A)
include h le hA

theorem pair_mem (m : f ∈ coef T (cong p K N) π) {ψ} (k : ψ ∈ (scal N X S).fns R) : pair X S la f ψ ∈ schwartzTensorOn (invOn N S) (coef T (cong p K N) π) := by
  obtain ⟨π, e⟩ := exists_coef (π := π) le h.lev.finite h.lv₁
  obtain ⟨U, lv, big, inv⟩ := exists_level X k
  have e' : coef S U π = coef S (cong p K N) π := le_antisymm
    (fun f m => ⟨m.1, fun u k a => by simpa [part_part] using m.2.1 _ (big u k) a, m.2.2⟩) fun f m => ⟨m.1, fun u k => m.2.1 u (lv.le k), m.2.2⟩
  have t := IsZData.isTransfer (U₁ := U) (π := π) X { h with lv₁ := lv, inv := fun u m => h.inv u (lv.le m) } subset_rfl hA
  have := QuotientGroup.discreteTopology lv.isOpen
  have fin := (k.2.1.isCompact.image (QuotientGroup.continuous_mk (N := U))).finite_of_discrete
  rw [e, ← e']
  convert Submodule.sum_smul_mem _ (t := fin.toFinset) (fun x => ψ x.out) fun x _ => t.sub [.plain 1] (by simp) f (e.le m) [x.out • (U : Set (GA K N))]
  · rfl
  ext z
  by_cases n : X.zetaKernel S (cong p K N) stdTest la f z = 0; simp [mulAt_apply, Set.indicator, n]
  obtain ⟨g, r⟩ := rel_of_ne X n
  have l : X.zetaLattice S U (.plain 1) z = pt S z • (U : Set (GA K N)) := by simpa [pt_eq r] using r.zetaLattice_eq_smul (U := U) X (.plain 1) z.1
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U (pt S z)
  simp only [mulAt_apply, Finset.sum_apply, Pi.smul_apply, Set.indicator, Set.mem_setOf_eq, List.map_cons, List.map_nil, List.singleton_inj, l, leftCoset_eq_iff,
    ← QuotientGroup.eq, QuotientGroup.out_eq', smul_ite, smul_zero, Finset.sum_ite_eq, e, inv _ u.2]
  by_cases n : ψ (pt S z) = 0; simp [n]
  rw [if_pos (fin.mem_toFinset.2 ⟨_, subset_closure n, rfl⟩)]

variable (π)

theorem isPairing : Sys.IsPairing ((scal N X S).sys (fib K N N) (X.sys (coef T (cong p K N) π) A)) (X.sys (coef T (cong p K N) π) A)
    (X.shapeCorrespondence (X.zetaShape N S S χ) A (coef T (cong p K N) π)) (pair X S la) := by
  obtain ⟨π, e⟩ := exists_coef (π := π) le h.lev.finite h.lv₁
  rw [e]
  have t := h.isTransfer X (π := π) subset_rfl hA
  refine ⟨Scal.valid _ Cut.valid_fib t.base, t.base, (isCocycle_zetaShape_correspondence X S χ _ A).1, rfl, fun _ _ => rfl,
    fun s n => ⟨fun a i b j => by rw [pair, (t.lin s n).add a i b j, map_add], fun r a i => by rw [pair, (t.lin s n).smul r a i, map_smul]⟩,
    fun γ s _ b m r ψ _ => funext fun z => ?_, fun s b r ψ m _ _ k => pair_mem h subset_rfl hA m ((Scal.mem_sub _).1 k).1, fun s b r ψ m n o k nu z hz => ?_⟩
  · rw [mulAt_apply, ← t.eqv γ.1 γ.2 default b m]
    show ψ _ • (_ : R) • X.zetaKernel _ _ _ _ b (X.mv γ⁻¹ z) = (_ : R) • ψ (pt S (X.mv γ⁻¹ z)) • X.zetaKernel _ _ _ _ b (X.mv γ⁻¹ z)
    by_cases n : X.zetaKernel S (cong p K N) stdTest la b (X.mv γ⁻¹ z) = 0; simp [n]
    rw [pt_mv X (rel_of_ne X n).choose_spec]; exact smul_comm ..
  by_cases e : ψ = 0; simp [e]
  have := t.isPull.null s b m (s.map (X.zetaLattice S (cong p K N) · z)) r n (((Scal.mem_sub _).1 k).2 e) (List.forall_mem_map.2 o)
    (nu.imp_left ((Scal.mem_null _).1 · e)) z (by simpa only [Prod.map_id, List.map_id] using hz)
  rw [Set.indicator_of_mem (by rfl)] at this
  exact Submodule.smul_mem _ _ this

theorem zeta_eq (hc : (X.site' (X.zetaShape N S S χ)).IsCocycle (dimX K N) c) : X.zeta S c la (X.sys (coef T (cong p K N) π) A) = Sys.cap _ _ forget (dimX K N) (push c) ∘ₗ pull X S χ A la _ := Box.desc_eq fun s f m => by
  have P := isPairing π h le hA
  refine Eq.symm (.trans ?_ (Scal.desc_pairing _ (X.isFund N N) (framed X) P
    (e := pt S) (k := X.zetaKernel S (cong p K N) stdTest la) (ℓ' := X.zetaLattice S (cong p K N)) (fun _ _ _ => rfl) (by ext; simp [Side.zetaKernel])
    (fun b z j n => zetaLattice_cong_eq X (rel_of_ne X n).choose_spec j) (((isCocycle_zetaShape_correspondence X S χ π A).2 hc).isCo P.valid P.base (Sys.isCo_of _)) m).symm)
  simp only [Side.zetaCo, Side.transfer, Prod.map_id, List.map_id]

end

variable (N) in
theorem data (lev : IsLev p S) (nil : IsNilpotent (p : R)) (h : IsTwFn S χ la) (X : Side p K) : IsZData p S χ (cong p K N) (cong p K N) stdTest la :=
  (IsZeta.toZ' (X := X) (c := 0) { lev, nil, cls := h, ker := ⟨⟨rfl, fun _ _ => .zero, by simp, by simp⟩, by simp, by simp⟩ }).1

theorem twFn_one : IsTwFn S (1 : Kˣ →* R) 1 := ⟨.const _, by simp, by simp⟩

variable (S) (o : GA K N) (z : Pt N N K)

def src : GA K N := mix S ((pt S z)⁻¹ * z.1, o)
variable (R) in
def zetaKernelWeight : R := if ∃ g, Tr.Rel S z.2 g then Tr.wt X S stdTest 1 z.1 z.2 (src S o z) else 0
def cl (x : GA K N) : (Af K)ˣ := X.cls x / X.cls (part Sᶜ o)

theorem cls_src : X.cls z.1 / X.cls (src S o z) = cl X S o (pt S z) := by
  rw [cl, div_eq_div_iff_mul_eq_mul, ← map_mul, ← map_mul]
  exact congrArg _ ((Tr.eq_iff S).2 (by simp [src, pt, part_part]))

variable {S z} {g : GA K N}

theorem src_eq (r : Tr.Rel S z.2 g) : src S o z = mix S (g * z.1, o) := (Tr.eq_iff S).2 (by simp [src, pt_eq r])

theorem zker_eq_sum_wgt_smul (h : IsZData p S χ (cong p K N) (cong p K N) stdTest la) (inv : ∀ u ∈ cong p K N, ∀ a, f (a * part Sᶜ u) = f a) {o : ι → _}
    (r : Reps S (cong p K N) o f) (z) : X.zetaKernel S (cong p K N) stdTest la f z = ∑ i, zetaKernelWeight R X S (o i) z • la (cl X S (o i) (pt S z)) • f (src S (o i) z) := by
  by_cases e : ∃ g, Tr.Rel S z.2 g
  · have ⟨g, k⟩ := e
    have := zker_mul_eq_sum_over_lattice X h inv r k (one_mem _) (a := z.1)
    simp only [map_one, mul_one, ← src_eq _ k] at this
    refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [zetaKernelWeight, if_pos e, Tr.wt, cls_src, Pi.one_apply]; module
  · exact (zker_eq_zero_of_not_rel X e).trans (by simp [zetaKernelWeight, e])

theorem coef_comp (m : f ∈ coef S (cong p K N) π) (φ : W → V) (z : φ 0 = 0) : (fun a => φ (f a)) ∈ coef (R := R) S (cong p K N) ⊤ :=
  ⟨fun _ => trivial, fun u k a => congrArg φ (m.2.1 u k a), m.2.2.1.mono fun _ e a => congrArg φ (e a),
    m.2.2.2.imp fun _ h => ⟨h.1, fun a n => (congrArg φ (h.2 a n)).trans z⟩⟩

variable (N K R) in
def consts : Submodule R (GA K N → R) := LinearMap.range (LinearMap.const (M₂ := R))

theorem const_eq {u} (m : u ∈ coef S (cong p K N) (consts N K R)) (le : T ⊆ S) (x a) : u (x * part T a) = u x := by
  obtain ⟨_, e⟩ := m.1 x
  simpa [part_part, Set.inter_eq_right.2 le, Set.inter_eq_left.2 le] using (congrFun e (part T a)).symm.trans (congrFun e 1)

theorem mul_wgt_mem_testsOn (lev : IsLev p S) (nil : IsNilpotent (p : R)) {ψ} (k : ψ ∈ (scal N X S).fns R) :
    (fun z => ψ (pt S z) * zetaKernelWeight R X S o z) ∈ schwartzTensorOn (invOn N S) (coef S (cong p K N) (consts N K R)) := by
  have m : (fun a => if a ∈ off S (cong p K N) then 1 else 0) ∈ coef S (cong p K N) (consts N K R) := by
    refine ⟨fun x => ?_, fun u hu a => ?_, ?_, _, isCompact_cong (p := p), fun a n => if_neg n⟩
    · simp only [mul_mem_cancel_right (part_mem_off subset_rfl)]; exact ⟨_, rfl⟩
    · simp [mem_off, part_part, mul_mem_cancel_right (part_mem_cong Sᶜ hu)]
    · filter_upwards [(isOpen_off (S := S) (isLv_congruence_group (p := p))).mem_nhds (one_mem _)] with x hx a
      simp [(off S (cong p K N)).mul_mem_cancel_left hx]
  have h := data N lev nil twFn_one X
  replace m := BorelIwasawa.coef_left m o⁻¹
  convert pair_mem (A := ∅) h subset_rfl (fun _ => False.elim) m k using 1
  ext z
  rw [mulAt_apply, zker_eq_sum_wgt_smul X h m.2.1 (o := fun _ : Unit => o) ⟨by simp, by simp +contextual⟩]
  simp [src, mem_off]

theorem mv_terms (γ z) : zetaKernelWeight R X S (X.emb γ.2 * o) (X.mv γ z) = X.orientationGenerator R (X.emb γ.1) (X.emb γ.2) * zetaKernelWeight R X S o z ∧ (zetaKernelWeight R X S o z = 0 ∨
    src S (X.emb γ.2 * o) (X.mv γ z) = X.emb γ.2 * src S o z ∧ cl X S (X.emb γ.2 * o) (pt S (X.mv γ z)) = cl X S o (pt S z) * princ (γ.1.det / γ.2.det)) := by
  obtain n | ⟨g, r⟩ := em' (∃ g, Tr.Rel S z.2 g)
  · rw [zetaKernelWeight, if_neg fun ⟨g, hg⟩ => n ⟨_, by simpa only [Side.mv, ← mvMat_mul, inv_mul_cancel, mvMat_one] using hg.mv X γ⁻¹⟩]
    simp [zetaKernelWeight, n]
  have e : src S (X.emb γ.2 * o) (X.mv γ z) = X.emb γ.2 * src S o z := by
    rw [src_eq o r, src_eq (z := X.mv γ z) _ (r.mv X γ), Tr.eq_iff S]; simp [Side.mv, mul_assoc]
  refine ⟨?_, .inr ⟨e, ?_⟩⟩
  · rw [zetaKernelWeight, if_pos ⟨_, r.mv X γ⟩, zetaKernelWeight, if_pos ⟨_, r⟩, e]
    simp only [Tr.wt, Side.mv, Pi.one_apply, Side.orientationGenerator, map_mul, mul_pow, mul_div_mul_comm, Units.val_mul, Side.mvMat, mul_inv_rev, mul_assoc, Units.inv_mul_cancel_left]
    ring
  · rw [← cls_src, ← cls_src, e, Side.mv, map_mul, map_mul, mul_div_mul_comm, X.cls_emb, X.cls_emb, map_div, mul_comm]

theorem twFn_cls (h : IsTwFn S χ la) {u} (m : u ∈ cong p K N) (x) : la (x * X.cls (part Sᶜ u)) = la x := by rw [cls_part, h.unram _ _ (isSUnit_cls X S m)]

theorem supp_le (lev : IsLev p S) {s y} (m : y ∈ invOn N S) (st : y ∈ (zetaSite N X S χ).supp s) : y ∈ (X.site' (X.zetaShape N S S χ)).supp s := fun F sh =>
  have st : X.Stable S F y := fun v _ => st F sh v trivial
  (exists_lift (N := N) lev.finite).elim fun _ r => ⟨(r.2 ⟨y, m⟩).finrank_eq X lev st, st⟩

theorem zker_eq_zero_of_bd_or_vanish (h : IsZData p S χ (cong p K N) (cong p K N) stdTest la) (hA : X.IsSupp S A) (m : f ∈ coef S (cong p K N) π) {s} {r : List (FibreVertex₂ K N × SubspaceFlagVertex K N)}
    (k : r ≠ [] ∧ (fib K N N).ok (r.map Prod.fst) ∧ r.map Prod.snd ⊆ s ∧ z.1 ∈ X.alive A (r.map forget) ∧ z.2 ∈ (zetaSite N X S χ).supp (r.map pairUp) ∧
      ((fib K N N).bd (r.map Prod.fst) ∨ f ∈ vanish R W (X.alive A s))) : X.zetaKernel S (cong p K N) stdTest la f z = 0 := by_contra fun ne => by
  obtain ⟨n, ok, le, al, su, nu⟩ := k
  have := (h.isTransfer X (π := π) subset_rfl hA).isPull.null s f m (s.map (X.zetaLattice S (cong p K N) · z)) r n ok le nu z
    (by simp only [Prod.map_id, List.map_id]; exact ⟨al, supp_le X h.lev (rel_of_ne X ne).choose_spec.invOn su⟩)
  rw [Set.indicator_of_mem (by rfl)] at this
  exact ne this

end ArtinAllFields.EF.Op.Bd.Lev.OneFactor
