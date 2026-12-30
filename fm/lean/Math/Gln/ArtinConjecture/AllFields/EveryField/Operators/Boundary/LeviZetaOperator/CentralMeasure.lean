import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LeviZetaOperator.ZetaPairing
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LeviZetaOperator.LeviKernels
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Kunneth
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.Bd.Lev
open Ch ArtinAllFields.Cx Lc Filter Function Topology
open Box (firstComponents secondComponents)
open Kron (IsTest IsDist)
attribute [-simp] Matrix.coe_units_inv
variable {p N n n' : ℕ} [Fact p.Prime] {K R W V ι ι' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup V] [Module R V] [Fintype ι] [Fintype ι']
  [NeZero n] [NeZero n'] [NeZero N] {X : Side p K} {S S' : Set (Pl K)} {χ : Kˣ →* R} {σ : Submodule R (LA n n' K → W)} {A : Set (Pos K)} {h : LA n n' K → W}
  {la : (Af K)ˣ → (Af K)ˣ → R} {cL : LeviKernel n n' K R} {f : LeviFamily n n' K}
open OneFactor (src zetaKernelWeight cl)
open scoped ArtinAllFields.Cx.Tr TensorProduct
set_option maxHeartbeats 800000

variable (R X) in
theorem dil_terms {z : (Af K)ˣ} (hz : part S'ᶜ z = 1) (o a : GA K N) (y) : letI t := X.nat (Cx.diag fun _ : Fin N => z)
    zetaKernelWeight R X S' o (a, KernelFaceDefs.dilate X z y) = eps p X.P R (z ^ (N * N)) * zetaKernelWeight R X S' o (a, y) ∧
      (zetaKernelWeight R X S' o (a, y) = 0 ∨ src S' o (a, KernelFaceDefs.dilate X z y) = src S' o (a, y) * t ∧ Cx.ZetaPairing.pt S' (a, KernelFaceDefs.dilate X z y) = t⁻¹ * Cx.ZetaPairing.pt S' (a, y)) := by
  have c := cen_comm (N := N) (X := X) z
  have one : part S'ᶜ (X.nat (Cx.diag fun _ : Fin N => z)) = 1 := by simp [← X.nat_part, part_diag, comp_def, hz, ← Pi.one_def]
  rw [dilate_eq, pow_mul, ← cls_cen (X := X) z]
  generalize X.nat (Cx.diag fun _ : Fin N => z) = t at c one
  obtain n | ⟨g, r⟩ := em' (∃ g, Tr.Rel S' y g)
  · rw [zetaKernelWeight, if_neg fun ⟨g, hg⟩ => n ⟨_, by simpa only [Units.inv_mul_cancel_left] using hg.left t⁻¹⟩]
    simp [zetaKernelWeight, n]
  have e : src S' o (a, t.val * y) = t * src S' o (a, y) := by
    rw [OneFactor.src_eq (z := (a, _)) o r, OneFactor.src_eq (z := (a, _)) o (r.left t), Tr.eq_iff S']; simp [one, mul_assoc]
  refine ⟨?_, .inr ⟨e.trans (c _), ?_⟩⟩
  · rw [zetaKernelWeight, if_pos ⟨_, r.left t⟩, zetaKernelWeight, if_pos ⟨_, r⟩, e]
    simp only [Tr.wt, Pi.one_apply, one_mul, Side.orientationGenerator, map_mul, mul_pow, mul_div_assoc, Units.val_mul, mul_inv_rev, mul_assoc, Units.inv_mul_cancel_left]
  · rw [Cx.ZetaPairing.pt_eq (z := (a, _)) r, Cx.ZetaPairing.pt_eq (z := (a, _)) (r.left t), Tr.eq_iff S', (c g).eq]; simp [one]

variable (X S' σ A h la cL f) in
def zetaAt (L : LA n n' K → Set (GA K n) × Set (GA K n')) (s : List (SubspaceFlagVertex K n × SubspaceFlagVertex K n')) : (lev X (lcoef p S σ) A).Ch :=
  (leviFib n n' K).pull (dimX K n + dimX K n') f (fun j z => L (pt S' z * (scal n n' X S').rt (j.1.g, j.2.g)))
    (cup (dimX K n + dimX K n') (fun r => Sys.of _ (r.map leviForget)) (push cL)) s (leviKer X S' la h)

theorem zetaAt_congr {cL' : LeviKernel n n' K R} {la' : _ → _ → R} {L L' : LA n n' K → Set (GA K n) × Set (GA K n')} (e : ∀ (Φ : (LA n n' K → Set (GA K n) × Set (GA K n')) → ℤ) u a, (integ (cL u) fun y => Φ (fun g => L (pt S' (a, y) * g)) • leviKer X S' la h (a, y)) =
    integ (cL' u) fun y => Φ (fun g => L' (pt S' (a, y) * g)) • leviKer X S' la' h (a, y)) (s) :
    zetaAt (S := S) X S' σ A h la cL f L s = zetaAt X S' σ A h la' cL' f L' s := by
  have k (s : List (SubspaceFlagVertex K n × SubspaceFlagVertex K n')) (t) := e fun L => f (s.map fun j => L ((scal n n' X S').rt (j.1.g, j.2.g))) t
  unfold zetaAt push
  simp only [Fib.pull, cup, aw, k]

theorem integ_pre {Y Z : Type} (μ : Set Z → R) (e : Z → Y) (F : Y → W) : integ (fun U => μ (e ⁻¹' U)) F = integ μ fun z => F (e z) := rfl

theorem integ_dil (z u) (F : _ → W) : integ (dilKer X cL z u) F = integ (cL u) fun y => jac n n' R X z • F (dil X z y) := by
  rw [← integ_unit, ← integ_pre _ (dil X z) F]; rfl

theorem cenKer_eq (κ u U) : cenKer X κ cL u U = integ κ fun z => dilKer X cL z u U := rfl

variable (ok : Ok R X S S' A) (tw : IsTw S' χ la) (hf : IsLFund X f) (hc : IsLKer X S' χ cL)
include ok

include tw in
theorem ker_dil (m : h ∈ lcoef p S σ) {z : (Af K)ˣ × (Af K)ˣ} (z₁ : part S'ᶜ z.1 = 1) (z₂ : part S'ᶜ z.2 = 1) {ω : R} (c : ∀ a, h (a * cen X z) = ω • h a) (ψ : _ → ℤ) (a y) :
    jac n n' R X z • ψ (pt S' (a, dil X z y)) • leviKer X S' la h (a, dil X z y) =
      ψ ((cen X z)⁻¹ * pt S' (a, y)) • leviKer X S' (fun x y => ω * la (x / z.1 ^ n) (y / z.2 ^ n')) h (a, y) := by
  obtain ⟨_, _, o, r⟩ := Tr.exists_reps isLv_congruence_group (curry_mem ok m).1
  obtain ⟨_, _, o', r'⟩ := Tr.exists_reps isLv_congruence_group (curry_mem ok m).2
  rw [ker_sum ok tw m r r', ker_sum ok (tw.shift _ _ _) m r r', jac, map_inv, inv_smul_eq_iff]
  simp only [Finset.smul_sum, term, pt, dil_apply, firstComponents, secondComponents, (dil_terms R X z₁ _ _ _).1, (dil_terms R X z₂ _ _ _).1]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain e | e := (dil_terms R X z₁ (o i) a.1 y.1).2
  · simp [e]
  obtain f | f := (dil_terms R X z₂ (o' j) a.2 y.2).2
  · simp [f]
  simp only [Prod.forall, cen, Prod.mk_mul_mk] at c
  simp only [e, f, c, cen, Prod.inv_mk, Prod.mk_mul_mk, cl, map_mul, map_inv, cls_cen, inv_mul_eq_div, div_right_comm _ (_ ^ _) (X.cls _), Units.smul_def, Units.val_mul]
  module

include hf

include tw hc in
theorem zeta_at (m : h ∈ lcoef p S σ) (s) : leviZeta X S' (lcoef p S σ) A f cL la (Sys.of _ s h) = zetaAt X S' σ A h la cL f (scal n n' X S').lat s := by
  rw [zeta_eq ok tw hf hc]
  exact (scal n n' X S').desc_pairing hf framed (isPairing ok tw) (e := pt S') (k := leviKer X S' la) (fun _ _ _ => rfl) (ker_lin (σ := σ) ok tw).zero
    (fun _ _ _ _ => rfl) ((isCocycle hc).isCo leviTotalSystem_valid valid (Sys.isCo_of _)) m

variable (σ) in
include tw hc in
theorem zeta_shift {t : LA n n' K} (c : ∀ g, Commute t g) : ∃ Z : Module.End R (lev X (lcoef p S σ) A).Ch, Htpy R 0 Z (leviZeta X S' (lcoef p S σ) A f cL la) ∧
    ∀ s, ∀ h ∈ lcoef p S σ, Z (Sys.of _ s h) = zetaAt X S' σ A h la cL f (fun x => (scal n n' X S').lat (t * x)) s := by
  have P := isPairing (σ := σ) ok tw
  have F := framed (X := X) (S := S) (σ := σ) (A := A)
  have k := isCocycle (𝒮 := lcoef p S σ) (A := A) hc
  rw [zeta_eq ok tw hf hc]
  unfold pull zetaAt
  generalize scal n n' X S' = τ at P
  let τ' : Scal _ _ (leviAct X) (X.good ×ˢ X.good) :=
    { τ with lat x := τ.lat (t * x), lat_eq := by simp [τ.lat_eq, mul_assoc], lat_mul _ _ := by rw [(c _).left_comm, τ.lat_mul], lat_good _ := τ.lat_good _ }
  have H := τ.htpy hf F P (L := τ'.lift _ _ _ f _) (fun _ h => τ'.isLift hf.toIsFam F h) 1 fun j _ => by
    obtain ⟨y, e⟩ := (hf.toIsFam.cls_congr (τ.isSoft (j.map Vx.g Vx.g)) (τ'.isSoft (j.map Vx.g Vx.g)) (τ.isSection _ (1 : R))).2
    rw [one_smul]
    exact ⟨y, (τ'.map_lift hf.toIsFam F trivial 1).trans e⟩
  rw [one_smul] at H
  refine ⟨Sys.cap _ _ _ _ _ ∘ₗ Sys.pairing _ _ _ _ _, (H.left (k.isHom leviTotalSystem_valid valid)).cast (by omega), fun s h m => ?_⟩
  exact τ'.desc_pairing hf F P (e := pt S') (k := leviKer X S' la) (fun _ _ _ => rfl) (ker_lin (σ := σ) ok tw).zero (fun _ _ _ _ => rfl) (k.isCo leviTotalSystem_valid valid (Sys.isCo_of _)) m

include hc in
theorem zeta_sum {la : ι → (Af K)ˣ → (Af K)ˣ → R} (t : ∀ i, IsTw S' χ (la i)) (w : ι → R) :
    leviZeta X S' (lcoef p S σ) A f cL (fun x y => ∑ i, w i * la i x y) = ∑ i, w i • leviZeta X S' _ A f cL (la i) := Sys.hom_ext fun s _ h m => by
  have l := CrossFund.unitLift (scal n n' X S') hf (framed (X := X) (S := S) (σ := σ) (A := A))
  obtain ⟨x, e⟩ : ∃ x, ∀ {la}, IsTw S' χ la → pull X S' χ (lcoef p S σ) A f la (Sys.of _ s h) =
      ((scal n n' X S').sys (leviFib n n' K) (lev X (lcoef p S σ) A)).cover.map _ id (pair X S' la h) x :=
    ⟨_, fun t => (LinearMap.congr_fun ((isPairing ok t).pairing_eq (fun _ _ => le_rfl) l.1) _).trans
      (((isPairing ok t).isCo_real (fun _ _ => le_rfl) (fun _ => le_rfl) l.1).desc_of m)⟩
  simp only [zeta_eq ok (t _) hf hc, zeta_eq ok (.sum t w) hf hc, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, e (t _), e (.sum t w)]
  simp only [← map_smul (Sys.cap _ _ _ _ _), ← map_sum (Sys.cap _ _ _ _ _)]
  refine congrArg _ ?_
  clear e
  induction x using Sys.Ch.ind with
  | add _ _ a b => simp only [map_add, smul_add, Finset.sum_add_distrib, a, b]
  | of u ψ k =>
    have o {la} (t : IsTw S' χ la) := ((isPairing ok t).isMap_const (fun _ _ => le_rfl) m).map_of k
    have L := (corr X S' χ (lcoef p S σ) A).isCo_of.lin (u.map id)
    have mem (i) := pair_mem ok (t i) m ((Scal.mem_sub (𝔉 := leviFib n n' K) (Ψ := lev X (lcoef p S σ) A) _).1 k).1
    simp only [o (t _), o (.sum t w), ← L.smul _ _ (mem _)]
    refine .trans (congrArg _ (funext fun z => ?_)) (Pl.lin_sum L fun i _ => Submodule.smul_mem _ _ (mem i))
    obtain ⟨_, _, o, r⟩ := Tr.exists_reps isLv_congruence_group (curry_mem ok m).1
    obtain ⟨_, _, o', r'⟩ := Tr.exists_reps isLv_congruence_group (curry_mem ok m).2
    simp only [Finset.sum_apply, Pi.smul_apply, Cx.ZetaPairing.mulAt_apply, ker_sum ok (t _) m r r', ker_sum ok (.sum t w) m r r', term, mul_smul, Finset.sum_smul, Finset.smul_sum,
      smul_comm (ψ _) (w _)]
    exact Finset.sum_comm_cycle

include tw hc in
theorem zeta_cen {κ ω} (hκ : IsCentral X (lcoef p S σ) κ ω) : Htpy R 0 (leviZeta X S' (lcoef p S σ) A f (cenKer X κ cL) la)
    (leviZeta X S' _ A f cL fun x y => integ κ fun z => ω z * la (x / z.1 ^ n) (y / z.2 ^ n')) := by
  obtain ⟨Z, _, _, _, e, m, ce, wl, dm, rfl, sω, hω⟩ := hκ
  have hκ := cen_ker ok.nil ⟨Z, _, ‹_›, ‹_›, e, m, ce, wl, dm, rfl⟩ hc
  let l (z : Z) (x y) := ω (e z) * la (x / (e z).1 ^ n) (y / (e z).2 ^ n')
  let L (z : Z) (x) := (scal n n' X S').lat ((cen X (e z))⁻¹ * x)
  have tl (z) : IsTw S' χ (l z) := tw.shift ..
  have cm (z) (g : LA n n' K) : Commute (cen X z)⁻¹ g := .inv_left (Prod.ext (cen_comm ..) (cen_comm ..))
  have sl : IsLocallyConstant l := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    obtain ⟨C, c, k⟩ : ∃ C, IsCompact C ∧ ∀ x : (Af K)ˣ, ∃ y ∈ C, ∃ u, y * princ u = x :=
      (Cx.ZetaPairing.scal 1 X S').cocompact.elim fun C h => ⟨X.cls '' C, h.1.image (by fun_prop), fun x => (h.2 (X.nat (Cx.diag fun _ => x))).elim fun γ m =>
        ⟨_, ⟨_, m, rfl⟩, γ.det⁻¹, by simp only [Cx.ZetaPairing.scal, map_mul, map_inv, cls_cen, X.cls_emb, pow_one, mul_inv_cancel_comm]⟩⟩
    have s : IsLocallyConstant fun q : Z × _ × _ => l q.1 q.2.1 q.2.2 := ((sω.comp_continuous continuous_fst).mul
      (tw.smooth.comp_continuous (continuous_snd.div' ((ce.fst.pow n).prodMk (ce.snd.pow n')).fst')) :)
    clear_value l
    filter_upwards [(c.prod c).eventually_forall_of_forall_eventually (x₀ := z) (P := fun v x => l v x.1 x.2 = l z x.1 x.2) fun x _ =>
      (s.prodMk (s.comp_continuous ((continuous_const (y := z)).prodMk continuous_snd)) {r | r.1 = r.2}).mem_nhds rfl] with v h
    ext x y
    obtain ⟨x, i, _, rfl⟩ := k x
    obtain ⟨y, j, _, rfl⟩ := k y
    simp only [((tl _).left _).princ, ((tl _).right _).princ, h (x, y) ⟨i, j⟩]
  have sL : IsLocallyConstant L := (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
    ((((scal n n' X S').smooth_ℓ 1).comp_continuous ((continuous_cen (X := X)).comp ce).inv).eventually_eq z).mono fun v h => funext fun x => by
      simp only [L, (cm _ x).eq]
      simpa [Scal.ℓ, Scal.lat_eq, mul_assoc] using h
  obtain ⟨ι, _, t, w, pts⟩ := exists_points dm (sl.prodMk (sL.prodMk ((jac_smooth (n := n) (n' := n') (X := X) ok.nil).comp_continuous ce)))
  simp only [FactorsThrough, Prod.mk.injEq, and_imp, comp_apply] at pts
  rw [show (fun x y => integ (fun U => m (e ⁻¹' U)) fun z => ω z * la (x / z.1 ^ n) (y / z.2 ^ n')) = _ from funext₂ fun x y => pts (l · x y) fun _ _ h _ _ => congrFun₂ h x y,
    zeta_sum ok hf hc fun i => tl (t i)]
  choose T H hT using fun z => zeta_shift σ ok (tl z) hf hc (cm (e z))
  have key {h} (k : h ∈ lcoef p S σ) (Φ : (LA n n' K → Set (GA K n) × Set (GA K n')) → ℤ) (a z y) : Φ (fun g => (scal n n' X S').lat (pt S' (a, dil X (e z) y) * g)) • leviKer X S' la h (a, dil X (e z) y) =
      (jac n n' R X (e z))⁻¹ • Φ (fun g => L z (pt S' (a, y) * g)) • leviKer X S' (l z) h (a, y) := by
    have o {x : (Af K)ˣ} (h : part (wild p K)ᶜ x = 1) : part S'ᶜ x = 1 := by
      simpa only [part_part, Set.inter_eq_left.2 (Set.compl_subset_compl.2 ok.lev.wild), map_one] using congrArg (part S'ᶜ) h
    simpa only [eq_inv_smul_iff, mul_assoc] using ker_dil ok tw k (o (wl z).1) (o (wl z).2) (hω z h k) (fun x => Φ fun g => (scal n n' X S').lat (x * g)) a y
  have one (z) : T z = leviZeta X S' _ A f (dilKer X cL (e z)) la := Sys.hom_ext fun s _ h k => by
    rw [hT z s h k, zeta_at ok tw hf (dil_ker hc _) k]
    exact zetaAt_congr (fun Φ u a => by simp only [integ_dil, key k Φ, smul_inv_smul, L]) s
  have hs : IsLKer X S' χ fun s U => ∑ i, w i * dilKer X cL (e (t i)) s U := mean_ker (fun i => dil_ker hc (e (t i))) (M := ⊤) (L := (w ⬝ᵥ ·)) ⟨by simp, by simp⟩ fun _ _ _ => trivial
  have fin : leviZeta X S' (lcoef p S σ) A f (cenKer X (fun U => m (e ⁻¹' U)) cL) la = leviZeta X S' _ A f (fun s U => ∑ i, w i * dilKer X cL (e (t i)) s U) la :=
    Sys.hom_ext fun s _ h k => by
      rw [zeta_at ok tw hf hκ k, zeta_at ok tw hf hs k]
      refine zetaAt_congr (fun Φ u a => ArtinAllFields.Bd.LatticeCount₂.integ_eq fun x _ => ?_) s
      rw [cenKer_eq, integ_pre m e]
      refine pts _ fun z z' p q r => ?_
      simp only [dilKer, Set.preimage_preimage, key k Φ, p, q, r]
  refine .trans (.of_eq fun x => ?_) ((Htpy.sum (s := .univ) fun i _ => (H (t i)).smul valid.isDifferentialGraded₂ (w i)).trans (.of_eq fun x => by simp))
  simp only [fin, one, Finset.sum_apply, Pi.smul_apply, zeta_eq ok tw hf hs, zeta_eq ok tw hf (dil_ker hc _), LinearMap.comp_apply]
  induction pull X S' χ _ A f la x using Sys.Ch.ind with
  | add _ _ a b => simp only [map_add, smul_add, Finset.sum_add_distrib, a, b]
  | of r k mk =>
    simp only [(isCocycle hs).cap_of leviTotalSystem_valid valid mk, (isCocycle (dil_ker hc _)).cap_of leviTotalSystem_valid valid mk]
    by_cases z : r.length - (dimX K n + dimX K n') = 0; simp [z]
    have L (s) {a} {b : ι → LA n n' K → W} (m : ∀ i, b i ∈ lcoef p S σ) (e : a = ∑ i, w i • b i) : (lev X (lcoef p S σ) A).of s a = ∑ i, w i • (lev X (lcoef p S σ) A).of s (b i) := by
      have L := (lev X (lcoef p S σ) A).isCo_of.lin s
      rw [e, Pl.lin_sum L fun i _ => Submodule.smul_mem _ _ (m i)]
      exact Finset.sum_congr rfl fun i _ => L.smul _ _ (m i)
    refine L _ (fun i => (isCocycle (dil_ker hc _)).sub r _ (r.drop_subset _) (by rw [List.length_drop]; omega) k mk) (funext fun a => ?_)
    have E {c : LeviKernel n n' K R} (h : IsLKer X S' χ c) (u) := (isSchwartz_of_mem_leviTotalSystem_sub mk a).integ_eq (μ := c u) (h.dist u ⟨trivial, trivial⟩).empty
    simp only [Finset.sum_apply, Pi.smul_apply, push, E hs, (isSchwartz_of_mem_leviTotalSystem_sub mk a).integ_eq ((dil_ker hc _).dist _ ⟨trivial, trivial⟩).empty,
      Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm

end ArtinAllFields.EF.Op.Bd.Lev
