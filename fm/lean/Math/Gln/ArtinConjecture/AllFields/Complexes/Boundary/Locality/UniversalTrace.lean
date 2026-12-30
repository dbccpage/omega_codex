import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Trace
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Tori.Main
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic
noncomputable section
open scoped Classical Pointwise
open Function Filter Topology
namespace ArtinAllFields.Bd.Loc
open Ch ArtinAllFields.Cx
open Kron (IsTest IsDist kuhn)
variable {p g : ℕ} [hp : Fact p.Prime] {R Q H : Type} [CommRing R] [AddCommGroup Q] [TopologicalSpace Q] [Group H] [DistribMulAction H Q]
  [TopologicalSpace H] {χ : H →* R} {tr : List (Q × H) → Set Q → R} {e : Q →+ Fin g → ℚ_[p]} {k : R}

variable (g χ tr) in
structure IsTr : Prop where
  deg : ∀ s, s.length ≠ g + 1 → tr s = 0
  dist : ∀ s, IsDist .univ (tr s)
  closed : ∀ s U, IsTest .univ U → cob (tr · U) s = 0
  eqv : ∀ (x : Q) (h : H) s U, IsTest .univ U → χ h * tr (List.map (fun v => (x + h • v.1, h * v.2)) s) ((x + h • ·) '' U) = tr s U
  lc : ∀ U, IsTest .univ U → IsLocallyConstant fun v : Fin (g + 1) → Q × H => tr (.ofFn v) U

variable (g tr k) in
def Period : Prop := ∃ (t : Fin g → Q) (U : _), IsTest .univ U ∧ (∀ i, (t i + ·) '' U = U) ∧ kuhn (tr · U) (fun T => (∑ i ∈ T, t i, 1)) = k

namespace IsTr
variable (h : IsTr g χ tr)
include h

theorem smooth {Z I : Type} [TopologicalSpace Z] (s : List I) (a : I → Z → Q × H) (c : ∀ i, Continuous (a i)) {U} (t : IsTest .univ U) :
    IsLocallyConstant fun z => tr (s.map (a · z)) U := by
  induction s using List.ofFnRec with | _ n f =>
  by_cases l : n = g + 1
  · subst l
    simp only [List.map_ofFn]
    exact (h.lc U t).comp_continuous (continuous_pi fun i => c (f i))
  · exact .of_constant _ fun _ _ => by rw [h.deg _ (by simpa), h.deg _ (by simpa)]

theorem mul (r : R) : IsTr g χ fun s U => r * tr s U where
  deg s l := by ext; simp [h.deg s l]
  dist s := (h.dist s).const_mul r
  closed s U t := by rw [ArtinSoluble.Z.K.cob_mul, h.closed s U t, mul_zero]
  eqv x a s U t := by rw [mul_left_comm, h.eqv x a s U t]
  lc U t := (h.lc U t).comp (r * ·)

theorem tori [IsTopologicalAddGroup Q] : Tori.IsTr (.id Q) fun U (s : List Q) => tr (s.map (·, 1)) U where
  dense := denseRange_id
  dist U U' t t' j := funext fun _ => h.dist _ U U' t t' j
  closed U t := funext fun s => (ArtinSoluble.Z.K.cob_map _ (tr · U) s).symm.trans (h.closed _ U t)
  trans x U t := funext fun s => by
    have := h.eqv x 1 (s.map (·, 1)) ((x + ·) ⁻¹' U)
      ⟨(Homeomorph.addLeft x).isCompact_preimage.2 t.compact, t.isOpen.preimage (by fun_prop), Set.subset_univ _⟩
    simp only [map_one, one_mul, one_smul, Set.image_preimage_eq _ (add_left_surjective x)] at this
    refine .trans (congrArg (tr · U) ?_) this
    simp

theorem dvd (ad : IsAdic p e) (nil : IsNilpotent (p : R)) (per : Period g tr k) {L t} (st : Tori.Std e L (.id Q) t) :
    ∃ m : ℤ, m * kuhn (tr · L) (fun T => (∑ i ∈ T, t i, 1)) = k := by
  have := ad.group; have := ad.t2
  obtain ⟨u, U, hU, fix, rfl⟩ := per
  obtain ⟨n, nil⟩ := nil
  obtain ⟨m, hm⟩ := st.dvd ad h.tori ad.homeo.surjective (m := n) (by simp [nil]) (0 : Q) hU (ts := .ofFn u) (List.forall_mem_ofFn_iff.2 fix)
  refine ⟨m, ?_⟩
  simpa only [← Kron.EulerLocalisation.kuhn_eq, kuhn, List.map_ofFn, comp_def, vadd_eq_add, add_zero, zsmul_eq_mul] using hm

theorem period [NeZero g] (ad : IsAdic p e) (nil : IsNilpotent (p : R)) (per : Period g tr k) {N : Type} {π : N → Q} (de : DenseRange π) (m : ℤ) :
    ∃ (t : Fin g → N) (L : AddSubgroup Q), Tori.Lat L ∧ (∀ i, π (t i) ∈ L) ∧ kuhn (tr · L) (fun T => (∑ i ∈ T, π (t i), 1)) = m * k := by
  have := ad.group; have := ad.t2
  obtain ⟨L, t, st⟩ := Tori.exists_std ad (π := .id Q) denseRange_id
  obtain ⟨n, rfl⟩ := h.dvd ad nil per st
  obtain ⟨F, hF⟩ := Tori.exists_alt (0 : Q) (h.tori.mem_Z st.lat) g
  let P (t : Fin g → Q) := kuhn (tr · L) fun T => (∑ i ∈ T, t i, 1)
  replace hF (t) : F t = P (t · |>.1) := by
    simp only [hF, P, ← Kron.EulerLocalisation.kuhn_eq, kuhn, List.map_ofFn, comp_def, vadd_eq_add, add_zero]
  have lc : IsLocallyConstant P := by
    let _ : TopologicalSpace R := ⊥
    have : DiscreteTopology R := ⟨rfl⟩
    exact (IsLocallyConstant.iff_continuous _).2 (continuous_finset_sum _ fun σ _ => ((h.lc _ st.lat).continuous.comp (by fun_prop)).zsmul _)
  let t' (i) : L.comap (.id Q) := ⟨t i, st.mem i⟩
  have key := F.map_update_smul t' 0 (m * n) (t' 0)
  rw [update_eq_self, hF, hF] at key
  obtain ⟨u, mem, hu⟩ := (DenseRange.piMap fun _ : Fin g => de).exists_mem_open
    ((isOpen_set_pi Set.finite_univ fun _ _ => st.lat.isOpen).inter (lc.isOpen_fiber ((m * n) • P t)))
    ⟨_, fun i _ => (update t' 0 ((m * n) • t' 0) i).2, key⟩
  exact ⟨u, L, st.lat, fun i => mem i trivial, Eq.trans hu (by simp [P, mul_assoc])⟩

end IsTr

theorem smooth_algebraMap [Algebra ℤ_[p] R] (nil : IsNilpotent (p : R)) : IsLocallyConstant (algebraMap ℤ_[p] R) := by
  obtain ⟨n, nil⟩ := nil
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Metric.closedBall_mem_nhds x (ε := (p : ℝ) ^ (-n : ℤ)) (zpow_pos (mod_cast hp.out.pos) _)] with y hy
  rw [mem_closedBall_iff_norm, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at hy
  simpa [nil, sub_eq_zero] using map_dvd (algebraMap ℤ_[p] R) hy

theorem exists_isTr [Algebra ℤ_[p] R] (ad : IsAdic p e) (nil : IsNilpotent (p : R)) [IsTopologicalGroup H] [ContinuousSMul H Q] (χ : H →* ℤ_[p])
    (ori : ∀ γ : H, ActsOnOrientationBy e (DistribSMul.toAddMonoidHom Q γ) (χ γ)) (w : Q →+ Q) (wc : Continuous w) (ww : ∀ x, w (w x) = w x)
    (ws : ∀ (h : H) x, w (h • x) = h • w x) (we : ∀ x, w x = 0 → e x = 0) :
    ∃ tr, IsTr g ((algebraMap ℤ_[p] R).toMonoidHom.comp χ) tr ∧ Period g tr 1 ∧ (∀ s, tr (List.map (Prod.map w id) s) = tr s) ∧
      ∀ s U x, IsTest .univ U → w x = 0 → tr s ((x + ·) '' U) = tr s U := by
  have := ad.group; have := ad.t2
  obtain ⟨tr, h, per, tame⟩ : ∃ tr, IsTr g ((algebraMap ℤ_[p] R).toMonoidHom.comp χ) tr ∧ Period g tr 1 ∧
      ∀ s U x, IsTest .univ U → w x = 0 → tr s ((x + ·) '' U) = tr s U := by
    obtain ⟨tr, ⟨co, ct, t, U, hU, fix, one⟩, tame⟩ := ad.exists_trace χ ori
    refine ⟨fun s U => algebraMap _ R (tr s U), ⟨fun s l => by ext; simp [co.deg s l],
      fun s => (co.dist s trivial).map (algebraMap ℤ_[p] R).toAddMonoidHom, fun s U t => ?_, fun x h s U t => ?_,
      fun U t => (smooth_algebraMap nil).comp_continuous (ct U t)⟩, ⟨t, U, hU, fix, ?_⟩, fun s U x t z => congrArg _ (tame s U x t (we x z))⟩
    · rw [← ArtinSoluble.Z.K.map_cob, co.closed s U trivial t, map_zero]
    · rw [← co.sym _ ⟨(x, h), rfl⟩ s U trivial t, map_mul]; rfl
    · rw [← Kron.map_kuhn, one, map_one]
  have h' : IsTr g ((algebraMap ℤ_[p] R).toMonoidHom.comp χ) fun s => tr (s.map (Prod.map w id)) := by
    refine ⟨fun s l => h.deg _ (by simpa), fun s => h.dist _, fun s U t => (ArtinSoluble.Z.K.cob_map _ (tr · U) s).symm.trans (h.closed _ U t),
      fun x a s U t => ?_, fun U t => ?_⟩
    · rw [← h.eqv (w x) a _ U t, ← tame _ ((w x + a • ·) '' U) (x - w x)
        (t.image ((Homeomorph.smul a).trans (.addLeft (w x))) (Set.mapsTo_univ _ _)) (by simp [ww]), Set.image_image]
      simp [comp_def, ws, ← add_assoc]
    · simp only [List.map_ofFn]
      exact (h.lc U t).comp_continuous (continuous_pi fun i => (wc.prodMap continuous_id).comp (continuous_apply i))
  obtain ⟨L, t, st⟩ := Tori.exists_std ad (π := .id Q) denseRange_id
  have ew (x) : e (w x - x) = 0 := we _ (by simp [ww])
  choose n np mem using fun i => ad.tame ⟨L, st.lat.isOpen⟩ _ (ew (t i))
  have st' : Tori.Std e L (.id Q) fun i => n i • w (t i) := by
    refine ⟨st.lat, st.int, fun i => by simpa [smul_sub] using L.add_mem (mem i) (L.nsmul_mem (st.mem i) (n i)), ?_⟩
    have : Tori.dt e (AddMonoidHom.id Q ∘ fun i => n i • w (t i)) = (∏ i, (n i : ℚ_[p])) * Tori.dt e (AddMonoidHom.id Q ∘ t) := by
      simp only [map_sub, sub_eq_zero] at ew
      rw [Tori.dt, Tori.dt, ← Matrix.det_mul_column]
      congr 1; ext; simp [ew]
    rw [this, norm_mul, st.one, mul_one, norm_prod]
    exact Finset.prod_eq_one fun i _ => Padic.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 (np i))
  obtain ⟨m, hm⟩ := h.dvd ad nil per st'
  refine ⟨_, h'.mul m, ⟨fun i => n i • w (t i), L, st.lat, fun i => vadd_coe_set (st'.mem i), ?_⟩, fun s => ?_, fun s U x t z => by rw [tame _ U x t z]⟩
  · rw [Kron.kuhn_const_mul, ← hm, Kron.kuhn_map _ _ (tr · L)]
    simp [ww]
  · rw [List.map_map, show Prod.map w id ∘ Prod.map w (id : H → H) = Prod.map w id from funext fun v => Prod.ext (ww _) rfl]

end ArtinAllFields.Bd.Loc
