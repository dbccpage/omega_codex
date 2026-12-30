import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.AlmostSurjectiveTrace.Tilt

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂ Filter Topology Module

noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def translatesVector (Q : Finset (baseGaloisGroup p)) (x : Cb) : Q → Cb := fun q => (q : baseGaloisGroup p) • x

def traceGramMatrix (Q : Finset (baseGaloisGroup p)) {n : ℕ} (e : Fin n → Cb) : Matrix (Fin n) (Fin n) Cb :=
  Matrix.of fun i j => ∑ q ∈ Q, q • (e i * e j)

theorem traceGramMatrix_apply (Q : Finset (baseGaloisGroup p)) {n : ℕ} (e : Fin n → Cb) (i j : Fin n) :
    traceGramMatrix Q e i j = ∑ q : Q, translatesVector Q (e i) q * translatesVector Q (e j) q := by
  simp only [traceGramMatrix, Matrix.of_apply, translatesVector, smul_mul']
  exact (Finset.sum_coe_sort Q (fun q => q • e i * q • e j)).symm

theorem norm_det_le_one_of_entries {n : ℕ} (A : Matrix (Fin n) (Fin n) Cb) (h : ∀ i j, ‖A i j‖ ≤ 1) :
    ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  have hp : ‖∏ i, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]; exact hp
  · rw [Units.neg_smul, one_smul, norm_neg]; exact hp

theorem norm_adjugate_le_one_of_entries {n : ℕ} (A : Matrix (Fin n) (Fin n) Cb) (h : ∀ i j, ‖A i j‖ ≤ 1)
    (i j : Fin n) : ‖A.adjugate i j‖ ≤ 1 := by
  classical
  rw [Matrix.adjugate_apply]
  refine norm_det_le_one_of_entries _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact h k l

theorem eq_zero_of_pairing_spanning_eq_zero {n : ℕ} (Q : Finset (baseGaloisGroup p)) (v : Fin n → (Q → Cb))
    (hsp : Submodule.span Cb (Set.range v) = ⊤) (w : Q → Cb)
    (h : ∀ i, ∑ q : Q, v i q * w q = 0) : w = 0 := by
  classical
  let L : (Q → Cb) →ₗ[Cb] Cb :=
    { toFun := fun u => ∑ q : Q, u q * w q
      map_add' := by intro a b; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c a; simp [Finset.mul_sum, mul_assoc] }
  have hle : Submodule.span Cb (Set.range v) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  funext q
  have h1 : L (fun j => if q = j then 1 else 0) = 0 := hle (hsp ▸ Submodule.mem_top)
  simpa [L] using h1

theorem linearIndependent_translatesVector {n : ℕ} (Q : Finset (baseGaloisGroup p)) (e : Fin n → Cb)
    (hd : (traceGramMatrix Q e).det ≠ 0) :
    LinearIndependent Cb (fun i => translatesVector Q (e i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : (traceGramMatrix Q e).mulVec c = 0 := by
    funext j
    have hj := congrArg (fun u : Q → Cb => ∑ q : Q, translatesVector Q (e j) q * u q) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero] at hj
    rw [Pi.zero_apply, ← hj]
    simp only [Matrix.mulVec, dotProduct, traceGramMatrix_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x _ => by ring
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd h0) i

theorem span_translatesVector_eq_top {n : ℕ} (Q : Finset (baseGaloisGroup p)) (hn : Q.card = n) (hn0 : 0 < n)
    (e : Fin n → Cb) (hd : (traceGramMatrix Q e).det ≠ 0) :
    Submodule.span Cb (Set.range fun i => translatesVector Q (e i)) = ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  refine (linearIndependent_translatesVector Q e hd).span_eq_top_of_card_eq_finrank ?_
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe, hn]

theorem smul_sum_translates_eq (H : Subgroup (baseGaloisGroup p)) (Q : Finset (baseGaloisGroup p))
    (hQ : ∀ q ∈ Q, q ∈ cyclotomicCharKer p) (hu : ∀ g ∈ cyclotomicCharKer p, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H)
    (z : Cb) (hz : isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) z) (g : baseGaloisGroup p) (hg : g ∈ cyclotomicCharKer p) :
    g • ∑ q ∈ Q, q • z = ∑ q ∈ Q, q • z :=
  smul_sum_coset_translates (cyclotomicCharKer p) H Q hQ hu z
    (fun σ h1 h0 => hz σ (Subgroup.mem_inf.2 ⟨h1, h0⟩)) g hg

theorem exists_mem_inf_cyclotomicCharKer (H : Subgroup (baseGaloisGroup p)) (Q : Finset (baseGaloisGroup p))
    (hQ : ∀ q ∈ Q, q ∈ cyclotomicCharKer p) (hu : ∀ g ∈ cyclotomicCharKer p, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H) :
    ∃ q0 ∈ Q, q0 ∈ H ⊓ cyclotomicCharKer p := by
  obtain ⟨q, ⟨hq, hqH⟩, -⟩ := hu 1 (cyclotomicCharKer p).one_mem
  refine ⟨q, hq, Subgroup.mem_inf.2 ⟨?_, hQ q hq⟩⟩
  have : q⁻¹ ∈ H := by simpa using hqH
  simpa using H.inv_mem this

theorem exists_coords_norm_le_traceGram (TD : CyclotomicTiltData p Cb) (H : Subgroup (baseGaloisGroup p))
    (Q : Finset (baseGaloisGroup p)) (hQ : ∀ q ∈ Q, q ∈ cyclotomicCharKer p)
    (hu : ∀ g ∈ cyclotomicCharKer p, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H) {n : ℕ} (hn : Q.card = n)
    (e : Fin n → Cb) (he : ∀ i, isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) (e i) ∧ ‖e i‖ ≤ 1)
    (hd : (traceGramMatrix Q e).det ≠ 0) (x : Cb) (hx : isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) x) :
    ∃ a : Fin n → Cb, (∀ i, a i ∈ (tiltKerChiFixed p : Set Cb)) ∧ x = ∑ i, a i * e i ∧
      ∀ i, ‖a i‖ ≤ ‖(traceGramMatrix Q e).det‖⁻¹ * ‖x‖ := by
  classical
  obtain ⟨q0, hq0, hq0H⟩ := exists_mem_inf_cyclotomicCharKer H Q hQ hu
  have hn0 : 0 < n := by
    rw [← hn]; exact Finset.card_pos.2 ⟨q0, hq0⟩
  set G := traceGramMatrix Q e with hG
  set w : Fin n → Cb := fun j => ∑ q ∈ Q, q • (e j * x) with hw
  set a : Fin n → Cb := (G.det)⁻¹ • (G.adjugate.mulVec w) with ha
  have hfixm : ∀ z : Cb, isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) z → ∀ g ∈ cyclotomicCharKer p,
      g • ∑ q ∈ Q, q • z = ∑ q ∈ Q, q • z := fun z hz g hg => smul_sum_translates_eq H Q hQ hu z hz g hg
  have hmulfix : ∀ y z : Cb, isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) y → isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) z →
      isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) (y * z) := fun y z hy hz σ hσ => by
    rw [smul_mul', hy σ hσ, hz σ hσ]
  have hGfix : ∀ g ∈ cyclotomicCharKer p, ∀ i j, g • G i j = G i j := fun g hg i j =>
    hfixm _ (hmulfix _ _ (he i).1 (he j).1) g hg
  have hwfix : ∀ g ∈ cyclotomicCharKer p, ∀ j, g • w j = w j := fun g hg j =>
    hfixm _ (hmulfix _ _ (he j).1 hx) g hg
  have hafix : ∀ i, a i ∈ (tiltKerChiFixed p : Set Cb) := by
    intro i g hg
    let f : Cb →+* Cb := MulSemiringAction.toRingHom (baseGaloisGroup p) Cb g
    have hf : ∀ z, f z = g • z := fun z => rfl
    have hfG : f.mapMatrix G = G := by
      ext k l; rw [RingHom.mapMatrix_apply, Matrix.map_apply, hf, hGfix g hg]
    have hdet : f G.det = G.det := by rw [RingHom.map_det, hfG]
    have hadj : ∀ k l, f (G.adjugate k l) = G.adjugate k l := by
      intro k l
      have := congrFun (congrFun (RingHom.map_adjugate f G) k) l
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, hfG] at this
      exact this
    rw [← hf]
    simp only [ha, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, map_mul, map_inv₀,
      map_sum, hdet, hadj]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf (w j), hwfix g hg j]
  have hGa : G.mulVec a = w := by
    rw [ha, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hd, one_smul]
  refine ⟨a, hafix, ?_, ?_⟩
  ·
    set y := x - ∑ i, a i * e i with hy
    have hyfix : isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) y := by
      intro σ hσ
      rw [hy, smul_sub, Finset.smul_sum, hx σ hσ]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul', hafix i σ (Subgroup.mem_inf.1 hσ).2, (he i).1 σ hσ]
    have horth : ∀ j, ∑ q : Q, translatesVector Q (e j) q * translatesVector Q y q = 0 := by
      intro j
      have h1 : ∀ q ∈ Q, q • (e j * y) = q • (e j * x) - ∑ i, a i * q • (e j * e i) := by
        intro q hq
        rw [hy, mul_sub, smul_sub, Finset.mul_sum, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show e j * (a i * e i) = a i * (e j * e i) by ring, smul_mul',
          hafix i q (hQ q hq)]
      calc ∑ q : Q, translatesVector Q (e j) q * translatesVector Q y q
          = ∑ q ∈ Q, q • (e j * y) := by
            simp only [translatesVector, ← smul_mul']
            exact Finset.sum_coe_sort Q (fun q => q • (e j * y))
        _ = w j - ∑ i, G j i * a i := by
            rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum, mul_comm]
            rfl
        _ = 0 := by
            have := congrFun hGa j
            simp only [Matrix.mulVec, dotProduct] at this
            rw [this, sub_self]
    have hcol := eq_zero_of_pairing_spanning_eq_zero Q (fun i => translatesVector Q (e i))
      (span_translatesVector_eq_top Q hn hn0 e hd) (translatesVector Q y) horth
    have h0 := congrFun hcol ⟨q0, hq0⟩
    simp only [translatesVector, Pi.zero_apply] at h0
    rw [hyfix q0 hq0H] at h0
    exact (sub_eq_zero.1 h0)
  · intro i
    have hGle : ∀ k l, ‖G k l‖ ≤ 1 := by
      intro k l
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun q _ => ?_
      rw [TD.isom, norm_mul]
      exact mul_le_one₀ (he k).2 (norm_nonneg _) (he l).2
    have hwle : ∀ j, ‖w j‖ ≤ ‖x‖ := by
      intro j
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun q _ => ?_
      rw [TD.isom, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (he j).2
    simp only [ha, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (norm_nonneg _))
    simp only [Matrix.mulVec, dotProduct]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => ?_
    rw [norm_mul]
    calc ‖G.adjugate i j‖ * ‖w j‖ ≤ 1 * ‖x‖ :=
          mul_le_mul (norm_adjugate_le_one_of_entries G hGle i j) (hwle j) (norm_nonneg _) zero_le_one
      _ = ‖x‖ := one_mul _

theorem span_integral_fixed_translates_eq_top (TD : CyclotomicTiltData p Cb) (H : Subgroup (baseGaloisGroup p))
    (hH : IsOpen (H : Set (baseGaloisGroup p))) (Q : Finset (baseGaloisGroup p))
    (hQ : ∀ q ∈ Q, q ∈ cyclotomicCharKer p) (hu : ∀ g ∈ cyclotomicCharKer p, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H) :
    Submodule.span Cb (translatesVector Q ''
      {x : Cb | isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) x ∧ ‖x‖ ≤ 1}) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨f, hf0, hfk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let S : Submonoid Cb :=
    { carrier := {x | isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) x ∧ ‖x‖ ≤ 1}
      mul_mem' := fun {a b} ha hb => ⟨fun σ hσ => by rw [smul_mul', ha.1 σ hσ, hb.1 σ hσ],
        by rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
      one_mem' := ⟨fun σ _ => smul_one σ, by simp⟩ }
  let φ : Q → (S →* Cb) := fun q =>
    (MulSemiringAction.toRingHom (baseGaloisGroup p) Cb q.1).toMonoidHom.comp S.subtype
  have hφ : Function.Injective φ := by
    intro a b hab
    by_contra hab'
    have hne' : a.1 ≠ b.1 := fun h => hab' (Subtype.ext h)
    have hnot : a.1⁻¹ * b.1 ∉ H := by
      intro h
      exact hne' ((hu b.1 (hQ _ b.2)).unique ⟨a.2, h⟩ ⟨b.2, by simp [H.one_mem]⟩)
    have hK : a.1⁻¹ * b.1 ∈ cyclotomicCharKer p :=
      (cyclotomicCharKer p).mul_mem ((cyclotomicCharKer p).inv_mem (hQ _ a.2)) (hQ _ b.2)
    obtain ⟨x, hx, hxm⟩ := TD.faithful H hH _ hK hnot
    have hab2 : a.1 • x ≠ b.1 • x := fun h => hxm (by rw [mul_smul, ← h, ← mul_smul,
      inv_mul_cancel, one_smul])
    have key : ∀ y : S, a.1 • (y : Cb) = b.1 • (y : Cb) := fun y => DFunLike.congr_fun hab y
    by_cases hx1 : ‖x‖ ≤ 1
    · exact hab2 (key ⟨x, hx, hx1⟩)
    · have hx0 : x ≠ 0 := by rintro rfl; simp at hx1
      have hxi : x⁻¹ ∈ S := ⟨fun σ hσ => by rw [smul_inv'', hx σ hσ], by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hx1))⟩
      have := key ⟨x⁻¹, hxi⟩
      simp only [smul_inv''] at this
      exact hab2 (inv_injective this)
  have hli := (linearIndependent_monoidHom S Cb).comp φ hφ
  rw [Fintype.linearIndependent_iff] at hli
  set c : Q → Cb := fun q => f (fun j => if q = j then 1 else 0) with hc
  have hc0 := hli c (by
    funext s
    have hs : translatesVector Q (s : Cb) ∈ LinearMap.ker f :=
      hfk (Submodule.subset_span ⟨s.1, s.2, rfl⟩)
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at hs
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.zero_apply]
    rw [← hs]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [φ, translatesVector, hc, mul_comm])
  apply hf0
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  have := hc0 q
  simp only [hc] at this
  rw [this, smul_zero]

theorem exists_traceGramMatrix_det_ne_zero (TD : CyclotomicTiltData p Cb) (H : Subgroup (baseGaloisGroup p))
    (hH : IsOpen (H : Set (baseGaloisGroup p))) (Q : Finset (baseGaloisGroup p))
    (hQ : ∀ q ∈ Q, q ∈ cyclotomicCharKer p) (hu : ∀ g ∈ cyclotomicCharKer p, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H)
    {d : ℕ} (hd : Q.card = d + 1) :
    ∃ e : Fin (d + 1) → Cb, e 0 = 1 ∧
      (∀ i, isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) (e i) ∧ ‖e i‖ ≤ 1) ∧
      (traceGramMatrix Q e).det ≠ 0 := by
  classical
  set t : Set Cb := {x : Cb | isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) x ∧ ‖x‖ ≤ 1} with ht
  have h1t : (1 : Cb) ∈ t := ⟨fun σ _ => smul_one σ, by simp⟩
  obtain ⟨q0, hq0, -⟩ := exists_mem_inf_cyclotomicCharKer H Q hQ hu
  have hcol1 : translatesVector Q (1 : Cb) ≠ 0 := by
    intro h
    have := congrFun h ⟨q0, hq0⟩
    simp [translatesVector] at this
  have hs : LinearIndepOn Cb (translatesVector Q) {(1 : Cb)} :=
    (linearIndepOn_singleton_iff Cb).2 hcol1
  obtain ⟨b, hbt, h1b, hspan, hbli⟩ :=
    exists_linearIndepOn_extension hs (Set.singleton_subset_iff.2 h1t)
  have hspanT := span_integral_fixed_translates_eq_top TD H hH Q hQ hu
  have hli : LinearIndependent Cb (fun x : b => translatesVector Q (x : Cb)) := hbli
  have htop : ⊤ ≤ Submodule.span Cb (Set.range fun x : b => translatesVector Q (x : Cb)) := by
    rw [← hspanT, Submodule.span_le]
    refine hspan.trans ?_
    rw [Set.image_eq_range]
  let bb := Basis.mk hli htop
  have hcard : Nat.card b = d + 1 := by
    rw [← Module.finrank_eq_nat_card_basis bb, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hd]
  have hfin : Finite b := Nat.finite_of_card_ne_zero (by omega)
  let E0 : b ≃ Fin (d + 1) := (Finite.equivFin b).trans (finCongr hcard)
  let E : b ≃ Fin (d + 1) := E0.trans (Equiv.swap (E0 ⟨1, h1b rfl⟩) 0)
  refine ⟨fun i => (E.symm i : Cb), ?_, fun i => hbt (E.symm i).2, ?_⟩
  · show ((E.symm 0 : b) : Cb) = 1
    have : E.symm 0 = ⟨1, h1b rfl⟩ := by
      apply E.injective
      simp [E, Equiv.swap_apply_right]
    rw [this]
  ·
    intro hdet
    obtain ⟨c, hc0, hcv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    apply hc0
    have hliE : LinearIndependent Cb (fun i => translatesVector Q ((E.symm i : b) : Cb)) :=
      hli.comp E.symm E.symm.injective
    have hspE : Submodule.span Cb (Set.range fun i => translatesVector Q ((E.symm i : b) : Cb)) = ⊤ := by
      have : (Set.range fun i => translatesVector Q ((E.symm i : b) : Cb)) =
          Set.range fun x : b => translatesVector Q (x : Cb) := by
        ext v; constructor
        · rintro ⟨i, rfl⟩; exact ⟨E.symm i, rfl⟩
        · rintro ⟨x, rfl⟩; exact ⟨E x, by simp⟩
      rw [this]; exact eq_top_iff.2 htop
    set W : Q → Cb := ∑ i, c i • translatesVector Q ((E.symm i : b) : Cb) with hW
    have hW0 : W = 0 := by
      refine eq_zero_of_pairing_spanning_eq_zero Q _ hspE W fun j => ?_
      have := congrFun hcv j
      simp only [Matrix.mulVec, dotProduct, traceGramMatrix_apply, Pi.zero_apply] at this
      rw [← this, hW]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by ring
    exact funext (Fintype.linearIndependent_iff.1 hliE c hW0)

theorem le_norm_det_traceGramMatrix_frobenius_root (Q : Finset (baseGaloisGroup p)) {n : ℕ} (H : Subgroup (baseGaloisGroup p)) (e : Fin n → Cb)
    (he : ∀ i, isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) (e i) ∧ ‖e i‖ ≤ 1)
    (hd : (traceGramMatrix Q e).det ≠ 0) (ep : ℝ) (hep : 0 < ep) :
    ∃ N : ℕ, (∀ i, isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) ((iterateFrobeniusEquiv Cb p N).symm (e i)) ∧
        ‖(iterateFrobeniusEquiv Cb p N).symm (e i)‖ ≤ 1) ∧
      (p : ℝ) ^ (-ep) ≤
        ‖(traceGramMatrix Q (fun i => (iterateFrobeniusEquiv Cb p N).symm (e i))).det‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr : (1 : ℝ) < (p : ℝ) ^ ep := Real.one_lt_rpow hp1 hep
  have hD : 0 < ‖(traceGramMatrix Q e).det‖ := norm_pos_iff.2 hd
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖(traceGramMatrix Q e).det‖⁻¹) hr
  set ψ := (iterateFrobeniusEquiv Cb p N).symm with hψ
  have hG : traceGramMatrix Q (fun i => ψ (e i)) =
      (ψ : Cb →+* Cb).mapMatrix (traceGramMatrix Q e) := by
    ext i j
    simp only [traceGramMatrix, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      RingEquiv.coe_toRingHom, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← map_mul, hψ, smul_iterateFrobeniusEquiv_symm₂]
  refine ⟨N, fun i => ⟨fun σ hσ => by rw [smul_iterateFrobeniusEquiv_symm₂, (he i).1 σ hσ], ?_⟩, ?_⟩
  · by_contra h
    push_neg at h
    have h2 := pow_le_pow_left₀ zero_le_one h.le (p ^ N)
    rw [one_pow, norm_iterateFrobeniusEquiv_symm_pow] at h2
    have := (he i).2
    have hpn : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
    have h3 : (1 : ℝ) < ‖ψ (e i)‖ ^ (p ^ N) := one_lt_pow₀ h hpn.ne'
    rw [hψ, norm_iterateFrobeniusEquiv_symm_pow] at h3
    linarith
  · rw [hG, ← RingHom.map_det]
    by_contra! h
    have hx0 : 0 ≤ ‖(ψ : Cb →+* Cb) (traceGramMatrix Q e).det‖ := norm_nonneg _
    have hpn : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
    have h2 : ‖(ψ : Cb →+* Cb) (traceGramMatrix Q e).det‖ ^ (p ^ N) < ((p : ℝ) ^ (-ep)) ^ (p ^ N) :=
      pow_lt_pow_left₀ h hx0 hpn.ne'
    have h3 : ‖(ψ : Cb →+* Cb) (traceGramMatrix Q e).det‖ ^ (p ^ N) = ‖(traceGramMatrix Q e).det‖ := by
      rw [RingEquiv.coe_toRingHom, hψ, norm_iterateFrobeniusEquiv_symm_pow]
    rw [h3] at h2
    have hle1 : (p : ℝ) ^ (-ep) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by linarith)
    have hpos : 0 < (p : ℝ) ^ (-ep) := Real.rpow_pos_of_pos (by linarith) _
    have hNp : N ≤ p ^ N := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    have h4 : ((p : ℝ) ^ (-ep)) ^ (p ^ N) ≤ ((p : ℝ) ^ (-ep)) ^ N :=
      pow_le_pow_of_le_one hpos.le hle1 hNp
    have h5 : ((p : ℝ) ^ (-ep)) ^ N = (((p : ℝ) ^ ep) ^ N)⁻¹ := by
      rw [Real.rpow_neg (by linarith), inv_pow]
    have h6 : (((p : ℝ) ^ ep) ^ N)⁻¹ < ‖(traceGramMatrix Q e).det‖ := by
      rw [inv_lt_comm₀ (by positivity) hD]; exact hN
    linarith

theorem tiltAlmostOrthonormalBasis_holds (TD : CyclotomicTiltData p Cb) : tiltAlmostOrthonormalBasis p TD := by
  intro H hH _ ep hep
  obtain ⟨Q, hQ', hu'⟩ := exists_representatives_inf_cyclotomicCharKer p H ⊤ hH
  have hQ : ∀ q ∈ Q, q ∈ cyclotomicCharKer p := fun q hq => (Subgroup.mem_inf.1 (hQ' q hq)).2
  have hu : ∀ g ∈ cyclotomicCharKer p, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H := fun g hg =>
    hu' g (Subgroup.mem_inf.2 ⟨Subgroup.mem_top _, hg⟩)
  obtain ⟨q0, hq0, -⟩ := exists_mem_inf_cyclotomicCharKer H Q hQ hu
  obtain ⟨d, hd⟩ : ∃ d, Q.card = d + 1 :=
    ⟨Q.card - 1, by have := Finset.card_pos.2 ⟨q0, hq0⟩; omega⟩
  obtain ⟨e, he0, he, hdet⟩ := exists_traceGramMatrix_det_ne_zero TD H hH Q hQ hu hd
  obtain ⟨N, he', hdet'⟩ := le_norm_det_traceGramMatrix_frobenius_root Q H e he hdet ep hep
  set e' : Fin (d + 1) → Cb := fun i => (iterateFrobeniusEquiv Cb p N).symm (e i) with he'def
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpos : 0 < (p : ℝ) ^ (-ep) := Real.rpow_pos_of_pos (by linarith) _
  have hD : 0 < ‖(traceGramMatrix Q e').det‖ := lt_of_lt_of_le hpos hdet'
  refine ⟨d, Q, e', hQ, hu, hd, ?_, fun i => ⟨(he' i).2, (he' i).1⟩, hdet', ?_⟩
  · simp only [he'def, he0, map_one]
  · intro x hx
    obtain ⟨a, ha, hxa, hab⟩ := exists_coords_norm_le_traceGram TD H Q hQ hu hd e' he' (norm_pos_iff.1 hD) x hx
    refine ⟨a, ha, hxa, fun i => (hab i).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have : (p : ℝ) ^ ep = ((p : ℝ) ^ (-ep))⁻¹ := by rw [Real.rpow_neg (by linarith), inv_inv]
    rw [this]
    exact inv_anti₀ hpos hdet'

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
