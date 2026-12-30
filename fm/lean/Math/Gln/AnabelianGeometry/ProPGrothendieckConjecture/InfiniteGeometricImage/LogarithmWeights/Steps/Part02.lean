import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Leaves

noncomputable section
namespace ProPGrothendieck.SO.P
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
theorem noPlaneInnerError_of_jumpAlongLeaf (lj : JumpAlongLeaf) (ot : MomentDifferencesInfiniteSupport) (i : InnerMapsOnPlane) : NoPlaneInnerError := by
  intro p _ Q _ _ _ _ _ _ g a b G p2 pp sf i1 i2 E _ _ _ _ κ c sm θ d U su op α β x A a0 pn m le wk nw sg
  obtain ⟨k1, k2, k3, ⟨s, hs, s1, xs⟩, go, z⟩ := i p Q g a b G p2 pp sf i1 i2 E κ c sm θ d U su op α β x A a0 pn le _ rfl
  obtain ⟨z, lw⟩ := z _ wk
  obtain ⟨e, ot⟩ := ot p Q g a b G p2 pp sf i1 i2 E κ c sm θ d U su op
  have L := lj p Q g a b G p2 pp sf i1 i2 E κ c sm θ d U su op α β x A a0 pn _ k1 k2 k3 m z sg nw lw
  obtain ⟨r, hr, o, st⟩ := exists_inverse_mem_Ch hs
  obtain ⟨w, n, n0, h1, h2⟩ := L s hs r hr (fun y q => st y (xs y q)) s1 (go s hs s1)
  rw [o] at h1 h2
  have F : ∀ t ∈ FiniteOrderCharacters₂ p U, t ≠ 1 → t ≠ r → tj θ e 1 (t * s) = tj θ e 1 t ∧ tj θ e 2 (t * s) = tj θ e 2 t := fun t ht t1 tr => by
    have u : t * s * r = t := by rw [mul_assoc, o, mul_one]
    have v : t * s ≠ 1 := fun q => tr (by rw [← u, q, one_mul])
    have ts : t * s ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.mul ht hs
    obtain ⟨_, k, -, a1, a2⟩ := L t ht s hs xs t1 (go t ht t1)
    obtain ⟨_, l, -, -, b2⟩ := L _ ts r hr (fun y q => st y (xs y q)) v (go _ ts v)
    rw [u] at b2
    simp only [tj, if_neg t1, if_neg v] at a1 a2 b2 ⊢
    refine ⟨a1, ?_⟩
    have : 2 * α * β * ((k + l : ℕ) : ℂ_[p]) = 0 := by push_cast; linear_combination a2 + b2
    rcases mul_eq_zero.1 this with q | q
    · simpa [q] using a2
    · simpa [show k = 0 by have := Nat.cast_eq_zero.1 q; omega] using a2
  have f (j) (h : ∀ t ∈ FiniteOrderCharacters₂ p U, t ≠ 1 → t ≠ r → tj θ e j (t * s) = tj θ e j t) : {t | t ∈ FiniteOrderCharacters₂ p U ∧ tj θ e j (t * s) ≠ tj θ e j t}.Finite :=
    (Set.toFinite {1, r}).subset fun t m => by_contra fun q => m.2 (h t m.1 (not_or.1 q).1 (not_or.1 q).2)
  have k1 := ot 1 one_le_two s hs (f 1 fun t a b c => (F t a b c).1)
  have k2 := ot 2 le_rfl s hs (f 2 fun t a b c => (F t a b c).2)
  obtain rfl : e = w := by simp only [tj, if_neg s1, if_true, pow_one] at k1 h1; linear_combination k1 + h1
  obtain ⟨φ, u, v⟩ := sg
  have : 2 * α * β * n = 0 := by linear_combination h2 + k2
  simp only [mul_eq_zero, Nat.cast_eq_zero, n0 o, or_false, OfNat.ofNat_ne_zero, false_or] at this
  rcases this with rfl | rfl
  · exact a0 rfl
  · exact v.elim (·.ne' φ.map_zero) (·.1.ne φ.map_zero)
theorem unipotentSubgroupWeights_of_bilinearFormBlocks (cg : CompactAutomorphismGroups) (ph : WeightSignsExist) (ju : NoPlaneInnerError) (fm : LogarithmsOnLayer) (pl : PlanesFromVectors) (jh : NoPlaneConstantMoments) (r3 : R3) (wl : SingleWeightLifts) (hh : ConstantMomentsOrInnerKernel) (bl : BilinearFormBlocks) (nu : UnipotentLogsNilpotent) : UnipotentSubgroupWeights := by
  classical
  unfold PlanesFromVectors VirtuallySolubleAction.ForAllGroupRingPairs at pl
  unfold NoPlaneConstantMoments P.ForallUnipotentAtTorsion P.ForallWeightPlanes VirtuallySolubleAction.ForAllGroupRingPairs at jh
  unfold NoPlaneInnerError P.ForallWeightPlanes VirtuallySolubleAction.ForAllGroupRingPairs at ju
  intro p _ Y G D s q mo cp le vu hm q0 nr fl O cr N hN γ eo n0
  obtain ⟨-, c1, c2⟩ := cg p Y
  obtain ⟨n, n1, sm⟩ := (c1 s).2 hm.1
  obtain ⟨V, ω, Λ, hV, _, nd, f⟩ := fm p Y O cr
  obtain ⟨L, l1, l2, l3, -, l5, l6⟩ := f s q hm
  obtain ⟨u1, u2⟩ := nu p Y D O cp vu cr
  obtain ⟨⟨m, nl⟩, d₀, d1, d2⟩ := u2 N hN
  choose! u hu u3 using u1
  choose! M m1 m2 m3 _ using fun k (h : k ∈ D) => f k (u k) (hu k h)
  let N' : Module.End ℂ_[p] V := d₀.sum fun k a => a • M k
  have e (l : V) : (N' l).1 = N l := by
    rw [← d2 l ((hV _).1 l.2)]
    simp only [N', lw, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum, LinearMap.smul_apply, Submodule.coe_smul]
    exact Finset.sum_congr rfl fun k h => by simpa using congrArg (d₀ k • ·) (m1 k (d1 k h).1 1 one_ne_zero (by simpa using (d1 k h).2) l).symm
  have N0 : N' ≠ 0 := fun z => n0 fun l h => by rw [← e ⟨l, (hV l).2 h⟩, z]; rfl
  obtain ⟨k1, k2⟩ := l6 N' γ N0 fun l l' h => by rw [e, e, h]; exact eo l ((hV _).1 l.2)
  have c0 : (n : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 n1
  have k3 : ((n : ℂ_[p]) • L) * N' + (n * Λ γ) • N' = N' * ((n : ℂ_[p]) • L) := by rw [smul_mul_assoc, mul_smul_comm, ← k1, smul_add, mul_smul]
  have t (l : V) : lg (s ^ n) l.1 = ((n : ℂ_[p]) • L) l := (l1 n n1 sm l).trans (Nat.cast_smul_eq_nsmul _ _ _).symm
  obtain ⟨U, uo, cu, H⟩ := hh p Y G (s ^ n) mo (((c2 G mo.1).2.2 s).1 n n1 fl) sm O cr
  obtain ⟨d, j, w1, w2, w3, w4⟩ := wl p Y D (s ^ n) O cp vu sm (pow_mem nr n) cr U uo cu N hN (n * Λ γ) fun l h => by
    have := congrArg (fun A => (A ⟨l, (hV l).2 h⟩).1) k3
    simpa only [LinearMap.add_apply, Module.End.mul_apply, Submodule.coe_add, LinearMap.smul_apply (n * Λ γ), Submodule.coe_smul, ← t, e] using this
  obtain ⟨cd, -, c3⟩ := c2 D cp
  obtain ⟨-, c4, c5⟩ := c2 _ cd
  obtain ⟨Γ, g1, g2, g3, g4, -⟩ := (c4 inf_le_right).2 _ ((c3 _).2 sm.1 (pow_mem nr n)).1 sm
  have ag := ((c2 Γ g1).2.1 (g4.trans inf_le_left)).1
  have su : ∀ k ∈ (Finsupp.single (s ^ n) (1 : ℂ_[p])).support ∪ d.support, k ∈ Γ := fun k h => (Finset.mem_union.1 h).elim (fun h => Finset.mem_singleton.1 (Finsupp.support_single_subset h) ▸ g3)
    fun h => g2 ⟨(w1 k h).1, Subgroup.subset_closure (w1 k h).2⟩
  obtain ⟨⟨w, w0, b1⟩, b2⟩ := bl _ V ω ((n : ℂ_[p]) • L) N' (n * Λ (zC p q)) (n * Λ γ) nd (mul_ne_zero c0 (mt l3.1 q0)) N0 ⟨m, LinearMap.ext fun l => Subtype.ext (by
      have (i : ℕ) : ((N' ^ i) l).1 = (N ^ i) l := by
        induction i with
        | zero => rfl
        | succ i I => rw [pow_succ', pow_succ', Module.End.mul_apply, e, I]; rfl
      exact (this m).trans (nl _ ((hV _).1 l.2)))⟩ (fun a b => ⟨by simp [mul_assoc, ← l2, mul_add], by
      simp only [N', Finsupp.sum, LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib, LinearMap.smul_apply, map_smul, ← smul_add]
      exact Finset.sum_eq_zero fun k h => by rw [m2 k (d1 k h).1, (m3 k (d1 k h).1).2 (u3 k (d1 k h).1), zero_mul, smul_zero]⟩) k3 fun β v i v1 v2 v3 v4 => by
    by_contra! z
    have a0 : β - n * Λ γ ≠ 0 := by simpa using z.2 0 le_rfl
    have sg := ph _ _ β 0 a0 z.1 (by simpa using z.2)
    obtain ⟨x, a, pn⟩ := ag _ pl _ d U su cu.1 O V _ N' β _ v i uo (fun l => ⟨(hV _).1 l.2, by simpa [lw] using t l, (w2 _ ((hV _).1 l.2)).trans (e l).symm⟩) k3 v1 v2 v3 v4
    have A : ad (.single (s ^ n) 1) d 0 (n * Λ γ) = ad (.single (s ^ n) 1) d (β - n * Λ γ) β := by ext1; simp only [ad, sub_zero, sub_sub_cancel]
    simp only [IsOneWeightModulo, AdjointWordsNilpotent, A] at w3 w4
    rcases H with ⟨c, H⟩ | H
    · obtain ⟨-, E, _, _, _, _, κ, ct, rfl⟩ := g1
      exact ag _ jh _ d U su cu.1 _ β x a a0 pn _ (inf_le_left.trans (inf_le_inf_right _ g2)) ⟨_, le_rfl, by simp, by
        rintro _ ⟨k, rfl⟩; exact ((c5 _).2 (ct.comp (.prodMk_right k)) (g4 ⟨k, rfl⟩).2).2 U cu⟩ (r3 p Y _ U cd (fun k h => vu k h.1) cu) j c w3 (fun _ => w4) H sg
    · exact ag _ ju _ d U su cu.1 _ β x a a0 pn j g1.1 (fun S h => (w3 S h).imp fun b o => ⟨fun k y => H ⟨⟨le (o.1 k y).1.1.1, (o.1 k y).1.2⟩, (o.1 k y).2⟩, o.2⟩) (fun _ => .inr w4) sg
  refine ⟨⟨w, w0, (k2 w).1 (mul_left_cancel₀ c0 (by rw [b1]; ring))⟩, fun o l β i h y z => ?_⟩
  obtain ⟨y1, y2⟩ := l5 ⟨l, (hV l).2 h⟩ β i (fun o => z (by rw [show l = 0 from congrArg Subtype.val o, map_zero])) y
  have := b2 (by simpa using .inl ((k2 1).2 o |>.trans (by simp))) (n * Λ β) ⟨l, (hV l).2 h⟩ i (by rw [mul_smul, ← smul_sub, smul_pow, LinearMap.smul_apply, y1, smul_zero]) fun o => z ((e _).symm.trans (congrArg Subtype.val o))
  exact this.imp (fun o => y2 0 (by simpa [n1] using o)) (.imp (fun o => y2 1 (by simpa [n1] using o)) fun o => y2 2 (mul_left_cancel₀ c0 (by rw [o]; push_cast; ring)))
end ProPGrothendieck.SO.P
