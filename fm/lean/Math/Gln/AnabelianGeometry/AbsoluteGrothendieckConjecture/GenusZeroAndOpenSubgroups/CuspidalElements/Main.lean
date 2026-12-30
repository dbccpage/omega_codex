import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspOrthogonality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspidalElements
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ORC
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem dvd_card_of_isPGroup_no_fixed_point {Q Om : Type} [Group Q] [MulAction Q Om] [Finite Om] (hQ : IsPGroup p Q)
    (hno : ∀ o : Om, ∃ q : Q, q • o ≠ o) : p ∣ Nat.card Om := by
  have h := hQ.card_modEq_card_fixedPoints Om
  have : IsEmpty (MulAction.fixedPoints Q Om) :=
    ⟨fun ⟨o, ho⟩ => by obtain ⟨q, hq⟩ := hno o; exact hq (ho q)⟩
  rw [Nat.card_of_isEmpty (α := MulAction.fixedPoints Q Om)] at h
  exact (Nat.modEq_zero_iff_dvd).1 h

theorem exists_fixed_point_of_invariant_sum_ne_zero {Q Om : Type} [Group Q] [MulAction Q Om] [Fintype Om] (hQ : IsPGroup p Q) (q : Q)
    (m : Om → ZMod (p ^ 1)) (hm : ∀ o, m (q⁻¹ • o) = m o) (hs : ∑ o, m o ≠ 0) :
    ∃ o : Om, q • o = o := by
  classical
  by_contra hno
  push Not at hno
  apply hs
  let S : Subgroup Q :=
    { carrier := {h | ∀ o, m (h • o) = m o}
      one_mem' := fun o => by rw [one_smul]
      mul_mem' := fun {a b} ha hb o => by rw [mul_smul, ha, hb]
      inv_mem' := fun {a} ha o => by
        have := ha (a⁻¹ • o)
        rw [smul_inv_smul] at this
        exact this.symm }
  have hqS : q ∈ S := by
    have : q⁻¹ ∈ S := hm
    simpa using S.inv_mem this
  have hcard : ∀ v, p ∣ (Finset.univ.filter fun o => m o = v).card := by
    intro v
    let _ : MulAction S {o // m o = v} :=
      { smul := fun h o => ⟨(h : Q) • o.1, (h.2 o.1).trans o.2⟩
        one_smul := fun o => Subtype.ext (one_smul Q o.1)
        mul_smul := fun a b o => Subtype.ext (mul_smul (a : Q) (b : Q) o.1) }
    have := dvd_card_of_isPGroup_no_fixed_point p (hQ.to_subgroup S) (Om := {o // m o = v})
      (fun o => ⟨⟨q, hqS⟩, fun h => hno o.1 (congrArg Subtype.val h)⟩)
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  have h1 := Finset.sum_comp (s := Finset.univ) (fun v : ZMod (p ^ 1) => v) m
  rw [h1]
  refine Finset.sum_eq_zero fun v _ => ?_
  obtain ⟨k, hk⟩ := hcard v
  rw [hk, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff (p * k) (p ^ 1)).2 (by simp), zero_mul]

theorem isLocallyConstant_finset_sum₂ {X ι M : Type} [TopologicalSpace X] [AddCommMonoid M] (s : Finset ι)
    (f : ι → X → M) (h : ∀ b ∈ s, IsLocallyConstant (f b)) :
    IsLocallyConstant (fun v => ∑ b ∈ s, f b v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const (0 : M)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem isPGroup_multiplicative_zmod_pow_one : IsPGroup p (Multiplicative (ZMod (p ^ 1))) := by
  intro y
  refine ⟨1, ?_⟩
  rw [← ofAdd_toAdd y, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {n G : ℕ}

theorem exists_conj_mem_cusp_group_mod_normal [CompactSpace D] {x : Fin n → F} {A B : Fin G → (⊤ : Subgroup D)} {i i' : F →* D}
    {r : D →* F} {t : Fin n → D} {c0 : Fin n} (hD : Dbl p x A B i i' r t c0) (N : Subgroup D)
    [N.Normal] (hN : IsOpen (N : Set D)) (c c' : F) (s : D) (hs : s * i c * s⁻¹ = i' c') :
    ∃ (b : Fin n) (g : D) (j : ℤ), (i (x b) ^ j)⁻¹ * (g⁻¹ * (i c * g)) ∈ N := by
  classical
  have : Finite (D ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  have : ∀ b, Fintype (CuspCosetSpace N (i (x b))) := fun b => Fintype.ofFinite _
  have : Fact (1 < p ^ 1) := ⟨by simpa using (Fact.out : p.Prime).one_lt⟩
  have hQp : IsPGroup p (D ⧸ N) := by
    obtain ⟨m, hm⟩ := hD.1 N hN inferInstance
    exact IsPGroup.of_card (n := m) (by rw [← Subgroup.index_eq_card, hm])
  choose Dd hlc hcoc hDi hDi' hDt using fun b => exists_cosetCocycle_double p hD N hN 1 b
  obtain ⟨hPD, -, hi, hi', -, -, -, ht0, hrel, huniv, -⟩ := hD
  have hs1 : ∀ (b : Fin n) (P : Prop) [Decidable P],
      ∑ o, (if P then basePointIndicator p N (i (x b)) 1 o else 0) = if P then 1 else 0 := by
    intro b P _
    split_ifs
    · exact basePointIndicator_sum p N _ 1
    · simp
  have hs2 : ∀ (b : Fin n) (P : Prop) [Decidable P] (q : D ⧸ N),
      ∑ o, (if P then basePointIndicator p N (i (x b)) 1 (q⁻¹ • o) else 0) = if P then 1 else 0 := by
    intro b P _ q
    split_ifs
    · exact basePointIndicator_sum_smul p N _ 1 q
    · simp
  let Aa : D → ZMod (p ^ 1) := fun v => ∑ b, ∑ o, Dd b v o
  have hAmul : ∀ u u', Aa (u * u') = Aa u + Aa u' := by
    intro u u'
    simp only [Aa, isCosetCocycle_sum_mul p N _ 1 _ (hcoc _), Finset.sum_add_distrib]
  have hAlc : IsLocallyConstant Aa :=
    isLocallyConstant_finset_sum₂ Finset.univ _ fun b _ => (hlc b).comp (fun φ => ∑ o, φ o)
  have hAi : ∀ y, Aa (i y) = 0 := fun y => by simp [Aa, hDi]
  have hAi' : ∀ y, Aa (i' y) = 0 := fun y => by
    simp only [Aa, hDi', Finset.sum_sub_distrib, hs1, hs2, sub_self, Finset.sum_const_zero]
  have hAt : ∀ b, Aa (t b) = 0 := fun b => by
    simp only [Aa, hDt, Finset.sum_sub_distrib, hs1, hs2]
    simp
  have hA0 : ∀ v, Aa v = 0 := by
    let _ : TopologicalSpace (Multiplicative (ZMod (p ^ 1))) := ⊥
    have : DiscreteTopology (Multiplicative (ZMod (p ^ 1))) := ⟨rfl⟩
    let Ah : D →* Multiplicative (ZMod (p ^ 1)) :=
      MonoidHom.mk' (fun v => Multiplicative.ofAdd (Aa v)) (fun u u' => by rw [hAmul, ofAdd_add])
    obtain ⟨h0, -, huq⟩ := huniv (Multiplicative (ZMod (p ^ 1))) (proP_of_finite_isPGroup₂ p (isPGroup_multiplicative_zmod_pow_one p)) 1 1
      (fun _ => 1) continuous_const continuous_const rfl (fun b => by simp)
    have e1 := huq Ah ⟨(hAlc.comp Multiplicative.ofAdd).continuous,
      fun y => by simp [Ah, hAi], fun y => by simp [Ah, hAi'], fun b => by simp [Ah, hAt]⟩
    have e2 := huq 1 ⟨continuous_const, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    intro v
    have := DFunLike.congr_fun (e1.trans e2.symm) v
    simpa [Ah] using this
  let e : ∀ b, CuspCosetSpace N (i (x b)) → ZMod (p ^ 1) :=
    fun b o => if c0 = b then basePointIndicator p N (i (x b)) 1 o else 0
  let m : ∀ b, CuspCosetSpace N (i (x b)) → ZMod (p ^ 1) :=
    fun b o => Dd b s⁻¹ o + e b ((((s⁻¹ : D) : D ⧸ N))⁻¹ • o)
  have heq : i c * s⁻¹ = s⁻¹ * i' c' := by rw [← hs]; group
  have hinv : ∀ b o, m b ((((i c : D) : D ⧸ N))⁻¹ • o) = m b o := by
    intro b o
    have h1 := hcoc b (i c) s⁻¹ o
    have h2 := hcoc b s⁻¹ (i' c') o
    rw [hDi, zero_add, heq, h2, hDi'] at h1
    have h3 : (((s⁻¹ : D) : D ⧸ N))⁻¹ • (((i c : D) : D ⧸ N))⁻¹ • o =
        (((i' c' : D) : D ⧸ N))⁻¹ • (((s⁻¹ : D) : D ⧸ N))⁻¹ • o := by
      rw [smul_smul, smul_smul, ← mul_inv_rev, ← mul_inv_rev, ← QuotientGroup.mk_mul,
        ← QuotientGroup.mk_mul, heq]
    simp only [m, e]
    rw [← h1, h3]
    ring
  have hsum : ∑ b, ∑ o, m b o = 1 := by
    simp only [m, e, Finset.sum_add_distrib, hs2]
    have : ∑ b, ∑ o, Dd b s⁻¹ o = 0 := hA0 s⁻¹
    rw [this]
    simp
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ b, ∑ o, m b o ≠ 0 by rw [hsum]; exact one_ne_zero)
  obtain ⟨o, ho⟩ := exists_fixed_point_of_invariant_sum_ne_zero p hQp ((i c : D) : D ⧸ N) (m b) (hinv b) hb
  obtain ⟨g, rfl⟩ := cuspCosetPoint_surj N (i (x b)) o
  rw [smul_cuspCosetPoint] at ho
  unfold cuspCosetPoint at ho
  have h4 := (QuotientGroup.eq.1 ho.symm)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h4
  refine ⟨b, g, j, ?_⟩
  rw [← QuotientGroup.eq]
  simpa using hj
end

theorem cusp_closed {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] {n : ℕ} (x : Fin n → F) : IsClosed (Cusp x) := by
  have h : Cusp x = ⋃ b, (fun q : F × F => q.1 * q.2 * q.1⁻¹) ''
      ((Set.univ : Set F) ×ˢ (Cyc (x b) : Set F)) := by
    ext d
    simp only [Cusp, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Set.mem_prod, Set.mem_univ,
      true_and, Prod.exists, SetLike.mem_coe]
    refine exists_congr fun b => exists_congr fun t => ?_
    have := CuspGroups₂.grp_cyc_map (MulAut.conj t).toMonoidHom
      ((continuous_const.mul continuous_id).mul continuous_const) (x b)
    have h2 : (MulAut.conj t).toMonoidHom (x b) = t * x b * t⁻¹ := rfl
    rw [h2] at this
    rw [this, Subgroup.mem_map]
    rfl
  rw [h]
  refine isClosed_iUnion_of_finite fun b => ?_
  refine (IsCompact.image ?_ ?_).isClosed
  · exact isCompact_univ.prod (Subgroup.isClosed_topologicalClosure _).isCompact
  · exact (continuous_fst.mul continuous_snd).mul continuous_fst.inv

theorem noncuspidalNotConjIntoMirror_holds : NoncuspidalNotConjIntoMirror p := by
  intro F _ _ _ _ _ _ g n α β x hPF hM D _ _ _ _ _ _ G A B i i' r t c0 hD c c' s hs
  have hr : Continuous r := hD.2.2.2.2.1
  have hri : ∀ z, r (i z) = z := hD.2.2.2.2.2.1
  by_contra hc
  have hU : IsOpen {z : F | c * z ∈ (Cusp x)ᶜ} :=
    (cusp_closed x).isOpen_compl.preimage (continuous_const.mul continuous_id)
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    (by simpa using hc)
  let M : Subgroup F := H.toSubgroup
  have hMn : M.Normal := H.isNormal'
  have hMo : IsOpen (M : Set F) := H.isOpen'
  have : (M.comap r).Normal := hMn.comap r
  obtain ⟨b, g', j, hj⟩ := exists_conj_mem_cusp_group_mod_normal p hD (M.comap r) (hMo.preimage hr) c c' s hs
  have h1 : (x b ^ j)⁻¹ * ((r g')⁻¹ * (c * r g')) ∈ M := by
    have : r ((i (x b) ^ j)⁻¹ * (g'⁻¹ * (i c * g'))) ∈ M := hj
    simpa [hri] using this
  have h2 : c⁻¹ * (r g' * x b ^ j * (r g')⁻¹) ∈ M := by
    have := M.inv_mem (hMn.conj_mem _ h1 (r g'))
    convert this using 1
    group
  have h3 := hH h2
  apply h3
  show c * (c⁻¹ * (r g' * x b ^ j * (r g')⁻¹)) ∈ Cusp x
  rw [mul_inv_cancel_left]
  refine ⟨b, r g', ?_⟩
  rw [← conj_zpow]
  exact Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers _ j)

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspidalElements
