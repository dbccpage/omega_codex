import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l8field : ST.l8field (p := p) := open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal in by
  intro C 𝒦 _ h𝒦 Vinf hV htri hdiag I _ V₀ hV₀ z₀ hz₀
  classical
  have : CompactSpace 𝒦.fixingSubgroup :=
    isCompact_iff_compactSpace.1 (IntermediateField.fixingSubgroup_isClosed 𝒦).isCompact
  have lti : IsLiftQ fun s : 𝒦.fixingSubgroup => (Vinf s.1).val :=
    ⟨fun a b => (congrArg Units.val (hV.crys.1.1.2.1 _ a.2 _ b.2)).trans (Units.val_mul _ _),
      hV.crys.1.1.2.2.domRestrict, fun s i k => (hV.one s.1 s.2 i k).trans_lt DomainFamilyAlgebra.norm_p⟩
  obtain ⟨Fi, fdi, memi⟩ := lti.finite
  choose F fdF memF using fun u => (hV₀ u).toIsLiftQ.finite
  have bound : ∀ c : I × Fin (2 * C.b + 1) × Fin (2 * C.b + 1), ∃ m : ℕ, ∀ s : 𝒦.fixingSubgroup,
      ‖(V₀ c.1 s - 1) c.2.1 c.2.2‖ ^ m ≤ ‖(p : PadicAlgCl p)‖ ^ 3 := by
    rintro ⟨u, i, k⟩
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := 𝒦.fixingSubgroup))
      (f := fun s => ‖(V₀ u s - 1) i k‖)
      ((((hV₀ u).cont.sub continuous_const).matrix_elem i k).norm.continuousOn)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
      (pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) : 0 < ‖(p : PadicAlgCl p)‖) 3)
      ((hV₀ u).res x i k)
    exact ⟨m, fun s => (pow_le_pow_left₀ (norm_nonneg _) (hx (Set.mem_univ s)) m).trans hm.le⟩
  choose m hm using bound
  obtain ⟨M, hM⟩ := Finite.exists_le m
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) M.succ_pos
  have π1 : ‖π‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) M.succ_ne_zero).1
    (by rw [← norm_pow, hπ]; exact DomainFamilyAlgebra.norm_p)
  have big : ∀ u s i k, ‖(V₀ u s - 1) i k‖ ≤ ‖π‖ ^ 3 := fun u s i k => by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) M.succ_ne_zero).1 ?_
    have h3 : (‖π‖ ^ 3) ^ M.succ = ‖(p : PadicAlgCl p)‖ ^ 3 := by
      rw [← pow_mul, mul_comm 3, pow_mul, ← norm_pow π, hπ]
    exact ((pow_le_pow_of_le_one (norm_nonneg _) ((hV₀ u).res s i k).le
      ((hM (u, i, k)).trans M.le_succ)).trans (hm (u, i, k) s)).trans h3.ge
  have := fdi
  have := fdF
  have := IntermediateField.adjoin.finiteDimensional (K := ℚ_[p]) (Algebra.IsIntegral.isIntegral π)
  refine ⟨Fi ⊔ (⨆ u, F u) ⊔ IntermediateField.adjoin ℚ_[p] {π}, inferInstance, fun E hE ϖ hϖ => ?_⟩
  obtain ⟨fdE, -, -, ϖ1, hdiv, hp3⟩ := hϖ
  have πE : π ∈ E := hE (le_sup_right (a := Fi ⊔ ⨆ u, F u) (IntermediateField.mem_adjoin_simple_self _ π))
  have πle : ‖π‖ ≤ ‖(ϖ : PadicAlgCl p)‖ := by
    let a : IntegerSubring₂ E := ⟨π, ⟨πE, π1.le⟩⟩
    have ha : (a : PadicAlgCl p) = π := rfl
    have h := DomainFamilyAlgebra.dvd_iff.1 (hdiv a (by rw [ha]; exact π1))
    rw [ha] at h
    exact h
  have sm : ∀ {a : IntegerSubring₂ E}, ‖(a : PadicAlgCl p)‖ ≤ ‖(ϖ : PadicAlgCl p)‖ ^ 3 → a ∈ Ideal.span {ϖ ^ 3} :=
    fun {a} h => Ideal.mem_span_singleton.2 (DomainFamilyAlgebra.dvd_iff.2 (by simpa using h))
  have pdvd : ∀ {a : IntegerSubring₂ E}, (p : IntegerSubring₂ E) ∣ a → a ∈ Ideal.span {ϖ ^ 3} :=
    fun h => Ideal.mem_span_singleton.2 (hp3.trans h)
  obtain ⟨vi, lvi, evi⟩ := lti.int (E := E) fun s i k => hE (le_sup_left (a := Fi ⊔ ⨆ u, F u)
    (le_sup_left (a := Fi) (memi s i k)))
  choose v0 lv0 ev0 using fun u => (hV₀ u).toIsLiftQ.int (E := E) fun s i k => hE
    (le_sup_left (a := Fi ⊔ ⨆ u, F u) (le_sup_right (a := Fi) (le_iSup F u (memF u s i k))))
  have hvi : ∀ s i k, ((vi s i k : IntegerSubring₂ E) : PadicAlgCl p) = (Vinf s.1).val i k :=
    fun s i k => congrFun (congrFun (evi s) i) k
  have hv0 : ∀ u s i k, ((v0 u s i k : IntegerSubring₂ E) : PadicAlgCl p) = V₀ u s i k :=
    fun u s i k => congrFun (congrFun (ev0 u s) i) k
  let e : 𝒦.fixingSubgroup →* (IntegerSubring₂ E)ˣ :=
    ((Units.map (DomainFamilyAlgebra.zp E).toMonoidHom).comp epsL).comp 𝒦.fixingSubgroup.subtype
  have he : ∀ s, ((e s : IntegerSubring₂ E) : PadicAlgCl p) = toQ (epsL s.1) :=
    fun s => IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p) _
  have hez : ∀ s (k : ℤ), (((e s ^ k : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E) : PadicAlgCl p) = toQ (epsL s.1) ^ k := fun s k => by
    have h := congrArg Units.val (map_zpow (Units.map (IntegerSubring₂ E).subtype.toMonoidHom) (e s) k)
    rw [Units.val_zpow_eq_zpow_val] at h
    exact h.trans (congrArg (· ^ k) (he s))
  have eone : ∀ s (k : ℤ), Ideal.Quotient.mk (Ideal.span {ϖ ^ 3}) ((e s ^ k : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E) = 1 := fun s k => by
    have h1 : Units.map (Ideal.Quotient.mk (Ideal.span {ϖ ^ 3})).toMonoidHom (e s) = 1 := Units.ext <| by
      refine (Ideal.Quotient.eq (y := (1 : IntegerSubring₂ E))).2 (pdvd ?_)
      have h := map_dvd (DomainFamilyAlgebra.zp E) (h𝒦.2 s.1 s.2)
      rwa [map_natCast, map_sub, map_one] at h
    have h := congrArg Units.val (map_zpow (Units.map (Ideal.Quotient.mk (Ideal.span {ϖ ^ 3})).toMonoidHom) (e s) k)
    rwa [h1, one_zpow] at h
  obtain ⟨s₁, deg₁⟩ : ∃ s : 𝒦.fixingSubgroup, HasDeg s.1 (resDeg 𝒦) := by
    by_cases hne : {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f}.Nonempty
    · obtain ⟨-, s, hs, hd⟩ := Nat.sInf_mem hne
      exact ⟨⟨s, hs⟩, hd⟩
    · refine ⟨1, fun x _ => ?_⟩
      rw [show resDeg 𝒦 = 0 from Nat.sInf_eq_zero.2 (Or.inr (Set.not_nonempty_iff_eq_empty.1 hne))]
      simp
  have m0 : ∀ u s i k, (v0 u s - 1) i k ∈ Ideal.span {ϖ ^ 3} := fun u s i k => sm <| by
    rw [← Subring.subtype_apply, ← DomainFamilyAlgebra.map_sub_one, Subring.coe_subtype, ev0]
    exact (big u s i k).trans (pow_le_pow_left₀ (norm_nonneg _) πle 3)
  let zi : Fin C.N → IntegerSubring₂ E := fun i => ((1 + (p : IntegerSubring₂ E)) ^ 2 ^ (i.val + 1)) ^ (resDeg 𝒦 / 2)
  let z0 : I → Fin C.N → IntegerSubring₂ E := fun u i => (((e s₁ ^ C.h i)⁻¹ : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E) * v0 u s₁ i i
  have hz0 : ∀ u i, ((z0 u i : IntegerSubring₂ E) : PadicAlgCl p) = z₀ u i := fun u i => by
    have h0 : toQ (epsL s₁.1) ^ C.h i ≠ 0 := by
      rw [← hez]; exact ((e s₁ ^ C.h i).isUnit.map (IntegerSubring₂ E).subtype).ne_zero
    simp only [z0, Subring.coe_mul, hv0, hz₀ u i s₁ deg₁, ← zpow_neg, hez]
    rw [zpow_neg, inv_mul_cancel_left₀ h0]
  have mzi : ∀ i, zi i - 1 ∈ Ideal.span {ϖ ^ 3} := fun i => pdvd <| by
    simpa [zi, ← pow_mul] using sub_one_dvd_pow_sub_one (1 + (p : IntegerSubring₂ E)) (2 ^ (i.val + 1) * (resDeg 𝒦 / 2))
  have mz0 : ∀ u i, z0 u i - 1 ∈ Ideal.span {ϖ ^ 3} := fun u i => Ideal.Quotient.eq.1 <| by
    have hd : Ideal.Quotient.mk (Ideal.span {ϖ ^ 3}) (v0 u s₁ i i) = Ideal.Quotient.mk _ (1 : IntegerSubring₂ E) :=
      Ideal.Quotient.eq.2 (by simpa using m0 u s₁ i i)
    simp only [z0, map_mul, ← zpow_neg, eone, one_mul, hd]
  choose d hd using fun u i => show ϖ ∣ z0 u i - zi i from (dvd_pow_self ϖ three_ne_zero).trans <|
    Ideal.mem_span_singleton.1 (by simpa using Ideal.sub_mem _ (mz0 u i) (mzi i))
  exact ⟨{
    e := e, he := he, vi := vi, hvi := hvi, v0 := v0, hv0 := hv0
    zi := zi, hzi := fun i => by simp [zi, basePointMarks, zs]
    z0 := z0, hz0 := hz0, d := d, hd := fun u i => (hd u i).symm
    rep_map_mul := lvi.mul, mul0 := fun u => (lv0 u).mul, conti := lvi.cont, cont0 := fun u => (lv0 u).cont
    rep_upperTriangular := fun s i k h => Subtype.ext <| (hvi s i k).trans (htri s.1 s.2 i k h)
    tri0 := fun u s i k h => Subtype.ext <| (hv0 u s i k).trans ((hV₀ u).tri s i k h)
    rep_diag_eq := fun s i => ⟨fun h => Subtype.ext <| by rw [hvi, hez, (hdiag s i).1 h],
      fun h => Subtype.ext <| by rw [Subring.coe_mul, hvi, hez, (hdiag s i).2 h]; simp [zi, basePointMarks, zs]⟩
    deg0 := fun u s i => ⟨fun h => Subtype.ext <| by rw [hv0, hez, (hV₀ u).wt s h i],
      fun h => Subtype.ext <| by rw [Subring.coe_mul, hv0, hez, hz0, hz₀ u i s h]⟩
    mi := fun s i k => sm <| by
      rw [← Subring.subtype_apply, ← DomainFamilyAlgebra.map_sub_one, Subring.coe_subtype, evi]
      exact (hV.one s.1 s.2 i k).trans (by simpa using DomainFamilyAlgebra.dvd_iff.1 hp3)
    m0 := m0, mzi := mzi, mz0 := mz0 }⟩

end ArtinAllFieldsProofs.CrystallinePath
