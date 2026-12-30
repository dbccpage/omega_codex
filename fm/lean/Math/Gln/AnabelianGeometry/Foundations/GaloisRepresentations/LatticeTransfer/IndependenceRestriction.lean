import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section CNeAl
variable {l : ℕ} [Fact l.Prime] {U H V : Type} [AddCommGroup U] [Module ℚ_[l] U] [AddCommGroup H] [Module ℚ_[l] H]
  [AddCommGroup V] [Module ℚ_[l] V]

theorem isInSaturation_linearMap_add {L : AddSubgroup (U →ₗ[ℚ_[l]] H)} {x y : U →ₗ[ℚ_[l]] H} (hx : IsInSaturation L x) (hy : IsInSaturation L y) :
    IsInSaturation L (x + y) := by
  obtain ⟨N, hN, hNx⟩ := hx
  obtain ⟨M, hM, hMy⟩ := hy
  refine ⟨N * M, mul_ne_zero hN hM, ?_⟩
  have e : (N * M) • (x + y) = M • (N • x) + N • (M • y) := by
    rw [smul_add, smul_smul, smul_smul, mul_comm M N]
  rw [e]
  exact L.add_mem (L.zsmul_mem hNx M) (L.zsmul_mem hMy N)

def PrecompPreservesSaturation (L : AddSubgroup (U →ₗ[ℚ_[l]] H)) (f : Module.End ℚ_[l] U) : Prop := ∀ j ∈ L, IsInSaturation L (j ∘ₗ f)

theorem precompPreservesSaturation_mul {L : AddSubgroup (U →ₗ[ℚ_[l]] H)} {f g : Module.End ℚ_[l] U} (hf : PrecompPreservesSaturation L f)
    (hg : PrecompPreservesSaturation L g) : PrecompPreservesSaturation L (f * g) := by
  intro j hj
  obtain ⟨N, hN, hN'⟩ := hf j hj
  obtain ⟨M, hM, hM'⟩ := hg _ hN'
  refine ⟨M * N, mul_ne_zero hM hN, ?_⟩
  have e : (M * N) • (j ∘ₗ (f * g)) = M • ((N • (j ∘ₗ f)) ∘ₗ g) := by
    rw [LinearMap.smul_comp, smul_smul, Module.End.mul_eq_comp, LinearMap.comp_assoc]
  rw [e]; exact hM'

theorem precompPreservesSaturation_add {L : AddSubgroup (U →ₗ[ℚ_[l]] H)} {f g : Module.End ℚ_[l] U} (hf : PrecompPreservesSaturation L f)
    (hg : PrecompPreservesSaturation L g) : PrecompPreservesSaturation L (f + g) := by
  intro j hj
  rw [LinearMap.comp_add]
  exact isInSaturation_linearMap_add (hf j hj) (hg j hj)

theorem precompPreservesSaturation_intCast (L : AddSubgroup (U →ₗ[ℚ_[l]] H)) (c : ℤ) :
    PrecompPreservesSaturation L (algebraMap ℚ_[l] (Module.End ℚ_[l] U) (c : ℚ_[l])) := by
  intro j hj
  refine ⟨1, one_ne_zero, ?_⟩
  rw [Module.algebraMap_end_eq_smul_id, LinearMap.comp_smul, LinearMap.comp_id, one_smul,
    Int.cast_smul_eq_zsmul]
  exact L.zsmul_mem hj c

theorem precompPreservesSaturation_one (L : AddSubgroup (U →ₗ[ℚ_[l]] H)) : PrecompPreservesSaturation L 1 := by
  intro j hj
  refine ⟨1, one_ne_zero, ?_⟩
  rw [Module.End.one_eq_id, LinearMap.comp_id, one_smul]; exact hj

theorem precompPreservesSaturation_pow {L : AddSubgroup (U →ₗ[ℚ_[l]] H)} {f : Module.End ℚ_[l] U} (hf : PrecompPreservesSaturation L f) (n : ℕ) :
    PrecompPreservesSaturation L (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact precompPreservesSaturation_one L
  | succ n ih => rw [pow_succ]; exact precompPreservesSaturation_mul ih hf

theorem precompPreservesSaturation_aeval {L : AddSubgroup (U →ₗ[ℚ_[l]] H)} {a : Module.End ℚ_[l] U} (ha : PrecompPreservesSaturation L a)
    (Q : Polynomial ℤ) : PrecompPreservesSaturation L (Polynomial.aeval a (Q.map (Int.castRingHom ℚ_[l]))) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add]; exact precompPreservesSaturation_add hp hq
  | monomial n c =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, eq_intCast]
    exact precompPreservesSaturation_mul (precompPreservesSaturation_intCast L c) (precompPreservesSaturation_pow ha n)


theorem inv_intCast_smul_zsmul_linearMap {x : U →ₗ[ℚ_[l]] H} {N : ℤ} (hN : N ≠ 0) : ((N : ℚ_[l])⁻¹) • (N • x) = x := by
  rw [← Int.cast_smul_eq_zsmul ℚ_[l] N x, inv_smul_smul₀ (Int.cast_ne_zero.2 hN)]

theorem comp_mem_span_lattice {L : AddSubgroup (U →ₗ[ℚ_[l]] H)} {f : Module.End ℚ_[l] U} (hf : PrecompPreservesSaturation L f)
    {j : U →ₗ[ℚ_[l]] H} (hj : j ∈ Submodule.span ℚ_[l] (L : Set (U →ₗ[ℚ_[l]] H))) :
    j ∘ₗ f ∈ Submodule.span ℚ_[l] (L : Set (U →ₗ[ℚ_[l]] H)) := by
  induction hj using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨N, hN, hNx⟩ := hf x hx
    rw [← inv_intCast_smul_zsmul_linearMap (x := x ∘ₗ f) hN]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hNx)
  | zero => rw [LinearMap.zero_comp]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [LinearMap.add_comp]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ _ hx

theorem apply_eq_zero_of_pow_succ_of_disjoint_ker_range {P : Module.End ℚ_[l] U} (hD : Disjoint (LinearMap.ker P) (LinearMap.range P)) (k : ℕ)
    {x : U} (hx : (P ^ (k + 1)) x = 0) : P x = 0 := by
  induction k generalizing x with
  | zero => simpa using hx
  | succ k ih =>
    have h1 : (P ^ (k + 1)) (P x) = 0 := by
      rw [← Module.End.mul_apply, ← pow_succ]; exact hx
    have h2 : P (P x) = 0 := ih h1
    exact (Submodule.disjoint_def.1 hD) (P x) h2 (LinearMap.mem_range_self P x)

theorem pow_comp_eq_zero_of_range_eq_ker {P : Module.End ℚ_[l] U} {κ : V →ₗ[ℚ_[l]] U} (hκ : LinearMap.range κ = LinearMap.ker P)
    {m : ℕ} (hm : 1 ≤ m) : (P ^ m) ∘ₗ κ = 0 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  ext v
  have h : P (κ v) = 0 := by
    have : κ v ∈ LinearMap.ker P := hκ ▸ LinearMap.mem_range_self κ v
    exact this
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rw [pow_succ, Module.End.mul_apply, h, map_zero]

theorem exists_mem_span_eq_comp_pow_of_comp_eq_zero [FiniteDimensional ℚ_[l] U] {L : AddSubgroup (U →ₗ[ℚ_[l]] H)} {P : Module.End ℚ_[l] U}
    {κ : V →ₗ[ℚ_[l]] U} (hκ : LinearMap.range κ = LinearMap.ker P)
    (hD : Disjoint (LinearMap.ker P) (LinearMap.range P))
    (hfd : FiniteDimensional ℚ_[l] (Submodule.span ℚ_[l] (L : Set (U →ₗ[ℚ_[l]] H))))
    (hP : PrecompPreservesSaturation L P) :
    ∃ m, 1 ≤ m ∧ ∀ j ∈ Submodule.span ℚ_[l] (L : Set (U →ₗ[ℚ_[l]] H)), j ∘ₗ κ = 0 →
      ∃ j' ∈ Submodule.span ℚ_[l] (L : Set (U →ₗ[ℚ_[l]] H)), j = j' ∘ₗ (P ^ m) := by
  set S := Submodule.span ℚ_[l] (L : Set (U →ₗ[ℚ_[l]] H)) with hS
  have hst : ∀ j ∈ S, (LinearMap.lcomp ℚ_[l] H P) j ∈ S := fun j hj => comp_mem_span_lattice hP hj
  set TS : Module.End ℚ_[l] S := (LinearMap.lcomp ℚ_[l] H P).restrict hst with hTS
  have hpow : ∀ (n : ℕ) (x : S), ((TS ^ n) x).1 = x.1 ∘ₗ (P ^ n) := by
    intro n
    induction n with
    | zero => intro x; simp only [pow_zero, Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_apply]
    | succ n ih =>
      intro x
      rw [pow_succ TS n, Module.End.mul_apply, ih, pow_succ' P n, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc]
      rfl
  obtain ⟨m, hmS, hmU, hm1⟩ := ((LinearMap.eventually_isCompl_ker_pow_range_pow TS).and
    ((LinearMap.eventually_isCompl_ker_pow_range_pow P).and (Filter.eventually_ge_atTop 1))).exists
  refine ⟨m, hm1, fun j hj hjk => ?_⟩
  have hmem : (⟨j, hj⟩ : S) ∈ LinearMap.ker (TS ^ m) ⊔ LinearMap.range (TS ^ m) := by
    rw [hmS.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨n, hn, v, hv, hnv⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨v', rfl⟩ := hv
  have hn0 : n.1 ∘ₗ (P ^ m) = 0 := by
    rw [← hpow, LinearMap.mem_ker.1 hn]; rfl
  have hPk := pow_comp_eq_zero_of_range_eq_ker hκ hm1
  have e : j = n.1 + v'.1 ∘ₗ (P ^ m) := by
    have := congrArg Subtype.val hnv
    rw [Submodule.coe_add, hpow] at this
    exact this.symm
  have hnk : n.1 ∘ₗ κ = 0 := by
    have h2 : j ∘ₗ κ = n.1 ∘ₗ κ + v'.1 ∘ₗ ((P ^ m) ∘ₗ κ) := by
      rw [e, LinearMap.add_comp, LinearMap.comp_assoc]
    rw [hPk, LinearMap.comp_zero, add_zero, hjk] at h2
    exact h2.symm
  have hnz : n.1 = 0 := by
    ext u
    have hu : u ∈ LinearMap.ker (P ^ m) ⊔ LinearMap.range (P ^ m) := by
      rw [hmU.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨w, hw, r, hr, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hw' : (P ^ (m' + 1)) w = 0 := by rw [← hm']; exact LinearMap.mem_ker.1 hw
    have hw1 : P w = 0 := apply_eq_zero_of_pow_succ_of_disjoint_ker_range hD m' hw'
    have hwk : w ∈ LinearMap.range κ := by rw [hκ]; exact hw1
    obtain ⟨v0, hv0⟩ := hwk
    obtain ⟨u', hu'⟩ := hr
    have e1 := LinearMap.congr_fun hnk v0
    have e2 := LinearMap.congr_fun hn0 u'
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at e1 e2
    rw [map_add, LinearMap.zero_apply, ← hv0, ← hu', e1, e2, add_zero]
  refine ⟨v'.1, v'.2, ?_⟩
  rw [e, hnz, zero_add]

theorem mem_span_annihilator_of_comp_eq_zero [FiniteDimensional ℚ_[l] U] {L : AddSubgroup (U →ₗ[ℚ_[l]] H)} {P : Module.End ℚ_[l] U}
    {κ : V →ₗ[ℚ_[l]] U} (hκ : LinearMap.range κ = LinearMap.ker P)
    (hD : Disjoint (LinearMap.ker P) (LinearMap.range P))
    (hfd : FiniteDimensional ℚ_[l] (Submodule.span ℚ_[l] (L : Set (U →ₗ[ℚ_[l]] H))))
    (hP : PrecompPreservesSaturation L P) :
    ∀ j ∈ Submodule.span ℚ_[l] (L : Set (U →ₗ[ℚ_[l]] H)), j ∘ₗ κ = 0 →
      j ∈ Submodule.span ℚ_[l] {x | x ∈ L ∧ x ∘ₗ κ = 0} := by
  obtain ⟨m, hm1, hdec⟩ := exists_mem_span_eq_comp_pow_of_comp_eq_zero hκ hD hfd hP
  intro j hj hjk
  obtain ⟨j', hj', rfl⟩ := hdec j hj hjk
  clear hjk hj
  have hPm := precompPreservesSaturation_pow hP m
  have hPk := pow_comp_eq_zero_of_range_eq_ker hκ hm1
  induction hj' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨N, hN, hNx⟩ := hPm x hx
    rw [← inv_intCast_smul_zsmul_linearMap (x := x ∘ₗ (P ^ m)) hN]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨hNx, ?_⟩)
    rw [LinearMap.smul_comp, LinearMap.comp_assoc, hPk, LinearMap.comp_zero, smul_zero]
  | zero => rw [LinearMap.zero_comp]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [LinearMap.add_comp]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ _ hx

theorem linearIndependence_restriction_of_range_eq_ker [FiniteDimensional ℚ_[l] U] (a : Module.End ℚ_[l] U) (Q : Polynomial ℤ) (κ : V →ₗ[ℚ_[l]] U)
    (L : AddSubgroup (U →ₗ[ℚ_[l]] H))
    (hκ : LinearMap.range κ = LinearMap.ker (Polynomial.aeval a (Q.map (Int.castRingHom ℚ_[l]))))
    (hD : Disjoint (LinearMap.ker (Polynomial.aeval a (Q.map (Int.castRingHom ℚ_[l]))))
      (LinearMap.range (Polynomial.aeval a (Q.map (Int.castRingHom ℚ_[l])))))
    (hId : PreservesLinearIndependence l L) (hfd : FiniteDimensional ℚ_[l] (Submodule.span ℚ_[l] (L : Set (U →ₗ[ℚ_[l]] H))))
    (ha : ∀ j ∈ L, IsInSaturation L (j ∘ₗ a)) :
    PreservesLinearIndependence l (AddSubgroup.closure {x | ∃ j ∈ L, x = j ∘ₗ κ}) := by
  have hP := precompPreservesSaturation_aeval ha Q
  have hB := mem_span_annihilator_of_comp_eq_zero hκ hD hfd hP
  set S := Submodule.span ℚ_[l] (L : Set (U →ₗ[ℚ_[l]] H)) with hS
  set B : Set (U →ₗ[ℚ_[l]] H) := {x | x ∈ L ∧ x ∘ₗ κ = 0} with hBdef
  have hBS : Submodule.span ℚ_[l] B ≤ S := Submodule.span_le.2 (fun x hx => Submodule.subset_span hx.1)
  have : FiniteDimensional ℚ_[l] (Submodule.span ℚ_[l] B) := Submodule.finiteDimensional_of_le hBS
  obtain ⟨b, hbB, hbsp, hbli⟩ := exists_linearIndependent ℚ_[l] B
  let f : b → Submodule.span ℚ_[l] B := fun x => ⟨x.1, Submodule.subset_span (hbB x.2)⟩
  have hfli : LinearIndependent ℚ_[l] f := LinearIndependent.of_comp (Submodule.span ℚ_[l] B).subtype hbli
  have : Finite b := hfli.finite
  let e := Finite.equivFin b
  let bb : Fin (Nat.card b) → (U →ₗ[ℚ_[l]] H) := fun t => (e.symm t).1
  have hbbli : LinearIndependent ℚ_[l] bb := hbli.comp e.symm e.symm.injective
  have hbbB : ∀ t, bb t ∈ B := fun t => hbB (e.symm t).2
  have hrange : Set.range bb = b := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩; exact (e.symm t).2
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp only [bb, Equiv.symm_apply_apply]⟩
  have hspan : Submodule.span ℚ_[l] (Set.range bb) = Submodule.span ℚ_[l] B := by rw [hrange, hbsp]
  let resK : (U →ₗ[ℚ_[l]] H) →ₗ[ℚ_[l]] (V →ₗ[ℚ_[l]] H) := LinearMap.lcomp ℚ_[l] H κ
  have hres : ∀ j, resK j = j ∘ₗ κ := fun j => rfl
  have hcl : ∀ z ∈ AddSubgroup.closure {x | ∃ j ∈ L, x = j ∘ₗ κ}, ∃ y ∈ L, z = y ∘ₗ κ := by
    intro z hz
    have hle : AddSubgroup.closure {x | ∃ j ∈ L, x = j ∘ₗ κ} ≤ L.map resK.toAddMonoidHom := by
      rw [AddSubgroup.closure_le]
      rintro w ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hle hz
    exact ⟨y, hy, hyz.symm⟩
  intro n x hxL hxli
  choose y hyL hyx using fun i => hcl (x i) (hxL i)
  let z : Fin n ⊕ Fin (Nat.card b) → (U →ₗ[ℚ_[l]] H) := Sum.elim y bb
  have hzL : ∀ k, z k ∈ L := by
    rintro (i | t)
    · exact hyL i
    · exact (hbbB t).1
  have hzZ : LinearIndependent ℤ z := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ∑ i, g (Sum.inl i) • x i = 0 := by
      have h := congrArg resK hg
      rw [map_sum, map_zero, Fintype.sum_sum_type] at h
      have h0 : ∀ t, resK (g (Sum.inr t) • z (Sum.inr t)) = 0 := fun t => by
        rw [map_zsmul, hres]; simp only [z, Sum.elim_inr]; rw [(hbbB t).2, smul_zero]
      have h0' : ∀ i, resK (g (Sum.inl i) • z (Sum.inl i)) = g (Sum.inl i) • x i := fun i => by
        rw [map_zsmul, hres]; simp only [z, Sum.elim_inl]; rw [hyx i]
      simp only [h0, h0', Finset.sum_const_zero, add_zero] at h
      exact h
    have hg1 : ∀ i, g (Sum.inl i) = 0 := Fintype.linearIndependent_iff.1 hxli _ h1
    have h2 : ∑ t, ((g (Sum.inr t) : ℤ) : ℚ_[l]) • bb t = 0 := by
      rw [Fintype.sum_sum_type] at hg
      simp only [z, Sum.elim_inl, Sum.elim_inr, hg1, zero_smul, Finset.sum_const_zero, zero_add] at hg
      simpa only [Int.cast_smul_eq_zsmul] using hg
    have hg2 : ∀ t, g (Sum.inr t) = 0 := fun t => by
      exact_mod_cast Fintype.linearIndependent_iff.1 hbbli _ h2 t
    rintro (i | t)
    · exact hg1 i
    · exact hg2 t
  have hzQ : LinearIndependent ℚ_[l] z := by
    have h := hId _ (z ∘ finSumFinEquiv.symm) (fun k => hzL _) (hzZ.comp _ finSumFinEquiv.symm.injective)
    exact (linearIndependent_equiv finSumFinEquiv.symm).1 h
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  set j := ∑ i, c i • y i with hj
  have hjS : j ∈ S := Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hyL i)))
  have hjk : j ∘ₗ κ = 0 := by
    rw [← hres, hj, map_sum]
    simp only [LinearMap.map_smul, hres]
    rw [← hc]
    exact Finset.sum_congr rfl (fun i _ => by rw [hyx i, LinearMap.smul_comp])
  have hjB := hB j hjS hjk
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hjB
  obtain ⟨d, hd⟩ := hjB
  have hsum : ∑ k, (Sum.elim c (fun t => -d t) k) • z k = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [z, Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib]
    rw [hd, ← hj, add_neg_cancel]
  exact Fintype.linearIndependent_iff.1 hzQ _ hsum (Sum.inl i)

end CNeAl
end PadicSections.G.LocalCurveModels
