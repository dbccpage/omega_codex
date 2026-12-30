import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem mem_of_prod_mem_of_others_mem {G : Type} [Group G] (S : Subgroup G) : ∀ (n : ℕ) (x : Fin n → G) (i : Fin n),
    (∀ j, j ≠ i → x j ∈ S) → (List.ofFn x).prod ∈ S → x i ∈ S := by
  intro n
  induction n with
  | zero => intro x i; exact i.elim0
  | succ n ih =>
    intro x i h hp
    rw [List.ofFn_succ, List.prod_cons] at hp
    refine Fin.cases (motive := fun i => (∀ j, j ≠ i → x j ∈ S) → x i ∈ S) ?_ ?_ i h
    · intro h0
      have h1 : (List.ofFn fun k : Fin n => x k.succ).prod ∈ S := by
        apply S.list_prod_mem
        intro y hy
        obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hy
        exact h0 _ (Fin.succ_ne_zero k)
      simpa using S.mul_mem hp (S.inv_mem h1)
    · intro k hk
      have h0 : x 0 ∈ S := hk 0 (Fin.succ_ne_zero k).symm
      refine ih (fun k : Fin n => x k.succ) k (fun j hj => hk _ fun e => hj (Fin.succ_injective _ e)) ?_
      simpa using S.mul_mem (S.inv_mem h0) hp

theorem map_rel₂ {G G' : Type} [Group G] [Group G'] (f : G →* G') {g n : ℕ} (α β : Fin g → G)
    (x : Fin n → G) : f (rel α β x) = rel (fun i => f (α i)) (fun i => f (β i)) fun c => f (x c) := by
  simp only [rel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]

theorem isLocallyConstant_quotient_mk (N : Subgroup F) [N.Normal] (hN : IsOpen (N : Set F)) :
    IsLocallyConstant (QuotientGroup.mk' N) := by
  have : DiscreteTopology (F ⧸ N) := QuotientGroup.discreteTopology hN
  exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk

theorem isPGroup_quotient_of_proP (hP : ProP p F) (N : Subgroup F) [hn : N.Normal] (hN : IsOpen (N : Set F)) :
    IsPGroup p (F ⧸ N) := by
  obtain ⟨k, hk⟩ := hP N hN hn
  exact IsPGroup.of_card hk

theorem exists_mem_coset_of_generators_mem {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hP : ProP p F) (hM : MarkSys p α β x)
    (S : Subgroup F) (ha : ∀ i, α i ∈ S) (hb : ∀ i, β i ∈ S) (hx : ∀ c, x c ∈ S)
    (N : Subgroup F) [N.Normal] (hN : IsOpen (N : Set F)) (z : F) : ∃ s ∈ S, s⁻¹ * z ∈ N := by
  have : Finite (F ⧸ N) := N.quotient_finite_of_isOpen hN
  have hQ := isPGroup_quotient_of_proP p hP N hN
  set π := QuotientGroup.mk' N with hπ
  set T := S.map π with hT
  have hrelQ : rel (fun i => π (α i)) (fun i => π (β i)) (fun c => π (x c)) = 1 := by
    rw [← map_rel₂, hM.2.2.1, map_one]
  obtain ⟨t, ⟨ht, hta, htb, htx⟩, -⟩ := hM.2.2.2 T (hQ.to_subgroup T)
    (fun i => ⟨π (α i), Subgroup.mem_map_of_mem _ (ha i)⟩)
    (fun i => ⟨π (β i), Subgroup.mem_map_of_mem _ (hb i)⟩)
    (fun c => ⟨π (x c), Subgroup.mem_map_of_mem _ (hx c)⟩) (by
      apply Subgroup.subtype_injective T
      rw [map_rel₂, map_one]
      exact hrelQ)
  obtain ⟨u, -, hu⟩ := hM.2.2.2 (F ⧸ N) hQ _ _ _ hrelQ
  have e1 := hu π ⟨isLocallyConstant_quotient_mk N hN, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have e2 := hu (T.subtype.comp t) ⟨ht.comp T.subtype, fun i => by simp [hta],
    fun i => by simp [htb], fun c => by simp [htx]⟩
  have e3 : π z = T.subtype (t z) := by rw [e1, ← e2]; rfl
  obtain ⟨s, hs, hsz⟩ := (t z).2
  refine ⟨s, hs, QuotientGroup.eq.1 ?_⟩
  exact hsz.trans e3.symm
end

section
variable {F : Type} [Group F] [TopologicalSpace F]
theorem cpHom_map_one {M : Subgroup F} {φ : M → ℂ_[p]} (hφ : isContinuousHomToCp p M φ) : φ 1 = 0 := by
  have := hφ.2 1 1
  rw [mul_one] at this
  simpa using this

theorem cpHom_map_inv {M : Subgroup F} {φ : M → ℂ_[p]} (hφ : isContinuousHomToCp p M φ) (u : M) :
    φ u⁻¹ = - φ u := by
  have := hφ.2 u u⁻¹
  rw [mul_inv_cancel, cpHom_map_one p hφ] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem cpHom_map_pow {M : Subgroup F} {φ : M → ℂ_[p]} (hφ : isContinuousHomToCp p M φ) (u : M) (j : ℕ) :
    φ (u ^ j) = j * φ u := by
  induction j with
  | zero => simp [cpHom_map_one p hφ]
  | succ j ih => rw [pow_succ, hφ.2, ih]; push_cast; ring

theorem cpHom_map_conj {M : Subgroup F} {φ : M → ℂ_[p]} (hφ : isContinuousHomToCp p M φ) (s u : M) :
    φ (s * u * s⁻¹) = φ u := by
  rw [hφ.2, hφ.2, cpHom_map_inv p hφ]
  ring

def kernelNormalCore (M : Subgroup F) (hM : M.Normal) (φ : M → ℂ_[p]) (hφ : isContinuousHomToCp p M φ) : Subgroup F where
  carrier := {z | ∃ hz : z ∈ M, ∀ t : F, φ ⟨t * z * t⁻¹, hM.conj_mem z hz t⟩ = 0}
  one_mem' := ⟨M.one_mem, fun t => by
    rw [← cpHom_map_one p hφ]
    congr 1
    ext
    simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨M.mul_mem ha hb, fun t => ?_⟩
    have := hφ.2 ⟨_, hM.conj_mem a ha t⟩ ⟨_, hM.conj_mem b hb t⟩
    rw [ha', hb', add_zero] at this
    rw [← this]
    congr 1
    ext
    simp only [Subgroup.coe_mul]
    group
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨M.inv_mem ha, fun t => ?_⟩
    have := cpHom_map_inv p hφ ⟨_, hM.conj_mem a ha t⟩
    rw [ha', neg_zero] at this
    rw [← this]
    congr 1
    ext
    simp only [Subgroup.coe_inv]
    group

theorem kernelNormalCore_normal (M : Subgroup F) (hM : M.Normal) (φ : M → ℂ_[p]) (hφ : isContinuousHomToCp p M φ) :
    (kernelNormalCore p M hM φ hφ).Normal := by
  constructor
  rintro a ⟨ha, ha'⟩ s
  refine ⟨hM.conj_mem a ha s, fun t => ?_⟩
  rw [← ha' (t * s)]
  congr 1
  ext
  simp only
  group
end

theorem conj_zpow_mem_cusp {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ}
    (x : Fin n → F) (c : Fin n) (j : ℤ) (t : F) : t * x c ^ j * t⁻¹ ∈ Cusp x :=
  ⟨c, t, Subgroup.le_topologicalClosure _ ⟨j, by simp [conj_zpow]⟩⟩

theorem two_main : TwofoldProperty p := by
  intro F _ _ _ _ _ _ g n α β x hP hM hg m ψ c c' hψ hb φ hφ hc
  subst hg
  have hMn : ψ.ker.Normal := inferInstance
  have hMo : IsOpen (ψ.ker : Set F) := hψ.isOpen_fiber 1
  set K := kernelNormalCore p ψ.ker hMn φ hφ with hK
  have hKn : K.Normal := kernelNormalCore_normal p _ hMn φ hφ
  have hpow : ∀ b (j : ℤ), x b ^ j ∈ ψ.ker → x b ^ j ∈ K := fun b j h =>
    ⟨h, fun t => hc _ (conj_zpow_mem_cusp x b j t)⟩
  set S := (Subgroup.zpowers (QuotientGroup.mk' K (x c))).comap (QuotientGroup.mk' K) with hS
  have hKS : K ≤ S := fun z hz => by
    have h1 : QuotientGroup.mk' K z = 1 := (QuotientGroup.eq_one_iff z).2 hz
    rw [hS, Subgroup.mem_comap, h1]
    exact Subgroup.one_mem _
  have hcS : x c ∈ S := Subgroup.mem_zpowers _
  have hxS' : ∀ b, b ≠ c' → x b ∈ S := fun b hb' => by
    by_cases hbc : b = c
    · rw [hbc]; exact hcS
    · have := hpow b 1 (by rw [zpow_one]; exact hb b hbc hb')
      rw [zpow_one] at this
      exact hKS this
  have hxS : ∀ b, x b ∈ S := fun b => by
    by_cases hb' : b = c'
    · rw [hb']
      refine mem_of_prod_mem_of_others_mem S n x c' hxS' ?_
      have := hM.2.2.1
      simp only [rel, List.ofFn_zero, List.prod_nil, one_mul] at this
      rw [this]
      exact S.one_mem
    · exact hxS' b hb'
  funext z
  by_contra hz
  have hU : IsOpen {w : F | ∃ hw : w ∈ ψ.ker, φ (z * (⟨w, hw⟩ : ψ.ker)⁻¹) ≠ 0} := by
    have h1 : IsOpen {w : ψ.ker | φ (z * w⁻¹) ≠ 0} :=
      isOpen_ne_fun (hφ.1.comp (continuous_const.mul continuous_inv)) continuous_const
    have h2 := hMo.isOpenMap_subtype_val _ h1
    convert h2 using 1
    ext w
    constructor
    · rintro ⟨hw, h⟩
      exact ⟨⟨w, hw⟩, h, rfl⟩
    · rintro ⟨w', h, rfl⟩
      exact ⟨w'.2, h⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    ⟨ψ.ker.one_mem, by
      have : (⟨1, ψ.ker.one_mem⟩ : ψ.ker) = 1 := rfl
      rw [this, inv_one, mul_one]
      exact hz⟩
  obtain ⟨s, hs, hsz⟩ := exists_mem_coset_of_generators_mem p hP hM S (fun i => i.elim0) (fun i => i.elim0) hxS N.toSubgroup
    N.isOpen' (z : F)
  obtain ⟨hw, hw'⟩ := hN hsz
  have hsM : s ∈ ψ.ker := by
    have := ψ.ker.mul_mem z.2 (ψ.ker.inv_mem hw)
    simpa using this
  obtain ⟨j, hj⟩ := hs
  have hj' : (x c ^ j)⁻¹ * s ∈ K := by
    apply QuotientGroup.eq.1
    have : QuotientGroup.mk' K (x c ^ j) = QuotientGroup.mk' K s := by rw [map_zpow]; exact hj
    exact this
  have hjM : x c ^ j ∈ ψ.ker := by
    have := ψ.ker.mul_mem hsM (ψ.ker.inv_mem hj'.1)
    simpa using this
  have hsK : s ∈ K := by
    have := K.mul_mem (hpow c j hjM) hj'
    simpa using this
  apply hw'
  rw [← hsK.2 1]
  congr 1
  ext
  simp

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights
