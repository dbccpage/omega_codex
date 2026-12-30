import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ProcyclicUnderAutomorphisms

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Cor
variable {F : Type} [Group F] (W : Subgroup F) [W.Normal] (d : F)

abbrev u0_tr_C : Subgroup (F ⧸ W) := Subgroup.zpowers (d : F ⧸ W)

def u0_tr_V : Subgroup F := (u0_tr_C W d).comap (QuotientGroup.mk' W)

def u0_tr_bar (v : u0_tr_V W d) : u0_tr_C W d := ⟨((v : F) : F ⧸ W), v.2⟩

variable {A : Type} [AddCommGroup A]

def u0_tr_sum [Fintype (u0_tr_C W d)] (m : F → A) (s : u0_tr_C W d → F) (v : u0_tr_V W d) : A :=
  ∑ q : u0_tr_C W d, m ((s q)⁻¹ * (v : F) * s ((u0_tr_bar W d v)⁻¹ * q))

variable {W d}

theorem mem_preimage_iff_mk_mem (x : F) : x ∈ u0_tr_V W d ↔ ((x : F ⧸ W)) ∈ u0_tr_C W d := Iff.rfl

theorem u0_tr_bar_coe (v : u0_tr_V W d) : ((u0_tr_bar W d v : u0_tr_C W d) : F ⧸ W) = ((v : F) : F ⧸ W) :=
  rfl

theorem u0_tr_bar_mul (v v' : u0_tr_V W d) :
    u0_tr_bar W d (v * v') = u0_tr_bar W d v * u0_tr_bar W d v' :=
  Subtype.ext (by rw [u0_tr_bar_coe, Subgroup.coe_mul, QuotientGroup.mk_mul]; rfl)

theorem u0_tr_term_mem (s : u0_tr_C W d → F) (hs : ∀ q, ((s q : F) : F ⧸ W) = q)
    (v : u0_tr_V W d) (q : u0_tr_C W d) :
    (s q)⁻¹ * (v : F) * s ((u0_tr_bar W d v)⁻¹ * q) ∈ W := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    hs, hs, Subgroup.coe_mul, Subgroup.coe_inv, u0_tr_bar_coe]
  group

theorem u0_tr_mk_fix (α : F →* F) (hαW : ∀ x ∈ W, α x ∈ W) (hαd : d⁻¹ * α d ∈ W) {x : F}
    (hx : x ∈ u0_tr_V W d) : ((α x : F) : F ⧸ W) = (x : F ⧸ W) := by
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp ((mem_preimage_iff_mk_mem x).1 hx)
  have hw : (d ^ j)⁻¹ * x ∈ W := QuotientGroup.eq.mp (by rw [QuotientGroup.mk_zpow, hj])
  have hα1 : ((α d : F) : F ⧸ W) = (d : F ⧸ W) := (QuotientGroup.eq.mpr hαd).symm
  have ex : x = d ^ j * ((d ^ j)⁻¹ * x) := by group
  calc ((α x : F) : F ⧸ W) = ((α (d ^ j) * α ((d ^ j)⁻¹ * x) : F) : F ⧸ W) := by
        rw [← map_mul, ← ex]
    _ = ((α d : F) : F ⧸ W) ^ j * ((α ((d ^ j)⁻¹ * x) : F) : F ⧸ W) := by
        rw [QuotientGroup.mk_mul, map_zpow, QuotientGroup.mk_zpow]
    _ = (x : F ⧸ W) := by
        rw [hα1, (QuotientGroup.eq_one_iff _).mpr (hαW _ hw), mul_one, hj]

section Add
variable {m : F → A} (hm : ∀ x ∈ W, ∀ y ∈ W, m (x * y) = m x + m y)
include hm

theorem u0_tr_m_one : m 1 = 0 := by
  have h := hm 1 W.one_mem 1 W.one_mem
  rw [mul_one] at h
  have h2 : m 1 + m 1 = m 1 + 0 := by rw [add_zero, ← h]
  exact add_left_cancel h2

theorem u0_tr_m_inv {c : F} (hc : c ∈ W) : m c⁻¹ = - m c := by
  have h := hm c hc c⁻¹ (W.inv_mem hc)
  rw [mul_inv_cancel, u0_tr_m_one hm] at h
  calc m c⁻¹ = (m c + m c⁻¹) - m c := by abel
    _ = - m c := by rw [← h]; abel

theorem u0_tr_sum_sec [Fintype (u0_tr_C W d)] (s s' : u0_tr_C W d → F)
    (hs : ∀ q, ((s q : F) : F ⧸ W) = q) (hs' : ∀ q, ((s' q : F) : F ⧸ W) = q) (v : u0_tr_V W d) :
    u0_tr_sum W d m s v = u0_tr_sum W d m s' v := by
  unfold u0_tr_sum
  let w : u0_tr_C W d → F := fun q => (s' q)⁻¹ * s q
  have hw : ∀ q, w q ∈ W := fun q => by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs, hs', inv_mul_cancel]
  have hterm : ∀ q, m ((s' q)⁻¹ * (v : F) * s' ((u0_tr_bar W d v)⁻¹ * q)) =
      m (w q) + m ((s q)⁻¹ * (v : F) * s ((u0_tr_bar W d v)⁻¹ * q)) -
        m (w ((u0_tr_bar W d v)⁻¹ * q)) := by
    intro q
    have e : (s' q)⁻¹ * (v : F) * s' ((u0_tr_bar W d v)⁻¹ * q) =
        w q * ((s q)⁻¹ * (v : F) * s ((u0_tr_bar W d v)⁻¹ * q)) * (w ((u0_tr_bar W d v)⁻¹ * q))⁻¹ := by
      simp only [w]
      group
    have h1 := u0_tr_term_mem s hs v q
    rw [e, hm _ (W.mul_mem (hw q) h1) _ (W.inv_mem (hw _)), hm _ (hw q) _ h1,
      u0_tr_m_inv hm (hw _)]
    abel
  rw [Finset.sum_congr rfl (fun q _ => hterm q), Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hperm : ∑ q : u0_tr_C W d, m (w ((u0_tr_bar W d v)⁻¹ * q)) = ∑ q : u0_tr_C W d, m (w q) :=
    Fintype.sum_equiv (Equiv.mulLeft (u0_tr_bar W d v)⁻¹) _ _ (fun q => by simp)
  rw [hperm]
  abel

theorem u0_tr_sum_mul [Fintype (u0_tr_C W d)] (s : u0_tr_C W d → F)
    (hs : ∀ q, ((s q : F) : F ⧸ W) = q) (v v' : u0_tr_V W d) :
    u0_tr_sum W d m s (v * v') = u0_tr_sum W d m s v + u0_tr_sum W d m s v' := by
  unfold u0_tr_sum
  have hsplit : ∀ q : u0_tr_C W d,
      m ((s q)⁻¹ * ((v * v' : u0_tr_V W d) : F) * s ((u0_tr_bar W d (v * v'))⁻¹ * q)) =
        m ((s q)⁻¹ * (v : F) * s ((u0_tr_bar W d v)⁻¹ * q)) +
          m ((s ((u0_tr_bar W d v)⁻¹ * q))⁻¹ * (v' : F) *
            s ((u0_tr_bar W d v')⁻¹ * ((u0_tr_bar W d v)⁻¹ * q))) := by
    intro q
    have e : (s q)⁻¹ * ((v * v' : u0_tr_V W d) : F) * s ((u0_tr_bar W d (v * v'))⁻¹ * q) =
        ((s q)⁻¹ * (v : F) * s ((u0_tr_bar W d v)⁻¹ * q)) *
          ((s ((u0_tr_bar W d v)⁻¹ * q))⁻¹ * (v' : F) *
            s ((u0_tr_bar W d v')⁻¹ * ((u0_tr_bar W d v)⁻¹ * q))) := by
      rw [u0_tr_bar_mul, mul_inv_rev, mul_assoc (u0_tr_bar W d v')⁻¹, Subgroup.coe_mul]
      group
    rw [e, hm _ (u0_tr_term_mem s hs v q) _ (u0_tr_term_mem s hs v' _)]
  rw [Finset.sum_congr rfl (fun q _ => hsplit q), Finset.sum_add_distrib]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft (u0_tr_bar W d v)⁻¹) _ _ (fun q => by simp)

theorem u0_tr_sum_nat [Fintype (u0_tr_C W d)] (α : F →* F) (hαW : ∀ x ∈ W, α x ∈ W)
    (hαd : d⁻¹ * α d ∈ W) (f : A →+ A) (hmα : ∀ x ∈ W, m (α x) = f (m x)) (v : u0_tr_V W d)
    (hv : α v ∈ u0_tr_V W d) :
    u0_tr_sum W d m (fun q => (q : F ⧸ W).out) ⟨α v, hv⟩ =
      f (u0_tr_sum W d m (fun q => (q : F ⧸ W).out) v) := by
  have hout : ∀ q : u0_tr_C W d, (((q : F ⧸ W).out : F) : F ⧸ W) = q := fun q =>
    QuotientGroup.out_eq' _
  have houtV : ∀ q : u0_tr_C W d, (q : F ⧸ W).out ∈ u0_tr_V W d := fun q => by
    rw [mem_preimage_iff_mk_mem, hout]; exact q.2
  have hs' : ∀ q : u0_tr_C W d, (((α (q : F ⧸ W).out : F)) : F ⧸ W) = q := fun q => by
    rw [u0_tr_mk_fix α hαW hαd (houtV q), hout]
  have hbar : u0_tr_bar W d ⟨α v, hv⟩ = u0_tr_bar W d v :=
    Subtype.ext (u0_tr_mk_fix α hαW hαd v.2)
  rw [u0_tr_sum_sec hm _ (fun q => α (q : F ⧸ W).out) hout hs']
  unfold u0_tr_sum
  rw [hbar, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← hmα _ (u0_tr_term_mem _ hout v q), map_mul, map_mul, map_inv]

theorem u0_tr_sum_d [Fintype (u0_tr_C W d)] (hfin : IsOfFinOrder (d : F ⧸ W))
    (hdV : d ∈ u0_tr_V W d) :
    u0_tr_sum W d m (fun q => d ^ (((finEquivZPowers hfin).symm q : Fin _) : ℕ)) ⟨d, hdV⟩ =
      m (d ^ orderOf (d : F ⧸ W)) := by
  unfold u0_tr_sum
  have hpos : 0 < orderOf (d : F ⧸ W) := hfin.orderOf_pos
  have hn1 : orderOf (d : F ⧸ W) - 1 + 1 = orderOf (d : F ⧸ W) := Nat.sub_add_cancel hpos
  have key : ∀ j : ℕ, j < orderOf (d : F ⧸ W) → ∀ q : u0_tr_C W d, (q : F ⧸ W) = (d : F ⧸ W) ^ j →
      d ^ (((finEquivZPowers hfin).symm q : Fin _) : ℕ) = d ^ j := by
    intro j hj q hq
    have e : q = ⟨(d : F ⧸ W) ^ j, ⟨j, by simp⟩⟩ := Subtype.ext hq
    rw [e, finEquivZPowers_symm_apply]
    show d ^ (j % orderOf (d : F ⧸ W)) = d ^ j
    rw [Nat.mod_eq_of_lt hj]
  have hE : ∀ i : Fin (orderOf (d : F ⧸ W)),
      ((finEquivZPowers hfin i : u0_tr_C W d) : F ⧸ W) = (d : F ⧸ W) ^ (i : ℕ) := fun i => by
    rw [finEquivZPowers_apply]
  rw [← Equiv.sum_comp (finEquivZPowers hfin)]
  rw [Finset.sum_eq_single ⟨0, hpos⟩]
  · have h1 : d ^ (((finEquivZPowers hfin).symm (finEquivZPowers hfin ⟨0, hpos⟩) : Fin _) : ℕ) = 1 := by
      rw [Equiv.symm_apply_apply]; exact pow_zero d
    have h2 : d ^ (((finEquivZPowers hfin).symm
        ((u0_tr_bar W d ⟨d, hdV⟩)⁻¹ * finEquivZPowers hfin ⟨0, hpos⟩) : Fin _) : ℕ) =
        d ^ (orderOf (d : F ⧸ W) - 1) := by
      apply key _ (Nat.sub_lt hpos one_pos)
      rw [Subgroup.coe_mul, Subgroup.coe_inv, u0_tr_bar_coe, hE]
      simp only [pow_zero, mul_one]
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, hn1, pow_orderOf_eq_one]
    dsimp only
    rw [h1, h2, inv_one, one_mul, ← pow_succ', hn1]
  · intro i _ hi
    obtain ⟨j, hj⟩ : ∃ j, (i : ℕ) = j + 1 := by
      refine Nat.exists_eq_add_one_of_ne_zero fun h => hi ?_
      exact Fin.ext h
    have h1 : d ^ (((finEquivZPowers hfin).symm (finEquivZPowers hfin i) : Fin _) : ℕ) = d ^ (j + 1) := by
      rw [Equiv.symm_apply_apply, hj]
    have h2 : d ^ (((finEquivZPowers hfin).symm
        ((u0_tr_bar W d ⟨d, hdV⟩)⁻¹ * finEquivZPowers hfin i) : Fin _) : ℕ) = d ^ j := by
      apply key _ (by have := i.2; omega)
      rw [Subgroup.coe_mul, Subgroup.coe_inv, u0_tr_bar_coe, hE, hj, pow_succ', inv_mul_cancel_left]
    dsimp only
    rw [h1, h2, show (d ^ (j + 1))⁻¹ * d * d ^ j = 1 by group]
    exact u0_tr_m_one hm
  · intro h; exact absurd (Finset.mem_univ _) h

end Add

theorem u0_tr_sum_cont [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace A] [ContinuousAdd A]
    [Fintype (u0_tr_C W d)] {m : F → A} (hWo : IsOpen (W : Set F)) (hmC : ContinuousOn m W)
    (s : u0_tr_C W d → F) (hs : ∀ q, ((s q : F) : F ⧸ W) = q) :
    Continuous (u0_tr_sum W d m s) := by
  rw [continuous_iff_continuousAt]
  intro v0
  have hO : ∀ᶠ v in 𝓝 v0, u0_tr_bar W d v = u0_tr_bar W d v0 := by
    have hc : Continuous fun v : u0_tr_V W d => (v0 : F)⁻¹ * (v : F) := by fun_prop
    have hop := hWo.preimage hc
    have hmem : v0 ∈ (fun v : u0_tr_V W d => (v0 : F)⁻¹ * (v : F)) ⁻¹' (W : Set F) := by
      simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe]
      exact W.one_mem
    filter_upwards [hop.mem_nhds hmem] with v hv
    exact Subtype.ext (QuotientGroup.eq.mpr hv).symm
  have hev : (u0_tr_sum W d m s) =ᶠ[𝓝 v0]
      fun v : u0_tr_V W d => ∑ q : u0_tr_C W d, m ((s q)⁻¹ * (v : F) * s ((u0_tr_bar W d v0)⁻¹ * q)) := by
    filter_upwards [hO] with v hv
    unfold u0_tr_sum
    rw [hv]
  refine ContinuousAt.congr ?_ hev.symm
  apply tendsto_finsetSum
  intro q _
  have hφ : Continuous fun v : u0_tr_V W d => (s q)⁻¹ * (v : F) * s ((u0_tr_bar W d v0)⁻¹ * q) := by
    fun_prop
  have hmem := u0_tr_term_mem s hs v0 q
  exact (hmC.continuousAt (hWo.mem_nhds hmem)).comp
    (f := fun v : u0_tr_V W d => (s q)⁻¹ * (v : F) * s ((u0_tr_bar W d v0)⁻¹ * q)) (x := v0) hφ.continuousAt

end Cor

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
