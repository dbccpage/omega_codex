import Gln.ArtinConjecture.AllFields.IwahoriLevel.SchwartzFramedFlags
import Gln.ArtinConjecture.AllFields.IwahoriLevel.HeckeAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.PrincipalSeriesBaseFunction
open _root_.ArtinAllFields.Loc
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {F : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F]
  {Λ : Type} [CommRing Λ] {U : Subgroup Fˣ}

variable (U) in
def Cell (z : GL ι F) (s : ι → Fˣ) : Prop := IwahoriSchwartzHecke.Meets (z * (diag s)⁻¹) ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U)

theorem cell_mk {q n : GL ι F} (hq : q ∈ iwahoriSubgroupWithDiagonal ι U) (hn : n ∈ unip ι F) (s : ι → Fˣ) : Cell U (q * diag s * n) s := by
  refine ⟨(diag s * n * (diag s)⁻¹)⁻¹, IwahoriSchwartzHecke.unip_inv (IwahoriSchwartzHecke.unip_conj s hn), QuotientGroup.eq.2 ?_⟩
  convert inv_mem hq using 1
  group

theorem cell_exists {z : GL ι F} {s : ι → Fˣ} (h : Cell U z s) :
    ∃ q ∈ iwahoriSubgroupWithDiagonal ι U, ∃ n ∈ unip ι F, z = q * diag s * n := by
  obtain ⟨n, hn, e⟩ := h
  refine ⟨z * (diag s)⁻¹ * n, ?_, (diag s)⁻¹ * n⁻¹ * diag s, IwahoriSchwartzHecke.unip_conj' s (IwahoriSchwartzHecke.unip_inv hn), by group⟩
  simpa using inv_mem (QuotientGroup.eq.1 e)

theorem diag_inj {s s' : ι → Fˣ} (h : (diag s : GL ι F) = diag s') : s = s' :=
  funext fun i => Units.ext (by simpa [IwahoriSchwartzHecke.diag_val] using congrArg (fun a : GL ι F => a.val i i) h)

theorem cell_unique (hU : IsTame U) {z : GL ι F} {s s' : ι → Fˣ} (h : Cell U z s) (h' : Cell U z s') :
    ∃ t : ι → Fˣ, (∀ i, t i ∈ U) ∧ s' = s * t := by
  obtain ⟨q, hq, n, hn, e⟩ := cell_exists h
  obtain ⟨q', hq', n', hn', e'⟩ := cell_exists h'
  obtain ⟨t, ht, k⟩ := monomial_unique hU (a := q'⁻¹ * q) (b := n' * n⁻¹) (mul_mem (inv_mem hq') hq)
    (.inr (IwahoriSchwartzHecke.unip_mul hn' (IwahoriSchwartzHecke.unip_inv hn))) (ApartmentLocalization.mono_diag s) (ApartmentLocalization.mono_diag s') (by
      calc q'⁻¹ * q * diag s = q'⁻¹ * (q * diag s * n) * n⁻¹ := by group
        _ = q'⁻¹ * (q' * diag s' * n') * n⁻¹ := by rw [← e, ← e']
        _ = _ := by group)
  exact ⟨t, ht, diag_inj (by rw [k, map_mul])⟩

theorem cell_unit (hU : IsTame U) {z : GL ι F} {s : ι → Fˣ} (h : Cell U z s) {t : ι → Fˣ} (ht : ∀ i, t i ∈ U) :
    Cell U z (s * t) := by
  rw [Cell, map_mul, mul_inv_rev, ← map_inv diag t, ← map_inv diag s, ← map_mul, mul_comm, map_mul, ← mul_assoc, map_inv diag s]
  exact (IwahoriSchwartzHecke.meets_diag (IwahoriSchwartzHecke.diag_mem_iwahori_of_isTame hU fun i => inv_mem (ht i))).2 h

theorem cell_left {q : GL ι F} (hq : q ∈ iwahoriSubgroupWithDiagonal ι U) (z : GL ι F) (s : ι → Fˣ) : Cell U (q * z) s ↔ Cell U z s := by
  have h1 : q • ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) = ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]; exact QuotientGroup.eq.2 (by simpa using inv_mem hq)
  rw [Cell, Cell, mul_assoc]
  conv_lhs => rw [← h1]
  rw [IwahoriSchwartzHecke.meets_smul, inv_mul_cancel_left]

theorem cell_unip {n : GL ι F} (hn : n ∈ unip ι F) (z : GL ι F) (s : ι → Fˣ) : Cell U (z * n) s ↔ Cell U z s := by
  rw [Cell, Cell, show z * n * (diag s)⁻¹ = z * (diag s)⁻¹ * (diag s * n * (diag s)⁻¹) by group]
  exact IwahoriSchwartzHecke.meets_unip (IwahoriSchwartzHecke.unip_conj s hn)

theorem cell_diag (z : GL ι F) (s t : ι → Fˣ) : Cell U (z * diag t) (s * t) ↔ Cell U z s := by
  rw [Cell, Cell, map_mul, show z * diag t * (diag s * diag t)⁻¹ = z * (diag s)⁻¹ by group]

def phi (U : Subgroup Fˣ) (χ : (ι → Fˣ) →* Λˣ) (z : GL ι F) : Λ :=
  if h : ∃ s, Cell U z s then (χ h.choose : Λ) else 0

variable {χ : (ι → Fˣ) →* Λˣ}

theorem phi_eq (hU : IsTame U) (hχ : ∀ t : ι → Fˣ, (∀ i, t i ∈ U) → χ t = 1) {z : GL ι F} {s : ι → Fˣ} (h : Cell U z s) :
    phi U χ z = χ s := by
  have k : ∃ s, Cell U z s := ⟨s, h⟩
  obtain ⟨t, ht, e⟩ := cell_unique hU k.choose_spec h
  rw [phi, dif_pos k, e, map_mul, hχ t ht, mul_one]

theorem phi_zero {z : GL ι F} (h : ¬ ∃ s, Cell U z s) : phi U χ z = 0 := dif_neg h

theorem phi_left {q : GL ι F} (hq : q ∈ iwahoriSubgroupWithDiagonal ι U) (z : GL ι F) : phi U χ (q * z) = phi U χ z := by
  have : Cell U (q * z) = Cell U z := funext fun s => propext (cell_left hq z s)
  unfold phi; simp only [this]

theorem phi_unip {n : GL ι F} (hn : n ∈ unip ι F) (z : GL ι F) : phi U χ (z * n) = phi U χ z := by
  have : Cell U (z * n) = Cell U z := funext fun s => propext (cell_unip hn z s)
  unfold phi; simp only [this]

theorem phi_diag (hU : IsTame U) (hχ : ∀ t : ι → Fˣ, (∀ i, t i ∈ U) → χ t = 1) (z : GL ι F) (t : ι → Fˣ) :
    phi U χ (z * diag t) = phi U χ z * χ t := by
  by_cases h : ∃ s, Cell U z s
  · obtain ⟨s, hs⟩ := h
    rw [phi_eq hU hχ hs, phi_eq hU hχ ((cell_diag z s t).2 hs), map_mul, Units.val_mul]
  · rw [phi_zero h, phi_zero, zero_mul]
    rintro ⟨s, hs⟩
    exact h ⟨s / t, (cell_diag z (s / t) t).1 (by rwa [div_mul_cancel])⟩

theorem phi_tor (hU : IsDeep Λ U) (hχ : ∀ t : ι → Fˣ, (∀ i, t i ∈ U) → χ t = 1) (t : ι → Fˣ) (z : GL ι F) :
    ∑ᶠ c ∈ MulAction.orbit (iwahoriSubgroupWithDiagonal ι U) ((diag t : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U), phi U χ (c.out⁻¹ * z) =
      ((χ t)⁻¹ : Λˣ) * phi U χ z := by
  have h := hU.toIsTame
  have fin := finite_orbit h (iwahori_le_maxCompact h) le_rfl (x := ((diag t : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U))
  let V : Subgroup (ι → Fˣ) := Subgroup.pi Set.univ fun _ => U
  let cls : GL ι F → (ι → Fˣ) ⧸ V := fun y => if k : ∃ s, Cell U y s then ((k.choose : ι → Fˣ) : (ι → Fˣ) ⧸ V) else ((1 : ι → Fˣ) : (ι → Fˣ) ⧸ V)
  have out_eq : ∀ s : ι → Fˣ, ∃ u : ι → Fˣ, (∀ i, u i ∈ U) ∧ ((s : (ι → Fˣ) ⧸ V)).out = s * u := fun s => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul V s
    exact ⟨u, fun i => u.2 i (Set.mem_univ i), hu⟩
  have cls_eq : ∀ {y : GL ι F} {s : ι → Fˣ}, Cell U y s → cls y = (s : (ι → Fˣ) ⧸ V) := fun {y s} hy => by
    have k : ∃ s, Cell U y s := ⟨s, hy⟩
    obtain ⟨u, hu, e⟩ := cell_unique h k.choose_spec hy
    simp only [cls, dif_pos k, e]
    exact QuotientGroup.eq.2 (by rw [inv_mul_cancel_left]; exact fun i _ => hu i)
  set S : Finset ((ι → Fˣ) ⧸ V) := fin.toFinset.image (fun c => cls (c.out⁻¹ * z)) ∪ {cls z / (t : (ι → Fˣ) ⧸ V)} with hS
  have key : ∀ y : GL ι F, cls y ∈ S → phi U χ y = ∑ k ∈ S, if Cell U y k.out then (χ k.out : Λ) else 0 := fun y hy => by
    by_cases k : ∃ s, Cell U y s
    · obtain ⟨s, hs⟩ := k
      obtain ⟨u, hu, e⟩ := out_eq s
      rw [Finset.sum_eq_single (cls y), cls_eq hs, if_pos (e ▸ cell_unit h hs hu), phi_eq h hχ hs, e, map_mul, hχ u hu, mul_one]
      · intro b _ hb
        rw [if_neg]
        exact fun hb' => hb (by rw [cls_eq hb', QuotientGroup.out_eq'])
      · exact fun hy' => absurd hy hy'
    · rw [phi_zero k, Finset.sum_eq_zero]
      exact fun b _ => if_neg fun hb => k ⟨_, hb⟩
  have cnt : ∀ s : ι → Fˣ, (∑ c ∈ fin.toFinset, if Cell U (c.out⁻¹ * z) s then (1 : Λ) else 0) = if Cell U z (s * t) then 1 else 0 := fun s => by
    have := integ_tor hU t (Finsupp.single ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) 1) (z * (diag s)⁻¹)
    rw [tor, hecke_single₂, finsum_mem_eq_finite_toFinset_sum _ fin, map_sum, Finset.sum_apply, IwahoriSchwartzHecke.integ_single] at this
    simp only [one_smul, IwahoriSchwartzHecke.integ_single] at this
    calc _ = ∑ c ∈ fin.toFinset, if IwahoriSchwartzHecke.Meets (z * (diag s)⁻¹) c then (1 : Λ) else 0 := Finset.sum_congr rfl fun c _ => by
          refine if_congr ?_ rfl rfl
          rw [Cell, mul_assoc, ← IwahoriSchwartzHecke.meets_smul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.out_eq']
      _ = _ := this.trans (if_congr (by rw [Cell, mul_comm s t, map_mul, mul_inv_rev, mul_assoc]) rfl rfl)
  calc _ = ∑ c ∈ fin.toFinset, ∑ k ∈ S, if Cell U (c.out⁻¹ * z) k.out then (χ k.out : Λ) else 0 := by
        rw [finsum_mem_eq_finite_toFinset_sum _ fin]
        exact Finset.sum_congr rfl fun c hc => key _ (by simp only [hS, Finset.mem_union, Finset.mem_image]; exact .inl ⟨c, hc, rfl⟩)
    _ = ∑ k ∈ S, (χ k.out : Λ) * if Cell U z (k.out * t) then 1 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← cnt, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by rw [mul_ite, mul_one, mul_zero]
    _ = _ := by
        by_cases k : ∃ s, Cell U z s
        · obtain ⟨s, hs⟩ := k
          obtain ⟨u, hu, e⟩ := out_eq (s / t)
          rw [Finset.sum_eq_single ((s / t : ι → Fˣ) : (ι → Fˣ) ⧸ V), if_pos, e, phi_eq h hχ hs, map_mul, hχ u hu, map_div, mul_one, mul_one,
            div_eq_inv_mul, Units.val_mul]
          · rw [e, mul_right_comm, div_mul_cancel]; exact cell_unit h hs hu
          · intro b _ hb
            rw [if_neg, mul_zero]
            intro hb'
            apply hb
            have := cls_eq hb'
            rw [cls_eq hs] at this
            rw [QuotientGroup.mk_div, this, QuotientGroup.mk_mul, QuotientGroup.out_eq', mul_div_cancel_right]
          · intro hn
            exact absurd (by rw [hS, QuotientGroup.mk_div, ← cls_eq hs]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)) hn
        · rw [phi_zero k, mul_zero, Finset.sum_eq_zero]
          exact fun b _ => by rw [if_neg (fun hb => k ⟨_, hb⟩), mul_zero]

end ArtinAllFieldsProofs.PrincipalSeriesBaseFunction
