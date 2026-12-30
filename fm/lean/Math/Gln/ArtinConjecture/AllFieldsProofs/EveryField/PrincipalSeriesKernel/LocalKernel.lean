import Gln.ArtinConjecture.AllFields.IwahoriLevel.SchwartzFramedFlags
import Gln.ArtinConjecture.AllFields.IwahoriLevel.HeckeAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFieldsProofs.PrincipalSeriesInjectivity
open _root_.ArtinAllFields.Loc
open _root_.ArtinAllFields.Loc.IwahoriSchwartzHecke (Meets mk_eq meets_unip meets_diag meets_smul integ_single unip_inv unip_mul unip_tri unip_one unip_conj tri_diag mul_diag_apply)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {F : Type} [NormedField F] [IsUltrametricDist F]
  {Λ : Type} [CommRing Λ] {U : Subgroup Fˣ}

variable (U) in
def psF (χ : (ι → Fˣ) →* Λˣ) (g : GL ι F) : Λ :=
  if h : ∃ t : ι → Fˣ, Meets (g * diag t) ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) then (χ h.choose : Λ) else 0

variable [ProperSpace F]

theorem units_tame (hU : IsTame U) : IsTame (units F) := by
  refine ⟨hU.nontrivial, fun u h => h, fun u h => ?_⟩
  exact hU.norm_eq u (hU.mem u h)

theorem iw_le_iw_units_of_isTame (hU : IsTame U) : iwahoriSubgroupWithDiagonal ι U ≤ iwahoriSubgroupWithDiagonal ι (units F) := fun g h => by
  obtain ⟨a, b, c⟩ := (mem_iwahori_iff₇ hU).1 h
  exact (mem_iwahori_iff₇ (units_tame hU)).2 ⟨a, b, fun i => (c i).imp fun u hu => ⟨hU.norm_eq u hu.1, hu.2⟩⟩

theorem key (hU : IsTame U) {g r r' : GL ι F} (hr : r ∈ maxCompact ι F) (hr' : r' ∈ maxCompact ι F) {t : ι → Fˣ}
    (h : Meets g (r : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U)) (h' : Meets (g * diag t) (r' : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U)) :
    r⁻¹ * r' ∈ iwahoriSubgroupWithDiagonal ι (units F) ∧ (r = r' → ∀ i, t i ∈ U) := by
  obtain ⟨n, hn, e⟩ := h
  obtain ⟨n', hn', e'⟩ := h'
  obtain ⟨b, hb, e⟩ := mk_eq.1 e
  obtain ⟨b', hb', e'⟩ := mk_eq.1 e'
  set k := n⁻¹ * diag t * n' with hk
  have kK : k ∈ maxCompact ι F := by
    have : k = (r * b)⁻¹ * (r' * b') := by rw [← e, ← e', hk]; group
    rw [this]
    exact mul_mem (inv_mem (mul_mem hr (iwahori_le_maxCompact hU hb))) (mul_mem hr' (iwahori_le_maxCompact hU hb'))
  have dT : (diag t : GL ι F).val.BlockTriangular id := by
    rw [IwahoriSchwartzHecke.diag_val]; exact Matrix.blockTriangular_diagonal _
  have kT : k.val.BlockTriangular id := by
    simpa [hk] using ((unip_tri (unip_inv hn)).mul dT).mul (unip_tri hn')
  have kd : ∀ i, k.val i i = t i := fun i => by
    rw [hk, Units.val_mul, tri_diag (by simpa using (unip_tri (unip_inv hn)).mul dT) (unip_tri hn'), Units.val_mul,
      tri_diag (unip_tri (unip_inv hn)) dT, (unip_inv hn).2, hn'.2, IwahoriSchwartzHecke.diag_val]
    simp
  have ki : k ∈ iwahoriSubgroupWithDiagonal ι (units F) := by
    refine (mem_iwahori_iff₇ (units_tame hU)).2 ⟨fun i j => (mem_maxCompact.1 kK i j).1, fun i j h => by simp [kT h], fun i => ⟨t i, ?_, kd i⟩⟩
    rw [IwahoriGroup₂.mem_units, ← kd i]
    exact (IwahoriGroup₂.mem_maxCompact_iff_diag (show k.val ∈ IwahoriGroup₂.order F id from
      ⟨fun a c => (mem_maxCompact.1 kK a c).1, fun a c h => by simp [kT h]⟩)).1 kK i
  have ek : r⁻¹ * r' = b * k * b'⁻¹ := by
    have e2 : r = g * n * b⁻¹ := by rw [e]; group
    have e2' : r' = g * diag t * n' * b'⁻¹ := by rw [e']; group
    rw [e2, e2', hk]; group
  refine ⟨?_, ?_⟩
  · rw [ek]; exact mul_mem (mul_mem (iw_le_iw_units_of_isTame hU hb) ki) (inv_mem (iw_le_iw_units_of_isTame hU hb'))
  · intro er i
    subst er
    rw [inv_mul_cancel, eq_comm, mul_inv_eq_one] at ek
    have : k ∈ iwahoriSubgroupWithDiagonal ι U := by
      rw [show k = b⁻¹ * b' by rw [← ek]; group]; exact mul_mem (inv_mem hb) hb'
    obtain ⟨u, hu, eu⟩ := ((mem_iwahori_iff₇ hU).1 this).2.2 i
    rw [kd i] at eu
    rwa [Units.ext eu]

theorem key_one (hU : IsTame U) {g : GL ι F} {x : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U} {t t' : ι → Fˣ}
    (h : Meets (g * diag t) x) (h' : Meets (g * diag t') x) (i : ι) : (t i)⁻¹ * t' i ∈ U := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  have e : (y : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) = y • ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) := congrArg QuotientGroup.mk (mul_one y).symm
  rw [e, meets_smul, ← mul_assoc] at h h'
  have h2 : Meets (y⁻¹ * g * diag t * diag (t⁻¹ * t')) ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) := by
    rwa [mul_assoc _ (diag t), ← map_mul, mul_inv_cancel_left]
  exact (key hU (one_mem _) (one_mem _) h h2).2 rfl i

theorem chi_eq (χ : (ι → Fˣ) →* Λˣ) (hχ : ∀ t, (∀ i, t i ∈ U) → χ t = 1) {t t' : ι → Fˣ} (h : ∀ i, (t i)⁻¹ * t' i ∈ U) :
    χ t' = χ t := by
  have := hχ (t⁻¹ * t') h
  rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at this

theorem principalSeriesFun_eq_of_meets (hU : IsTame U) (χ : (ι → Fˣ) →* Λˣ) (hχ : ∀ t, (∀ i, t i ∈ U) → χ t = 1) {g : GL ι F} {t : ι → Fˣ}
    (h : Meets (g * diag t) ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U)) : psF U χ g = χ t := by
  have e : ∃ t : ι → Fˣ, Meets (g * diag t) ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) := ⟨t, h⟩
  rw [psF, dif_pos e, chi_eq χ hχ fun i => key_one hU h e.choose_spec i]

variable (ι F) in
def reps : Set (GL ι F) := {r | r ∈ maxCompact ι F ∧ (r : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι (units F)).out = r}

variable (U) in
def MeetsRepresentativeChamber (g : GL ι F) : Prop := ∃ r ∈ reps ι F, Meets g (r : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U)

theorem MeetsRepresentativeChamber.uniq (hU : IsTame U) {g : GL ι F} {t : ι → Fˣ} (h : MeetsRepresentativeChamber U g) (h' : MeetsRepresentativeChamber U (g * diag t)) : ∀ i, t i ∈ U := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', h'⟩ := h'
  obtain ⟨k, e⟩ := key hU hr.1 hr'.1 h h'
  refine e ?_
  rw [← hr.2, ← hr'.2, QuotientGroup.eq.2 k]

theorem MeetsRepresentativeChamber.diag_iff (hU : IsTame U) {g : GL ι F} {t : ι → Fˣ} (ht : ∀ i, t i ∈ U) : MeetsRepresentativeChamber U (g * diag t) ↔ MeetsRepresentativeChamber U g := by
  simp only [MeetsRepresentativeChamber, meets_diag (IwahoriSchwartzHecke.diag_mem_iwahori_of_isTame hU ht)]

theorem MeetsRepresentativeChamber.unip_iff {g n : GL ι F} (hn : n ∈ unip ι F) : MeetsRepresentativeChamber U (g * n) ↔ MeetsRepresentativeChamber U g := by
  simp only [MeetsRepresentativeChamber, meets_unip hn]

theorem perm_mem (w : Equiv.Perm ι) : (perm w : GL ι F) ∈ maxCompact ι F := by
  refine mem_maxCompact.2 fun i j => ?_
  rw [← map_inv, IwahoriSchwartzHecke.perm_val, IwahoriSchwartzHecke.perm_val]
  refine ⟨?_, ?_⟩ <;> split_ifs <;> simp

theorem exists_meetsRepresentativeChamber_mul_diag (hU : IsTame U) (g : GL ι F) : ∃ t, MeetsRepresentativeChamber U (g * diag t) := by
  have hu := units_tame hU
  obtain ⟨a, ha, _, ⟨s, w, rfl⟩, n, hn, rfl⟩ := iwasawa hU g
  have hk : a * perm w ∈ maxCompact ι F := mul_mem (iwahori_le_maxCompact hU ha) (perm_mem w)
  set r := ((a * perm w : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι (units F)).out with hrdef
  obtain ⟨b, hb, eb⟩ : ∃ b ∈ iwahoriSubgroupWithDiagonal ι (units F), a * perm w = r * b := mk_eq.1 (QuotientGroup.out_eq' _).symm
  have hr : r ∈ maxCompact ι F := by
    rw [show r = a * perm w * b⁻¹ by rw [eb]; group]; exact mul_mem hk (inv_mem (iwahori_le_maxCompact hu hb))
  obtain ⟨b1, b2, b3⟩ := (mem_iwahori_iff₇ hu).1 hb
  choose u hu' eu using b3
  let t : ι → Fˣ := ((s ∘ w) * u)⁻¹
  have hb' : b * diag u⁻¹ ∈ iwahoriSubgroupWithDiagonal ι U := by
    have e1 : ∀ i j, ‖(b * diag u⁻¹).val i j‖ = ‖b.val i j‖ := fun i j => by
      rw [mul_diag_apply, norm_mul, Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, IwahoriGroup₂.mem_units.1 (hu' j), inv_one, mul_one]
    refine (mem_iwahori_iff₇ hU).2 ⟨fun i j => (e1 i j).trans_le (b1 i j), fun i j h => (e1 i j).trans_lt (b2 i j h), fun i => ⟨1, one_mem _, ?_⟩⟩
    rw [mul_diag_apply, eu]; simp
  refine ⟨t, r, ⟨hr, ?_⟩, ?_⟩
  · rw [hrdef, QuotientGroup.out_eq']
  refine ⟨_, IwahoriSchwartzHecke.unip_conj' t (unip_inv hn), mk_eq.2 ⟨_, hb', ?_⟩⟩
  have e2 : a * (diag s * perm w) = r * b * diag (s ∘ w) := by rw [IwahoriSchwartzHecke.diag_mul_perm, ← mul_assoc, eb]
  calc a * (diag s * perm w) * n * diag t * ((diag t)⁻¹ * n⁻¹ * diag t)
      = a * (diag s * perm w) * diag t := by group
    _ = r * b * (diag (s ∘ w) * diag t) := by rw [e2, mul_assoc]
    _ = r * (b * diag u⁻¹) := by
      rw [mul_assoc, ← map_mul, show (s ∘ w) * t = u⁻¹ by simp [t]]

theorem isOpen_meets (hU : IsTame U) (x : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) : IsOpen {g : GL ι F | Meets g x} := by
  have : {g : GL ι F | Meets g x} = ⋃ n ∈ unip ι F, (fun g => x.out⁻¹ * (g * n)) ⁻¹' (iwahoriSubgroupWithDiagonal ι U : Set (GL ι F)) := by
    ext g
    simp only [Set.mem_setOf_eq, Meets, Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe, exists_prop]
    refine exists_congr fun n => and_congr_right fun _ => ?_
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]
  rw [this]
  exact isOpen_biUnion fun n _ => (isOpen_iwahori₈ hU).preimage (by fun_prop)

theorem isOpen_meetsRepresentativeChamber (hU : IsTame U) (t : ι → Fˣ) : IsOpen {g : GL ι F | MeetsRepresentativeChamber U (g * diag t)} := by
  have : {g : GL ι F | MeetsRepresentativeChamber U g} = ⋃ r ∈ reps ι F, {g : GL ι F | Meets g (r : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U)} := by
    ext g; simp [MeetsRepresentativeChamber]
  exact (show IsOpen {g : GL ι F | MeetsRepresentativeChamber U g} from this ▸ isOpen_biUnion fun r _ => isOpen_meets hU _).preimage (continuous_mul_const _)

theorem isLocallyConstant_meetsRepresentativeChamber (hU : IsTame U) : IsLocallyConstant fun g : GL ι F => (if MeetsRepresentativeChamber U g then 1 else 0 : Λ) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun g => ?_
  by_cases h : MeetsRepresentativeChamber U g
  · refine ⟨{y | MeetsRepresentativeChamber U (y * diag 1)}, isOpen_meetsRepresentativeChamber hU 1, by simpa using h, fun y hy => ?_⟩
    rw [if_pos h, if_pos (by simpa using hy)]
  · obtain ⟨t, ht⟩ := exists_meetsRepresentativeChamber_mul_diag hU g
    refine ⟨{y | MeetsRepresentativeChamber U (y * diag t)}, isOpen_meetsRepresentativeChamber hU t, ht, fun y hy => ?_⟩
    rw [if_neg h, if_neg]
    intro hy'
    exact h ((MeetsRepresentativeChamber.diag_iff hU (hy'.uniq hU hy)).1 ht)

theorem exists_cut (hU : IsDeep Λ U) : ∃ A : (GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ) →ₗ[Λ] GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ,
    ∀ c g, integ Λ U (A c) g = if MeetsRepresentativeChamber U g then integ Λ U c g else 0 := by
  have ex : ∀ x : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U, ∃ a, integ Λ U a = fun g => if MeetsRepresentativeChamber U g then integ Λ U (Finsupp.single x 1) g else 0 := fun x => by
    obtain ⟨a, b, c, C, hC, hs⟩ := (range_integ hU).le ⟨Finsupp.single x (1 : Λ), rfl⟩
    refine (range_integ hU).ge ⟨?_, fun g n hn => ?_, fun g t ht => ?_, C, hC, fun g hg => hs ?_⟩
    · have := (isLocallyConstant_meetsRepresentativeChamber (Λ := Λ) hU.toIsTame).comp₂ a (· * ·)
      simpa [ite_mul] using this
    · simp only [MeetsRepresentativeChamber.unip_iff hn, b g n hn]
    · simp only [MeetsRepresentativeChamber.diag_iff hU.toIsTame ht, c g t ht]
    · simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hg ⊢; exact hg.2
  choose a ha using ex
  refine ⟨Finsupp.linearCombination Λ a, fun c g => ?_⟩
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => simp only [map_add, Pi.add_apply, h, h']; split_ifs <;> simp
  | single x r =>
    rw [Finsupp.linearCombination_single, map_smul, Pi.smul_apply, ha,
      show Finsupp.single x r = r • Finsupp.single x 1 by simp, map_smul]
    simp only [Pi.smul_apply]
    split_ifs <;> simp

variable (U) in
def relχ (χ : (ι → Fˣ) →* Λˣ) : Submodule Λ (GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ) :=
  ⨆ t : ι → Fˣ, LinearMap.range (tor Λ U t - (χ t : Λ) • LinearMap.id)

theorem exists_retr (hU : IsDeep Λ U) (χ : (ι → Fˣ) →* Λˣ) (hχ : ∀ t, (∀ i, t i ∈ U) → χ t = 1) :
    ∃ P : Module.End Λ (GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ), (∀ c, P c - c ∈ relχ U χ) ∧
      ∀ c, (∀ g, Finsupp.linearCombination Λ (fun x => psF U χ (x.out⁻¹ * g)) c = 0) → P c = 0 := by
  have hT := hU.toIsTame
  obtain ⟨A, hA⟩ := exists_cut (ι := ι) hU
  have out (x : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) : x = x.out • ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) := by
    conv_lhs => rw [← QuotientGroup.out_eq' x, ← mul_one x.out]
    rfl
  have fin : ∀ x : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U, ∃ s : Finset (ι → Fˣ), (∀ g t, MeetsRepresentativeChamber U g → Meets (g * diag t) x → ∃ q ∈ s, ∀ i, (t i)⁻¹ * q i ∈ U) ∧
      ∀ q ∈ s, ∀ q' ∈ s, (∀ i, (q i)⁻¹ * q' i ∈ U) → q = q' := fun x => by
    obtain ⟨T, hT'⟩ := ((isCompact_maxCompact (ι := ι) (F := F)).image (continuous_const_mul x.out)).elim_finite_subcover
      (fun t : ι → Fˣ => {y | MeetsRepresentativeChamber U (y * diag t)}) (isOpen_meetsRepresentativeChamber hT) fun y _ => Set.mem_iUnion.2 (exists_meetsRepresentativeChamber_mul_diag hT y)
    let out' : (ι → Fˣ) → ι → Fˣ := fun t i => ((t i : Fˣ) : Fˣ ⧸ U).out
    refine ⟨(T.image Inv.inv).image out', fun g t hg ⟨n, hn, hm⟩ => ?_, ?_⟩
    · rw [out x] at hm
      obtain ⟨b, hb, e⟩ := mk_eq.1 (show ((g * diag t * n : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) = ((x.out * 1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) from hm)
      rw [mul_one] at e
      obtain ⟨t0, h0, h1⟩ : ∃ t0 ∈ T, MeetsRepresentativeChamber U (g * diag t * n * diag t0) := by
        simpa using hT' ⟨b, iwahori_le_maxCompact hT hb, e.symm⟩
      have h2 : MeetsRepresentativeChamber U (g * diag t * n * diag t⁻¹) := by
        rw [map_inv, show g * diag t * n * (diag t)⁻¹ = g * (diag t * n * (diag t)⁻¹) by group]
        exact (MeetsRepresentativeChamber.unip_iff (unip_conj t hn)).2 hg
      have h3 : MeetsRepresentativeChamber U (g * diag t * n * diag t⁻¹ * diag (t * t0)) := by
        rwa [mul_assoc _ (diag t⁻¹), ← map_mul, inv_mul_cancel_left]
      refine ⟨out' t0⁻¹, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ h0), fun i => ?_⟩
      obtain ⟨⟨u, hu⟩, eu⟩ := QuotientGroup.mk_out_eq_mul U ((t0⁻¹) i)
      rw [show out' t0⁻¹ i = (t0⁻¹) i * u from eu, ← mul_assoc, Pi.inv_apply, ← mul_inv]
      refine mul_mem (inv_mem ?_) hu
      simpa using h2.uniq hT h3 i
    · simp only [Finset.mem_image]
      rintro _ ⟨q, -, rfl⟩ _ ⟨q', -, rfl⟩ h
      funext i
      have := QuotientGroup.eq.2 (h i)
      simp only [out', QuotientGroup.out_eq'] at this ⊢
      rw [this]
  choose s hs hs' using fin
  refine ⟨Finsupp.linearCombination Λ fun x => ∑ q ∈ s x, (χ q : Λ) • A (tor Λ U q⁻¹ (Finsupp.single x 1)), fun c => ?_, fun c hc => ?_⟩
  ·
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f f' h h' => rw [map_add, add_sub_add_comm]; exact add_mem h h'
    | single x r =>
      rw [Finsupp.linearCombination_single, show Finsupp.single x r = r • Finsupp.single x 1 by simp, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      have e : Finsupp.single x 1 = ∑ q ∈ s x, tor Λ U q (A (tor Λ U q⁻¹ (Finsupp.single x 1))) := by
        refine integ_injective hU ?_
        funext g
        rw [map_sum, Finset.sum_apply, integ_single]
        simp only [integ_tor hU, hA, integ_single, map_inv, inv_inv, inv_mul_cancel_right]
        by_cases hm : Meets g x
        · obtain ⟨t, ht⟩ := exists_meetsRepresentativeChamber_mul_diag hT g
          obtain ⟨q, hq, hqt⟩ := hs x (g * diag t) t⁻¹ ht (by rwa [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one])
          have hin : MeetsRepresentativeChamber U (g * (diag q)⁻¹) := by
            have := (MeetsRepresentativeChamber.diag_iff hT (t := fun i => ((t⁻¹ i)⁻¹ * q i)⁻¹) fun i => inv_mem (hqt i)).2 ht
            rw [mul_assoc, ← map_mul] at this
            convert this using 2
            rw [← map_inv]; congr 1; funext i; simp
          rw [if_pos hm, Finset.sum_eq_single q]
          · rw [if_pos hin]
          · intro q' hq' ne
            rw [if_neg]
            intro hin'
            refine ne (hs' x q' hq' q hq fun i => ?_)
            have := hin.uniq hT (t := q * q'⁻¹) (by rwa [map_mul, ← mul_assoc, inv_mul_cancel_right, map_inv]) i
            simpa [mul_comm] using this
          · exact fun h => absurd hq h
        · simp [if_neg hm]
      nth_rw 2 [e]
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun q _ => ?_
      rw [← neg_sub]
      exact Submodule.neg_mem _ (Submodule.mem_iSup_of_mem q ⟨A (tor Λ U q⁻¹ (Finsupp.single x 1)), rfl⟩)
  · refine integ_injective hU ?_
    funext g
    rw [map_zero, Pi.zero_apply]
    have : ∀ c, integ Λ U (Finsupp.linearCombination Λ (fun x => ∑ q ∈ s x, (χ q : Λ) • A (tor Λ U q⁻¹ (Finsupp.single x 1))) c) g =
        if MeetsRepresentativeChamber U g then Finsupp.linearCombination Λ (fun x => psF U χ (x.out⁻¹ * g)) c else 0 := fun c => by
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add f f' h h' => simp only [map_add, Pi.add_apply, h, h']; split_ifs <;> simp
      | single x r =>
        simp only [Finsupp.linearCombination_single, map_smul, Pi.smul_apply, map_sum, Finset.sum_apply, hA, integ_tor hU, integ_single,
          map_inv, inv_inv]
        by_cases hg : MeetsRepresentativeChamber U g
        · simp only [if_pos hg]
          congr 1
          by_cases ex : ∃ t, Meets (g * diag t) x
          · obtain ⟨t, ht⟩ := ex
            obtain ⟨q, hq, hqt⟩ := hs x g t hg ht
            have hm : Meets (g * diag q) x := by
              have := (meets_diag (IwahoriSchwartzHecke.diag_mem_iwahori_of_isTame hT (t := fun i => (t i)⁻¹ * q i) hqt)).2 ht
              rwa [mul_assoc, ← map_mul, show t * (fun i => (t i)⁻¹ * q i) = q from funext fun i => mul_inv_cancel_left _ _] at this
            rw [Finset.sum_eq_single q, if_pos hm, smul_eq_mul, mul_one, principalSeriesFun_eq_of_meets hT χ hχ (t := q)]
            · rwa [mul_assoc, ← meets_smul, ← out x]
            · intro q' hq' ne
              rw [if_neg fun h => ne (hs' x q' hq' q hq (key_one hT h hm)), smul_zero]
            · exact fun h => absurd hq h
          · rw [psF, dif_neg, Finset.sum_eq_zero]
            · exact fun q _ => by rw [if_neg fun h => ex ⟨q, h⟩, smul_zero]
            · rintro ⟨t, ht⟩
              rw [mul_assoc, ← meets_smul, ← out x] at ht
              exact ex ⟨t, ht⟩
        · simp [if_neg hg]
    rw [this, hc g, ite_self]

end ArtinAllFieldsProofs.PrincipalSeriesInjectivity
