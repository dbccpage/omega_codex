import Gln.AnabelianGeometry.CoveringTowers.Action.LayerCohomology
import Gln.AnabelianGeometry.CoveringTowers.Action.Logarithm
import Gln.AnabelianGeometry.CoveringTowers.Action.MeasureCohomology

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

open LastTerm

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

private theorem prime_ne_two (h : Standing ρ X) : p ≠ 2 := by
  have := h.genus
  have := h.prime
  omega

theorem unit_oneCocycle (h : Standing ρ X) (hk : 2 ≤ k) (u : X.group → Iwasawa p (Layer (lastTerm X)))
    (hmass : ∀ e, Iwasawa.augmentation p _ (u e) = 1)
    (hu : ∀ e e', u (e * e') = u e * push p (lastTerm X) (lastTerm X) e (u e'))
    (hlast : ∀ v ∈ lastTerm X, u v = 1) :
    ∃ b, Iwasawa.augmentation p _ b = 1 ∧ ∀ e, u e * b = push p (lastTerm X) (lastTerm X) e b := by
  have hp := prime_ne_two h
  obtain ⟨t, ht⟩ := layer_oneCocycle h hk (fun e => barycentre (u e)) (by simp [hu, hmass])
    fun v hv => by simp [hlast v hv]
  obtain ⟨a, ha₀, ha⟩ := measure_oneCocycle h hk (fun e => integralLog (u e)) (by simp [hp, hmass])
    (by simp [hp, hu, hmass]) fun v hv => by simp [hp, hlast v hv]
  obtain ⟨b, hb, rfl, rfl⟩ := exists_integralLog_eq hp t ha₀ <| layer_invariant h hk fun e => by
    simpa [hp, hmass] using congrArg barycentre (ha e).symm
  exact ⟨b, hb, fun e => by apply eq_of_integralLog_eq hp <;> simp [hp, hmass, hb, ht, ha]⟩

theorem unit_twoCocycle (h : Standing ρ X) (hk : 2 ≤ k)
    (c : X.group → X.group → Iwasawa p (Layer (lastTerm X)))
    (hmass : ∀ e e', Iwasawa.augmentation p _ (c e e') = 1)
    (hc : ∀ e e' e'', c e e' * c (e * e') e'' =
      push p (lastTerm X) (lastTerm X) e (c e' e'') * c e (e' * e''))
    (hlast : ∀ v ∈ lastTerm X, ∀ e, c v e = 1 ∧ c e v = 1) :
    ∃ (m : ℤ_[p]) (b : X.group → Iwasawa p (Layer (lastTerm X))),
      (∀ e, Iwasawa.augmentation p _ (b e) = 1) ∧
      (∀ e e', b e * push p (lastTerm X) (lastTerm X) e (b e') * c e e' = b (e * e')) ∧
      ∀ v : lastTerm X, ∃ y, IsPower m (Layer.mk _ v) y ∧ b v = Iwasawa.of p y := by
  have hp := prime_ne_two h
  obtain ⟨m, t, ht, hm⟩ := layer_twoCocycle h hk (fun e e' => barycentre (c e e'))
    (fun e e' e'' => by simpa [hmass] using congrArg barycentre (hc e e' e''))
    fun v hv => by simp [hlast v hv]
  obtain ⟨a, ha₀, ha, haV⟩ := measure_twoCocycle h hk (fun e e' => integralLog (c e e'))
    (by simp [hp, hmass]) (fun e e' e'' => by simpa [hp, hmass] using congrArg integralLog (hc e e' e''))
    fun v hv => by simp [hp, hlast v hv]
  obtain ⟨y, hy⟩ := layer_oneCocycle h hk (fun e => barycentre (a e)) (by simp [← ha, hp, hmass])
    fun v hv => by simp [haV v hv]
  choose b hb hbt hba using fun e => exists_integralLog_eq hp (t e)
    (a := a e + Iwasawa.of p y - Iwasawa.of p (move _ _ e y)) (by simp [ha₀]) (by simp [hy])
  refine ⟨m, b, hb, fun e e' => ?_, fun v => ⟨t v, hm v, ?_⟩⟩
  · refine eq_of_integralLog_eq hp (by simp [hb, hmass]) (hb _) (by simp [hb, hmass, hbt, ht]) ?_
    simp only [integralLog_mul hp, integralLog_push hp, map_mul, augmentation_push, hb, hmass, mul_one, hba,
      map_add, map_sub, push_of, move_move (.of_normal (lastTerm X) e) (.of_normal _ e'), ← ha]
    ring
  · apply eq_of_integralLog_eq hp <;> simp [hp, hb, hbt, hba, haV v v.2, move_of_mem v.2]

theorem chain_oneCocycle (h : Standing ρ X) (hk : 2 ≤ k) (N : ℕ → Cover X)
    (hN : ∀ i, (N i).subgroup.Normal) (hle : ∀ i, (N (i + 1)).subgroup ≤ (N i).subgroup)
    (hcofinal : ∀ U : Cover X, ∃ i, (N i).subgroup ≤ U.subgroup)
    (u : ∀ i, X.group → Iwasawa p (Layer (N i).subgroup))
    (hcompat : ∀ i e, Iwasawa.map p (Layer.inclusion (hle i)) (u (i + 1) e) = u i e)
    (hu : ∀ i e e', u i (e * e') = u i e * push p (N i).subgroup (N i).subgroup e (u i e'))
    (hlast : ∀ i, ∀ v ∈ lastTerm X, u i v = 1) (i : ℕ) :
    ∃ b, IsUnit b ∧
      ∀ e, u i e * b = Iwasawa.augmentation p _ (u i e) • push p (N i).subgroup (N i).subgroup e b := by
  have hanti : Antitone fun i => (N i).subgroup := antitone_nat_of_succ_le hle
  have hinf : ⨅ i, (N i).subgroup = lastTerm X :=
    le_antisymm ((iInf_mono' hcofinal).trans (iInf_cover X).le) (le_iInf fun i => (N i).derived_le)
  have hpush (e i j) (hij : i ≤ j) : push p (N j).subgroup (N i).subgroup 1 (u j e) = u i e := by
    induction j, hij using Nat.le_induction with
    | base => exact push_of_mem (one_mem _) _
    | succ j hij ih => rw [← push_push_one (hanti hij) (hle j), push_one (hle j), hcompat, ih]
  choose w hw using fun e => exists_of_iInf (fun i => (N i).isClosed) hanti.directed_ge hinf (u · e)
    fun i j hij => by
      rw [← hpush e i _ (le_max_left i j), push_push_one hij (hanti (le_max_left i j)),
        hpush e j _ (le_max_right i j)]
  have hext {a b} := ext_of_iInf (p := p) (a := a) (b := b) (fun i => (N i).isClosed) hanti.directed_ge hinf
  have hcomm (i e) := push_comm (p := p) (.of_normal (N i).subgroup e) (N i).derived_le (N i).derived_le
  let χ : X.group →* ℤ_[p] :=
    ⟨⟨fun e => Iwasawa.augmentation p _ (u i e), by simp [hlast i 1 (one_mem _)]⟩, by simp [hu]⟩
  have hχ (e) : Iwasawa.augmentation p _ (u i e) = χ e := rfl
  obtain ⟨b, hb, hwb⟩ := unit_oneCocycle h hk (fun e => χ e⁻¹ • w e)
    (fun e => by
      rw [map_smul, ← augmentation_push (U₀ := (N i).subgroup) (e := 1), hw, hχ, smul_eq_mul, ← map_mul,
        inv_mul_cancel, map_one])
    (fun e e' => hext fun j => by simp [← hcomm, hw, hu, mul_smul])
    fun v hv => hext fun j => by simp [← hχ, hw, hlast _ v hv, hlast i _ (inv_mem hv)]
  refine ⟨push p _ _ 1 b, isUnit_of_mass (by rwa [augmentation_push]), fun e => ?_⟩
  rw [hcomm, ← hwb, smul_mul_assoc, map_smul, hχ, smul_smul, ← map_mul χ, mul_inv_cancel, map_one, one_smul,
    map_mul, hw]

end MainClauses.AnabelianReciprocity.Tower.Action
