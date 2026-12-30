import Gln.AnabelianGeometry.CoveringTowers.Action.Splitting

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

open Filter Topology

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

namespace Gerbe.Splitting

variable {𝒢 : Gerbe X} (S : 𝒢.Splitting) {U U₀ : Cover X} {F : Ultrafilter X.group} {e : X.group}

structure IsDefect (F : Ultrafilter X.group) (e : X.group) (U : Cover X)
    (a : Iwasawa p (Layer U.subgroup)) : Prop where
  carries : Carries e U.subgroup U.subgroup
  eventually : ∀ᶠ e' in F, Carries e' U.subgroup U.subgroup
  mass : Iwasawa.augmentation p _ a = 1
  tendsto : ∀ v, Tendsto (S.map U U · v) F (𝓝 (a • S.map U U e v))

theorem exists_isDefect (hF : ↑F ≤ 𝓝 e) (hU : ∀ᶠ e' in F, Carries e' U.subgroup U.subgroup) :
    ∃ a, S.IsDefect F e U a := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ, Tendsto (S.map U U) F (𝓝 ψ) := ⟨_, (F.map (S.map U U)).le_nhds_lim⟩
  have h : 𝒢.IsMap U U e ψ := (𝒢.isClosed U).mem_of_tendsto ((tendsto_id'.2 hF).prodMk_nhds hψ)
    (hU.mono fun _ h => S.isMap h)
  obtain ⟨a, ha, haψ⟩ := 𝒢.exists_smul (S.isMap (𝒢.carries h)) h
  exact ⟨a, 𝒢.carries h, hU, ha, fun v => haψ v ▸ tendsto_pi_nhds.1 hψ v⟩

theorem map_comm (h : U.subgroup ≤ U₀.subgroup) (he : Carries e U.subgroup U.subgroup)
    (he₀ : Carries e U₀.subgroup U₀.subgroup) (v) :
    S.map U U₀ 1 (S.map U U e v) = S.map U₀ U₀ e (S.map U U₀ 1 v) := by
  rw [S.map_map (.of_le h) he, S.map_map he₀ (.of_le h), one_mul, mul_one]

variable {S}

theorem IsDefect.push_eq {a a₀} (ha : S.IsDefect F e U a) (ha₀ : S.IsDefect F e U₀ a₀)
    (h : U.subgroup ≤ U₀.subgroup) : push p U.subgroup U₀.subgroup 1 a = a₀ := by
  have hf := S.isMap (.of_le h)
  refine (𝒢.comp hf (S.isMap ha.carries)).cancel fun v => ?_
  rw [Function.comp_apply, ← hf.map_smul, S.map_comm h ha.carries ha₀.carries]
  exact tendsto_nhds_unique_of_eventuallyEq ((hf.continuous.tendsto _).comp (ha.tendsto v))
    (ha₀.tendsto _) ((ha.eventually.and ha₀.eventually).mono fun _ he => S.map_comm h he.1 he.2 v)

variable [∀ U : Cover X, IsFree p (Layer U.subgroup)] {m : ℤ_[p]}

theorem HasExponent.tendsto_kernel (hS : S.HasExponent m) {ι : Type*} {l : Filter ι} [l.NeBot]
    {z : ι → X.kernel} (hz : Tendsto z l (𝓝 1)) {v : ι → (𝒢.complex U).module} {v₀}
    (hv : Tendsto v l (𝓝 v₀)) : Tendsto (fun i => S.map U U (z i) (v i)) l (𝓝 v₀) := by
  obtain ⟨y, hy⟩ : ∃ y : ι → U.subgroup, ∀ᶠ i in l, (z i).1 = (y i).1 :=
    Eventually.choice (r := fun i (y : U.subgroup) => (z i).1 = y.1) <|
      (hz.eventually_mem (U.isOpenIn.isOpen.mem_nhds (one_mem _))).mono fun i h => ⟨⟨z i, h⟩, rfl⟩
  have hy₁ : Tendsto y l (𝓝 1) := tendsto_subtype_rng.2 ((tendsto_subtype_rng.1 hz).congr' hy)
  have hc : Continuous fun x : U.subgroup => Iwasawa.of p (IsFree.powerMap m (Layer.mk _ x)) :=
    Iwasawa.continuous_of.comp ((map_continuous _).comp (map_continuous _))
  have := ((hc.tendsto' 1 1 (by simp)).comp hy₁).smul hv
  rw [one_smul] at this
  exact this.congr' (hy.mono fun i h => by dsimp only [Function.comp_apply]; rw [h, hS])

theorem IsDefect.invariant [U.subgroup.Normal] (hS : S.HasExponent m) (hF : ↑F ≤ 𝓝 e) {a}
    (ha : S.IsDefect F e U a) {y : X.group} (hy : y ∈ X.kernel) :
    push p U.subgroup U.subgroup y a = a := by
  have hmap e := S.isMap (.of_normal U.subgroup e)
  have hmul e e' := S.map_map (.of_normal U.subgroup e) (.of_normal U.subgroup e')
  let z (e' : X.group) : X.kernel := ⟨e' * e⁻¹ * y * (e' * e⁻¹)⁻¹ * y⁻¹,
    mul_mem (Carries.of_normal X.kernel _ y hy) (inv_mem hy)⟩
  have hz : Tendsto z F (𝓝 1) :=
    ((Continuous.subtype_mk (by fun_prop) _ : Continuous z).tendsto' e 1
      (Subtype.ext (by simp))).mono_left hF
  refine (hmap (y * e)).cancel fun v => ?_
  have := tendsto_nhds_unique_of_eventuallyEq
    (hS.tendsto_kernel hz (((hmap y).continuous.tendsto _).comp (ha.tendsto v)))
    (ha.tendsto (S.map U U (e⁻¹ * (y * e)) v)) <| .of_forall fun e' => by
      simp only [Function.comp_apply, hmul, z]
      exact congrArg (S.map U U · v) (by group)
  rwa [(hmap y).map_smul, hmul, hmul, mul_inv_cancel_left] at this

theorem HasExponent.continuousOn (hS : S.HasExponent m) (h : Standing ρ X) (hk : 2 ≤ k) (U : Cover X)
    (v) : ContinuousOn (S.map U U · v) {e | Carries e U.subgroup U.subgroup} := by
  intro e _
  refine (tendsto_iff_ultrafilter _ _ _).2 fun F hFU => ?_
  have hF : ↑F ≤ 𝓝 e := hFU.trans nhdsWithin_le_nhds
  choose a ha using fun n => S.exists_isDefect (U := Cover.frattini X n) hF (.of_forall (.of_normal _))
  have hcl n := (Cover.frattini X n).isClosed
  obtain ⟨b, hb⟩ := exists_of_iInf (W := lastTerm X) hcl (directed_frattini X) Cover.iInf_frattini a
    fun i j => (ha i).push_eq (ha j)
  have hb₁ : b = 1 := by
    have hmass := (ha 0).mass
    rw [← hb, augmentation_push] at hmass
    rw [measure_invariant h hk (a := b) fun y hy => ?_, hmass, map_one]
    refine ext_of_iInf hcl (directed_frattini X) Cover.iInf_frattini fun n => ?_
    have hn := (Cover.frattini X n).derived_le
    rw [← push_comm (.of_normal _ y) hn hn, hb, (ha n).invariant hS hF hy]
  obtain ⟨c, hc⟩ := S.exists_isDefect (U := U) hF (hFU self_mem_nhdsWithin)
  obtain ⟨n, hn⟩ := U.exists_frattini_le
  simpa only [← (ha n).push_eq hc hn, ← hb, hb₁, map_one, one_smul] using hc.tendsto v

end Gerbe.Splitting

end MainClauses.AnabelianReciprocity.Tower.Action
