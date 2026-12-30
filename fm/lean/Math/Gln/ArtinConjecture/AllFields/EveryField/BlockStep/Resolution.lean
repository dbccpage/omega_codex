import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Operators
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothModuleBaseChange.BaseChange
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BasicModuleResolution.InflatedInduction
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BasicModuleResolution.AdelicPowers
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory _root_.ArtinAllFields.Cx Sh
variable {p n M Q q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  {N : ℕ} (X : Side p K) {S : Set (Pl K)} {B : Blk n M K} {V : Rep.{0} R (GroupTimesTorus n M K)}

variable (p) in
def ModP (V V' : Rep.{0} R (GroupTimesTorus n M K)) : Prop := Module.Free R V ∧ ∃ f : V ⟶ V', Function.Surjective f.hom ∧ Function.Exact (fun v : V => p • v) f.hom

theorem exists_neat_level_resolution (w : B.V ⊆ wild p K) {J J₀ : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J) (h₀ : IsCompactOpenSubgroupAt B.V J₀) : ∃ 𝔫 : NeatLevel p B,
    ∀ (R : Type) [CommRing R] [IsSt p R] S, IsLev p S → ∃ 𝒬 : Set (Rep.{0} R (GroupTimesTorus n M K)),
      (∀ V ∈ 𝒬, IsSmoothOfLevel S B V ∧ (∃ ι : Type, Nonempty (V ≃ₗ[R] ι →₀ R ⧸ Ideal.span {(p : R)})) ∧ ∃ V'' ∈ 𝒬, ∃ V' ∈ 𝒬, ∃ (a : V'' ⟶ V') (b : V' ⟶ V) (s : V →ₗ[R] V'),
        Function.Injective a.hom ∧ Function.Exact a.hom b.hom ∧ Function.LeftInverse b.hom s ∧ ∃ V₀, 𝔫.IsBasic S V₀ ∧ IsSmoothOfLevel S B V₀ ∧ ModP p V₀ V') ∧
      ∀ (W : Rep.{0} R J) π, IsSmoothRep W → Module.Free R W → (∀ g : J, g.1 ∈ J₀ → ∀ w, ∃ y, W.ρ g w = w + p • y) → (π ≅ (compactInductionFunctor R B.V J).obj W) →
        IsSmoothOfLevel S B ((infl n).obj π) ∧ ∃ V ∈ 𝒬, ModP p ((infl n).obj π) V := by
  classical
  obtain ⟨Q, pow, free⟩ := ArtinAllFieldsProofs.NeatLevelAdelicPowers.exists_Q (K := K) (p := p)
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero (p * Q ^ 2) := ⟨by
    obtain ⟨e, rfl⟩ := pow
    exact mul_ne_zero hp0 (pow_ne_zero _ (pow_ne_zero _ hp0))⟩
  obtain ⟨𝕂, co𝕂, le𝕂, h𝕂₀, h𝕂J, nrm𝕂⟩ := ArtinAllFieldsProofs.NeatLevelAdelicPowers.exists_core hJ h₀ (p * Q ^ 2)
  let 𝔫 : NeatLevel p B := ⟨𝕂, Q, w, co𝕂, pow, le𝕂, free⟩
  refine ⟨𝔫, fun R _ _ S lev => ?_⟩
  let κ : GroupTimesTorus n M K →* GroupTimesTorus n M K :=
    { toFun := cut S B
      map_one' := Prod.ext (map_one _) (funext fun _ => map_one _)
      map_mul' := fun a b => Prod.ext (map_mul _ _ _) (funext fun _ => map_mul _ _ _) }
  have κ_apply : ∀ a, κ a = cut S B a := fun _ => rfl
  have idem : ∀ x, κ (κ x) = κ x := fun x => Prod.ext (by simp [κ_apply, cut, part_part])
    (funext fun i => by simp [κ_apply, cut, part_part])
  let Hs : Subgroup (GroupTimesTorus n M K) :=
    { carrier := 𝔫.set S
      one_mem' := ⟨by rw [← κ_apply, map_one]; exact 𝕂.one_mem, 1, by rw [← κ_apply, map_one]; simp⟩
      mul_mem' := fun {a b} ⟨ha, t, ht⟩ ⟨hb, t', ht'⟩ => ⟨by rw [← κ_apply, map_mul]; exact 𝕂.mul_mem ha hb, t * t', by
        rw [← κ_apply, map_mul, Prod.snd_mul, κ_apply, κ_apply, ht, ht', mul_pow]⟩
      inv_mem' := fun {a} ⟨ha, t, ht⟩ => ⟨by rw [← κ_apply, map_inv]; exact 𝕂.inv_mem ha, t⁻¹, by
        rw [← κ_apply, map_inv, Prod.snd_inv, κ_apply, ht, inv_pow]⟩ }
  have memH : ∀ a, a ∈ Hs ↔ (κ a).1 ∈ 𝕂 ∧ ∃ t, (κ a).2 = t ^ Q := fun _ => Iff.rfl
  let P : Subgroup (GroupTimesTorus n M K) := ArtinAllFieldsProofs.NeatLevelAdelicPowers.LevelProdTorus (T := Fin n → (Af K)ˣ) (part B.V) J
  have oL : IsOpen (ArtinAllFieldsProofs.NeatLevelAdelicPowers.PreimageLevelSubgroup (part B.V) J : Set (GA K M)) := hJ.isOpen
  have oP : IsOpen (P : Set (GroupTimesTorus n M K)) := ArtinAllFieldsProofs.NeatLevelAdelicPowers.isOpen_productLevel_of_preimageLevelSubgroup _ _ oL
  have oH : IsOpen (Hs : Set (GroupTimesTorus n M K)) := by
    refine Subgroup.isOpen_of_mem_nhds Hs (g := 1) ?_
    have hQ : Q ≠ 0 := by obtain ⟨e, rfl⟩ := pow; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    have fS : ∀ i : Fin n, ({v ∈ S | ¬B.Has v i} : Set (Pl K)).Finite := fun i => lev.finite.subset fun v hv => hv.1
    choose N hN hNs using fun i : Fin n => ArtinAllFieldsProofs.NeatLevelAdelicPowers.exists_pow_nhds (fS i) hQ
    have h1 : (part B.V ⁻¹' (𝕂 : Set (GA K M))) ∈ nhds (1 : GA K M) := co𝕂.isOpen.mem_nhds (by simp)
    have h2 : {t : Fin n → (Af K)ˣ | ∀ i, t i ∈ N i} ∈ nhds (1 : Fin n → (Af K)ˣ) :=
      Filter.eventually_all.2 fun i => (continuous_apply i).continuousAt.preimage_mem_nhds (hN i)
    have h3 : (part B.V ⁻¹' (𝕂 : Set (GA K M))) ×ˢ {t : Fin n → (Af K)ˣ | ∀ i, t i ∈ N i} ∈ nhds (1 : GroupTimesTorus n M K) := by
      rw [show (1 : GroupTimesTorus n M K) = ((1 : GA K M), (1 : Fin n → (Af K)ˣ)) from rfl, nhds_prod_eq]
      exact Filter.prod_mem_prod h1 h2
    filter_upwards [h3] with a ha
    obtain ⟨ha1, ha2⟩ := ha
    exact ⟨ha1, fun i => Classical.choose (hNs i _ (ha2 i)), funext fun i => Classical.choose_spec (hNs i _ (ha2 i))⟩
  have leHP : Hs ≤ P := fun a ha => Subgroup.mem_prod.2 ⟨h𝕂J ha.1, trivial⟩
  have nrmHP : ArtinAllFieldsProofs.NeatLevelAdelicPowers.Nrm P Hs := fun l hl h hh => by
    rw [memH] at hh ⊢
    obtain ⟨h1, t, ht⟩ := hh
    refine ⟨?_, t, ?_⟩
    · rw [map_mul, map_mul, map_inv]
      exact nrm𝕂 _ (Subgroup.mem_prod.1 hl).1 _ h1
    · rw [map_mul, map_mul, map_inv, Prod.snd_mul, Prod.snd_mul, Prod.snd_inv, ht, mul_inv_cancel_comm]
  have kerH : ∀ k, κ k = 1 → k ∈ Hs := fun k hk => by
    rw [memH, hk]; exact ⟨𝕂.one_mem, 1, by simp⟩
  have hLv : ∀ U, ArtinAllFieldsProofs.NeatLevelAdelicPowers.IsSmoothTrivialFreeModQuotient P (Ideal.span {(p : R)}) Hs U → IsSmoothOfLevel S B (ArtinAllFieldsProofs.NeatLevelAdelicPowers.indP P U) := fun U gU =>
    ⟨ArtinAllFieldsProofs.NeatLevelAdelicPowers.isSmooth_ind_obj₂ _ _, fun a => ArtinAllFieldsProofs.NeatLevelAdelicPowers.rho_idempotent_induced oP leHP gU.triv κ idem kerH a⟩
  have hLvB : ∀ ι : Type, IsSmoothOfLevel S B (ArtinAllFieldsProofs.NeatLevelAdelicPowers.basicG (R := R) Hs (ι →₀ R)) := fun ι =>
    ⟨ArtinAllFieldsProofs.NeatLevelAdelicPowers.isSmooth_ind_obj₂ _ _, fun a => ArtinAllFieldsProofs.NeatLevelAdelicPowers.rho_idem_basic _ κ idem kerH a⟩
  have hBs : ∀ ι : Type, 𝔫.IsBasic S (ArtinAllFieldsProofs.NeatLevelAdelicPowers.basicG (R := R) Hs (ι →₀ R)) := fun ι => ⟨ι, ⟨Iso.refl _⟩⟩
  have sub := ArtinAllFieldsProofs.NeatLevelAdelicPowers.le_gfp (ArtinAllFieldsProofs.NeatLevelAdelicPowers.step_T₀ p oH oP leHP nrmHP hLv hLvB hBs)
  refine ⟨ArtinAllFieldsProofs.NeatLevelAdelicPowers.gfp p (IsSmoothOfLevel S B) (𝔫.IsBasic S), fun V hV => ArtinAllFieldsProofs.NeatLevelAdelicPowers.gfp_step V hV, ?_⟩
  intro W π smW frW hW e
  have cκ : Continuous (part (K := K) (B := Matrix (Fin M) (Fin M) (Af K)) B.V) := Lc.continuous_part _
  have idem₁ : ∀ x : GA K M, part B.V (part B.V x) = part B.V x := fun x => by rw [part_part, Set.inter_self]
  refine ⟨⟨ArtinAllFieldsProofs.NeatLevelAdelicPowers.isSmooth_inflation_of_iso_compactInduction (part B.V) J e, fun a => ArtinAllFieldsProofs.NeatLevelAdelicPowers.rho_idem_pi (part B.V) J oL idem₁ e a.1⟩,
    ArtinAllFieldsProofs.NeatLevelAdelicPowers.indP P (ArtinAllFieldsProofs.NeatLevelAdelicPowers.U₀ (T := Fin n → (Af K)ˣ) (part B.V) J p W), sub ⟨_, ?_, rfl⟩, ?_⟩
  · exact ArtinAllFieldsProofs.NeatLevelAdelicPowers.isSmoothTrivialFreeModQuotient_reduction (part B.V) J p cκ smW Hs J₀ (fun x hx => h𝕂₀ ((memH x).1 hx).1) hW
  · have := frW
    exact ArtinAllFieldsProofs.NeatLevelAdelicPowers.modP_inflateFst (part B.V) J p oL cκ smW e

theorem IsSmoothOfLevel.bc [Algebra R R'] (h : IsSmoothOfLevel S B V) : IsSmoothOfLevel S B ((baseChangeRep R').obj V) :=
  ⟨ArtinAllFieldsProofs.SmoothModuleBaseChange.isSmooth_baseChange h.smooth, fun a => ArtinAllFieldsProofs.SmoothModuleBaseChange.bcRep_rho_congr V (h.at_ a)⟩
theorem NeatLevel.IsBasic.bc [Algebra R R'] [Module.Free R R'] [Module.Finite R R'] {𝔫 : NeatLevel p B} (h : 𝔫.IsBasic S V) : 𝔫.IsBasic S ((baseChangeRep R').obj V) := by
  obtain ⟨ι, ⟨e⟩⟩ := h
  exact ⟨ι, ⟨(baseChangeRep R').mapIso e ≪≫ ArtinAllFieldsProofs.SmoothModuleBaseChange.baseChangeIndIso (𝔫.set S) ι⟩⟩

end ArtinAllFields.EF.BlockStep₂
