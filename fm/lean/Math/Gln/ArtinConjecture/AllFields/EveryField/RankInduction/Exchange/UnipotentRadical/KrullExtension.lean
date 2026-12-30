import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.KrullTotalComplex
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.ChangeOfCoefficients
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Sh CyclicPatchedModules
variable {A A' ι : Type} [CommRing A] [CommRing A']

def PerfMod (u : A) (X : ArtinAllFields.OperatorCalculus.Cx A) : Prop := ∃ (X₀ : _) (I : Ideal A) (q : X₀ ⟶ X), Perf u X₀ ∧ ∀ i, Red I (q.f i).hom

theorem PerfMod.exists_fini_of_perfMod [IsNoetherianRing A] {u : A} {X : ArtinAllFields.OperatorCalculus.Cx A} (h : PerfMod u X) : ∃ T, KrullChainMapExtension.PowerHomotopicFiniteRank u X T := by
  obtain ⟨W, I, q, ⟨r, h⟩, red⟩ := h
  have ex (i j) (f : W.X i ⟶ W.X j) : ∃ g : X.X i →ₗ[A] X.X j, ∀ x, g (q.f i x) = q.f j (f x) :=
    KrullChainMapExtension.desc (red i).surj ((q.f j).hom ∘ₗ f.hom) fun x z => (red j).ker.ge (small_map f.hom ((red i).ker.le z))
  choose g hg using ex
  refine ⟨r.support, fun i => ?_⟩
  obtain ⟨k, _, ⟨v, rfl⟩, a, b, s, t, e⟩ := h i
  rw [(RingHom.injective_iff_ker_eq_bot (RingHom.id A)).1 fun _ _ => id, Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at e
  obtain ⟨f, m, hf⟩ : ∃ f, u ^ k • .id - f ∈ nulls X X ⊥ i i ∧ ∀ x, f (q.f i x) = q.f i (t (v⁻¹.1 • s x)) := by
    refine ⟨u ^ k • .id - v⁻¹.1 • (dif X _ _ ∘ₗ g _ _ a + g _ _ b ∘ₗ dif X _ _), ?_, fun x => ?_⟩
    · rw [sub_sub_cancel]; exact Submodule.smul_mem _ _ (KrullChainMapExtension.mem_nulls.2 ⟨_, _, fun _ => rfl⟩)
    have : v.1 • u ^ k • x - dif W _ _ (a x) - b (dif W _ _ x) = t (s x) := congrArg (·.hom x) e
    simp [← this, hg, ← hom_dif, smul_sub, smul_smul, sub_sub]
  refine ⟨k, f, m, (Submodule.fg_range ((q.f i).hom ∘ₗ t.hom)).of_le (Set.range_subset_iff.2 ((red i).surj.forall.2 fun x => ⟨_, (hf x).symm⟩)),
    fun n => LinearMap.ext ((red i).surj.forall.2 fun x => (hf x).trans ?_)⟩
  rw [show v⁻¹.1 • s x = 0 from funext fun j => (j.cast (Finsupp.notMem_support_iff.1 n)).elim0, map_zero, map_zero]; rfl

theorem KrullChainMapExtension.null_weak {u : A} {ψ : A →+* A'} (C : ArtinAllFields.OperatorCalculus.Coeff ψ) (hu : IsUnit (ψ u)) {X Y : ArtinAllFields.OperatorCalculus.Cx A} {F} (h : F ∈ weak X Y u) {c} (f : CyclicPatchedModules.Mat X Y)
    (e : ∀ i j, i + c = j → f i j = ent F i j) : CyclicPatchedModules.Null ⊥ c (coefficientGradedMap C f) := CyclicPatchedModules.null_iff.2 fun i j l => by
  choose m hm using fun i j => Filter.Eventually.exists (h i j)
  have := (CyclicPatchedModules.Null.coeff C (n := c) (f := fun i j => u ^ m i j • ent F i j) (fun i j _ => hm i j) Ideal.map_bot.le).entry i j l
  rwa [cmat_apply₂, map_smulₛₗ, map_pow, Submodule.smul_mem_iff_of_isUnit _ (hu.pow _), ← e i j l] at this

theorem krull [IsNoetherianRing A] [Finite ι] {u : A} {𝔭 : Ideal A} [𝔭.IsPrime] (mem : u ∈ 𝔭) {ψ : A →+* A'} (hu : IsUnit (ψ u))
    (hψ : ∀ a ∉ 𝔭, IsUnit (ψ a)) {X Y : ι → ArtinAllFields.OperatorCalculus.Cx A} (hX : ∀ a, PerfMod u (X a)) (hY : ∀ a, PerfMod u (Y a))
    (Arr : ∀ a b, (X a ⟶ X b) → (Y a ⟶ Y b) → Prop) {c : ℤ} {o : ι} {γ : CyclicPatchedModules.Mat (X o) (Y o)} (hγ : IsChainMapMod ⊥ c γ)
    (h : ∀ e : ℕ, ∃ (Z : ι → ArtinAllFields.OperatorCalculus.Cx A) (q : ∀ a, Y a ⟶ Z a) (t : ∀ a, CyclicPatchedModules.Mat (X a) (Z a)), (∀ a i, Red (.span {u ^ e}) ((q a).f i).hom) ∧
      (∀ a, IsChainMapMod ⊥ c (t a)) ∧ (∀ a b f g, Arr a b f g → ∃ g', q a ≫ g' = g ≫ q b ∧ CyclicPatchedModules.Null ⊥ c (t b ∘[0] mat f - mat g' ∘[c] t a)) ∧
      ∃ d ∉ 𝔭, CyclicPatchedModules.Null ⊥ c (t o - d • mat (q o) ∘[c] γ)) :
    ∃ t : ∀ a, CyclicPatchedModules.Mat ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj (X a)) ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj (Y a)), (∀ a, IsChainMapMod ⊥ c (t a)) ∧
      (∀ a b f g, Arr a b f g → CyclicPatchedModules.Null ⊥ c (t b ∘[0] mat ((ArtinAllFields.OperatorCalculus.tens ψ).cx.map f) - mat ((ArtinAllFields.OperatorCalculus.tens ψ).cx.map g) ∘[c] t a)) ∧
      CyclicPatchedModules.Null ⊥ c (t o - baseChangeMatrix ψ γ) := by
  obtain ⟨k, m, n⟩ := ((Filter.eventually_all.2 fun a => (hX a).exists_fini_of_perfMod.choose_spec.eventually_nonempty_finiteModel).and (Filter.eventually_all.2 fun a => (hY a).exists_fini_of_perfMod.choose_spec.eventually_nonempty_finiteModel)).exists
  choose Z q t red ch sq δ hδ ho using h
  obtain ⟨d, hd, T, cT, To, Ta⟩ := KrullChainMapExtension.solve_tot mem (fun a => (m a).some) (fun a => (n a).some) q
    (fun e a => Function.Surjective.piMap fun i => (red e a i).surj) (fun e a x z => by
      have := fun i => (red e a i).ker.le (x := x i) (congrFun z i)
      simp only [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at this
      choose y _ hy using this
      exact ⟨y, funext hy⟩) (fun e a => KrullChainMapExtension.chn_sgn_tot_of_isCh (ch e a)) hδ (KrullChainMapExtension.chn_sgn_tot_of_isCh hγ)
    fun e => KrullChainMapExtension.null_tot fun j => ⟨_, _, (ho e).entry (j - c) j, by simp [KrullChainMapExtension.tot_apply (sub_add_cancel j c), mat_comp_at]⟩
  obtain ⟨v, hv⟩ := ((hψ d hd).mul ((hu.pow k).pow 3)).exists_left_inv
  rw [show baseChangeMatrix ψ γ = coefficientGradedMap _ γ from rfl]
  generalize ArtinAllFields.OperatorCalculus.tens ψ = C
  refine ⟨fun a => v • coefficientGradedMap C (KrullChainMapExtension.ent (T a)), fun a => (IsChainMapMod.coeff C (.of_entry fun i j e => ?_) Ideal.map_bot.le).smul v, fun a b f g r => ?_, ?_⟩
  · rw [Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero]
    ext x
    simp [← KrullChainMapExtension.dT_pi_single, cT a _, KrullChainMapExtension.sgn_smul, KrullChainMapExtension.tot_apply (rfl : j + 1 = _)]
  · have := KrullChainMapExtension.null_weak C hu (Ta a b f g fun e => (sq e a b f g r).imp fun g' h => ⟨h.1, KrullChainMapExtension.null_tot fun j =>
      ⟨_, _, h.2.entry (j - c) j, by simp [KrullChainMapExtension.tot_apply (sub_add_cancel j c), mat_comp_at]⟩⟩) (c := c)
      (KrullChainMapExtension.ent (T b) ∘[0] mat f - mat g ∘[c] KrullChainMapExtension.ent (T a)) fun i j e => by ext; simp [mat_comp_at _ _ e, KrullChainMapExtension.th_single]
    simpa only [map_sub, cmat_map_comp, cmat_mat_eq_mat_map, CyclicPatchedModules.smul_comp, CyclicPatchedModules.comp_smul, smul_sub] using this.smul v
  · have := KrullChainMapExtension.null_weak C hu To (c := c) (KrullChainMapExtension.ent (T o) - (d * (u ^ k) ^ 3) • γ) fun i j e => by ext; simp [KrullChainMapExtension.tot_apply e]
    simpa only [map_sub, cmat_map_smul, smul_sub, smul_smul, map_mul, map_pow, hv, one_smul] using this.smul v

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
