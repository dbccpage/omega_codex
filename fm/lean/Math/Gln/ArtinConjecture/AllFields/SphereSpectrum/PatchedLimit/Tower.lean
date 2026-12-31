import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.FiniteToriDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.InducedChains
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.NeighbouringLayers
noncomputable section
namespace ArtinAllFields.SphereSpectrum.Lim
open ArtinSoluble Filter Topology
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ Qt pw)
variable {p N n : ℕ} [Fact p.Prime] {E : ImagQuad p}

section
variable {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [z : IsFiniteZpModule p Γ]

theorem eventually_power_subgroup_le {H : Subgroup Γ} (o : IsOpen (H : Set Γ)) : ∀ᶠ l in atTop, (pw Γ l).toSubgroup ≤ H := by
  obtain ⟨k, h⟩ := IsFiniteZpModule.exists_pow_mem ⟨H, o⟩
  filter_upwards [eventually_ge_atTop k]
  rintro l le _ ⟨g, rfl⟩
  obtain ⟨c, e⟩ := pow_dvd_pow p (le.trans l.le_succ)
  rw [powMonoidHom_apply, e, pow_mul']; exact h _

theorem locallyConstant_factors_through_pow {Y : Type} {φ : Γ → Y} (lc : IsLocallyConstant φ) : ∀ᶠ l in atTop, ∀ x c, φ (c * x ^ p ^ (l + 1)) = φ c := by
  have := z.isTopologicalGroup
  have := z.compactSpace
  let H : Subgroup Γ := ⟨⟨⟨{x | ∀ c, φ (c * x) = φ c}, fun a b c => by rw [← mul_assoc, b, a]⟩, by simp⟩, fun a c => by rw [← a, inv_mul_cancel_right]⟩
  refine (eventually_power_subgroup_le (H.isOpen_of_mem_nhds (g := 1) ?_)).mono fun l h x => h ⟨x, rfl⟩
  refine (isCompact_univ.eventually_forall_of_forall_eventually (P := fun x c => φ (c * x) = φ c) fun c _ => ?_).mono fun _ h c => h c trivial
  filter_upwards [(lc.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (1, c), (lc.comp_continuous continuous_snd).eventually_eq ((1 : Γ), c)]
  simp +contextual

def powerQuotientAut (g : MulAut Γ) (l : ℕ) : MulAut (Qt Γ l) := QuotientGroup.congr _ _ g (g.map_range_powMonoidHom _)

def powerQuotientLevels {C : Type} [Preorder C] {g : MulAut Γ} (U : Levels C g) (l : ℕ) : Levels C (powerQuotientAut g l) :=
  ⟨fun c => (U.U c).map (QuotientGroup.mk' _), fun _ _ h => Subgroup.map_mono (U.anti h), by rintro c _ ⟨x, m, rfl⟩; exact ⟨_, U.stable c x m, rfl⟩⟩

def powerQuotientLatMap {α : Type} {g : MulAut Γ} (V : LatMap p α g n) (l : ℕ) : LatMap p α (powerQuotientAut g l) n :=
  ⟨(QuotientGroup.mk' _).comp V.ν, fun t => congrArg QuotientGroup.mk (V.rot t)⟩
end

section
variable {F : Fld E} (S : F.Lev)

theorem toT_lim (l : ℕ) (t : Fin N → F.IdeleSequence) : ∀ᶠ m in NatHyperfilter, toT S N (l, m) (t · m) = QuotientGroup.mk fun i => S.localArtinSymbol (t i) := by
  filter_upwards [eventually_all.2 fun i => (ArtinAllFields.Pat.isCharacter_toFiniteTorus (S := S) l).lim (t i)] with m h
  rw [toT, MonoidHom.finset_prod_apply, ← Finset.univ_prod_mulSingle fun i => S.localArtinSymbol (t i), QuotientGroup.mk_prod]
  exact Finset.prod_congr rfl fun i _ => congrArg (ArtinAllFields.Pat.Qt.map l (S.emb i)) (h i)

theorem toT_smooth (a : StageIndex₂) : SmithTheory.Smooth (S.st a.2) (toT S N a) := (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
  have h := ArtinAllFields.Pat.isCharacter_toFiniteTorus (S := S) a.1
  filter_upwards [eventually_all.2 fun i : Fin N => ((h.smooth a.2).comp_continuous (continuous_apply i)).eventually_eq t] with u e
  rw [toT, MonoidHom.finset_prod_apply, MonoidHom.finset_prod_apply]
  exact Finset.prod_congr rfl fun i _ => congrArg (ArtinAllFields.Pat.Qt.map a.1 (S.emb i)) ((h.part a.2 _).trans ((e i).trans (h.part a.2 _).symm))
end

variable {L : ℕ → Fld E} {le : ∀ k, L k ≤ L 0} {S : (L 0).Lev} {C D Y E₀ : Type} [CommGroup D] [Preorder C] [OrderBot C]

def stChr (T : Tori le S N n) (a : StageIndex₂) (χ : ∀ k, Qt ((S.above (le k)).Tor N) a.1 →* D) (k : ℕ) : Torus ((L k).StageField a.2) N →* D × Qt T.𝒬 a.1 :=
  ((χ k).prod (ArtinAllFields.Pat.Qt.map a.1 (T.q k))).comp (toT (S.above (le k)) N a)

theorem exists_stage {T : Tori le S N n} {U : Levels C T.g} (h : IsNeat T U) (i : ℕ) {φ : S.LevelClassGroup → Y}
    (lc : ∀ k ≤ n, IsLocallyConstant (φ ∘ downCl le S n k)) {e : E₀ → Qb}
    (fix : ∀ s ∈ E.E, ∀ x, toAbsoluteGalois p s (e x) = e x) {ι : ∀ m k, E₀ → (L k).StageField m} (hι : ∀ m k x, (L k).toAlgebraicClosure m (ι m k x) = e x) :
    ∀ᶠ a : StageIndex₂ in StageUltrafilter₃, ∃ (χ : ∀ k, Qt ((S.above (le k)).Tor N) a.1 →* Qt (S.Tor N) i) (ψ : ∀ k, Qt (S.above (le k)).LevelClassGroup a.1 → Y),
      (∀ k t, χ k (QuotientGroup.mk t) = QuotientGroup.mk (layerTorusNorm le S N n k t)) ∧ (∀ k ≤ n, ∀ c, ψ k (QuotientGroup.mk c) = φ (downCl le S n k c)) ∧
      IsNeatQuotient p n (fun k => (S.above (le k)).st a.2) (stChr T a χ) (⨆ c, (powerQuotientLevels U a.1).U c) ∧
      Nonempty (Stage n (fun k => (L k).side a.2) (fun k => (S.above (le k)).st a.2) (ι a.2) (powerQuotientAut T.g a.1) T.c (stChr T a χ)
        fun k x => ψ k (ArtinAllFields.Pat.toCl (S.above (le k)) a x)) := by
  obtain ⟨T₀, neat⟩ := h.neat
  refine ArtinAllFields.Pat.eventually_stageUltrafilter_iff.2 (Nat.hyperfilter_le_atTop ?_)
  filter_upwards [eventually_power_subgroup_le (h.isOpen ⊥), eventually_power_subgroup_le (pw (S.Tor N) i).isOpen, (Set.finite_Iic n).eventually_all.2 fun k l => locallyConstant_factors_through_pow (lc k l),
    eventually_ge_atTop T.c, eventually_ge_atTop T₀.c] with l lU li lφ l₁ l₀
  obtain ⟨χ, hχ⟩ : ∃ χ : ∀ k, Qt ((S.above (le k)).Tor N) l →* Qt (S.Tor N) i, ∀ k t, χ k (QuotientGroup.mk t) = QuotientGroup.mk (layerTorusNorm le S N n k t) :=
    ⟨fun k => (powMonoidHom (p ^ (n - k))).comp ((QuotientGroup.map _ _ (.id _) li).comp (ArtinAllFields.Pat.Qt.map l ((S.above (le k)).toTor S N (le k)))), fun _ _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ∀ k, Qt (S.above (le k)).LevelClassGroup l → Y, ∀ k ≤ n, ∀ c, ψ k (QuotientGroup.mk c) = φ (downCl le S n k c) := by
    refine ⟨fun k c => φ (downCl le S n k c.out), fun k hk c => ?_⟩
    obtain ⟨⟨_, x, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul (pw _ l).toSubgroup c
    exact (congrArg (φ ∘ downCl le S n k) e).trans (lφ k hk x c)
  have st (T : Tori le S N n) (c : T.c ≤ l) := T.stages _ _ Y E₀ (QuotientGroup.mk' (pw _ i).toSubgroup) (QuotientGroup.mk' (pw T.𝒬 l).toSubgroup) (powerQuotientAut T.g l) φ e
    QuotientGroup.mk_surjective (fun _ => rfl)
    (fun x z => let ⟨y, e⟩ := (QuotientGroup.eq_one_iff (N := (pw T.𝒬 l).toSubgroup) x).1 z; ⟨y ^ p ^ (l + 1 - T.c), by rwa [← pow_mul, ← pow_add, Nat.sub_add_cancel (by omega)]⟩)
    fix ι (fun m => stChr T (l, m) χ) (fun m k x => ψ k (ArtinAllFields.Pat.toCl (S.above (le k)) (l, m) x)) hι
    (fun k _ t => (toT_lim (S.above (le k)) l t).mono fun m e => (congrArg ((χ k).prod (ArtinAllFields.Pat.Qt.map l (T.q k))) e).trans (Prod.ext (hχ ..) rfl))
    fun k hk x => ((ArtinAllFields.Pat.isChr_toCl (S := S.above (le k)) l).lim x).mono fun m e => (congrArg (ψ k) e).trans (hψ k hk _)
  filter_upwards [st T l₁, st T₀ l₀] with m s ⟨s₀⟩
  refine ⟨χ, ψ, hχ, hψ, fun k hk => (s₀.neat k hk).imp fun v a => ⟨a.1, fun t o mem => a.2 t o ?_⟩, s⟩
  replace mem := iSup_le (fun c => (powerQuotientLevels U l).anti (bot_le (a := c))) mem
  obtain ⟨x, e⟩ := QuotientGroup.mk_surjective (toT (S.above (le k)) N (l, m) t)
  rw [stChr, MonoidHom.comp_apply, ← e] at mem ⊢
  obtain ⟨y, e⟩ := neat k hk ⊥ x ((Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' _).trans_le lU)).le mem)
  exact ⟨y, congrArg QuotientGroup.mk e⟩

end ArtinAllFields.SphereSpectrum.Lim
