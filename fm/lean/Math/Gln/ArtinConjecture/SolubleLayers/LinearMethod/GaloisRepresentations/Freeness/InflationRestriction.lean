import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.InflationRestriction
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Main
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Rep.Free
open ArtinSoluble.R.Moduli Matrix Lines Function ArtinSoluble.Bundle
variable {p : ℕ} [Fact p.Prime] {K L : LimitField p} {A k ν ι ι' : Type} [CommRing A] [CA.IsCNL A] [Field k] [Algebra A k] [Fintype ν] [DecidableEq ν]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {ρ : MatRep K.toSubgroup ν k} (hL : IsGaloisExt K.toSubgroup L.toSubgroup)
  {S T Z Z' : Set (Place p)} {v : Place p} {E : ImagQuad p} {Q : ι → Marked p} {ℓ : ι → ν → k}
include hL

theorem galLoc (v : Place p) : IsGaloisExt (v.D ⊓ K.toSubgroup) (v.D ⊓ L.toSubgroup) :=
  ⟨inf_le_inf_left _ hL.le, fun _ g _ x => ⟨v.D.mul_mem (v.D.mul_mem g.1 x.1) (v.D.inv_mem g.1), hL.conj_mem _ g.2 _ x.2⟩⟩

theorem injLoc (h : localInv (ρ.res hL.le).lin v = ⊥) : Injective (cobd ((ρ.res inf_le_right).res (galLoc hL v).le).lin) :=
  (injective_iff_map_eq_zero _).2 fun _ e => h.le fun g hg => sub_eq_zero.1 (congrFun e ⟨g, hg, g.2⟩)

theorem injGlob (h : localInv (ρ.res hL.le).lin v = ⊥) : Injective (cobd (ρ.res hL.le).lin) :=
  (injective_iff_map_eq_zero _).2 fun _ e => h.le fun g _ => sub_eq_zero.1 (congrFun e g)

theorem trivial_of_res (reg : ∀ v ∈ S, localInv (ρ.res hL.le).lin v = ⊥) {h} (hh : h ∈ ρ.cocycles A T)
    (t : h ∘ Subgroup.inclusion hL.le ∈ trivialOn (ρ.res hL.le).lin S) : h ∈ trivialOn ρ.lin S := fun v hv => by
  obtain ⟨x, e⟩ := t v hv
  obtain ⟨y, e⟩ := cobd_of_res _ (galLoc hL v) (injLoc hL (reg v hv)) (h := h ∘ Subgroup.inclusion inf_le_right)
    (fun a b => hh.mul ⟨a, a.2.2⟩ ⟨b, b.2.2⟩) ⟨x, funext fun g => (e ⟨g, g.2.2⟩ g.2.1).symm⟩
  exact ⟨y, fun g hg => (congrFun e ⟨g, hg, g.2⟩).symm⟩

theorem detects_of (l : ρ.Lined A E S Z Q ℓ) (reg : localInv (ρ.res hL.le).lin v = ⊥)
    (H : (ρ.res hL.le).SelmerClasses A (S ∪ primes K Q) (∅ ∪ primes K Q) = ⊥) : ρ.Detects A S Q ℓ := fun h hh z => by
  have t := (trivialOn_primes_iff l hh).2 (by
    ext (i | i)
    · simp [hh.unr _ (τ_mem (l.new.deep i) (l.new.not_mem i))]
    · exact z i)
  refine mem_range_iff.1 (cobd_of_res ρ hL (injGlob hL reg) hh.mul (selmer_eq_bot_iff.1 H ⟨res_mem ρ _
    ⟨hh.mul, hh.cont, fun g ⟨w, a, b⟩ => hh.unr g ⟨w, fun c => a (.inl c), b⟩⟩, fun w hw => ?_⟩))
  exact (t w (hw.resolve_left id)).imp fun x e g => e ⟨g, hL.le g.2⟩

theorem point_of (l : ρ.Lined A E S Z Q ℓ) {Q' : ι' → Marked p} {ℓ'} (l' : (ρ.res hL.le).Lined A E S Z' Q' ℓ')
    (h : (ρ.res hL.le).IsBundlePoint A S Q' ℓ') (e : primes L Q' = primes K Q) (hv : v ∈ S) {c : ι → ν → k}
    (hc : ∀ i, ℓ i ⬝ᵥ c i = 1 ∧ ρ (inK K (Q i).φ) *ᵥ c i = c i) : ρ.IsBundlePoint A S Q ℓ := by
  have r := h.reg_tate
  have d := dual_eq_bot (Z₁ := ∅) l' h
  rw [MatRep.tate_res] at r d
  exact ⟨fun v hv => bot_unique fun x hx => (h.reg v hv).le fun g => hx ⟨g, hL.le g.2⟩,
    fun v hv => bot_unique fun x hx => (r v hv).le fun g => hx ⟨g, hL.le g.2⟩,
    detects_of hL l (h.reg v hv) (e ▸ selmer_eq_bot_of_detects l' (ℓ_φ l') h.detects), c, fun i => (hc i).2,
    detects_of hL (lined_tate l hc) (r v hv) (e ▸ d)⟩

theorem extLoc (hρ : ρ.Cont A) (reg : localInv (ρ.res hL.le).lin v = ⊥) {h} (hh : h ∈ (ρ.res hL.le).cocycles A T) (hv : v ∈ S)
    (hi : ∀ g, act ρ hL g h - h ∈ trivialOn (ρ.res hL.le).lin S) :
    ∃ c : ↥(v.D ⊓ K.toSubgroup) → ν → k, c ∈ (ρ.res inf_le_right).cocycleFam A ∅ k ∧
      ∀ x, c (Subgroup.inclusion (galLoc hL v).le x) = h ⟨x, x.2.2⟩ := by
  let r := ρ.res (inf_le_right (a := v.D))
  let f (x : ↥(v.D ⊓ L.toSubgroup)) := h ⟨x, x.2.2⟩
  have G := galLoc hL v
  have : ∀ g, ∃ x, cobd (r.res G.le).lin x = act r G g f - f := fun g =>
    (hi ⟨g, g.2.2⟩ v hv).imp fun x e => funext fun y => (e ⟨y, y.2.2⟩ y.2.1).symm
  choose c hc using this
  have h0 : Injective (cobd (r.res G.le).lin) := injLoc hL reg
  have hm (a b) : c (a * b) = c a + r a *ᵥ c b := h0 (by rw [map_add, ← act_cobd r G, hc, hc, hc]; simp)
  have hr (x) : c (Subgroup.inclusion G.le x) = f x := h0 (by rw [hc, act_inner r G (h := f) fun a b => hh.mul ⟨a, a.2.2⟩ ⟨b, b.2.2⟩])
  refine ⟨c, ⟨hm, ?_, fun _ => False.elim⟩, hr⟩
  let N := L.toSubgroup.subgroupOf (v.D ⊓ K.toSubgroup)
  have : CompactSpace ↥(v.D ⊓ K.toSubgroup) := isCompact_iff_compactSpace.1 (v.isClosed_D.inter K.isClosed).isCompact
  have : DiscreteTopology (_ ⧸ N) := QuotientGroup.discreteTopology (L.isOpen.preimage continuous_subtype_val)
  let t (g : ↥(v.D ⊓ K.toSubgroup)) := (g : _ ⧸ N).out
  have ht : IsLocallyConstant t := ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk (N := N))).comp _
  let n (g) : L.toSubgroup := ⟨((t g)⁻¹ * g).1, (QuotientGroup.eq (s := N)).1 (QuotientGroup.out_eq' (g : _ ⧸ N))⟩
  have hn : Continuous n := (continuous_subtype_val.comp (ht.continuous.inv.mul continuous_id)).subtype_mk _
  refine ((IsCont.of_isLocallyConstant (ht.comp c)).add (hρ.tensor (ht.comp (Subgroup.inclusion inf_le_right)).continuous
    (hh.cont.comp hn))).congr fun g => ?_
  rw [← show c ((t g)⁻¹ * g) = h (n g) from hr ⟨_, ((t g)⁻¹ * g).2.1, (n g).2⟩]
  exact (hm (t g) ((t g)⁻¹ * g)).symm.trans (by simp)

theorem exists_base (l : ρ.Lined A E S Z Q ℓ) (pt : ρ.IsBundlePoint A S Q ℓ) (hS : IsPrimeSet K S)
    (reg : ∀ v ∈ S, localInv (ρ.res hL.le).lin v = ⊥) {h} (hh : h ∈ (ρ.res hL.le).cocycles A T)
    (hi : ∀ g, act ρ hL g h - h ∈ trivialOn (ρ.res hL.le).lin S) :
    ∃ b ∈ ρ.cocycles A (S ∪ primes K Q), b ∘ Subgroup.inclusion hL.le - h ∈ trivialOn (ρ.res hL.le).lin S := by
  obtain ⟨n, v, r⟩ := hS.exists_reps
  choose c hc e using fun j => extLoc hL l.rep.cont (reg _ (r.mem j)) hh (r.mem j) hi
  obtain ⟨b, hb, x⟩ := point_onto l pt v r.mem r.inj c hc
  refine ⟨b, hb, fun w hw => ?_⟩
  obtain ⟨j, g, hg, rfl⟩ := r.surj w hw
  obtain ⟨x, hx⟩ := x j
  have a : act ρ hL ⟨g, hg⟩ (b ∘ Subgroup.inclusion hL.le - h) - (b ∘ Subgroup.inclusion hL.le - h) ∈ trivialOn (ρ.res hL.le).lin S := by
    rw [map_sub, sub_sub_sub_comm, act_res ρ hL hb.mul]
    exact sub_mem (fun _ _ => ⟨_, fun _ _ => rfl⟩) (hi _)
  obtain ⟨y, hy⟩ := a _ hw
  refine ⟨ρ ⟨g, hg⟩ *ᵥ x - y, fun d hd => ?_⟩
  have m : (cj hL ⟨g, hg⟩ d).1 ∈ (v j).D ⊓ L.toSubgroup := ⟨Place.mem_D_smul.1 hd, (cj hL _ d).2⟩
  have : act ρ hL ⟨g, hg⟩ (b ∘ Subgroup.inclusion hL.le - h) d = cobd (ρ.res hL.le).lin (ρ ⟨g, hg⟩ *ᵥ x) d := by
    rw [← act_cobd ρ hL, act_apply, act_apply]
    exact congrArg _ (sub_eq_of_eq_add' ((hx (Subgroup.inclusion (galLoc hL _).le ⟨_, m⟩)).trans (congrArg (· + _) (e j ⟨_, m⟩))))
  rw [map_sub, sub_sub_sub_comm, ← hy d hd, ← cobd_apply, ← this]
  exact (sub_sub_cancel ..).symm

end ArtinSoluble.L.Rep.Free
