import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.PurePointRing
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.SimpleTransforms
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Ex.ExchangeJoin
open CategoryTheory IsLocalRing Gal Function
open Pat (OO ultraLimitHom StageIndex₂)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W A B B' H K : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
  [CommRing A] [CommRing B] [CommRing B'] [CommRing H] [Field K]
  {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {Z : Set (𝔣.Ops 𝔫)} {𝒜 : D.Cls} {𝔶 : Ideal (𝒰 (OO W) D.K n)} {N 𝔮 𝔮' : Ideal (𝕋 (OO W) D.K n)} {σ τ : CharacterOrdering D n}
  {α : OO 𝔣.Λ →+* A} (𝔰 : Stages 𝔣 α) {c : ℕ}

variable (Z 𝔶 𝔮 σ τ c) in
def DetectsCommonCharacters (γ : CyclicPatchedModules.Mat (𝔰.ord 𝔫 σ).X (𝔰.ord 𝔫 τ).X) : Prop := ∃ (K : Type) (_ : Field K) (g : _ →+* K) (ψ : A →+* K) (ϑ : _ → K), RingHom.ker g = 𝔮 ∧
  (∀ a, ψ (α a) = g (𝔣.ι a)) ∧ (∀ T ∈ 𝔣.monos Z, 𝔣.ThVal (sheet S 𝔶) (g.comp (pT W σ)) T (ϑ T) ∧ 𝔣.ThVal (sheet S 𝔶) (g.comp (pT W τ)) T (ϑ T)) ∧
  (𝔰.ord 𝔫 σ).SeesAt (𝔰.ord 𝔫 τ) (𝔣.monos Z) ψ ϑ (Sh.top (n + 1) 𝔫.K) c γ

theorem Ctx.isTr (h : Ctx 𝔣 Z 𝒜 𝔶) {γ} (t : 𝔰.IsOrderingTransform 𝔫 σ τ c γ) : (𝔰.ord 𝔫 σ).IsTr (𝔰.ord 𝔫 τ) (𝔣.monos Z) c γ := (t.isTr h.th.deep).mono fun _ => h.th.const

theorem ker_twist (ρ : OO 𝔣.Λ →+* B) (σ : CharacterOrdering D n) :
    .span {ρ 𝔣.wInLimitRing} ⊔ (𝔣.weightIdeal₂ (blk D b)).map ρ = .span {ρ.comp (𝔣.framePermuteCharacters σ) 𝔣.wInLimitRing} ⊔ (𝔣.weightIdeal₂ (σ.blk b)).map (ρ.comp (𝔣.framePermuteCharacters σ)) := by
  rw [← Ideal.map_map, 𝔣.map_wtsR_permR, RingHom.comp_apply, 𝔣.framePermuteCharacters_wR]

section
variable [IsCNL B] [IsLocalRing B'] {𝒯 : List (𝔣.Tower 𝔫)} {ρ : OO 𝔣.Λ →+* B} {π : B →+* H} {g : 𝕋 (OO W) D.K n →+* H} {θ : 𝔣.Ops 𝔫 → B} {e : 𝔣.Ops 𝔫 →₀ B}
  {f : B →+* B'} {ψ : A →+* B'} (s : Site 𝔣 Z 𝔶 N 𝔮 𝒯 ρ π g θ e)

variable (b S 𝔶 σ π g f) in
abbrev sheetIdeal₂ : Ideal B' := (germ π (g.comp (pT W σ)) (hecke ((σ.blk b).locus 𝔶 S))).map f

variable (b α ρ f ψ) in
structure Red : Prop where
  su : Surjective f
  comm : ψ.comp α = f.comp ρ
  ker : RingHom.ker f = .span {ρ 𝔣.wInLimitRing} ⊔ (𝔣.weightIdeal₂ (blk D b)).map ρ

variable (h : IsPt b 𝔣 Z 𝒜 𝔶 (𝔮.comap (pT W σ)) σ)
include s h

theorem Site.exists_red (sα : Surjective α) (kα : RingHom.ker α = 𝔣.weightIdeal₂ (blk D b)) :
    ∃ (B' : Type) (_ : CommRing B') (_ : IsLocalRing B') (f : B →+* B') (ψ : _), Red b α ρ f ψ := by
  obtain ⟨B', _, _, f, su, k⟩ := exists_quot ((ker_twist ρ σ).trans_le (((s.twist σ).le_germ h).trans ((s.twist σ).germ_le h)))
  obtain ⟨ψ, e⟩ := fac sα (g := f.comp ρ) fun r m => k.ge (Ideal.mem_sup_right (Ideal.mem_map_of_mem ρ (kα.le m)))
  exact ⟨B', _, ‹_›, f, ψ, su, e, k⟩

theorem Site.apart' (r : Red b α ρ f ψ) {υ} (inv : υ * υ = 1) (eq : τ = σ * υ) (h' : IsPt b 𝔣 Z 𝒜 𝔶 (𝔮.comap (pT W τ)) τ)
    (d : Distant (hecke ((σ.blk b).locus 𝔶 S)) ((hecke ((τ.blk b).locus 𝔶 S)).comap (pT W υ)) (𝔮.comap (pT W σ)) c) :
    Apart (sheetIdeal₂ b S 𝔶 σ π g f) (sheetIdeal₂ b S 𝔶 τ π g f) c := by
  have a := (s.twist σ).apart inv h.reg.le h.sheet_le (by rw [comap_mul, ← eq]; exact h'.reg.le) d
  rw [RingHom.comp_assoc, ← pT_mul, ← eq] at a
  exact a.map r.su ((r.ker.trans (ker_twist ρ τ)).trans_le ((s.twist τ).le_germ h'))

variable (ag : Agrees 𝔣 Z 𝔶 π (g.comp (pT W σ)) θ)
include ag

theorem Site.pure (r : Red b α ρ f ψ) : ∃ val, Lifts 𝔣 Z 𝔶 π (g.comp (pT W σ)) val ∧
    ((𝔰.ord 𝔫 σ).bc ψ).Pure (𝔣.monos Z) (f ∘ θ) (emap f e) (Sh.top (n + 1) 𝔫.K) (sheetIdeal₂ b S 𝔶 σ π g f) (f ∘ val) := by
  obtain ⟨val, l, res⟩ := (s.twist σ).ord h ag r.su (r.ker.trans (ker_twist ρ σ))
  rw [← RingHom.comp_assoc, ← r.comm] at res
  have k := ker_eq_maximalIdeal ((residue B').comp f) (residue_surjective.comp r.su)
  refine ⟨val, l, s.un.map f, res.eqv (𝔰.eqv_ord 𝔫 σ h.th.deep ψ (map_natCast f p ▸ s.up.map f)),
    Ideal.map_le_iff_le_comap.2 (((s.twist σ).germ_le h).trans k.ge), fun T m => ?_⟩
  obtain ⟨κ, e⟩ := fac s.nb.surj ((ker_le s.nb).trans k.ge)
  rw [← e] at k
  have le := h.reg₀.le.trans (ker_centre (s.twist σ).nb k).ge
  exact (RingHom.congr_fun e _).symm.trans (((l _ κ le T (Frame.monos_le m)).unique le (ag _ κ k T m)).trans (RingHom.congr_fun e _))

theorem Site.exists_hits_baseChange_cmat (sα : Surjective α) (su : Surjective f) (comm : ψ.comp α = f.comp ρ) {γ} (w : DetectsCommonCharacters Z 𝔶 𝔮 σ τ 𝔰 c γ) : Agrees 𝔣 Z 𝔶 π (g.comp (pT W τ)) θ ∧
    ((𝔰.ord 𝔫 σ).bc ψ).Hits ((𝔰.ord 𝔫 τ).bc ψ) (𝔣.monos Z) (f ∘ θ) (Sh.top (n + 1) 𝔫.K) c (CyclicPatchedModules.coefficientGradedMap (ArtinAllFields.OperatorCalculus.tens ψ) γ) := by
  obtain ⟨K, _, g', ψ', ϑ, k, e, t, sees⟩ := w
  obtain ⟨x, rfl, kx⟩ := s.nb.exists_centre k
  have v (T m) := (t T m).1.unique (h.reg₀.le.trans (Ideal.comap_mono k.ge)) (ag _ x kx T m)
  obtain ⟨κ, eq⟩ := fac su ((le_maximalIdeal (RingHom.ker_ne_top f)).trans kx.ge)
  obtain rfl : ψ' = κ.comp ψ := (RingHom.cancel_right sα).1 (by
    rw [RingHom.comp_assoc, comm, ← RingHom.comp_assoc, eq]; exact RingHom.ext fun a => (e a).trans (congrArg x (s.nb.comm a)))
  exact ⟨.of s.nb.surj kx fun T m => v T m ▸ (t T m).2, K, inferInstance, κ, by rw [ker_fac su, eq, kx, map_maximalIdeal_of_surjective f su],
    (OrdinaryComplexParts.seesAt_comp ψ κ).2 (sees.mono le_rfl fun T m => (v T m).trans (RingHom.congr_fun eq _).symm)⟩

theorem Site.wit (r : Red b α ρ f ψ) (h' : IsPt b 𝔣 Z 𝒜 𝔶 (𝔮.comap (pT W τ)) τ) (ag' : Agrees 𝔣 Z 𝔶 π (g.comp (pT W τ)) θ) {γ} (t : 𝔰.IsOrderingTransform 𝔫 σ τ c γ)
    (hit : ((𝔰.ord 𝔫 σ).bc ψ).Hits ((𝔰.ord 𝔫 τ).bc ψ) (𝔣.monos Z) (f ∘ θ) (Sh.top (n + 1) 𝔫.K) c (CyclicPatchedModules.coefficientGradedMap (ArtinAllFields.OperatorCalculus.tens ψ) γ))
    (ap : Apart (sheetIdeal₂ b S 𝔶 σ π g f) (sheetIdeal₂ b S 𝔶 τ π g f) c) (le : 𝔮' ≤ 𝔮) (a : IsPt b 𝔣 Z 𝒜 𝔶 (𝔮'.comap (pT W σ)) σ) (a' : IsPt b 𝔣 Z 𝒜 𝔶 (𝔮'.comap (pT W τ)) τ) :
    DetectsCommonCharacters Z 𝔶 𝔮' σ τ 𝔰 c γ := by
  have q := a.reg.1.comap (pT W σ⁻¹)
  have l := le_comap (mul_inv_cancel σ) ((s.le σ).trans a.reg₀.le)
  rw [comap_mul, mul_inv_cancel, comap_one] at q l
  obtain ⟨K, _, x, rfl⟩ := s.nb.exists_over q l le
  obtain ⟨κ, eq⟩ := fac r.su ((r.ker.trans (ker_twist ρ σ)).trans_le (((s.twist σ).le_germ h).trans (germ_ker (h := x) a.reg.le)))
  have z {σ} (a : IsPt b 𝔣 Z 𝒜 𝔶 ((RingHom.ker (x.comp g)).comap (pT W σ)) σ) : sheetIdeal₂ b S 𝔶 σ π g f ≤ RingHom.ker κ := by
    rw [ker_fac r.su, eq]; exact Ideal.map_mono (germ_ker a.reg.le)
  obtain ⟨val, l, u⟩ := s.pure 𝔰 h ag r
  obtain ⟨val', l', u'⟩ := s.pure 𝔰 h' ag' r
  obtain ⟨v, sees⟩ := u.spread u' ((h.isTr 𝔰 t).bc ψ) hit ap (z a) (z a')
  have e (y) : κ (f y) = x (π y) := RingHom.congr_fun eq y
  refine ⟨K, inferInstance, _, _, _, rfl, fun a => ?_, fun T m => ⟨?_, ?_⟩, (OrdinaryComplexParts.seesAt_comp ψ κ).1 sees⟩
  · exact (congrArg κ (RingHom.congr_fun r.comm a)).trans ((e _).trans (congrArg x (s.nb.comm a).symm))
  · rw [Function.comp_apply, ← v T m, Function.comp_apply, e]; exact l _ x a.reg₀.le T (Frame.monos_le m)
  · rw [Function.comp_apply, Function.comp_apply, e]; exact l' _ x a'.reg₀.le T (Frame.monos_le m)
end

variable (b 𝔣 Z 𝒜 𝔶) in
structure Steps : Prop extends Ctx 𝔣 Z 𝒜 𝔶 where
  diag : ∀ σ : CharacterOrdering D n, 𝔣.OrdPure Z (sheet S 𝔶) (hecke ((σ.blk b).diag.locus 𝔶 S))
  coll : ∀ (σ : CharacterOrdering D n) v (j : Fin n), (σ.blk b).IsStep v j → 𝔣.OrdPure Z (sheet S 𝔶) (hecke ((σ.blk b).coll v j 𝔶 S))

theorem cmat_eq_zero_of_eq_zero (ψ : A →+* B) {P P' : CyclicPatchedModules.Cx A} {M : CyclicPatchedModules.Mat P P'} (h : M = 0) : CyclicPatchedModules.coefficientGradedMap (ArtinAllFields.OperatorCalculus.tens ψ) M = 0 := by rw [h, map_zero]

theorem isStep_back {v} {j : Fin n} (h : (σ.blk b).IsStep v j) : ((σ * .step v j).blk b).IsStep v j := by
  have k (σ : CharacterOrdering D n) (i : Fin (n + 1)) : (σ.blk b).wt v i = (blk D b).wt v (σ v i) := dif_pos i.2
  refine ⟨h.1, h.2.symm.imp (Eq.trans ((k _ j.castSucc).trans (.trans ?_ (k _ j.succ).symm))) (Eq.trans ((k _ j.succ).trans (.trans ?_ (k _ j.castSucc).symm)))⟩ <;>
    simp [CharacterOrdering.step]

namespace Steps
variable (h : Steps b 𝔣 Z 𝒜 𝔶) {v : WildPrime D.K} {j : Fin n}
include h

theorem pt_diag (e : 𝔮 = hecke ((σ.blk b).diag.locus 𝔶 S)) : IsPt b 𝔣 Z 𝒜 𝔶 𝔮 σ :=
  have i := inner_diag (b := b) h.y h.lev h.U σ
  ⟨h.1, _, _, e, i, le_rfl, i, h.diag σ⟩

theorem pt_coll (st : (σ.blk b).IsStep v j) (e : 𝔮 = hecke ((σ.blk b).coll v j 𝔶 S)) : IsPt b 𝔣 Z 𝒜 𝔶 𝔮 σ :=
  have i := inner_coll h.y h.lev h.U σ st
  ⟨h.1, _, _, e, i, le_rfl, i, h.coll σ v j st⟩

theorem next (st : (σ.blk b).IsStep v j) (e : 𝔮.comap (pT W σ) = hecke ((σ.blk b).diag.locus 𝔶 S)) :
    𝔮.comap (pT W (σ * .step v j)) = hecke (((σ * .step v j).blk b).diag.locus 𝔶 S) := by
  rw [← comap_mul, e]; exact (hecke_step h.y h.lev h.U σ st).1

variable (sα : Surjective α) (kα : RingHom.ker α = 𝔣.weightIdeal₂ (blk D b))
include sα kα

theorem step (st : (σ.blk b).IsStep v j) (hd : 𝔮'.comap (pT W σ) = hecke ((σ.blk b).diag.locus 𝔶 S)) :
    letI τ : CharacterOrdering D n := σ * CharacterOrdering.step v j
    ∃ γ, 𝔰.IsOrderingTransform 𝔫 σ τ (v.1.place.locDeg D.K.G) γ ∧ DetectsCommonCharacters Z 𝔶 𝔮' σ τ 𝔰 (v.1.place.locDeg D.K.G) γ := by
  obtain ⟨N₀, B, H, _, _, _, ρ₀, π, g₀, θ, e, s₀, ag₀⟩ := (h.pt_coll st rfl).exists_site [] (by simp)
  obtain ⟨N, 𝔮, ρ, g, s, hc, ag, le⟩ : ∃ N 𝔮 ρ g, Site 𝔣 Z 𝔶 N 𝔮 [] ρ π g θ e ∧ 𝔮.comap (pT W σ) = hecke ((σ.blk b).coll v j 𝔶 S) ∧
      Agrees 𝔣 Z 𝔶 π (g.comp (pT W σ)) θ ∧ 𝔮' ≤ 𝔮 :=
    ⟨_, _, _, _, s₀.twist σ⁻¹, by rw [comap_mul, inv_mul_cancel, comap_one], by rwa [RingHom.comp_assoc, ← pT_mul, inv_mul_cancel, pT_one, RingHom.comp_id],
      le_comap (mul_inv_cancel σ) (hd.trans_le (hecke_step h.y h.lev h.U σ st).2)⟩
  clear s₀ ag₀
  obtain ⟨c₁, c₂⟩ := coll_step h.y h.lev h.U σ st
  have same {K : Type} [Field K] {x : H →+* K} (k : RingHom.ker (x.comp π) = maximalIdeal B) : x.comp (g.comp (pT W (σ * .step v j))) = x.comp (g.comp (pT W σ)) := by
    refine RingHom.ext fun r => ?_
    have m : pT W (.step v j) r - r ∈ hecke ((σ.blk b).coll v j 𝔶 S) := c₂ r
    rw [← hc, ← ker_centre (s.twist σ).nb k, RingHom.sub_mem_ker_iff] at m
    simpa only [pT_mul, RingHom.comp_apply] using m
  have a := h.pt_coll st hc
  obtain ⟨B', _, _, f, ψ, r⟩ := s.exists_red a sα kα
  have k := ker_eq_maximalIdeal ((residue B').comp f) (residue_surjective.comp r.su)
  obtain ⟨x, eq⟩ := fac s.nb.surj ((ker_le s.nb).trans k.ge)
  rw [← eq] at k
  have a' : IsPt b 𝔣 Z 𝒜 𝔶 (𝔮.comap (pT W (σ * .step v j))) (σ * .step v j) :=
    h.pt_coll (isStep_back st) (by rw [c₁, ← hc, ← ker_centre (s.twist (σ * .step v j)).nb k, same k, ker_centre (s.twist σ).nb k])
  have ag' : Agrees 𝔣 Z 𝔶 π (g.comp (pT W (σ * .step v j))) θ := fun K _ x k => by rw [same k]; exact ag K x k
  have := h.noeth (h.sheet_le (σ := σ * .step v j) (b := b))
  have ap := s.apart' a r (υ := .step v j) (by classical simp [CharacterOrdering.step, ← Pi.mulSingle_mul]) rfl a' (by rw [hc]; exact distant_coll h.y h.lev h.U σ st)
  obtain ⟨val, -, u⟩ := s.pure 𝔰 a ag r
  obtain ⟨val', -, u'⟩ := s.pure 𝔰 a' ag' r
  obtain ⟨t, M, rel, top, tr, at_⟩ := 𝔰.simple 𝔫 σ h.th.deep v j
  have pt (σ y) : (residue B').comp ψ (α (𝔣.framePermuteCharacters σ y)) = x.comp (g.comp (pT W σ)) (𝔣.ι y) :=
    (congrArg (residue B') (RingHom.congr_fun r.comm _)).trans ((RingHom.congr_fun eq _).symm.trans (congrArg x ((s.twist σ).nb.comm y).symm))
  obtain ⟨z, sees⟩ := at_ _ ((residue B').comp ψ) (map_natCast (x.comp π) p ▸ s.up.map _) fun y => by rw [pt, pt, same k]
  obtain ⟨w, -, hw⟩ := u.res.vec u.le (OrdinaryComplexParts.baseChange_baseChange₂ ..)
  replace rel : KosRel t M := rel
  obtain ⟨J, d, hit⟩ := u.hits_kos u' (rel.bc ψ) (cmat_eq_zero_of_eq_zero ψ top) (fun l => ker_residue.le (z l)) (fun J d => (h.isTr 𝔰 (tr J d)).bc ψ)
    ⟨_, inferInstance, residue B', ker_residue, (OrdinaryComplexParts.seesAt_comp ψ _).2 ((sees _ w).mono (fun _ => h.th.const) fun T m => (hw T).trans (u.eq T m))⟩ ap
  exact ⟨M J, tr J d, s.wit 𝔰 a ag r a' ag' (tr J d) hit ap le (h.pt_diag hd) (h.pt_diag (h.next st hd))⟩

theorem path (pa : τ.Path b c) (inv : τ * τ = 1) (hd : 𝔮 = hecke (((1 : CharacterOrdering D n).blk b).diag.locus 𝔶 S))
    (d : Distant (hecke (((1 : CharacterOrdering D n).blk b).locus 𝔶 S)) ((hecke ((τ.blk b).locus 𝔶 S)).comap (pT W τ)) 𝔮 c) (le : 𝔮' ≤ 𝔮) (a : IsPt b 𝔣 Z 𝒜 𝔶 𝔮' 1)
    (a' : IsPt b 𝔣 Z 𝒜 𝔶 (𝔮'.comap (pT W τ)) τ) : ∃ γ, 𝔰.IsOrderingTransform 𝔫 1 τ c γ ∧ DetectsCommonCharacters Z 𝔶 𝔮' 1 τ 𝔰 c γ := by
  obtain ⟨N, B, H, _, _, _, ρ, π, g, θ, e, s, ag⟩ := (h.pt_diag hd).exists_site [] (by simp)
  replace hd := comap_one.trans hd
  replace ag : Agrees 𝔣 Z 𝔶 π (g.comp (pT W 1)) θ := by rwa [pT_one, RingHom.comp_id]
  have o := h.pt_diag hd
  obtain ⟨B', _, _, f, ψ, r⟩ := s.exists_red o sα kα
  obtain ⟨val, -, u⟩ := s.pure 𝔰 o ag r
  obtain ⟨hd', ag', γ, t, hit⟩ : 𝔮.comap (pT W τ) = hecke ((τ.blk b).diag.locus 𝔶 S) ∧ Agrees 𝔣 Z 𝔶 π (g.comp (pT W τ)) θ ∧ ∃ γ, 𝔰.IsOrderingTransform 𝔫 1 τ c γ ∧
      (Apart (sheetIdeal₂ b S 𝔶 1 π g f) (sheetIdeal₂ b S 𝔶 τ π g f) c →
        ((𝔰.ord 𝔫 1).bc ψ).Hits ((𝔰.ord 𝔫 τ).bc ψ) (𝔣.monos Z) (f ∘ θ) (Sh.top (n + 1) 𝔫.K) c (CyclicPatchedModules.coefficientGradedMap (ArtinAllFields.OperatorCalculus.tens ψ) γ)) := by
    clear inv d a'
    induction pa with
    | nil => exact ⟨hd, ag, _, 𝔰.isT_id 𝔫 1 h.th.deep, fun _ => by rw [CyclicPatchedModules.cmat_mat_eq_mat_map, CategoryTheory.Functor.map_id]; exact u.hits_id⟩
    | step _ st ih =>
      obtain ⟨hd, ag, γ, t, hit⟩ := ih
      obtain ⟨γ', t', w⟩ := h.step 𝔰 sα kα st hd
      obtain ⟨ag', hit'⟩ := s.exists_hits_baseChange_cmat 𝔰 (h.pt_diag hd) ag sα r.su r.comm w
      obtain ⟨_, -, u'⟩ := s.pure 𝔰 (h.pt_diag hd) ag r
      obtain ⟨_, -, u''⟩ := s.pure 𝔰 (h.pt_diag (h.next st hd)) ag' r
      refine ⟨h.next st hd, ag', _, t'.comp h.th.deep t, ?_⟩
      have := u.hits_comp u' u'' ((h.isTr 𝔰 t).bc ψ) ((h.isTr 𝔰 t').bc ψ) hit hit'
      rw [CyclicPatchedModules.cmat_map_comp]; exact this
  have ap := s.apart' (c := c) o r inv (one_mul τ).symm (h.pt_diag hd') (by rwa [comap_one])
  exact ⟨γ, t, s.wit 𝔰 o ag r (h.pt_diag hd') ag' t (hit ap) ap le (by rwa [comap_one]) a'⟩

end ArtinAllFields.EF.RankInduction₂.Ex.ExchangeJoin.Steps
