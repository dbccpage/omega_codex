import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.LimitFunction
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8c_lim
open DworkFamily.St (Ql AbsGaloisRat)

variable {p : ℕ} [hp : Fact p.Prime]
variable {G N : Subgroup AbsGaloisRat} {M b : ℕ} {c : ℕ → AbsGaloisRat → Ql p} (hM : 0 < M)
  (hG : IsOpen (G : Set AbsGaloisRat)) (hN : N.Normal) (hNo : IsOpen (N : Set AbsGaloisRat)) (hNG : N ≤ G)
  (hE : ∀ᶠ n in ArtinSoluble.NatHyperfilter, Good G N M b (c n))
  {GK : Subgroup (ArtinSoluble.𝔾 p)} (hGK : ∀ g, g ∈ GK ↔ ArtinSoluble.toAbsoluteGalois p g ∈ G)


include hGK hG in
theorem isOpen_GK : IsOpen (GK : Set (ArtinSoluble.𝔾 p)) := by
  have e : (GK : Set (ArtinSoluble.𝔾 p)) = ArtinSoluble.toAbsoluteGalois p ⁻¹' G := Set.ext fun g => hGK g
  rw [e]; exact hG.preimage (ArtinSoluble.toAbsoluteGalois p).continuous

include hM hG hN hNo hNG hE hGK

theorem fr_ev {s : ℕ → AbsGaloisRat} (hs : ArtinSoluble.ofSeq p s ∈ GK) :
    ∀ᶠ m in ArtinSoluble.NatHyperfilter, s m ∈ G ∧ Good G N M b (c m) := ((ofSeq_mem_iff hG hGK s).1 hs).and hE

theorem L_ofSeq_eq_one {s : ℕ → AbsGaloisRat} (h : ∀ᶠ m in ArtinSoluble.NatHyperfilter, fr (G := G) (N := N) (b := b) (c := c) hM m (s m) = 1) : AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM (ArtinSoluble.ofSeq p s) = 1 := by
  have := disc (p := p) hM
  have : NeZero M := ⟨hM.ne'⟩
  rw [(continuous_Lf_spec hM hG hN hNo hNG hE).2, ArtinSoluble.ultralimit_congr₂ h]
  exact ArtinSoluble.ulim_eq_of_tendsto tendsto_const_nhds

theorem L_one : AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM 1 = 1 := by
  rw [← (ArtinSoluble.ofSeq p).map_one]
  exact L_ofSeq_eq_one hM hG hN hNo hNG hE hGK (.of_forall fun m => fr_one hM)

theorem L_mul {x y : ArtinSoluble.𝔾 p} (hx : x ∈ GK) (hy : y ∈ GK) : AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM (x * y) = AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM x * AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM y := by
  have := disc (p := p) hM
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨hc, hL⟩ := continuous_Lf_spec hM hG hN hNo hNG hE
  have ho := isOpen_GK hG hGK
  have hd : DenseRange (fun z : (ℕ → AbsGaloisRat) × (ℕ → AbsGaloisRat) => (ArtinSoluble.ofSeq p z.1, ArtinSoluble.ofSeq p z.2)) :=
    (ArtinSoluble.denseRange_ofSeq p).prodMap (ArtinSoluble.denseRange_ofSeq p)
  refine hd.induction_on (p := fun z : ArtinSoluble.𝔾 p × ArtinSoluble.𝔾 p => z.1 ∈ GK → z.2 ∈ GK → AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM (z.1 * z.2) = AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM z.1 * AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM z.2)
    (x, y) ?_ ?_ hx hy
  · exact isClosed_imp (ho.preimage continuous_fst) (isClosed_imp (ho.preimage continuous_snd)
      (isClosed_eq (hc.comp continuous_mul) ((hc.comp continuous_fst).mul (hc.comp continuous_snd))))
  · rintro ⟨s, t⟩ hs ht
    dsimp only at hs ht ⊢
    rw [← map_mul, hL, hL, hL]
    have loc : IsLocallyConstant (id : rootsOfUnity M (Ql p) → rootsOfUnity M (Ql p)) := IsLocallyConstant.of_discrete _
    obtain ⟨m, ⟨h1, h2⟩, ⟨h3, -⟩, e1, e2, e3⟩ := ((fr_ev hM hG hN hNo hNG hE hGK hs).and
      ((fr_ev hM hG hN hNo hNG hE hGK ht).and ((ArtinSoluble.eventually_apply_ultralimit loc fun m => fr (G := G) (N := N) (b := b) (c := c) hM m ((s * t) m)).and
      ((ArtinSoluble.eventually_apply_ultralimit loc fun m => fr (G := G) (N := N) (b := b) (c := c) hM m (s m)).and
      (ArtinSoluble.eventually_apply_ultralimit loc fun m => fr (G := G) (N := N) (b := b) (c := c) hM m (t m)))))).exists
    dsimp only [id] at e1 e2 e3
    rw [← e1, ← e2, ← e3, Pi.mul_apply]
    ext
    rw [Subgroup.coe_mul, Units.val_mul, fr_val hM h2 (G.mul_mem h1 h3), fr_val hM h2 h1, fr_val hM h2 h3,
      h2.mul _ h1 _ h3]


theorem L_limSub {U : ℕ → Subgroup AbsGaloisRat} (hU : ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∀ g ∈ U m, g ∈ G → c m g = 1) {x : ArtinSoluble.𝔾 p}
    (hx : x ∈ ArtinSoluble.limSub p U) (hxK : x ∈ GK) : AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM x = 1 := by
  have := disc (p := p) hM
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨hc, -⟩ := continuous_Lf_spec hM hG hN hNo hNG hE
  refine ArtinSoluble.limSub_subset (C := {x | x ∈ GK → AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM x = 1})
    (isClosed_imp (isOpen_GK hG hGK) (isClosed_eq hc continuous_const)) (fun s hs hsK => ?_) hx hxK
  refine L_ofSeq_eq_one hM hG hN hNo hNG hE hGK ?_
  filter_upwards [fr_ev hM hG hN hNo hNG hE hGK hsK, hU] with m h1 h2
  ext; rw [fr_val hM h1.2 h1.1, h2 _ (hs m) h1.1]; rfl

theorem L_inv {x : ArtinSoluble.𝔾 p} (hx : x ∈ GK) : AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM x⁻¹ = (AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM x)⁻¹ := by
  have := L_mul hM hG hN hNo hNG hE hGK (GK.inv_mem hx) hx
  rw [inv_mul_cancel, L_one hM hG hN hNo hNG hE hGK] at this
  exact eq_inv_of_mul_eq_one_left this.symm

def Kf : OpenSubgroup (ArtinSoluble.𝔾 p) where
  carrier := {y | y ∈ GK ∧ AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM y = 1}
  mul_mem' := fun {x y} hx hy => ⟨GK.mul_mem hx.1 hy.1, by rw [L_mul hM hG hN hNo hNG hE hGK hx.1 hy.1, hx.2, hy.2, one_mul]⟩
  one_mem' := ⟨GK.one_mem, L_one hM hG hN hNo hNG hE hGK⟩
  inv_mem' := fun {x} hx => ⟨GK.inv_mem hx.1, by rw [L_inv hM hG hN hNo hNG hE hGK hx.1, hx.2, inv_one]⟩
  isOpen' := by
    have := disc (p := p) hM
    exact (isOpen_GK hG hGK).inter ((isOpen_discrete {1}).preimage (continuous_Lf_spec hM hG hN hNo hNG hE).1)

theorem field_le : ((kernelGaloisSeq G N M b c hM hG hN hNo hNG).field : Set (ArtinSoluble.𝔾 p)) ⊆ Kf hM hG hN hNo hNG hE hGK := by
  have h := ArtinSoluble.LimitField.le_of_ofSeq (K := (kernelGaloisSeq G N M b c hM hG hN hNo hNG).field)
    (L := Kf hM hG hN hNo hNG hE hGK) fun s hs => by
    have h1 := ((kernelGaloisSeq G N M b c hM hG hN hNo hNG).ofSeq_mem_field s).1 hs
    have h2 : ∀ᶠ m in ArtinSoluble.NatHyperfilter, s m ∈ G ∧ c m (s m) = 1 ∧ Good G N M b (c m) :=
      (h1.and hE).mono fun m hm => ⟨(mem_kernelCoreSeq hm.2 hm.1).1, (mem_kernelCoreSeq hm.2 hm.1).2, hm.2⟩
    have hK : ArtinSoluble.ofSeq p s ∈ GK := (ofSeq_mem_iff hG hGK s).2 (h2.mono fun m hm => hm.1)
    refine ⟨hK, L_ofSeq_eq_one hM hG hN hNo hNG hE hGK (h2.mono fun m hm => ?_)⟩
    ext; rw [fr_val hM hm.2.2 hm.1, hm.2.1]; rfl
  exact h

def lchar : GK →* (Ql p)ˣ where
  toFun g := ((AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM g.1 : rootsOfUnity M (Ql p)) : (Ql p)ˣ)
  map_one' := by
    show ((AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM 1 : rootsOfUnity M (Ql p)) : (Ql p)ˣ) = 1
    rw [L_one hM hG hN hNo hNG hE hGK]; rfl
  map_mul' x y := by
    show ((AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM (x.1 * y.1) : rootsOfUnity M (Ql p)) : (Ql p)ˣ) = _
    rw [L_mul hM hG hN hNo hNG hE hGK x.2 y.2]; rfl

theorem lchar_eq_one {g : GK} : lchar hM hG hN hNo hNG hE hGK g = 1 ↔ AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM g.1 = 1 := by
  show ((AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM g.1 : rootsOfUnity M (Ql p)) : (Ql p)ˣ) = 1 ↔ _
  rw [← OneMemClass.coe_one (rootsOfUnity M (Ql p)), Subtype.coe_inj]

theorem lchar_open : ∃ U : OpenSubgroup GK, ∀ g ∈ U, lchar hM hG hN hNo hNG hE hGK g = 1 := by
  refine ⟨⟨(Kf hM hG hN hNo hNG hE hGK).toSubgroup.subgroupOf GK,
    (Kf hM hG hN hNo hNG hE hGK).isOpen.preimage continuous_subtype_val⟩, fun g hg => ?_⟩
  exact (lchar_eq_one hM hG hN hNo hNG hE hGK).2 hg.2

theorem lchar_tendsto (s : ℕ → AbsGaloisRat) (g : GK) (hs : ∀ n, s n ∈ G) (hg : g.1 = ArtinSoluble.ofSeq p s) :
    Tendsto (fun n => c n (s n)) ArtinSoluble.NatHyperfilter (𝓝 ((lchar hM hG hN hNo hNG hE hGK g : (Ql p)ˣ) : Ql p)) := by
  have := disc (p := p) hM
  have : NeZero M := ⟨hM.ne'⟩
  have ht := (continuous_of_discreteTopology (f := fun z : rootsOfUnity M (Ql p) => ((z : (Ql p)ˣ) : Ql p))).tendsto _
    |>.comp (ArtinSoluble.tendsto_ultralimit fun m => fr (G := G) (N := N) (b := b) (c := c) hM m (s m))
  have e : ((lchar hM hG hN hNo hNG hE hGK g : (Ql p)ˣ) : Ql p) =
      (((ArtinSoluble.ulim (fun m => fr (G := G) (N := N) (b := b) (c := c) hM m (s m)) : rootsOfUnity M (Ql p)) : (Ql p)ˣ) : Ql p) := by
    show (((AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM g.1 : rootsOfUnity M (Ql p)) : (Ql p)ˣ) : Ql p) = _
    rw [hg, (continuous_Lf_spec hM hG hN hNo hNG hE).2]
  rw [e]
  refine ht.congr' (hE.mono fun m hm => ?_)
  exact fr_val hM hm (hs m)

end ArtinGaloisProofs.F8c_lim
