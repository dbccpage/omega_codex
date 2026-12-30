import Gln.ArtinConjecture.AllFields.CharacterSpaces.Lowering
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TowerStepSmoothness
open ArtinSoluble CA Iwasawa IsLocalRing Function ArtinAllFields ArtinAllFields.Common Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N : ℕ} {O A R : Type} [CommRing O] [IsCoef p O]
  [CommRing A] [CommRing R] [IsCNL A] [IsCNL R]

theorem smooth_step {x : Pt O (S.Tor (N + 1)) R} {y : Pt O (S.Tor N) A} {g : A →+* R} [IsLocalHom g] [IsAlgClosed (ResidueField R)]
    (hU : S.HasSplitArtinAndInjectiveUnits) (hp : (p : R) ∈ maximalIdeal R) (hx : PEtale p x) (hy : PEtale p y) (eq : x.pull (S.trunc N) = y.map g)
    (surj : Surjective ((residue R).comp g)) (le : (S.GlobalCharacterIdeal O (Fin.last N)).map x ⊔ (tors O _).map x ≤ maximalIdeal R) :
    ∃ V, Smooth g V ∧ V ⊔ ((tors O _).map y).map g = (S.GlobalCharacterIdeal O (Fin.last N)).map x ⊔ (tors O _).map x := by
  have := Sheet.IsCoord.charP_residue hp
  have hpA : (p : A) ∈ maximalIdeal A := by
    by_contra h
    have := (IsLocalRing.notMem_maximalIdeal.1 h).map g
    rw [map_natCast] at this
    exact hp this
  have : PComplete p A := .of_mem _ hpA
  have hchr : ∀ a, g (y.chr a) = x.chr (S.trunc N a) := fun a => by rw [← Pt.chr_pull, eq]; rfl
  have fib : (S.GlobalCharacterIdeal O (Fin.last N)).map x ⊔ (tors O _).map x ⊔ (maximalIdeal A).map g ≤ maximalIdeal R :=
    sup_le le (((local_hom_TFAE g).out 1 3).1 ‹IsLocalHom g›)
  let r : S.Tor (N + 1) →* S.Tor N := .pi fun i => Pi.evalMonoidHom _ i.castSucc
  let l : S.Tor (N + 1) →* S.LevelClassGroup := S.art.toMonoidHom.comp (Pi.evalMonoidHom _ (Fin.last N))
  let c := (QuotientGroup.mk' (CommGroup.torsion S.LevelClassGroup)).comp l
  obtain ⟨s, hs⟩ : ∃ s : S.LevelClassGroup ⧸ CommGroup.torsion S.LevelClassGroup →* S.LevelClassGroup, ∀ a, QuotientGroup.mk (s a) = a := by
    obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) S.LevelClassGroup
    refine ⟨QuotientGroup.lift _ (.mk' (fun a => a / (e a).1) fun a b => by simp [div_mul_div_comm]) fun a ha => ?_, ?_⟩
    · have : e a = (⟨a, ha⟩, 1) := (e.symm_apply_eq.1 (he ⟨a, ha⟩)).symm
      simp [this]
    · exact QuotientGroup.mk_surjective.forall.2 fun a => by simp
  have re : ∀ a, r (S.emb (Fin.last N) a) = 1 := fun a => funext fun i => by simp [r, emb_eq]
  have le' : ∀ a, l (S.emb (Fin.last N) a) = S.art a := fun a => by simp [l, emb_eq]
  have hc : ∀ a, c a = 1 ↔ IsOfFinOrder (l a) := fun a => QuotientGroup.eq_one_iff _
  have mul : ∀ {I J : Ideal R} {a b}, (x.chr a : R) - 1 ∈ I → (x.chr b : R) - 1 ∈ J → (x.chr (a * b) : R) - 1 ∈ I ⊔ J := fun {I J a b} ha hb =>
    Submodule.mem_sup.2 ⟨_, ha, _, J.mul_mem_left (x.chr a) hb, by simp; ring⟩
  have K : ∀ a, r a = 1 → c a = 1 → (x.chr a : R) - 1 ∈ (S.GlobalCharacterIdeal O (Fin.last N)).map x ⊔ (tors O _).map x := fun a h1 h2 => by
    have : S.emb (Fin.last N) (a (Fin.last N) / S.sec (l a)) * S.emb (Fin.last N) (S.sec (l a)) = a := by
      rw [← map_mul, div_mul_cancel]
      conv_rhs => rw [← trunc_mul_emb a, show (fun i : Fin N => a i.castSucc) = 1 from h1, map_one, one_mul]
    rw [← this]
    rw [GlobalCharacterIdeal, tors, x.map_augIdeal, x.map_augIdeal]
    exact mul (Ideal.subset_span ⟨_, ⟨_, S.mem_U.2 (by simp [hU.artin_section, l]), rfl⟩, rfl⟩)
      (Ideal.subset_span ⟨_, (S.glob (Fin.last N)).toMonoidHom.isOfFinOrder ((hc a).1 h2), rfl⟩)
  obtain ⟨π, su, e, k⟩ := exists_split (p := p) (isPatch hx) (isPatch hy) r c (S.trunc N).toMonoidHom
    ((S.glob (Fin.last N)).toMonoidHom.comp s) (fun a => funext fun i => by simp [r, trunc_eq]) (fun a => by simp [c, l, trunc_eq])
    (fun a => re _) (fun a => (congrArg QuotientGroup.mk ((le' _).trans (hU.artin_section _))).trans (hs a)) g hchr (residue R) surj
    fun a h1 h2 => Ideal.Quotient.eq.2 (fib (Ideal.mem_sup_left (K a h1 h2)))
  have k' : ∀ a, IsOfFinOrder (S.art a) → (x.chr (S.emb (Fin.last N) a) : R) - 1 ∈ RingHom.ker π := fun a ha =>
    k.ge (Ideal.subset_span ⟨_, ⟨re a, by rwa [hc, le']⟩, rfl⟩)
  rw [Ideal.map_map, ← Pt.map, ← eq]
  refine ⟨_, .of_iwasawa (p := p) su e, le_antisymm (sup_le ?_ (le_sup_of_le_right ?_)) (sup_le (le_sup_of_le_left ?_) ?_)⟩
  · rw [k, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact K a ha.1 ha.2
  all_goals simp only [tors, GlobalCharacterIdeal, Pt.map_augIdeal, Ideal.span_le, Pt.chr_pull]
  · rintro _ ⟨a, ha, rfl⟩
    exact Ideal.subset_span ⟨_, (S.trunc N).toMonoidHom.isOfFinOrder ha, rfl⟩
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact k' a (by simp [S.mem_U.1 ha])
  · rintro _ ⟨a, ha, rfl⟩
    rw [← trunc_mul_emb a, mul_comm]
    exact mul (k' _ (l.isOfFinOrder ha)) (Ideal.subset_span ⟨_, r.isOfFinOrder ha, rfl⟩)

end ArtinAllFieldsProofs.TowerStepSmoothness
