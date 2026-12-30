import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.LargeLevels
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Chart
noncomputable section
namespace ArtinAllFields.AllTwists
open ArtinSoluble Iwasawa Fld.Lev BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {w : Place p}

variable (S w) in
def Inf : Prop := ∃ g : F.G, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (S.toCl g)

theorem Inf.mono (h : Inf S w) (le : S ≤ T) : Inf T w :=
  h.imp fun g h => ⟨h.1, fun k => h.2 (Sd.lower_toCl le g ▸ (lower le).toMonoidHom.isOfFinOrder k)⟩

theorem Inf.of_place (h : Inf S (F.prime w).place) : Inf S w := by
  obtain ⟨a, ha, e⟩ := F.prime_eq_iff.1 (F.prime_place (F.prime w)).symm
  obtain ⟨g, m, h⟩ := h
  exact e ▸ ⟨⟨a, ha⟩ * g * (⟨a, ha⟩)⁻¹, Place.conj_mem_D_smul.2 m, by rwa [map_mul, map_mul, map_inv, mul_inv_cancel_comm]⟩

theorem Inf.frob (h : Inf S w) (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) : ¬ IsOfFinOrder (S.toCl φ) := fun k => by
  obtain ⟨g, m, h⟩ := h
  have := hφ.D_le (H := ((CommGroup.torsion S.LevelClassGroup).comap S.toCl.toMonoidHom).map F.G.subtype)
    (F.K.isClosed.isClosedMap_subtype_val _ (IsFiniteZpModule.isClosed_torsion.preimage S.toCl.continuous))
    (fun a k => ⟨⟨a, k.2⟩, (congrArg IsOfFinOrder (toCl_inertia (K := F.G) (S := S.set) hw (show ((⟨a, k.2⟩ : F.G) : 𝔾 p) ∈ w.I from k.1))).mpr .one, rfl⟩) ⟨φ, k, rfl⟩ ⟨m, g.2⟩
  exact h (Subgroup.mem_comap.1 ((Subgroup.mem_map_iff_mem F.G.subtype_injective).1 this))

theorem exists_larger_level_infiniteOrder_place (S : F.Lev) (v : F.Prime) : HoldsAtLargerLevel S fun U _ => Inf U v.place := by
  intro 𝒬 h𝒬
  obtain ⟨W, le, new, -, h1⟩ := ZetaIdealMembership.exists_level_homs_eq_smul_of_van (S.add v.place) _ (Filter.inter_mem h𝒬 fresh_deep)
  have ps := W.isLevel.1.diff (S.add v.place).isLevel.1.1
  let U : F.Lev := ⟨_, S.isLevel.union ps⟩
  refine ⟨U, fun _ => .inl, fun w a b => (new w (a.resolve_left b).1 (a.resolve_left b).2).1, ?_⟩
  obtain ⟨f, f0, f1⟩ := v.place.exists_unramChar F.K
  let f' : v.H →* Multiplicative ℤ_[p] := QuotientGroup.lift (clKer v.D .univ) f.toMonoidHom fun _ hg =>
    IsFiniteZpModule.eq_one fun U => clKer_le_comap_open f U (IsFiniteZpModule.exists_pow_mem U) (fun _ h => (h trivial).elim) hg
  have m : v ∈ W.primes := W.mem_primes.2 (le (S.mem_add_self _))
  obtain ⟨η, hη, e⟩ := exists_hom ps.1 (fun w h => ⟨h.1, (new w h.1 h.2).2.1⟩) h1 (f'.comp (W.proj ⟨v, m⟩).toMonoidHom)
  replace e (g : F.G) (hg : ↑g ∈ v.place.D) : η g = (f ⟨g, hg, g.2⟩).toAdd := by
    rw [e _ (le (S.mem_add_self _)) (fun h => h.2 (S.mem_add_self _)) g hg, W.loc_place]
    refine (congrArg f' (W.proj_incl ⟨v, m⟩ _)).trans ?_
    rw [cl, dif_pos (show ↑g ∈ v.D from ⟨hg, g.2⟩)]; rfl
  obtain ⟨add, cont, unr⟩ := W.mem_homs_padic.1 hη
  obtain ⟨χ, hχ⟩ := U.mem_homs_iff.1 (U.mem_homs_padic.2 ⟨add, cont, fun w hw g hg => by
    by_cases b : w ∈ W
    swap; exact unr w b g hg
    obtain ⟨a, ha, rfl⟩ : w ∈ v.place.prime F.G := by_contra fun n => hw (.inr ⟨b, fun h => h.elim (fun h => hw (.inl h)) n⟩)
    obtain ⟨g, rfl⟩ := (MulAut.conj (⟨a, ha⟩ : F.G)).surjective g
    replace hg : ↑g ∈ v.place.I := Place.conj_mem_I_smul.1 hg
    rw [MulAut.conj_apply, add, add_comm, ← add, inv_mul_cancel_left, e g (Place.I_le_D _ hg), f0 _ hg]; rfl⟩)
  obtain ⟨φ, hφ⟩ := v.place.exists_isFrob F.K
  refine ⟨⟨φ, hφ.1⟩, hφ.mem_D, fun h => ?_⟩
  have := hχ ⟨φ, hφ.1⟩
  rw [(χ.isOfFinOrder h).eq_one', e _ hφ.mem_D, f1 _ hφ] at this
  exact one_ne_zero (α := ℤ_[p]) this

theorem exists_level_large_forall_inf (hS : S.Full) (T : F.Lev) : HoldsAtLargerLevel S fun U _ => U.Large ∧ ∀ w ∈ T, Inf U w := by
  have (s : Finset F.Prime) : HoldsAtLargerLevel S fun U _ => ∀ v ∈ s, Inf U v.place := by
    induction s using Finset.induction with
    | empty => exact .of_self (by simp)
    | insert v s _ ih =>
      exact ih.bind Filter.univ_mem fun U _ _ h => (exists_larger_level_infiniteOrder_place U v).mono Filter.univ_mem fun _ le _ k =>
        (Finset.forall_mem_insert ..).2 ⟨k, fun v m => (h v m).mono le⟩
  exact (this T.primes).bind Filter.univ_mem fun U _ _ h => (exists_level_large U hS.witness hS.witnessBar).mono Filter.univ_mem fun _ le _ k =>
    ⟨k, fun w m => (h _ (T.prime_mem_primes.2 m)).of_place.mono le⟩

theorem fresh_inf {O : Type} [CommRing O] [IsCoef p O] {n : ℕ} {𝔰 : Ideal (S.𝔸 O (n + 2))} (hS : S.Full) (h : S.IsSeedPt 𝔰) :
    ∀ᶠ w in fresh F, w.IsDeep F.G ∧ Inf S w := by
  filter_upwards [fresh_deep, (ratios_free hS h Fin.zero_ne_one).1.fresh] with w d c
  refine ⟨d.1, by_contra fun k => c fun g m => ?_⟩
  rw [Sd.mem_ratios, map_sub, map_sub, map_one, map_one, mapCoeff_of, push_of]
  exact Sheet.tors_le h (Ideal.subset_span ⟨_, (S.glob (N := n + 2) 0 / S.glob 1).toMonoidHom.isOfFinOrder (by_contra fun n => k ⟨g, m, n⟩), rfl⟩)

end ArtinAllFields.AllTwists
