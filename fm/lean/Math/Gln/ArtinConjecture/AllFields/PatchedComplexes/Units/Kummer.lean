import Gln.ArtinConjecture.AllFields.PatchedComplexes.Units.PowerResidueSymbol
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stage
import Gln.ArtinConjecture.AllFields.BaseChange.Units.FullLevel
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat.UnitBasis
open ArtinSoluble Function Filter BaseChange₃.UnitsAndCharacters
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev}

theorem exists_ratio {V X : Type} [Group V] [Group X] (A B : V → X → ZMod p) (a₁ : ∀ x, (A · x) ∈ Ch V (ZMod p))
    (a₂ : ∀ u, A u ∈ Ch X (ZMod p)) (b₁ : ∀ x, (B · x) ∈ Ch V (ZMod p)) (b₂ : ∀ u, B u ∈ Ch X (ZMod p))
    (h : ∀ u x, B u x = 0 → A u x = 0) (h' : ∀ u, (∀ x, A u x = 0) → ∀ x, B u x = 0) : ∃ c ≠ 0, ∀ u x, A u x = c * B u x := by
  have key : ∀ {G : Type} [Group G] {a b}, a ∈ Ch G (ZMod p) → b ∈ Ch G (ZMod p) → (∀ x, b x = 0 → a x = 0) → ∀ x y, a x * b y = a y * b x := by
    intro G _ a b ha hb h x y
    have := h (x ^ (b y).val / y ^ (b x).val)
    simp only [additiveCharacter_div ha, additiveCharacter_div hb, additiveCharacter_pow ha, additiveCharacter_pow hb, ZMod.natCast_zmod_val] at this
    linear_combination this (by ring)
  by_cases! z : ∀ u x, B u x = 0
  · exact ⟨1, one_ne_zero, fun u x => by rw [h u x (z u x), z, mul_zero]⟩
  obtain ⟨u₀, x₀, ne⟩ := z
  obtain ⟨c, hc⟩ := ne.isUnit.dvd (a := A u₀ x₀)
  have k₁ : ∀ x, A u₀ x = c * B u₀ x := fun x => mul_right_cancel₀ ne (by rw [key (a₂ u₀) (b₂ u₀) (h u₀), hc]; ring)
  have k₂ : ∀ u x, B u₀ x ≠ 0 → A u x = c * B u x := fun u x n =>
    mul_right_cancel₀ n ((key (a₁ x) (b₁ x) (h · x) u u₀).trans (by rw [k₁]; ring))
  refine ⟨c, fun e => ne (h' u₀ (fun x => by rw [k₁, e, zero_mul]) x₀), fun u x => (ne_or_eq (B u₀ x) 0).elim (k₂ u x) fun e => ?_⟩
  have := k₂ u (x * x₀) (by rwa [b₂, e, zero_add])
  rw [a₂, b₂] at this
  linear_combination this - k₂ u x₀ ne

theorem kum_mapH_eq_kum (s : Surjective S.art) (t : Surjective T.art) (h : S ≤ T) {b} (hb : b ∈ T.U) (ha : T.mapH S le_rfl b ∈ S.U)
    (i : ∀ v : T.primes, v.1.place ∉ S → T.proj v b ∈ inert v.1) : S.kummerClass (T.mapH S le_rfl b) = T.kummerClass b := by
  have x := rel_kummer_of_mem_U chosenPlaceAbove₃ t hb
  refine Rel.kum_eq_of_rel (r := chosenPlaceAbove₃) s ⟨BaseChange₃.UnitsAndCharacters.lower x.1 fun w m n => ?_, fun v => ?_⟩ ha
  · rw [← Fld.Lev.prime_mem_primes] at m n
    generalize F.prime w = v at m n ⊢
    rw [S.mem_primes] at n
    refine ⟨v.place, (F.prime_place v).symm, unr_of_orth (fun e => n (S.isLevel.pPlaces_subset e))
      (open DiscreteCohomology Dual in Z1_anti le_top (mu_p (F := F) ▸ x.1.1)) fun u hu z => ?_⟩
    obtain ⟨χ, c, k⟩ := (chosenPlaceAbove₃ v).exists_additiveCharacter_comp_lc hu
    obtain ⟨g, hg, l⟩ := mem_inert.1 (i ⟨v, m⟩ n)
    exact (localPairing_congr k _).trans (neg_eq_zero.1 (((x.2 ⟨v, m⟩).2 χ c).symm.trans
      ((congrArg χ l.symm).trans ((k g (Place.I_le_D _ hg)).symm.trans (z g hg)))))
  · have m := T.mem_primes.2 (h (S.mem_primes.1 v.2))
    rw [proj_mapH v m]; exact x.2 ⟨v, m⟩

variable (S) in
def units : Subgroup (∀ m, (F.StageField m)ˣ) := ⨅ m, (ArtinAllFields.Cx.GlobalReciprocity.SU (S.st m)).comap (princ.comp (Pi.evalMonoidHom (fun m => (F.StageField m)ˣ) m))

theorem mem_units {u : ∀ m, (F.StageField m)ˣ} : u ∈ units S ↔ ∀ m, IsSUnit (S.st m) (princ (u m)) := Subgroup.mem_iInf

variable (S) in
def unitReciprocityHom : (∀ m, (F.StageField m)ˣ) →* S.H := S.localArtinSymbol.comp (.mk' (fun u m => princ (u m)) fun _ _ => funext fun _ => map_mul ..)

theorem unitReciprocityHom_apply (u) : unitReciprocityHom S u = S.localArtinSymbol fun m => princ (u m) := rfl

variable {u : ∀ m, (F.StageField m)ˣ}

theorem unitReciprocityHom_mem (h : u ∈ units S) : unitReciprocityHom S u ∈ S.U :=
  (S.isRecCl.unram _ (.of_forall (mem_units.1 h))).symm.trans (S.isRecCl.princ u)

theorem local_pow (s : Surjective S.art) (hu : u ∈ units S) {w} (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) (h0 : S.kummerClass (unitReciprocityHom S u) φ = 0) :
    ∀ᶠ m in NatHyperfilter, ∃ z, z ^ p = ArtinAllFields.Cx.Lc.evU ((F.prime w).st m) (princ (u m)) := by
  obtain ⟨T, le, wT⟩ : ∃ T, S ≤ T ∧ F.prime w ∈ T.primes := ⟨_, S.le_add w, (Fld.Lev.prime_mem_primes _).2 (S.mem_add_self w)⟩
  have t : Surjective T.art := art_surjective_iff_homs_eq_zero.2 fun η m z => art_surjective_iff_homs_eq_zero.1 s η
    (homs_iff_mu.2 (BaseChange₃.UnitsAndCharacters.lower (homs_iff_mu.1 m) fun w h _ => ⟨w, rfl, fun g hg => z w h g (w.I_le_D hg)⟩)) fun w h => z w (le h)
  have hb : unitReciprocityHom T u ∈ T.U := unitReciprocityHom_mem (mem_units.2 fun m v hv => mem_units.1 hu m v fun h => hv (S.st_mono T le m h))
  have e : T.mapH S le_rfl (unitReciprocityHom T u) = unitReciprocityHom S u := S.ext_proj fun v => by
    rw [unitReciprocityHom_apply, T.map_localArtinSymbol_eq_part, S.localArtinSymbol_part, S.proj_part, if_pos, unitReciprocityHom_apply]
    exact Eventually.of_forall fun m => S.st_mono T le m (.inl ⟨v, v.2, rfl⟩)
  have k := kum_mapH_eq_kum s t le hb (e ▸ unitReciprocityHom_mem hu) fun v hv => by
    obtain ⟨g, hg, l⟩ := (T.image_inertia v.1.place).ge ⟨fun m => part (S.st m)ᶜ (princ (u m)), fun m v _ => by
      rw [ArtinAllFields.Cx.Lc.valuation_part]; split_ifs with h; exacts [mem_units.1 hu m v h, rfl], rfl⟩
    replace l := congrArg (T.proj v) (((chosenPlaceAbove₃ v.1).loc_eq T ⟨g, hg.2⟩).symm.trans l)
    simp only [T.proj_incl, T.localArtinSymbol_part, T.proj_part, F.prime_place] at l
    rw [if_pos (by simp), if_pos (by exact (S.mem_st v.1).mono fun m h => mt (h.trans S.mem_primes).1 hv)] at l
    exact mem_inert.2 ⟨_, hg.1, l⟩
  rw [e] at k
  have m := (isKummer_kummerClass s (unitReciprocityHom_mem hu)).1
  obtain ⟨y, hy, uy, y1⟩ := exists_unr p hφ
  have van : BaseChange₃.Van (S.kummerClass (unitReciprocityHom S u)) w := fun g hg => by
    rw [unr_ext hφ (open DiscreteCohomology Dual in Z1_anti le_top (homs_iff.1 m).1) hy ((S.mem_homs_zmod.1 m).2.2 w hw) uy y1 g hg, h0, zero_smul]; rfl
  obtain ⟨x, hx⟩ := (van_kummerClass_iff_exists_pow_eq t hb ⟨_, wT⟩).1 (k ▸ van_of_prime m.1 (F.prime_place _).symm van)
  have := (T.exists_pow_eq_localArtinSymbol_iff 1 fun m => part {(F.prime w).st m} (princ (u m))).1 ⟨T.incl _ x, by
    rw [pow_one, ← map_pow, hx, ← part_single, T.localArtinSymbol_part, unitReciprocityHom_apply]
    exact congrArg (T.part · _) (Set.ext fun v => Subtype.ext_iff.trans (StageFunctoriality.st_eq _ _))⟩
  refine this.mono fun m ⟨y, hy⟩ => ⟨ArtinAllFields.Cx.Lc.evU _ y, ?_⟩
  rw [pow_one] at hy
  rw [← map_pow, hy, ArtinAllFields.Cx.Lc.evalUnits_part, if_pos (.inl ⟨_, wT, rfl⟩), ArtinAllFields.Cx.Lc.evalUnits_part, if_pos (Set.mem_singleton _)]

theorem chr_congr {χ : ∀ m, (ArtinAllFields.Cx.Af (F.StageField m))ˣ →* Multiplicative (ZMod p)} (h : ∀ m, IsClassFn (S.st m) (χ m)) {x y : F.IdeleSequence}
    (e : S.recCl x = S.recCl y) : ∀ᶠ m in NatHyperfilter, χ m (x m) = χ m (y m) := by
  refine ((S.recCl_pow 1 (x / y)).1 ⟨1, by rw [map_div, e, div_self', one_pow]⟩).mono fun m ⟨z, u, a, hu, e⟩ => ?_
  rw [← div_eq_one, ← map_div, ← Pi.div_apply, e, (h m).unram _ _ hu, (h m).princ, map_pow]
  exact Multiplicative.toAdd.injective (by simp)

theorem exists_zeta (s : Surjective S.art) : ∃ ζ : ∀ m, F.StageField m, (∀ m, IsPrimitiveRoot (ζ m) p) ∧ ∀ u ∈ units S,
    ∃ ψ : S.LevelClassGroup →* Multiplicative (ZMod p), IsLocallyConstant ψ ∧ (∀ g, S.kummerClass (unitReciprocityHom S u) g = (ψ (S.toCl g)).toAdd) ∧
      ∀ᶠ m in NatHyperfilter, ∀ v ∉ S.st m,
        v.valuation (F.StageField m) ((u m).1 ^ ((Ideal.absNorm v.asIdeal - 1) / p) - ζ m ^ (S.chrCl ψ m (unif v)).toAdd.val) < 1 := by
  choose ζ hζ Ψ H using exists_isKum F
  choose ψ hψ using fun u : units S => S.mem_homs_iff.1 (isKummer_kummerClass s (unitReciprocityHom_mem u.2)).1
  have out : ∀ u g, (ψ u g).toAdd = S.kummerClass (unitReciprocityHom S u) (S.out g) := fun u g => by rw [hψ, S.toCl_out]
  have : ∀ (u : units S) (x : F.IdeleSequence), ∃ a, ∀ᶠ m in NatHyperfilter, (Ψ m (u.1 m) (x m)).toAdd = a :=
    fun u x => Ultrafilter.eventually_exists_iff.1 (.of_forall fun _ => ⟨_, rfl⟩)
  choose A hA using this
  obtain ⟨c, c0, hc⟩ : ∃ c ≠ 0, ∀ u x, A u x = c * (ψ u (S.recCl x)).toAdd := by
    refine exists_ratio _ _ (fun x u v => ?_) (fun u x y => ?_) (fun x u v => ?_) (fun u => toAdd_hom_mem_Ch ((ψ u).comp S.recCl))
      (fun u x h => ?_) fun u h x => ?_
    · obtain ⟨m, a, b, c⟩ := ((hA (u * v) x).and ((hA u x).and (hA v x))).exists
      dsimp only; rw [← a, ← b, ← c, ← toAdd_mul, ← (H m).mul]; rfl
    · obtain ⟨m, a, b, c⟩ := ((hA u (x * y)).and ((hA u x).and (hA u y))).exists
      rw [← a, ← b, ← c, ← toAdd_mul, ← map_mul]; rfl
    · simp only [out, Subgroup.coe_mul, map_mul, kummerClass_mul s (unitReciprocityHom_mem u.2) (unitReciprocityHom_mem v.2), Pi.add_apply]
    · obtain ⟨q, o, -, -, n, e, -⟩ := chebotarev S.isLevel.1 (S.out (S.recCl x)).2 Set.countable_empty
      have hw : q.w ∉ S := by simpa using n 1
      let φ : F.G := ⟨_, o.isFrob.mem⟩
      have e : S.recCl x = S.toCl φ := by
        have := (cl_coe ((S.out (S.recCl x))⁻¹ * φ)).symm.trans (cl_eq_one_of_mem_ramKer e)
        rw [map_mul, map_inv, inv_mul_eq_one] at this
        exact (S.toCl_out _).symm.trans this
      rw [e, ← hψ] at h
      obtain ⟨m, a, ⟨z, b⟩, c⟩ := ((hA u x).and ((local_pow s u.2 hw (φ := φ) o.isFrob h).and
        (chr_congr (fun m => (H m).cls _ (S.isLev_st m).wild _ (mem_units.1 u.2 m)) (e.trans (S.isRecCl.frob _ hw φ o.isFrob).symm)))).exists
      rw [← a, c, (H m).loc _ _ z b]; rfl
    · have : ∀ᶠ m in NatHyperfilter, ∀ x, (Ψ m (u.1 m) x).toAdd = 0 := Fld.eventually_forall fun x => h x ▸ hA u x
      obtain ⟨y, hy⟩ := (S.exists_pow_eq_localArtinSymbol_iff 1 fun m => princ (u.1 m)).2 (this.mono fun m h => by
        obtain ⟨a, e⟩ := (H m).ker _ h
        exact ⟨part (S.st m) (princ a), by rw [← e, map_pow, map_pow, pow_one]⟩)
      rw [pow_one] at hy
      have m := (isKummer_kummerClass s (unitReciprocityHom_mem u.2)).1
      rw [out, art_surjective_iff_homs_eq_zero.1 s _ m fun w hw => van_of_prime m.1 (F.prime_place _)
        ((van_kummerClass_iff_exists_pow_eq s (unitReciprocityHom_mem u.2) ⟨_, S.prime_mem_primes.2 hw⟩).2 ⟨S.proj _ y, by rw [← map_pow, hy, unitReciprocityHom_apply]⟩)]
      rfl
  refine ⟨fun m => ζ m ^ c.val, fun m => (hζ m).pow_of_coprime _ (ZMod.val_coe_unit_coprime (.mk0 c c0)), fun u hu => ?_⟩
  have lc : IsLocallyConstant (ψ ⟨u, hu⟩) := (IsLocallyConstant.iff_continuous _).2 (IsFiniteZpModule.continuous _)
  have : ∀ᶠ m in NatHyperfilter, ∀ x, (Ψ m (u m) x).toAdd = c * (S.chrCl (ψ ⟨u, hu⟩) m x).toAdd := Fld.eventually_forall fun x => by
    filter_upwards [hA ⟨u, hu⟩ x, (S.isChrCl lc).lim x] with m a b
    rw [a, b, hc]
  refine ⟨_, lc, hψ ⟨u, hu⟩, this.mono fun m h v hv => ?_⟩
  rw [← pow_mul, pow_eq_pow_mod _ (hζ m).pow_eq_one, ← ZMod.val_mul, ← h]
  exact (H m).res _ (S.isLev_st m).wild _ (mem_units.1 hu m) v hv

end ArtinAllFields.Pat.UnitBasis
