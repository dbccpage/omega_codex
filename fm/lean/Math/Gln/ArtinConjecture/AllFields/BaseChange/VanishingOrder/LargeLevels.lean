import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.Defs
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.AugmentationIdeals
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev}

namespace ZetaIdealMembership

theorem eq_smul_σ {η : F.G → ZMod p} (hη : η ∈ S.homs (ZMod p)) (h : ∀ g, F.ε g = 1 → η g = 0) :
    ∃ c : ZMod p, η = c • F.σ := by
  obtain ⟨c, hc, onto, red, ker, -⟩ := F.exists_cyc
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hη
  obtain ⟨χ, hχ⟩ := S.mem_homs_iff.1 (hc S)
  obtain ⟨a, ha⟩ := onto 1
  refine ⟨η a, funext fun g => ?_⟩
  obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (F.σ g)
  obtain ⟨z, e⟩ := Lev.Sd.p_dvd (a := c g - (n : ℤ_[p])) (by simp [red, hn])
  obtain ⟨b, rfl⟩ := onto z
  have := h (g / a ^ n / b ^ p) ((ker _).1 (by
    rw [hχ]; simp only [map_div, map_pow, toAdd_div, toAdd_pow]; simp [← hχ, ha, e]))
  rw [hf] at this
  simp only [map_div, map_pow, toAdd_div, toAdd_pow] at this
  simpa [← hf, hn, sub_eq_zero, mul_comm] using this

theorem exists_level_homs_eq_smul_of_van (S : F.Lev) : HoldsAtLargerLevel S fun T _ => (∃ w ∈ T, w ∉ pPlaces p) ∧
    ∀ η ∈ T.homs (ZMod p), (∀ w ∈ T.set \ S.set, Van η w) → ∃ c : ZMod p, η = c • F.σ := by
  classical
  intro 𝒬 h𝒬
  have key (V : Finset (S.homs (ZMod p))) : ∃ T : F.Lev, S ≤ T ∧ (∀ w ∈ T, w ∉ S → w ∈ 𝒬) ∧ (∃ w ∈ T, w ∉ pPlaces p) ∧
      ∀ η ∈ V, (∀ w ∈ T.set \ S.set, Van η.1 w) → ∀ g, F.ε g = 1 → η.1 g = 0 := by
    induction V using Finset.induction with
    | empty =>
      obtain ⟨q, new, sub, -⟩ := exists_fresh S h𝒬 isOpen_univ ⟨1, trivial, map_one _⟩
      exact ⟨S.add q.w, S.le_add _, fun w h k => sub (h.resolve_left k),
        ⟨_, S.mem_add_self _, new.deep.deep.1.not_mem_pPlaces⟩, by simp⟩
    | insert η V _ ih =>
      obtain ⟨T, le, hT, tame, hV⟩ := ih
      simp only [Finset.forall_mem_insert]
      by_cases! z : ∀ g, F.ε g = 1 → η.1 g = 0
      · exact ⟨T, le, hT, tame, fun _ => z, hV⟩
      obtain ⟨q, new, sub, g, hg, e⟩ := exists_fresh S h𝒬 ((isOpen_discrete {0}ᶜ).preimage (S.mem_homs_zmod.1 η.2).2.1)
        (z.imp fun _ => And.symm)
      exact ⟨T.add q.w, le.trans (T.le_add _), fun w h k => h.elim (hT w · k) (sub ·), tame.imp fun _ h => ⟨.inl h.1, h.2⟩,
        fun h => (hg (h q.w ⟨T.mem_add_self _, new.notMem⟩ g (e ▸ new.deep.isFrob.mem_D))).elim,
        fun η hη h => hV η hη fun w k => h w ⟨.inl k.1, k.2⟩⟩
  have := Fintype.ofFinite (S.homs (ZMod p))
  obtain ⟨T, le, hT, tame, hV⟩ := key .univ
  refine ⟨T, le, hT, tame, fun η hη h => eq_smul_σ hη (hV ⟨η, ?_⟩ (Finset.mem_univ _) h)⟩
  obtain ⟨a, b, c⟩ := T.mem_homs_zmod.1 hη
  exact S.mem_homs_zmod.2 ⟨a, b, fun w hw g hg => if k : w ∈ T then h w ⟨k, hw⟩ g (w.I_le_D hg) else c w k g hg⟩

theorem exists_loc {v : F.Prime} (h : v.H) : ∃ g : F.G, ↑g ∈ v.place.D ∧ ∀ S : F.Lev, S.incl v h = S.loc v.place g := by
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ h
  exact ⟨⟨g, g.2.2⟩, g.2.1, fun S => by rw [S.loc_place, ← cl_coe]⟩

theorem zeta_mem (le : S.DeepLE T) (tame : ∃ w ∈ T, w ∉ pPlaces p)
    (h1 : ∀ η ∈ T.homs (ZMod p), (∀ w ∈ T.set \ S.set, Van η w) → ∃ c : ZMod p, η = c • F.σ) :
    T.zeta ∈ gen p T.LevelClassGroup ⊔ ∏ v ∈ S.primes, augIdeal ℤ_[p] (Set.range fun h => T.art (T.incl v h)) := by
  have ext (f : T.H →* Multiplicative ℤ_[p]) : ∃ χ : T.LevelClassGroup →* Multiplicative ℤ_[p],
      ∀ u ∈ S.primes, ∀ h, χ (T.art (T.incl u h)) = f (T.incl u h) := by
    obtain ⟨η, hη, e⟩ := exists_hom (V := T.set \ S.set)
      (fun g hg w hw => ⟨(T.smul_mem_iff hg).2 hw.1, mt (S.smul_mem_iff hg).1 hw.2⟩)
      (fun w hw => ⟨hw.1, le.deep w hw.1 hw.2⟩) h1 f
    obtain ⟨χ, hχ⟩ := T.mem_homs_iff.1 hη
    refine ⟨χ, fun u hu h => ?_⟩
    have hu := S.mem_primes.1 hu
    obtain ⟨g, hg, k⟩ := exists_loc h
    rw [k, T.artin_loc (le.le hu) g hg]
    exact (hχ g).symm.trans (e _ (le.le hu) (fun k => k.2 hu) g hg)
  refine mem_prod _ _ fun v hv => ?_
  have hT := le.le (S.mem_primes.1 hv)
  obtain ⟨v, rfl⟩ : ∃ u : T.primes, u.1 = v := ⟨⟨v, T.mem_primes.2 hT⟩, rfl⟩
  obtain ⟨n, κ, s, hκ, hs⟩ := exists_isCoords (p := p) v.1.H
  obtain ⟨χ, hχ⟩ : ∃ χ : T.LevelClassGroup →* Multiplicative (Fin n → ℤ_[p]),
      ∀ u ∈ S.primes, ∀ h, χ (T.art (T.incl u h)) = hκ.hom (T.proj v (T.incl u h)) := by
    choose χ hχ using fun i => ext (.mk' (fun h => .ofAdd (κ (T.proj v h) i)) (by simp [hκ.mul]))
    exact ⟨.mk' (fun g => .ofAdd fun i => (χ i g).toAdd) fun a b => funext fun i => map_mul (χ i) a b,
      fun u hu h => funext fun i => hχ i u hu h⟩
  obtain ⟨e, he⟩ : ∃ e : T.LevelClassGroup →ₜ* T.LevelClassGroup, ∀ g, e g = g / T.art (T.incl v (s (χ g))) :=
    ⟨⟨.id _ / (T.art.comp (T.incl v)).toMonoidHom.comp (s.comp χ), IsFiniteZpModule.continuous _⟩, fun _ => rfl⟩
  refine ⟨e, fun g => ⟨s (χ g), by rw [he, div_div_cancel]⟩, ?_, ?_⟩
  · refine zeta_mem_of_collides (𝔭 := (gen p T.LevelClassGroup).comap (push ℤ_[p] e)) tame (by simpa using p_mem_gen) hT fun g hg => ?_
    rw [Ideal.mem_comap, map_sub, map_one, push_of, ← T.artin_loc hT g hg, T.loc_place, he, hχ _ hv, T.proj_incl,
      ← map_div, ← map_div]
    refine mem_gen ((T.art.comp (T.incl v)).toMonoidHom.isOfFinOrder (hκ.ker _ ?_))
    exact (hκ.hom.map_div _ _).trans (div_eq_one.2 (hs _).symm)
  · rintro u hu ne _ ⟨h, rfl⟩
    rw [he, hχ u hu, T.proj_incl_of_ne ne.symm]
    simp only [map_one, div_one]

end ZetaIdealMembership
open ZetaIdealMembership

theorem memAt_J {𝔭 : Ideal S.Λ} (h : IsPlain S 𝔭) : MemAt 𝔭 (Ideal.span {(p : S.Λ)} ⊔ tors ℤ_[p] S.LevelClassGroup ⊔ S.J ℤ_[p]) S.zeta := by
  obtain ⟨T, le, new, tame, h1⟩ := exists_level_homs_eq_smul_of_van S _ (h.fresh.and fresh_deep)
  obtain ⟨e, he, sp⟩ := exists_euler le
  refine ⟨e, (sp 𝔭 h.prime).2 fun w a b => (new w a b).1, ?_⟩
  rw [← he]
  refine push_mem (Lev.lower le) (zeta_mem ⟨le, fun w a b => (new w a b).2.1⟩ tame h1) ?_
  refine (map_prod (Ideal.mapHom (push ℤ_[p] (Lev.lower le))) _ _).le.trans (Finset.prod_le_prod' fun v hv => ?_)
  rw [Ideal.mapHom_apply, Lev.Sd.map_augIdeal, aug_le]
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  obtain ⟨g, hg, k⟩ := exists_loc a
  have hv := S.mem_primes.1 hv
  exact mem_aug ⟨a, by simp only [k, S.artin_loc hv g hg, T.artin_loc (le hv) g hg, Lev.Sd.lower_toCl]⟩

theorem large_mono (hS : S.Large) (le : S.DeepLE T) (h : ∀ w ∈ T, w ∉ S → ∃ η ∈ S.homs ℤ_[p], ¬ Van (bar η) w) : T.Large := by
  obtain ⟨n, κ, -, hκ, -⟩ := exists_isCoords (p := p) S.LevelClassGroup
  obtain ⟨Φ, hΦ⟩ := hκ.exists_series
  have key := S.induction_add (P := fun V => ∀ l : S ≤ V, ∃ m : ℕ, (Φ (down l V.zeta)).order ≤ m ∧ m < V.primes.card - 1) le.le ?_ ?_
  · obtain ⟨m, a, b⟩ := key le.le
    refine ⟨full_mono hS.toFull le, fun k => b.not_ge (Nat.cast_le.1 (((hΦ.order _ _).1 ?_).trans a))⟩
    refine push_mem (Lev.lower le.le) k ?_
    rw [Ideal.map_pow, Lev.Sd.map_augIdeal]
    exact Ideal.pow_right_mono (aug_le.2 fun _ _ => mem_aug (Set.mem_univ _)) _
  · intro _
    have := not_le.1 (mt (hΦ.order _ _).2 hS.l2)
    obtain ⟨m, e⟩ := ENat.ne_top_iff_exists.1 this.ne_top
    exact ⟨m, by rw [down_self]; exact e.ge, Nat.cast_lt.1 (e.trans_lt this)⟩
  intro V l _ w hT hV ih l'
  obtain ⟨m, a, b⟩ := ih l
  refine ⟨1 + m, ?_, by rw [V.primes_add, Finset.card_insert_of_notMem (by simpa)]; omega⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : F.G, w.IsFrob F.G φ := let ⟨φ, h⟩ := Place.exists_isFrob F.K w; ⟨⟨φ, h.mem⟩, h⟩
  obtain ⟨η, hη, nv⟩ := h w hT fun k => hV (l k)
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hη
  obtain ⟨i, hi⟩ : ∃ i, PadicInt.toZMod (κ (S.toCl φ) i) ≠ 0 := by
    by_contra! z
    have z : bar η φ = 0 := by
      simpa [bar, hf] using hκ.bar_eq f (a := S.toCl φ) (b := 1) (by simp [z, show κ 1 = 0 from hκ.hom.map_one])
    obtain ⟨mul, c, u⟩ := (S.mem_homs_zmod (η := bar η)).1 ⟨by simp only [bar, hη.1, map_add, implies_true],
      fun g hg => by simp [bar, hη.2 g hg]⟩
    let χ : F.G →* Multiplicative (ZMod p) := .mk' (fun g => .ofAdd (bar η g)) mul
    refine nv fun g hg => (Subgroup.mem_map_iff_mem (K := χ.ker) F.G.subtype_injective).1 ?_
    exact hφ.D_le (K := F.K) (H := χ.ker.map F.G.subtype)
      (F.K.isClosed.isClosedMap_subtype_val _ (isClosed_singleton.preimage c))
      (fun x hx => ⟨⟨x, hx.2⟩, u w (fun k => hV (l k)) _ hx.1, rfl⟩) ⟨φ, z, rfl⟩ ⟨hg, g.2⟩
  have o : (Φ (of ℤ_[p] (S.toCl φ) - 1)).order ≤ 1 :=
    (MvPowerSeries.order_le ((hΦ.lin _ i).trans_ne hi)).trans (by simp)
  obtain ⟨u, e⟩ : down (V.le_add w) (V.add w).zeta ∣ (of ℤ_[p] (V.toCl φ) - 1) * V.zeta := by
    rw [← neg_sub, neg_mul, dvd_neg]
    have : CA.IsCNL ℤ_[p] := {}
    exact (C.isSys_xi (W := ℤ_[p]) F.odd F.le V.set V.isLevel w hV φ hφ).dvd
  have e := congrArg (fun x => (Φ (down l x)).order) e
  have d : down l (of ℤ_[p] (V.toCl φ) - 1) = of ℤ_[p] (S.toCl φ) - 1 := by
    rw [map_sub, map_one, ← Lev.Sd.lower_toCl l, ← push_of (Lev.lower l)]; rfl
  simp only [map_mul, MvPowerSeries.order_mul, d] at e
  rw [← down_down l (V.le_add w)]
  exact le_self_add.trans (e.ge.trans (add_le_add o a))

namespace ZetaIdealMembership
variable {ι : Type} [Fintype ι] {κ : S.LevelClassGroup → ι → ℤ_[p]} {Φ : S.Λ →+* MvPowerSeries ι (ZMod p)}

theorem exists_two (hS : S.Full) (hκ : IsCoords κ) : ∃ (i : ι) (g : Bool → F.G),
    (∀ b, F.σ (g b) = 1 ∧ ∃ (v : S.primes) (h : v.1.H), S.art (S.incl v h) = S.toCl (g b)) ∧
    PadicInt.toZMod (κ (S.toCl (g true)) i) ≠ PadicInt.toZMod (κ (S.toCl (g false)) i) := by
  have one {w} (h : F.IsWitness w) : ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g = 1 := by
    obtain ⟨g, hg, z⟩ := h
    obtain ⟨f, hf⟩ := S.mem_homs_iff.1 S.σ_mem
    refine ⟨g ^ (F.σ g)⁻¹.val, w.D.pow_mem hg _, ?_⟩
    rw [hf, map_pow, map_pow, toAdd_pow, ← hf]; simp [z]
  obtain ⟨w, hw, k⟩ := hS.witness
  obtain ⟨w', hw', k'⟩ := hS.witnessBar
  obtain ⟨g, hg, e⟩ := one k
  obtain ⟨g', hg', e'⟩ := one k'
  have m : w ∈ S := S.isLevel.2 (E.P_subset hw)
  have m' : w' ∈ S := S.isLevel.2 hw'.1
  let v : S.primes := ⟨F.prime w, by simpa⟩
  suffices ∃ i, PadicInt.toZMod (κ (S.toCl g) i) ≠ PadicInt.toZMod (κ (S.toCl g') i) from
    this.imp fun i hi => ⟨(cond · g g'), Bool.forall_bool.2
      ⟨⟨e', ⟨F.prime w', by simpa⟩, _, S.artin_loc m' g' hg'⟩, e, v, _, S.artin_loc m g hg⟩, hi⟩
  by_contra! z
  obtain ⟨c, hc, -, red, -⟩ := F.exists_cyc
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 (hc S)
  obtain ⟨η, hη, eq⟩ := exists_hom (S := S) (V := {w | w ∈ S ∧ w.IsDeep F.G})
    (fun g hg w h => ⟨(S.smul_mem_iff hg).2 h.1, h.2.smul hg⟩) (fun _ => id)
    (fun η hη h => hS.l1 η hη fun w a b => h w ⟨a, b⟩) (f.comp (S.art.comp ((S.incl v).comp (S.proj v))).toMonoidHom)
  obtain ⟨χ, hχ⟩ := S.mem_homs_iff.1 hη
  have a : η g = (f (S.art (S.incl v (S.proj v (S.loc w g))))).toAdd := eq w m (fun h => h.2.1.not_mem_pPlaces (E.P_subset hw)) g hg
  have b : η g' = (f (S.art (S.incl v (S.proj v (S.loc w' g'))))).toAdd := eq w' m' (fun h => h.2.1.not_mem_pPlaces hw'.1) g' hg'
  rw [show S.incl v (S.proj v (S.loc w g)) = S.loc w g from congrArg (S.incl v) (S.proj_incl v _), S.artin_loc m g hg, ← hf] at a
  rw [Lev.loc, S.proj_incl_of_ne] at b
  · simpa [← hχ, a, b, red, e] using hκ.bar_eq χ z
  · intro k
    obtain ⟨x, hx, rfl⟩ := F.prime_eq_iff.1 k.symm
    exact hw'.2 ((E.isPrimeSet_P F.le).stable x hx w hw)

theorem mem_of_split (hS : S.Full) (hκ : IsCoords κ) (hΦ : IsSeries κ Φ) (wt : ι → ℕ) (V : Finset S.primes) {u} (hu : u ∉ V)
    (sp : ∀ (v : S.primes) h i, κ (S.art (S.incl v h)) i ≠ 0 → (wt i = 0 ↔ v ∉ V)) : Φ S.zeta ∈ wI (ZMod p) wt V.card := by
  obtain ⟨i₀, g, hg, ne⟩ := exists_two hS hκ
  let cyc (i : ι) := ∃ c : ZMod p, ∀ g, PadicInt.toZMod (κ (S.toCl g) i) = c * F.σ g
  have n₀ : ¬ cyc i₀ := fun ⟨c, h⟩ => ne (by rw [h, h, (hg _).1, (hg _).1])
  have key (wt : ι → ℕ) (i) (hi : ¬ cyc i) (z : wt i = 0) (I : Ideal (MvPowerSeries ι (ZMod p))) (V : Finset S.primes)
      (hV : ∀ v ∈ V, ∀ h i, κ (S.art (S.incl v h)) i ≠ 0 → .X i ∈ I) : ∃ s ∉ wI (ZMod p) wt 1, s * Φ S.zeta ∈ I ^ V.card := by
    obtain ⟨s, hs, m⟩ := memAt_J (S := S) (𝔭 := (wI (ZMod p) wt 1).comap Φ)
      ⟨inferInstance, Ideal.ker_le_comap Φ (hΦ.ker.ge p_mem_gen), by
        by_contra! k
        refine hi ((eq_smul_σ (S := S) (η := fun g => PadicInt.toZMod (κ (S.toCl g) i)) (S.mem_homs_iff.2
          ⟨.mk' (fun g => .ofAdd (PadicInt.toZMod (κ g i))) (by simp [hκ.mul]), fun _ => rfl⟩) fun g hg => ?_).imp fun _ => congrFun)
        exact (hΦ.lin _ _).symm.trans (mem_wI_iff_coeff_eq_zero.1 (k g hg) _ (by simp [Finsupp.weight_single, z]))⟩
    refine ⟨Φ s, hs, ?_⟩
    rw [← map_mul, ← Ideal.mem_comap]
    refine SetLike.le_def.1 (sup_le (hΦ.ker.ge.trans (Ideal.ker_le_comap Φ)) (.trans ?_ (Ideal.le_comap_pow _ _))) m
    rw [Lev.J, ← Finset.prod_coe_sort]
    refine (Ideal.le_of_dvd (Finset.prod_dvd_prod_of_subset V _ _ V.subset_univ)).trans
      (Finset.prod_le_pow_card _ _ _ fun v hv => aug_le.2 ?_)
    rintro _ ⟨h, rfl⟩
    exact hΦ.mem I _ (hV v hv h)
  by_cases! ex : ∃ i, wt i = 0
  · obtain ⟨i, hi, z⟩ : ∃ i, ¬ cyc i ∧ wt i = 0 := by
      obtain ⟨i, z⟩ := ex
      by_contra! k
      obtain ⟨c, hc⟩ := of_not_not (k i · z)
      obtain ⟨x, hx : κ (S.toCl x) = 1⟩ := (hκ.onto.comp (toCl_surjective _ _)) 1
      have c0 : c ≠ 0 := fun e => by simpa [hx, e] using hc x
      have (b : Bool) : κ (S.toCl (g b)) i₀ = 0 := by
        obtain ⟨σ, v, h, e⟩ := hg b
        have sp := sp v h
        rw [e] at sp
        exact by_contra fun n => k i₀ n₀ ((sp i₀ n).2 ((sp i fun e => c0 (by simpa [e, σ] using (hc (g b)).symm)).1 z))
      exact ne (by rw [this, this])
    obtain ⟨s, hs, m⟩ := key wt i hi z (wI _ wt 1) V fun v hv h i k => X_mem fun z => (sp v h i k).1 z hv
    exact mem_of_mul hs (wI_one_pow_le m)
  · obtain ⟨s, hs, m⟩ := key 0 i₀ n₀ rfl ⊥ {u} fun v hv h i k => (ex i ((sp v h i k).2 (by rwa [Finset.mem_singleton.1 hv]))).elim
    rw [Finset.card_singleton, pow_one, Ideal.mem_bot, mul_eq_zero] at m
    rw [m.resolve_left fun e => hs (e ▸ zero_mem _)]
    exact zero_mem _

theorem finOrder_part (c : S.primes → ℤ) (h : ∀ a ∈ S.U, IsOfFinOrder (S.art (∏ v, S.part {v} a ^ c v))) (u : S.primes)
    {a : S.H} (ha : a ∈ S.U) : IsOfFinOrder (S.art (S.part {v | c v = c u} a)) := by
  classical
  have pr (a : S.H) (w) : S.proj w (∏ v, S.part {v} a ^ c v) = S.proj w a ^ c w := by
    rw [map_prod, Finset.prod_eq_single w (fun v _ ne => by simp [S.proj_part, ne.symm]) (by simp)]
    simp [S.proj_part]
  have key (V : Finset S.primes) : ∃ b, IsOfFinOrder (S.art b) ∧ ∀ w, S.proj w b = S.proj w a ^ ∏ v ∈ V, (c w - c v) := by
    induction V using Finset.induction with
    | empty => exact ⟨a, by rw [S.mem_U.1 ha]; exact .one, fun _ => by simp⟩
    | insert v V hv ih =>
      obtain ⟨b, hb, e⟩ := ih
      refine ⟨(∏ v, S.part {v} b ^ c v) * b ^ (-c v), ?_, fun w => ?_⟩
      · obtain ⟨n, hn, k⟩ := hb.exists_pow_eq_one
        rw [map_mul, map_zpow]
        refine .mul (.of_pow ?_ hn.ne') hb.zpow
        rw [← map_pow, show (∏ v, S.part {v} b ^ c v) ^ n = ∏ v, S.part {v} (b ^ n) ^ c v from
          S.ext_proj fun w => by rw [map_pow, pr, pr, map_pow]; group]
        exact h _ (S.mem_U.2 (by rwa [map_pow]))
      · rw [map_mul, pr, map_zpow, ← zpow_add, e, Finset.prod_insert hv, zpow_mul', sub_eq_add_neg]
  obtain ⟨b, hb, e⟩ := key {v | c v ≠ c u}
  have : b = S.part {v | c v = c u} a ^ ∏ v with c v ≠ c u, (c u - c v) := S.ext_proj fun w => by
    rw [e, map_zpow, S.proj_part]
    split_ifs with k
    · rw [show c w = c u from k]
    · rw [one_zpow, Finset.prod_eq_zero (i := w) (by simpa using k) (sub_self _), zpow_zero]
  obtain ⟨n, hn, k⟩ := isOfFinOrder_iff_zpow_eq_one.1 hb
  rw [this, map_zpow, ← zpow_mul] at k
  exact isOfFinOrder_iff_zpow_eq_one.2 ⟨_, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v hv =>
    sub_ne_zero.2 (Ne.symm ((Finset.mem_filter (p := fun v => c v ≠ c u)).1 hv).2)) hn, k⟩

end ZetaIdealMembership

theorem connected (hS : S.Large) (c : S.primes → ℤ) (h : ∀ a ∈ S.U, IsOfFinOrder (S.art (∏ v, S.part {v} a ^ c v))) (u v) : c u = c v := by
  classical
  by_contra ne
  obtain ⟨V, hu, hv, fin⟩ : ∃ V : Finset S.primes, u ∉ V ∧ v ∈ V ∧ ∀ a ∈ S.U, IsOfFinOrder (S.art (S.part V a)) :=
    ⟨Finset.univ.filter fun u => c u = c v, by simpa, by simp, fun a ha => by simpa using finOrder_part c h v ha⟩
  let C (V : Set S.primes) := (S.art.comp (S.part V)).toMonoidHom.range
  have : CompactSpace S.H := IsFiniteZpModule.compactSpace
  have cl (V) : IsClosed (C V : Set S.LevelClassGroup) := (isCompact_range (S.art.comp (S.part V)).continuous).isClosed
  have mem {V : Set S.primes} {v} (hv : v ∈ V) (h) : S.art (S.incl v h) ∈ C V := by
    refine ⟨S.incl v h, congrArg S.art (S.ext_proj fun w => (S.proj_part _ _ _).trans ?_)⟩
    split_ifs with k
    exacts [rfl, (S.proj_incl_of_ne (fun e => k ((Subtype.ext e : w = v) ▸ hv)) h).symm]
  obtain ⟨n, m, κ, hκ, a, b⟩ := exists_split (p := p) (C V) (C (↑V)ᶜ) (cl _) (cl _)
    (fun g => ⟨S.art (S.part V (S.sec g)), ⟨_, rfl⟩, S.art (S.part (↑V)ᶜ (S.sec g)), ⟨_, rfl⟩, by
      rw [← map_mul]
      refine (congrArg S.art (S.ext_proj fun w => ?_)).trans ((hypU_of_full hS.toFull).artin_section g)
      by_cases k : w ∈ V <;> simp [S.proj_part, k]⟩) (by
      rintro _ ⟨x, rfl⟩ ⟨y, e⟩
      have := fin (S.part V x / S.part (↑V)ᶜ y) (S.mem_U.2 ((map_div _ _ _).trans (div_eq_one.2 e.symm)))
      rwa [show S.part V (S.part V x / S.part (↑V)ᶜ y) = S.part V x from
        S.ext_proj fun w => by by_cases k : w ∈ V <;> simp [S.proj_part, k]] at this)
  obtain ⟨Φ, hΦ⟩ := hκ.exists_series
  have a (v : S.primes) (h i) (k : κ (S.art (S.incl v h)) (.inl i) ≠ 0) : v ∉ V := fun m => k (a _ (mem m h) i)
  have b (v : S.primes) (h i) (k : κ (S.art (S.incl v h)) (.inr i) ≠ 0) : v ∈ V := by_contra fun m => k (b _ (mem m h) i)
  have := mem_weightedIdeal_add
    (mem_of_split hS.toFull hκ hΦ (Sum.elim 0 1) V hu (by
      rintro v h (i | i) k
      exacts [by simp [a v h i k], by simp [b v h i k]]))
    (mem_of_split hS.toFull hκ hΦ (Sum.elim 1 0) Vᶜ (u := v) (by simpa) (by
      rintro v h (i | i) k
      exacts [by simp [a v h i k], by simp [b v h i k]]))
  rw [Finset.card_add_card_compl, Fintype.card_coe,
    show (Sum.elim 0 1 : Fin n ⊕ Fin m → ℕ) + (Sum.elim 1 0 : Fin n ⊕ Fin m → ℕ) = 1 by ext (i | i) <;> rfl] at this
  exact hS.l2 ((hΦ.order _ _).2 ((Nat.cast_le.2 (Nat.sub_le _ 1)).trans this))

end ArtinAllFields.BaseChange₃
