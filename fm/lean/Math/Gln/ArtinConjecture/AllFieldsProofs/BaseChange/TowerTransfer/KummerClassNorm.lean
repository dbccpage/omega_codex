import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.KummerDualityUnramified
open ArtinSoluble ArtinSoluble.DiscreteCohomology Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {T : F.Lev}

theorem continuous_toZMod : Continuous (PadicInt.toZMod (p := p)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 (fun x => ?_) |>.continuous
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits, ← dist_eq_norm]
  exact hy

theorem smoothOn_of_continuous {w : Place p} {h : F.G → ZMod p}
    (hc : Continuous fun x : ↥(w.D ⊓ F.G) => h ⟨x, x.2.2⟩)
    (ha : ∀ a b : F.G, (a : 𝔾 p) ∈ w.D → (b : 𝔾 p) ∈ w.D → h (a * b) = h a + h b) :
    DiscreteCohomology.SmoothOn w.D h := by
  obtain ⟨t, ht, e⟩ := isOpen_induced_iff.1 ((isOpen_discrete {(0 : ZMod p)}).preimage hc)
  have e' : ∀ x : ↥(w.D ⊓ F.G), (x : 𝔾 p) ∈ t ↔ h ⟨x, x.2.2⟩ = 0 := fun x => Set.ext_iff.1 e x
  have h1 : h 1 = 0 := by
    have := ha 1 1 (one_mem _) (one_mem _)
    rw [one_mul] at this
    exact left_eq_add.1 this
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ht ((e' 1).2 h1)
  exact ⟨U, fun a u ha' hu h' => by rw [ha a u ha' hu, (e' ⟨u, hu, u.2⟩).1 (hU h'), add_zero]⟩

theorem cup_deep {q : Marked p} (hq : q.IsDeep F.G) (hI : q.w.I ≤ F.G) (ht : (p : ℤ_[p]) ∣ q.w.tame q.τ - 1) {h h' : F.G → ZMod p}
    (hc : Continuous fun x : ↥(q.w.D ⊓ F.G) => h ⟨x, x.2.2⟩)
    (ha : ∀ a b : F.G, (a : 𝔾 p) ∈ q.w.D → (b : 𝔾 p) ∈ q.w.D → h (a * b) = h a + h b)
    (hc' : Continuous fun x : ↥(q.w.D ⊓ F.G) => h' ⟨x, x.2.2⟩)
    (ha' : ∀ a b : F.G, (a : 𝔾 p) ∈ q.w.D → (b : 𝔾 p) ∈ q.w.D → h' (a * b) = h' a + h' b)
    {τ φ : F.G} (hτ : (τ : 𝔾 p) = q.τ) (hφ : (φ : 𝔾 p) = q.φ) : cup q.w h h' = h τ * h' φ - h φ * h' τ := by
  let ρ : Representation ℤ F.G (ZMod p) := 1
  have tors : IsTorsionKilledByPow p (ZMod p) := ⟨1, fun a => by rw [pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  have key : ∀ (u : ℤ_[p]), (p : ℤ_[p]) ∣ u - 1 → ∀ a : ZMod p, pmul u a = a := fun u hu a => by
    rw [pmul_eq_of_cast (n := 1) (k := 1) (fun a => by rw [pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]), one_smul]
    rw [Nat.cast_one, ← sub_eq_zero, ← map_one (PadicInt.toZModPow (p := p) 1), ← map_sub, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton]
    exact hu
  have hB : Dual.IsPairing ρ ρ (AddMonoidHom.mul (R := ZMod p)) := ⟨tors, fun g x y => (key _ (F.mu g g.2) _).symm⟩
  have := Dual.pair_deep hB hq hI (h := h) (h' := h') ⟨smoothOn_of_continuous hc ha, fun a b x y => ha a b x y⟩
    ⟨smoothOn_of_continuous hc' ha', fun a b x y => ha' a b x y⟩ hτ hφ
  rw [key _ ht] at this
  exact this

theorem kummer_norm_inertia_eq (le : F' ≤ F) (hT : T.HasSplitArtinAndInjectiveUnits) (hT' : (T.above le).HasSplitArtinAndInjectiveUnits) {q : Marked p} (hq : q.IsDeep F.G)
    (hD : q.w.D ≤ F'.G) (hN : ∀ g ∈ F.G, ∀ x : 𝔾 p, g * x * g⁻¹ ∈ F'.G ↔ x ∈ F'.G) (ht : q.w.tame q.τ = 1) (hm : q.w ∈ T) {a : (T.above le).H} (ha : a ∈ (T.above le).U)
    {τ : F.G} (hτ : (τ : 𝔾 p) = q.τ) {e : ZMod p} (he : ∀ x : F'.G, (x : 𝔾 p) = q.τ → (T.above le).kummerClass a x = e)
    (h0 : ∀ g ∈ F.G, (¬ ∃ g' ∈ F'.G, g' • q.w = g • q.w) → ∀ x : F'.G, (x : 𝔾 p) = g * q.τ * g⁻¹ → (T.above le).kummerClass a x = 0) :
    T.kummerClass ((T.above le).mapH T le a) τ = e := by
  obtain ⟨c, hc⟩ := exists_sign_reciprocity_cup_kummerClass E
  set b := (T.above le).mapH T le a with hb_def
  have hb : b ∈ T.U := by
    rw [Lev.mem_U, (T.above le).art_mapH_eq_map_art T le rfl, (T.above le).mem_U.1 ha, map_one]
  obtain ⟨φ, hφ⟩ : ∃ φ : F.G, (φ : 𝔾 p) = q.φ := ⟨⟨_, hq.isFrob.1⟩, rfl⟩
  let v : T.primes := ⟨F.prime q.w, T.prime_mem_primes.2 hm⟩
  obtain ⟨f, hfI, hfφ⟩ := Place.exists_unramChar F.K v.1.place
  let f1 : v.1.H →* Multiplicative ℤ_[p] := QuotientGroup.lift (clKer v.1.D Set.univ) f.toMonoidHom fun g hg =>
    IsFiniteZpModule.eq_one (g := f g) fun U => clKer_le_comap_open f U (IsFiniteZpModule.exists_pow_mem U)
      (fun w hw => (hw (Set.mem_univ w)).elim) hg
  let χ : T.H →* Multiplicative (ZMod p) :=
    ((PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp f1).comp (T.proj v).toMonoidHom
  have hval : ∀ x : ↥(v.1.place.D ⊓ F.G), (χ (T.loc v.1.place x)).toAdd = PadicInt.toZMod (f x).toAdd := fun x => by
    have h2 : T.proj v (T.loc v.1.place x) = cl v.1.D Set.univ (x : 𝔾 p) := by rw [T.loc_place, T.proj_incl]
    show PadicInt.toZMod (f1 (T.proj v (T.loc v.1.place x))).toAdd = _
    rw [h2, cl_coe]; rfl
  set m := F.mover q.w with hm_def
  have hmG : m ∈ F.G := F.mover_mem _
  have hmw : m • q.w = v.1.place := F.mover_smul _
  have hmq : (m • q).IsDeep F.G := hq.conj (Place.Aux.conj_iff hmG)
  have hloc : ∀ g ∈ F.G, ∀ x : 𝔾 p, T.loc (g • q.w) (g * x * g⁻¹) = T.loc v.1.place (m * x * m⁻¹) := fun g hg x => by
    rw [T.loc_smul hg, ← T.loc_smul hmG, hmw]
  have hχτ : ∀ g ∈ F.G, (χ (T.loc (g • q.w) (g * q.τ * g⁻¹))).toAdd = 0 := fun g hg => by
    have hi := hmq.isTau.1
    rw [Marked.smul_w, hmw, Marked.smul_τ] at hi
    rw [hloc g hg, hval ⟨_, v.1.place.I_le_D hi.1, hi.2⟩, hfI _ hi.1, toAdd_one, map_zero]
  have hχφ : ∀ g ∈ F.G, (χ (T.loc (g • q.w) (g * q.φ * g⁻¹))).toAdd = 1 := fun g hg => by
    have hi := hmq.isFrob
    have hd := hi.mem_D
    rw [Marked.smul_w, hmw, Marked.smul_φ] at hi hd
    rw [hloc g hg, hval ⟨_, hd, hi.1⟩, hfφ _ hi, toAdd_ofAdd, map_one]
  have hadd : ∀ (L : Fld E) (lL : L ≤ F) (w : Place p) (x y : L.G), (x : 𝔾 p) ∈ w.D → (y : 𝔾 p) ∈ w.D →
      (χ (T.loc w ((x * y : L.G) : 𝔾 p))).toAdd = (χ (T.loc w x)).toAdd + (χ (T.loc w y)).toAdd := fun L lL w x y hx hy => by
    rw [Subgroup.coe_mul, T.loc_mul ⟨hx, lL x.2⟩ ⟨hy, lL y.2⟩, map_mul, toAdd_mul]
  have hcont : ∀ (L : Fld E) (lL : L ≤ F) (w : Place p),
      Continuous fun x : ↥(w.D ⊓ L.G) => (χ (T.loc w (x : 𝔾 p))).toAdd := fun L lL w => by
    have c1 : Continuous f1 := f.continuous.quotient_lift _
    exact continuous_toZMod.comp (continuous_toAdd.comp (c1.comp ((T.proj v).continuous.comp
      (T.continuous_loc.comp (continuous_inclusion (inf_le_inf_left w.D lL))))))
  have hkT := (isKummer_kummerClass_of_hypU hT hb).1
  have hkT' := (isKummer_kummerClass_of_hypU hT' ha).1
  have mem0 : ∀ {η : F.G → ZMod p}, η ∈ T.homs (ZMod p) → Continuous fun x : ↥(q.w.D ⊓ F.G) => η ⟨x, x.2.2⟩ := fun h =>
    (T.mem_homs_zmod.1 h).2.1.comp (by fun_prop)
  have lhs : (χ b).toAdd = -(c : ZMod p) * T.kummerClass b τ := by
    have h1 := hc F T hT b hb χ v q.w rfl
    rw [show χ (T.part {v} b) = χ b from congrArg (fun y => Multiplicative.ofAdd (PadicInt.toZMod (f1 y).toAdd))
      ((T.proj_part {v} v b).trans (if_pos rfl))] at h1
    rw [h1, cup_deep hq (q.w.I_le_D.trans (hD.trans le)) (by rw [ht, sub_self]; exact dvd_zero _) (hcont F le_rfl q.w) (hadd F le_rfl q.w) (mem0 hkT)
      (fun a b _ _ => hkT.1 a b) hτ hφ, hτ, hφ]
    have := hχτ 1 (one_mem _); have := hχφ 1 (one_mem _)
    simp_all
  have rhs : ∀ u : (T.above le).primes, (χ ((T.above le).mapH T le ((T.above le).part {u} a))).toAdd
      = if u.1 = F'.prime q.w then -(c : ZMod p) * e else 0 := fun u => by
    by_cases hu : F.prime u.1.place = v.1
    · obtain ⟨g, hg, eg⟩ := F.prime_eq_iff.1 hu
      have hug : F'.prime (g • q.w) = u.1 := by rw [eg, F'.prime_place]
      have hdu : (g • q).IsDeep F'.G := (hq.of_split le (inf_le_left.trans hD)).conj (hN g hg)
      have hwT : g • q.w ∈ (T.above le) := (T.smul_mem_iff hg).2 hm
      have hIu : (g • q.w).I ≤ F'.G := fun x hx => by
        have h1 : g⁻¹ * x * g ∈ q.w.D := by
          refine (Place.conj_mem_D_smul (g := g) (w := q.w)).1 ?_
          convert (g • q.w).I_le_D hx using 1; group
        have h2 := (hN g hg _).2 (hD h1)
        convert h2 using 1; group
      obtain ⟨τg, hτg⟩ : ∃ x : F'.G, (x : 𝔾 p) = g * q.τ * g⁻¹ := ⟨⟨_, hdu.isTau.1.2⟩, rfl⟩
      obtain ⟨φg, hφg⟩ : ∃ x : F'.G, (x : 𝔾 p) = g * q.φ * g⁻¹ := ⟨⟨_, hdu.isFrob.1⟩, rfl⟩
      have mem1 : Continuous fun x : ↥((g • q.w).D ⊓ F'.G) => (T.above le).kummerClass a ⟨x, x.2.2⟩ :=
        ((T.above le).mem_homs_zmod.1 hkT').2.1.comp (by fun_prop)
      have h1 := hc F' (T.above le) hT' a ha (χ.comp ((T.above le).mapH T le).toMonoidHom) u (g • q.w) hug
      have hfun : (fun x : F'.G => ((χ.comp ((T.above le).mapH T le).toMonoidHom) ((T.above le).loc (g • q.w) x)).toAdd)
          = fun x : F'.G => (χ (T.loc (g • q.w) x)).toAdd :=
        funext fun x => congrArg (fun y => (χ y).toAdd) ((T.above le).levelNormHom_loc T le hwT x.2)
      rw [hfun] at h1
      refine h1.trans ?_
      have cupProductCompat := cup_deep (q := g • q) (h := fun x : F'.G => (χ (T.loc (g • q.w) x)).toAdd) (h' := (T.above le).kummerClass a) hdu hIu (by
        rw [Marked.smul_w, Marked.smul_τ, Place.tame_smul, q.w.tame_conj _ (Place.eps_eq_one_of_mem_I hq.moving.not_mem_pPlaces hq.isTau.1.1), ht, mul_one]
        exact F.mu g hg) (hcont F' le (g • q.w))
        (hadd F' le (g • q.w)) mem1 (fun a b _ _ => hkT'.1 a b) hτg hφg
      rw [Marked.smul_w] at cupProductCompat
      rw [cupProductCompat, hτg, hφg, hχτ g hg, hχφ g hg]
      by_cases hex : ∃ g' ∈ F'.G, g' • q.w = g • q.w
      · obtain ⟨g', hg', e'⟩ := hex
        have hgF : g ∈ F'.G := by
          have : g'⁻¹ * g ∈ q.w.D := Place.mem_D.2 (by rw [mul_smul, ← e', inv_smul_smul])
          simpa using mul_mem hg' (hD this)
        rw [if_pos (hug.symm.trans (F'.prime_smul hgF))]
        have : (T.above le).kummerClass a τg = e := by
          obtain ⟨τ', hτ'⟩ : ∃ x : F'.G, (x : 𝔾 p) = q.τ := ⟨⟨_, (hq.of_split le (inf_le_left.trans hD)).isTau.1.2⟩, rfl⟩
          have : τg * ⟨g, hgF⟩ = ⟨g, hgF⟩ * τ' := Subtype.ext (by simp [hτg, hτ', mul_assoc])
          have h2 := congrArg ((T.above le).kummerClass a) this
          rw [hkT'.1, hkT'.1, add_comm] at h2
          exact (add_left_cancel h2).trans (he τ' hτ')
        rw [this]; ring
      · rw [if_neg fun h => hex (F'.prime_eq_iff.1 (hug.trans h)), h0 g hg hex τg hτg]; ring
    · rw [if_neg fun h => hu (by rw [h]; exact F.prime_eq_iff.2 ⟨F'.mover q.w, le (F'.mover_mem _), F'.mover_smul _⟩)]
      obtain ⟨x, hx, hxu⟩ : ∃ x ∈ u.1.place.D ⊓ F'.G, (T.above le).proj u a = cl u.1.D Set.univ x := by
        obtain ⟨x, hx⟩ := toCl_surjective _ _ ((T.above le).proj u a)
        exact ⟨x, x.2, hx.symm.trans (cl_coe x).symm⟩
      have hp : (T.above le).part {u} a = (T.above le).loc u.1.place x := (T.above le).ext_proj fun i => by
        rw [(T.above le).proj_part, (T.above le).loc_place, ← hxu]
        by_cases hi : i = u
        · subst hi; rw [if_pos (Set.mem_singleton _), (T.above le).proj_incl]
        · rw [if_neg (show i ∉ ({u} : Set _) from hi), (T.above le).proj_incl_of_ne (Subtype.coe_ne_coe.2 hi)]
      rw [hp, (T.above le).levelNormHom_loc T le ((T.above le).mem_primes.1 u.2) hx.2]
      have : T.proj v (T.loc u.1.place x) = 1 := T.proj_incl_of_ne (Ne.symm hu) _
      show PadicInt.toZMod (f1 (T.proj v (T.loc u.1.place x))).toAdd = 0
      rw [this, map_one, toAdd_one, map_zero]
  have hprod : a = ∏ u : (T.above le).primes, (T.above le).part {u} a := (T.above le).ext_proj fun i => by
    rw [map_prod, Fintype.prod_eq_single i fun u ne => ((T.above le).proj_part {u} i a).trans (if_neg fun h => ne h.symm)]
    exact (((T.above le).proj_part {i} i a).trans (if_pos rfl)).symm
  have hsum : (χ b).toAdd = -(c : ZMod p) * e := by
    rw [show b = ∏ u : (T.above le).primes, (T.above le).mapH T le ((T.above le).part {u} a) by rw [hb_def, ← map_prod, ← hprod],
      map_prod, toAdd_prod, Finset.sum_congr rfl fun u _ => rhs u,
      Fintype.sum_eq_single (⟨F'.prime q.w, (T.above le).prime_mem_primes.2 hm⟩ : (T.above le).primes) fun u ne =>
        if_neg fun h => ne (Subtype.ext h), if_pos rfl]
  exact mul_left_cancel₀ (neg_ne_zero.2 c.ne_zero) (lhs.symm.trans hsum)

end ArtinAllFieldsProofs.KummerDualityUnramified
