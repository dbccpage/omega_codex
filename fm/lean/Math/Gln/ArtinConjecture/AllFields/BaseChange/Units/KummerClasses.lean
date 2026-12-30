import Gln.ArtinConjecture.AllFields.BaseChange.Units.GlobalCocycles
noncomputable section
namespace ArtinAllFields.BaseChange₃.UnitsAndCharacters
open ArtinSoluble Function DiscreteCohomology Dual
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {w : Place p} {a b : S.H}
  {η η' : F.G → ZMod p} {r : ∀ v : F.Prime, Ov v}

theorem art_mapH_mem_of_isClosed (h : S ≤ T) (ha : a ∈ S.U) (Z : Subgroup T.LevelClassGroup) (c : IsClosed (Z : Set T.LevelClassGroup))
    (hZ : ∀ w ∈ T, w ∉ S → ∃ w', F.prime w = F.prime w' ∧ ∀ g : F.G, ↑g ∈ w'.I → T.toCl g ∈ Z) : T.art (S.mapH T le_rfl a) ∈ Z := by
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) c
    ((Cl.ker_map (S := S.set) (T := T.set) F.K h).le ((S.map_art_mapH_eq_art h a).trans ha))
  rintro _ ⟨w, hw, x, ⟨hx, m⟩, rfl⟩
  obtain ⟨w', e, z⟩ := hZ w hw.1 hw.2
  obtain ⟨g, hg, rfl⟩ := F.prime_eq_iff.1 e
  lift g to F.G using hg
  lift x to F.G using m
  simpa using z (g⁻¹ * x * g) (Place.mem_I_smul.1 hx)

theorem Rel.isKummer (x : Rel r a η) (s : Surjective S.art) (ha : a ∈ S.U) : S.IsKummer a η := by
  have m := homs_iff_mu.2 x.1
  refine ⟨m, fun w hw mv hu φ hφ => ?_⟩
  obtain ⟨τ, hτ, e : (S.add w).toCl τ = _⟩ := art_mapH_mem_of_isClosed (S.le_add w) ha ((w.I.subgroupOf F.G).map (S.add w).toCl.toMonoidHom)
    ((w.isClosed_I.preimage (continuous_subtype_val (p := (· ∈ F.G)))).isCompact.image (S.add w).toCl.continuous).isClosed
    fun _ a b => ⟨w, F.prime_eq_iff.2 (Or.resolve_left a b), fun g hg => ⟨g, hg, rfl⟩⟩
  refine ⟨τ, hτ, e.symm.trans (cl_coe τ).symm, ?_⟩
  obtain ⟨ξ, c, t⟩ := exists_ramified s hw
  have y := homs_iff.1 (comp_mem_homs c)
  have e1 := additiveCharacter_eq_neg_sum_localPairing x.2 (comp_mem_additiveCharacters (comp_mem_additiveCharacters c (S.add w).art) (S.mapH (S.add w) le_rfl)) (ξ ∘ (S.add w).toCl) fun v hv g hg => by
    rw [S.levelNormHom_loc _ le_rfl hv g.2, (S.add w).artin_loc (S.le_add w hv) g hg]; rfl
  have e2 : pr w _ η + ∑ v : S.primes, pr (r v).w _ η = 0 := (Fintype.sum_option _).symm.trans
    (sum_pair (complex F) (S.add w).isLevel (AppS.Points.isReps_add S.isLevel.stable (isReps S r) hw) isDual.1 y
      (homs_iff_mu.1 (S.homs_mono (S.le_add w) m)) :)
  have tm : (fun g : F.G => rd p (w.tame g)) ∈ Z1 (tr F p) w.D := mu_p (F := F) ▸ tame_mem
  have l : η ∈ Z1 (mu F p) w.D := Z1_anti le_top x.1.1
  have l' : η ∈ Z1 (tr F p) w.D := by rwa [← mu_p]
  have d := sub_mem (Z1_anti le_top y.1) tm
  have e3 := localPairing_add_left₂ d tm l
  have e4 : pr w _ η = 0 := pair_eq_zero_of_unram isDual.1 mv.not_mem_pPlaces d l (fun g hg => sub_eq_zero.2 (t g hg)) (x.1.2 w hw)
  rw [sub_add_cancel, e4, pr_flip l' tame_mem, localPairing_tame_eq_neg mv.not_mem_pPlaces hu hφ l' (x.1.2 w hw)] at e3
  rw [ringHom_apply_eq_rd (PadicInt.toZMod (p := p)), ← t τ hτ, e]
  linear_combination e1 - e2 + e3

theorem kummer_unique (s : Surjective S.art) (x : S.IsKummer a η) (y : S.IsKummer a η') : η = η' := by
  funext g
  obtain ⟨q, o, d, -, n, e, -⟩ := chebotarev S.isLevel.1 g.2 Set.countable_empty
  have hw : q.w ∉ S := by simpa using n 1
  have u := q.w.I_le_D.trans d
  let φ : F.G := ⟨_, o.isFrob.mem⟩
  have k {η} (m : η ∈ S.homs (ZMod p)) : η g = η φ := by
    obtain ⟨ξ, -, rfl⟩ := exists_additiveCharacter_comp_toCl m
    have := (cl_coe (g⁻¹ * φ)).symm.trans (cl_eq_one_of_mem_ramKer e)
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact congrArg ξ this
  obtain ⟨ξ, -, t⟩ := exists_ramified s hw
  have key {η} (x : S.IsKummer a η) : η g = ξ ((S.add q.w).art (S.mapH _ le_rfl a)) := by
    obtain ⟨τ, hτ, e1, e2⟩ := x.2 _ hw o.moving u φ o.isFrob
    rw [k x.1, ← e2, e1, cl_of_mem (u hτ)]
    exact (ringHom_apply_eq_rd _ _).trans (t ⟨τ, u hτ⟩ hτ).symm
  rw [key x, key y]

variable (s : Surjective S.art)
include s

theorem kummerClass_eq_of_isKummer (h : S.IsKummer a η) : S.kummerClass a = η := kummer_unique s (Classical.epsilon_spec ⟨η, h⟩) h

theorem Rel.kum_eq_of_rel (x : Rel r a η) (ha : a ∈ S.U) : S.kummerClass a = η := kummerClass_eq_of_isKummer s (x.isKummer s ha)

variable (r) in
theorem rel_kummer_of_mem_U (ha : a ∈ S.U) : Rel r a (S.kummerClass a) := by
  obtain ⟨η, x⟩ := exists_rel p r ha
  rwa [x.kum_eq_of_rel s ha]

theorem isKummer_kummerClass (ha : a ∈ S.U) : S.IsKummer a (S.kummerClass a) := (rel_kummer_of_mem_U chosenPlaceAbove₃ s ha).isKummer s ha

theorem kummerClass_mul (ha : a ∈ S.U) (hb : b ∈ S.U) : S.kummerClass (a * b) = S.kummerClass a + S.kummerClass b :=
  ((rel_kummer_of_mem_U chosenPlaceAbove₃ s ha).mul (rel_kummer_of_mem_U chosenPlaceAbove₃ s hb)).kum_eq_of_rel s (mul_mem ha hb)

theorem kummerClass_pow₂ (ha : a ∈ S.U) (n : ℕ) : S.kummerClass (a ^ n) = n • S.kummerClass a := ((rel_kummer_of_mem_U chosenPlaceAbove₃ s ha).pow n).kum_eq_of_rel s (pow_mem ha n)

theorem kummerClass_surjective (m : η ∈ S.homs (ZMod p)) : ∃ a ∈ S.U, S.kummerClass a = η :=
  (exists_unit chosenPlaceAbove₃ s (homs_iff_mu.1 m)).imp fun _ x => ⟨x.1, x.2.kum_eq_of_rel s x.1⟩

theorem kummerClass_eq_zero_iff (ha : a ∈ S.U) : S.kummerClass a = 0 ↔ ∃ b ∈ S.U, b ^ p = a :=
  ⟨fun e => exists_pow_unit s ha (e ▸ rel_kummer_of_mem_U chosenPlaceAbove₃ s ha), by rintro ⟨b, hb, rfl⟩; rw [kummerClass_pow₂ s hb]; ext; simp⟩

theorem van_kummerClass_iff_exists_pow_eq (ha : a ∈ S.U) (v : S.primes) : Van (S.kummerClass a) v.1.place ↔ ∃ x, x ^ p = S.proj v a := by
  rw [← ((rel_kummer_of_mem_U chosenPlaceAbove₃ s ha).2 v).mem_B1, mu_p, mem_B1_tr]; rfl

omit s in
theorem part_single (v : S.primes) (a : S.H) : S.part {v} a = S.incl v (S.proj v a) := S.ext_proj fun u => by
  rw [S.proj_part]
  split_ifs with e
  · obtain rfl : u = v := e
    simp
  · exact (S.proj_incl_of_ne (fun h => e (Subtype.ext h)) _).symm

theorem character_part_eq_neg_cup_kummerClass (ha : a ∈ S.U) (χ : S.H →* Multiplicative (ZMod p)) (v : S.primes) (w : Place p) (e : F.prime w = v) :
    (χ (S.part {v} a)).toAdd = -cup w (fun g : F.G => (χ (S.loc w g)).toAdd) (S.kummerClass a) := by
  have x := (rel_kummer_of_mem_U (update chosenPlaceAbove₃ v.1 ⟨w, e⟩) s ha).2 v
  rw [update_self] at x
  rw [part_single]
  exact (x.2 _ (comp_mem_additiveCharacters (toAdd_hom_mem_Ch χ) (S.incl v))).trans
    (congrArg _ (localPairing_congr (fun g _ => congrArg (fun x => (χ x).toAdd) (Ov.loc_eq ⟨w, e⟩ S g).symm) _))

omit s

theorem mapH_incl (v : S.primes) (x : v.1.H) : S.mapH T le_rfl (S.incl v x) = T.incl v x := by
  obtain ⟨g, -, rfl⟩ := (chosenPlaceAbove₃ v.1).lc_surj x
  rw [← Ov.loc_eq, ← Ov.loc_eq, S.levelNormHom_loc _ le_rfl (chosenPlaceAbove₃ v.1).mem_lev g.2]

theorem proj_mapH (v : T.primes) (h : v.1 ∈ S.primes) (a : S.H) : T.proj v (S.mapH T le_rfl a) = S.proj ⟨v, h⟩ a := by
  rw [← S.prod_incl_proj a]
  simp only [map_prod, mapH_incl]; rfl

theorem proj_mapH_of_notMem (v : T.primes) (h : v.1.place ∉ S) (a : S.H) : T.proj v (S.mapH T le_rfl a) = 1 := by
  rw [← S.prod_incl_proj a]
  simp only [map_prod, mapH_incl]
  exact Finset.prod_eq_one fun u _ => T.proj_incl_of_ne (fun e => h (by rw [e]; exact S.mem_primes.1 u.2)) _

def inert (v : F.Prime) : Subgroup v.H := (v.place.I.subgroupOf v.D).map (toCl _ _).toMonoidHom

theorem isClosed_inert (v : F.Prime) : IsClosed (inert v : Set v.H) :=
  have : CompactSpace v.D := isCompact_iff_compactSpace.1 (v.place.isClosed_D.inter F.K.isClosed).isCompact
  ((v.place.isClosed_I.preimage (continuous_subtype_val (p := (· ∈ v.D)))).isCompact.image (toCl v.D _).continuous).isClosed

theorem mem_inert {v : F.Prime} {x : v.H} : x ∈ inert v ↔ ∃ g : F.G, ↑g ∈ v.place.I ∧ (chosenPlaceAbove₃ v).lc g = x :=
  ⟨fun ⟨g, h, e⟩ => ⟨⟨g, g.2.2⟩, h, (lc_ov_eq_toCl g).trans e⟩, fun ⟨g, h, e⟩ => ⟨⟨g, v.place.I_le_D h, g.2⟩, h, (lc_ov_eq_toCl _).symm.trans e⟩⟩

theorem exists_unit_level (s : Surjective S.art) (t : Surjective T.art) (h : S ≤ T) (ha : a ∈ S.U) :
    ∃ b ∈ T.U, T.mapH S le_rfl b = a ∧ T.kummerClass b = S.kummerClass a ∧
      ∀ v : T.primes, v.1.place ∉ S → ∃ τ ∈ v.1.place.I, T.part {v} b = T.loc v.1.place τ := by
  obtain ⟨b, hb, e, i⟩ : ∃ b ∈ T.U, T.mapH S le_rfl b = a ∧ ∀ v : T.primes, v.1.place ∉ S → T.proj v b ∈ inert v.1 := by
    let J : Subgroup T.H := (T.mapH S le_rfl).toMonoidHom.ker ⊓ ⨅ v : T.primes, (inert v.1).comap (T.proj v).toMonoidHom
    have c : IsClosed (J : Set T.H) := by
      rw [Subgroup.coe_inf, Subgroup.coe_iInf]
      exact (isClosed_singleton.preimage (T.mapH S le_rfl).continuous).inter
        (isClosed_iInter fun v => (isClosed_inert v.1).preimage (T.proj v).continuous)
    obtain ⟨j, ⟨j1 : T.mapH S le_rfl j = 1, j2⟩, e : T.art j = _⟩ := art_mapH_mem_of_isClosed h ha (J.map T.art.toMonoidHom)
      (c.isCompact.image T.art.continuous).isClosed fun w a b => by
        rw [← Fld.Lev.prime_mem_primes, Fld.Lev.mem_primes] at a b
        generalize F.prime w = u at a b ⊢
        refine ⟨u.place, (F.prime_place u).symm, fun g hg => ⟨T.loc u.place g,
          ⟨(T.levelNormHom_loc S le_rfl a g.2).trans (S.loc_of_not_mem b), Subgroup.mem_iInf.2 fun v => ?_⟩, T.artin_loc a g (Place.I_le_D _ hg)⟩⟩
        change T.proj v (T.loc (chosenPlaceAbove₃ u).w g) ∈ inert v.1
        rw [Ov.loc_eq]
        rcases eq_or_ne v.1 u with rfl | ne
        · rw [T.proj_incl]; exact mem_inert.2 ⟨g, hg, rfl⟩
        · rw [T.proj_incl_of_ne ne]; exact one_mem _
    refine ⟨S.mapH T le_rfl a / j, T.mem_U.2 (by simp [e]), ?_, fun v hv => ?_⟩
    · rw [map_div, j1, div_one, S.levelNormHom_levelNormHom T S le_rfl le_rfl fun _ m => h m.1, S.levelNormHom_self]; rfl
    · rw [map_div, proj_mapH_of_notMem v hv]
      exact div_mem (one_mem _) (Subgroup.mem_iInf.1 j2 v)
  have x := rel_kummer_of_mem_U chosenPlaceAbove₃ t hb
  refine ⟨b, hb, e, (Rel.kum_eq_of_rel (r := chosenPlaceAbove₃) s ⟨lower x.1 fun w m n => ?_, fun v => ?_⟩ ha).symm, fun v hv => ?_⟩
  · rw [← Fld.Lev.prime_mem_primes] at m n
    generalize F.prime w = v at m n ⊢
    rw [S.mem_primes] at n
    refine ⟨v.place, (F.prime_place v).symm, unr_of_orth (fun e => n (S.isLevel.pPlaces_subset e))
      (Z1_anti le_top (mu_p (F := F) ▸ x.1.1)) fun u hu z => ?_⟩
    obtain ⟨χ, c, k⟩ := (chosenPlaceAbove₃ v).exists_additiveCharacter_comp_lc hu
    obtain ⟨g, hg, l⟩ := mem_inert.1 (i ⟨v, m⟩ n)
    exact (localPairing_congr k _).trans (neg_eq_zero.1 (((x.2 ⟨v, m⟩).2 χ c).symm.trans
      ((congrArg χ l.symm).trans ((k g (Place.I_le_D _ hg)).symm.trans (z g hg)))))
  · have m := T.mem_primes.2 (h (S.mem_primes.1 v.2))
    rw [← e, proj_mapH v m]; exact x.2 ⟨v, m⟩
  · obtain ⟨g, hg, l⟩ := mem_inert.1 (i v hv)
    exact ⟨g, hg, by rw [part_single, ← l, ← Ov.loc_eq]⟩

end ArtinAllFields.BaseChange₃.UnitsAndCharacters
