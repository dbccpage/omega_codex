import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerTransfer.KummerClassNorm

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.KummerDualityUnramified
open ArtinSoluble ArtinSoluble.DiscreteCohomology Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev}

theorem pmul_eps (g : F.G) (a : ZMod p) : pmul (eps p g : ℤ_[p]) a = a := by
  rw [pmul_eq_of_cast (n := 1) (k := 1) (fun a => by rw [pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]), one_smul]
  rw [Nat.cast_one, ← sub_eq_zero, ← map_one (PadicInt.toZModPow (p := p) 1), ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton]
  exact F.mu g g.2

theorem isDual_mul (F : Fld E) :
    Dual.IsDual (1 : Representation ℤ F.G (ZMod p)) (1 : Representation ℤ F.G (ZMod p)) (AddMonoidHom.mul (R := ZMod p)) := by
  have t : IsTorsionKilledByPow p (ZMod p) := ⟨1, fun a => by rw [pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  have fin : IsFin p (1 : Representation ℤ F.G (ZMod p)) := ⟨inferInstance, fun _ => ⟨default, fun _ _ => rfl⟩, t⟩
  exact ⟨⟨t, fun g x y => (pmul_eps g _).symm⟩, fin, fin, inferInstance,
    fun x h => by simpa using h 1, fun y h => by simpa using h 1⟩

theorem unram_of_cup {w : Place p} (hw : w ∉ pPlaces p) {χ θ : F.G → ZMod p}
    (hχ : χ ∈ Z1 (1 : Representation ℤ F.G (ZMod p)) w.D) (hθ : θ ∈ Z1 (1 : Representation ℤ F.G (ZMod p)) w.D)
    (u : ∀ g : F.G, (g : 𝔾 p) ∈ w.I → χ g = 0) {φ : F.G} (hφ : (φ : 𝔾 p) ∈ w.D) (h1 : χ φ = 1)
    (h0 : cup w χ θ = 0) : ∀ g : F.G, (g : 𝔾 p) ∈ w.I → θ g = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨g₀, hg₀, hg⟩ := hne
  have hB := isDual_mul F
  set Z := Z1 (1 : Representation ℤ F.G (ZMod p)) w.D
  let P : Z →+ ZMod p := .mk' (fun y => Dual.pair w AddMonoidHom.mul χ y.1)
    fun a b => Dual.pair_add_right hB.toIsPairing hχ a.2 b.2
  have hP1 : P ⟨χ, hχ⟩ = 0 := Dual.pair_eq_zero_of_unram hB.toIsPairing hw hχ hχ u u
  have hP2 : P ⟨θ, hθ⟩ = 0 := h0
  let comb : ZMod p × ZMod p → Z := fun ab => ab.1.val • ⟨χ, hχ⟩ + ab.2.val • ⟨θ, hθ⟩
  have comb_apply : ∀ ab x, (comb ab).1 x = ab.1 * χ x + ab.2 * θ x := fun ab x => by
    show ab.1.val • χ x + ab.2.val • θ x = _
    rw [nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  let Φ : ZMod p × ZMod p → {h // h ∈ Z ∧ ∀ g : F.G, (g : 𝔾 p) ∉ w.D → h g = 0} := fun ab =>
    ⟨fun x => if (x : 𝔾 p) ∈ w.D then (comb ab).1 x else 0, by
      refine ⟨⟨(comb ab).2.1.imp fun U hU a v ha hv hu => ?_, fun a b ha hb => ?_⟩, fun g hg => if_neg hg⟩
      · beta_reduce
        rw [if_pos (show ((a * v : F.G) : 𝔾 p) ∈ w.D from w.D.mul_mem ha hv), if_pos ha, hU a v ha hv hu]
      · beta_reduce
        rw [if_pos (show ((a * b : F.G) : 𝔾 p) ∈ w.D from w.D.mul_mem ha hb), if_pos ha, if_pos hb, (comb ab).2.2 a b ha hb]⟩
  have inj : Function.Injective Φ := fun ab cd e => by
    have k : ∀ x : F.G, (x : 𝔾 p) ∈ w.D → ab.1 * χ x + ab.2 * θ x = cd.1 * χ x + cd.2 * θ x := fun x hx => by
      have := congrFun (congrArg Subtype.val e) x
      simpa only [Φ, if_pos hx, comb_apply] using this
    have k0 := k g₀ (w.I_le_D hg₀)
    rw [u g₀ hg₀, mul_zero, mul_zero, zero_add, zero_add] at k0
    have e2 : ab.2 = cd.2 := mul_right_cancel₀ hg k0
    have k1 := k φ hφ
    rw [h1, e2, mul_one, mul_one, add_left_inj] at k1
    exact Prod.ext k1 e2
  have hc := Dual.card_Z1_local_euler_characteristic hB w
  have z0 : Nat.card (Z0 (1 : Representation ℤ F.G (ZMod p)) w.D) = p := by
    refine (Nat.card_congr (Equiv.subtypeUnivEquiv fun m => ?_)).trans (Nat.card_zmod p)
    exact fun g _ => rfl
  rw [z0, Dual.pDeg, if_neg hw, add_zero, pow_one, Nat.card_zmod] at hc
  have : Finite {h // h ∈ Z ∧ ∀ g : F.G, (g : 𝔾 p) ∉ w.D → h g = 0} :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact mul_ne_zero (NeZero.ne p) (NeZero.ne p))
  have bij := inj.bijective_of_nat_card_le (by rw [hc, Nat.card_prod, Nat.card_zmod])
  obtain ⟨m, hm⟩ := Dual.mem_B1_of_pair hB hχ fun h' hh' => by
    let hr : F.G → ZMod p := fun x => if (x : 𝔾 p) ∈ w.D then h' x else 0
    have mr : hr ∈ Z ∧ ∀ g : F.G, (g : 𝔾 p) ∉ w.D → hr g = 0 := by
      refine ⟨⟨hh'.1.imp fun U hU a v ha hv hu => ?_, fun a b ha hb => ?_⟩, fun g hg => if_neg hg⟩
      · simp only [hr]; rw [if_pos (show ((a * v : F.G) : 𝔾 p) ∈ w.D from w.D.mul_mem ha hv), if_pos ha, hU a v ha hv hu]
      · simp only [hr]; rw [if_pos (show ((a * b : F.G) : 𝔾 p) ∈ w.D from w.D.mul_mem ha hb), if_pos ha, if_pos hb, hh'.2 a b ha hb]
    obtain ⟨ab, hab⟩ := bij.2 ⟨hr, mr⟩
    have eq : ∀ x : F.G, (x : 𝔾 p) ∈ w.D → (comb ab).1 x = h' x := fun x hx => by
      have := congrFun (congrArg Subtype.val hab) x
      simpa only [Φ, hr, if_pos hx] using this
    have : Dual.pair w AddMonoidHom.mul χ h' = P (comb ab) := Dual.inv_congr fun a b ha hb => by
      simp only [cupOneOne, eq a ha, eq (a * b) (w.D.mul_mem ha hb)]
    rw [this, map_add, map_nsmul, map_nsmul, hP1, hP2, smul_zero, smul_zero, add_zero]
  have := hm φ hφ
  rw [h1] at this
  exact one_ne_zero (this.trans (sub_self m))

theorem kummer_norm_unramified (le : F' ≤ F) (hT : S.HasSplitArtinAndInjectiveUnits) (hT' : (S.above le).HasSplitArtinAndInjectiveUnits) {w : Place p} (hm : w ∈ S) (hp : w ∉ pPlaces p)
    {a : (S.above le).H} (ha : a ∈ (S.above le).U)
    (h0 : ∀ g ∈ F.G, ∀ x : F'.G, (x : 𝔾 p) ∈ (g • w).I → (S.above le).kummerClass a x = 0) :
    ∀ x : F.G, (x : 𝔾 p) ∈ w.I → S.kummerClass ((S.above le).mapH S le a) x = 0 := by
  obtain ⟨c, hc⟩ := exists_sign_reciprocity_cup_kummerClass E
  set b := (S.above le).mapH S le a with hb_def
  have hb : b ∈ S.U := by
    rw [Lev.mem_U, (S.above le).art_mapH_eq_map_art S le rfl, (S.above le).mem_U.1 ha, map_one]
  let v : S.primes := ⟨F.prime w, S.prime_mem_primes.2 hm⟩
  obtain ⟨f, hfI, hfφ⟩ := Place.exists_unramChar F.K v.1.place
  let f1 : v.1.H →* Multiplicative ℤ_[p] := QuotientGroup.lift (clKer v.1.D Set.univ) f.toMonoidHom fun g hg =>
    IsFiniteZpModule.eq_one (g := f g) fun U => clKer_le_comap_open f U (IsFiniteZpModule.exists_pow_mem U)
      (fun w hw => (hw (Set.mem_univ w)).elim) hg
  let χ : S.H →* Multiplicative (ZMod p) :=
    ((PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp f1).comp (S.proj v).toMonoidHom
  have hval : ∀ x : ↥(v.1.place.D ⊓ F.G), (χ (S.loc v.1.place x)).toAdd = PadicInt.toZMod (f x).toAdd := fun x => by
    have h2 : S.proj v (S.loc v.1.place x) = cl v.1.D Set.univ (x : 𝔾 p) := by rw [S.loc_place, S.proj_incl]
    show PadicInt.toZMod (f1 (S.proj v (S.loc v.1.place x))).toAdd = _
    rw [h2, cl_coe]; rfl
  have hv : v.1.place = F.mover w • w := (F.mover_smul w).symm
  have hmG := F.mover_mem w
  have hvS : v.1.place ∈ S := S.mem_primes.1 v.2
  have hvp : v.1.place ∉ pPlaces p := by rw [hv]; exact fun h => hp (Place.smul_mem_pPlaces.1 h)
  have hadd : ∀ (L : Fld E) (lL : L ≤ F) (w : Place p) (x y : L.G), (x : 𝔾 p) ∈ w.D → (y : 𝔾 p) ∈ w.D →
      (χ (S.loc w ((x * y : L.G) : 𝔾 p))).toAdd = (χ (S.loc w x)).toAdd + (χ (S.loc w y)).toAdd := fun L lL w x y hx hy => by
    rw [Subgroup.coe_mul, S.loc_mul ⟨hx, lL x.2⟩ ⟨hy, lL y.2⟩, map_mul, toAdd_mul]
  have hcont : ∀ (L : Fld E) (lL : L ≤ F) (w : Place p),
      Continuous fun x : ↥(w.D ⊓ L.G) => (χ (S.loc w (x : 𝔾 p))).toAdd := fun L lL w => by
    have c1 : Continuous f1 := f.continuous.quotient_lift _
    exact continuous_toZMod.comp (continuous_toAdd.comp (c1.comp ((S.proj v).continuous.comp
      (S.continuous_loc.comp (continuous_inclusion (inf_le_inf_left w.D lL))))))
  have hz : ∀ (L : Fld E) (lL : L ≤ F) (w : Place p),
      (fun x : L.G => (χ (S.loc w (x : 𝔾 p))).toAdd) ∈ Z1 (1 : Representation ℤ L.G (ZMod p)) w.D := fun L lL w =>
    ⟨smoothOn_of_continuous (hcont L lL w) (hadd L lL w), fun a b x y => hadd L lL w a b x y⟩
  have hzh : ∀ {L : Fld E} {T : L.Lev} {η : L.G → ZMod p} (w : Place p), η ∈ T.homs (ZMod p) →
      η ∈ Z1 (1 : Representation ℤ L.G (ZMod p)) w.D := fun {L T η} w h =>
    ⟨smoothOn_of_continuous ((T.mem_homs_zmod.1 h).2.1.comp (by fun_prop)) (fun a b _ _ => h.1 a b), fun a b _ _ => h.1 a b⟩
  have hχI : ∀ g ∈ F.G, ∀ x : 𝔾 p, x ∈ (g • w).I → x ∈ F.G → (χ (S.loc (g • w) x)).toAdd = 0 := fun g hg x hx hxF => by
    set k := F.mover w * g⁻¹ with hk
    have hkF : k ∈ F.G := F.G.mul_mem hmG (F.G.inv_mem hg)
    have hkw : k • g • w = v.1.place := by rw [hk, mul_smul, inv_smul_smul, hv]
    have hkI : k * x * k⁻¹ ∈ v.1.place.I := by rw [← hkw]; exact Place.conj_mem_I_smul.2 hx
    rw [← S.loc_smul (w := g • w) (a := x) hkF, hkw,
      hval ⟨k * x * k⁻¹, Place.I_le_D _ hkI, F.G.mul_mem (F.G.mul_mem hkF hxF) (F.G.inv_mem hkF)⟩, hfI _ hkI, toAdd_one, map_zero]
  have hkT : S.kummerClass b ∈ S.homs (ZMod p) := (isKummer_kummerClass_of_hypU hT hb).1
  have hkT' : (S.above le).kummerClass a ∈ (S.above le).homs (ZMod p) := (isKummer_kummerClass_of_hypU hT' ha).1
  have rhs : ∀ u : (S.above le).primes, (χ ((S.above le).mapH S le ((S.above le).part {u} a))).toAdd = 0 := fun u => by
    by_cases hu : F.prime u.1.place = v.1
    · obtain ⟨g, hg, eg⟩ := F.prime_eq_iff.1 hu
      have hug : F'.prime (g • w) = u.1 := by rw [eg, F'.prime_place]
      have hwT : g • w ∈ S.above le := (S.smul_mem_iff hg).2 hm
      have h1 := hc F' (S.above le) hT' a ha (χ.comp ((S.above le).mapH S le).toMonoidHom) u (g • w) hug
      have hfun : (fun x : F'.G => ((χ.comp ((S.above le).mapH S le).toMonoidHom) ((S.above le).loc (g • w) x)).toAdd)
          = fun x : F'.G => (χ (S.loc (g • w) x)).toAdd :=
        funext fun x => congrArg (fun y => (χ y).toAdd) ((S.above le).levelNormHom_loc S le hwT x.2)
      rw [hfun] at h1
      refine h1.trans (mul_eq_zero_of_right _ ?_)
      exact Dual.pair_eq_zero_of_unram (isDual_mul F').toIsPairing (fun h => hp (Place.smul_mem_pPlaces.1 h)) (hz F' le _)
        (hzh _ hkT') (fun x hx => hχI g hg x hx (le x.2)) (h0 g hg)
    · obtain ⟨x, hx, hxu⟩ : ∃ x ∈ u.1.place.D ⊓ F'.G, (S.above le).proj u a = cl u.1.D Set.univ x := by
        obtain ⟨x, hx⟩ := toCl_surjective _ _ ((S.above le).proj u a)
        exact ⟨x, x.2, hx.symm.trans (cl_coe x).symm⟩
      have hq : (S.above le).part {u} a = (S.above le).loc u.1.place x := (S.above le).ext_proj fun i => by
        rw [(S.above le).proj_part, (S.above le).loc_place, ← hxu]
        by_cases hi : i = u
        · subst hi; rw [if_pos (Set.mem_singleton _), (S.above le).proj_incl]
        · rw [if_neg (show i ∉ ({u} : Set _) from hi), (S.above le).proj_incl_of_ne (Subtype.coe_ne_coe.2 hi)]
      rw [hq, (S.above le).levelNormHom_loc S le ((S.above le).mem_primes.1 u.2) hx.2]
      have : S.proj v (S.loc u.1.place x) = 1 := S.proj_incl_of_ne (Ne.symm hu) _
      show PadicInt.toZMod (f1 (S.proj v (S.loc u.1.place x))).toAdd = 0
      rw [this, map_one, toAdd_one, map_zero]
  have hprod : a = ∏ u : (S.above le).primes, (S.above le).part {u} a := (S.above le).ext_proj fun i => by
    rw [map_prod, Fintype.prod_eq_single i fun u ne => ((S.above le).proj_part {u} i a).trans (if_neg fun h => ne h.symm)]
    exact (((S.above le).proj_part {i} i a).trans (if_pos rfl)).symm
  have hsum : (χ b).toAdd = 0 := by
    rw [hb_def, congrArg ((S.above le).mapH S le) hprod, map_prod, map_prod, toAdd_prod]
    exact Finset.sum_eq_zero fun u _ => rhs u
  have hpart : χ (S.part {v} b) = χ b := by
    show Multiplicative.ofAdd (PadicInt.toZMod (f1 (S.proj v (S.part {v} b))).toAdd) =
      Multiplicative.ofAdd (PadicInt.toZMod (f1 (S.proj v b)).toAdd)
    rw [S.proj_part, if_pos (Set.mem_singleton v)]
  have lhs := hc F S hT b hb χ v v.1.place (F.prime_place v.1)
  rw [hpart, hsum] at lhs
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob F.K v.1.place
  have main := unram_of_cup hvp (χ := fun x : F.G => (χ (S.loc v.1.place x)).toAdd) (θ := S.kummerClass b) (hz F le_rfl _) (hzh _ hkT)
    (fun x hx => by rw [hval ⟨x, Place.I_le_D _ hx, x.2⟩, hfI _ hx, toAdd_one, map_zero])
    (φ := ⟨φ, hφ.1⟩) hφ.mem_D (by rw [hval ⟨φ, hφ.mem_D, hφ.1⟩, hfφ ⟨φ, hφ.mem_D, hφ.1⟩ hφ, toAdd_ofAdd, map_one])
    ((mul_eq_zero.1 lhs.symm).resolve_left c.ne_zero)
  intro x hx
  have := main (⟨F.mover w, hmG⟩ * x * ⟨F.mover w, hmG⟩⁻¹) (by rw [hv]; exact Place.conj_mem_I_smul.2 hx)
  rw [hkT.1, hkT.1, add_right_comm, ← hkT.1, mul_inv_cancel] at this
  have z : S.kummerClass b 1 = 0 := by simpa using hkT.1 1 1
  rwa [z, zero_add] at this

end ArtinAllFieldsProofs.KummerDualityUnramified
