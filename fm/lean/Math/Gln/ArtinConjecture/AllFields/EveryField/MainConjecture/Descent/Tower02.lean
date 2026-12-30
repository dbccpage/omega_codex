import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Removal
import Gln.ArtinConjecture.AllFields.Lifts.Tori.LocalTorsion
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.LocalAbelianLifts
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.LocallyConstantCochains
noncomputable section
namespace ArtinAllFields.EF.MC.FlagPathCongruence
open ArtinSoluble Gal Gal.Framed Filter ArtinSoluble.CA Subgroup
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K F : Fld E} {n : ℕ} {R G G' H : Type} [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] [Group G] [Group G'] [Monoid H] {v : F.Prime}

theorem dec_mem (x : Dec v →* G) (lc : IsLocallyConstant x) (U : Subgroup G) (hI : ∀ g : Dec v, g.1.1 ∈ v.place.I → x g ∈ U) (hφ : x ⟨_, frob_mem v⟩ ∈ U) (g) : x g ∈ U := by
  have : CompactSpace (Dec v) := isCompact_iff_compactSpace.1 (v.place.isClosed_D.preimage continuous_subtype_val).isCompact
  obtain ⟨a, m, e⟩ := (isFrob_frob v).D_le (K := F.K) (H := (U.comap x).map (F.G.subtype.comp (Dec v).subtype))
    ((IsClosed.isCompact (s := x ⁻¹' U) ⟨lc (U : Set G)ᶜ⟩).image (continuous_subtype_val.comp continuous_subtype_val)).isClosed
    (fun g h => ⟨⟨⟨g, h.2⟩, v.place.I_le_D h.1⟩, hI _ h.1, rfl⟩) ⟨_, hφ, rfl⟩ ⟨g.2, g.1.2⟩
  rwa [show a = g from Subtype.ext (Subtype.ext e)] at m

theorem unram_lift (pg : IsPGroup p G) {π : G →* G'} (su : Function.Surjective π) (x : Dec v →* G') (lc : IsLocallyConstant x) (hI : ∀ g : Dec v, g.1.1 ∈ v.place.I → x g = 1) :
    ∃ y : Dec v →* G, IsLocallyConstant y ∧ (∀ g, π (y g) = x g) ∧ ∀ g : Dec v, g.1.1 ∈ v.place.I → y g = 1 := by
  obtain ⟨c, e⟩ := su (x ⟨_, frob_mem v⟩)
  obtain ⟨a, ha⟩ := pg c
  obtain ⟨f, f0, f1⟩ := v.place.exists_unramChar F.K
  obtain ⟨z, hz⟩ : ∃ z : ZMod (p ^ a) →+ Additive G, z 1 = .ofMul c :=
    ⟨ZMod.lift _ ⟨zmultiplesHom _ (.ofMul c), (zpow_natCast c _).trans ha⟩, by rw [← Int.cast_one, ZMod.lift_coe]; simp⟩
  let i : Dec v →ₜ* ↥(v.place.D ⊓ F.G) := ⟨.mk' (fun g => ⟨g.1, g.2, g.1.2⟩) fun _ _ => rfl, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let u := (Pres.red p a).comp (f.comp i)
  let y := z.toMultiplicativeLeft.comp u.toMonoidHom
  have hy (g) : y g = z.toMultiplicativeLeft (Pres.red p a (f (i g))) := rfl
  have ly : IsLocallyConstant y := ((IsLocallyConstant.iff_continuous _).2 u.continuous).comp z.toMultiplicativeLeft
  have uy (g : Dec v) (h : g.1.1 ∈ v.place.I) : y g = 1 := by rw [hy, f0 (i g) h, map_one, map_one]
  refine ⟨y, ly, dec_mem (y.prod x) (ly.prodMk lc) ((π.comp (MonoidHom.fst G G')).eqLocus (MonoidHom.snd G G')) (fun g h => ?_) ?_, uy⟩ <;> change π (y _) = x _
  · rw [uy g h, hI g h, map_one]
  · rw [hy, f1 (i _) (isFrob_frob v), Pres.red_ofAdd, ← e]; simp [hz]

theorem tame_pow (t : ¬ Wild v) (fx : v.place.IsFixed) {S : F.Lev} (m : v.place ∈ S) {g : F.G} (hg : ↑g ∈ v.place.I) : ∃ k : ℤ, ∀ (G : Type) [Group G] [Finite G],
    IsPGroup p G → ∀ x : F.G →* G, IsLocallyConstant x → (∀ g : F.G, ↑g ∈ v.place.I → x g ∈ center G) → x g = x (tau v) ^ k := by
  have d : ¬ v.place.IsDeep F.G := fun h => h.1 fx
  have τ := (isTau_tau t).1
  obtain ⟨k, e⟩ := (GaloisLifts.LocalTorusTorsion.tor_tau m t d τ).le (GaloisLifts.LocalTorusTorsion.inertia_mem m t d ⟨hg, g.2⟩)
  refine ⟨k, fun G _ _ pg x lc ce => ?_⟩
  let a : v.D := ⟨tau v, v.place.I_le_D τ.1.1, τ.1.2⟩
  let b : v.D := ⟨g, v.place.I_le_D hg, g.2⟩
  have : toCl v.D .univ (a ^ k) = toCl v.D .univ b := by
    rw [map_zpow, ← cl_coe, ← cl_coe]
    simpa only [S.loc_place, map_zpow, S.proj_incl ⟨v, S.mem_primes.2 m⟩] using congrArg (S.proj ⟨v, S.mem_primes.2 m⟩) e
  have cm (c : G) (h : x (frob v) * c = c * x (frob v)) (g : Dec v) : x g * c = c * x g := mem_centralizer_singleton_iff.1 <|
    dec_mem (x.comp (Dec v).subtype) (lc.comp_continuous continuous_subtype_val) _ (fun g h => center_le_centralizer _ (ce _ h)) (mem_centralizer_singleton_iff.2 h) g
  let y : v.D →* G := x.comp (inclusion inf_le_right)
  have := mem_sInf.1 (QuotientGroup.eq.1 this) y.ker ⟨(lc.comp_continuous (continuous_inclusion (inf_le_right : v.D ≤ F.G))).isOpen_fiber 1,
    commutator_le.2 fun a _ b _ => by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact cm _ (cm _ rfl ⟨⟨b, b.2.2⟩, b.2.1⟩).symm ⟨⟨a, a.2.2⟩, a.2.1⟩,
    pg.exists_card_eq.imp fun _ e g => by rw [MonoidHom.mem_ker, map_pow, ← e, pow_card_eq_one'], fun _ h => (h trivial).elim⟩
  exact (y.eq_iff.2 this).trans (map_zpow y a k)

variable (P : Rep p n R) (𝔞 : Ideal R) (A : Set (Place p))

structure IsSol (φ : G →* H) (r : K.G →* G) (l : Place p → K.G →* G) (le : F ≤ K) (x : F.G →* G) : Prop where
  clean : Clean P 𝔞 A F
  q : F.q = K.q
  lc : IsLocallyConstant x
  unr : ∀ g ∈ inertiaOff F.G (pPlaces p), x g = 1
  red : ∀ g, φ (x g) = φ (r (Fld.res le g))
  conj : ∀ w ∈ pPlaces p, ∃ c, ∀ g : F.G, ↑g ∈ w.D → x g = c * l w (Fld.res le g) * c⁻¹
  im : ∀ g, K.ε g = 1 → ∃ h, F.ε h = 1 ∧ x h = r g

variable {P 𝔞 A} {S : K.Lev} (hS : ∀ w ∈ S, w.IsFixed) (keep : 𝔾 p) [Finite G] (pg : IsPGroup p G) {r : K.G →* G} {l : Place p → K.G →* G}
  (ll : ∀ w, IsLocallyConstant (l w)) (st : ∀ g ∈ K.G, ∀ w, l (g • w) = l w)
include hS pg ll st

theorem IsSol.step {π : G →* G'} (su : Function.Surjective π) (ce : π.ker ≤ center G) (ex : ∀ z ∈ π.ker, z ^ p = 1) {φ : G' →* H} {le : F ≤ K} {x}
    (h : IsSol P 𝔞 A φ (π.comp r) (fun w => π.comp (l w)) le x) : Purges keep S.setᶜ (fun F => ∃ (le : F ≤ K) (x : _), IsSol P 𝔞 A (φ.comp π) r l le x) F := by
  have (v : F.Prime) : ∃ y : Dec v →* G, IsLocallyConstant y ∧ (∀ g, π (y g) = x g) ∧ (¬ Wild v → ∀ g : Dec v, g.1.1 ∈ v.place.I → y g = 1) ∧
      (Wild v → ∃ c, ∀ g, y g = c * l v.place (Fld.res le g) * c⁻¹) := by
    by_cases w : Wild v
    · obtain ⟨c, e⟩ := su.exists.1 (h.conj _ w)
      exact ⟨.mk' (fun g => c * l v.place (Fld.res le g) * c⁻¹) (by simp), ((ll _).comp_continuous ((continuous_inclusion le).comp continuous_subtype_val)).comp (c * · * c⁻¹),
        fun g => by simp [e g g.2], fun k => (k w).elim, fun _ => ⟨c, fun _ => rfl⟩⟩
    · obtain ⟨y, a, b, c⟩ := unram_lift pg su (x.comp (Dec v).subtype) (h.lc.comp_continuous continuous_subtype_val) fun g m => h.unr _ ⟨_, w, m⟩
      exact ⟨y, a, b, fun _ => c, fun k => (w k).elim⟩
  choose y y1 y2 y3 y4 using this
  obtain ⟨T, z, md, lz, rfl, uz, loc, gen⟩ := MC.exists_lift (S := S.above le) h.clean.fixed hS pg su ce h.lc (fun g m => h.unr g (inertiaOff_anti S.isLevel.2 m))
    (fun v => y v) (fun v => y1 v) fun v => y2 v
  refine .step ⟨pPlaces p ∪ T.set \ S.set, (isLevel_pPlaces _).union (T.isLevel.1.diff (S.above le).isLevel.1.1)⟩ T 0
    ⟨fun w m => m.elim (T.isLevel.2 ·) (·.1), md.fixed⟩ (fun w m => (m.1.resolve_left m.2).2) (zero_mem _) (fun _ => rfl) fun F' ψ M => .done ?_
  have ε1 {T : F.Lev} {u} (m : u ∈ inertiaOff F.G T.set) : F.ε u = 1 := m.elim fun _ k => Place.eps_eq_one_of_mem_I (fun m => k.1 (T.isLevel.2 m)) k.2
  have onto (g : F.G) : ∃ g' : F'.G, F'.ε g' = F.ε g ∧ z (Fld.res M.le g') = z g := by
    obtain ⟨u, m, k⟩ := M.onto g
    exact ⟨⟨_, k⟩, show F.ε (g * u) = _ by simp [ε1 m], show z (g * u) = _ by simp [uz u m]⟩
  have mv (w : Place p) : ∃ (a : F.G) (v : F.Prime), w = a.1 • v.place := ⟨⟨_, F.mover_mem w⟩⁻¹, _, eq_inv_smul_iff.2 (F.mover_smul w)⟩
  refine ⟨M.le.trans le, z.comp (Fld.res M.le), h.clean.split (M.pExt h.clean.fixed) fun w m g k => (M.ker ⟨g, k.2⟩).2 (M.wild w m _ k.1), .trans ?_ h.q,
    lz.comp_continuous (continuous_inclusion M.le), ?_, fun g => h.red (Fld.res M.le g), fun w m => ?_, fun g e => ?_⟩
  · refine congrArg (p ^ sSup ·) (Set.ext fun k => ⟨fun d g m => ?_, fun d g m => d g (M.le m)⟩)
    obtain ⟨g', e : eps p g' = eps p g, -⟩ := onto ⟨g, m⟩
    exact e ▸ d _ g'.2
  · rintro g ⟨w, t, i⟩
    obtain ⟨a, v, rfl⟩ := mv w
    rw [(isLevel_pPlaces F.G).1.1.smul_mem_iff a.2] at t
    obtain ⟨Z, -, hψ⟩ := M.level
    let χ : F.G →* Multiplicative (ZMod p) := .mk' (fun g => .ofAdd (ψ g)) hψ.1
    suffices ∀ g : F.G, ↑g ∈ v.place.I → χ g = 1 → z g = 1 by
      simpa [mul_eq_one_iff_eq_inv] using this (a⁻¹ * Fld.res M.le g * a) (Place.mem_I_smul.1 i) (by simpa using show χ (Fld.res M.le g) = 1 from (M.ker _).1 g.2)
    intro g i e
    by_cases s : v.place ∈ S
    · exact (loc ⟨v, (Fld.Lev.mem_primes _).2 s⟩ ⟨g, v.place.I_le_D i⟩).trans (y3 v t _ i)
    by_cases m : v.place ∈ T; swap
    · exact uz g ⟨_, m, i⟩
    have hχ {g : F.G} (i : ↑g ∈ v.place.I) : ∃ k : ℤ, ψ g = k • ψ (tau v) ∧ z g = z (tau v) ^ k := (tame_pow t (md.fixed _ m) m i).imp fun k H =>
      ⟨H _ (.of_card (n := 1) (by simp)) χ ((IsLocallyConstant.iff_continuous ψ).2 (Z.mem_homs_zmod.1 hψ).2.1) fun _ _ => mem_center_iff.2 fun _ => mul_comm _ _,
        H _ pg z lz fun g i => ce (h.unr g ⟨_, t, i⟩)⟩
    obtain ⟨b, ib, nb⟩ := M.ram v.place ⟨.inr ⟨m, s⟩, t⟩
    obtain ⟨⟨k, e1, e2⟩, k', e3, -⟩ := And.intro (hχ i) (hχ ib)
    rw [zsmul_eq_mul] at e1 e3
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 ((mul_eq_zero.1 (e1.symm.trans e)).resolve_right (right_ne_zero_of_mul (e3 ▸ nb)))
    rw [e2, zpow_mul, zpow_natCast, ex (z _) (h.unr _ ⟨_, t, (isTau_tau t).1.1.1⟩), one_zpow]
  · obtain ⟨a, v, rfl⟩ := mv w
    rw [(isLevel_pPlaces F.G).1.1.smul_mem_iff a.2] at m
    obtain ⟨c, e⟩ := y4 v m
    refine ⟨z a * c * (l v.place (Fld.res le a))⁻¹, fun g d => ?_⟩
    have := congrArg (z a * · * (z a)⁻¹) ((loc ⟨v, Wild.mem m _⟩ ⟨a⁻¹ * Fld.res M.le g * a, Place.mem_D_smul.1 d⟩).trans (e _))
    rw [st _ (le a.2), show Fld.res (M.le.trans le) g = Fld.res le (Fld.res M.le g) from rfl]
    simpa [mul_assoc] using this
  · obtain ⟨a, ea, k⟩ := h.im g e
    obtain ⟨b, eb : F.ε b = 1, k⟩ := (closure_le (F.ε.ker.map z)).2 (Set.image_mono fun u m => ε1 m) (gen (π.eq_iff.1 k.symm))
    exact (onto (a * b)).imp fun _ o => ⟨by simp [o.1, ea, eb], o.2.trans (by simp [k])⟩

theorem tower (c : Clean P 𝔞 A K) (lr : IsLocallyConstant r) (ur : ∀ g ∈ inertiaOff K.G (pPlaces p), r g = 1) (φ : G →* H)
    (e : ∀ w ∈ pPlaces p, ∀ g : K.G, ↑g ∈ w.D → φ (r g) = φ (l w g)) : Purges keep S.setᶜ (fun F => ∃ (le : F ≤ K) (x : _), IsSol P 𝔞 A φ r l le x) K := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with | _ k ih
  by_cases inj : φ.ker = ⊥
  · exact .done ⟨le_rfl, r, c, rfl, lr, ur, fun _ => rfl, fun w m => ⟨1, fun g d => by rw [inv_one, mul_one, one_mul]; exact φ.ker_eq_bot_iff.1 inj (e w m g d)⟩, fun g e => ⟨g, e, rfl⟩⟩
  have dv {U : Subgroup G} (h : U ≠ ⊥) : p ∣ Nat.card U := (pg.to_subgroup U).card_eq_or_dvd.resolve_left (card_eq_one.not.2 h)
  obtain ⟨a, ha, ne⟩ := (pg.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point φ.ker (dv inj) (a := 1) fun g => smul_one g
  obtain ⟨z, o⟩ := exists_prime_orderOf_dvd_card' p (dv (U := φ.ker ⊓ center G) fun e => ne (Subtype.ext (Eq.symm
    (e.le ⟨a.2, mem_center_iff.2 fun g => mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (ha (ConjAct.toConjAct g)))⟩))))
  obtain ⟨Z, le, o⟩ : ∃ Z ≤ φ.ker ⊓ center G, Nat.card Z = p := ⟨zpowers z.1, zpowers_le.2 z.2, by rw [Nat.card_zpowers, orderOf_coe, o]⟩
  have : Z.Normal := ⟨fun z m g => by rwa [mem_center_iff.1 (le m).2 g, mul_inv_cancel_right]⟩
  let π := QuotientGroup.mk' Z
  refine (ih _ ?_ (r := π.comp r) (l := fun w => π.comp (l w)) (pg.to_quotient Z) (fun w => (ll w).comp π) (fun g m w => by rw [st g m]) (lr.comp π)
    (fun g m => by simp [ur g m]) (QuotientGroup.lift Z φ (le.trans inf_le_left)) e rfl).bind c.fixed le_rfl fun F _ ⟨_, x, h⟩ => ?_
  · rw [← hn, card_eq_card_quotient_mul_card_subgroup Z, o]
    exact lt_mul_of_one_lt_right Nat.card_pos (Fact.out : p.Prime).one_lt
  refine h.step hS keep pg ll st (QuotientGroup.mk'_surjective Z) ?_ ?_ <;> rw [QuotientGroup.ker_mk']
  exacts [le.trans inf_le_right, fun z m => o ▸ congrArg Subtype.val (pow_card_eq_one' (x := (⟨z, m⟩ : Z)))]

end ArtinAllFields.EF.MC.FlagPathCongruence
