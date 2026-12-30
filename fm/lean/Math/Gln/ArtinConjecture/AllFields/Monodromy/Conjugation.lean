import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
noncomputable section
namespace ArtinAllFields.Fld.Lev
open ArtinSoluble Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {S' : F'.Lev} {N : ℕ} {O R : Type}
  [CommRing O] [PComplete p O] [CommRing R] {g : 𝔾 p}

namespace LevelConjugation₄
def D (μ : S.Λ) (f : F.G → ℤ_[p]) : S.Λ := S.int ((Pt.univ ℤ_[p] S.LevelClassGroup).taylor μ) f

theorem D_mul {ι : Type} [Fintype ι] (μ ν : S.Λ) {f} (hf : S.IsFn f) (u v : ι → F.G → ℤ_[p]) (hu : ∀ i, S.IsFn (u i) ∧ S.IsFn (v i))
    (h : ∀ a b, PadicInt.toZMod (f (a * b)) = PadicInt.toZMod (∑ i, u i a * v i b)) (x : S.Λ →+* R) (hp : (p : R) = 0) :
    x (D (μ * ν) f) = ∑ i, x (D μ (u i)) * x (D ν (v i)) := by
  simpa only [D, map_natCast, hp, zero_dvd_iff, map_sub, sub_eq_zero, map_sum, map_mul] using map_dvd x
    (hf.dvd_int_mul ((Pt.univ ℤ_[p] S.LevelClassGroup).taylor μ) ((Pt.univ ℤ_[p] S.LevelClassGroup).taylor ν) u v p hu fun a b => Sd.p_dvd (by rw [map_sub, h, sub_self]))

theorem D_one (μ : S.Λ) : D μ 1 = μ := (int_one _).trans (Pt.aug_taylor _ μ)

theorem push_D (c : S'.LevelClassGroup →ₜ* S.LevelClassGroup) {r : F'.G → F.G} (e : ∀ a, c (S'.toCl a) = S.toCl (r a)) {f} (hf : S.IsFn f) (μ : S'.Λ) :
    push ℤ_[p] c (D μ (f ∘ r)) = D (push ℤ_[p] c μ) f := by
  obtain ⟨f, rfl⟩ := hf
  rw [show (f ∘ S.toCl) ∘ r = (f ∘ c) ∘ S'.toCl from funext fun a => congrArg f (e a).symm, D, D, int_comp, int_comp, ← Pt.pull_apply, Pt.taylor_pull]
  refine (map_moment _ (f.continuous.comp c.continuous) (push ℤ_[p] c).toRingHom).trans (.trans ?_ (moment_push f.continuous c _).symm)
  exact congrArg (measureIntegral · _) (RingHom.congr_fun ((Pt.univ ℤ_[p] S'.LevelClassGroup).taylor_map _) μ).symm

def LinkCondition (x : S.Λ →+* R) (μ : S.Λ) : Prop := x μ = 0 ∧ x (D μ F.dε) = 0 ∧ ∀ (a b c : R) (g : F.G),
  (∀ η ∈ S.homs ℤ_[p], a * x (D μ η) + b * x (D μ (F.dε * η)) + c * x (algebraMap ℤ_[p] S.Λ (η g)) = 0) → a = 0 ∧ b = 0

theorem isLink_iff {x : S.Λ →+* R} (hx : Function.Surjective x) {𝔭 : Ideal S.Λ} (e : ∀ a, x a = 0 ↔ a ∈ 𝔭) : S.IsLink 𝔭 ↔ S.IsZero 𝔭 ∧ LinkCondition x S.zeta := by
  simp only [LinkCondition, hx.forall, ← map_mul, ← map_add, e]
  exact ⟨fun h => ⟨h.1, h.zeta_mem, h.2, h.3⟩, fun ⟨a, _, b, c⟩ => ⟨a, b, c⟩⟩

theorem linkCondition_mul_iff [IsDomain R] (hp : (p : R) = 0) {x : S.Λ →+* R} {μ u : S.Λ} (hu : x u ≠ 0) : LinkCondition x (μ * u) ↔ LinkCondition x μ := by
  have q : (F.q : ZMod p) = 0 := by obtain ⟨n, h, e⟩ := F.q_spec; simp [e, h.ne']
  rw [LinkCondition, LinkCondition, map_mul, mul_eq_zero_iff_right hu]
  refine and_congr_right fun h0 => ?_
  have e1 : x (D (μ * u) F.dε) = x (D μ F.dε) * x u := by
    simpa [D_one, h0] using D_mul μ u isFn_dε ![F.dε, 1] ![1, F.dε] (by simp [isFn_dε, isFn_one]) (fun a b => by simp [F.dε_mul, F.ε_eq, q]) x hp
  rw [e1, mul_eq_zero_iff_right hu]
  refine and_congr_right fun h1 => ?_
  have e2 {η} (h : η ∈ S.homs ℤ_[p]) : x (D (μ * u) η) = x (D μ η) * x u := by
    simpa [D_one, h0] using D_mul μ u (isFn_of_mem h) ![η, 1] ![1, η] (by simp [isFn_of_mem h, isFn_one]) (fun a b => by simp [h.1]) x hp
  have e3 {η} (h : η ∈ S.homs ℤ_[p]) : x (D (μ * u) (F.dε * η)) = x (D μ (F.dε * η)) * x u + x (D μ η) * x (D u F.dε) := by
    simpa [D_one, h0, h1, Fin.sum_univ_four] using D_mul μ u (isFn_dε.mul (isFn_of_mem h)) ![F.dε * η, η, F.dε, 1] ![1, F.dε, η, F.dε * η]
      (by simp [Fin.forall_fin_succ, isFn_of_mem h, isFn_one, isFn_dε, IsFn.mul]) (fun a b => by simp [h.1, F.dε_mul, F.ε_eq, q, Fin.sum_univ_four]; ring) x hp
  constructor <;> intro H a b c g k
  · obtain ⟨A, B⟩ := H (a * x u - b * x (D u F.dε)) (b * x u) (c * x u ^ 2) g fun η h => by rw [e2 h, e3 h]; linear_combination x u ^ 2 * k η h
    obtain rfl := (mul_eq_zero_iff_right hu).1 B
    simpa [hu] using A
  · obtain ⟨A, B⟩ := H (a * x u + b * x (D u F.dε)) (b * x u) c g fun η h => by linear_combination k η h - a * e2 h - b * e3 h
    obtain rfl := (mul_eq_zero_iff_right hu).1 B
    simpa [hu] using A
end LevelConjugation₄

structure ConjBy (S' : F'.Lev) (S : F.Lev) (g : 𝔾 p) : Prop where
  mem : g ∈ E.E
  fld : ∀ a, g * a * g⁻¹ ∈ F.G ↔ a ∈ F'.G
  lev : ∀ w : Place p, g • w ∈ S ↔ w ∈ S'

namespace ConjBy
variable (h : S'.ConjBy S g)
include h

theorem inv : S.ConjBy S' g⁻¹ :=
  ⟨E.E.toSubgroup.inv_mem h.mem, fun a => by rw [← h.fld]; simp [mul_assoc], fun w => by rw [← h.lev, smul_inv_smul]⟩
def onG : F'.G →* F.G := ((MulAut.conj g).toMonoidHom.comp F'.G.subtype).codRestrict F.G fun a => (h.fld a).2 a.2
abbrev onCl : S'.LevelClassGroup →ₜ* S.LevelClassGroup := Cl.conj g (fun a => (h.fld a).2) fun w => (h.lev w).1
abbrev onH : S'.H →ₜ* S.H := S'.levelConjugationHom S g fun a => (h.fld a).2

theorem coe_onG (a : F'.G) : (h.onG a : 𝔾 p) = g * a * g⁻¹ := rfl
theorem onCl_toCl (a : F'.G) : h.onCl (S'.toCl a) = S.toCl (h.onG a) := rfl
theorem art_onH_eq_onCl_art (a : S'.H) : S.art (h.onH a) = h.onCl (S'.art a) := art_conjH_eq_conj_art S' S _ h.lev a
theorem onG_inv (a : F.G) : h.onG (h.inv.onG a) = a := Subtype.ext (by simp [coe_onG, mul_assoc])
theorem onCl_inv (a : S.LevelClassGroup) : h.onCl (h.inv.onCl a) = a := by rw [← S.toCl_out a, h.inv.onCl_toCl, h.onCl_toCl, h.onG_inv]
theorem onH_inv (a : S.H) : h.onH (h.inv.onH a) = a := by
  refine DFunLike.congr_fun (S.hom_ext (f := (h.onH.comp h.inv.onH).toMonoidHom) (f' := .id _) fun w hw b hb => ?_) a
  change h.onH (h.inv.onH _) = S.loc w b
  rw [levelConjugationHom_loc _ _ _ hw hb.2, levelConjugationHom_loc _ _ _ ((h.inv.lev w).2 hw) ((h.inv.fld b).2 hb.2)]; simp [mul_assoc]

theorem q_eq : F'.q = F.q := congrArg (p ^ sSup ·) <| Set.ext fun n =>
  ⟨fun k a ha => by simpa using k _ ((h.inv.fld a).2 ha), fun k a ha => by simpa using k _ ((h.fld a).2 ha)⟩
theorem dε_eq : F'.dε = F.dε ∘ h.onG := funext fun a => by
  have e : (F'.ε a : ℤ_[p]) = F.ε (h.onG a) := congrArg Units.val (show eps p a = eps p (g * a * g⁻¹) by simp)
  rw [ε_eq, ε_eq, h.q_eq] at e
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne p))) (add_left_cancel e)
theorem comp_mem_homs {η : F.G → R} (m : η ∈ S.homs R) : η ∘ h.onG ∈ S'.homs R :=
  ⟨fun a b => by simp [m.1], fun a ha => m.2 _ (conj_mem_clKer_of g (fun a => (h.fld a).2) (fun w => (h.lev w).1) a ha)⟩

theorem zeta : Associated S.zeta (push ℤ_[p] h.onCl S'.zeta) := by
  have : CA.IsCNL ℤ_[p] := {}
  have e := (C.selIdeal_eq F'.le S'.isLevel (push ℤ_[p] h.onCl).toRingHom (C.local_push _)
    (ρ := (MatRep.ofChar (C.universalChar ℤ_[p] F.G S.set)).conj g fun a => (h.fld a).2) fun a => by simp; rfl).2
  rw [Selmer.selIdeal_conj _ g h.fld (S := S.set) (S' := S'.set) (Z := S.set \ E.P) (Z' := S'.set \ E.P) h.lev
    fun w => and_congr (h.lev w) ((E.isPrimeSet_P le_rfl).stable.smul_mem_iff h.mem).not,
    ← (C.isRep_universalChar ℤ_[p] S.isLevel).span_selDet (.xi F.le S.isLevel)] at e
  exact Fitting.associated_of_span_eq e

variable {𝔭 : Ideal S.Λ} {ℓ : Fin N → Fin N → Ideal S.Λ} {𝔰 : Ideal (S.𝔸 O N)}
theorem zeta_mem : S'.zeta ∈ 𝔭.comap (push ℤ_[p] h.onCl) ↔ S.zeta ∈ 𝔭 := ⟨𝔭.mem_of_dvd h.zeta.symm.dvd, 𝔭.mem_of_dvd h.zeta.dvd⟩
theorem collides {w : Place p} : S'.Collides (𝔭.comap (push ℤ_[p] h.onCl)) w ↔ S.Collides 𝔭 (g • w) := by
  refine .trans (forall_congr' fun a => ?_) (Function.RightInverse.surjective h.onG_inv).forall.symm
  rw [coe_onG, Place.conj_mem_D_smul, Ideal.mem_comap, map_sub, map_one, push_of, h.onCl_toCl]
theorem isZero (z : S.IsZero 𝔭) : S'.IsZero (𝔭.comap (push ℤ_[p] h.onCl)) :=
  ⟨z.prime.comap _, by rw [Ideal.mem_comap, map_natCast]; exact z.p_mem, fun w hw c => z.free _ ((h.lev w).2 hw) (h.collides.1 c), h.zeta_mem.2 z.zeta_mem⟩

theorem isLink (l : S.IsLink 𝔭) : S'.IsLink (𝔭.comap (push ℤ_[p] h.onCl)) := by
  have := l.prime
  obtain ⟨u, e⟩ := h.zeta
  have k := (LevelConjugation₄.linkCondition_mul_iff (R := S.Λ ⧸ 𝔭) ((map_natCast _ p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 l.p_mem)) (u.isUnit.map _).ne_zero).2
    ((LevelConjugation₄.isLink_iff Ideal.Quotient.mk_surjective fun _ => Ideal.Quotient.eq_zero_iff_mem).1 l).2
  rw [e] at k
  have d {f f'} (hf : S.IsFn f) (e : f' = f ∘ h.onG) : push ℤ_[p] h.onCl (S'.zetaMul f') = LevelConjugation₄.D (push ℤ_[p] h.onCl S'.zeta) f :=
    e ▸ LevelConjugation₄.push_D h.onCl h.onCl_toCl hf S'.zeta
  refine ⟨h.isZero l.1, ?_, ?_⟩ <;> simp only [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem (I := 𝔭)]
  · rw [d isFn_dε h.dε_eq]; exact k.2.1
  · refine fun a b c γ H => k.2.2 _ _ (Ideal.Quotient.mk 𝔭 (push ℤ_[p] h.onCl c)) (h.onG γ) fun η m => ?_
    simpa only [map_add, map_mul, AlgHom.commutes, Function.comp_apply, d (isFn_of_mem m) rfl,
      d (f' := F'.dε * η ∘ h.onG) (isFn_dε.mul (isFn_of_mem m)) (by rw [h.dε_eq]; rfl)] using H _ (h.comp_mem_homs m)

theorem isSeed (s : S.IsSeed ℓ) : S'.IsSeed fun i j => (ℓ i j).comap (push ℤ_[p] h.onCl) := fun j hj =>
  let ⟨i, lt, l, u⟩ := s j hj; ⟨i, lt, h.isLink l, fun k hk z => u k hk (h.zeta_mem.1 z)⟩
theorem isChain (s : S.IsChain ℓ) : S'.IsChain fun i j => (ℓ i j).comap (push ℤ_[p] h.onCl) := fun i j e => h.zeta_mem.2 (s i j e)
theorem isStrict (s : S.IsStrict ℓ) : S'.IsStrict fun i j => (ℓ i j).comap (push ℤ_[p] h.onCl) := fun i j e z => s i j e (h.zeta_mem.1 z)

theorem onH_mem_U {a : S'.H} (m : a ∈ S'.U) : h.onH a ∈ S.U := by rw [mem_U, h.art_onH_eq_onCl_art, S'.mem_U.1 m, map_one]
theorem inv_onH (a : S'.H) : h.inv.onH (h.onH a) = a := by simpa only [onH, inv_inv] using h.inv.onH_inv a
theorem hasSplitArtinAndInjectiveUnits_conj (hU : S.HasSplitArtinAndInjectiveUnits) : S'.HasSplitArtinAndInjectiveUnits := by
  refine ⟨⟨h.inv.onH.comp (S.sec.comp h.inv.inv.onCl), fun c => ?_⟩, ?_⟩
  · exact (h.inv.art_onH_eq_onCl_art _).trans ((congrArg h.inv.onCl (hU.artin_section _)).trans (h.inv.onCl_inv c))
  · let f : S'.U →* S.U := (h.onH.toMonoidHom.comp S'.U.subtype).codRestrict _ fun a => h.onH_mem_U a.2
    have := hU.cyclic
    exact isCyclic_of_injective ((f.comp (CommGroup.torsion S'.U).subtype).codRestrict (CommGroup.torsion S.U) fun a => f.isOfFinOrder a.2)
      fun a b e => Subtype.ext (Subtype.ext (Function.LeftInverse.injective h.inv_onH (congrArg (·.1.1) e)))

theorem ratios (hU : S.HasSplitArtinAndInjectiveUnits) (le : S.eis O N ≤ 𝔰) :
    S'.ratios (𝔰.comap (push O (torMap N h.onH))) = fun i j => (S.ratios 𝔰 i j).comap (push ℤ_[p] h.onCl) := ratios_comap hU (h.hasSplitArtinAndInjectiveUnits_conj hU) h.art_onH_eq_onCl_art le
theorem isSeedPt (hU : S.HasSplitArtinAndInjectiveUnits) (s : S.IsSeedPt 𝔰) : S'.IsSeedPt (𝔰.comap (push O (torMap N h.onH))) :=
  ⟨s.prime.comap _, eis_le_comap h.art_onH_eq_onCl_art s.eis_le, h.ratios hU s.eis_le ▸ h.isSeed s.seed⟩
theorem near [IsLocalRing R] (hU : S.HasSplitArtinAndInjectiveUnits) {x : Pt O (S.Tor N) R} (hx : S.Near x) : S'.Near (x.pull (torMap N h.onH)) :=
  hx.of_le (Ideal.map_le_iff_le_comap.2 (eis_le_comap h.art_onH_eq_onCl_art (Ideal.le_comap_map (f := x)))) (h.isSeedPt hU hx.seed).seed

def onPrimes (v : S'.primes) : S.primes := ⟨F.prime (g • v.1.place), S.prime_mem_primes.2 ((h.lev _).2 (S'.mem_primes.1 v.2))⟩
theorem prime_smul_place (w : Place p) : F.prime (g • (F'.prime w).place) = F.prime (g • w) :=
  F.prime_eq_iff.2 ⟨_, (h.fld _).2 (F'.mover_mem w), by rw [mul_smul, inv_smul_smul, mul_smul, mover_smul]⟩
theorem inv_onPrimes (v : S'.primes) : h.inv.onPrimes (h.onPrimes v) = v :=
  Subtype.ext ((h.inv.prime_smul_place _).trans (by rw [inv_smul_smul, prime_place]))
theorem part_onH (V : Set S.primes) (a : S'.H) : S.part V (h.onH a) = h.onH (S'.part (h.onPrimes ⁻¹' V) a) := by
  rw [← S'.prod_incl_proj a]
  simp only [map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨b, e⟩ : ∃ b, h.onH (S'.incl v (S'.proj v a)) = S.incl (h.onPrimes v) b := ⟨_, S'.lift_incl _ v _⟩
  rw [e, part, part, lift_incl, lift_incl]
  by_cases m : h.onPrimes v ∈ V <;> simp [m, e]

omit [PComplete p O] in
theorem isRegularPt (r : S.IsRegularPt 𝔰) : S'.IsRegularPt (𝔰.comap (push O (torMap N h.onH))) := by
  rintro I ⟨n, n0, nN, e⟩ le u v
  have k (a) : S.torusElementOfFamily (I ∘ h.inv.onPrimes) (h.onH a) = torMap N h.onH (S'.torusElementOfFamily I a) := funext fun i =>
    (h.part_onH _ a).trans (congrArg (fun V => h.onH (S'.part V a)) (Set.ext fun v => by simp [h.inv_onPrimes]))
  rw [← h.inv_onPrimes u, ← h.inv_onPrimes v]
  refine r (I ∘ h.inv.onPrimes) ⟨n, n0, nN, fun _ => e _⟩ (augIdeal_le.2 (Set.forall_mem_image.2 fun a ha => ?_)) _ _
  have := augIdeal_le.1 le _ ⟨_, h.inv.onH_mem_U ha, rfl⟩
  rwa [Ideal.mem_comap, map_sub, map_one, push_of, ← k, h.onH_inv] at this

end ConjBy
end ArtinAllFields.Fld.Lev
