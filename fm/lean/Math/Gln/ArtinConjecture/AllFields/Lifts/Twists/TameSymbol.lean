import Gln.ArtinConjecture.AllFields.Lifts.Twists.CyclotomicCharacter
import Gln.ArtinConjecture.AllFields.Lifts.Tori.LocalTorsion
namespace ArtinAllFields.GaloisLifts.EnlargementTwists.Aux
open ArtinSoluble Fld Function BaseChange₃ BaseChange₃.UnitsAndCharacters DiscreteCohomology Dual
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {M N : ℕ} [hN : PP p N] {w w' : Place p} {v : F.Prime} {g τ φ : F.G} {x y : F.G → ZMod N}

def Tor (w : Place p) (g : F.G) : Prop := IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g)

theorem Tor.smul (o : Tor w g) (m : ↑g ∈ w.D) (a : F.G) : Tor (a.1 • w) (a * g * a⁻¹) := by
  have := Cl.conj_cl (g := a.1) (L := w.D ⊓ F.G) (K := (a.1 • w).D ⊓ F.G) (S := .univ) (T := .univ)
    (fun x h => ⟨Place.conj_mem_D_smul.2 h.1, (Place.Aux.conj_iff a.2 x).2 h.2⟩) (fun _ => id) ⟨m, g.2⟩
  exact (congrArg IsOfFinOrder this).mp (MonoidHom.isOfFinOrder _ o)

theorem tor_iff (o : Ov v) (m : ↑g ∈ o.w.D) : Tor o.w g ↔ IsOfFinOrder (o.lc g) := by
  obtain ⟨w, rfl⟩ := o
  change Tor w g ↔ Tor (F.prime w).place (⟨_, F.mover_mem w⟩ * g * ⟨_, F.mover_mem w⟩⁻¹)
  rw [← F.mover_smul]
  exact ⟨fun h => h.smul m ⟨_, F.mover_mem w⟩, fun h => by simpa [mul_assoc] using h.smul (Place.conj_mem_D_smul.2 m) ⟨_, F.mover_mem w⟩⁻¹⟩

theorem tors_inertia (t : w ∉ pPlaces p) (d : ¬ w.IsDeep F.G) (i : ↑g ∈ w.I) : Tor w g :=
  have m := (Gal.wildLev F).mem_add_self w
  (tor_iff (F := F) ⟨w, rfl⟩ (w.I_le_D i)).2 ((Subgroup.mem_map_iff_mem (LocalTorusTorsion.incl_inj m)).1 (LocalTorusTorsion.inertia_mem m t d ⟨i, g.2⟩))

theorem torsion_tau (o : Ov v) (t : o.w ∉ pPlaces p) (d : ¬ o.w.IsDeep F.G) (h : o.w.IsTau F.G τ) : CommGroup.torsion v.H = .zpowers (o.lc τ) := by
  obtain ⟨w, rfl⟩ := o
  have m := (Gal.wildLev F).mem_add_self w
  exact Subgroup.map_injective (LocalTorusTorsion.incl_inj m) ((LocalTorusTorsion.tor_tau m t d h).trans (MonoidHom.map_zpowers _ _).symm)

def Kills (x : F.G → ZMod N) (w : Place p) : Prop := ∀ g : F.G, ↑g ∈ w.D → Tor w g → x g = 0

theorem kills_tau (t : w ∉ pPlaces p) (d : ¬ w.IsDeep F.G) (h : w.IsTau F.G τ) (hx : x ∈ Z1 (tr F N) w.D) (z : x τ = 0) : Kills x w := fun g m k => by
  let o : Ov (F.prime w) := ⟨w, rfl⟩
  obtain ⟨χ, c, e⟩ := o.exists_additiveCharacter_comp_lc hx
  obtain ⟨n, k⟩ := (torsion_tau o t d h).le ((tor_iff o m).1 k)
  simp only [comp_apply] at e
  rw [e g m, ← k, additiveCharacter_zpow c, ← e τ (w.I_le_D h.1.1), z, mul_zero]

theorem Kills.pr (k : Kills x v.place) (hx : x ∈ Z1 (tr F N) v.place.D) : pr v.place x (fun g => rd N (F.dε g)) = 0 := by
  obtain ⟨χ, c, e⟩ := (chosenPlaceAbove₃ v).exists_additiveCharacter_comp_lc hx
  obtain ⟨g, m, r⟩ := (chosenPlaceAbove₃ v).lc_surj (rt v)
  rw [localPairing_congr e, ← neg_eq_zero, ← (reciprocity_rt N v).eq χ c, ← r]
  exact (e g m).symm.trans (k g m ((tor_iff (chosenPlaceAbove₃ v) m).2 (r ▸ isOfFinOrder_rt v)))

theorem unit_two (F : Fld E) : IsUnit (2 : ZMod N) := by
  obtain ⟨n, rfl⟩ := hN.out
  exact_mod_cast (ZMod.isUnit_iff_coprime 2 _).2 (((Nat.coprime_primes Nat.prime_two hp.1).2 F.odd.symm).pow_right n)

theorem delta_iff_reduction_vanishes : Delta F w M ↔ Van (fun g => rd (p ^ M) (F.dε g)) w := by simp only [delta_iff, Van, rd_eq_zero_iff_dvd, Nat.cast_pow, dvd_cyc]

theorem oneCocycles_mu_eq_of_vanishes (z : Van (fun g => rd N (F.dε g)) w) : Z1 (mu F N) w.D = Z1 (tr F N) w.D := by
  have e {g : F.G} (m : ↑g ∈ w.D) (a) : mu F N g a = a := by simp [F.ε_eq, show rd N (F.dε g) = 0 from z g m]
  exact le_antisymm (fun _ h => ⟨h.1, fun a b m k => (h.2 a b m k).trans (congrArg _ (e m _))⟩) fun _ h => ⟨h.1, fun a b m k => (h.2 a b m k).trans (congrArg _ (e m _).symm)⟩

variable (w τ φ) in
structure Mark : Prop where
  tame : w ∉ pPlaces p
  shallow : ¬ w.IsDeep F.G
  unram : w.I ≤ F.G
  frob : w.IsFrob F.G φ
  mem : ↑τ ∈ w.I
  one : w.tame τ = 1

theorem Mark.unr (h : Mark w τ φ) (hx : x ∈ Z1 (tr F N) w.D) (z : x τ = 0) : Unr x w := fun g i =>
  kills_tau h.1 h.2 ⟨⟨h.mem, τ.2⟩, by simp [h.one]⟩ hx z g (w.I_le_D i) (tors_inertia h.1 h.2 i)

theorem Mark.symbol (h : Mark w τ φ) (e : Z1 (mu F N) w.D = Z1 (tr F N) w.D) (hx : x ∈ Z1 (tr F N) w.D) (hy : y ∈ Z1 (tr F N) w.D) :
    pr w x y = x τ * y φ - x φ * y τ := by
  obtain ⟨u, hu, un, one⟩ := exists_unr N h.frob
  obtain ⟨t, ht, t1, ut⟩ : ∃ t ∈ Z1 (tr F N) w.D, t τ = 1 ∧ pr w u t = -u φ := ⟨_, e.le (tame_mem (w := w)), by simp [h.one], localPairing_tame_eq_neg h.1 h.3 h.4 hu un⟩
  have self {x} (m : x ∈ Z1 (tr F N) w.D) : pr w x x = 0 := (unit_two F).mul_right_eq_zero.1 (by linear_combination pr_flip m (e.ge m))
  have ex {x y} (hx : x ∈ Z1 (tr F N) w.D) (hy : y ∈ Z1 (tr F N) w.D) : pr w x y = x τ * -pr w y t + (x φ - x τ * t φ) * -pr w y u := by
    have m := sub_mem hx (smul_mem' (x τ) ht)
    rw [← pr_flip hy (e.ge ht), ← pr_flip hy (e.ge hu), ← localPairing_smul_left ht (e.ge hy), ← localPairing_smul_left hu (e.ge hy), ← localPairing_add_left₂ (smul_mem' _ ht) (smul_mem' _ hu) (e.ge hy)]
    exact localPairing_congr (fun g k => eq_add_of_sub_eq' (unr_ext h.frob m hu (h.unr m (by simp [t1])) un one g k)) _
  rw [ex hx hy, ex hy ht, ex hy hu, self ht, self hu, pr_flip hu (e.ge ht), ut, one]; ring

theorem exists_ram (t : v.place ∉ pPlaces p) (d : ¬ v.place.IsDeep F.G) (h : v.place.IsTau F.G τ) (δ : Delta F v.place M) :
    ∃ x ∈ Z1 (tr F (p ^ M)) v.place.D, x τ = 1 := by
  obtain ⟨z, o, gen, ord, le⟩ := LocalTorusTorsion.gen_prime d
  have k := torsion_tau (chosenPlaceAbove₃ v) t d h
  let a : CommGroup.torsion v.H := ⟨_, k.ge (Subgroup.mem_zpowers _)⟩
  obtain ⟨f, hf⟩ : ∃ f : CommGroup.torsion v.H →* Multiplicative (ZMod (p ^ M)), f a = .ofAdd 1 :=
    ⟨_, monoidHomOfForallMemZpowers_apply_gen (fun b => (k.le b.2).imp fun _ e => Subtype.ext e) (by
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one, Subgroup.orderOf_mk, ← Nat.card_zpowers, ← k, ← gen, Nat.card_zpowers, ord]
      exact pow_dvd_pow p ((le M).2 fun g m => dvd_of_mul_left_dvd (δ g ⟨m, g.2⟩)))⟩
  obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) v.H
  exact ⟨_, (chosenPlaceAbove₃ v).mem (χ := fun b => (f (e b).1).toAdd) fun _ _ => by simp, show (f (e a.1).1).toAdd = 1 by simp [← he, hf]⟩

variable (N) in
theorem exists_wild (f1 : F.F1) (m : v.place ∈ pPlaces p) : ∃ x ∈ Z1 (tr F N) v.place.D, ∃ y ∈ Z1 (tr F N) v.place.D, Kills x v.place ∧ Kills y v.place ∧
    ∀ s a b, ∃ g : F.G, ↑g ∈ v.place.D ∧ F.σ g = s ∧ x g = a ∧ y g = b := by
  obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) v.H
  have rank := rk_local_padic v
  rw [rk_congr e.toMulEquiv, rk_prod, rk_free (RingHom.id _), rk_zero (A := ℤ_[p]) fun χ h x => ((additiveCharacterHom h).isOfFinOrder (isOfFinOrder_of_finite x)).eq_one', pDeg, if_pos m] at rank
  have n0 : v.place.locDeg F.G ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have n1 : v.place.locDeg F.G ≠ 1 := fun h => by
    obtain ⟨g, i, e⟩ := exists_mem_I_eps_eq m (-1)
    have := rd_eq_zero_iff_dvd.2 (F.mu g (Subgroup.relIndex_eq_one.1 h (Place.I_le_D _ i)))
    simp only [e, Units.val_neg, Units.val_one, map_sub, map_neg, map_one] at this
    exact (unit_two (N := p) F).ne_zero (by linear_combination -this)
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  obtain ⟨χ, c, eq⟩ := (chosenPlaceAbove₃ v).exists_additiveCharacter_comp_lc (Z1_anti le_top (homs_iff.1 (Gal.wildLev F).σ_mem).1)
  obtain ⟨z, i, hz, ne⟩ : ∃ z i, (∀ j ≠ i, (e z).2.toAdd j = 0) ∧ χ z ≠ 0 := by
    obtain ⟨g, k, ne⟩ := f1 _ m
    contrapose! ne
    rw [eq g k, comp_apply]
    generalize (chosenPlaceAbove₃ v).lc g = a
    rw [show a = e.symm ((e a).1, 1) * ∏ i, e.symm (1, .ofAdd (Pi.single i ((e a).2.toAdd i))) from
      e.injective (by simp [← prod_mk_prod, ← ofAdd_sum, Finset.univ_sum_single]), c, additiveCharacter_prod c, ne _ 0 (by simp), zero_add]
    exact Finset.sum_eq_zero fun i _ => ne _ i (by simp +contextual)
  have mem (j) := (chosenPlaceAbove₃ v).mem (χ := fun a => rd N ((e a).2.toAdd (i.succAbove j))) fun _ _ => by simp
  have tor (g : F.G) (m) (t : Tor v.place g) := congrArg e (he ⟨_, (tor_iff (chosenPlaceAbove₃ v) m).1 t⟩).symm
  refine ⟨_, mem 0, _, mem 1, fun g m t => by simp [tor g m t], fun g m t => by simp [tor g m t], fun s => (ZMod.ringHom_surjective (rd N)).forall₂.2 fun a b => ?_⟩
  obtain ⟨y, hy⟩ := e.surjective (1, .ofAdd (Pi.single (i.succAbove 0) a + Pi.single (i.succAbove 1) b))
  obtain ⟨g, k, hg⟩ := (chosenPlaceAbove₃ v).lc_surj (y * z ^ ((s - χ y) / χ z).val)
  refine ⟨g, k, ?_⟩
  simp [eq g k, hg, additiveCharacter_mul c, additiveCharacter_pow c, ne, hy, hz _ (i.succAbove_ne _)]

def Ram (x y : F.G → ZMod N) (w : Place p) : Prop := ∃ τ φ : F.G, ↑τ ∈ w.I ∧ ↑φ ∈ w.D ∧ x τ = 1 ∧ y τ = 0 ∧ IsUnit (y φ)

structure Good (J R₀ : Set (Place p)) (x y : F.G → ZMod N) (w : Place p) : Prop where
  split : w ∉ pPlaces p → w ∉ J → Van x w
  zero : w ∉ pPlaces p → w ∉ R₀ → Van y w
  tors : w ∉ R₀ → Kills x w ∧ Kills y w
  wild : w ∈ pPlaces p → ∀ s a b, ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g = s ∧ x g = a ∧ y g = b
  ram : w ∈ R₀ → Ram x y w
  onto : w ∈ J → ∃ g : F.G, ↑g ∈ w.D ∧ x g = 1

variable {J R₀ : Set (Place p)} {S : F.Lev}

theorem exists_good (h : IsKind S J R₀ M) (v : F.Prime) : ∃ x y : F.G → ZMod (p ^ M), Good J R₀ x y v.place ∧ x ∈ Z1 (tr F _) v.place.D ∧ y ∈ Z1 (tr F _) v.place.D := by
  by_cases j : v.place ∈ J; swap
  · have r := mt (fun m => (h.delta _ m).1) j
    by_cases m : v.place ∈ pPlaces p
    · obtain ⟨x, hx, y, hy, a, b, c⟩ := exists_wild (p ^ M) h.f1 m
      exact ⟨x, y, ⟨absurd m, absurd m, fun _ => ⟨a, b⟩, fun _ => c, r.elim, Not.elim j⟩, hx, hy⟩
    · exact ⟨0, 0, by constructor <;> simp [Van, Kills, *], zero_mem _, zero_mem _⟩
  obtain ⟨-, t, d⟩ := h.tame _ j
  obtain ⟨φ, f⟩ := v.place.exists_isFrob F.K
  obtain ⟨τ, k⟩ := Place.exists_isTau F.K t
  lift φ to F.G using f.mem
  lift τ to F.G using k.1.2
  obtain ⟨u, hu, un, one⟩ := exists_unr (p ^ M) f
  by_cases r : v.place ∈ R₀
  · obtain ⟨x, hx, e⟩ := exists_ram t d k (h.delta _ r).2
    exact ⟨x, u, ⟨fun _ => absurd j, fun _ => absurd r, absurd r, t.elim, fun _ => ⟨τ, φ, k.1.1, f.mem_D, e, un τ k.1.1, by simp [one]⟩, fun _ => ⟨τ, Place.I_le_D _ k.1.1, e⟩⟩, hx, hu⟩
  · exact ⟨u, 0, ⟨fun _ => absurd j, fun _ _ _ _ => rfl, fun _ => ⟨kills_tau t d k hu (un τ k.1.1), fun _ _ _ => rfl⟩, t.elim, Not.elim r, fun _ => ⟨φ, f.mem_D, one⟩⟩, hu, zero_mem _⟩

theorem conj_eq {A : Type} [CommRing A] {x} (h : x ∈ Ch F.G A) (a g : F.G) : x (a * g * a⁻¹) = x g := by simpa using additiveCharacter_conj h a⁻¹ g

theorem Ram.smul (h : Ram x y w) (hx : x ∈ Ch F.G _) (hy : y ∈ Ch F.G _) (a : F.G) : Ram x y (a.1 • w) := let ⟨τ, φ, i, d, e⟩ := h
  ⟨a * τ * a⁻¹, a * φ * a⁻¹, Place.conj_mem_I_smul.2 i, Place.conj_mem_D_smul.2 d, by simpa only [conj_eq hx, conj_eq hy]⟩

theorem Good.smul {x' y'} (k : Good J R₀ x' y' w) (h : IsKind S J R₀ M) (hx : x ∈ Ch F.G _) (hy : y ∈ Ch F.G _) (e : ∀ g : F.G, ↑g ∈ w.D → x g = x' g ∧ y g = y' g) (a : F.G) :
    Good J R₀ x y (a.1 • w) := by
  have back (g : F.G) (m : ↑g ∈ (a.1 • w).D) : ∃ b : F.G, ↑b ∈ w.D ∧ (x g = x' b ∧ y g = y' b) ∧ (Tor (a.1 • w) g → Tor w b) :=
    ⟨a⁻¹ * g * a, Place.mem_D_smul.1 m, by simpa only [additiveCharacter_conj hx, additiveCharacter_conj hy] using e (a⁻¹ * g * a) (Place.mem_D_smul.1 m), fun t => by simpa using t.smul m a⁻¹⟩
  constructor <;> simp only [Place.smul_mem_pPlaces, h.stable.smul_mem_iff a.2, h.stable'.smul_mem_iff a.2]
  · exact fun t j g m => let ⟨b, m, e, _⟩ := back g m; e.1.trans (k.split t j b m)
  · exact fun t j g m => let ⟨b, m, e, _⟩ := back g m; e.2.trans (k.zero t j b m)
  · exact fun r => ⟨fun g m o => let ⟨b, m, e, t⟩ := back g m; e.1.trans ((k.tors r).1 b m (t o)), fun g m o => let ⟨b, m, e, t⟩ := back g m; e.2.trans ((k.tors r).2 b m (t o))⟩
  · exact fun m s u v => let ⟨g, m, k⟩ := k.wild m s u v; ⟨a * g * a⁻¹, Place.conj_mem_D_smul.2 m, by simpa only [conj_eq hx, conj_eq hy, conj_eq frobenius_property, e g m]⟩
  · exact fun r => let ⟨τ, φ, i, d, k⟩ := k.ram r; Ram.smul ⟨τ, φ, i, d, by simpa only [e τ (w.I_le_D i), e φ d]⟩ hx hy a
  · exact fun j => let ⟨g, m, k⟩ := k.onto j; ⟨a * g * a⁻¹, Place.conj_mem_D_smul.2 m, by simpa only [conj_eq hx, e g m]⟩

end ArtinAllFields.GaloisLifts.EnlargementTwists.Aux
