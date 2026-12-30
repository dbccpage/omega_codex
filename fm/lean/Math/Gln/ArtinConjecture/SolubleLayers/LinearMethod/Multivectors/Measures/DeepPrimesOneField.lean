import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
noncomputable section
namespace ArtinSoluble.L.Multivectors.Deep
open Filter Topology DiscreteCohomology Dual ArtinSoluble.Aux ArtinSoluble.Aux.AuxiliaryPrimeExistence₃
variable {p : ℕ} [hp : Fact p.Prime] {K : LimitField p} {ι : Type}

omit hp in
theorem exists_few_of_torsion_card_bound {Z M Ω : Type} [AddCommGroup Z] [Finite Z] [AddCommGroup M] [Nonempty Ω] (e : Z →+ Ω → M) {k n : ℕ}
    (hk : ∀ z : Z, p ^ k • z = 0) (hn : Nat.card (nsmulAddMonoidHom (α := Z) p).ker ≤ n) :
    ∃ a : Fin n → Ω, ∀ z, (∀ j, e z (a j) = 0) → e z = 0 := by
  have : Finite e.range := .of_surjective _ e.rangeRestrict_surjective
  let T := (nsmulAddMonoidHom (α := e.range) p).ker
  have hT : Nat.card T ≤ n := by
    refine le_trans (Nat.le_of_dvd Nat.card_pos ?_) hn
    rw [← AddSubgroup.index_range, ← AddSubgroup.index_range]
    refine (AddSubgroup.index_dvd_of_le ?_).trans (AddSubgroup.index_map_dvd _ e.rangeRestrict_surjective)
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨e.rangeRestrict z, by simp⟩
  have hb (r : T) : ∃ ω, r.1.1 ω = 0 → r.1.1 = 0 := by
    by_contra! h
    exact (h (Classical.arbitrary _)).2 (funext fun ω => (h ω).1)
  choose b hb using hb
  obtain ⟨s, hs⟩ := ((Fin.castLE_injective hT).comp (Finite.equivFin T).injective).hasLeftInverse
  refine ⟨b ∘ s, fun z => ?_⟩
  replace hk := hk z
  induction k generalizing z with
  | zero => simp_all
  | succ k ih =>
    intro h
    have := ih (p • z) (by rwa [← mul_smul]) fun j => by rw [map_nsmul, Pi.smul_apply, h, smul_zero]
    obtain ⟨j, hj⟩ := hs.surjective ⟨e.rangeRestrict z, Subtype.ext (by simpa using this)⟩
    have h := h j
    rw [Function.comp, hj] at h
    exact hb ⟨e.rangeRestrict z, _⟩ h

theorem exists_distinct {n : ℕ} {P : Fin n → QPlace → Prop} (h : ∀ j b, ∃ v : QPlace, b < v.char ∧ P j v) (b : ℕ) :
    ∃ q : Fin n → QPlace, (QPlace.char ∘ q).Injective ∧ ∀ j, b < (q j).char ∧ P j (q j) := by
  induction n generalizing b with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := h 0 b
    obtain ⟨q, i, hq⟩ := ih (fun j => h j.succ) v.char
    refine ⟨Fin.cons v q, ?_, Fin.cases hv fun j => ⟨hv.1.trans (hq j).1, (hq j).2⟩⟩
    rw [Fin.comp_cons]
    exact Fin.cons_injective_of_injective (fun ⟨j, e⟩ => (hq j).1.ne' e) i

def Gens (x : ι → K.toSubgroup) : Prop :=
  ∀ f : Cl K.toSubgroup (pPlaces p) →ₜ* Multiplicative (ZMod p), (∀ i, f (toCl _ _ (x i)) = 1) → f = 1

theorem Gens.eq_zero {x : ι → K.toSubgroup} (hx : Gens x) {M : Type} [AddCommGroup M] (hM : ∀ a : M, p • a = 0)
    {f : K.toSubgroup → M} (hl : IsLocallyConstant f) (hm : ∀ a b, f (a * b) = f a + f b)
    (hu : ∀ w ∉ pPlaces p, ∀ g : K.toSubgroup, ↑g ∈ w.I → f g = 0) (h0 : ∀ i, f (x i) = 0) (g) : f g = 0 := by
  have := AddCommGroup.zmodModule hM
  have := Module.Free.of_divisionRing (ZMod p) M
  refine (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun l => ?_
  obtain ⟨F, hF⟩ := Cl.exists_lift (K := K.toSubgroup) (S := pPlaces p) (A := Multiplicative (ZMod p))
    (fun a ha => ⟨⟨⊥, isOpen_discrete _⟩, ha, 1, fun b => Subgroup.mem_bot.2 (Multiplicative.ext (by simp))⟩)
    ⟨.mk' (fun g => .ofAdd (l (f g))) (by simp [hm]), (hl.comp fun a => Multiplicative.ofAdd (l a)).continuous⟩
    fun w hw g hg => show l (f g) = 0 by rw [hu w hw g hg, map_zero]
  obtain rfl := hx F fun i => (hF _).trans (show l (f _) = 0 by rw [h0, map_zero])
  exact (hF g).symm

def HasMu (K : Subgroup (𝔾 p)) : Prop := ∀ g ∈ K, epsMod p 1 g = 1

theorem HasMu.complex {K : Subgroup (𝔾 p)} (h : HasMu K) (h2 : p ≠ 2) : TotallyComplex K := fun g hg => by
  have : Fact (2 < p ^ 1) := ⟨by have := hp.out.two_le; rw [pow_one]; omega⟩
  have e := h _ hg
  rw [epsMod_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm, eps_complexConjugation] at e
  exact ZMod.neg_one_ne_one (n := p ^ 1) (by simpa using e)

theorem card_le [Finite ι] {x : ι → K.toSubgroup} (hx : Gens x) (hμ : HasMu K.toSubgroup) (k : ℕ) :
    Nat.card (nsmulAddMonoidHom (α := Z1S (mu K k) (pPlaces p)) p).ker ≤ p ^ Nat.card ι := by
  classical
  let T := (nsmulAddMonoidHom (α := ZMod (p ^ k)) p).ker
  set Y := (nsmulAddMonoidHom (α := Z1S (mu K k) (pPlaces p)) p).ker
  have t (h : Y) (g) : p • h.1.1 g = 0 := congr_fun (congr_arg Subtype.val h.2) g
  let e : Y →+ ι → T := .mk' (fun h i => ⟨_, t h (x i)⟩) fun _ _ => rfl
  refine (Nat.card_le_card_of_injective e ((injective_iff_map_eq_zero e).2 fun h h0 => ?_)).trans ?_
  · ext g
    refine congr_arg Subtype.val (hx.eq_zero (M := T) (fun a => Subtype.ext a.2) (f := fun g => ⟨_, t h g⟩)
      (.desc _ Subtype.val (locConst h.1.2.1.1) Subtype.val_injective) (fun a b => Subtype.ext ?_)
      (fun w hw g hg => Subtype.ext (h.1.2.2 w hw g hg)) (congr_fun h0) g)
    obtain ⟨y, hy⟩ := (toZModPow_eq_zero (n := 1) (x := (eps p a : ℤ_[p]) - 1)).1
      (by rw [map_sub, map_one, sub_eq_zero]; exact hμ a a.2)
    have := t h b
    show h.1.1 (a * b) = h.1.1 a + h.1.1 b
    rw [mu_cocycle h.1.2.1, epsMod_apply, sub_eq_iff_eq_add.1 hy]
    simp only [pow_one, map_add, map_mul, map_natCast, map_one, nsmul_eq_mul] at this ⊢
    linear_combination PadicInt.toZModPow k y * this
  · rw [Nat.card_fun]
    refine Nat.pow_le_pow_left ?_ _
    rw [IsAddCyclic.card_nsmulAddMonoidHom_ker]
    exact Nat.gcd_le_right _ hp.out.pos

theorem eventually_zero (hK : IsFixedField K.toSubgroup) {S : Set (Place p)} (hS : IsPrimeSet K S) (hf : ∀ w ∈ S, w.IsFixed)
    {M : Type} [AddCommGroup M] {ρ : Representation ℤ K.toSubgroup M} {h} (hh : h ∈ Z1S ρ S) :
    ∀ᶠ u in 𝓝 (1 : GQ), ∀ a b : K.toSubgroup, (toAbsoluteGalois p a)⁻¹ * toAbsoluteGalois p b = u → h b = h a := by
  obtain ⟨Z, -, hZ⟩ := exists_zeros hh.1
  let N : LimitField p := ⟨Z ⊓ K, by
    have := K.isOpen.isOpenMap_subtype_val _ ((locConst hh.1.1).isOpen_fiber 0)
    refine (congr_arg IsOpen (Set.ext fun g => ⟨?_, fun hg => ?_⟩)).mp this
    · rintro ⟨g, hg, rfl⟩; exact ⟨(hZ g trivial).2 hg, g.2⟩
    · exact ⟨⟨g, hg.2⟩, (hZ ⟨g, hg.2⟩ trivial).1 hg.1, rfl⟩⟩
  have fx := isFixedField_of_unramOutside hK hS hf (L := N) fun w hw g hg =>
    ⟨(hZ ⟨g, hg.2⟩ trivial).2 (hh.2 w hw _ hg.1), hg.2⟩
  filter_upwards [(FixedSeq.isOpen_comap fx).mem_nhds (one_mem _)] with u hu a b e
  have := (hZ (a⁻¹ * b) trivial).1 ((FixedSeq.ofAbsGaloisRat_mem fx).1 (by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul (toAbsoluteGalois p), map_inv, e]; exact hu)).1
  simpa [this] using hh.1.2 a (a⁻¹ * b) trivial trivial

theorem isChar_of_cocycle (hK : IsFixedField K.toSubgroup) {S : Set (Place p)} (hS : IsPrimeSet K S) (hf : ∀ w ∈ S, w.IsFixed)
    {k h} (hh : h ∈ Z1S (triv K k) S) : ∃ F : GQ → Multiplicative (ZMod (p ^ k)),
      Z.IsChar (K.toSubgroup.comap (ofAbsGaloisRat p)) (Place.ofQ p ⁻¹' S) F ∧ ∀ g hg, F g = .ofAdd (h ⟨ofAbsGaloisRat p g, hg⟩) := by
  classical
  obtain ⟨F, e⟩ : ∃ F : GQ → Multiplicative (ZMod (p ^ k)), ∀ g hg, F g = .ofAdd (h ⟨ofAbsGaloisRat p g, hg⟩) :=
    ⟨fun g => if hg : ofAbsGaloisRat p g ∈ K.toSubgroup then .ofAdd (h ⟨_, hg⟩) else 1, fun g hg => dif_pos hg⟩
  have mul : ∀ a ∈ K.toSubgroup.comap (ofAbsGaloisRat p), ∀ b ∈ K.toSubgroup.comap (ofAbsGaloisRat p), F (a * b) = F a * F b := fun a ha b hb => by
    rw [e a ha, e b hb, e _ (Subgroup.mem_comap.1 (mul_mem ha hb))]
    simp only [map_mul]
    exact hh.1.2 ⟨_, ha⟩ ⟨_, hb⟩ trivial trivial
  refine ⟨F, ⟨fun a ha => tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.2 ?_),
    by simpa using mul 1 (one_mem _) 1 (one_mem _), mul,
    fun v hv i hi k => (e i hi).trans (hh.2 _ hv _ (Place.ofAbsGaloisRat_mem_I_ofQ.2 k))⟩, e⟩
  filter_upwards [((continuous_const_mul a⁻¹).tendsto' a 1 (by simp)).eventually (eventually_zero hK hS hf hh)] with b k hb
  rw [e a ha, e b hb, k ⟨_, ha⟩ ⟨_, hb⟩ (by simp)]

variable (K) in
def Extends {d : ℕ} (c k : ℕ) (q : Fin d → QPlace) : Prop :=
  ∀ (V : Type) [Finite V] (v : V → QPlace), (∀ i, (v i).char = p) → (∀ i j g, ofAbsGaloisRat p g ∈ K.toSubgroup → g • v i = v j → i = j) →
    ∀ f : ∀ i, ↥((Place.ofQ p (v i)).D ⊓ K) →ₜ* Multiplicative ℤ_[p], ∃ F : GQ → Multiplicative (ZMod (p ^ k)),
      Z.IsChar (K.toSubgroup.comap (ofAbsGaloisRat p)) ({w | w.char = p} ∪ ⋃ j, Z.primeOf (K.toSubgroup.comap (ofAbsGaloisRat p)) (q j)) F ∧
      ∀ i g hg, F g = red p k (f i ⟨ofAbsGaloisRat p g, hg⟩ ^ c)

omit hp in
theorem ofQ_mem_pPlaces {v : QPlace} : Place.ofQ p v ∈ pPlaces p ↔ v.char = p :=
  (Eq.congr_left (Place.char_ofSeq _)).trans Germ.const_inj

theorem extends_of_kills (h2 : p ≠ 2) (hK : IsFixedField K.toSubgroup) (hc : TotallyComplex K.toSubgroup) {d c k : ℕ}
    {q : Fin d → QPlace} (hq : ∀ j, (q j).char ≠ p) (H : ∀ h ∈ Z1S (mu K k) (pPlaces p),
      (∀ j, h ∈ B1 (mu K k) (Place.ofQ p (q j)).D) → ∀ g : K.toSubgroup, eps p g = 1 → c • h g = 0) : Extends K c k q := by
  intro V _ v hv inj f
  have ps {V : Type} [Finite V] (v : V → QPlace) := isPrimeSet_primesOf K.toSubgroup ((Set.finite_range (Place.ofQ p ∘ v)).image _)
  have hT := isLevel_pPlaces K.toSubgroup
  obtain ⟨n, u, hu, -⟩ := PoitouTate₃.exists_reps_ext (v := fun i => Place.ofQ p (v i)) (ps v).stable
    ⟨fun i => ⟨_, ⟨i, rfl⟩, Place.mem_prime_self _ _⟩, by rintro w ⟨_, ⟨i, rfl⟩, h⟩; exact ⟨i, h⟩,
      fun i j g hg e => inj i j _ ((FixedSeq.ofAbsGaloisRat_mem hK).2 hg) (Place.toGQ_smul_eq_of_smul_ofQ_eq e)⟩ hT.toIsPrimeSet
    (by rintro _ ⟨_, ⟨i, rfl⟩, g, -, rfl⟩; simp [ofQ_mem_pPlaces, hv])
  let f' : ∀ i, ↥((Sum.elim (fun i => Place.ofQ p (v i)) u i).D ⊓ K) →ₜ* Multiplicative ℤ_[p] := Sum.rec f 1
  obtain ⟨h, hh, e⟩ := extend_mod hc hT (ps q)
    (Set.disjoint_right.2 (by rintro _ ⟨_, ⟨i, rfl⟩, g, -, rfl⟩; simp [ofQ_mem_pPlaces, hq])) hu (fun _ => .univ)
    (fun i => (red p k).comp (f' i ^ c))
    fun h hh hB _ i => pair_red h2 hh.1 (H h hh fun j => hB _ ⟨_, ⟨j, rfl⟩, Place.mem_prime_self _ _⟩) (f' i)
  obtain ⟨F, hF, e'⟩ := isChar_of_cocycle hK (hT.union (ps q)).toIsPrimeSet (by
    rintro w (hw | ⟨_, ⟨i, rfl⟩, g, -, rfl⟩)
    exacts [⟨p, hw⟩, ⟨(q i).char, Place.Aux.char_eq _ _⟩]) hh
  refine ⟨F, { hF with unr := fun w hw => hF.unr w (mt (Or.imp ofQ_mem_pPlaces.1 ?_) hw) }, fun i g hg => ?_⟩
  · rintro ⟨_, ⟨j, rfl⟩, g, hg, e⟩
    exact Set.mem_iUnion.2 ⟨j, _, (FixedSeq.ofAbsGaloisRat_mem hK).2 hg, Place.toGQ_smul_eq_of_smul_ofQ_eq e⟩
  · rw [e' g hg.2, e (.inl i) ⟨_, hg.2⟩ hg.1 trivial, ← ContinuousMonoidHom.pow_apply]; rfl

theorem exists_isLocallyConstant_epsMod_eq (k : ℕ) : ∃ E : GQ → ZMod (p ^ k), IsLocallyConstant E ∧ ∀ g, epsMod p k g = E (toAbsoluteGalois p g) :=
  ⟨fun g => PadicInt.toZModPow k (Cheb.padicCyclotomicCharacter₂ p g : ℤ_[p]), (IsLocallyConstant.iff_continuous _).2
    ((continuous_red k).comp (Units.continuous_val.comp (Cheb.padicCyclotomicCharacter₂ p).continuous)), fun _ => rfl⟩

theorem chebotarev_nhds {a : GQ} {P : GQ → Prop} (h : ∀ᶠ s in 𝓝 a, P s) (b : ℕ) :
    ∃ v : QPlace, b < v.char ∧ ∀ s, v.IsFrob s → P s := by
  obtain ⟨t, ht, o, m⟩ := eventually_nhds_iff.1 (((continuous_const_mul a).tendsto' 1 a (by simp)).eventually h)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  obtain ⟨v, hv, -, k⟩ := GQ.chebotarev (U := U.toSubgroup) U.isOpen a b
  exact ⟨v, hv, fun s hs => by simpa using ht _ (hU (U.toSubgroup.inv_mem (k s hs)))⟩

theorem exists_fixed (h2 : p ≠ 2) (hK : IsFixedField K.toSubgroup) (hμ : HasMu K.toSubgroup) [Finite ι] {x : ι → K.toSubgroup}
    (hx : Gens x) (φ : K.toSubgroup) (hφ : eps p φ = 1) {U : Set GQ} (hU : IsOpen U) (mem : toAbsoluteGalois p φ ∈ U) :
    ∃ c ≠ 0, ∀ k b, ∃ q : Fin (p ^ Nat.card ι) → QPlace, (QPlace.char ∘ q).Injective ∧
      (∀ j, b < (q j).char ∧ ∀ s, (q j).IsFrob s → s ∈ U) ∧ Extends K c k q := by
  obtain ⟨N, hN⟩ := exists_open_mul (hU.preimage (map_continuous (toAbsoluteGalois p))) (a := φ.1) mem
  refine ⟨N.toSubgroup.index, (LimitField.finiteIndex N.toOpenSubgroup).1, fun k b => ?_⟩
  have hT := (isLevel_pPlaces K.toSubgroup).toIsPrimeSet
  have := finite_Z1S (isFin_mu (K := K) (n := k)) hT
  let Ω := {g : K.toSubgroup // eps p g = 1 ∧ toAbsoluteGalois p g ∈ U}
  have : Nonempty Ω := ⟨⟨φ, hφ, mem⟩⟩
  obtain ⟨a, ha⟩ := exists_few_of_torsion_card_bound (.mk' (fun (h : Z1S (mu K k) (pPlaces p)) (g : Ω) => h.1 g) fun _ _ => rfl) (k := k)
    (fun h => Subtype.ext (funext fun g => show p ^ k • h.1 g = 0 by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])) (card_le hx hμ k)
  have near (g : Ω) : ∀ᶠ s in 𝓝 (toAbsoluteGalois p g.1), s ∈ U ∧ epsMod p k (ofAbsGaloisRat p s) = 1 ∧
      ∃ m, ∀ h : Z1S (mu K k) (pPlaces p), h.1 ⟨ofAbsGaloisRat p s, m⟩ = h.1 g := by
    obtain ⟨E, hE, e⟩ := exists_isLocallyConstant_epsMod_eq (p := p) k
    filter_upwards [hU.mem_nhds g.2.2, hE.eventually_eq (toAbsoluteGalois p g.1),
      (FixedSeq.isOpen_comap hK).mem_nhds ((FixedSeq.ofAbsGaloisRat_mem hK).2 g.1.2),
      ((continuous_const_mul (toAbsoluteGalois p g.1)⁻¹).tendsto' (toAbsoluteGalois p g.1) 1 (by simp)).eventually
        (eventually_all.2 fun h : Z1S (mu K k) (pPlaces p) => eventually_zero hK hT (fun _ h => ⟨p, h⟩) h.2)] with s s1 s2 s3 s4
    exact ⟨s1, by rw [e, toAbsGaloisRat_ofAbsGaloisRat, s2, ← e]; simp [epsMod_apply, g.2.1], s3, fun h => s4 h _ _ (by simp)⟩
  obtain ⟨q, inj, hq⟩ := exists_distinct (fun j => chebotarev_nhds (near (a j))) (b + p)
  refine ⟨q, inj, fun j => ⟨by have := (hq j).1; omega, fun s hs => ((hq j).2 s hs).1⟩,
    extends_of_kills h2 hK (hμ.complex h2) (fun j => by have := (hq j).1; omega) fun h hh hB g hg => ?_⟩
  have h1 : ∀ g : Ω, h g = 0 := congr_fun <| ha ⟨h, hh⟩ fun j => by
    obtain ⟨s, hs⟩ := (q j).exists_isFrob
    obtain ⟨-, e, m, k⟩ := (hq j).2 s hs
    obtain ⟨y, hy⟩ := hB j
    exact (k ⟨h, hh⟩).symm.trans ((hy _ (Place.ofAbsGaloisRat_mem_D_ofQ.2 hs.mem_D)).trans (by simp [e]))
  have hk (n : ℕ) : h (φ * g ^ n) = n • h g := by
    induction n with
    | zero => simpa using h1 ⟨φ, hφ, mem⟩
    | succ n ih => rw [pow_succ, ← mul_assoc, mu_cocycle hh.1, ih, succ_nsmul]; simp [epsMod_apply, hφ, hg]
  exact (hk _).symm.trans (h1 ⟨φ * g ^ N.toSubgroup.index, by simp [hφ, hg], hN _ (N.toSubgroup.pow_index_mem g)⟩)

end ArtinSoluble.L.Multivectors.Deep
