import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.LocalComponents
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.RadicalNorm
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GlobalReciprocity.ClassFieldTheory
noncomputable section
namespace ArtinAllFields.EF.Sh.Meta
open ArtinSoluble NumberField Function _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.GlobalReciprocity _root_.ArtinAllFields.Cx.Lc
open ArtinSoluble.C.Zeta (pl)
open ArtinSoluble.C.Zeta.ArtinReciprocity (pt place_surjective₂)
namespace IdeleCharacterComponents
variable {q : ℕ}

variable [hq : Fact (1 < q)]

section
variable {K : Type} [Field K] [NumberField K]

theorem euler (ι : K →+* Qb) (j : 𝓞 K →+* AlgebraicIntegers₃) (v : Pl K) (P : Ideal AlgebraicIntegers₃) [P.IsMaximal] (hv : v.asIdeal = P.comap j)
    (hj : ∀ x, (j x).1 = ι x) (tame : v ∉ wild q K) {φ : GQ} (fix : ∀ x, φ (ι x) = ι x) {N : ℕ} (fr : ∀ y : AlgebraicIntegers₃, φ • y - y ^ N ∈ P)
    {ζ d : K} (hζ : IsPrimitiveRoot ζ q) (hd : v.valuation K d = 1) {t : ℕ} (ht : ∀ y, y ^ q = ι d → φ y = ι ζ ^ t * y) :
    v.valuation K (d ^ ((N - 1) / q) - ζ ^ t) < 1 := by
  have pos := NeZero.pos q
  have pr : P.IsPrime := inferInstance
  have mem : ∀ x : 𝓞 K, j x ∈ P ↔ v.valuation K (algebraMap _ K x) < 1 := fun x => by
    rw [← Ideal.mem_comap, ← hv]; exact (v.valuation_lt_one_iff_mem x).symm
  have fer : ∀ x, j x - j x ^ N ∈ P := fun x => by
    have e : φ • j x = j x := Subtype.ext (show φ (j x).1 = _ by rw [hj, fix])
    simpa only [e] using fr (j x)
  obtain ⟨z, rfl⟩ : ∃ z : 𝓞 K, algebraMap _ K z = ζ := ⟨hζ.toInteger, rfl⟩
  have hz : IsPrimitiveRoot (j z) q := .of_map_of_injective (f := Subalgebra.val _)
    (show IsPrimitiveRoot (j z).1 q from hj z ▸ hζ.map_of_injective ι.injective) Subtype.val_injective
  obtain ⟨n, rfl⟩ : ∃ n, N = q * n + 1 := by
    have := FrobeniusInertiaGalois₂.kummer_eq (P := P) (r := q) (y' := j z) (y := j z ^ N) (fun h => tame (show _ ∈ v.asIdeal by simpa [hv] using h))
      (Ideal.notMem_of_isUnit _ ((hz.isUnit pos.ne').pow _)) (by rw [pow_right_comm, hz.pow_eq_one, one_pow]) (fer z)
    have := hz.pow_inj hq.out (N.mod_lt pos) (((pow_one _).trans this).trans (pow_eq_pow_mod N hz.pow_eq_one))
    exact ⟨N / q, by rw [this, Nat.div_add_mod]⟩
  rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ pos]
  obtain ⟨b, c, hb, e⟩ : ∃ b c : 𝓞 K, v.valuation K (algebraMap _ K b) = 1 ∧ algebraMap _ K c = d * algebraMap _ K b ^ q := by
    obtain ⟨a, b, h⟩ := v.exists_primeCompl_mul_eq_of_integer d hd.le
    exact ⟨b, a * b ^ (q - 1), (v.valuation_le_one _).eq_of_not_lt (mt (v.valuation_lt_one_iff_mem _).1 b.2),
      by rw [map_mul, ← h, map_pow, mul_assoc, mul_pow_sub_one pos.ne']⟩
  obtain ⟨y, hy, hφ⟩ : ∃ y : AlgebraicIntegers₃, y ^ q = j c ∧ φ • y = j z ^ t * y := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (ι d) pos
    have : (y * ι b) ^ q = (j c).1 := by rw [hj, mul_pow, hy, ← map_pow, ← map_mul]; exact congrArg ι e.symm
    exact ⟨⟨y * ι b, IsIntegral.of_pow pos (this ▸ (j c).2)⟩, Subtype.ext this,
      Subtype.ext (show φ (y * ι b) = (j z).1 ^ t * (y * ι b) by rw [map_mul, fix, ht y hy, hj, mul_assoc])⟩
  have h1 : j z ^ t - j c ^ n ∈ P := (pr.mem_or_mem (x := y) (by convert fr y using 1; rw [hφ, ← hy]; ring)).resolve_left fun h =>
    ((mem c).1 (hy ▸ P.pow_mem_of_mem h q pos)).ne (by rw [e, map_mul, map_pow, hb, hd, one_pow, one_mul])
  have h2 : 1 - j b ^ (q * n) ∈ P := (pr.mem_or_mem (x := j b) (by convert fer b using 1; ring)).resolve_left fun h => ((mem b).1 h).ne hb
  have := (mem (c ^ n - z ^ t * b ^ (q * n))).1 (by
    convert P.sub_mem (P.mul_mem_left (j z ^ t) h2) h1 using 1; simp only [map_sub, map_mul, map_pow]; ring)
  simp only [RingHom.map_sub, RingHom.map_mul, RingHom.map_pow, e] at this
  rwa [mul_pow, ← pow_mul, ← sub_mul, map_mul, map_pow, hb, one_pow, mul_one] at this

theorem part_unif (v : Pl K) : part {v} (unif v) = unif v := by rw [unif, part_part, Set.inter_self]

theorem log_unif (v : Pl K) : WithZero.log (Z.K.Ad.val v (unif v).1) = -1 := by rw [valuation_unif, if_pos rfl, WithZero.log_exp]

end

variable {k : IntermediateField ℚ Qb} [NumberField k]

theorem exists_theta (mu : ClassFieldsTheory.ContainsRootsOfUnity₂ k q) {ζ : Qb} (hζ : IsPrimitiveRoot ζ q) : ∃ θ : kˣ → k.fixingSubgroup →* Multiplicative (ZMod q),
    (∀ d d' g, θ (d * d') g = θ d g * θ d' g) ∧
    ∀ (d : kˣ) g (y : Qb), y ^ q = (d : k) → g.1 y = ζ ^ (θ d g)⁻¹.toAdd.val * y ∧ (θ d g = 1 ↔ g.1 y = y) := by
  have pos := NeZero.pos q
  obtain ⟨χ, e⟩ : ∃ χ : k.fixingSubgroup →* kˣ →* Qbˣ, ∀ g (d : kˣ) (y : Qb), y ^ q = (d : k) → (χ g d : Qb) = g.1 y / y := ClassFieldsTheory.K.ex_pair pos mu
  obtain ⟨ι, hι⟩ : ∃ ι : Multiplicative (ZMod q) →* Qb, ∀ t, ι t = ζ ^ t⁻¹.toAdd.val :=
    ⟨(AddChar.zmodChar q hζ.pow_eq_one).toMonoidHom.comp invMonoidHom, fun _ => rfl⟩
  have inj : Injective ι := fun a b h => inv_injective (ZMod.val_injective q (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    ((hι a).symm.trans (h.trans (hι b)))))
  have : ∀ d g, ∃ t, ι t = χ g d := fun d g => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((d : k) : Qb) pos
    obtain ⟨i, lt, h⟩ := hζ.eq_pow_of_pow_eq_one (ξ := g.1 y / y) (ClassFieldsTheory.K.root_mu (k := k) (g := g.1) pos g.2 hy)
    exact ⟨(.ofAdd i)⁻¹, by rw [hι, e g d y hy, inv_inv, toAdd_ofAdd, ZMod.val_cast_of_lt lt, h]⟩
  choose t ht using this
  refine ⟨fun d => .mk' (t d) fun g h => inj (by rw [ι.map_mul, ht, ht, ht, χ.map_mul]; rfl),
    fun d d' g => inj (show ι (t _ g) = ι (t d g * t d' g) by rw [ι.map_mul, ht, ht, ht, (χ g).map_mul]; rfl), fun d g y hy => ?_⟩
  have y0 : y ≠ 0 := ClassFieldsTheory.K.root_ne pos hy
  rw [MonoidHom.mk'_apply, ← hι, ← inj.eq_iff, ι.map_one, ht, e g d y hy]
  exact ⟨(div_mul_cancel₀ _ y0).symm, div_eq_one_iff_eq y0⟩

theorem exists_frob {θ : k.fixingSubgroup →* Multiplicative (ZMod q)} (c : Continuous θ) (u : QPlace)
    (unr : ∀ g : k.fixingSubgroup, ↑g ∈ u.I → θ g = 1) : ∃ (φ : GQ) (h : φ ∈ k.fixingSubgroup),
      (∀ y : AlgebraicIntegers₃, φ • y - y ^ Ideal.absNorm (pl k u).asIdeal ∈ u.ideal) ∧ ArtinSymbolMap.hk θ (unif (pl k u)) = (θ ⟨φ, h⟩)⁻¹ := by
  obtain ⟨φ : GQ, hφ⟩ := open WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R in ex_frob k u.ideal
  have i := ((open WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R in isDeg_iff hφ).1 (ArtinSymbolMap.isDeg_sym u (unif (pl k u)))).1
  rw [log_unif, zpow_neg_one, inv_inv] at i
  refine ⟨φ, hφ.1, hφ.2, ?_⟩
  rw [← part_unif, ArtinSymbolMap.heckeCharacter_part_singleton c]
  exact eq_inv_of_mul_eq_one_right ((θ.map_mul _ _).symm.trans (unr _ i))

section
variable {A : Type} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A] [Finite A] {θ : k.fixingSubgroup →* A}

theorem heckeCharacter_part_eq_one_of_kummer (mu : ClassFieldsTheory.ContainsRootsOfUnity₂ k q) {d : kˣ} {y : Qb} (hy : y ^ q = (d : k)) (ker : ∀ g, θ g = 1 ↔ g.1 y = y) :
    Continuous θ ∧ ∀ v z, z ^ q = evU v (princ d) → ∀ x, ArtinSymbolMap.hk θ (part {v} x) = 1 := by
  obtain ⟨L, le, fd, yL, hL⟩ := ArtinSymbolMap.exists_adjoin (k := k) y
  simp only [← ker] at hL
  have cm (a b : k.fixingSubgroup) : a.1 * b.1 * a.1⁻¹ * b.1⁻¹ ∈ L.fixingSubgroup := (hL (a * b * a⁻¹ * b⁻¹)).2 (by
    simp only [θ.map_mul, θ.map_inv, mul_inv_cancel_comm, mul_inv_cancel])
  have ab : WeilDeligneTheory.AbG k L := ⟨le, fd, fun a ha b hb => cm ⟨a, ha⟩ ⟨b, hb⟩⟩
  have c : Continuous θ := C.Zeta.ArtinReciprocity.cont
    (Filter.mem_of_superset ((L.fixingSubgroup_isOpen.preimage continuous_subtype_val).mem_nhds L.fixingSubgroup.one_mem) fun g => (hL g).1)
  refine ⟨c, fun v z e x => ?_⟩
  obtain ⟨u, rfl⟩ := place_surjective₂ k v
  rw [evalUnits_princ_eq_evalIdele] at e
  have h : ∀ g (hg : g ∈ u.D ⊓ k.fixingSubgroup), θ ⟨g, hg.2⟩ = 1 := fun g hg => (ker _).2
    (ClassFieldsTheory.K.fix_loc ClassFieldsTheory.locGal (x := pt k u) (d := d) (z := z) (g := g) (NeZero.pos q) mu ab e hy yL ((C.Zeta.ArtinReciprocity.D_eq k u).le hg))
  rw [ArtinSymbolMap.heckeCharacter_part_singleton c]
  exact h _ (ArtinSymbolMap.sym_mem u _)

variable (c : Continuous θ) {L : IntermediateField ℚ Qb} [NumberField L] (h : k ≤ L) (ker : ∀ g, g.1 ∈ L.fixingSubgroup → θ g = 1)
include c h ker

theorem exists_ev_eq_nm_and_hk_eq_one (u : QPlace) (b : (Af L)ˣ) : ∃ x : (Af k)ˣ, ev (pl k u) x.1 = (pt k u).nm (pt L u) (ev (pl L u) b.1) ∧ ArtinSymbolMap.hk θ (part {pl k u} x) = 1 := by
  obtain ⟨w, m, r⟩ : ∃ w : (pt L u).W, w.1 ∈ L.fixingSubgroup ∧ WeilDeligneTheory.weilReciprocityMap (pt L u) w = evU (pl L u) b := ⟨_, (ArtinSymbolMap.sym_mem u b).2, ArtinSymbolMap.localReciprocity_symbol u b⟩
  obtain ⟨w', e⟩ : ∃ w' : (pt k u).W, w'.1 = w.1 := ⟨⟨w, WeilDeligneTheory.weilGroup_le_of_le h w.2⟩, rfl⟩
  obtain ⟨x, hx⟩ := ideleComponent_surjective (pl k u) (WeilDeligneTheory.weilReciprocityMap (pt k u) w')
  have le : (pt k u).IsLocalExtension (pt L u) := ⟨h, rfl⟩
  have n := WeilDeligneTheory.F.rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity _ _ le w' w e
  rw [← hx, r] at n
  refine ⟨x, n, .trans ?_ (ker ⟨w.1, IntermediateField.fixingSubgroup_antitone h m⟩ m)⟩
  open WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R in
  exact hecke_loc (k := k) ClassFieldsTheory.classFieldTheory_of_reciprocity c (pl k u) u.ideal u.isMaximal rfl w' _ (1, part {pl k u} x) e.symm (by rw [← atFinitePlace_evalUnits, hx]; exact localIdele_spec _ _)

theorem heckeCharacter_part_norm_eq_one {b : Lˣ} {d : kˣ} (e : (letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; Algebra.norm k b.1) = d.1) (v : Pl k) :
    ArtinSymbolMap.hk θ (part {v} (princ d)) = 1 := by
  suffices ∃ x : (Af k)ˣ, ev v x.1 = algebraMap k _ d.1 ∧ ArtinSymbolMap.hk θ (part {v} x) = 1 from
    let ⟨x, a, b⟩ := this; part_congr (v := v) (x := x) (y := princ d) (Units.ext a) ▸ b
  rw [← e, WeilDeligneTheory.F.norm_prod (c := (IntermediateField.inclusion h).toRingHom) v b.1]
  refine Finset.prod_induction _ (fun a => ∃ x : (Af k)ˣ, ev v x.1 = a ∧ ArtinSymbolMap.hk θ (part {v} x) = 1) ?_ ⟨1, (ev v).map_one, by simp only [MonoidHom.map_one]⟩ ?_
  · rintro _ _ ⟨x, rfl, a⟩ ⟨y, rfl, b⟩
    exact ⟨x * y, (ev v).map_mul _ _, by simp only [MonoidHom.map_mul, a, b, mul_one]⟩
  rintro ⟨w, m⟩ -
  obtain ⟨u, rfl⟩ := place_surjective₂ L w
  have le : (pt k u).IsLocalExtension (pt L u) := ⟨h, rfl⟩
  obtain rfl : v = pl k u := IsDedekindDomain.HeightOneSpectrum.ext ((Eq.symm (WeilDeligneTheory.F.mem_placesOverHom.1 m)).trans (WeilDeligneTheory.F.liesOver_inclusion_of_le le))
  obtain ⟨x, a, o⟩ := exists_ev_eq_nm_and_hk_eq_one c h ker u (princ b)
  exact ⟨x, a.trans (WeilDeligneTheory.F.localNorm_eq₂ (x := pt k u) (y := pt L u) h (WeilDeligneTheory.F.isContinuousExtension_placesOverHom ⟨_, m⟩) _), o⟩
end

variable [IsTotallyComplex k]

theorem exists_isKum (odd : Odd q) {ζ : k} (hζ : IsPrimitiveRoot ζ q) : ∃ Ψ, IsKum (q := q) ζ Ψ := by
  have pos := NeZero.pos q
  have hζ' := hζ.map_of_injective (algebraMap k Qb).injective
  have mu : ClassFieldsTheory.ContainsRootsOfUnity₂ k q := fun z h => by
    obtain ⟨i, -, rfl⟩ := hζ'.eq_pow_of_pow_eq_one h
    exact pow_mem ζ.2 i
  obtain ⟨θ, mul, h⟩ := exists_theta mu hζ'
  choose y hy using fun d : kˣ => IsAlgClosed.exists_pow_nat_eq ((d : k) : Qb) pos
  choose c loc using fun d => heckeCharacter_part_eq_one_of_kummer mu (hy d) fun g => (h d g _ (hy d)).2
  have unr : ∀ S ⊇ wild q k, ∀ d, IsSUnit S (princ d) → ∀ u, pl k u ∉ S → ∀ g : k.fixingSubgroup, ↑g ∈ u.I → θ d g = 1 :=
    fun S hS d hd u m g i => (h d g _ (hy d)).2.2
      (ClassFieldsTheory.K.fix_unr (v := pl k u) (g := g.1) (d := d) pos u.isMaximal rfl (fun h => m (hS h)) (val_of_mem S hd m) (hy d) g.2 i)
  refine ⟨fun d => ArtinSymbolMap.hk (θ d), fun d d' x => by simp only [ArtinSymbolMap.heckeCharacter_apply (c _), mul], fun d v o => ?_, loc, fun S hS d hd => ?_, fun S hS d hd v hv => ?_⟩
  · obtain ⟨L, le, b, fd, e, n⟩ := exists_radical k inferInstance odd (irred odd o) (hy d)
    have : NumberField L := { to_finiteDimensional := fd }
    exact heckeCharacter_part_norm_eq_one (c d) le (fun g m => (h d g _ (hy d)).2.2 (e ▸ m b)) (b := .mk0 b fun z => ClassFieldsTheory.K.root_ne pos (hy d) (e.symm.trans (congrArg Subtype.val z))) n v
  · obtain ⟨χ, cls, e, -⟩ := (ArtinSymbolMap.isRec (p := 2) (k := k)).chr S (θ d) (c d) (unr S hS d hd)
    rwa [show ArtinSymbolMap.hk (θ d) = χ from MonoidHom.ext fun x => (ArtinSymbolMap.heckeCharacter_apply (c d) x).trans (e x).symm]
  · obtain ⟨u, rfl⟩ := C.Zeta.ArtinReciprocity.place_surjective₂ k v
    obtain ⟨φ, m, fr, e⟩ := exists_frob (c d) u (unr S hS d hd u hv)
    rw [e]
    exact euler (algebraMap k Qb) _ (pl k u) u.ideal rfl (fun _ => rfl) (fun h => hv (hS h)) (φ := φ) (fun x => m x) fr hζ
      (val_of_mem S hd hv) fun y hy => (h d ⟨φ, m⟩ y hy).1

end IdeleCharacterComponents

theorem recip (k : IntermediateField ℚ Qb) [NumberField k] [IsTotallyComplex k] : Recip k := fun q σ S h x y pw => by
  rcases Nat.eq_or_lt_of_le h.odd.pos with rfl | lt
  · exact Subsingleton.elim (α := ZMod 1) _ _
  have : Fact (1 < q) := ⟨lt⟩
  obtain ⟨Ψ, e⟩ := IdeleCharacterComponents.exists_isKum h.odd h.root
  exact e.sym_eq h x y pw

end ArtinAllFields.EF.Sh.Meta
