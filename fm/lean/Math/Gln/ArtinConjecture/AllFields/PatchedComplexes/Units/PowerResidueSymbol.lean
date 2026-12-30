import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GlobalReciprocity.ClassFieldTheory
noncomputable section
namespace ArtinAllFields.Pat.UnitBasis
open ArtinSoluble NumberField Function ArtinAllFields.Cx ArtinAllFields.Cx.GlobalReciprocity ArtinAllFields.Cx.Lc
open ArtinSoluble.C.Zeta (pl)
variable {p : ℕ} [hp : Fact p.Prime]

section
variable {K : Type} [Field K] [NumberField K]

structure IsKum (ζ : K) (Ψ : Kˣ → (Af K)ˣ →* Multiplicative (ZMod p)) : Prop where
  mul : ∀ d d' x, Ψ (d * d') x = Ψ d x * Ψ d' x
  ker : ∀ d, (∀ x, Ψ d x = 1) → ∃ a, a ^ p = d
  loc : ∀ d v z, z ^ p = evU v (princ d) → Ψ d (unif v) = 1
  cls : ∀ S ⊇ wild p K, ∀ d, IsSUnit S (princ d) → IsClassFn S (Ψ d)
  res : ∀ S ⊇ wild p K, ∀ d, IsSUnit S (princ d) → ∀ v ∉ S,
    v.valuation K ((d : K) ^ ((Ideal.absNorm v.asIdeal - 1) / p) - ζ ^ (Ψ d (unif v)).toAdd.val) < 1

theorem euler (ι : K →+* Qb) (j : 𝓞 K →+* AlgebraicIntegers₃) (v : Pl K) (P : Ideal AlgebraicIntegers₃) [P.IsMaximal] (hv : v.asIdeal = P.comap j)
    (hj : ∀ x, (j x).1 = ι x) (tame : v ∉ wild p K) {φ : GQ} (fix : ∀ x, φ (ι x) = ι x) {N : ℕ} (fr : ∀ y : AlgebraicIntegers₃, φ • y - y ^ N ∈ P)
    {ζ d : K} (hζ : IsPrimitiveRoot ζ p) (hd : v.valuation K d = 1) {t : ℕ} (ht : ∀ y, y ^ p = ι d → φ y = ι ζ ^ t * y) :
    v.valuation K (d ^ ((N - 1) / p) - ζ ^ t) < 1 := by
  have pos := hp.out.pos
  have pr : P.IsPrime := inferInstance
  have mem : ∀ x : 𝓞 K, j x ∈ P ↔ v.valuation K (algebraMap _ K x) < 1 := fun x => by
    rw [← Ideal.mem_comap, ← hv]; exact (v.valuation_lt_one_iff_mem x).symm
  have fer : ∀ x, j x - j x ^ N ∈ P := fun x => by
    have e : φ • j x = j x := Subtype.ext (show φ (j x).1 = _ by rw [hj, fix])
    simpa only [e] using fr (j x)
  obtain ⟨z, rfl⟩ : ∃ z : 𝓞 K, algebraMap _ K z = ζ := ⟨hζ.toInteger, rfl⟩
  have hz : IsPrimitiveRoot (j z) p := .of_map_of_injective (f := Subalgebra.val _)
    (show IsPrimitiveRoot (j z).1 p from hj z ▸ hζ.map_of_injective ι.injective) Subtype.val_injective
  obtain ⟨n, rfl⟩ : ∃ n, N = p * n + 1 := by
    have := FrobeniusInertiaGalois₂.kummer_eq (P := P) (r := p) (y' := j z) (y := j z ^ N) (fun h => tame (show _ ∈ v.asIdeal by simpa [hv] using h))
      (Ideal.notMem_of_isUnit _ ((hz.isUnit pos.ne').pow _)) (by rw [pow_right_comm, hz.pow_eq_one, one_pow]) (fer z)
    have := hz.pow_inj hp.out.one_lt (N.mod_lt pos) (((pow_one _).trans this).trans (pow_eq_pow_mod N hz.pow_eq_one))
    exact ⟨N / p, by rw [this, Nat.div_add_mod]⟩
  rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ pos]
  obtain ⟨b, c, hb, e⟩ : ∃ b c : 𝓞 K, v.valuation K (algebraMap _ K b) = 1 ∧ algebraMap _ K c = d * algebraMap _ K b ^ p := by
    obtain ⟨a, b, h⟩ := v.exists_primeCompl_mul_eq_of_integer d hd.le
    exact ⟨b, a * b ^ (p - 1), (v.valuation_le_one _).eq_of_not_lt (mt (v.valuation_lt_one_iff_mem _).1 b.2),
      by rw [map_mul, ← h, map_pow, mul_assoc, mul_pow_sub_one pos.ne']⟩
  obtain ⟨y, hy, hφ⟩ : ∃ y : AlgebraicIntegers₃, y ^ p = j c ∧ φ • y = j z ^ t * y := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (ι d) pos
    have : (y * ι b) ^ p = (j c).1 := by rw [hj, mul_pow, hy, ← map_pow, ← map_mul]; exact congrArg ι e.symm
    exact ⟨⟨y * ι b, IsIntegral.of_pow pos (this ▸ (j c).2)⟩, Subtype.ext this,
      Subtype.ext (show φ (y * ι b) = (j z).1 ^ t * (y * ι b) by rw [map_mul, fix, ht y hy, hj, mul_assoc])⟩
  have h1 : j z ^ t - j c ^ n ∈ P := (pr.mem_or_mem (x := y) (by convert fr y using 1; rw [hφ, ← hy]; ring)).resolve_left fun h =>
    ((mem c).1 (hy ▸ P.pow_mem_of_mem h p pos)).ne (by rw [e, map_mul, map_pow, hb, hd, one_pow, one_mul])
  have h2 : 1 - j b ^ (p * n) ∈ P := (pr.mem_or_mem (x := j b) (by convert fer b using 1; ring)).resolve_left fun h => ((mem b).1 h).ne hb
  have := (mem (c ^ n - z ^ t * b ^ (p * n))).1 (by
    convert P.sub_mem (P.mul_mem_left (j z ^ t) h2) h1 using 1; simp only [map_sub, map_mul, map_pow]; ring)
  simp only [RingHom.map_sub, RingHom.map_mul, RingHom.map_pow, e] at this
  rwa [mul_pow, ← pow_mul, ← sub_mul, map_mul, map_pow, hb, one_pow, mul_one] at this

theorem part_unif (v : Pl K) : part {v} (unif v) = unif v := by rw [unif, part_part, Set.inter_self]

theorem log_unif (v : Pl K) : WithZero.log (Z.K.Ad.val v (unif v).1) = -1 := by rw [valuation_unif, if_pos rfl, WithZero.log_exp]

end

variable {k : IntermediateField ℚ Qb} [NumberField k]

theorem exists_theta (mu : ClassFieldsTheory.ContainsRootsOfUnity₂ k p) {ζ : Qb} (hζ : IsPrimitiveRoot ζ p) : ∃ θ : kˣ → k.fixingSubgroup →* Multiplicative (ZMod p),
    (∀ d d' g, θ (d * d') g = θ d g * θ d' g) ∧
    ∀ (d : kˣ) g (y : Qb), y ^ p = (d : k) → g.1 y = ζ ^ (θ d g)⁻¹.toAdd.val * y ∧ (θ d g = 1 ↔ g.1 y = y) := by
  have pos := hp.out.pos
  obtain ⟨χ, e⟩ : ∃ χ : k.fixingSubgroup →* kˣ →* Qbˣ, ∀ g (d : kˣ) (y : Qb), y ^ p = (d : k) → (χ g d : Qb) = g.1 y / y := ClassFieldsTheory.K.ex_pair pos mu
  obtain ⟨ι, hι⟩ : ∃ ι : Multiplicative (ZMod p) →* Qb, ∀ t, ι t = ζ ^ t⁻¹.toAdd.val :=
    ⟨(AddChar.zmodChar p hζ.pow_eq_one).toMonoidHom.comp invMonoidHom, fun _ => rfl⟩
  have inj : Injective ι := fun a b h => inv_injective (ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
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

theorem exists_frob {θ : k.fixingSubgroup →* Multiplicative (ZMod p)} (c : Continuous θ) (u : QPlace)
    (unr : ∀ g : k.fixingSubgroup, ↑g ∈ u.I → θ g = 1) : ∃ (φ : GQ) (h : φ ∈ k.fixingSubgroup),
      (∀ y : AlgebraicIntegers₃, φ • y - y ^ Ideal.absNorm (pl k u).asIdeal ∈ u.ideal) ∧ ArtinSymbolMap.hk θ (unif (pl k u)) = (θ ⟨φ, h⟩)⁻¹ := by
  obtain ⟨φ : GQ, hφ⟩ := open WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R in ex_frob k u.ideal
  have i := ((open WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R in isDeg_iff hφ).1 (ArtinSymbolMap.isDeg_sym u (unif (pl k u)))).1
  rw [log_unif, zpow_neg_one, inv_inv] at i
  refine ⟨φ, hφ.1, hφ.2, ?_⟩
  rw [← part_unif, ArtinSymbolMap.heckeCharacter_part_singleton c]
  exact eq_inv_of_mul_eq_one_right ((θ.map_mul _ _).symm.trans (unr _ i))

variable [IsTotallyComplex k]

theorem kummer_heckeCharacter_spec (mu : ClassFieldsTheory.ContainsRootsOfUnity₂ k p) {d : kˣ} {y : Qb} (hy : y ^ p = (d : k)) {θ : k.fixingSubgroup →* Multiplicative (ZMod p)}
    (ker : ∀ g, θ g = 1 ↔ g.1 y = y) : Continuous θ ∧ ((∀ x, ArtinSymbolMap.hk θ x = 1) → ∃ a, a ^ p = d) ∧
      ∀ v z, z ^ p = evU v (princ d) → ArtinSymbolMap.hk θ (unif v) = 1 := by
  obtain ⟨A, _, θ', L, -, ker', ab, fd, yL, hL⟩ := ArtinSymbolMap.exists_kummer mu hy
  replace hL := fun g => ((hL g).trans (ker' g)).trans (ker g).symm
  have c : Continuous θ := C.Zeta.ArtinReciprocity.cont
    (Filter.mem_of_superset ((L.fixingSubgroup_isOpen.preimage continuous_subtype_val).mem_nhds L.fixingSubgroup.one_mem) fun g => (hL g).1)
  refine ⟨c, fun pu => ?_, fun v z e => ?_⟩
  · have mem : y ∈ k := (InfiniteGalois.fixedField_fixingSubgroup k).le fun g => (ker g).1 <| by
      obtain ⟨a, g' : k.fixingSubgroup, e, m⟩ := ((ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.2 L ab).2 g
      have o := (ArtinSymbolMap.hecke_eq_heckeCharacter c a).trans (pu a.2)
      replace o : (θ g')⁻¹ = 1 := (open WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R in hecke_spec (k := k) c _ _ e).symm.trans o
      simpa only [θ.map_mul, θ.map_inv, o, one_mul] using (hL (g'⁻¹ * g)).1 m
    exact ⟨.mk0 ⟨y, mem⟩ fun e => ClassFieldsTheory.K.root_ne hp.out.pos hy (congrArg Subtype.val e), Units.ext (Subtype.ext hy)⟩
  · obtain ⟨u, rfl⟩ := C.Zeta.ArtinReciprocity.place_surjective₂ k v
    rw [evalUnits_princ_eq_evalIdele] at e
    have h : ∀ g (hg : g ∈ u.D ⊓ k.fixingSubgroup), θ ⟨g, hg.2⟩ = 1 := fun g hg => (ker _).2 (ArtinSymbolMap.fix_loc mu hy ab yL hg e)
    rw [← part_unif, ArtinSymbolMap.heckeCharacter_part_singleton c]
    exact h _ (ArtinSymbolMap.sym_mem u _)

theorem exists_isKum' {ζ : k} (hζ : IsPrimitiveRoot ζ p) : ∃ Ψ, IsKum (p := p) ζ Ψ := by
  have pos := hp.out.pos
  have hζ' := hζ.map_of_injective (algebraMap k Qb).injective
  have mu : ClassFieldsTheory.ContainsRootsOfUnity₂ k p := fun z h => by
    obtain ⟨i, -, rfl⟩ := hζ'.eq_pow_of_pow_eq_one h
    exact pow_mem ζ.2 i
  obtain ⟨θ, mul, h⟩ := exists_theta mu hζ'
  choose y hy using fun d : kˣ => IsAlgClosed.exists_pow_nat_eq ((d : k) : Qb) pos
  choose c ker loc using fun d => kummer_heckeCharacter_spec mu (hy d) fun g => (h d g _ (hy d)).2
  have unr : ∀ S ⊇ wild p k, ∀ d, IsSUnit S (princ d) → ∀ u, pl k u ∉ S → ∀ g : k.fixingSubgroup, ↑g ∈ u.I → θ d g = 1 :=
    fun S hS d hd u m g i => (h d g _ (hy d)).2.2
      (ClassFieldsTheory.K.fix_unr (v := pl k u) (g := g.1) (d := d) pos u.isMaximal rfl (fun h => m (hS h)) (val_of_mem S hd m) (hy d) g.2 i)
  refine ⟨fun d => ArtinSymbolMap.hk (θ d), fun d d' x => by simp only [ArtinSymbolMap.heckeCharacter_apply (c _), mul], ker, loc, fun S hS d hd => ?_, fun S hS d hd v hv => ?_⟩
  · obtain ⟨χ, cls, e, -⟩ := (ArtinSymbolMap.isRec (p := p) (k := k)).chr S (θ d) (c d) (unr S hS d hd)
    rwa [show ArtinSymbolMap.hk (θ d) = χ from MonoidHom.ext fun x => (ArtinSymbolMap.heckeCharacter_apply (c d) x).trans (e x).symm]
  · obtain ⟨u, rfl⟩ := C.Zeta.ArtinReciprocity.place_surjective₂ k v
    obtain ⟨φ, m, fr, e⟩ := exists_frob (c d) u (unr S hS d hd u hv)
    rw [e]
    exact euler (algebraMap k Qb) _ (pl k u) u.ideal rfl (fun _ => rfl) (fun h => hv (hS h)) (φ := φ) (fun x => m x) fr hζ
      (val_of_mem S hd hv) fun y hy => (h d ⟨φ, m⟩ y hy).1

theorem exists_isKum {E : ImagQuad p} (F : Fld E) (m : ℕ) : ∃ ζ : F.StageField m, IsPrimitiveRoot ζ p ∧ ∃ Ψ, IsKum (p := p) ζ Ψ :=
  have : IsTotallyComplex (F.field m) := (F.side m).totallyComplex
  (F.side m).mu.imp fun _ h => ⟨h, exists_isKum' (k := F.field m) h⟩

end ArtinAllFields.Pat.UnitBasis
