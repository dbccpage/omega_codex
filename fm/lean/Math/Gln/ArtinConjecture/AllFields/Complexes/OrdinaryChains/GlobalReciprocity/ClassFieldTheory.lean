import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.StageDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocityProof
noncomputable section
open scoped Classical
namespace ArtinAllFields.Cx.GlobalReciprocity
open ArtinSoluble NumberField Function Lc
open ArtinSoluble.C.Zeta (pl)
open ArtinSoluble.C.Zeta.ArtinReciprocity (pt place_surjective₂)

section
variable {K : Type} [Field K] [NumberField K] (S : Set (Pl K))

def SU : Subgroup (Af K)ˣ where
  carrier := {x | IsSUnit S x}
  one_mem' _ _ := map_one _
  mul_mem' a b v h := by rw [Units.val_mul, map_mul, a v h, b v h, one_mul]
  inv_mem' a v h := by rw [map_units_inv, a v h, inv_one]

def PrincipalSupSUnits : Subgroup (Af K)ˣ := princ.range ⊔ SU S

theorem part_mem_sUnits (x : (Af K)ˣ) : part S x ∈ SU S := fun v h => by rw [valuation_part, if_neg h]

theorem isOpen_sUnits : IsOpen (SU S : Set (Af K)ˣ) := by
  open WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R in
  convert (isOpen_idelesUnitOutside (k := K) S).preimage (Continuous.prodMk_right 1) using 1
  open WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R in
  exact Set.ext fun x => (mem_idelesUnitOutside₂ (S := S) (a := (1, x))).symm

open WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R in
theorem atFinitePlace_evalUnits (v : Pl K) (x : (Af K)ˣ) : atF v (evU v x) = (1, part {v} x) := by
  obtain ⟨a, b, c⟩ := localIdele_spec v (evU v x)
  refine Prod.ext a (idele_ext fun w => ?_)
  rw [evalUnits_part]
  split_ifs with h
  · obtain rfl : w = v := h
    exact Units.ext b
  · exact Units.ext (c w h)

section
open WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R
variable {A : Type} [CommGroup A] {χ : (Af K)ˣ →* A}

theorem snd_prin_eq_princ (a : Kˣ) : (WeilDeligneTheory.principalIdele₄ K a).2 = princ a := Units.ext rfl
theorem evalUnits_princ_eq_evalIdele (v : Pl K) (a : Kˣ) : evU v (princ a) = WeilDeligneTheory.evI v (WeilDeligneTheory.principalIdele₄ K a) := Units.ext rfl
theorem val_of_mem {a : Kˣ} (h : princ a ∈ SU S) {v} (m : v ∉ S) : v.valuation K a = 1 := (Z.K.Ad.val_alg a.1).symm.trans (h v m)

theorem comp_snd_prin_eq_one_of_isClassFn (h : IsClassFn S χ) (a : Kˣ) : χ.comp (.snd _ _) (WeilDeligneTheory.principalIdele₄ K a) = 1 := by simpa [snd_prin_eq_princ] using h.princ 1 a

theorem classFn_atFinitePlace_eq_one (h : IsClassFn S χ) {v} (m : v ∉ S) (b : CompletionUnits v) : χ.comp (.snd _ _) (atF v b.1) = 1 := by
  obtain ⟨b, hb⟩ := b
  obtain ⟨x, rfl⟩ : ∃ x, evU v x = b := ⟨(atF v b).2, Units.ext (localIdele_spec v b).2.1⟩
  have := h.unram 1 (part {v} x) fun v _ => by
    rw [valuation_part, ite_eq_right_iff]
    rintro rfl
    rw [mem_completionUnits_iff_valued, val_evalUnits] at hb
    rwa [Z.K.Ad.val_eq]
  rw [one_mul, part_part, Set.inter_singleton_of_mem (s := Sᶜ) m] at this
  simp only [atFinitePlace_evalUnits, MonoidHom.comp_apply, MonoidHom.coe_snd, this, χ.map_one]

theorem finiteIndex_principalSupSUnits (h : ((WeilDeligneTheory.principalIdele₄ K).range ⊔ IdelesUnitOutside₂ ∅).FiniteIndex) : (PrincipalSupSUnits S).FiniteIndex := by
  refine ⟨((PrincipalSupSUnits S).index_comap_of_surjective (f := (.snd _ _ : WeilDeligneTheory.IdeleGroup₄ K →* _)) Prod.snd_surjective).symm.trans_ne
    (Subgroup.finiteIndex_of_le (H := (WeilDeligneTheory.principalIdele₄ K).range ⊔ IdelesUnitOutside₂ ∅) (sup_le ?_ fun a h => ?_)).1⟩
  · rintro _ ⟨a, rfl⟩; exact Subgroup.mem_comap.2 (Subgroup.mem_sup_left ⟨a, (snd_prin_eq_princ a).symm⟩)
  · exact Subgroup.mem_comap.2 (Subgroup.mem_sup_right fun v _ => mem_idelesUnitOutside₂.1 h v id)

theorem eq_one_of_pic {p : ℕ} (pic : ∀ x, ∃ y, x / y ^ p ∈ PrincipalSupSUnits S) (pw : ∀ x, χ x ^ p = 1) (pr : ∀ a, χ (princ a) = 1)
    (su : ∀ x, IsSUnit S x → χ x = 1) (x) : χ x = 1 := by
  have pu : PrincipalSupSUnits S ≤ χ.ker := sup_le (by rintro _ ⟨a, rfl⟩; exact pr a) su
  obtain ⟨z, hz⟩ := pic x
  simpa only [MonoidHom.mem_ker, χ.map_div, χ.map_pow, pw, div_one] using pu hz
end

structure Rec (p : ℕ) [Fact p.Prime] (G : Subgroup GQ) (pl : QPlace → Pl K) (sym : QPlace → (Af K)ˣ → GQ) (art : (Af K)ˣ → G) : Prop where
  mem : ∀ u x, sym u x ∈ u.D ⊓ G
  chr : ∀ {A : Type} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A] (S : Set (Pl K)) (θ : G →* A), Continuous θ →
    (∀ u, pl u ∉ S → ∀ g : G, ↑g ∈ u.I → θ g = 1) →
    ∃ χ : (Af K)ˣ →* A, IsClassFn S χ ∧ (∀ x, χ x = θ (art x)) ∧ ∀ u x, χ (part {pl u} x) = θ ⟨_, (mem u x).2⟩
  gal : ∀ {A : Type} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A] [Finite A] (S : Set (Pl K)) (χ : (Af K)ˣ →* A), IsClassFn S χ →
    ∃ θ : G →* A, Continuous θ ∧ (∀ u, pl u ∉ S → ∀ g : G, ↑g ∈ u.I → θ g = 1) ∧ ∀ x, χ x = θ (art x)
  eps : ∀ x, eps p .univ ℤ_[p] x = Cheb.padicCyclotomicCharacter₂ p (art x)
  finite : ∀ S : Set (Pl K), (PrincipalSupSUnits S).FiniteIndex
  kummer : (∃ ζ : K, IsPrimitiveRoot ζ p) → ∀ S ⊇ wild p K, (∀ x, ∃ y, x / y ^ p ∈ PrincipalSupSUnits S) →
    ∀ d : Kˣ, princ d ∈ SU S → (∃ y, y ^ p = part S (princ d)) → ∃ a, a ^ p = d
end

namespace ArtinSymbolMap
open WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R
variable {p : ℕ} [hp : Fact p.Prime] {k : IntermediateField ℚ Qb} [NumberField k] {A : Type} [CommGroup A] {θ : k.fixingSubgroup →* A}

def art (x : (Af k)ˣ) : k.fixingSubgroup := (toAb_surj (WeilDeligneTheory.globalArtinMap₂ k (1, x))).choose⁻¹
def sym (u : QPlace) (x : (Af k)ˣ) : (pt k u).W := invFun (WeilDeligneTheory.weilReciprocityMap (pt k u)) (evU (pl k u) x)
def hk (θ : k.fixingSubgroup →* A) : (Af k)ˣ →* A := (WeilDeligneTheory.hecke k θ).comp (.inr _ _)

theorem localReciprocity_symbol (u) (x : (Af k)ˣ) : WeilDeligneTheory.weilReciprocityMap (pt k u) (sym u x) = evU (pl k u) x := invFun_eq (rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity _ _)
theorem sym_mem (u) (x : (Af k)ˣ) : (sym u x).1 ∈ u.D ⊓ k.fixingSubgroup := (C.Zeta.ArtinReciprocity.D_eq k u).ge (open WeilDeligneTheory in weilGroup_le_loc (sym u x).2)

theorem isDeg_sym (u) (x : (Af k)ˣ) : WeilDeligneTheory.IsDeg k u.ideal (sym u x).1 (WithZero.log (Z.K.Ad.val (pl k u) x.1)) := by
  have := ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity (pt k u) (sym u x)
  rw [localReciprocity_symbol] at this
  convert (open WeilDeligneTheory in isDeg_deg (sym u x).2)
  exact neg_injective this

theorem sym_mem_I {u} {x : (Af k)ˣ} (h : Z.K.Ad.val (pl k u) x.1 = 1) : (sym u x).1 ∈ u.I := by
  have := isDeg_sym u x
  rw [h, WithZero.log_one] at this
  exact ((open WeilDeligneTheory in isDeg_zero).1 this).1

theorem eps_of_isDeg {u : QPlace} {g : GQ} {n : ℤ} (t : pl k u ∉ wild p k) (h : WeilDeligneTheory.IsDeg k u.ideal g n) :
    ((Cheb.padicCyclotomicCharacter₂ p g : ℤ_[p]) : ℚ_[p]) = (Ideal.absNorm (pl k u).asIdeal : ℚ_[p]) ^ n := by
  have nm : (p : AlgebraicIntegers₃) ∉ u.ideal := fun h => t (Ideal.mem_comap.2 (by simpa using h))
  obtain ⟨φ : GQ, hφ⟩ := open WeilDeligneTheory in ex_frob k u.ideal
  have i := Cheb.padicCyclotomicCharacter_inertia (p := p) (v := u) (g := (φ ^ n)⁻¹ * g) (fun e => nm (e ▸ u.char_mem)) ((open WeilDeligneTheory in isDeg_iff hφ).1 h).1
  have e : (Cheb.padicCyclotomicCharacter₂ p φ : ℤ_[p]) = Ideal.absNorm (pl k u).asIdeal := Cheb.padicCyclotomicCharacter_eq_natCast fun j z hz => by
    obtain ⟨y, rfl⟩ : ∃ y : AlgebraicIntegers₃, y.1 = z := ⟨⟨z, IsIntegral.of_pow (pow_pos hp.out.pos j) (hz ▸ isIntegral_one)⟩, rfl⟩
    have hy : y ^ p ^ j = 1 := Subtype.ext hz
    have P := u.isMaximal.isPrime
    exact congrArg Subtype.val (FrobeniusInertiaGalois₂.kummer_eq (P := u.ideal) (r := p ^ j) (y' := φ • y) (y := y ^ Ideal.absNorm (pl k u).asIdeal)
      (fun h => nm (P.mem_of_pow_mem j (by simpa using h)))
      (Ideal.notMem_of_isUnit _ ((IsUnit.of_pow_eq_one hy (pow_pos hp.out.pos j).ne').pow _))
      (by rw [← smul_pow', pow_right_comm, hy, one_pow, smul_one]) (hφ.2 y))
  rw [map_mul, map_inv, inv_mul_eq_one, map_zpow] at i
  rw [← i, ← PadicInt.coe_natCast, ← e]
  exact map_zpow ((PadicInt.Coe.ringHom (p := p)).toMonoidHom.comp (Units.coeHom _)) _ n

variable [TopologicalSpace A] [T2Space A]

theorem heckeCharacter_apply (c : Continuous θ) (x) : hk θ x = θ (art x) :=
  (hecke_spec (k := k) c _ _ (toAb_surj (WeilDeligneTheory.globalArtinMap₂ k (1, x))).choose_spec).trans (map_inv θ _).symm

theorem heckeCharacter_part_singleton (c : Continuous θ) (u x) : hk θ (part {pl k u} x) = θ ⟨_, (sym_mem u x).2⟩ :=
  hecke_loc (k := k) ClassFieldsTheory.classFieldTheory_of_reciprocity c (pl k u) u.ideal u.isMaximal rfl (sym u x) _ (1, part {pl k u} x) rfl
    (by rw [← atFinitePlace_evalUnits, ← localReciprocity_symbol]; exact localIdele_spec _ _)

theorem continuous_hecke [IsTopologicalGroup A] (c : Continuous θ) : Continuous (WeilDeligneTheory.hecke k θ) :=
  let ⟨_, h, _, e⟩ := hecke_lift (k := k) c; (h.comp (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).1).inv.congr fun a => (e a).symm

theorem continuous_heckeCharacter [IsTopologicalGroup A] (c : Continuous θ) : Continuous (hk θ) := (continuous_hecke c).comp (.prodMk_right 1)

theorem heckeCharacter_eq_one [IsTopologicalGroup A] (c : Continuous θ) {x : (Af k)ˣ} (h : ∀ u, hk θ (part {pl k u} x) = 1) : hk θ x = 1 :=
  mem_of_loc (Z := (WeilDeligneTheory.hecke k θ).ker) (a := (1, x)) (isClosed_eq (continuous_hecke c) continuous_const) (Subgroup.one_mem _)
    ((place_surjective₂ k).forall.2 fun u => (congrArg (WeilDeligneTheory.hecke k θ) (atFinitePlace_evalUnits _ x)).trans (h u))

theorem heckeCharacter_part_compl_of_unramified [IsTopologicalGroup A] (c : Continuous θ) {S : Set (Pl k)} (unr : ∀ u, pl k u ∉ S → ∀ g : k.fixingSubgroup, ↑g ∈ u.I → θ g = 1)
    {x} (h : IsSUnit S x) : hk θ (part Sᶜ x) = 1 := heckeCharacter_eq_one c fun u => by
  rw [part_part]
  by_cases m : pl k u ∈ Sᶜ
  · rw [Set.singleton_inter_of_mem m, heckeCharacter_part_singleton c]; exact unr u m _ (sym_mem_I (h _ m))
  · rw [Set.singleton_inter_of_notMem m, part_empty, MonoidHom.map_one]

variable [IsTotallyComplex k]

theorem hecke_eq_heckeCharacter (c : Continuous θ) (a : WeilDeligneTheory.IdeleGroup₄ k) : WeilDeligneTheory.hecke k θ a = hk θ a.2 := by
  obtain ⟨⟨a, b⟩, x⟩ := a
  obtain rfl : a = 1 := funext fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2).elim
  obtain ⟨Φ, -, -, e⟩ := hecke_lift (k := k) c
  refine (congrArg _ (Prod.fst_mul_snd _).symm).trans ((MonoidHom.map_mul ..).trans (mul_eq_right.2 ((e _).trans ?_)))
  simp [(globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.2.2]

theorem hk_princ_eq_one (c : Continuous θ) (a : kˣ) : hk θ (princ a) = 1 := by
  obtain ⟨Φ, -, -, e⟩ := hecke_lift (k := k) c
  exact (hecke_eq_heckeCharacter c (WeilDeligneTheory.principalIdele₄ k a)).symm.trans ((e _).trans (by rw [(ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.1, map_one, inv_one]))

theorem eps_eq_epsQ_artin (x : (Af k)ˣ) : eps p .univ ℤ_[p] x = Cheb.padicCyclotomicCharacter₂ p (art x) := by
  let θ := (Cheb.padicCyclotomicCharacter₂ p).toMonoidHom.comp k.fixingSubgroup.subtype
  have c : Continuous θ := (Cheb.padicCyclotomicCharacter₂ p).continuous.comp continuous_subtype_val
  suffices h : IsEps p (hk θ) by
    rw [eps, ExistsUnique.unique (p := IsEps (K := k) p) (existsUnique_eps inferInstance) (Classical.epsilon_spec ⟨_, h⟩) h, MonoidHom.comp_apply, MonoidHom.comp_apply, part_univ, heckeCharacter_apply c]
    rfl
  refine ⟨continuous_heckeCharacter c, hk_princ_eq_one c, fun x w => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (Pl k), ∀ v ∉ T, v ∉ wild p k ∧ Z.K.Ad.val v x.1 = 1 :=
    have f := Filter.eventually_cofinite.1 ((finite_wild p k).eventually_cofinite_notMem.and (IsDedekindDomain.FiniteAdeleRing.isUnit_iff.1 x.isUnit).2)
    ⟨f.toFinset, fun v h => not_not.1 (mt f.mem_toFinset.2 h)⟩
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ (mulSupport_subset_iff'.2 fun v h => by simp [(hT v h).2])]
  have o := heckeCharacter_part_compl_of_unramified c (S := T) (x := x) (fun u h g i => Units.ext (Subtype.ext
    ((eps_of_isDeg (hT _ h).1 ((open WeilDeligneTheory in isDeg_zero).2 ⟨i, g.2⟩)).trans (zpow_zero _)))) fun v h => (hT v h).2
  have e : part (T : Set (Pl k)) x = ∏ v ∈ T, part {v} x := idele_ext fun v => by simp
  conv_lhs => rw [← part_mul_compl (T : Set (Pl k)) x, MonoidHom.map_mul, o, mul_one, e]
  refine (map_prod (((PadicInt.Coe.ringHom (p := p)).toMonoidHom.comp (Units.coeHom _)).comp (hk θ)) _ _).trans (Finset.prod_congr rfl fun v _ => ?_)
  by_cases m : v ∈ wild p k
  · have e := valuation_part (wild p k) v x
    rw [if_pos m, w] at e
    rw [← Set.singleton_inter_of_mem m, ← part_part, w, ← e]
    simp
  · obtain ⟨u, rfl⟩ := place_surjective₂ k v
    rw [MonoidHom.comp_apply, heckeCharacter_part_singleton c]
    exact eps_of_isDeg m (isDeg_sym u x)

omit [IsTotallyComplex k] in
theorem exists_adjoin (y : Qb) : ∃ L : IntermediateField ℚ Qb, k ≤ L ∧ FiniteDimensional ℚ L ∧ y ∈ L ∧
    ∀ g : k.fixingSubgroup, g.1 ∈ L.fixingSubgroup ↔ g.1 y = y := by
  obtain ⟨M, _, m, h⟩ : ∃ M : IntermediateField ℚ Qb, FiniteDimensional ℚ M ∧ y ∈ M ∧ ∀ g : GQ, g ∈ M.fixingSubgroup ↔ g y = y :=
    ⟨.adjoin ℚ {y}, FrobeniusInertiaGalois₂.fd_adjoin y, IntermediateField.mem_adjoin_simple_self ℚ y, fun g => FrobeniusInertiaGalois₂.mem_Gal_adjoin (y := y) (g := g)⟩
  exact ⟨k ⊔ M, le_sup_left, IntermediateField.finiteDimensional_sup k M, le_sup_right (a := k) (b := M) m,
    fun g => by rw [IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf, and_iff_right g.2, h]⟩

omit [IsTotallyComplex k] in
theorem exists_kummer (mu : ClassFieldsTheory.ContainsRootsOfUnity₂ k p) {d : kˣ} {y : Qb} (hy : y ^ p = (d : k)) :
    ∃ (A : Type) (_ : CommGroup A) (θ : k.fixingSubgroup →* A) (L : IntermediateField ℚ Qb), (∀ g, θ g ^ p = 1) ∧ (∀ g, θ g = 1 ↔ g.1 y = y) ∧
      WeilDeligneTheory.AbG k L ∧ FiniteDimensional ℚ L ∧ y ∈ L ∧ ∀ g, g.1 ∈ L.fixingSubgroup ↔ θ g = 1 := by
  have pos := hp.out.pos
  have y0 := ClassFieldsTheory.K.root_ne pos hy
  obtain ⟨A, _, θ, pw, ker⟩ : ∃ (A : Type) (_ : CommGroup A) (θ : k.fixingSubgroup →* A), (∀ g, θ g ^ p = 1) ∧ ∀ g, θ g = 1 ↔ g.1 y = y := by
    obtain ⟨χ, e⟩ : ∃ χ : k.fixingSubgroup →* kˣ →* Qbˣ, ∀ g (d : kˣ) (y : Qb), y ^ p = (d : k) → (χ g d : Qb) = g.1 y / y := ClassFieldsTheory.K.ex_pair pos mu
    refine ⟨Qbˣ, inferInstance, χ.flip d, fun g => ?_, fun g => ?_⟩ <;> rw [MonoidHom.flip_apply, ← Units.val_eq_one]
    · rw [Units.val_pow_eq_pow_val, e g d y hy]; exact ClassFieldsTheory.K.root_mu (k := k) (g := g.1) pos g.2 hy
    · rw [e g d y hy, div_eq_one_iff_eq y0]
  obtain ⟨L, le, fd, yL, hL⟩ := exists_adjoin (k := k) y
  simp only [← ker] at hL
  have cm (a b : k.fixingSubgroup) : a.1 * b.1 * a.1⁻¹ * b.1⁻¹ ∈ L.fixingSubgroup := (hL (a * b * a⁻¹ * b⁻¹)).2 (by
    simp only [θ.map_mul, θ.map_inv, mul_inv_cancel_comm, mul_inv_cancel])
  have ab : WeilDeligneTheory.AbG k L := ⟨le, fd, fun a ha b hb => cm ⟨a, ha⟩ ⟨b, hb⟩⟩
  exact ⟨A, inferInstance, θ, L, pw, ker, ab, fd, yL, hL⟩

omit [IsTotallyComplex k] in
theorem fix_loc (mu : ClassFieldsTheory.ContainsRootsOfUnity₂ k p) {d : kˣ} {y : Qb} (hy : y ^ p = (d : k)) {L} (ab : WeilDeligneTheory.AbG k L) (yL : y ∈ L) {u : QPlace} {g}
    (hg : g ∈ u.D ⊓ k.fixingSubgroup) {z} (e : z ^ p = WeilDeligneTheory.evI (pl k u) (WeilDeligneTheory.principalIdele₄ k d)) : g y = y :=
  ClassFieldsTheory.K.fix_loc ClassFieldsTheory.locGal (x := pt k u) (d := d) (z := z) (g := g) hp.out.pos mu ab e hy yL ((C.Zeta.ArtinReciprocity.D_eq k u).le hg)

theorem kummer (mu : ∃ ζ : k, IsPrimitiveRoot ζ p) (S) (hS : wild p k ⊆ S) (pic : ∀ x, ∃ y, x / y ^ p ∈ PrincipalSupSUnits S) (d : kˣ) (hd : princ d ∈ SU S)
    (loc : ∃ y, y ^ p = part S (princ d)) : ∃ a, a ^ p = d := by
  have pos := hp.out.pos
  obtain ⟨ζ, hζ⟩ := mu
  have mu : ClassFieldsTheory.ContainsRootsOfUnity₂ k p := fun z h => by
    obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective (algebraMap k Qb).injective).eq_pow_of_pow_eq_one h
    exact pow_mem ζ.2 i
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((d : k) : Qb) pos
  have y0 := ClassFieldsTheory.K.root_ne pos hy
  obtain ⟨A, _, θ, L, pw, ker, ab, fd, yL, hL⟩ := exists_kummer mu hy
  let : TopologicalSpace A := ⊥
  have := discreteTopology_bot A
  have c : Continuous θ := continuous_of_continuousAt_one θ (Filter.EventuallyEq.continuousAt (y := 1)
    (Filter.mem_of_superset ((L.fixingSubgroup_isOpen.preimage continuous_subtype_val).mem_nhds L.fixingSubgroup.one_mem) fun g => (hL g).1))
  have pu := eq_one_of_pic S (χ := hk θ) pic (fun x => by rw [heckeCharacter_apply c, pw]) (hk_princ_eq_one c) fun x hx => heckeCharacter_eq_one c fun u => by
    suffices h : ∀ g (hg : g ∈ u.D ⊓ k.fixingSubgroup), (pl k u ∉ S → g ∈ u.I) → θ ⟨g, hg.2⟩ = 1 from
      (heckeCharacter_part_singleton c u x).trans (h _ (sym_mem u x) fun m => sym_mem_I (u := u) (x := x) (hx _ m))
    refine fun g hg i => (ker _).2 ?_
    by_cases m : pl k u ∈ S
    · obtain ⟨z, e⟩ := loc
      replace e := congrArg (evU (pl k u)) e
      rw [MonoidHom.map_pow, evalUnits_part, if_pos m, evalUnits_princ_eq_evalIdele] at e
      exact fix_loc mu hy ab yL hg e
    · exact ClassFieldsTheory.K.fix_unr (v := pl k u) (g := g) (d := d) pos u.isMaximal rfl (fun h => m (hS h)) (val_of_mem S hd m) hy hg.2 (i m)
  have mem : y ∈ k := (InfiniteGalois.fixedField_fixingSubgroup k).le fun g => (ker g).1 <| by
    obtain ⟨a, g' : k.fixingSubgroup, e, m⟩ := ((ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.2 L ab).2 g
    have o := (hecke_eq_heckeCharacter c a).trans (pu a.2)
    replace o : (θ g')⁻¹ = 1 := (hecke_spec (k := k) c _ _ e).symm.trans o
    simpa only [map_mul, map_inv, o, one_mul] using (hL (g'⁻¹ * g)).1 m
  exact ⟨.mk0 ⟨y, mem⟩ fun e => y0 congr($(e).1), Units.ext (Subtype.ext hy)⟩

theorem isRec : Rec p k.fixingSubgroup (pl k) (fun u x => (sym u x).1) art where
  mem := sym_mem
  chr S θ c unr := ⟨hk θ, ⟨(IsLocallyConstant.iff_continuous _).2 (continuous_heckeCharacter c), fun x a => by rw [MonoidHom.map_mul, hk_princ_eq_one c, mul_one],
    fun x u h => by rw [MonoidHom.map_mul, heckeCharacter_part_compl_of_unramified c unr h, mul_one]⟩, heckeCharacter_apply c, heckeCharacter_part_singleton c⟩
  gal S χ h := by
    obtain ⟨θ, c, e⟩ := CFT.exists_hecke (k := k) (χ.comp (.snd _ _)) (h.smooth.continuous.comp continuous_snd) fun a =>
      comp_snd_prin_eq_one_of_isClassFn S h a
    refine ⟨θ, c, fun u m g i => (CFT.hecke_inertiaReciprocity c (pl k u) u.ideal u.isMaximal rfl g i).symm.trans ?_,
      fun x => (DFunLike.congr_fun e (1, x)).symm.trans (heckeCharacter_apply c x)⟩
    exact (DFunLike.congr_fun e _).trans (classFn_atFinitePlace_eq_one S h m _)
  eps := eps_eq_epsQ_artin
  finite S := finiteIndex_principalSupSUnits S ⟨CFT.classNo_ne (k := k)⟩
  kummer := kummer

end ArtinSymbolMap

theorem exists_rec {p : ℕ} [Fact p.Prime] {E : ImagQuad p} (F : Fld E) (m : ℕ) :
    ∃ art, Rec p (F.field m).fixingSubgroup (F.under m) (F.symbol m) art :=
  have : IsTotallyComplex (F.field m) := (F.side m).totallyComplex
  ⟨ArtinSymbolMap.art (k := F.field m), ArtinSymbolMap.isRec (k := F.field m)⟩

end ArtinAllFields.Cx.GlobalReciprocity
