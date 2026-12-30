import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.BaseLevelHeckeMatrices
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.GroupRingForms
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
section

open AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
variable {l : ℕ} [Fact l.Prime]

theorem gr_sep (E : Cf l) (q N : ℕ) (x : PolarisedDeformation.DiamondGroupRing E q N)
    (h : ∀ ψ : PolarisedDeformation.DiamondGroupRing E q N →ₐ[OE E] Ql l, ψ x = 0) : x = 0 := by
  haveI : NeZero (l ^ N) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  let G := Multiplicative (Fin q → ZMod (l ^ N))
  haveI : CharZero (Ql l) := algebraRat.charZero _
  haveI : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  haveI : NeZero ((Monoid.exponent G : ℕ) : Ql l) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G (Ql l)
  haveI : Finite (G →* (Ql l)ˣ) := Finite.of_equiv _ e.symm.toEquiv
  haveI := Fintype.ofFinite (G →* (Ql l)ˣ)
  let ψ : (G →* (Ql l)ˣ) → (PolarisedDeformation.DiamondGroupRing E q N →ₐ[OE E] Ql l) := fun φ =>
    AddMonoidAlgebra.lift _ _ _ ((Units.coeHom _).comp φ)
  have orth : ∀ a : G, a ≠ 1 → ∑ φ : G →* (Ql l)ˣ, ((φ a : (Ql l)ˣ) : Ql l) = 0 := fun a ha => by
    obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G (Ql l) ha
    have e1 : ∑ φ : G →* (Ql l)ˣ, ((φ a : (Ql l)ˣ) : Ql l) =
        ((χ a : (Ql l)ˣ) : Ql l) * ∑ φ : G →* (Ql l)ˣ, ((φ a : (Ql l)ˣ) : Ql l) := by
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft χ) _ _ fun φ => ?_).symm
      simp
    have e2 : (1 - ((χ a : (Ql l)ˣ) : Ql l)) * ∑ φ : G →* (Ql l)ˣ, ((φ a : (Ql l)ˣ) : Ql l) = 0 := by
      rw [sub_mul, one_mul, ← e1, sub_self]
    refine (mul_eq_zero.1 e2).resolve_left fun h0 => hχ ?_
    exact Units.ext (by simpa using (sub_eq_zero.1 h0).symm)
  have ψa : ∀ φ, ψ φ x = ∑ g ∈ x.coeff.support, ((x.coeff g : OE E) : Ql l) * ((φ (Multiplicative.ofAdd g) : (Ql l)ˣ) : Ql l) :=
    fun φ => by
      simp only [ψ, AddMonoidAlgebra.lift_apply', Finsupp.sum]
      rfl
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  have key : ∑ φ : G →* (Ql l)ˣ, ((φ (Multiplicative.ofAdd m)⁻¹ : (Ql l)ˣ) : Ql l) * ψ φ x =
      ((x.coeff m : OE E) : Ql l) * (Fintype.card (G →* (Ql l)ˣ) : Ql l) := by
    simp only [ψa, Finset.mul_sum]
    rw [Finset.sum_comm]
    have one : ∀ g ∈ x.coeff.support, ∑ φ : G →* (Ql l)ˣ, ((φ (Multiplicative.ofAdd m)⁻¹ : (Ql l)ˣ) : Ql l) *
        (((x.coeff g : OE E) : Ql l) * ((φ (Multiplicative.ofAdd g) : (Ql l)ˣ) : Ql l)) =
        if g = m then ((x.coeff g : OE E) : Ql l) * (Fintype.card (G →* (Ql l)ˣ) : Ql l) else 0 := fun g _ => by
      have e3 : ∀ φ : G →* (Ql l)ˣ, ((φ (Multiplicative.ofAdd m)⁻¹ : (Ql l)ˣ) : Ql l) *
          (((x.coeff g : OE E) : Ql l) * ((φ (Multiplicative.ofAdd g) : (Ql l)ˣ) : Ql l)) =
          ((x.coeff g : OE E) : Ql l) * ((φ ((Multiplicative.ofAdd m)⁻¹ * Multiplicative.ofAdd g) : (Ql l)ˣ) : Ql l) := fun φ => by
        rw [map_mul, Units.val_mul]; ring
      simp only [e3, ← Finset.mul_sum]
      split_ifs with hg
      · subst hg; simp
      · rw [orth _ fun h1 => hg ?_, mul_zero]
        have := inv_mul_eq_one.1 h1
        exact (Multiplicative.ofAdd.injective this).symm
    rw [Finset.sum_congr rfl one, Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · have : x.coeff m = 0 := by simpa using hm
      simp [this]
  simp only [h, mul_zero, Finset.sum_const_zero] at key
  have hc : (Fintype.card (G →* (Ql l)ˣ) : Ql l) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have := (mul_eq_zero.1 key.symm).resolve_right hc
  exact Subtype.ext (by simpa using this)

end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

lemma q2_w_inj : Function.Injective d.w := fun i j h => by
  by_contra hne
  have := d.w_apart i j (Ne.symm hne)
  rw [h] at this
  exact UnitaryFormTowers.not_apart_self _ this

lemma mem_taylorWilesPlaces {v : Pl c.L} : v ∈ d.TaylorWilesPlaces₄ ↔ ∃ i, d.w i = v := by simp [TaylorWilesPlaces₄]

lemma good_of_mem_taylorWilesPlaces {v : Pl c.L} (h : v ∈ d.TaylorWilesPlaces₄) : Gd c.F c.T v := by
  obtain ⟨i, rfl⟩ := d.mem_taylorWilesPlaces.1 h; exact d.taylorWilesPlace_good i

lemma apart_of_mem_taylorWilesPlaces {v v' : Pl c.L} (h : v ∈ d.TaylorWilesPlaces₄) (h' : v' ∈ d.TaylorWilesPlaces₄) (hne : v ≠ v') : Apart c.F v v' := by
  obtain ⟨i, rfl⟩ := d.mem_taylorWilesPlaces.1 h
  obtain ⟨j, rfl⟩ := d.mem_taylorWilesPlaces.1 h'
  exact d.w_apart i j fun e => hne (e ▸ rfl)

lemma q2_n_le (i : Fin d.q) : d.n i ≤ c.a := by
  refine (Multiset.count_le_card _ _).trans ?_
  refine (Polynomial.card_roots' _).trans ?_
  rw [Matrix.charpoly_natDegree_eq_dim]; simp

lemma blockIndex_monotone_and_lt (v : Pl c.L) (h : ∃ i, d.w i = v) : Monotone (d.bQ v) ∧ ∀ i, d.bQ v i < c.a := by
  have hn := d.q2_n_le (d.idx v h)
  simp only [bQ, dif_pos h]
  split_ifs with e
  · exact ⟨fun _ _ _ => le_rfl, fun i => by have := i.2; simp; omega⟩
  · refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have := Fin.le_def.1 hij
      simp only [b2]; split_ifs <;> omega
    · have := i.2
      simp only [b2]; split_ifs <;> omega

lemma ℓ_spec (v : Pl c.L) (h : ∃ i, d.w i = v) :
    (∀ x y, Valued.v x = 1 → Valued.v y = 1 → d.ℓ v (x * y) = d.ℓ v x + d.ℓ v y) ∧
    ∀ x, Valued.v (x - 1) < 1 → d.ℓ v x = 0 := by
  obtain ⟨i, rfl⟩ := id h
  have hd : c.l ^ d.N ∣ Ideal.absNorm (d.w i).asIdeal - 1 :=
    (pow_dvd_pow _ (by omega)).trans (d.w_norm i)
  have e : d.ℓ (d.w i) = Classical.choose (c.tameLog c.L (d.w i) (c.l ^ d.N)
      (pow_pos (Fact.out : c.l.Prime).pos _) hd) := by
    simp only [ℓ, dif_pos hd]
  have := Classical.choose_spec (c.tameLog c.L (d.w i) (c.l ^ d.N) (pow_pos (Fact.out : c.l.Prime).pos _) hd)
  rw [e]
  exact ⟨this.1, this.2.1⟩

lemma χA_tame (v : Pl c.L) (h : ∃ i, d.w i = v) (j : Fin c.a) : IsTameChar v (d.χA v j) := by
  obtain ⟨h1, h2⟩ := d.ℓ_spec v h
  by_cases e : j.val = blk c.a (d.n (d.idx v h))
  · have hχ : ∀ y, d.χA v j y = AddMonoidAlgebra.single (Pi.single (d.idx v h) (d.ℓ v y)) 1 := fun y => by
      simp only [χA, dif_pos h, if_pos e]
    refine ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩
    · rw [hχ, h2 1 (by simp)]; simp [AddMonoidAlgebra.one_def]
    · rw [hχ, hχ, hχ, h1 x y hx hy, AddMonoidAlgebra.single_mul_single, Pi.single_add, mul_one]
    · rw [hχ, h2 x hx]; simp [AddMonoidAlgebra.one_def]
  · have hχ : ∀ y, d.χA v j y = 1 := fun y => by simp only [χA, dif_pos h, if_neg e]
    exact ⟨hχ 1, fun x y _ _ => by simp [hχ], fun x _ => hχ x⟩

lemma q2_adm {A' : Type} [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') :
    Adm c.F c.T d.TaylorWilesPlaces₄ d.bQ (fun v j y => φ (d.χA v j y)) :=
  ⟨fun v hv => ⟨d.good_of_mem_taylorWilesPlaces hv, (d.blockIndex_monotone_and_lt v (d.mem_taylorWilesPlaces.1 hv)).1, (d.blockIndex_monotone_and_lt v (d.mem_taylorWilesPlaces.1 hv)).2,
    fun j => GroupRingTwist.tame_map φ (d.χA_tame v (d.mem_taylorWilesPlaces.1 hv) j)⟩, fun _ h _ h' e => d.apart_of_mem_taylorWilesPlaces h h' e⟩

lemma admissible_taylorWilesPlaces_one (A' : Type) [CommRing A'] : Adm c.F c.T d.TaylorWilesPlaces₄ d.bQ (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A') :=
  ⟨fun v hv => ⟨d.good_of_mem_taylorWilesPlaces hv, (d.blockIndex_monotone_and_lt v (d.mem_taylorWilesPlaces.1 hv)).1, (d.blockIndex_monotone_and_lt v (d.mem_taylorWilesPlaces.1 hv)).2,
    fun j => ⟨rfl, fun _ _ _ _ => by simp, fun _ _ => rfl⟩⟩, fun _ h _ h' e => d.apart_of_mem_taylorWilesPlaces h h' e⟩

instance grLocal : IsLocalRing (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := (c.gRloc c.l c.E d.q d.N c.res.fd).1

lemma groupRing_completeLocal : IsCompleteNoetherianLocal₇ (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := by
  obtain ⟨i, h, -⟩ := c.gRloc c.l c.E d.q d.N c.res.fd
  exact h

lemma gr_max (x : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    x ∈ maximalIdeal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) ↔ ‖(PolarisedDeformation.aug c.E d.q d.N x : Ql c.l)‖ < 1 := by
  obtain ⟨i, -, h⟩ := c.gRloc c.l c.E d.q d.N c.res.fd
  exact h x

def τA (k : c.κ) (g : c.Γ) : Matrix c.ι c.ι (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := (c.τ k g).map d.alg

lemma repOn_groupRing_coefficients (k : c.κ) : RepOn c.U (d.τA k) := repOn_map (c.𝒜 k).rep d.alg

def twA (k : c.κ) : c.Γ → Matrix c.ι c.ι (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := GroupRingTwist.twG c.D d.TaylorWilesPlaces₄ d.bQ d.χA (d.τA k)

theorem exists_basis_levelForms (k : c.κ) : ∃ (D : ℕ) (b : Fin D → c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N),
    ∀ (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'),
    LinearIndependent A' (fun i => pf φ (b i)) ∧
      Submodule.span A' (Set.range fun i => pf φ (b i)) =
        d.TaylorWilesLevelForms k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y)) := by
  have hrep := GroupRingTwist.repOn_twistedRep c.D (d.q2_adm (RingHom.id _)) (d.repOn_groupRing_coefficients k)
  have hsm : Small (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) c.Δ (c.D.lev d.TaylorWilesPlaces₄ d.bQ) :=
    IntegralTwistedLevel.small_sub d.alg inf_le_left (IntegralTwistedLevel.lev_fin c.D (d.admissible_taylorWilesPlaces_one (Ql c.l))) (c.𝒜 k).small
  obtain ⟨D, b, h⟩ := c.formsFreeBaseChange₂ c.Γ _ c.ι c.Δ _ (d.twA k) hrep hsm
  refine ⟨D, b, fun A' _ φ => ⟨(h A' φ).1, ?_⟩⟩
  rw [(h A' φ).2, TaylorWilesLevelForms, GroupRingTwist.levelForms_eq_algebraicForms_twist]
  congr 1
  funext g
  rw [twA, GroupRingTwist.twistedRep_map]
  congr 1

def DA (k : c.κ) : ℕ := Classical.choose (d.exists_basis_levelForms k)
def bA (k : c.κ) : Fin (d.DA k) → c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N :=
  Classical.choose (Classical.choose_spec (d.exists_basis_levelForms k))

lemma levelFormsBasis_spec (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') :
    LinearIndependent A' (fun i => pf φ (d.bA k i)) ∧
      Submodule.span A' (Set.range fun i => pf φ (d.bA k i)) =
        d.TaylorWilesLevelForms k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y)) :=
  Classical.choose_spec (Classical.choose_spec (d.exists_basis_levelForms k)) A' φ

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section
variable {l : ℕ} [Fact l.Prime]

instance lpow_ne (l : ℕ) [Fact l.Prime] (N : ℕ) : NeZero (l ^ N) :=
  ⟨(pow_pos (Fact.out : l.Prime).pos N).ne'⟩

lemma root_ex (l : ℕ) [Fact l.Prime] (N : ℕ) : ∃ z : Ol l, IsPrimitiveRoot z (l ^ N) := by
  have : NeZero ((l ^ N : ℕ) : Ql l) := ⟨by
    have := (Fact.out : l.Prime).pos
    exact_mod_cast (pow_pos this N).ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql l) (l ^ N)
  have hn : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ (l ^ N) = 1 := by rw [← norm_pow, hz.pow_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 h1
  refine ⟨⟨z, mem_padicClosureIntegers_iff_norm_le_one₂.2 hn.le⟩, ?_⟩
  exact (IsPrimitiveRoot.map_iff_of_injective (f := (Ol l).subtype) Subtype.val_injective).1 hz

def ζ (l : ℕ) [Fact l.Prime] (N : ℕ) : Ol l := Classical.choose (root_ex l N)
lemma ζ_spec (l : ℕ) [Fact l.Prime] (N : ℕ) : IsPrimitiveRoot (ζ l N) (l ^ N) := Classical.choose_spec (root_ex l N)

def zc (l : ℕ) [Fact l.Prime] (N : ℕ) : AddChar (ZMod (l ^ N)) (Ol l) :=
  AddChar.zmodChar (l ^ N) (ζ_spec l N).pow_eq_one

lemma eq_zero_of_zc_eq_one {N : ℕ} {x : ZMod (l ^ N)} (h : zc l N x = 1) : x = 0 := by
  rw [zc, AddChar.zmodChar_apply, (ζ_spec l N).pow_eq_one_iff_dvd] at h
  have h2 := Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt x)
  exact (ZMod.val_eq_zero x).1 h2

lemma res_ζ (N : ℕ) : residue (Ol l) (ζ l N) = 1 := by
  have h1 : (residue (Ol l) (ζ l N)) ^ (l ^ N) = 1 := by
    rw [← map_pow, (ζ_spec l N).pow_eq_one, map_one]
  have h2 := sub_pow_char_pow (R := kl l) (p := l) (n := N) (x := residue (Ol l) (ζ l N)) (y := 1)
  rw [h1, one_pow, sub_self] at h2
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_pos (Fact.out : l.Prime).pos N).ne' |>.1 h2)

lemma residue_rootOfUnity_eq_one (N : ℕ) (x : ZMod (l ^ N)) : residue (Ol l) (zc l N x) = 1 := by
  rw [zc, AddChar.zmodChar_apply, map_pow, res_ζ, one_pow]

def ev {q N : ℕ} (t δ : Fin q → ZMod (l ^ N)) : Ol l := ∏ i, zc l N (t i * δ i)

lemma ev_add {q N : ℕ} (t δ δ' : Fin q → ZMod (l ^ N)) : ev t (δ + δ') = ev t δ * ev t δ' := by
  simp only [ev, Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

lemma ev_zero {q N : ℕ} (t : Fin q → ZMod (l ^ N)) : ev t 0 = 1 := by
  simp [ev]

lemma ev_comm {q N : ℕ} (t δ : Fin q → ZMod (l ^ N)) : ev t δ = ev δ t := by
  simp only [ev, mul_comm]

lemma ev_mul_neg {q N : ℕ} (t t' δ : Fin q → ZMod (l ^ N)) : ev t (-δ) * ev t' δ = ev (t' - t) δ := by
  have e : ev t (-δ) = ev (-t) δ := by simp only [ev, Pi.neg_apply, mul_neg, neg_mul]
  rw [e, ev_comm _ δ, ev_comm t' δ, ev_comm _ δ, ← ev_add, sub_eq_neg_add]

def evC {q N : ℕ} (t : Fin q → ZMod (l ^ N)) : AddChar (Fin q → ZMod (l ^ N)) (Ol l) where
  toFun := ev t
  map_zero_eq_one' := ev_zero t
  map_add_eq_mul' := ev_add t

lemma ev_single {q N : ℕ} (t : Fin q → ZMod (l ^ N)) (i : Fin q) :
    ev t (Pi.single i 1) = zc l N (t i) := by
  rw [ev, Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp

lemma eq_zero_of_evalCharacter_eq_zero {q N : ℕ} {t : Fin q → ZMod (l ^ N)} (h : evC t = 0) : t = 0 := by
  funext i
  have : ev t (Pi.single i 1) = 1 := by
    have := DFunLike.congr_fun h (Pi.single i 1)
    simpa [evC] using this
  rw [ev_single] at this
  exact eq_zero_of_zc_eq_one this

lemma sum_ev {q N : ℕ} (t : Fin q → ZMod (l ^ N)) :
    ∑ δ, ev t δ = if t = 0 then (Fintype.card (Fin q → ZMod (l ^ N)) : Ol l) else 0 := by
  have h := AddChar.sum_eq_ite (evC t)
  have e : ∀ δ, evC t δ = ev t δ := fun _ => rfl
  simp only [e] at h
  rw [h]
  by_cases h0 : t = 0
  · subst h0
    have : evC (0 : Fin q → ZMod (l ^ N)) = 0 := by
      refine DFunLike.ext _ _ fun δ => ?_
      show ev 0 δ = _
      rw [ev_comm, ev_zero, AddChar.zero_apply]
    simp [this]
  · rw [if_neg h0, if_neg fun e => h0 (eq_zero_of_evalCharacter_eq_zero e)]

def chr (E : Cf l) {q N : ℕ} (t : Fin q → ZMod (l ^ N)) : PolarisedDeformation.DiamondGroupRing E q N →+* Ol l :=
  AddMonoidAlgebra.liftNCRingHom (coefficientRingInclusion₂ E) (evC t).toMonoidHom fun _ _ => Commute.all _ _

lemma chr_single (E : Cf l) {q N : ℕ} (t δ : Fin q → ZMod (l ^ N)) (o : OE E) :
    chr E t (AddMonoidAlgebra.single δ o) = coefficientRingInclusion₂ E o * ev t δ := by
  simp [chr, AddMonoidAlgebra.liftNCRingHom, AddMonoidAlgebra.liftNC_single]
  exact Or.inl rfl

def groupRingCharacterToField (E : Cf l) {q N : ℕ} (t : Fin q → ZMod (l ^ N)) : PolarisedDeformation.DiamondGroupRing E q N →+* Ql l :=
  (Ol l).subtype.comp (chr E t)

lemma chr_alg (E : Cf l) {q N : ℕ} (t : Fin q → ZMod (l ^ N)) (o : OE E) :
    chr E t (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) o) = coefficientRingInclusion₂ E o := by
  have : algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) o = AddMonoidAlgebra.single 0 o := rfl
  rw [this, chr_single, ev_zero, mul_one]

lemma groupRingCharacterToField_comp_algebraMap (E : Cf l) {q N : ℕ} (t : Fin q → ZMod (l ^ N)) :
    (groupRingCharacterToField E t).comp (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N)) = io E := by
  ext o
  simp only [groupRingCharacterToField, RingHom.comp_apply, chr_alg]
  rfl

lemma res_ev {q N : ℕ} (t δ : Fin q → ZMod (l ^ N)) : residue (Ol l) (ev t δ) = 1 := by
  simp [ev, map_prod, residue_rootOfUnity_eq_one]

lemma res_chr (E : Cf l) {q N : ℕ} (t : Fin q → ZMod (l ^ N)) :
    (residue (Ol l)).comp (chr E t) = (rs E).comp (PolarisedDeformation.aug E q N).toRingHom := by
  refine AddMonoidAlgebra.ringHom_ext (fun o => ?_) (fun δ => ?_)
  · simp [chr_single, res_ev, PolarisedDeformation.aug, LocalLiftingRing.coefficientResidue_eq_residue_inclusion]
  · simp [chr_single, res_ev, PolarisedDeformation.aug]

end
end TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
end
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section
variable {l : ℕ} [Fact l.Prime]

abbrev DiamondGroup (l : ℕ) [Fact l.Prime] (q N : ℕ) : Type := Fin q → ZMod (l ^ N)

section
variable (E : Cf l) (q N dd : ℕ)

lemma groupRingCharacterToField_algebraMap {q N : ℕ} (t : DiamondGroup l q N) (o : OE E) :
    groupRingCharacterToField E t (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) o) = (o : Ql l) :=
  RingHom.congr_fun (groupRingCharacterToField_comp_algebraMap E t) o

def G0 : (Fin dd → PolarisedDeformation.DiamondGroupRing E q N) →ₗ[OE E] (DiamondGroup l q N → Fin dd → Ql l) where
  toFun m t i := groupRingCharacterToField E t (m i)
  map_add' m m' := by ext t i; simp
  map_smul' o m := by
    ext t i
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [Algebra.smul_def, map_mul, groupRingCharacterToField_algebraMap, Algebra.smul_def]
    rfl

abbrev GroupRingFourierMap : Ql l ⊗[OE E] (Fin dd → PolarisedDeformation.DiamondGroupRing E q N) →ₗ[Ql l] (DiamondGroup l q N → Fin dd → Ql l) :=
  (G0 E q N dd).liftBaseChange (Ql l)

lemma groupRingCharacterToField_single (t δ : DiamondGroup l q N) : groupRingCharacterToField E t (AddMonoidAlgebra.single δ 1) = (ev t δ : Ql l) := by
  simp [groupRingCharacterToField, chr_single]

lemma FF_surjective : Function.Surjective (GroupRingFourierMap E q N dd) := by
  intro v
  have hn : ((Fintype.card (DiamondGroup l q N) : ℕ) : Ql l) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨∑ t, ∑ i, ∑ δ, (v t i * (ev t (-δ) : Ql l) / (Fintype.card (DiamondGroup l q N) : Ql l)) ⊗ₜ[OE E]
    (Pi.single i (AddMonoidAlgebra.single δ 1) : Fin dd → PolarisedDeformation.DiamondGroupRing E q N), ?_⟩
  ext t' i'
  simp only [map_sum, LinearMap.liftBaseChange_tmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, G0,
    LinearMap.coe_mk, AddHom.coe_mk]
  have key : ∀ t, ∑ i, ∑ δ, v t i * (ev t (-δ) : Ql l) / (Fintype.card (DiamondGroup l q N) : Ql l) *
      groupRingCharacterToField E t' ((Pi.single i (AddMonoidAlgebra.single δ 1) : Fin dd → PolarisedDeformation.DiamondGroupRing E q N) i') =
      if t = t' then v t' i' else 0 := by
    intro t
    rw [Finset.sum_eq_single i' (fun i _ hi => by simp [Pi.single_eq_of_ne (Ne.symm hi)])
      (by simp)]
    simp only [Pi.single_eq_same, groupRingCharacterToField_single]
    have e : ∀ δ, v t i' * (ev t (-δ) : Ql l) / (Fintype.card (DiamondGroup l q N) : Ql l) * (ev t' δ : Ql l) =
        v t i' / (Fintype.card (DiamondGroup l q N) : Ql l) * (ev (t' - t) δ : Ql l) := fun δ => by
      rw [← ev_mul_neg]; push_cast; ring
    simp only [e]
    rw [← Finset.mul_sum]
    have h2 : ∑ δ, (ev (t' - t) δ : Ql l) = ((∑ δ, ev (t' - t) δ : Ol l) : Ql l) := by
      simp
    rw [h2, sum_ev]
    by_cases h : t = t'
    · subst h
      simp
    · rw [if_neg (fun e => h (sub_eq_zero.1 e).symm), if_neg h]
      simp
  simp only [key]
  simp

lemma FF_injective : Function.Injective (GroupRingFourierMap E q N dd) := by
  have h1 : Module.finrank (Ql l) (Ql l ⊗[OE E] (Fin dd → PolarisedDeformation.DiamondGroupRing E q N)) =
      Module.finrank (Ql l) (DiamondGroup l q N → Fin dd → Ql l) := by
    rw [Module.finrank_baseChange, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have : Module.finrank (OE E) (PolarisedDeformation.DiamondGroupRing E q N) = Fintype.card (DiamondGroup l q N) := by
      rw [(AddMonoidAlgebra.coeffLinearEquiv (OE E)).finrank_eq]
      exact (Module.finrank_finsupp_self (OE E) : Module.finrank (OE E) (DiamondGroup l q N →₀ OE E) = _)
    rw [this, mul_comm]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h1).2 (FF_surjective E q N dd)
end
end
end TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
end
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section
variable {l : ℕ} [Fact l.Prime]

section
variable {E : Cf l} {q N dd D : ℕ} (C : Matrix (Fin D) (Fin dd) (PolarisedDeformation.DiamondGroupRing E q N))

def characterCoordinateMap : (Fin dd → PolarisedDeformation.DiamondGroupRing E q N) →ₗ[OE E] (DiamondGroup l q N → Fin D → Ql l) where
  toFun m t := C.map (groupRingCharacterToField E t) *ᵥ G0 E q N dd m t
  map_add' m m' := by
    ext t : 1
    simp only [map_add, Pi.add_apply, Matrix.mulVec_add]
  map_smul' o m := by
    ext t : 1
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    rw [← algebraMap_smul (Ql l) o (G0 E q N dd m t), Matrix.mulVec_smul, algebraMap_smul]

lemma jQ_jC_eq_map_mulVec_FF (w : Ql l ⊗[OE E] (Fin dd → PolarisedDeformation.DiamondGroupRing E q N)) (t : DiamondGroup l q N) :
    jQ (characterCoordinateMap C) w t = C.map (groupRingCharacterToField E t) *ᵥ GroupRingFourierMap E q N dd w t := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul s y =>
    simp only [LinearMap.liftBaseChange_tmul, Pi.smul_apply, Matrix.mulVec_smul]
    rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, Matrix.mulVec_add]

variable {C} {R : Matrix (Fin dd) (Fin D) (PolarisedDeformation.DiamondGroupRing E q N)} (hRC : R * C = 1)
include hRC

lemma RC_t (t : DiamondGroup l q N) : R.map (groupRingCharacterToField E t) * C.map (groupRingCharacterToField E t) = 1 := by
  rw [← Matrix.map_mul, hRC]; simp

lemma jQ_jC_injective : Function.Injective (jQ (characterCoordinateMap C)) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  apply FF_injective E q N dd
  rw [map_zero]
  funext t
  have h := jQ_jC_eq_map_mulVec_FF C w t
  rw [hw, Pi.zero_apply] at h
  have h2 := congrArg (fun z => R.map (groupRingCharacterToField E t) *ᵥ z) h
  simp only [Matrix.mulVec_zero, Matrix.mulVec_mulVec, RC_t hRC t, Matrix.one_mulVec] at h2
  exact h2.symm
end

def At {D : ℕ} {q N : ℕ} (t : DiamondGroup l q N) (p : Submodule (Ql l) (Fin D → Ql l)) :
    Submodule (Ql l) (DiamondGroup l q N → Fin D → Ql l) where
  carrier := {v | (∀ s, s ≠ t → v s = 0) ∧ v t ∈ p}
  add_mem' := fun {a b} ha hb => ⟨fun s hs => by simp [ha.1 s hs, hb.1 s hs], p.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨fun _ _ => rfl, p.zero_mem⟩
  smul_mem' := fun c a ha => ⟨fun s hs => by simp [ha.1 s hs], p.smul_mem c ha.2⟩

lemma single_At {D q N : ℕ} (t : DiamondGroup l q N) {p : Submodule (Ql l) (Fin D → Ql l)} {z : Fin D → Ql l}
    (hz : z ∈ p) : (Pi.single t z : DiamondGroup l q N → Fin D → Ql l) ∈ At t p :=
  ⟨fun s hs => Pi.single_eq_of_ne hs _, by rwa [Pi.single_eq_same]⟩

section build
set_option linter.unusedVariables false
variable {E : Cf l} {q N dd D a : ℕ} {C : Matrix (Fin D) (Fin dd) (PolarisedDeformation.DiamondGroupRing E q N)}
  {R : Matrix (Fin dd) (Fin D) (PolarisedDeformation.DiamondGroupRing E q N)} {X : Type}

theorem At_le (hRC : R * C = 1) (tX : X → DiamondGroup l q N) (Pc : X → Submodule (Ql l) (Fin D → Ql l))
    (hle : ∀ x, Pc x ≤ LinearMap.range (Matrix.toLin' (C.map (groupRingCharacterToField E (tX x))))) (x : X) :
    At (tX x) (Pc x) ≤ LinearMap.range (jQ (characterCoordinateMap C)) := by
  intro v hv
  obtain ⟨u, hu⟩ := hle x hv.2
  obtain ⟨w, hw⟩ := FF_surjective E q N dd (Pi.single (tX x) u)
  refine ⟨w, ?_⟩
  funext s
  rw [jQ_jC_eq_map_mulVec_FF, hw]
  by_cases hs : s = tX x
  · subst hs
    rw [Pi.single_eq_same, ← hu, Matrix.toLin'_apply]
  · rw [Pi.single_eq_of_ne hs, Matrix.mulVec_zero, hv.1 s hs]

theorem top_le (tX : X → DiamondGroup l q N) (Pc : X → Submodule (Ql l) (Fin D → Ql l))
    (htop : ∀ t, LinearMap.range (Matrix.toLin' (C.map (groupRingCharacterToField E t))) ≤ ⨆ x : {x // tX x = t}, Pc x.1) :
    LinearMap.range (jQ (characterCoordinateMap C)) ≤ ⨆ x, At (tX x) (Pc x) := by
  rintro _ ⟨w, rfl⟩
  have hs : jQ (characterCoordinateMap C) w = ∑ t, Pi.single t (jQ (characterCoordinateMap C) w t) := by
    funext s
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hs]
  refine Submodule.sum_mem _ fun t _ => ?_
  have h1 : jQ (characterCoordinateMap C) w t ∈ ⨆ x : {x // tX x = t}, Pc x.1 :=
    htop t ⟨_, by rw [Matrix.toLin'_apply, jQ_jC_eq_map_mulVec_FF]⟩
  have h2 : (⨆ x : {x // tX x = t}, Pc x.1) ≤
      (⨆ x, At (tX x) (Pc x)).comap (LinearMap.single (Ql l) (fun _ : DiamondGroup l q N => Fin D → Ql l) t) := by
    refine iSup_le fun x z hz => ?_
    refine Submodule.mem_iSup_of_mem x.1 ?_
    show (Pi.single t z : DiamondGroup l q N → Fin D → Ql l) ∈ _
    obtain ⟨x, rfl⟩ := x
    exact single_At _ hz
  exact h2 h1

def TVm (T : Matrix (Fin D) (Fin D) (PolarisedDeformation.DiamondGroupRing E q N)) : Module.End (Ql l) (DiamondGroup l q N → Fin D → Ql l) :=
  LinearMap.pi fun t => Matrix.toLin' (T.map (groupRingCharacterToField E t)) ∘ₗ LinearMap.proj t

lemma G0_mulVec_eq_map_mulVec (T : Matrix (Fin dd) (Fin dd) (PolarisedDeformation.DiamondGroupRing E q N)) (m : Fin dd → PolarisedDeformation.DiamondGroupRing E q N) (t : DiamondGroup l q N) :
    G0 E q N dd (T *ᵥ m) t = T.map (groupRingCharacterToField E t) *ᵥ G0 E q N dd m t := by
  ext i
  exact RingHom.map_mulVec (groupRingCharacterToField E t) T m i

def t₀m (C : Matrix (Fin D) (Fin dd) (PolarisedDeformation.DiamondGroupRing E q N)) (R : Matrix (Fin dd) (Fin D) (PolarisedDeformation.DiamondGroupRing E q N))
    (T : Matrix (Fin D) (Fin D) (PolarisedDeformation.DiamondGroupRing E q N)) : Module.End (OE E) (Fin dd → PolarisedDeformation.DiamondGroupRing E q N) :=
  (Matrix.toLin' (R * T * C)).restrictScalars (OE E)

theorem heckeModule_build (hM : PolarisedDeformation.D.HeckeOperatorsExtend) (fd : FiniteDimensional ℚ_[l] E) (L : Fld) [Finite X] (hRC : R * C = 1)
    (tX : X → DiamondGroup l q N) (r : X → Rep a (Ol l)) (hr : ∀ x, IsRep (Gal L) (r x))
    (Pc : X → Submodule (Ql l) (Fin D → Ql l)) (hne : ∀ x, Pc x ≠ ⊥)
    (hle : ∀ x, Pc x ≤ LinearMap.range (Matrix.toLin' (C.map (groupRingCharacterToField E (tX x)))))
    (htop : ∀ t, LinearMap.range (Matrix.toLin' (C.map (groupRingCharacterToField E t))) ≤ ⨆ x : {x // tX x = t}, Pc x.1)
    (Dn : Set G) (hDn : Dn ⊆ Gal L) (hcl : (Gal L : Set G) ⊆ closure Dn)
    (T : G → Matrix (Fin D) (Fin D) (PolarisedDeformation.DiamondGroupRing E q N))
    (hCT : ∀ g ∈ Dn, ∀ s : DiamondGroup l q N, C.map (groupRingCharacterToField E s) * (R * T g * C).map (groupRingCharacterToField E s) =
      (T g).map (groupRingCharacterToField E s) * C.map (groupRingCharacterToField E s))
    (hact : ∀ g ∈ Dn, ∀ x, ∀ z ∈ Pc x, (T g).map (groupRingCharacterToField E (tX x)) *ᵥ z = (gen (r x) g).val.trace • z) :
    ∃ (W : X → Submodule (Ql l) (Ql l ⊗[OE E] (Fin dd → PolarisedDeformation.DiamondGroupRing E q N)))
      (t : G → Module.End (OE E) (Fin dd → PolarisedDeformation.DiamondGroupRing E q N)), (⨆ x, W x = ⊤) ∧ (∀ x, W x ≠ ⊥) ∧
      (∀ g ∈ Gal L, ∀ x, ∀ w ∈ W x, (t g).baseChange (Ql l) w = (gen (r x) g).val.trace • w) ∧
      (∀ g ∈ Dn, t g = t₀m C R (T g)) ∧
      (∀ g ∈ Gal L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal L → ∀ m, ∃ m',
        t g' m - t g m = ((l : OE E) ^ n) • m') ∧
      ∀ x (y : PolarisedDeformation.DiamondGroupRing E q N), ∀ w ∈ W x,
        ((y • LinearMap.id : Module.End (OE E) (Fin dd → PolarisedDeformation.DiamondGroupRing E q N))).baseChange (Ql l) w =
          groupRingCharacterToField E (tX x) y • w := by
  set j := characterCoordinateMap (E := E) (q := q) (N := N) C with hj
  have hinj : Function.Injective (jQ j) := jQ_jC_injective hRC
  have hP := At_le hRC tX Pc hle
  have htp := top_le (E := E) (C := C) tX Pc htop
  have hc : ∀ g ∈ Dn, ∀ m, j (t₀m C R (T g) m) = TVm (T g) (j m) := by
    intro g hg m
    funext s
    show C.map (groupRingCharacterToField E s) *ᵥ G0 E q N dd ((R * T g * C) *ᵥ m) s = (T g).map (groupRingCharacterToField E s) *ᵥ
      (C.map (groupRingCharacterToField E s) *ᵥ G0 E q N dd m s)
    rw [G0_mulVec_eq_map_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hCT g hg s]
  have hac : ∀ g ∈ Dn, ∀ x, ∀ v ∈ At (tX x) (Pc x), TVm (T g) v = (gen (r x) g).val.trace • v := by
    intro g hg x v hv
    funext s
    by_cases hs : s = tX x
    · subst hs
      show Matrix.toLin' _ (v (tX x)) = _
      rw [Matrix.toLin'_apply, hact g hg x _ hv.2]; rfl
    · show Matrix.toLin' _ (v s) = _
      rw [Pi.smul_apply, hv.1 s hs]; simp
  obtain ⟨t, h1, h2, h3⟩ := exists_extension_hecke_operators hM fd L r j hinj (fun x => At (tX x) (Pc x)) hP htp
    (fun g => t₀m C R (T g)) (fun g => TVm (T g)) Dn hDn hcl hr hc hac
  refine ⟨fun x => (At (tX x) (Pc x)).comap (jQ j), t,
    iSup_comap_eq_top j hinj _ hP htp, fun x => comap_ne_bot j _ (hP x) ?_, h2, h1, h3, ?_⟩
  · intro hb
    apply hne x
    rw [eq_bot_iff]
    intro z hz
    have := single_At (tX x) hz
    rw [hb, Submodule.mem_bot] at this
    have h0 := congrFun this (tX x)
    simpa using h0
  · intro x y w hw
    have hcomm : ∀ m, j ((y • LinearMap.id : Module.End (OE E) (Fin dd → PolarisedDeformation.DiamondGroupRing E q N)) m) =
        (LinearMap.pi fun s => groupRingCharacterToField E s y • LinearMap.proj s : Module.End (Ql l) (DiamondGroup l q N → Fin D → Ql l)) (j m) := by
      intro m
      funext s
      show C.map (groupRingCharacterToField E s) *ᵥ G0 E q N dd (y • m) s = groupRingCharacterToField E s y • (C.map (groupRingCharacterToField E s) *ᵥ G0 E q N dd m s)
      rw [← Matrix.mulVec_smul]
      congr 1
      ext i
      show groupRingCharacterToField E s ((y • m) i) = groupRingCharacterToField E s y * groupRingCharacterToField E s (m i)
      simp
    apply hinj
    rw [jQ_baseChange_comm j _ _ hcomm, map_smul]
    funext s
    by_cases hs : s = tX x
    · subst hs; rfl
    · have := hw.1 s hs
      show groupRingCharacterToField E s y • (jQ j w s) = _
      rw [this]; simp [this]
end build
end
end TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

lemma heckeIndex_not_mem_taylorWilesPlaces (j : d.JT) : j.1.1.1 ∉ d.TaylorWilesPlaces₄ := fun h => UnitaryFormTowers.not_apart_self _ (j.2 _ h)

lemma levelOperator_mem_levelForms (k : c.κ) (A' : Type) [CommRing A'] (ψ' : OE c.E →+* A') (χ' : ∀ v : Pl c.L, Fin c.a → Fv v → A')
    (hχ : Adm c.F c.T d.TaylorWilesPlaces₄ d.bQ χ') (j : d.JT ⊕ Fin d.q) :
    ∀ f ∈ d.TaylorWilesLevelForms k A' ψ' χ', d.OpQ A' ψ' χ' j f ∈ d.TaylorWilesLevelForms k A' ψ' χ' := by
  have hinv : ∀ w, Gd c.F c.T w → ∀ g h, (fun g => (c.τ k g).map ψ') (g * c.D.i w h) =
      (fun g => (c.τ k g).map ψ') g := fun w hw g h => by simp only [(c.𝒜 k).inv w hw g h]
  have hrep : RepOn c.U fun g => (c.τ k g).map ψ' := repOn_map (c.𝒜 k).rep ψ'
  intro f hf
  rcases j with j | i
  · exact c.hkS c.a c.F c.L c.T c.Γ c.U c.Δ c.D c.ι A' _ d.TaylorWilesPlaces₄ d.bQ χ' j.1.1.1 (Kx _ c.a) 1 _ c.finIdx hrep hinv
      hχ j.1.2.1 (fun w' h _ => j.2 w' h) (fun h => absurd h (d.heckeIndex_not_mem_taylorWilesPlaces j)) (fun _ => ⟨rfl, rfl⟩)
      (fun _ _ _ => rfl) f hf
  · show d.Vop A' ψ' χ' i f ∈ _
    rw [Vop, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    have hw : d.w i ∈ d.TaylorWilesPlaces₄ := d.mem_taylorWilesPlaces.2 ⟨i, rfl⟩
    refine c.hkS c.a c.F c.L c.T c.Γ c.U c.Δ c.D c.ι A' _ d.TaylorWilesPlaces₄ d.bQ χ' (d.w i) (Par _ (d.bQ (d.w i)))
      (chB _ _ (χ' (d.w i))) _ c.finIdx hrep hinv hχ (d.taylorWilesPlace_good i) (fun w' h e => d.apart_of_mem_taylorWilesPlaces hw h (Ne.symm e))
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd hw h) ?_ f hf
    exact ((c.finIdx c.L (d.w i) c.a (d.bQ (d.w i)) (d.bQ (d.w i)) 1).2.2 A' c.a (χ' (d.w i)) (hχ.1 _ hw).2.2.2).2.2 _ _

lemma map_sphericalHecke {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (w : Pl c.L) (f : c.Γ → c.ι → A) :
    pf φ (c.Tw A w f) = c.Tw A' w (pf φ f) := by
  have := changeCoeff_doubleCoset_hecke c.D c.ι A A' w _ 1 (diagonalPowerOnSet (c.unif w) (firstS c.a 1)) φ c.finIdx (.inl rfl) f
  simp only [Pi.one_apply, map_one] at this
  exact this

lemma levelOperator_inl {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (j : d.JT) :
    d.OpQ A ψ χ (.inl j) = c.Tw A j.1.1.1 := rfl
lemma levelOperator_inr {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (i : Fin d.q) :
    d.OpQ A ψ χ (.inr i) = d.Vop A ψ χ i := rfl

lemma map_levelOperator {A A' : Type} [CommRing A] [CommRing A'] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A)
    (φ : A →+* A') (j : d.JT ⊕ Fin d.q) (f : c.Γ → c.ι → A) :
    pf φ (d.OpQ A ψ χ j f) = d.OpQ A' (φ.comp ψ) (fun v j y => φ (χ v j y)) j (pf φ f) := by
  rcases j with j | i
  · rw [levelOperator_inl, levelOperator_inl]
    exact map_sphericalHecke φ _ f
  · rw [levelOperator_inr, levelOperator_inr]
    simp only [Vop, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [IntegralEigenvalues₂.mapCoeff_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [IntegralEigenvalues₂.pf_smul, changeCoeff_doubleCoset_hecke c.D c.ι A A' _ _ _ _ φ c.finIdx (.inr ⟨_, rfl⟩) f]
    have : (fun h => φ (chB (d.w i) (d.bQ (d.w i)) (χ (d.w i)) h)) =
        chB (d.w i) (d.bQ (d.w i)) (fun j y => φ (χ (d.w i) j y)) := by
      funext h; simp [chB, map_prod]
    rw [this]
    rfl

lemma map_mem_levelForms (k : c.κ) {A A' : Type} [CommRing A] [CommRing A'] (ψ : OE c.E →+* A)
    (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (φ : A →+* A') (f : c.Γ → c.ι → A) (hf : f ∈ d.TaylorWilesLevelForms k A ψ χ) :
    pf φ f ∈ d.TaylorWilesLevelForms k A' (φ.comp ψ) (fun v j y => φ (χ v j y)) := by
  have := forms_map₂ c.Δ _ _ φ f hf
  rw [TaylorWilesLevelForms, GroupRingTwist.levelForms_eq_algebraicForms_twist]
  convert this using 2
  funext g
  have := GroupRingTwist.twistedRep_map c.D φ d.TaylorWilesPlaces₄ d.bQ χ (fun g => (c.τ k g).map ψ) g
  rw [show (∏ w ∈ d.TaylorWilesPlaces₄, chB w (d.bQ w) (χ w) (c.D.p w g⁻¹)) • (c.τ k g).map ψ =
    GroupRingTwist.twG c.D d.TaylorWilesPlaces₄ d.bQ χ (fun g => (c.τ k g).map ψ) g from rfl, this]
  congr 1

lemma comm_apart (A : Type) [CommRing A] {w w' : Pl c.L} (hw : Gd c.F c.T w) (hw' : Gd c.F c.T w')
    (ap : Apart c.F w w') (V : Subgroup (Gv w c.a)) (V' : Subgroup (Gv w' c.a)) (ψ : Gv w c.a → A)
    (ψ' : Gv w' c.a → A) (g : Gv w c.a) (g' : Gv w' c.a) (hV : V = Kx w c.a ∨ ∃ b, V = Par w b) :
    Commute (hkR (c.D.tr w A c.ι) V V ψ g) (hkR (c.D.tr w' A c.ι) V' V' ψ' g') :=
  LinearMap.ext fun f => (c.hkC c.a c.F c.L c.T c.Γ c.U c.D c.ι A A w w' V V' ψ ψ' g g' (RingHom.id A)
    c.finIdx hw hw' ap hV).1 f

lemma commute_sphericalHecke_taylorWilesOperator {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (j : d.JT)
    (i : Fin d.q) : Commute (c.Tw A j.1.1.1) (d.Vop A ψ χ i) := by
  refine Commute.sum_right _ _ _ fun m _ => Commute.smul_right ?_ _
  exact comm_apart A j.1.2.1 (d.taylorWilesPlace_good i) (j.2 _ (d.mem_taylorWilesPlaces.2 ⟨i, rfl⟩)) _ _ _ _ _ _ (.inl rfl)

lemma commute_taylorWilesOperator {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (i i' : Fin d.q) :
    Commute (d.Vop A ψ χ i) (d.Vop A ψ χ i') := by
  by_cases e : i = i'
  · subst e; exact Commute.refl _
  refine Commute.sum_right _ _ _ fun m _ => Commute.smul_right ?_ _
  refine Commute.sum_left _ _ _ fun m' _ => Commute.smul_left ?_ _
  exact comm_apart A (d.taylorWilesPlace_good i) (d.taylorWilesPlace_good i') (d.w_apart i i' (Ne.symm e)) _ _ _ _ _ _ (.inr ⟨_, rfl⟩)

lemma TT_comm (k : c.κ) (j j' : d.JT) (f : c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (hf : f ∈ d.TaylorWilesLevelForms k _ d.alg d.χA) :
    c.Tw _ j.1.1.1 (c.Tw _ j'.1.1.1 f) = c.Tw _ j'.1.1.1 (c.Tw _ j.1.1.1 f) := by
  funext x i
  rw [← sub_eq_zero]
  refine gr_sep c.E d.q d.N _ fun ψ => ?_
  let ψ' : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l := ψ.toRingHom
  have e0 : ψ'.comp d.alg = io c.E := by
    ext o; exact ψ.commutes o
  have hS : pf ψ' f ∈ c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaces₄ d.bQ (fun v j y => ψ' (d.χA v j y)) := by
    have := d.map_mem_levelForms k d.alg d.χA ψ' f hf
    rw [e0] at this
    exact this
  have hp := (c.𝒜 k).span d.TaylorWilesPlaces₄ d.bQ _ (d.q2_adm ψ') hS
  have h1 : ∀ j : d.JT, ∀ x : (c.𝒜 k).X, ∃ s : Ql c.l, ∀ f ∈ (c.𝒜 k).V x ⊓ c.D.S c.Δ (fun g => (c.τ k g).map (↑))
      d.TaylorWilesPlaces₄ d.bQ (fun v j y => ψ' (d.χA v j y)), c.Tw (Ql c.l) j.1.1.1 f = s • f := fun j x =>
    ⟨_, fun f hf => SphericalAtGoodPlaces.eig c.D (c.𝒜 k) (d.q2_adm ψ') x j.1.2.1 j.2 j.1.2.2.1 (c.unif_spec _) j.1.2.2.2 hf⟩
  have key := comm_of_pieces _ (c.Tw (Ql c.l) j.1.1.1) (c.Tw (Ql c.l) j'.1.1.1) (h1 j) (h1 j') _ hp
  have e1 := congr_fun (congr_fun (((map_sphericalHecke ψ' _ _).trans (congr_arg _ (map_sphericalHecke ψ' _ f))).trans key) x) i
  have e2 := congr_fun (congr_fun ((map_sphericalHecke ψ' j'.1.1.1 (c.Tw _ j.1.1.1 f)).trans
    (congr_arg _ (map_sphericalHecke ψ' j.1.1.1 f))) x) i
  show ψ' _ = 0
  rw [map_sub, sub_eq_zero]
  exact e1.trans e2.symm

def BaseChangedLevelOperator (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') : d.JT ⊕ Fin d.q → Module.End A' (c.Γ → c.ι → A') :=
  d.OpQ A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))
def BaseChangedLevelForms (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') : Submodule A' (c.Γ → c.ι → A') :=
  d.TaylorWilesLevelForms k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))

lemma baseChangedLevelOperator_id : d.BaseChangedLevelOperator _ (RingHom.id _) = d.OpQ _ d.alg d.χA := by
  simp only [BaseChangedLevelOperator, RingHom.id_comp, RingHom.id_apply]

lemma Sq_id (k : c.κ) : d.BaseChangedLevelForms k _ (RingHom.id _) = d.TaylorWilesLevelForms k _ d.alg d.χA := by
  simp only [BaseChangedLevelForms, RingHom.id_comp, RingHom.id_apply]

lemma baseChangedLevelOperator_comm (k : c.κ) (j j' : d.JT ⊕ Fin d.q) (f : c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
    (hf : f ∈ d.BaseChangedLevelForms k _ (RingHom.id _)) :
    d.BaseChangedLevelOperator _ (RingHom.id _) j (d.BaseChangedLevelOperator _ (RingHom.id _) j' f) = d.BaseChangedLevelOperator _ (RingHom.id _) j' (d.BaseChangedLevelOperator _ (RingHom.id _) j f) := by
  rw [d.Sq_id] at hf
  rw [d.baseChangedLevelOperator_id]
  rcases j with j | i <;> rcases j' with j' | i'
  · exact d.TT_comm k j j' f hf
  · exact LinearMap.congr_fun (d.commute_sphericalHecke_taylorWilesOperator d.alg d.χA j i').eq f
  · exact (LinearMap.congr_fun (d.commute_sphericalHecke_taylorWilesOperator d.alg d.χA j' i).eq f).symm
  · exact LinearMap.congr_fun (d.commute_taylorWilesOperator d.alg d.χA i i').eq f

theorem loc_ex (k : c.κ) : ∃ (e : Matrix (Fin (d.DA k)) (Fin (d.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (m : ℕ)
    (C : Matrix (Fin (d.DA k)) (Fin m) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (R : Matrix (Fin m) (Fin (d.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)),
    e ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (d.bA k) (d.BaseChangedLevelOperator _ (RingHom.id _) j)) ∧
    R * C = 1 ∧ C * R = e ∧
    ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (d.BaseChangedLevelOperator A' φ) (fun j => φ (d.alg (d.aQ j))) (d.BaseChangedLevelForms k A' φ) =
        ↑(Submodule.map (cb fun i => pf φ (d.bA k i)) (LinearMap.range (Matrix.toLin' (C.map φ)))) :=
  loc_free' d.groupRing_completeLocal c.locBC (d.bA k) (d.BaseChangedLevelForms k) (d.levelFormsBasis_spec k) d.BaseChangedLevelOperator
    (fun A' _ φ j f hf => d.levelOperator_mem_levelForms k A' _ _ (d.q2_adm φ) j f hf)
    (fun A' _ φ j f => d.map_levelOperator _ _ φ j f) (fun j j' f hf => d.baseChangedLevelOperator_comm k j j' f hf) _

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section

structure Lat {c : Ctx} (d : TaylorWilesLevelData₃ c) where
  DA : c.κ → ℕ
  bA : ∀ k, Fin (DA k) → c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N
  eQ : ∀ k, Matrix (Fin (DA k)) (Fin (DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
  CQ : ∀ k, Matrix (Fin (DA k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
  RQ : ∀ k, Matrix (Fin c.dd) (Fin (DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
  h1 : ∀ k (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'),
    LinearIndependent A' (fun i => pf φ (bA k i)) ∧
    Submodule.span A' (Set.range fun i => pf φ (bA k i)) = d.TaylorWilesLevelForms k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))
  h2 : ∀ k, RQ k * CQ k = 1 ∧ CQ k * RQ k = eQ k ∧ eQ k * eQ k = eQ k ∧
    eQ k ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (bA k) (d.OpQ _ d.alg d.χA j))
  h3 : ∀ k (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
    Loc (maximalIdeal A') (d.OpQ A' (φ.comp d.alg) fun v j y => φ (d.χA v j y)) (fun j => φ (d.alg (d.aQ j)))
      (d.TaylorWilesLevelForms k A' (φ.comp d.alg) fun v j y => φ (d.χA v j y)) =
      ↑(Submodule.map (cb fun i => pf φ (bA k i)) (LinearMap.range (Matrix.toLin' ((CQ k).map φ))))
  h4 : ∀ k (j : d.JT), (RQ k * mat (bA k) (c.Tw _ j.1.1.1) * CQ k).map (PolarisedDeformation.aug c.E d.q d.N) = c.LocalisedHeckeMatrix₂ k j.1
  h5 : ∀ k k' (j : d.JT) r s, (RQ k * mat (bA k) (c.Tw _ j.1.1.1) * CQ k) r s -
    (RQ k' * mat (bA k') (c.Tw _ j.1.1.1) * CQ k') r s ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)

lemma lat_of {c : Ctx} {d : TaylorWilesLevelData₃ c} (h : TaylorWilesLevelData₃.TaylorWilesLevelLattice c d) : Nonempty (Lat d) := by
  obtain ⟨DA, bA, eQ, CQ, RQ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨⟨DA, bA, eQ, CQ, RQ, h1, h2, h3, h4, h5⟩⟩

namespace Lat
variable {c : Ctx} {d : TaylorWilesLevelData₃ c} (B : Lat d)

def pfA {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') : (c.Γ → c.ι → A) →+ (c.Γ → c.ι → A') where
  toFun := pf φ
  map_zero' := IntegralEigenvalues₂.mapCoeff_zero φ
  map_add' f g := by funext x i; simp [pf]

def LevelOperatorMatrix (k : c.κ) (j : d.JT ⊕ Fin d.q) : Matrix (Fin (B.DA k)) (Fin (B.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :=
  mat (B.bA k) (d.OpQ _ d.alg d.χA j)

lemma pushforward_id_basis (k : c.κ) : (fun i => pf (RingHom.id (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (B.bA k i)) = B.bA k := rfl

lemma li (k : c.κ) : LinearIndependent (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (B.bA k) := (B.h1 k _ (RingHom.id _)).1

lemma span_eq (k : c.κ) : Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (B.bA k)) = d.TaylorWilesLevelForms k _ d.alg d.χA :=
  (B.h1 k _ (RingHom.id _)).2

lemma levelOperator_basis_mem_span (k : c.κ) (j : d.JT ⊕ Fin d.q) (i : Fin (B.DA k)) :
    d.OpQ _ d.alg d.χA j (B.bA k i) ∈ Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (B.bA k)) := by
  rw [B.span_eq]
  refine d.levelOperator_mem_levelForms k _ _ _ (d.q2_adm (RingHom.id _)) j _ ?_
  show B.bA k i ∈ d.TaylorWilesLevelForms k _ d.alg d.χA
  rw [← B.span_eq]
  exact Submodule.subset_span ⟨i, rfl⟩

lemma levelOperatorMatrix_map_mulVec (k : c.κ) (j : d.JT ⊕ Fin d.q) {A' : Type} [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A')
    (z : Fin (B.DA k) → A') :
    cb (fun i => pf φ (B.bA k i)) ((B.LevelOperatorMatrix k j).map φ *ᵥ z) =
      d.BaseChangedLevelOperator A' φ j (cb (fun i => pf φ (B.bA k i)) z) := by
  have hc : ∀ i, d.BaseChangedLevelOperator A' φ j (pfA φ (B.bA k i)) = pfA φ (d.OpQ _ d.alg d.χA j (B.bA k i)) := fun i =>
    (d.map_levelOperator d.alg d.χA φ j _).symm
  have hm := mat_map φ (pfA (c := c) φ) (fun c' x => IntegralEigenvalues₂.pf_smul φ c' x) (B.bA k) (B.h1 k A' φ).1
    (d.OpQ _ d.alg d.χA j) (d.BaseChangedLevelOperator A' φ j) (B.levelOperator_basis_mem_span k j) hc
  have hO' : ∀ i, d.BaseChangedLevelOperator A' φ j (pfA φ (B.bA k i)) ∈ Submodule.span A' (Set.range fun i => pfA (c := c) φ (B.bA k i)) := by
    intro i
    have e : Submodule.span A' (Set.range fun i => pfA (c := c) φ (B.bA k i)) = d.BaseChangedLevelForms k A' φ := (B.h1 k A' φ).2
    rw [e]
    refine d.levelOperator_mem_levelForms k A' _ _ (d.q2_adm φ) j _ ?_
    rw [← show Submodule.span A' (Set.range fun i => pf φ (B.bA k i)) = _ from (B.h1 k A' φ).2]
    exact Submodule.subset_span ⟨i, rfl⟩
  have := mat_spec (fun i => pfA (c := c) φ (B.bA k i)) (d.BaseChangedLevelOperator A' φ j) hO' z
  rw [hm] at this
  exact this

lemma levelOperatorMatrix_comm (k : c.κ) (j j' : d.JT ⊕ Fin d.q) : B.LevelOperatorMatrix k j * B.LevelOperatorMatrix k j' = B.LevelOperatorMatrix k j' * B.LevelOperatorMatrix k j := by
  have hs : ∀ j x, cb (B.bA k) (B.LevelOperatorMatrix k j *ᵥ x) = d.OpQ _ d.alg d.χA j (cb (B.bA k) x) := fun j x =>
    mat_spec _ _ (B.levelOperator_basis_mem_span k j) x
  have hmem : ∀ x, cb (B.bA k) x ∈ d.BaseChangedLevelForms k _ (RingHom.id _) := fun x => by
    rw [d.Sq_id, ← B.span_eq, ← range_basisCombination]; exact ⟨x, rfl⟩
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => cb_injective_of_linearIndependent _ (B.li k) ?_
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hs]
  have := d.baseChangedLevelOperator_comm k j j' _ (hmem x)
  rw [d.baseChangedLevelOperator_id] at this
  exact this

lemma e_comm (k : c.κ) (j : d.JT ⊕ Fin d.q) : B.eQ k * B.LevelOperatorMatrix k j = B.LevelOperatorMatrix k j * B.eQ k := by
  have h := (B.h2 k).2.2.2
  refine Algebra.adjoin_induction (p := fun y _ => y * B.LevelOperatorMatrix k j = B.LevelOperatorMatrix k j * y) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨j', rfl⟩; exact B.levelOperatorMatrix_comm k j' j
  · intro r; exact (Algebra.commutes' r (B.LevelOperatorMatrix k j))
  · intro x y _ _ hx hy; rw [add_mul, mul_add, hx, hy]
  · intro x y _ _ hx hy; rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

lemma e_C (k : c.κ) : B.eQ k * B.CQ k = B.CQ k := by
  rw [← (B.h2 k).2.1, Matrix.mul_assoc, (B.h2 k).1, Matrix.mul_one]

lemma incl_mul_retract_mul_hecke_mul_incl (k : c.κ) (j : d.JT ⊕ Fin d.q) :
    B.CQ k * (B.RQ k * B.LevelOperatorMatrix k j * B.CQ k) = B.LevelOperatorMatrix k j * B.CQ k := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (B.h2 k).2.1, B.e_comm k j, Matrix.mul_assoc, B.e_C k]

end Lat
end
end TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

lemma lin_eq_single {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {n : ℕ}
    (f g : (Fin n → A) →ₗ[A] M) (h : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) : f = g :=
  (Pi.basisFun A (Fin n)).ext fun i => by simpa using h i

section
variable {l : ℕ} [Fact l.Prime]

lemma residueMap_eq_zero_iff₅ (E : Cf l) (o : OE E) : rs E o = 0 ↔ ‖(o : Ql l)‖ < 1 := by
  have := ReducedTraces.res_eq_iff (Subring.inclusion (T := (Ol l).toSubring) inf_le_right o) 0
  rw [map_zero] at this
  exact this.trans (by rw [ZeroMemClass.coe_zero, sub_zero]; exact Iff.rfl)

lemma isLocalHom_residueMap₂ (E : Cf l) : IsLocalHom (rs E) :=
  ⟨fun o ho => unit_iff.2 fun h => ho.ne_zero ((residueMap_eq_zero_iff₅ E o).2 h)⟩

lemma fix_of_range (E : Cf l) {D : ℕ} (e e' : Matrix (Fin D) (Fin D) (OE E)) {X : Type}
    (P : X → Submodule (Ql l) (Fin D → Ql l)) (s : Finset X)
    (h1 : LinearMap.range (Matrix.toLin' (e.map (io E))) ≤ ⨆ x ∈ s, P x)
    (h2 : ∀ x ∈ s, ∀ z ∈ P x, e'.map (io E) *ᵥ z = z) : e' * e = e := by
  have h3 : (⨆ x ∈ s, P x) ≤ LinearMap.eqLocus (Matrix.toLin' (e'.map (io E))) LinearMap.id :=
    iSup₂_le fun x hx z hz => by
      simpa [LinearMap.mem_eqLocus] using h2 x hx z hz
  apply Matrix.map_injective (f := io E) Subtype.val_injective
  simp only
  rw [Matrix.map_mul]
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun y => ?_
  have := h3 (h1 ⟨y, rfl⟩)
  simpa [LinearMap.mem_eqLocus, Matrix.mulVec_mulVec] using this

lemma range_eq_of {A A' : Type} [CommRing A] [CommRing A'] {D : ℕ} {e e' : Matrix (Fin D) (Fin D) A}
    (h1 : e' * e = e) (h2 : e * e' = e') (φ : A →+* A') :
    LinearMap.range (Matrix.toLin' (e.map φ)) = LinearMap.range (Matrix.toLin' (e'.map φ)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact ⟨e.map φ *ᵥ y, by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      ← Matrix.map_mul, h1]⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨e'.map φ *ᵥ y, by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      ← Matrix.map_mul, h2]⟩
end

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

lemma norm_eigenvalue_sub_lt_one_of_forall (k : c.κ) (x : (c.𝒜 k).X) (hx : ∀ j : d.JT, ‖c.μ0 k x j.1 - (c.a0 j.1 : Ql c.l)‖ < 1) (j : c.J0) :
    ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1 :=
  c.close_of_cg k x (c.cg_of_close _ ((c.𝒜 k).cont x) d.TaylorWilesPlaces₄ fun w P φ hw hP hap hφ =>
    c.res_trace_of_close _ ⟨(w, P, φ), hw, hP, hφ⟩ (hx ⟨⟨(w, P, φ), hw, hP, hφ⟩, hap⟩)) j

theorem exists_localisation_eq_range (k : c.κ) : ∃ e ∈ Algebra.adjoin (OE c.E) (Set.range fun j : d.JT => c.T0 k j.1), e * e = e ∧
    ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (fun j : d.JT => Matrix.toLin' ((c.T0 k j.1).map φ)) (fun j => φ (c.a0 j.1)) ⊤ =
        LinearMap.range (Matrix.toLin' (e.map φ)) :=
  c.locBC (OE c.E) (c.D0 k) d.JT (fun j => c.T0 k j.1) (fun j => c.a0 j.1) (completeLocal_integers c.E c.res.fd)
    (fun i j => c.T0_comm k i.1 j.1)

theorem localizedHecke_mat (k : c.κ) (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A') (h1 : IsCompleteNoetherianLocal₇ A')
    (h2 : IsLocalHom φ) :
    Loc (maximalIdeal A') (fun j : d.JT => Matrix.toLin' ((c.T0 k j.1).map φ)) (fun j => φ (c.a0 j.1)) ⊤ =
      LinearMap.range (Matrix.toLin' ((c.C0' k).map φ)) := by
  obtain ⟨e, he, hee, hL⟩ := d.exists_localisation_eq_range k
  have pJ := pieces_range c.E c.res.fd (fun j : d.JT => c.T0 k j.1) (fun j => c.a0 j.1) e he hee hL (c.BaseLevelPieceCoords k)
    (fun x j => c.μ0 k x j.1) (fun x z hz j => c.mulVec_eq_smul_of_mem_baseLevelPieceCoords k x z hz j.1) (c.s0 k) (c.s0_spec k)
  have p0 := c.pieces0 k
  have a1 : c.e0 k * e = e := fix_of_range c.E e (c.e0 k) (c.BaseLevelPieceCoords k) _ pJ.2 fun x hx z hz =>
    p0.1 x (d.norm_eigenvalue_sub_lt_one_of_forall k x (Finset.mem_filter.1 hx).2.2) z hz
  have a2 : e * c.e0 k = c.e0 k := fix_of_range c.E (c.e0 k) e (c.BaseLevelPieceCoords k) _ p0.2 fun x hx z hz =>
    pJ.1 x (fun j => (Finset.mem_filter.1 hx).2.2 j.1) z hz
  rw [hL A' φ h1 h2, range_eq_of a1 a2 φ, range_idempotent_map_eq_range_factor (c.reindexed_retraction_mul_inclusion k) (c.reindexed_inclusion_mul_retraction k)]

theorem localized_forms_away (k : c.κ) (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A') (h1 : IsCompleteNoetherianLocal₇ A')
    (h2 : IsLocalHom φ) :
    Loc (maximalIdeal A') (fun j : d.JT => c.Tw A' j.1.1.1) (fun j => φ (c.a0 j.1))
      (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ) =
      ↑(Submodule.map (cb fun i => pf φ (c.b0 k i)) (LinearMap.range (Matrix.toLin' ((c.C0' k).map φ)))) := by
  have hb := (c.b0_spec k A' φ).1
  have hsp := (c.b0_spec k A' φ).2
  have hO : ∀ (j : d.JT) i, c.Tw A' j.1.1.1 (pf φ (c.b0 k i)) ∈
      Submodule.span A' (Set.range fun i => pf φ (c.b0 k i)) := fun j i => c.sphericalHecke_basis_mem_span k A' φ j.1.2.1 i
  have hL := d.localizedHecke_mat k A' φ h1 h2
  ext f
  simp only [Submodule.map_coe, Set.mem_image, SetLike.mem_coe]
  constructor
  · intro hf
    have hS := hf.1
    rw [← hsp, ← range_basisCombination] at hS
    obtain ⟨x, rfl⟩ := hS
    refine ⟨x, ?_, rfl⟩
    rw [← SetLike.mem_coe, ← hL]
    have := (basisCombination_mem_localization_iff (maximalIdeal A') _ hb (fun j : d.JT => c.Tw A' j.1.1.1) (fun j => φ (c.a0 j.1)) hO x).1
      (by rw [hsp]; exact hf)
    simpa only [c.T0_map] using this
  · rintro ⟨x, hx, rfl⟩
    rw [← SetLike.mem_coe, ← hL] at hx
    rw [← hsp]
    refine (basisCombination_mem_localization_iff (maximalIdeal A') _ hb (fun j : d.JT => c.Tw A' j.1.1.1) (fun j => φ (c.a0 j.1)) hO x).2 ?_
    simpa only [c.T0_map] using hx

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

section
variable {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
  {U : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [CommRing A]

theorem forms_trivialCharacter_eq_algebraicForms (τ : Γ → Matrix ι ι A) (Δ : Subgroup Γ) (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ) :
    D.S Δ τ Q b 1 = AlgebraicForms₃ Δ (D.lev Q b) τ := by
  have : (fun g => (∏ w ∈ Q, chB w (b w) ((1 : ∀ w : Pl L, Fin a → Fv w → A) w) (D.p w g⁻¹)) • τ g) = τ := by
    funext g; simp [chB]
  rw [Fac.S, this]

theorem s_insertA {τ : Γ → Matrix ι ι A} (Δ : Subgroup Γ) {Q : Finset (Pl L)} (b : Pl L → Fin a → ℕ) {w : Pl L}
    (h1 : τ 1 = 1) (hinv : ∀ g h, τ (g * D.i w h) = τ g) (hQ : ∀ w' ∈ Q, Gd F T w') (hwQ : w ∉ Q)
    (hw : Gd F T w) (hap : ∀ w' ∈ Q, Apart F w w') (c : Fin a → ℕ) :
    D.S Δ τ (insert w Q) (Function.update b w c) 1 =
      AlgebraicForms₃ Δ (D.lev Q b ⊓ (D.p w).ker) τ ⊓ Iso (D.tr w A ι) (Par w c) 1 := by
  have ne : ∀ w' ∈ Q, w' ≠ w := fun w' h e => hwQ (e ▸ h)
  have lv : D.lev (insert w Q) (Function.update b w c) ⊓ (D.p w).ker = D.lev Q b ⊓ (D.p w).ker := by
    ext u
    simp only [Subgroup.mem_inf, mem_lev, Finset.forall_mem_insert, Function.update_self,
      MonoidHom.mem_ker]
    constructor
    · rintro ⟨⟨hU, -, h2⟩, h3⟩
      exact ⟨⟨hU, fun w' h => by simpa [Function.update_of_ne (ne w' h)] using h2 w' h⟩, h3⟩
    · rintro ⟨⟨hU, h2⟩, h3⟩
      exact ⟨⟨hU, h3 ▸ one_mem _, fun w' h => by simpa [Function.update_of_ne (ne w' h)] using h2 w' h⟩, h3⟩
  rw [forms_trivialCharacter_eq_algebraicForms, algebraicForms_eq_inf_invariants D Δ hw h1 hinv (P := Par w c), lv]
  · intro v hv
    refine (mem_lev D _ _ _).2 ⟨D.iU w hw v (parahoric_le_maximalCompact₂ c hv), ?_⟩
    rw [Finset.forall_mem_insert]
    refine ⟨by simpa [D.pi w hw] using hv, fun w' h => ?_⟩
    rw [D.po w w' hw (hQ w' h) (hap w' h)]; exact one_mem _
  · intro u hu
    simpa using ((mem_lev D _ _ _).1 hu).2 w (Finset.mem_insert_self _ _)

theorem forms_eq_algebraicForms_inf_invariants {τ : Γ → Matrix ι ι A} (Δ : Subgroup Γ) {Q : Finset (Pl L)} (b : Pl L → Fin a → ℕ) {w : Pl L}
    (h1 : τ 1 = 1) (hinv : ∀ g h, τ (g * D.i w h) = τ g) (hQ : ∀ w' ∈ Q, Gd F T w')
    (hw : Gd F T w) (hap : ∀ w' ∈ Q, Apart F w w') :
    D.S Δ τ Q b 1 = AlgebraicForms₃ Δ (D.lev Q b ⊓ (D.p w).ker) τ ⊓ Iso (D.tr w A ι) (Kx w a) 1 := by
  rw [forms_trivialCharacter_eq_algebraicForms, algebraicForms_eq_inf_invariants D Δ hw h1 hinv (P := Kx w a)]
  · intro v hv
    refine (mem_lev D _ _ _).2 ⟨D.iU w hw v hv, fun w' h => ?_⟩
    rw [D.po w w' hw (hQ w' h) (hap w' h)]; exact one_mem _
  · intro u hu
    exact D.pU w hw u ((mem_lev D _ _ _).1 hu).1

theorem tr_step (hF : TameTaylorWilesSystems.T.FinIdx) {τ : Γ → Matrix ι ι A} (Δ : Subgroup Γ) {Q : Finset (Pl L)}
    (b : Pl L → Fin a → ℕ) {w : Pl L} (h1 : τ 1 = 1) (hinv : ∀ g h, τ (g * D.i w h) = τ g)
    (hQ : ∀ w' ∈ Q, Gd F T w') (hwQ : w ∉ Q) (hw : Gd F T w) (hap : ∀ w' ∈ Q, Apart F w w') (c : Fin a → ℕ)
    {f : Γ → ι → A} (hf : f ∈ D.S Δ τ (insert w Q) (Function.update b w c) 1) :
    hkR (D.tr w A ι) (Kx w a) (Par w c) 1 1 f ∈ D.S Δ τ Q b 1 := by
  rw [s_insertA D Δ b h1 hinv hQ hwQ hw hap c] at hf
  rw [forms_eq_algebraicForms_inf_invariants D Δ b h1 hinv hQ hw hap]
  haveI : Finite (Kx w a ⧸ cap (Kx w a) (Par w c) 1) := (hF L w a (fun _ => 0) c 1).1
  exact ⟨doubleCoset_hecke_mem_of_stable _ _ (fun h _ hm => translate_mem_algebraicForms D Δ hw inf_le_right h hm) _ _ _ _ hf.1, hecke_trace_mem_invariants inferInstance hf.2⟩

theorem mapCoeff_heckeOperator_two_levels {A' : Type} [CommRing A'] (w : Pl L) (V V' : Subgroup (Gv w a)) (g : Gv w a)
    (φ : A →+* A') [Finite (V ⧸ cap V V' g)] (f : Γ → ι → A) :
    pf φ (hkR (D.tr w A ι) V V' 1 g f) = hkR (D.tr w A' ι) V V' 1 g (pf φ f) := by
  have := Fintype.ofFinite (V ⧸ cap V V' g)
  simp only [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply]
  ext x i
  simp [pf, Finset.sum_apply, Fac.tr, map_sum, map_mul]
end

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

def ParahoricTraceOperator (A' : Type) [CommRing A'] (i : Fin d.q) : Module.End A' (c.Γ → c.ι → A') :=
  hkR (c.D.tr (d.w i) A' c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1

lemma map_localTrace {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (i : Fin d.q) (f : c.Γ → c.ι → A) :
    pf φ (d.ParahoricTraceOperator A i f) = d.ParahoricTraceOperator A' i (pf φ f) := by
  haveI : Finite (Kx (d.w i) c.a ⧸ cap (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1) :=
    (c.finIdx c.L (d.w i) c.a (fun _ => 0) _ 1).1
  exact mapCoeff_heckeOperator_two_levels c.D _ _ _ _ φ f

lemma map_prod_localTrace {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (s : List (Fin d.q)) (f : c.Γ → c.ι → A) :
    pf φ ((s.map (d.ParahoricTraceOperator A)).prod f) = (s.map (d.ParahoricTraceOperator A')).prod (pf φ f) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [d.map_localTrace, ih]

lemma levelTrace_eq_prod (A' : Type) [CommRing A'] : d.TrQ A' = ((List.finRange d.q).map (d.ParahoricTraceOperator A')).prod := rfl

lemma map_levelTrace {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (f : c.Γ → c.ι → A) :
    pf φ (d.TrQ A f) = d.TrQ A' (pf φ f) := by
  rw [levelTrace_eq_prod, levelTrace_eq_prod, d.map_prod_localTrace]

lemma Tw_HT (A : Type) [CommRing A] (j : d.JT) (i : Fin d.q) : Commute (c.Tw A j.1.1.1) (d.ParahoricTraceOperator A i) := by
  have ap := j.2 _ (d.mem_taylorWilesPlaces.2 ⟨i, rfl⟩)
  refine (doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun x => ?_).symm
  exact (doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun y => tr_comm c.D A c.ι j.1.2.1 (d.taylorWilesPlace_good i) ap y x).symm

lemma commute_sphericalHecke_levelTrace (A : Type) [CommRing A] (j : d.JT) : Commute (c.Tw A j.1.1.1) (d.TrQ A) := by
  rw [levelTrace_eq_prod]
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact d.Tw_HT A j i

lemma list_lev (k : c.κ) {A : Type} [CommRing A] (ψ : OE c.E →+* A) (s : List (Fin d.q)) (hs : s.Nodup)
    (P : Finset (Pl c.L)) (hP : P ⊆ d.TaylorWilesPlaces₄) (hd : ∀ i ∈ s, d.w i ∉ P) (f : c.Γ → c.ι → A)
    (hf : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ψ) (P ∪ (s.map d.w).toFinset) d.bQ 1) :
    (s.map (d.ParahoricTraceOperator A)).prod f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ψ) P d.bQ 1 := by
  induction s generalizing P f with
  | nil => simpa using hf
  | cons i s ih =>
    have hi : d.w i ∉ P := hd i (by simp)
    have hmem : d.w i ∈ d.TaylorWilesPlaces₄ := d.mem_taylorWilesPlaces.2 ⟨i, rfl⟩
    have h2 := ih (List.nodup_cons.1 hs).2 (insert (d.w i) P)
      (Finset.insert_subset hmem hP) (fun i' hi' h => by
        rcases Finset.mem_insert.1 h with e | e
        · exact (List.nodup_cons.1 hs).1 (d.q2_w_inj e ▸ hi')
        · exact hd i' (by simp [hi']) e) f (by
        convert hf using 2
        ext v; simp)
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    have h3 := tr_step c.D c.finIdx c.Δ d.bQ (w := d.w i) (Q := P) (τ := fun g => (c.τ k g).map ψ)
      (by show (c.τ k 1).map ψ = 1
          rw [(c.𝒜 k).rep.1]; exact Matrix.map_one _ (map_zero _) (map_one _)) (fun g h => by simp only [(c.𝒜 k).inv _ (d.taylorWilesPlace_good i) g h])
      (fun w' h => d.good_of_mem_taylorWilesPlaces (hP h)) hi (d.taylorWilesPlace_good i) (fun w' h => d.apart_of_mem_taylorWilesPlaces hmem (hP h) fun e => hi (e ▸ h))
      (d.bQ (d.w i)) (f := (s.map (d.ParahoricTraceOperator A)).prod f) (by simpa using h2)
    exact h3

lemma levelTrace_mem_algebraicForms (k : c.κ) {A : Type} [CommRing A] (ψ : OE c.E →+* A) (f : c.Γ → c.ι → A) (hf : f ∈ d.TaylorWilesLevelForms k A ψ 1) :
    d.TrQ A f ∈ AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map ψ := by
  have e : (List.map d.w (List.finRange d.q)).toFinset = d.TaylorWilesPlaces₄ := by
    ext v; simp [TaylorWilesPlaces₄]
  have := d.list_lev k ψ (List.finRange d.q) (List.nodup_finRange _) ∅ (by simp) (by simp) f (by
    rw [Finset.empty_union, e]; exact hf)
  rw [S_empty] at this
  exact this

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

lemma pushforward_cb_mul {Γ ι A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') {D m : ℕ}
    (b : Fin D → Γ → ι → A) (M : Matrix (Fin D) (Fin m) A) (v : Fin m → A) :
    pf φ (cb b (M *ᵥ v)) = cb (fun i => pf φ (b i)) (M.map φ *ᵥ fun i => φ (v i)) := by
  have := semilinear_map_cb φ (IntegralEigenvalues₂.pfL (Γ := Γ) (ι := ι) φ) (fun c x => IntegralEigenvalues₂.pf_smul φ c x) b (M *ᵥ v)
  refine this.trans ?_
  congr 1
  funext r
  exact RingHom.map_mulVec φ M v r

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

abbrev augmentationRingHom₂ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* OE c.E := (PolarisedDeformation.aug c.E d.q d.N).toRingHom

lemma augmentationRingHom_comp_alg : d.augmentationRingHom₂.comp d.alg = RingHom.id _ := by
  ext o; exact congr_arg _ (aug_alg c.E d.q d.N o)

lemma groupRingReduction_comp_alg : d.groupRingResidueMap.comp d.alg = rs c.E := by
  rw [groupRingResidueMap, RingHom.comp_assoc]
  exact congr_arg _ d.augmentationRingHom_comp_alg

lemma aug_χ (v : Pl c.L) (j : Fin c.a) (y : Fv v) : d.augmentationRingHom₂ (d.χA v j y) = 1 := by
  simp only [χA]
  split_ifs <;> simp [PolarisedDeformation.aug]

lemma augmentationRingHom_character_eq_one : (fun v j y => d.augmentationRingHom₂ (d.χA v j y)) = (1 : ∀ w : Pl c.L, Fin c.a → Fv w → OE c.E) := by
  funext v j y; exact d.aug_χ v j y

lemma groupRingReduction_character_eq_one : (fun v j y => d.groupRingResidueMap (d.χA v j y)) = (1 : ∀ w : Pl c.L, Fin c.a → Fv w → kl c.l) := by
  funext v j y
  show rs c.E (d.augmentationRingHom₂ (d.χA v j y)) = 1
  rw [d.aug_χ, map_one]

lemma baseChangedLevelOperator_augmentation : d.BaseChangedLevelOperator _ d.augmentationRingHom₂ = d.OpQ _ (RingHom.id _) 1 := by rw [BaseChangedLevelOperator, d.augmentationRingHom_comp_alg, d.augmentationRingHom_character_eq_one]
lemma Sq_aug (k : c.κ) : d.BaseChangedLevelForms k _ d.augmentationRingHom₂ = d.TaylorWilesLevelForms k _ (RingHom.id _) 1 := by rw [BaseChangedLevelForms, d.augmentationRingHom_comp_alg, d.augmentationRingHom_character_eq_one]
lemma baseChangedLevelOperator_reduction : d.BaseChangedLevelOperator _ d.groupRingResidueMap = d.OpQ _ (rs c.E) 1 := by rw [BaseChangedLevelOperator, d.groupRingReduction_comp_alg, d.groupRingReduction_character_eq_one]
lemma Sq_red (k : c.κ) : d.BaseChangedLevelForms k _ d.groupRingResidueMap = d.TaylorWilesLevelForms k _ (rs c.E) 1 := by rw [BaseChangedLevelForms, d.groupRingReduction_comp_alg, d.groupRingReduction_character_eq_one]

lemma aug_local : IsLocalHom d.augmentationRingHom₂ := ⟨fun x hx => by
  by_contra hu
  have h1 := (d.gr_max x).1 ((mem_maximalIdeal _).2 hu)
  exact (unit_iff.1 hx) h1⟩

lemma red_local : IsLocalHom d.groupRingResidueMap := by
  have := isLocalHom_residueMap₂ c.E
  have := d.aug_local
  exact RingHom.isLocalHom_comp _ _

lemma levelTrace_mem_localisation (k : c.κ) (f : c.Γ → c.ι → OE c.E)
    (hf : f ∈ Loc (maximalIdeal (OE c.E)) (d.BaseChangedLevelOperator _ d.augmentationRingHom₂) (fun j => d.augmentationRingHom₂ (d.alg (d.aQ j))) (d.BaseChangedLevelForms k _ d.augmentationRingHom₂)) :
    d.TrQ _ f ∈ Loc (maximalIdeal (OE c.E)) (fun j : d.JT => c.Tw (OE c.E) j.1.1.1)
      (fun j => (RingHom.id _) (c.a0 j.1)) (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (RingHom.id _)) := by
  obtain ⟨hS, hN⟩ := hf
  rw [d.Sq_aug] at hS hN
  have hmem := d.levelTrace_mem_algebraicForms k _ f hS
  refine ⟨hmem, fun j N => ?_⟩
  obtain ⟨n, hn⟩ := hN (.inl j) N
  refine ⟨n, ?_⟩
  have e1 : d.augmentationRingHom₂ (d.alg (d.aQ (.inl j))) = c.a0 j.1 := congr_fun (congr_arg DFunLike.coe d.augmentationRingHom_comp_alg) _
  beta_reduce at hn ⊢
  rw [e1, d.baseChangedLevelOperator_augmentation, levelOperator_inl] at hn
  have cm : Commute ((c.Tw (OE c.E) j.1.1.1 - c.a0 j.1 • 1) ^ n) (d.TrQ (OE c.E)) :=
    Commute.pow_left ((d.commute_sphericalHecke_levelTrace _ j).sub_left ((Commute.one_left _).smul_left _)) n
  have e2 : ((c.Tw (OE c.E) j.1.1.1 - (RingHom.id _) (c.a0 j.1) • 1) ^ n) (d.TrQ _ f) =
      d.TrQ _ (((c.Tw (OE c.E) j.1.1.1 - c.a0 j.1 • 1) ^ n) f) := LinearMap.congr_fun cm.eq f
  rw [e2]
  have h3 : d.TrQ _ (((c.Tw (OE c.E) j.1.1.1 - c.a0 j.1 • 1) ^ n) f) ∈
      Submodule.map (d.TrQ (OE c.E)) (maximalIdeal (OE c.E) ^ N • d.TaylorWilesLevelForms k _ (RingHom.id _) 1) :=
    Submodule.mem_map_of_mem hn
  rw [Submodule.map_smul''] at h3
  refine Submodule.smul_mono le_rfl ?_ h3
  rintro _ ⟨g, hg, rfl⟩
  exact d.levelTrace_mem_algebraicForms k _ g hg

lemma mem_residualLocalisedLevelForms (k : c.κ) (f : c.Γ → c.ι → kl c.l) : f ∈ d.LQk k ↔
    f ∈ Loc (maximalIdeal (kl c.l)) (d.BaseChangedLevelOperator _ d.groupRingResidueMap) (fun j => d.groupRingResidueMap (d.alg (d.aQ j))) (d.BaseChangedLevelForms k _ d.groupRingResidueMap) := by
  rw [loc_field, d.Sq_red, d.baseChangedLevelOperator_reduction]
  have e : ∀ j, d.groupRingResidueMap (d.alg (d.aQ j)) = rs c.E (d.aQ j) := fun j =>
    congr_fun (congr_arg DFunLike.coe d.groupRingReduction_comp_alg) _
  simp only [LQk, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace, e]

lemma mem_residualLocalisedBaseForms (k : c.κ) (f : c.Γ → c.ι → kl c.l) : f ∈ d.L0k k ↔
    f ∈ Loc (maximalIdeal (kl c.l)) (fun j : d.JT => c.Tw (kl c.l) j.1.1.1) (fun j => rs c.E (c.a0 j.1))
      (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (rs c.E)) := by
  rw [loc_field]
  simp only [L0k, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

theorem G_ex (k : c.κ) {m : ℕ} (C : Matrix (Fin (d.DA k)) (Fin m) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hL : Loc (maximalIdeal (OE c.E)) (d.BaseChangedLevelOperator _ d.augmentationRingHom₂) (fun j => d.augmentationRingHom₂ (d.alg (d.aQ j))) (d.BaseChangedLevelForms k _ d.augmentationRingHom₂) =
      ↑(Submodule.map (cb fun i => pf d.augmentationRingHom₂ (d.bA k i)) (LinearMap.range (Matrix.toLin' (C.map d.augmentationRingHom₂))))) :
    ∃ G : Matrix (Fin c.dd) (Fin m) (OE c.E), ∀ y : Fin m → OE c.E,
      d.TrQ _ (cb (fun i => pf d.augmentationRingHom₂ (d.bA k i)) (C.map d.augmentationRingHom₂ *ᵥ y)) = cb (c.b0 k) (c.C0' k *ᵥ (G *ᵥ y)) := by
  have hJ := d.localized_forms_away k (OE c.E) (RingHom.id _) (completeLocal_integers c.E c.res.fd) inferInstance
  have h1 : ∀ i : Fin m, ∃ g : Fin c.dd → OE c.E,
      d.TrQ _ (cb (fun i => pf d.augmentationRingHom₂ (d.bA k i)) (C.map d.augmentationRingHom₂ *ᵥ Pi.single i 1)) = cb (c.b0 k) (c.C0' k *ᵥ g) := by
    intro i
    have hm : cb (fun i => pf d.augmentationRingHom₂ (d.bA k i)) (C.map d.augmentationRingHom₂ *ᵥ Pi.single i 1) ∈
        Loc (maximalIdeal (OE c.E)) (d.BaseChangedLevelOperator _ d.augmentationRingHom₂) (fun j => d.augmentationRingHom₂ (d.alg (d.aQ j))) (d.BaseChangedLevelForms k _ d.augmentationRingHom₂) := by
      rw [hL]
      exact ⟨_, ⟨Pi.single i 1, rfl⟩, rfl⟩
    have h2 := d.levelTrace_mem_localisation k _ hm
    rw [hJ] at h2
    obtain ⟨_, ⟨g, rfl⟩, h3⟩ := h2
    refine ⟨g, h3.symm.trans ?_⟩
    rw [Matrix.toLin'_apply]
    rfl
  choose g hg using h1
  refine ⟨Matrix.of fun r i => g i r, fun y => ?_⟩
  let f1 : (Fin m → OE c.E) →ₗ[OE c.E] (c.Γ → c.ι → OE c.E) :=
    d.TrQ _ ∘ₗ cb (fun i => pf d.augmentationRingHom₂ (d.bA k i)) ∘ₗ Matrix.toLin' (C.map d.augmentationRingHom₂)
  let f2 : (Fin m → OE c.E) →ₗ[OE c.E] (c.Γ → c.ι → OE c.E) :=
    cb (c.b0 k) ∘ₗ Matrix.toLin' (c.C0' k) ∘ₗ Matrix.toLin' (Matrix.of fun r i => g i r)
  have : f1 = f2 := lin_eq_single f1 f2 fun i => by
    simp only [f1, f2, LinearMap.comp_apply, Matrix.toLin'_apply]
    rw [hg i]
    congr 2
    ext r
    simp [Matrix.mulVec_single_one]
  simpa [f1, f2] using LinearMap.congr_fun this y

lemma single_map {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') {m : ℕ} (i : Fin m) :
    (fun j : Fin m => φ ((Pi.single i (1 : A) : Fin m → A) j)) = Pi.single i 1 := by
  funext j
  by_cases e : j = i
  · subst e; simp
  · simp [Pi.single_apply, e]

theorem lat_ex (hT : TraceMapBijective c d) (k : c.κ) : ∃ (e : Matrix (Fin (d.DA k)) (Fin (d.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (C : Matrix (Fin (d.DA k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (R : Matrix (Fin c.dd) (Fin (d.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)),
    e ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (d.bA k) (d.BaseChangedLevelOperator _ (RingHom.id _) j)) ∧
    R * C = 1 ∧ C * R = e ∧
    (∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (d.BaseChangedLevelOperator A' φ) (fun j => φ (d.alg (d.aQ j))) (d.BaseChangedLevelForms k A' φ) =
        ↑(Submodule.map (cb fun i => pf φ (d.bA k i)) (LinearMap.range (Matrix.toLin' (e.map φ))))) ∧
    ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.augmentationRingHom₂ (d.bA k i)) (C.map d.augmentationRingHom₂ *ᵥ v)) =
      cb (c.b0 k) (c.C0' k *ᵥ v) := by
  obtain ⟨e, m, C, R, he, h1, h2, hL⟩ := d.loc_ex k
  have hLO := hL (OE c.E) d.augmentationRingHom₂ (completeLocal_integers c.E c.res.fd) d.aug_local
  obtain ⟨G, hG⟩ := d.G_ex k C hLO
  have hLk := hL (kl c.l) d.groupRingResidueMap (cl_field _) d.red_local
  have hJk := d.localized_forms_away k (kl c.l) (rs c.E) (cl_field _) (isLocalHom_residueMap₂ c.E)
  have H2 : ∀ y : Fin m → kl c.l, d.TrQ _ (cb (fun i => pf d.groupRingResidueMap (d.bA k i)) (C.map d.groupRingResidueMap *ᵥ y)) =
      cb (fun i => pf (rs c.E) (c.b0 k i)) ((c.C0' k).map (rs c.E) *ᵥ (G.map (rs c.E) *ᵥ y)) := by
    let f1 : (Fin m → kl c.l) →ₗ[kl c.l] (c.Γ → c.ι → kl c.l) :=
      d.TrQ _ ∘ₗ cb (fun i => pf d.groupRingResidueMap (d.bA k i)) ∘ₗ Matrix.toLin' (C.map d.groupRingResidueMap)
    let f2 : (Fin m → kl c.l) →ₗ[kl c.l] (c.Γ → c.ι → kl c.l) :=
      cb (fun i => pf (rs c.E) (c.b0 k i)) ∘ₗ Matrix.toLin' ((c.C0' k).map (rs c.E)) ∘ₗ Matrix.toLin' (G.map (rs c.E))
    have : f1 = f2 := lin_eq_single f1 f2 fun i => by
      have e0 := congr_arg (pf (rs c.E)) (hG (Pi.single i 1))
      rw [d.map_levelTrace, pushforward_cb_mul, pushforward_cb_mul, single_map] at e0
      have e1 : (fun r => rs c.E ((G *ᵥ Pi.single i 1) r)) = G.map (rs c.E) *ᵥ Pi.single i 1 := by
        rw [← single_map (rs c.E) i]
        exact funext (RingHom.map_mulVec _ _ _)
      rw [e1] at e0
      exact e0
    intro y
    simpa [f1, f2] using LinearMap.congr_fun this y
  have hb := (d.levelFormsBasis_spec k (kl c.l) d.groupRingResidueMap).1
  have hb0 := (c.b0_spec k (kl c.l) (rs c.E)).1
  have hX : ∀ y y', cb (fun i => pf d.groupRingResidueMap (d.bA k i)) (C.map d.groupRingResidueMap *ᵥ y) =
      cb (fun i => pf d.groupRingResidueMap (d.bA k i)) (C.map d.groupRingResidueMap *ᵥ y') → y = y' := fun y y' h =>
    inj_C h1 d.groupRingResidueMap (by simpa only [Matrix.toLin'_apply] using cb_injective_of_linearIndependent _ hb h)
  have hY : ∀ z z', cb (fun i => pf (rs c.E) (c.b0 k i)) ((c.C0' k).map (rs c.E) *ᵥ z) =
      cb (fun i => pf (rs c.E) (c.b0 k i)) ((c.C0' k).map (rs c.E) *ᵥ z') → z = z' := fun z z' h =>
    inj_C (c.reindexed_retraction_mul_inclusion k) (rs c.E) (by simpa only [Matrix.toLin'_apply] using cb_injective_of_linearIndependent _ hb0 h)
  have memQ : ∀ y, cb (fun i => pf d.groupRingResidueMap (d.bA k i)) (C.map d.groupRingResidueMap *ᵥ y) ∈ d.LQk k := fun y => by
    rw [d.mem_residualLocalisedLevelForms, hLk]
    exact ⟨_, ⟨y, rfl⟩, rfl⟩
  have formQ : ∀ f ∈ d.LQk k, ∃ y, cb (fun i => pf d.groupRingResidueMap (d.bA k i)) (C.map d.groupRingResidueMap *ᵥ y) = f := fun f hf => by
    rw [d.mem_residualLocalisedLevelForms, hLk] at hf
    obtain ⟨_, ⟨y, rfl⟩, h⟩ := hf
    exact ⟨y, h⟩
  have mem0 : ∀ z, cb (fun i => pf (rs c.E) (c.b0 k i)) ((c.C0' k).map (rs c.E) *ᵥ z) ∈ d.L0k k := fun z => by
    rw [d.mem_residualLocalisedBaseForms, hJk]
    exact ⟨_, ⟨z, rfl⟩, rfl⟩
  have hinj : Function.Injective (Matrix.toLin' (G.map (rs c.E))) := fun y y' h => by
    simp only [Matrix.toLin'_apply] at h
    have e1 := (H2 y).trans ((by rw [h] : _ = _).trans (H2 y').symm)
    exact hX _ _ ((hT k).injOn (memQ y) (memQ y') e1)
  have hsurj : Function.Surjective (Matrix.toLin' (G.map (rs c.E))) := fun z => by
    obtain ⟨f, hf, e1⟩ := (hT k).surjOn (mem0 z)
    obtain ⟨y, rfl⟩ := formQ f hf
    exact ⟨y, by rw [Matrix.toLin'_apply]; exact hY _ _ ((H2 y).symm.trans e1)⟩
  have hm : m = c.dd := by
    have := (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq
    simpa using this
  subst hm
  have hdet : IsUnit G.det := by
    have h0 : rs c.E G.det ≠ 0 := by
      rw [RingHom.map_det]; exact det_ne_of_inj _ hinj
    exact unit_iff.2 fun h => h0 ((residueMap_eq_zero_iff₅ c.E _).2 h)
  have hGZ := Matrix.mul_nonsing_inv G hdet
  have hZG := Matrix.nonsing_inv_mul G hdet
  have one_map : ((1 : Matrix (Fin c.dd) (Fin c.dd) (OE c.E))).map d.alg = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨e, C * G⁻¹.map d.alg, G.map d.alg * R, he, ?_, ?_, fun A' _ _ φ h3 h4 => ?_, fun v => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, h1, Matrix.one_mul, ← Matrix.map_mul, hGZ, one_map]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (G⁻¹.map d.alg), ← Matrix.map_mul, hZG, one_map, Matrix.one_mul, h2]
  · rw [range_idempotent_map_eq_range_factor h1 h2 φ]; exact hL A' φ h3 h4
  · have eZ : (G⁻¹.map d.alg).map d.augmentationRingHom₂ = G⁻¹ := by
      exact Matrix.ext fun i j => congr_fun (congr_arg DFunLike.coe d.augmentationRingHom_comp_alg) (G⁻¹ i j)
    rw [Matrix.map_mul, eZ, ← Matrix.mulVec_mulVec, hG, Matrix.mulVec_mulVec _ G, hGZ, Matrix.one_mulVec]

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

abbrev lam : Ideal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
abbrev BB : Type := PolarisedDeformation.DiamondGroupRing c.E d.q d.N ⧸ d.lam
abbrev pB : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* d.BB := Ideal.Quotient.mk d.lam

lemma lam_le : d.lam ≤ maximalIdeal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := Ideal.span_le.2 (by
  rintro _ ⟨o, ho, rfl⟩
  rw [SetLike.mem_coe, gr_max, aug_alg]
  exact ho)

lemma alg_lam (o : OE c.E) (ho : o ∈ maximalIdeal (OE c.E)) : d.alg o ∈ d.lam :=
  Ideal.subset_span ⟨o, mem_lam.1 ho, rfl⟩

instance heckeAlgebra_nontrivial : Nontrivial d.BB :=
  Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top d.lam_le)

instance pbLocal : IsLocalHom d.pB := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective

instance bbLocal : IsLocalRing d.BB := IsLocalRing.of_surjective d.pB Ideal.Quotient.mk_surjective

lemma isCompleteNoetherianLocal_coeffRing : IsCompleteNoetherianLocal₇ d.BB := by
  have hN := d.groupRing_completeLocal.1
  refine ⟨inferInstance, ?_⟩
  obtain ⟨n, hn⟩ := Ideal.exists_radical_pow_le_of_fg (lI c.E d.q d.N)
    (IsNoetherian.noetherian (lI c.E d.q d.N).radical)
  have hl : lI c.E d.q d.N ≤ d.lam := Ideal.map_le_iff_le_comap.2 fun o ho => d.alg_lam o ho
  have hm : maximalIdeal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) ≤ (lI c.E d.q d.N).radical := fun x hx =>
    mI_le_radical_lI c.E d.q d.N (mem_lam.2 ((d.gr_max x).1 hx))
  have hmap : maximalIdeal d.BB = (maximalIdeal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)).map d.pB := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 hx (hu.map d.pB))
    · refine Ideal.map_le_iff_le_comap.2 fun y hy => (mem_maximalIdeal _).2 fun hu => ?_
      exact (mem_maximalIdeal _).1 hy (isUnit_of_map_unit d.pB y hu)
  have h0 : maximalIdeal d.BB ^ n = ⊥ := by
    rw [hmap, ← Ideal.map_pow, eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro x hx
    have : x ∈ d.lam := hl (hn (Ideal.pow_right_mono hm n hx))
    rw [Ideal.mem_comap, Ideal.mem_bot]
    exact Ideal.Quotient.eq_zero_iff_mem.2 this
  exact LocalLiftingRing.A.compl_nil h0

def rB : d.BB →+* kl c.l := Ideal.Quotient.lift d.lam d.groupRingResidueMap fun a ha => by
  have h := (d.gr_max a).1 (d.lam_le ha)
  exact (residueMap_eq_zero_iff₅ c.E _).2 h

lemma rB_comp_pB_eq_redA : d.rB.comp d.pB = d.groupRingResidueMap := RingHom.ext fun x => rfl

lemma Sq_B (k k' : c.κ) : d.BaseChangedLevelForms k d.BB d.pB = d.BaseChangedLevelForms k' d.BB d.pB := by
  rw [BaseChangedLevelForms, BaseChangedLevelForms, TaylorWilesLevelForms, TaylorWilesLevelForms, GroupRingTwist.levelForms_eq_algebraicForms_twist, GroupRingTwist.levelForms_eq_algebraicForms_twist]
  refine IntegralEigenvalues₂.Fm_congr_of_eq_on_level fun u hu => ?_
  have hU : u ∈ c.U := ((mem_lev c.D _ _ _).1 hu).1
  simp only [GroupRingTwist.twG]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply]
  refine Ideal.Quotient.eq.2 ?_
  show d.alg _ - d.alg _ ∈ d.lam
  rw [← map_sub]
  exact d.alg_lam _ (c.cong k k' u hU i j)

end TaylorWilesLevelData₃

namespace Ctx
variable (c : Ctx)

def ιk : c.kE →+* kl c.l :=
  have := isLocalHom_residueMap₂ c.E
  ResidueField.lift (rs c.E)

lemma ιk_comp : c.ιk.comp c.rE = rs c.E := by
  have := isLocalHom_residueMap₂ c.E
  exact ResidueField.lift_comp_residue (rs c.E)

def γl (i : Fin c.dd) : c.Γ → c.ι → kl c.l := pf c.ιk (c.γ i)

lemma linearCombination_residual_basis (k : c.κ) (z : Fin c.dd → kl c.l) :
    cb (fun m => pf (rs c.E) (c.b0 k m)) ((c.C0' k).map (rs c.E) *ᵥ z) = cb (A := kl c.l) c.γl z := by
  let f1 : (Fin c.dd → kl c.l) →ₗ[kl c.l] (c.Γ → c.ι → kl c.l) :=
    cb (fun m => pf (rs c.E) (c.b0 k m)) ∘ₗ Matrix.toLin' ((c.C0' k).map (rs c.E))
  have : f1 = cb (A := kl c.l) c.γl := lin_eq_single _ _ fun i => by
    have e0 := congr_arg (pf c.ιk) (c.basisComb_incl_mulVec k (Pi.single i 1))
    rw [pushforward_cb_mul, TaylorWilesLevelData₃.single_map, cb_single_one] at e0
    have e1 : ((c.C0' k).map c.rE).map c.ιk = (c.C0' k).map (rs c.E) := by
      rw [← c.ιk_comp]; rfl
    have e2 : (fun m => pf c.ιk (pf c.rE (c.b0 k m))) = fun m => pf (rs c.E) (c.b0 k m) := by
      rw [← c.ιk_comp]; rfl
    rw [e1, e2] at e0
    rw [cb_single_one]
    simpa [f1, γl] using e0
  simpa [f1] using LinearMap.congr_fun this z

lemma γl_inj (k : c.κ) {z z' : Fin c.dd → kl c.l} (h : cb (A := kl c.l) c.γl z = cb (A := kl c.l) c.γl z') :
    z = z' := by
  rw [← c.linearCombination_residual_basis k, ← c.linearCombination_residual_basis k] at h
  exact inj_C (c.reindexed_retraction_mul_inclusion k) (rs c.E) (by
    simpa only [Matrix.toLin'_apply] using cb_injective_of_linearIndependent _ (c.b0_spec k (kl c.l) (rs c.E)).1 h)

end Ctx
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

lemma red_γ (k : c.κ) (C : Matrix (Fin (d.DA k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hN : ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.augmentationRingHom₂ (d.bA k i)) (C.map d.augmentationRingHom₂ *ᵥ v)) =
      cb (c.b0 k) (c.C0' k *ᵥ v)) (z : Fin c.dd → kl c.l) :
    d.TrQ _ (cb (fun i => pf d.groupRingResidueMap (d.bA k i)) (C.map d.groupRingResidueMap *ᵥ z)) = cb (A := kl c.l) c.γl z := by
  let f1 : (Fin c.dd → kl c.l) →ₗ[kl c.l] (c.Γ → c.ι → kl c.l) :=
    d.TrQ _ ∘ₗ cb (fun i => pf d.groupRingResidueMap (d.bA k i)) ∘ₗ Matrix.toLin' (C.map d.groupRingResidueMap)
  have : f1 = cb (A := kl c.l) c.γl := lin_eq_single _ _ fun i => by
    have e0 := congr_arg (pf (rs c.E)) (hN (Pi.single i 1))
    rw [d.map_levelTrace, pushforward_cb_mul, pushforward_cb_mul, single_map] at e0
    exact e0.trans (c.linearCombination_residual_basis k _)
  simpa [f1] using LinearMap.congr_fun this z

theorem Y_ex (e : ∀ k, Matrix (Fin (d.DA k)) (Fin (d.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (C : ∀ k, Matrix (Fin (d.DA k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (R : ∀ k, Matrix (Fin c.dd) (Fin (d.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (h1 : ∀ k, R k * C k = 1) (h2 : ∀ k, C k * R k = e k)
    (hL : ∀ k, Loc (maximalIdeal d.BB) (d.BaseChangedLevelOperator _ d.pB) (fun j => d.pB (d.alg (d.aQ j))) (d.BaseChangedLevelForms k _ d.pB) =
      ↑(Submodule.map (cb fun i => pf d.pB (d.bA k i)) (LinearMap.range (Matrix.toLin' ((e k).map d.pB)))))
    (hN : ∀ k, ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.augmentationRingHom₂ (d.bA k i)) ((C k).map d.augmentationRingHom₂ *ᵥ v)) =
      cb (c.b0 k) (c.C0' k *ᵥ v)) (k₁ k : c.κ) :
    ∃ Y : Matrix (Fin c.dd) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N), Y.map d.augmentationRingHom₂ = 1 ∧ ∀ v : Fin c.dd → d.BB,
      cb (fun i => pf d.pB (d.bA k i)) ((C k * Y).map d.pB *ᵥ v) =
        cb (fun i => pf d.pB (d.bA k₁ i)) ((C k₁).map d.pB *ᵥ v) := by
  have hLB : ∀ k, Loc (maximalIdeal d.BB) (d.BaseChangedLevelOperator _ d.pB) (fun j => d.pB (d.alg (d.aQ j))) (d.BaseChangedLevelForms k _ d.pB) =
      ↑(Submodule.map (cb fun i => pf d.pB (d.bA k i)) (LinearMap.range (Matrix.toLin' ((C k).map d.pB)))) :=
    fun k => by rw [hL k, range_idempotent_map_eq_range_factor (h1 k) (h2 k) d.pB]
  have step : ∀ i : Fin c.dd, ∃ y : Fin c.dd → d.BB, cb (fun i => pf d.pB (d.bA k i)) ((C k).map d.pB *ᵥ y) =
      cb (fun i => pf d.pB (d.bA k₁ i)) ((C k₁).map d.pB *ᵥ Pi.single i 1) := fun i => by
    have m1 : cb (fun i => pf d.pB (d.bA k₁ i)) ((C k₁).map d.pB *ᵥ Pi.single i 1) ∈
        Loc (maximalIdeal d.BB) (d.BaseChangedLevelOperator _ d.pB) (fun j => d.pB (d.alg (d.aQ j))) (d.BaseChangedLevelForms k₁ _ d.pB) := by
      rw [hLB k₁]
      exact ⟨_, ⟨Pi.single i 1, rfl⟩, rfl⟩
    rw [d.Sq_B k₁ k, hLB k] at m1
    obtain ⟨_, ⟨y, rfl⟩, h⟩ := m1
    exact ⟨y, h⟩
  choose y hy using step
  have hs : ∀ r i, ∃ a, d.pB a = y i r := fun r i => Ideal.Quotient.mk_surjective _
  choose Y2 hY2 using hs
  let Y3 : Matrix (Fin c.dd) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := Matrix.of Y2
  have hcol : ∀ i, Y3.map d.pB *ᵥ Pi.single i 1 = y i := fun i => by
    ext r; simp [Y3, Matrix.mulVec_single_one, hY2]
  have P : ∀ v : Fin c.dd → d.BB, cb (fun i => pf d.pB (d.bA k i)) ((C k).map d.pB *ᵥ (Y3.map d.pB *ᵥ v)) =
      cb (fun i => pf d.pB (d.bA k₁ i)) ((C k₁).map d.pB *ᵥ v) := by
    let f1 : (Fin c.dd → d.BB) →ₗ[d.BB] (c.Γ → c.ι → d.BB) :=
      cb (fun i => pf d.pB (d.bA k i)) ∘ₗ Matrix.toLin' ((C k).map d.pB) ∘ₗ Matrix.toLin' (Y3.map d.pB)
    let f2 : (Fin c.dd → d.BB) →ₗ[d.BB] (c.Γ → c.ι → d.BB) :=
      cb (fun i => pf d.pB (d.bA k₁ i)) ∘ₗ Matrix.toLin' ((C k₁).map d.pB)
    have : f1 = f2 := lin_eq_single _ _ fun i => by
      simp only [f1, f2, LinearMap.comp_apply, Matrix.toLin'_apply]
      rw [hcol, hy]
    intro v
    simpa [f1, f2] using LinearMap.congr_fun this v
  have hred : ∀ i, (fun j => d.rB (y i j)) = Pi.single i 1 := fun i => by
    have e0 := congr_arg (pf d.rB) (hy i)
    rw [pushforward_cb_mul, pushforward_cb_mul, single_map] at e0
    have e1 := congr_arg (d.TrQ (kl c.l)) e0
    have a1 := d.red_γ k (C k) (hN k) (fun j => d.rB (y i j))
    have a2 := d.red_γ k₁ (C k₁) (hN k₁) (Pi.single i 1)
    exact c.γl_inj k (a1.symm.trans (e1.trans a2))
  have hY1 : Y3.map d.groupRingResidueMap = 1 := Matrix.ext fun r i => by
    have := congr_fun (hred i) r
    have e2 : d.rB (y i r) = d.groupRingResidueMap (Y2 r i) := by rw [← hY2]; rfl
    rw [e2] at this
    simp only [Matrix.map_apply, Y3, Matrix.of_apply]
    rw [this, Matrix.one_apply, Pi.single_apply]
  let T : Matrix (Fin c.dd) (Fin c.dd) (OE c.E) := Y3.map d.augmentationRingHom₂ - 1
  have hT : ∀ r i, T r i ∈ maximalIdeal (OE c.E) := fun r i => by
    refine mem_lam.2 ((residueMap_eq_zero_iff₅ c.E _).1 ?_)
    have := congr_fun (congr_fun hY1 r) i
    simp only [T, Matrix.sub_apply, map_sub, Matrix.map_apply]
    have e3 : rs c.E (d.augmentationRingHom₂ (Y3 r i)) = d.groupRingResidueMap (Y3 r i) := rfl
    rw [e3]
    simp only [Matrix.map_apply] at this
    rw [this, sub_eq_zero]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨Y3 - T.map d.alg, Matrix.ext fun r i => ?_, fun v => ?_⟩
  · simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
    have : d.augmentationRingHom₂ (d.alg (T r i)) = T r i := congr_fun (congr_arg DFunLike.coe d.augmentationRingHom_comp_alg) _
    rw [this]
    simp [T]
  · have e4 : (Y3 - T.map d.alg).map d.pB = Y3.map d.pB := Matrix.ext fun r i => by
      simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (d.alg_lam _ (hT r i)), sub_zero]
    rw [Matrix.map_mul, e4, ← Matrix.mulVec_mulVec]
    exact P v

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

lemma baseChangedLevelOperator_basis_mem_span (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') (j : d.JT ⊕ Fin d.q)
    (i : Fin (d.DA k)) : d.BaseChangedLevelOperator A' φ j (pf φ (d.bA k i)) ∈
      Submodule.span A' (Set.range fun i => pf φ (d.bA k i)) := by
  rw [(d.levelFormsBasis_spec k A' φ).2]
  refine d.levelOperator_mem_levelForms k A' _ _ (d.q2_adm φ) j _ ?_
  rw [← (d.levelFormsBasis_spec k A' φ).2]
  exact Submodule.subset_span ⟨i, rfl⟩

lemma Tw_span (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') (j : d.JT)
    (i : Fin (d.DA k)) : c.Tw A' j.1.1.1 (pf φ (d.bA k i)) ∈
      Submodule.span A' (Set.range fun i => pf φ (d.bA k i)) := d.baseChangedLevelOperator_basis_mem_span k A' φ (.inl j) i

lemma mat_comm (k : c.κ) (j j' : d.JT ⊕ Fin d.q) :
    mat (d.bA k) (d.BaseChangedLevelOperator _ (RingHom.id _) j) * mat (d.bA k) (d.BaseChangedLevelOperator _ (RingHom.id _) j') =
      mat (d.bA k) (d.BaseChangedLevelOperator _ (RingHom.id _) j') * mat (d.bA k) (d.BaseChangedLevelOperator _ (RingHom.id _) j) := by
  have hb : LinearIndependent (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (d.bA k) := (d.levelFormsBasis_spec k _ (RingHom.id _)).1
  have hsp : Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (d.bA k)) = d.BaseChangedLevelForms k _ (RingHom.id _) :=
    (d.levelFormsBasis_spec k _ (RingHom.id _)).2
  have m1 : ∀ j i, d.BaseChangedLevelOperator _ (RingHom.id _) j (d.bA k i) ∈
      Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (d.bA k)) := fun j i => d.baseChangedLevelOperator_basis_mem_span k _ (RingHom.id _) j i
  rw [← mat_mul (d.bA k) hb _ _ (m1 j) (m1 j'), ← mat_mul (d.bA k) hb _ _ (m1 j') (m1 j)]
  refine mat_congr (d.bA k) hb _ _ (fun i => ?_) (fun i => ?_)
  · rw [hsp]
    refine d.levelOperator_mem_levelForms k _ _ _ (d.q2_adm (RingHom.id _)) j' _ (d.levelOperator_mem_levelForms k _ _ _ (d.q2_adm (RingHom.id _)) j _ ?_)
    show _ ∈ d.BaseChangedLevelForms k _ (RingHom.id _)
    rw [← hsp]; exact Submodule.subset_span ⟨i, rfl⟩
  · exact d.baseChangedLevelOperator_comm k j j' _ (by rw [← hsp]; exact Submodule.subset_span ⟨i, rfl⟩)

lemma mat_Tw_map (k : c.κ) (j : d.JT) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') :
    (mat (d.bA k) (c.Tw _ j.1.1.1)).map φ = mat (fun i => pf φ (d.bA k i)) (c.Tw A' j.1.1.1) :=
  (mat_map φ ⟨⟨pf φ, by ext; simp [pf]⟩, by intros; ext; simp [pf]⟩ (fun _ _ => by ext; simp [pf]) (d.bA k)
    (d.levelFormsBasis_spec k A' φ).1 (c.Tw _ j.1.1.1) (c.Tw A' j.1.1.1) (fun i => d.Tw_span k _ (RingHom.id _) j i)
    (fun i => (map_sphericalHecke φ _ _).symm)).symm

lemma M_act (k : c.κ) (j : d.JT) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A')
    (C' : Matrix (Fin (d.DA k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (M : Matrix (Fin c.dd) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hCM : C' * M = mat (d.bA k) (c.Tw _ j.1.1.1) * C') (v : Fin c.dd → A') :
    cb (fun i => pf φ (d.bA k i)) (C'.map φ *ᵥ (M.map φ *ᵥ v)) =
      c.Tw A' j.1.1.1 (cb (fun i => pf φ (d.bA k i)) (C'.map φ *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hCM, Matrix.map_mul, d.mat_Tw_map k j A' φ,
    ← Matrix.mulVec_mulVec, mat_spec _ _ (d.Tw_span k A' φ j)]

lemma aug_M (k : c.κ) (j : d.JT) (C' : Matrix (Fin (d.DA k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (M : Matrix (Fin c.dd) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hCM : C' * M = mat (d.bA k) (c.Tw _ j.1.1.1) * C')
    (hN : ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.augmentationRingHom₂ (d.bA k i)) (C'.map d.augmentationRingHom₂ *ᵥ v)) =
      cb (c.b0 k) (c.C0' k *ᵥ v)) : M.map d.augmentationRingHom₂ = c.LocalisedHeckeMatrix₂ k j.1 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply]
  have hb : LinearIndependent (OE c.E) (c.b0 k) := (c.b0_spec k _ (RingHom.id _)).1
  have hT : ∀ i, c.Tw (OE c.E) j.1.1.1 (c.b0 k i) ∈ Submodule.span (OE c.E) (Set.range (c.b0 k)) := fun i =>
    c.sphericalHecke_basis_mem_span k _ (RingHom.id _) j.1.2.1 i
  have e1 := hN (M.map d.augmentationRingHom₂ *ᵥ v)
  rw [d.M_act k j _ d.augmentationRingHom₂ C' M hCM v] at e1
  have e2 : d.TrQ _ (c.Tw (OE c.E) j.1.1.1 (cb (fun i => pf d.augmentationRingHom₂ (d.bA k i)) (C'.map d.augmentationRingHom₂ *ᵥ v))) =
      c.Tw (OE c.E) j.1.1.1 (d.TrQ _ (cb (fun i => pf d.augmentationRingHom₂ (d.bA k i)) (C'.map d.augmentationRingHom₂ *ᵥ v))) :=
    (LinearMap.congr_fun (d.commute_sphericalHecke_levelTrace _ j).eq _).symm
  rw [e2, hN v, ← mat_spec (c.b0 k) _ hT] at e1
  have e3 : mat (c.b0 k) (c.Tw (OE c.E) j.1.1.1) *ᵥ (c.C0' k *ᵥ v) = c.C0' k *ᵥ (c.LocalisedHeckeMatrix₂ k j.1 *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    exact (c.incl_mul_heckeMatrix k j.1).symm
  rw [e3] at e1
  have e4 := cb_injective_of_linearIndependent _ hb e1
  exact (inj_C (c.reindexed_retraction_mul_inclusion k) (RingHom.id _) (by simpa using e4)).symm

theorem qLoc (c : Ctx) (d : TaylorWilesLevelData₃ c) (hT : TraceMapBijective c d) : TaylorWilesLevelLattice c d := by
  choose e C R he h1 h2 hL hN using d.lat_ex hT
  have hLB := fun k => hL k d.BB d.pB d.isCompleteNoetherianLocal_coeffRing inferInstance
  choose Y hY1 hY2 using d.Y_ex e C R h1 h2 hLB hN c.k₀
  have hdet : ∀ k, IsUnit (Y k).det := fun k => by
    have := d.aug_local
    refine isUnit_of_map_unit d.augmentationRingHom₂ _ ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hY1 k]; simp
  have YZ := fun k => Matrix.mul_nonsing_inv (Y k) (hdet k)
  have ZY := fun k => Matrix.nonsing_inv_mul (Y k) (hdet k)
  have h1' : ∀ k, ((Y k)⁻¹ * R k) * (C k * Y k) = 1 := fun k => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R k), h1, Matrix.one_mul, ZY]
  have h2' : ∀ k, (C k * Y k) * ((Y k)⁻¹ * R k) = e k := fun k => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Y k), YZ, Matrix.one_mul, h2]
  have eC : ∀ k, e k * (C k * Y k) = C k * Y k := fun k => by
    rw [← h2' k, Matrix.mul_assoc, h1', Matrix.mul_one]
  have comm : ∀ k j, e k * mat (d.bA k) (d.BaseChangedLevelOperator _ (RingHom.id _) j) = mat (d.bA k) (d.BaseChangedLevelOperator _ (RingHom.id _) j) * e k :=
    fun k j => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (he k)
      (by rintro _ ⟨j', rfl⟩; exact d.mat_comm k j j')).symm.eq
  have hCM : ∀ k (j : d.JT), (C k * Y k) * ((Y k)⁻¹ * R k * mat (d.bA k) (c.Tw _ j.1.1.1) * (C k * Y k)) =
      mat (d.bA k) (c.Tw _ j.1.1.1) * (C k * Y k) := fun k j => by
    have e1 : mat (d.bA k) (c.Tw _ j.1.1.1) = mat (d.bA k) (d.BaseChangedLevelOperator _ (RingHom.id _) (.inl j)) := by
      rw [d.baseChangedLevelOperator_id]; rfl
    rw [e1]
    calc _ = ((C k * Y k) * ((Y k)⁻¹ * R k)) * mat (d.bA k) (d.BaseChangedLevelOperator _ (RingHom.id _) (.inl j)) * (C k * Y k) := by
          simp only [Matrix.mul_assoc]
      _ = mat (d.bA k) (d.BaseChangedLevelOperator _ (RingHom.id _) (.inl j)) * (e k * (C k * Y k)) := by
          rw [h2', comm, Matrix.mul_assoc]
      _ = _ := by rw [eC]
  have hN' : ∀ k, ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.augmentationRingHom₂ (d.bA k i))
      ((C k * Y k).map d.augmentationRingHom₂ *ᵥ v)) = cb (c.b0 k) (c.C0' k *ᵥ v) := fun k v => by
    rw [Matrix.map_mul, hY1 k, Matrix.mul_one]; exact hN k v
  refine ⟨d.DA, d.bA, e, fun k => C k * Y k, fun k => (Y k)⁻¹ * R k, fun k A' _ φ => d.levelFormsBasis_spec k A' φ,
    fun k => ⟨h1' k, h2' k, ?_, ?_⟩, fun k A' _ _ φ a b => ?_, fun k j => ?_, fun k k' j r s => ?_⟩
  · rw [← h2' k, Matrix.mul_assoc, ← Matrix.mul_assoc _ (C k * Y k), h1', Matrix.one_mul]
  · have := he k
    rwa [d.baseChangedLevelOperator_id] at this
  · rw [← range_idempotent_map_eq_range_factor (h1' k) (h2' k) φ]
    exact hL k A' φ a b
  · exact d.aug_M k j _ _ (hCM k j) (hN' k)
  · have hbB := (d.levelFormsBasis_spec c.k₀ d.BB d.pB).1
    have inj : ∀ v v' : Fin c.dd → d.BB, cb (fun i => pf d.pB (d.bA c.k₀ i)) ((C c.k₀).map d.pB *ᵥ v) =
        cb (fun i => pf d.pB (d.bA c.k₀ i)) ((C c.k₀).map d.pB *ᵥ v') → v = v' := fun v v' h =>
      inj_C (h1 c.k₀) d.pB (by simpa only [Matrix.toLin'_apply] using cb_injective_of_linearIndependent _ hbB h)
    have act : ∀ k (v : Fin c.dd → d.BB),
        cb (fun i => pf d.pB (d.bA c.k₀ i)) ((C c.k₀).map d.pB *ᵥ
          (((Y k)⁻¹ * R k * mat (d.bA k) (c.Tw _ j.1.1.1) * (C k * Y k)).map d.pB *ᵥ v)) =
        c.Tw d.BB j.1.1.1 (cb (fun i => pf d.pB (d.bA c.k₀ i)) ((C c.k₀).map d.pB *ᵥ v)) := fun k v => by
      rw [← hY2 k, ← hY2 k v]
      exact d.M_act k j _ d.pB _ _ (hCM k j) v
    have eq : ((Y k)⁻¹ * R k * mat (d.bA k) (c.Tw _ j.1.1.1) * (C k * Y k)).map d.pB =
        ((Y k')⁻¹ * R k' * mat (d.bA k') (c.Tw _ j.1.1.1) * (C k' * Y k')).map d.pB := by
      refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      simp only [Matrix.toLin'_apply]
      exact inj _ _ ((act k v).trans (act k' v).symm)
    exact Ideal.Quotient.eq.1 (congr_fun (congr_fun eq r) s)

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
