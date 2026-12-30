import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesCM.FrobeniusDensityDiscreteLogarithms
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TaylorWilesPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesGroupRings
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesCM.AdjointRepresentation
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField Module PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching
namespace DecompositionInertiaCharacters
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem pow_sub_mem {P : Ideal Zb} {a b : Zb} (n : ℕ) (h : a - b ∈ P) : a ^ n - b ^ n ∈ P := by
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow a b n
  rw [hc]; exact P.mul_mem_right _ h

theorem dec_mem {P : Ideal Zb} {g : G} (hg : g ∈ Dec P) {a : Zb} (h : a ∈ P) : g • a ∈ P := by
  have : g • a ∈ g • P := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]; exact h
  rwa [mem_Dec.1 hg] at this

theorem act_pow {k : Fld} (hk : FiniteDimensional ℚ k) {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∈ loc k P)
    (x : Zb) : ∃ m : ℕ, g • x - x ^ m ∈ P := by
  have : NumberField k := ⟨⟩
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob k P
  have hx : IsIntegral ℚ (x : Qb) := Algebra.IsIntegral.isIntegral _
  have fN : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(x : Qb)}) :=
    IntermediateField.adjoin.finiteDimensional hx
  obtain ⟨a, σ, u, hσ, -, hu, rfl⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul hk hP hφ _ fN g hg
  have hux : u • x = x := Subtype.ext (mem_Gal_adjoin.1 hu)
  have h1 := mem_Ine.1 hσ.1 (φ ^ a • x)
  have h2 := Ideal.Quotient.eq.1 ((CharactersWithLocalConditions.frob_pow hφ a x).trans (map_pow _ _ _).symm)
  refine ⟨Nat.card (𝓞 k ⧸ P.under (𝓞 k)) ^ a, ?_⟩
  rw [mul_smul, mul_smul, hux, ← sub_add_sub_cancel _ (φ ^ a • x)]
  exact add_mem h1 h2

theorem comm_act {k : Fld} (hk : FiniteDimensional ℚ k) {P : Ideal Zb} (hP : P.IsMaximal) {g h : G}
    (hg : g ∈ loc k P) (hh : h ∈ loc k P) (y : Zb) : (g * h) • y - (h * g) • y ∈ P := by
  obtain ⟨m, hm⟩ := act_pow hk hP hg y
  obtain ⟨n, hn⟩ := act_pow hk hP hh y
  have a1 : g • (h • y) - (y ^ m) ^ n ∈ P := by
    have e1 := dec_mem hg.1 hn
    rw [smul_sub, smul_pow'] at e1
    simpa using add_mem e1 (pow_sub_mem n hm)
  have a2 : h • (g • y) - (y ^ n) ^ m ∈ P := by
    have e1 := dec_mem hh.1 hm
    rw [smul_sub, smul_pow'] at e1
    simpa using add_mem e1 (pow_sub_mem m hn)
  have := P.sub_mem a1 a2
  rw [mul_smul, mul_smul]
  rwa [← pow_mul, ← pow_mul, mul_comm n m, sub_sub_sub_cancel_right] at this

theorem commutator_mem_inertia {k : Fld} (hk : FiniteDimensional ℚ k) {P : Ideal Zb} (hP : P.IsMaximal) {g h : G}
    (hg : g ∈ loc k P) (hh : h ∈ loc k P) : g * h * g⁻¹ * h⁻¹ ∈ Ine P ⊓ Gal k := by
  refine ⟨mem_Ine.2 fun x => ?_, (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).mul_mem hg.2 hh.2) ((Gal k).inv_mem hg.2)) ((Gal k).inv_mem hh.2)⟩
  have := comm_act hk hP hg hh ((g⁻¹ * h⁻¹) • x)
  rw [← mul_smul, ← mul_smul, show h * g * (g⁻¹ * h⁻¹) = 1 by group, one_smul,
    show g * h * (g⁻¹ * h⁻¹) = g * h * g⁻¹ * h⁻¹ by group] at this
  exact this

theorem comm_rep {k : Fld} (hk : FiniteDimensional ℚ k) {P : Ideal Zb} (hP : P.IsMaximal) {A : Type} [CommRing A]
    {r : Rep 2 A} (ho : IsHom (Gal k) r) (hu : Unram k P r) {g h : G} (hg : g ∈ loc k P) (hh : h ∈ loc k P) :
    r g * r h = r h * r g := by
  have hc := commutator_mem_inertia hk hP hg hh
  have := ho _ hc.2 _ (mul_mem hh.2 hg.2)
  rw [hu _ hc, one_mul, show g * h * g⁻¹ * h⁻¹ * (h * g) = g * h by group] at this
  rw [← ho _ hg.2 _ hh.2, this, ho _ hh.2 _ hg.2]

theorem GLf_of_GLf_nilP {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)} {q : ℕ} {Q : Fin q → Ideal Zb} (N : ℕ)
    {A : CompleteNoetherianLocalAlgebra E} {σ : Rep 2 A.R} (fd : FiniteDimensional ℚ F) (hQ : ∀ i, (Q i).IsMaximal ∧ GreenbergWilesCohomology.Out F T (Q i))
    (h : IsTaylorWilesLift F T ρb emptyPrimeFamily 0 A σ) : IsTaylorWilesLift F T ρb Q N A σ :=
  have u : ∀ i, Unram F (Q i) σ := fun i => h.unr _ (hQ i).1 (hQ i).2 (fun j => j.elim0)
  ⟨h.lift, h.det, fun P hP hO _ => h.unr P hP hO (fun j => j.elim0),
    fun i _ hg _ hg' => comm_rep fd (hQ i).1 h.lift.hom (u i) hg hg',
    fun i g hg => by rw [u i g hg, one_pow]⟩

theorem frobenius_mul_inv_mem_inertia₃ {F : Fld} {P : Ideal Zb} {φ φ' : G} (hφ : IsFrob F P φ) (hφ' : IsFrob F P φ') :
    φ' * φ⁻¹ ∈ Ine P ⊓ Gal F :=
  ⟨mem_Ine.2 fun x => by
    have := P.sub_mem (hφ'.2 (φ⁻¹ • x)) (hφ.2 (φ⁻¹ • x))
    rwa [sub_sub_sub_cancel_right, smul_inv_smul, ← mul_smul] at this, (Gal F).mul_mem hφ'.1 ((Gal F).inv_mem hφ.1)⟩

theorem r_inv {A : Type} [CommRing A] {H : Subgroup G} {r : Rep 2 A} (ho : IsHom H r) {g : G} (hg : g ∈ H) :
    r g⁻¹ = (r g)⁻¹ := by
  have h1 : r 1 = 1 := by simpa using ho 1 H.one_mem 1 H.one_mem
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← ho _ (inv_mem hg) _ hg, inv_mul_cancel, h1]

theorem r_frob {F : Fld} {P : Ideal Zb} {φ φ' : G} {A : Type} [CommRing A] {r : Rep 2 A} (ho : IsHom (Gal F) r)
    (hu : Unram F P r) (hφ : IsFrob F P φ) (hφ' : IsFrob F P φ') : r φ' = r φ := by
  have h1 := frobenius_mul_inv_mem_inertia₃ hφ hφ'
  have := ho _ h1.2 _ hφ.1
  rwa [inv_mul_cancel_right, hu _ h1, one_mul] at this

theorem tr_frob {F : Fld} [NumberField F] {A : Type} [CommRing A] {r : Rep 2 A} (ho : IsHom (Gal F) r) {w : TameTaylorWilesSystems.Pl F}
    {P P' : Ideal Zb} {φ φ' : G} (o : TameTaylorWilesSystems.Ov w P) (o' : TameTaylorWilesSystems.Ov w P') (hφ : IsFrob F P φ) (hφ' : IsFrob F P' φ')
    (hu : Unram F P' r) : (r φ⁻¹).val.trace = (r φ'⁻¹).val.trace := by
  obtain ⟨s, hs, rfl⟩ := TameTaylorWilesSystems.TaylorWilesLevels.same_of_over o o'
  have f := WeilDeligneTheory.IsFrob.conj hφ hs
  have e := r_frob ho hu f hφ'
  rw [r_inv ho hφ'.1, e, ho _ (mul_mem hs hφ.1) _ (inv_mem hs), ho _ hs _ hφ.1, r_inv ho hs, r_inv ho hφ.1]
  rw [show (r s * r φ * (r s)⁻¹)⁻¹ = r s * (r φ)⁻¹ * (r s)⁻¹ by group]
  exact (Matrix.trace_units_conj _ _).symm

theorem tr_e {A : Type} [CommRing A] {e M : Matrix (Fin 2) (Fin 2) A} {a b : A} (he : e * e = e) (ht : e.trace = 1)
    (h : M = a • e + b • (1 - e)) : (e * M).trace = a := by
  have : e * M = a • e := by
    rw [h, mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_sub, he, mul_one, sub_self, smul_zero, add_zero]
  rw [this, Matrix.trace_smul, ht, smul_eq_mul, mul_one]

theorem pow_e {A : Type} [CommRing A] {e : Matrix (Fin 2) (Fin 2) A} (a b : A) (he : e * e = e) (k : ℕ) :
    (a • e + b • (1 - e)) ^ k = a ^ k • e + b ^ k • (1 - e) := by
  have e1 : e * (1 - e) = 0 := by rw [mul_sub, he, mul_one, sub_self]
  have e2 : (1 - e) * e = 0 := by rw [sub_mul, he, one_mul, sub_self]
  have e3 : (1 - e) * (1 - e) = 1 - e := by rw [sub_mul, e1, one_mul, sub_zero]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, he, e1, e2, e3, smul_zero, add_zero, zero_add,
      smul_smul, pow_succ]
    rw [mul_comm a, mul_comm b]

theorem tr_mem {A : Type} [CommRing A] {I : Ideal A} (e : Matrix (Fin 2) (Fin 2) A) {M : Matrix (Fin 2) (Fin 2) A}
    (h : ∀ i j, M i j ∈ I) : (e * M).trace ∈ I :=
  Ideal.sum_mem _ fun i _ => by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h j i)

end DecompositionInertiaCharacters
end DerivedPatching
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField Module PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching
namespace DecompositionInertiaCharacters
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem frobenius_taylorWiles_characters_congr_residual {k : Fld} {P : Ideal Zb} {φ φ' : G} {α β : OE E} {A : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 A.R} {d₁ d₂ : G → A.R}
    (h : LocalGlobalTorsion.TaylorWilesSplitCondition k P φ α β A ρ d₁ d₂)
    (hφ : ∀ i j, rr A ((ρ φ').val i j) = rr A ((ρ φ).val i j)) : LocalGlobalTorsion.TaylorWilesSplitCondition k P φ' α β A ρ d₁ d₂ := by
  obtain ⟨e, a, b, c, d, f⟩ := h
  refine ⟨e, a, b, c, d, fun i j => ?_⟩
  have := f i j
  rw [← ker_residueMap, RingHom.mem_ker, Matrix.sub_apply, map_sub] at this ⊢
  rwa [hφ]

theorem gen_pow {F : Fld} {P : Ideal Zb} {τ : G} (hL : TameTaylorWilesSystems.GeneratesProLInertia l F P τ) {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} {Q₂ : Type}
    [Group Q₂] {ν : G → Q₂} (hr : IsHom (Ine P ⊓ Gal F) r) (hc : Cont (Ine P ⊓ Gal F) (maximalIdeal A.R) r)
    (hν : IsHom (Ine P ⊓ Gal F) ν) (hs : Sm (Ine P ⊓ Gal F) ν) (N : ℕ)
    (hrN : ∀ g ∈ Ine P ⊓ Gal F, r g ^ l ^ N = 1) (hνN : ∀ g ∈ Ine P ⊓ Gal F, ν g ^ l ^ N = 1) (n : ℕ) {g : G}
    (hg : g ∈ Ine P ⊓ Gal F) :
    ∃ k : ℕ, ν g = ν τ ^ k ∧ ∀ i j, ((r g).val - ((r τ) ^ k).val) i j ∈ maximalIdeal A.R ^ n := by
  let 𝔠 := maximalIdeal A.R ^ n
  let f : G → Q₂ × GL (Fin 2) (A.R ⧸ 𝔠) :=
    fun x => (ν x, Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk 𝔠) (r x))
  have fh : IsHom (Ine P ⊓ Gal F) f := fun x hx y hy =>
    Prod.ext (hν x hx y hy) (by simp only [f, hr x hx y hy, map_mul, Prod.snd_mul])
  have fs : Sm (Ine P ⊓ Gal F) f := by
    obtain ⟨N₁, h₁, H₁⟩ := hs
    obtain ⟨U, hU, H₂⟩ := hc n
    obtain ⟨N₂, h₂, hK⟩ := nhds_Gal hU
    refine ⟨N₁ ⊔ N₂, (haveI := h₁; haveI := h₂; inferInstance), fun x hx hx' =>
      Prod.ext (H₁ x hx (mem_Gal_sup.1 hx').1) (Units.ext ?_)⟩
    ext i j
    have h3 := H₂ x (hK (mem_Gal_sup.1 hx').2) hx i j
    change Ideal.Quotient.mk 𝔠 ((r x).val i j) = (1 : Matrix (Fin 2) (Fin 2) (A.R ⧸ 𝔠)) i j
    have e : (1 : Matrix (Fin 2) (Fin 2) (A.R ⧸ 𝔠)) i j =
        Ideal.Quotient.mk 𝔠 ((1 : Matrix (Fin 2) (Fin 2) A.R) i j) := by
      rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [e]; exact Ideal.Quotient.eq.2 h3
  have hp : ∀ x ∈ Ine P ⊓ Gal F, f x ^ l ^ N = 1 := fun x hx =>
    Prod.ext (hνN x hx) (by simp only [f, Prod.pow_snd, ← map_pow, hrN x hx, map_one, Prod.snd_one])
  have hm := hL.2 _ f fh fs (fun x hx => ⟨N, hp x hx⟩) g hg
  have fo : IsOfFinOrder (f τ) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨l ^ N, pow_pos (Fact.out : l.Prime).pos _, hp τ hL.1⟩
  obtain ⟨k, hk⟩ := fo.mem_powers_iff_mem_zpowers.2 hm
  refine ⟨k, (congrArg Prod.fst hk).symm, fun i j => ?_⟩
  have h4 := congrArg (fun u => u.2.val i j) hk
  simp only [f, Prod.pow_snd, ← map_pow] at h4
  exact Ideal.Quotient.eq.1 h4.symm

theorem diagonal_character_eq_on_inertia {F : Fld} {P : Ideal Zb} {τ : G} (hL : TameTaylorWilesSystems.GeneratesProLInertia l F P τ) {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} {Q₂ : Type}
    [Group Q₂] {ν : G → Q₂} (hr : IsHom (Ine P ⊓ Gal F) r) (hc : Cont (Ine P ⊓ Gal F) (maximalIdeal A.R) r)
    (hν : IsHom (Ine P ⊓ Gal F) ν) (hs : Sm (Ine P ⊓ Gal F) ν) (N : ℕ)
    (hrN : ∀ g ∈ Ine P ⊓ Gal F, r g ^ l ^ N = 1) (hνN : ∀ g ∈ Ine P ⊓ Gal F, ν g ^ l ^ N = 1)
    {e : Matrix (Fin 2) (Fin 2) A.R} {d₁ d₂ : G → A.R} (he : e * e = e) (ht : e.trace = 1)
    (hd : ∀ g ∈ Ine P ⊓ Gal F, (r g).val = d₁ g • e + d₂ g • (1 - e)) {Φ : Q₂ →* A.R} (h0 : Φ (ν τ) = d₁ τ)
    {g : G} (hg : g ∈ Ine P ⊓ Gal F) : Φ (ν g) = d₁ g := by
  have key : ∀ n, d₁ g - Φ (ν g) ∈ maximalIdeal A.R ^ n := fun n => by
    obtain ⟨k, h1, h2⟩ := gen_pow hL hr hc hν hs N hrN hνN n hg
    have t1 := tr_e he ht (hd g hg)
    have t2 : (e * ((r τ) ^ k).val).trace = d₁ τ ^ k :=
      tr_e he ht (b := d₂ τ ^ k) (by rw [Units.val_pow_eq_pow_val, hd τ hL.1, pow_e _ _ he])
    rw [h1, map_pow, h0, ← t1, ← t2, ← Matrix.trace_sub, ← mul_sub]
    exact tr_mem e h2
  have hb := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A.R) (Ideal.IsPrime.ne_top inferInstance)
  have : d₁ g - Φ (ν g) ∈ (⊥ : Ideal A.R) := hb ▸ (Ideal.mem_iInf.2 key)
  exact (sub_eq_zero.1 (by simpa using this)).symm

theorem rc_small {F : Fld} [NumberField F] {w : TameTaylorWilesSystems.Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) :
    ∃ Nf : Fld, FiniteDimensional ℚ Nf ∧ ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal Nf → Valued.v (TameTaylorWilesSystems.rc w P g - 1) < 1 := by
  obtain ⟨Nf, hNf, H⟩ := WeilDeligneTheory.F.rec_small ClassFieldsTheory.classFieldTheory_of_reciprocity (x := TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt hO) (V := WeilDeligneTheory.F.PrincipalUnits₅ w (-1)) (WeilDeligneTheory.F.isOpen_principalUnits₃ w (-1))
  refine ⟨Nf, hNf, fun g hg hgN => ?_⟩
  have hW : g ∈ (TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt hO).W := (WeilDeligneTheory.weil.le (TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt hO)).1 hg
  have h1 := (H ⟨g, hW⟩ hg hgN).2
  rw [TameTaylorWilesSystems.ParahoricReciprocityLemmas.rc_mem hO hW]
  refine lt_of_le_of_lt h1 ?_
  rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)

theorem nu_ex {F : Fld} [NumberField F] {w : TameTaylorWilesSystems.Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) {B : Type} [CommRing B]
    {c₀ : TameTaylorWilesSystems.Fv w → B} (ht : TameTaylorWilesSystems.IsTameChar w c₀) (hu : ∀ y, IsUnit (c₀ y)) (N : ℕ) (hp : ∀ y, c₀ y ^ l ^ N = 1) :
    ∃ ν : G → Bˣ, (∀ g, (ν g : B) = c₀ (TameTaylorWilesSystems.rc w P g)) ∧ IsHom (Ine P ⊓ Gal F) ν ∧ Sm (Ine P ⊓ Gal F) ν ∧
      ∀ g ∈ Ine P ⊓ Gal F, ν g ^ l ^ N = 1 := by
  have hRc := TameTaylorWilesSystems.T.rc F w P hO
  have hv : ∀ g ∈ Ine P ⊓ Gal F, Valued.v (TameTaylorWilesSystems.rc w P g) = 1 := hRc.1
  have hne : ∀ g ∈ Ine P ⊓ Gal F, TameTaylorWilesSystems.rc w P g ≠ 0 := fun g hg e0 => by
    have := hv g hg
    rw [e0, map_zero] at this
    exact zero_ne_one this
  refine ⟨fun g => (hu _).unit, fun g => rfl, fun x hx y hy => Units.ext ?_, ?_, fun g _ => Units.ext ?_⟩
  · change c₀ _ = c₀ _ * c₀ _
    rw [(hRc.2.2.1 x y (hne x hx) (hne y hy)).1, ht.2.1 _ _ (hv x hx) (hv y hy)]
  · obtain ⟨Nf, hNf, H⟩ := rc_small hO
    exact ⟨Nf, hNf, fun g hg hgN => Units.ext (ht.2.2 _ (H g hg hgN))⟩
  · simpa using hp _

end DecompositionInertiaCharacters
end DerivedPatching
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField Module PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching
namespace DecompositionInertiaCharacters
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem GLf_nilP_push_of_unram {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)} {q N : ℕ} {Q : Fin q → Ideal Zb} {R A : CompleteNoetherianLocalAlgebra E}
    {r : Rep 2 R.R} (f : R.R →ₐ[OE E] A.R) (h : IsTaylorWilesLift F T ρb Q N R r)
    (hu : ∀ i, Unram F (Q i) (push (f : R.R →+* A.R) r)) : IsTaylorWilesLift F T ρb emptyPrimeFamily 0 A (push (f : R.R →+* A.R) r) := by
  have hl := lift_push h.lift f (𝔠 := maximalIdeal A.R) fun _ => map_max f
  refine ⟨hl, fun g hg => ?_, fun P hP hO _ g hg => ?_, fun i => i.elim0, fun i => i.elim0⟩
  · have := congrArg f (h.det g hg)
    rw [map_mul, map_one, AlgHom.commutes] at this
    rw [← this]; congr 1
    exact ((f : R.R →+* A.R).map_det _).symm
  · by_cases hs : ∃ i, Same F (Q i) P
    · obtain ⟨i, s, hs, rfl⟩ := hs
      have m : s⁻¹ * g * s ∈ Ine (Q i) ⊓ Gal F :=
        ⟨mem_Ine_smul.1 hg.1, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hs) hg.2) hs⟩
      have h1 := hu i _ m
      have ho := hl.hom
      rw [ho _ ((Gal F).mul_mem ((Gal F).inv_mem hs) hg.2) _ hs, ho _ ((Gal F).inv_mem hs) _ hg.2, r_inv ho hs] at h1
      have h2 : push (f : R.R →+* A.R) r g = push (f : R.R →+* A.R) r s * 1 * (push (f : R.R →+* A.R) r s)⁻¹ := by
        rw [← h1]; group
      rw [h2]; group
    · push Not at hs
      simp only [push]
      rw [h.unr P hP hO hs g hg, map_one]

theorem map_dec {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (e : Matrix (Fin 2) (Fin 2) A) (a b : A) :
    (a • e + b • (1 - e)).map f = f a • e.map f + f b • (1 - e.map f) := by
  have h1 : (1 - e).map f = 1 - e.map f := by
    change f.mapMatrix (1 - e) = 1 - f.mapMatrix e
    rw [map_sub, map_one]
  rw [Matrix.map_add _ (map_add f), Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_smul' _ _ _ (map_mul f), h1]

theorem d_one {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {e M : Matrix (Fin 2) (Fin 2) A} {a b : A}
    (he : e * e = e) (ht : e.trace = 1) (h : M = a • e + b • (1 - e)) (h1 : M.map f = 1) : f a = 1 := by
  have e1 : (e.map f) * (e.map f) = e.map f := by rw [← Matrix.map_mul, he]
  have e2 : (e.map f).trace = 1 := by
    have := AddMonoidHom.map_trace (f : A →+ B) e
    rw [ht] at this
    simpa using this.symm
  have := tr_e e1 e2 (M := 1) (a := f a) (b := f b) (by rw [← map_dec, ← h, h1])
  rwa [mul_one, e2, eq_comm] at this

def TaylorWilesDiagonalClauses {F : Fld} (P : Ideal Zb) (φ : G) (α β : OE E) (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) : Prop :=
  ((∀ g ∈ loc F P, ∀ h ∈ loc F P, r g * r h = r h * r g) ↔ ∃ d₁ d₂, LocalGlobalTorsion.TaylorWilesSplitCondition F P φ⁻¹ α β A r d₁ d₂) ∧
  ∀ d₁ d₂, LocalGlobalTorsion.TaylorWilesSplitCondition F P φ⁻¹ α β A r d₁ d₂ →
    (∀ g ∈ Ine P ⊓ Gal F, ∀ n : ℕ, r g ^ n = 1 ↔ d₁ g ^ n = 1 ∧ d₂ g ^ n = 1) ∧
    (∀ g ∈ Ine P ⊓ Gal F, (r g).val.det = d₁ g * d₂ g) ∧
    (∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l F P τ → r τ = 1 → Unram F P r)

section
variable {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)} {q N : ℕ} {Q : TaylorWilesData F E q}

theorem taylorWilesDiagonalClauses_at_frobenius (hDi : G.DiamondCharactersExist) (hR : Rsi F T E ρb) (hQ : Q.In T ρb N) (i : Fin q) {A : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 A.R}
    (hl : IsLift E (Gal F) ρb (maximalIdeal A.R) ρ) {φ : G} (hφ : IsFrob F (Q.P i) φ) :
    TaylorWilesDiagonalClauses (F := F) (Q.P i) φ (Q.α i) (Q.β i) A ρ := by
  have hm := (hQ.1.ov i).1
  have hO := (hQ.2 i).1
  have H := hDi l E F (Q.P i) φ ρb (Q.α i) (Q.β i) A ρ hR.cm.fd hR.fd hm (hR.ell _ hm hO) hφ (hQ.1.reg i)
    (hR.unr _ hm hO) ⟨fun g hg h hh => hl.hom g hg.2 h hh.2,
      fun n => let ⟨U, hU, H⟩ := hl.cont n; ⟨U, hU, fun g hgU hg => H g hgU hg.2⟩, fun g hg => hl.red g hg.2⟩
  exact ⟨H.1, fun d₁ d₂ h => let X := H.2 d₁ d₂ h; ⟨X.1, X.2.1, X.2.2.1⟩⟩

theorem ker_eq (hDi : G.DiamondCharactersExist) (hR : Rsi F T E ρb) (hQ : Q.In T ρb N) {RN R₀ : CompleteNoetherianLocalAlgebra E} {r : Rep 2 RN.R} {r₀ : Rep 2 R₀.R}
    (hun : UnG F T ρb Q.P N RN r) (hR₀ : UnG F T ρb emptyPrimeFamily 0 R₀ r₀) (a : RN.R →ₐ[OE E] R₀.R)
    {β : GL (Fin 2) R₀.R} (hβ : One R₀ β) (har : ∀ g ∈ Gal F, push (a : RN.R →+* R₀.R) r g = cj β r₀ g)
    (φ τ : Fin q → G) (d₁ d₂ : Fin q → G → RN.R) (hφ : ∀ i, IsFrob F (Q.P i) (φ i))
    (hL : ∀ i, TameTaylorWilesSystems.GeneratesProLInertia l F (Q.P i) (τ i))
    (hT : ∀ i, LocalGlobalTorsion.TaylorWilesSplitCondition F (Q.P i) (φ i)⁻¹ (Q.α i) (Q.β i) RN r (d₁ i) (d₂ i)) :
    RingHom.ker a = Ideal.span (Set.range fun i => d₁ i (τ i) - 1) := by
  have hmax := fun i => (hQ.1.ov i).1
  have hO := fun i => (hQ.2 i).1
  have ha : ∀ i, a (d₁ i (τ i)) = 1 := fun i => by
    obtain ⟨e, e1, e2, -, e4, -⟩ := hT i
    have u : Unram F (Q.P i) r₀ := hR₀.1.unr _ (hmax i) (hO i) fun j => j.elim0
    have h1 := har _ (hL i).1.2
    rw [show cj β r₀ (τ i) = 1 by simp [cj, u _ (hL i).1]] at h1
    exact d_one (a : RN.R →+* R₀.R) e1 e2 (e4 _ (hL i).1) (congrArg Units.val h1)
  have hu : ∀ i, d₁ i (τ i) - 1 ∈ maximalIdeal RN.R := fun i => by
    rw [← ker_residueMap, RingHom.mem_ker, ← residueMap_algHom₂ a, map_sub, ha, map_one, sub_self, map_zero]
  have hle : Ideal.span (Set.range fun i => d₁ i (τ i) - 1) ≤ maximalIdeal RN.R :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hu i)
  refine le_antisymm ?_ (Ideal.span_le.2 ?_)
  swap
  · rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker, ha]
  let A := quotientCompleteLocal RN _ hle
  let π : RN.R →ₐ[OE E] A.R := Ideal.Quotient.mkₐ (OE E) _
  have hunr : ∀ i, Unram F (Q.P i) (push (π : RN.R →+* A.R) r) := fun i => by
    have hlA := lift_push hun.1.lift π (𝔠 := maximalIdeal A.R) fun _ => map_max π
    have D := taylorWilesDiagonalClauses_at_frobenius hDi hR hQ i hlA (hφ i)
    have D₀ := taylorWilesDiagonalClauses_at_frobenius hDi hR hQ i hun.1.lift (hφ i)
    have com : ∀ g ∈ loc F (Q.P i), ∀ h ∈ loc F (Q.P i), push (π : RN.R →+* A.R) r g * push (π : RN.R →+* A.R) r h =
        push (π : RN.R →+* A.R) r h * push (π : RN.R →+* A.R) r g := fun g hg h hh => by
      simp only [push, ← map_mul, hun.1.com i g hg h hh]
    obtain ⟨x₁, x₂, hx⟩ := D.1.1 com
    refine (D.2 x₁ x₂ hx).2.2 (τ i) (hL i) ?_
    obtain ⟨e, e1, e2, -, e4, -⟩ := id (hT i)
    have hτ := (hL i).1
    have hd := (D₀.2 _ _ (hT i)).2.1 _ hτ
    have hdet := hun.1.det _ hτ.2
    rw [show integralCyclotomicChar E (τ i) = 1 from Subtype.ext (LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia (hmax i) (hR.ell _ (hmax i) (hO i)) hτ.1), map_one,
      one_mul, hd] at hdet
    have p1 : π (d₁ i (τ i)) = 1 := by
      have := (Ideal.Quotient.eq (I := Ideal.span (Set.range fun i => d₁ i (τ i) - 1))).2
        (Ideal.subset_span ⟨i, rfl⟩ : d₁ i (τ i) - 1 ∈ Ideal.span (Set.range fun i => d₁ i (τ i) - 1))
      exact this.trans (map_one (Ideal.Quotient.mk _))
    have p2 : π (d₂ i (τ i)) = 1 := by
      have := congrArg π hdet
      rwa [map_mul, p1, one_mul, map_one] at this
    refine Units.ext ?_
    change (r (τ i)).val.map (π : RN.R →+* A.R) = 1
    rw [e4 _ hτ, map_dec]
    change π (d₁ i (τ i)) • _ + π (d₂ i (τ i)) • _ = 1
    rw [p1, p2]
    simp
  have g0 := GLf_nilP_push_of_unram π hun.1 hunr
  obtain ⟨b, ⟨β', hβ', hb⟩, -⟩ := hR₀.2 A _ g0
  have h2 := hun.2 A _ (GLf_of_GLf_nilP N hR.cm.fd (fun i => ⟨hmax i, hO i⟩) g0)
  have e : π = b.comp a := h2.unique ⟨1, one_one, fun g _ => by rw [th1.conjRep_one₃]⟩
    ⟨Matrix.GeneralLinearGroup.map (b : R₀.R →+* A.R) β * β', PolarisedDeformation.th1.CongruentToOne.mul (PolarisedDeformation.th1.CongruentToOne.map hβ b) hβ', fun g hg => by
      have h3 : push ((b.comp a : RN.R →ₐ[OE E] A.R) : RN.R →+* A.R) r g =
          Matrix.GeneralLinearGroup.map (b : R₀.R →+* A.R) (push (a : RN.R →+* R₀.R) r g) := by
        ext i j; rfl
      rw [h3, har g hg]
      change push (b : R₀.R →+* A.R) (cj β r₀) g = _
      rw [push_conjRep, conjRep_congr _ (hb g hg), th1.conjRep_conjRep₃]⟩
  intro x hx
  have h5 : π x = 0 := by rw [e]; simp [RingHom.mem_ker.1 hx]
  exact Ideal.Quotient.eq_zero_iff_mem.1 h5
end

end DecompositionInertiaCharacters
end DerivedPatching
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField Module PolarisedDeformation PolarisedDeformation.th1 MvPolynomial

noncomputable section
namespace DerivedPatching
namespace DecompositionInertiaCharacters
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem finrank_span_framed_cocycles_le (hW : G.GWc) (hA : G.AdEx) {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)} {g q N : ℕ}
    {Q : TaylorWilesData F E q} (D : AdjointTraceZero₂ E F ρb) {e : Ideal Zb → sl2 D.k} (hR : Rsi F T E ρb) (hQ : Q.In T ρb N)
    (hP : D.Prj Q.P e)
    (hZ : finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T (Finset.univ.image Q.P) fun P => D.B (e P))) ≤ 3)
    (hq : q ≤ g + 3 * finrank ℚ (kp F)) :
    Module.Finite D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.a T (Finset.univ.image Q.P) e)) ∧
      finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.a T (Finset.univ.image Q.P) e)) ≤ g + 3 := by
  obtain ⟨S, d3, H2⟩ := (hA l E F T ρb hR).2 D
  obtain ⟨rep, card, H3⟩ := H2 q N Q hQ
  have mem : ∀ {P}, P ∈ Finset.univ.image Q.P → ∃ i, Q.P i = P := fun h => by simpa using h
  obtain ⟨f1, -, f3⟩ := hW l (kp F) F D.k _ _ D.a D.a' D.B T (Finset.univ.image Q.P) e S rep
    (fun P h => by obtain ⟨i, rfl⟩ := mem h; exact hQ.2 i)
    (fun P h => by obtain ⟨i, rfl⟩ := mem h; exact (H3 i).1)
    (fun P h => by obtain ⟨i, rfl⟩ := mem h; exact (hP i).1)
    (fun P h => by obtain ⟨i, rfl⟩ := mem h; exact (H3 i).2.2)
  rw [d3, card] at f3
  exact ⟨f1, by omega⟩

theorem p_ex {ι : Type} {Rv : ι → CompleteNoetherianLocalAlgebra E} {g : ℕ} {R A : CompleteNoetherianLocalAlgebra E} {f : ∀ v, (Rv v).R →ₐ[OE E] R.R} {x : Fin g → R.R}
    (hC : IsCop Rv g R f x) (fN : ∀ v, (Rv v).R →ₐ[OE E] A.R) (x' : Fin g → A.R) (h1 : ∀ i, x' i ∈ maximalIdeal A.R)
    (h2 : maximalIdeal A.R = loI fN (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x') ⊔ lam _) :
    ∃ p : R.R →ₐ[OE E] A.R, Function.Surjective p ∧ ∀ v, p.comp (f v) = fN v := by
  obtain ⟨p, ⟨a1, a2⟩, -⟩ := hC.up A fN x' h1
  refine ⟨p, PolarisedDeformation.ca1.surj_hom p ?_, a1⟩
  rw [h2]
  refine sup_le (sup_le (iSup_le fun v => Ideal.map_le_iff_le_comap.2 fun y hy => ?_) (Ideal.span_le.2 ?_))
    (Ideal.span_le.2 ?_)
  · rw [Ideal.mem_comap, ← a1]
    exact Ideal.mem_map_of_mem p (map_max (f v) hy)
  · rintro _ ⟨i, rfl⟩
    rw [← a2 i]
    exact Ideal.mem_map_of_mem p (hC.mem i)
  · rintro _ ⟨o, ho, rfl⟩
    have := Ideal.mem_map_of_mem p (R.lam o ho)
    rwa [AlgHom.commutes] at this

theorem Dn_mono {R : CompleteNoetherianLocalAlgebra E} {s t : Set R.R} (h : IsTopologicallyGeneratedBy R s) (hs : s ⊆ t) : IsTopologicallyGeneratedBy R t := fun x n =>
  let ⟨b, hb, e⟩ := h x n
  ⟨b, Algebra.adjoin_mono hs hb, e⟩

theorem exists_prime_mem_place {F : Fld} [NumberField F] (w : TameTaylorWilesSystems.Pl F) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ w.asIdeal := by
  have key : ∀ n : ℕ, n ≠ 0 → (n : 𝓞 F) ∈ w.asIdeal → ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ w.asIdeal := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h0 hn
      have h1 : n ≠ 1 := fun e => w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [e] using hn))
      obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd h1
      rw [Nat.cast_mul] at hn
      rcases w.isPrime.mem_or_mem hn with h | h
      · exact ⟨p, hp, h⟩
      · exact ih m (by
          have : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)
          nlinarith [hp.two_le]) (right_ne_zero_of_mul h0) h
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  exact key _ h0 (Ideal.absNorm_mem _)

section
variable {F : Fld} [NumberField F] {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)} {q N : ℕ} {Q : TaylorWilesData F E q}

theorem dn_ex (hD : G.Dens) (hR : Rsi F T E ρb) {I : Set (TameTaylorWilesSystems.Pl F)} {RN : CompleteNoetherianLocalAlgebra E} {r : Rep 2 RN.R}
    (hl : IsLift E (Gal F) ρb (maximalIdeal RN.R) r) (hn : IsTopologicallyGeneratedBy RN {t | ∃ g ∈ Gal F, t = (r g).val.trace})
    (hB : ∃ B : Finset ℕ, ∀ w P, TameTaylorWilesSystems.Ov w P → Off B P → Spl F P → w ∈ I) (Y : Q.off I → RN.R)
    (hY : ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → Y w = (r φ⁻¹).val.trace) : IsTopologicallyGeneratedBy RN (Set.range Y) := by
  obtain ⟨B, hB⟩ := hB
  choose pp hp hpw using fun w : TameTaylorWilesSystems.Pl F => exists_prime_mem_place w
  let B' := B ∪ Finset.univ.image (fun i => pp (Q.w i)) ∪ Finset.univ.image (fun i => pp (Q.w' i))
  have far : ∀ w P, TameTaylorWilesSystems.Ov w P → pp w ∈ B' → ¬ Off B' P := fun w P o h h' => by
    refine h' _ h (hp w) ?_
    have := hpw w
    rw [← o.2, Ideal.under, Ideal.mem_comap, map_natCast] at this
    exact this
  refine Dn_mono (hD l E F B' ρb RN r hR.cm hl hn) ?_
  rintro t ⟨P, φ, hm, ho, hs, hf, rfl⟩
  have o : TameTaylorWilesSystems.Ov (PolarisedDeformation.pt F P hm).v P := TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hm
  have wI := hB _ P o (fun p hp' => ho p (by simp [B', hp'])) hs
  refine ⟨⟨_, wI, fun i => ⟨fun e => ?_, fun e => ?_⟩⟩, hY _ P φ o hf⟩
  · exact far _ P o (by rw [e]; simp [B']) ho
  · exact far _ P o (by rw [e]; simp [B']) ho

theorem chi_eq (hQ : Q.In T ρb N) {RN : CompleteNoetherianLocalAlgebra E} {r : Rep 2 RN.R} (hun : IsTaylorWilesLift F T ρb Q.P N RN r) (i : Fin q)
    {c₀ : TameTaylorWilesSystems.Fv (Q.w i) → DiamondGroupRing E q N} (ht : TameTaylorWilesSystems.IsTameChar (Q.w i) c₀)
    (hc : ∀ y, ∃ n : ZMod (l ^ N), c₀ y = AddMonoidAlgebra.single (Pi.single i n) 1) {τ φ : G}
    (hL : TameTaylorWilesSystems.GeneratesProLInertia l F (Q.P i) τ) (hτ : c₀ (TameTaylorWilesSystems.rc (Q.w i) (Q.P i) τ) = gn E q N i) (ω : DiamondGroupRing E q N →ₐ[OE E] RN.R)
    {d₁ d₂ : G → RN.R} (h0 : ω (gn E q N i) = d₁ τ)
    (hT : LocalGlobalTorsion.TaylorWilesSplitCondition F (Q.P i) φ (Q.α i) (Q.β i) RN r d₁ d₂) {g : G} (hg : g ∈ Ine (Q.P i) ⊓ Gal F) :
    ω (c₀ (TameTaylorWilesSystems.rc (Q.w i) (Q.P i) g)) = d₁ g := by
  have hn : l ^ N ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have hp : ∀ y, c₀ y ^ l ^ N = 1 := fun y => by
    obtain ⟨n, e⟩ := hc y
    rw [e, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.one_def]
    congr 1
    ext j
    simp [Pi.single_apply]
  obtain ⟨ν, n1, n2, n3, n4⟩ := nu_ex (hQ.1.ov i) ht (fun y => IsUnit.of_pow_eq_one (hp y) hn) N hp
  obtain ⟨e, e1, e2, -, e4, -⟩ := hT
  let Φ : (DiamondGroupRing E q N)ˣ →* RN.R := (ω : DiamondGroupRing E q N →* RN.R).comp (Units.coeHom _)
  have key := diagonal_character_eq_on_inertia hL (fun x hx y hy => hun.lift.hom x hx.2 y hy.2)
    (fun n => let ⟨U, hU, H⟩ := hun.lift.cont n; ⟨U, hU, fun g hgU hg => H g hgU hg.2⟩) n2 n3 N (hun.ord i) n4
    e1 e2 e4 (Φ := Φ) (by
      change ω (ν τ : DiamondGroupRing E q N) = _
      rw [n1, hτ, h0]) hg
  have e5 : Φ (ν g) = ω (ν g : DiamondGroupRing E q N) := rfl
  rwa [e5, n1] at key

theorem rr_frobenius_inv_entry_eq (hR : Rsi F T E ρb) {A : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 A.R} (hl : IsLift E (Gal F) ρb (maximalIdeal A.R) ρ)
    {P : Ideal Zb} (hm : P.IsMaximal) (hO : GreenbergWilesCohomology.Out F T P) {φ φ' : G} (hφ : IsFrob F P φ) (hφ' : IsFrob F P φ')
    (a b : Fin 2) : rr A ((ρ φ'⁻¹).val a b) = rr A ((ρ φ⁻¹).val a b) := by
  have ho := hR.ovr.1
  have h1 := (red_iff A _ _).1 (hl.red _ ((Gal F).inv_mem hφ'.1))
  have h2 := (red_iff A _ _).1 (hl.red _ ((Gal F).inv_mem hφ.1))
  have h3 : ρb φ'⁻¹ = ρb φ⁻¹ := by
    rw [r_inv ho hφ'.1, r_inv ho hφ.1, r_frob ho (hR.unr P hm hO) hφ hφ']
  exact congrArg (fun u => u.val a b) (h1.trans (h3.trans h2.symm))
end

end DecompositionInertiaCharacters
end DerivedPatching
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField Module PolarisedDeformation PolarisedDeformation.th1 MvPolynomial

noncomputable section
namespace DerivedPatching
open DecompositionInertiaCharacters

theorem A.galois_side_patching_data (hU : G.Univ) (hD : G.Dens) (hF : G.FrmEx) (hDi : G.DiamondCharactersExist) (hA : G.AdEx) (hW : G.GWc) (hG : G.Gen) :
    A.GaloisLevelExists := by
  intro l _ E F _ T ρb I q N g Q c Rv ρv R f x R₀ r₀ D e hR hQ hPrj hZD hq hI hB hDg hc hLocs hCop hR₀
  have hmax := fun i => (hQ.1.ov i).1
  have hO := fun i => (hQ.2 i).1
  have hQ' : ∀ i, (Q.P i).IsMaximal ∧ GreenbergWilesCohomology.Out F T (Q.P i) := fun i => ⟨hmax i, hO i⟩
  obtain ⟨⟨RN, r, un⟩, hdn⟩ := hU l E F T ρb q N Q.P hR hQ' fun i _ hg _ hh =>
    comm_rep hR.cm.fd (hmax i) hR.ovr.1 (hR.unr _ (hmax i) (hO i)) hg hh
  have ε : T × Fin 2 × Fin 2 ≃ Fin (4 * T.card) := Fintype.equivFinOfCardEq (by simp; ring)
  obtain ⟨fN, hfN⟩ := (hF l E F hR.cm.fd hR.fd).2 T ρb Rv ρv RN r _ ε hR.reps.1 hLocs un.1.lift
  obtain ⟨z1, z2⟩ := finrank_span_framed_cocycles_le hW hA D hR hQ hPrj hZD hq
  obtain ⟨x', hx1, hx2⟩ := hG l E F T ρb D q N g _ Q e Rv ρv RN r ε fN hR hQ hPrj hLocs un hfN z1 z2
  obtain ⟨p, ps, pc⟩ := p_ex hCop fN x' hx1 hx2
  choose τ hL hτc using fun i => (hDg i).2
  choose φ hφ using fun i => @CharactersWithLocalConditions.exists_frob F _ (Q.P i) (hmax i)
  have Dd := fun i => taylorWilesDiagonalClauses_at_frobenius hDi hR hQ i un.1.lift (hφ i)
  choose d₁ d₂ hT using fun i => (Dd i).1.1 (un.1.com i)
  have dpow : ∀ i, d₁ i (τ i) ^ l ^ N = 1 := fun i =>
    ((((Dd i).2 _ _ (hT i)).1 _ (hL i).1 _).1 (un.1.ord i _ (hL i).1)).1
  obtain ⟨ω, hω⟩ := gr_lift (E := E) (q := q) (N := N) (fun i => d₁ i (τ i)) dpow
  let Y : Q.off I → RN.R := fun w => if h : ∃ P φ, TameTaylorWilesSystems.Ov w.1 P ∧ IsFrob F P φ then
    (r h.choose_spec.choose⁻¹).val.trace else 0
  have hY : ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → Y w = (r φ⁻¹).val.trace := fun w P φ' o hf => by
    have h : ∃ P φ, TameTaylorWilesSystems.Ov w.1 P ∧ IsFrob F P φ := ⟨P, φ', o, hf⟩
    have hu : Unram F P r := un.1.unr P o.1 (hI w.1 w.2.1 P o) fun i ⟨s, hs, e⟩ => (w.2.2 i).1
      (AdjointTraceZeroCM.liesOver_place_unique o (e ▸ AdjointTraceZeroCM.liesOver_galois_smul (hQ.1.ov i) hs))
    simp only [Y, dif_pos h]
    exact tr_frob un.1.lift.hom h.choose_spec.choose_spec.1 o h.choose_spec.choose_spec.2 hf hu
  let κ : MvPolynomial (Q.off I) (DiamondGroupRing E q N) →ₐ[OE E] RN.R := aevalTower ω Y
  have κC : ∀ s, κ (C s) = ω s := fun s => aevalTower_C _ _ _
  have κX : ∀ w, κ (X w) = Y w := fun w => aevalTower_X _ _ _
  obtain ⟨a, ⟨β, hβ, har⟩, -⟩ := un.2 R₀ r₀ (GLf_of_GLf_nilP N hR.cm.fd hQ' hR₀.1)
  have as : Function.Surjective a := IsTopologicallyGeneratedBy.surj
    ((hU l E F T ρb 0 0 emptyPrimeFamily hR (fun i => i.elim0) (fun i => i.elim0)).2 R₀ r₀ hR₀) a (by
      rintro _ ⟨s, hs, rfl⟩
      have h1 := congrArg (fun u => u.val.trace) (har s hs)
      simp only [cj, Units.val_mul, Matrix.trace_units_conj] at h1
      exact ⟨_, (AddMonoidHom.map_trace a.toRingHom.toAddMonoidHom _).trans h1⟩)
  have dn₁ := dn_ex (Q := Q) hD hR un.1.lift (hdn RN r un) hB Y hY
  refine ⟨{
    RN := RN, r := r, κ := κ, p := p, a := a, un := un, κX := fun w P φ' o hf => ?_
    dia := fun i φ' hf =>
      ⟨d₁ i, d₂ i, frobenius_taylorWiles_characters_congr_residual (hT i) (rr_frobenius_inv_entry_eq hR un.1.lift (hmax i) (hO i) (hφ i) hf), fun s hs => ?_⟩
    dn := Dn_mono dn₁ ?_, ps := ps, as := as, ker := ?_, ar := ⟨β, hβ, har⟩, framed₂ := ⟨ε, ?_⟩ }⟩
  · rw [κX]; exact hY w P φ' o hf
  · rw [κC]
    exact chi_eq hQ un.1 i (hDg i).1 (hc i) (hL i) (hτc i) ω (hω i) (hT i) hs
  · rintro _ ⟨w, rfl⟩
    exact ⟨X w, κX w⟩
  · have e1 : (fun i => κ (C (gn E q N i) - 1)) = fun i => d₁ i (τ i) - 1 := funext fun i => by
      rw [map_sub, map_one, κC, hω]
    rw [e1]
    exact ker_eq hDi hR hQ un hR₀ a hβ har φ τ d₁ d₂ hφ hL hT
  · rw [funext pc]; exact hfN

end DerivedPatching
end
end
