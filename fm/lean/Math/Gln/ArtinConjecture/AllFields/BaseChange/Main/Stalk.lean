import Gln.ArtinConjecture.AllFields.BaseChange.Main.Congruence
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.Rank
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Lowering
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
noncomputable section
namespace ArtinAllFields.BaseChange₃.One
open ArtinSoluble Iwasawa Fld IsLocalRing RingTheory.Sequence
variable {p : ℕ} [Fact p.Prime]

variable (p) in
theorem isCoef_witt (κ : Type) [Field κ] [IsAlgClosed κ] [CharP κ p] : IsCoef p (WittVector p κ) := by
  have e : maximalIdeal (WittVector p κ) = Ideal.span {(p : WittVector p κ)} := (WittVector.irreducible p).maximalIdeal_eq
  have : IsAdicComplete (maximalIdeal (WittVector p κ)) (WittVector p κ) := by rw [e]; infer_instance
  have su := WittVector.constantCoeff_surjective p (R := κ)
  have : IsAlgClosed (ResidueField (WittVector p κ)) := .of_ringEquiv κ _
    ((RingHom.quotientKerEquivOfSurjective su).symm.trans (Ideal.quotEquivOfEq (ker_eq_maximalIdeal _ su)))
  have : CharZero (WittVector p κ) := by
    refine (CharP.exists' (WittVector p κ)).resolve_right fun ⟨q, _, h⟩ => ?_
    have := congrArg WittVector.constantCoeff (CharP.cast_eq_zero (WittVector p κ) q)
    rw [map_natCast, map_zero, CharP.cast_eq_zero_iff κ p, Nat.prime_dvd_prime_iff_eq Fact.out Fact.out] at this
    subst this
    exact WittVector.p_nonzero p κ (CharP.cast_eq_zero _ _)
  exact { maximalIdeal_eq := e }

variable (p) in
theorem exists_geometric {R : Type} [CommRing R] (𝔭 : Ideal R) [𝔭.IsPrime] (hp : (p : R) ∈ 𝔭) :
    ∃ (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (_ : CharP κ p) (y : R →+* κ), RingHom.ker y = 𝔭 := by
  have : CharP 𝔭.ResidueField p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (algebraMap R _)]; exact Ideal.algebraMap_residueField_eq_zero.2 hp)
  refine ⟨AlgebraicClosure 𝔭.ResidueField, inferInstance, inferInstance, inferInstance, (algebraMap 𝔭.ResidueField _).comp (algebraMap _ _), ?_⟩
  rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.ker_algebraMap_residueField]

theorem flat_quotientMap {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} (h : f.Flat) (I : Ideal A) :
    (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).Flat := by
  algebraize [f]
  exact RingHom.flat_algebraMap_iff.2 (.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toLinearEquiv)

theorem cm_of_coinvariants {C D Φ : Type} [CommRing C] [IsLocalRing C] [IsNoetherianRing C] [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    [IsCM D] [CommGroup Φ] [Finite Φ] (hp : (p : D) ∈ maximalIdeal D) (reg : IsSMulRegular D (p : D)) {φ : MonoidAlgebra ℤ Φ →+* C} (hφ : φ.Flat)
    {s : C →+* D} (hs : Function.Surjective s) (hk : RingHom.ker s = Ideal.span (Set.range fun g => φ (.single g 1) - 1)) :
    IsCM C ∧ ringKrullDim C = ringKrullDim D := by
  let _ := φ.toAlgebra
  have := IsNoetherianRing.of_finite ℤ (MonoidAlgebra ℤ Φ)
  have fl : Module.Flat (MonoidAlgebra ℤ Φ) C := hφ
  let 𝔭 := (maximalIdeal C).under (MonoidAlgebra ℤ Φ)
  let q := (Ideal.Quotient.mk (Ideal.span {(p : D)})).comp s
  have kq : RingHom.ker q = Ideal.span {(p : C)} ⊔ RingHom.ker s := by
    rw [← Ideal.comap_map_of_surjective' s hs, ← RingHom.comap_ker, Ideal.mk_ker, Ideal.map_span]; simp
  have pC : (p : C) ∈ maximalIdeal C := fun h => hp (by simpa using h.map s)
  have p𝔭 : (p : MonoidAlgebra ℤ Φ) ∈ 𝔭 := by rwa [Ideal.mem_comap, map_natCast]
  have km : RingHom.ker q ≤ maximalIdeal C := kq ▸ sup_le ((Ideal.span_singleton_le_iff_mem _).2 pC) (le_maximalIdeal (RingHom.ker_ne_top s))
  have gk g : φ (.single g 1) - 1 ∈ RingHom.ker q := by rw [kq, hk]; exact Ideal.mem_sup_right (Ideal.subset_span ⟨g, rfl⟩)
  have key : 𝔭.map φ = RingHom.ker q := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun a (ha : φ a ∈ maximalIdeal C) => ?_) ?_
    · obtain ⟨n, hn⟩ : ∃ n : ℤ, φ a - n ∈ RingHom.ker q := by
        clear ha
        refine @MonoidAlgebra.induction_on ℤ Φ _ _ (fun a => ∃ n : ℤ, φ a - n ∈ RingHom.ker q) a (fun g => ⟨1, by rw [Int.cast_one]; exact gk g⟩) ?_ ?_
        · rintro a b ⟨m, hm⟩ ⟨n, hn⟩; exact ⟨m + n, by convert add_mem hm hn using 1; rw [map_add]; push_cast; ring⟩
        · rintro m a ⟨n, hn⟩; exact ⟨m * n, by convert Ideal.mul_mem_left _ (m : C) hn using 1; rw [map_zsmul]; push_cast; ring⟩
      have := Sheet.IsCoord.charP_residue pC
      obtain ⟨m, rfl⟩ := (CharP.intCast_eq_zero_iff (ResidueField C) p n).1 ((residue_eq_zero_iff _).2 ((Submodule.sub_mem_iff_right _ ha).1 (km hn)))
      refine (Submodule.sub_mem_iff_left (RingHom.ker q) ?_).1 hn
      exact kq ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton.2 (by simp))
    · rw [kq, hk]
      refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 (by simpa using Ideal.mem_map_of_mem φ p𝔭)) (CA.span_range_le.2 fun g => ?_)
      have := km (gk g)
      rw [← map_one φ, ← map_sub] at this ⊢
      exact Ideal.mem_map_of_mem φ this
  have e := RingHom.quotientKerEquivOfSurjective (f := q) (Ideal.Quotient.mk_surjective.comp hs)
  have h1 : (𝔭.height : WithBot ℕ∞) ≤ 1 := (Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top').trans
    ((CA.ringKrullDim_le_of_isIntegral (algebraMap ℤ _) Algebra.IsIntegral.isIntegral).trans ((Ring.krullDimLE_iff (n := 1)).1 inferInstance))
  constructor
  · let A := Localization.AtPrime 𝔭
    let _ : Algebra A C := (IsLocalization.lift (M := 𝔭.primeCompl) (g := φ) fun y => notMem_maximalIdeal.1 y.2).toAlgebra
    have : IsScalarTower (MonoidAlgebra ℤ Φ) A C := .of_algebraMap_eq fun a => (IsLocalization.lift_eq _ a).symm
    have mA : (maximalIdeal A).map (algebraMap A C) = RingHom.ker q := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]; exact key
    have : IsLocalHom (algebraMap A C) := ⟨fun a => not_imp_not.1 fun h => km (mA ▸ Ideal.mem_map_of_mem _ h)⟩
    have : Module.Flat A C := (Module.flat_iff_of_isLocalization A 𝔭.primeCompl C).2 fl
    have : Module.Flat ℤ A := .trans ℤ (MonoidAlgebra ℤ Φ) A
    have rA : IsSMulRegular A (p : ℤ) := Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (NeZero.ne _))
    refine (IsCM.iff_flat A C).2 ⟨.of_regular (l := [(p : A)]) ((isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal ?_).2
      ((isWeaklyRegular_singleton_iff _ _).2 fun a b h => rA (by simpa using h))) ?_, ?_⟩
    · simpa using (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔭 _).2 p𝔭
    · rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔭 A]; exact h1
    · have := IsCM.quotient_regular ((isWeaklyRegular_singleton_iff _ _).2 reg)
      rw [Ideal.ofList_singleton] at this
      rw [mA]; exact .of_equiv e.symm
  · refine le_antisymm ?_ (ringKrullDim_le_of_surjective s hs)
    have := WithBot.coe_le_coe.2 (Ideal.height_le_height_add_of_liesOver 𝔭 (maximalIdeal C))
    rw [maximalIdeal_height_eq_ringKrullDim, show 𝔭.map (algebraMap _ C) = _ from key, add_comm, WithBot.coe_add] at this
    rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim reg hp, ← ringKrullDim_eq_of_ringEquiv e]
    exact this.trans (add_le_add (Ideal.height_le_ringKrullDim_of_ne_top (Ideal.isPrime_map_quotientMk_of_isPrime km).ne_top) h1)

variable {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {N : ℕ} {O R W : Type} [CommRing O] [IsCoef p O] [CommRing R] [CA.IsCNL R] [PComplete p R]
  [CommRing W] [IsCoef p W] {Th : Theory E O} {x : Pt O (S.Tor (N + 1)) R}

theorem stalk_cm (P : Th.ComplexesTheorems) (hS : S.Large) (hx : S.IsChart x) {B κ : Type} [CommRing B] [CA.IsCNL B] [Algebra W B] [Field κ] [CharP κ p]
    {f : R →+* B} {r : B →+* κ} (hf : IsStalk p f r) (su : Function.Surjective (r.comp (algebraMap W B))) (hr : (Th.sheet x).map f ≤ RingHom.ker r)
    (hX : (Th.sheet x).map f = (Th.T x).map f ⊔ (tors O _).map (x.map f)) {d : ℕ} (hd : d + N = (N + 1) * Module.finrank ℤ_[p] (S.homs ℤ_[p])) :
    IsCM (B ⧸ (Th.T x).map f) ∧ ringKrullDim (B ⧸ (Th.T x).map f) = (d + 1 : ℕ) ∧ ringKrullDim (B ⧸ (Th.sheet x).map f) = (d + 1 : ℕ) := by
  choose a _ ha using fun j : Fin N => hx.near.seed.exists_isT hS j.succ
  obtain ⟨m, y, hm, hy⟩ := (P.upTo hS).exists_coord hx ha
  have le : (Th.T x).map f ≤ (Th.sheet x).map f := hX ▸ le_sup_left
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (RingHom.ker_ne_top r) hr)
  have := CA.isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.mk_surjective (I := (Th.sheet x).map f))
  have := Common.isLocalRing_quot (ne_top_of_le_ne_top (RingHom.ker_ne_top r) (le.trans hr))
  obtain ⟨u, hu⟩ : ∃ u : Fin N ⊕ Fin m → B ⧸ (Th.sheet x).map f, Sheet.IsCoord p u := ⟨_, hy.comp (hf.etale.quotient _)⟩
  obtain ⟨e, -⟩ := (hu.reindex (Equiv.emptySum Empty _) (v := Sum.elim Empty.elim u) (Sum.rec (fun i => i.elim) fun _ => rfl)).exists_series (O := W)
    (Ideal.Quotient.lift _ r hr) su fun i => i.elim
  have : IsDiscreteValuationRing W := isDiscreteValuationRing_of_isCoef W
  have dim : ringKrullDim (MvPowerSeries (Empty ⊕ Fin N ⊕ Fin m) W) = (d + 1 : ℕ) := by
    rw [CA.ringKrullDim_mvPowerSeries, IsDiscreteValuationRing.ringKrullDim_eq_one, show d = N + m by omega]; simp [add_comm]
  have : IsCM (MvPowerSeries (Empty ⊕ Fin N ⊕ Fin m) W) := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ _
  obtain ⟨φ, fl, hφ⟩ := (P.atLevel hS N).T_flat x hx.near hx.flat
  have := cm_of_coinvariants (p := p) (D := MvPowerSeries (Empty ⊕ Fin N ⊕ Fin m) W)
    (fun h => PComplete.mem_maximalIdeal p W (by simpa using h.map MvPowerSeries.constantCoeff))
    (fun a b => mul_left_cancel₀ fun h => NeZero.ne (p : W) (by simpa using congrArg MvPowerSeries.constantCoeff h))
    (fl.comp (flat_quotientMap hf.flat (Th.T x))) (s := e.toRingEquiv.toRingHom.comp (Ideal.Quotient.factor le))
    (e.surjective.comp (Ideal.Quotient.factor_surjective le)) (by
      rw [RingHom.ker_comp_of_injective (f := e.toRingEquiv.toRingHom) _ e.injective, Ideal.Quotient.factor_ker, hX, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq,
        tors, Pt.map_augIdeal, Set.image_eq_range, CA.map_span_range, ← QuotientGroup.mk_surjective.range_comp]
      exact congrArg (fun u => Ideal.span (Set.range u)) (funext fun t => by simp only [Function.comp, RingHom.comp_apply, hφ]; rfl))
  exact ⟨this.1, this.2.trans dim, (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans dim⟩

theorem near_taylor (hx : S.Near x) : S.Near x.taylor :=
  .of_complete (by convert hx.seed using 1; ext a; simp [isUnit_iff (x.taylor a)])

theorem stalk_eq (P : Th.ComplexesTheorems) (hS : S.Large) (hx : S.IsChart x) {f : R →+* Iwasawa W (S.Tor (N + 1))} {y : R →+* W}
    (hy : ∀ a, aug W _ (f a) = y a) (hf : ∀ t, f (x.chr t) = algebraMap W _ (y (x.chr t)) * of W t) (le : F' ≤ F) (hS' : (S.above le).Large)
    (hx' : (S.above le).Near (bc x le)) : (stalkT Th x y = (Th.T x).map f ∧ (Th.sheet x.taylor).map (mapCoeff _ y) = (Th.sheet x).map f) ∧
    ((Th.sheet (bc x le).taylor).map (mapCoeff _ y)).map (push W ((S.above le).toTor S _ le)).toRingHom = (Th.sheet (bc x le)).map f := by
  have pa := Common.isPatch hx.etale
  obtain ⟨τ, ⟨τ1, τ2⟩, -⟩ := pa.taylor (RingHom.id R)
  obtain rfl : f = (mapCoeff _ y).comp τ := (pa.taylor y).unique ⟨hf, hy⟩
    ⟨fun g => by rw [RingHom.comp_apply, τ1]; simp, fun b => by rw [RingHom.comp_apply, aug_mapCoeff, τ2]; rfl⟩
  have e : x.taylor = x.map τ := Pt.ext_of_sub_mem (maximalIdeal _) (PComplete.mem_maximalIdeal p _)
    (fun μ h => by simpa [Pt.map_apply, τ2] using h.map (aug R _)) (MonoidHom.ext fun t => Units.ext ((x.taylor_of t).trans (τ1 t).symm))
  have : IsLocalHom τ := ⟨fun a h => by simpa [τ2] using h.map (aug R _)⟩
  constructor
  · rw [stalkT, e, (P.atLevel hS N).T_map x τ hx.near (e ▸ near_taylor hx.near),
      (P.atLevel hS N).sheet_map x τ hx.near (e ▸ near_taylor hx.near)]
    exact ⟨Ideal.map_map _ _, Ideal.map_map _ _⟩
  have n : (S.above le).Near ((bc x le).map τ) := .of_complete (by rw [Pt.centre_map]; exact hx'.seed)
  have e' : (bc x le).map τ = (bc x le).taylor.map (push R ((S.above le).toTor S _ le)).toRingHom := by rw [← Pt.taylor_pull, e]; rfl
  rw [← Ideal.map_map τ, ← (P.atLevel hS' N).sheet_map _ τ hx' n, e', (P.atLevel hS' N).sheet_map _ _ (near_taylor hx') (e' ▸ n),
    Ideal.map_map, Ideal.map_map]
  exact congrArg (Ideal.map · _) (RingHom.ext fun a => push_mapCoeff _ _ a)

theorem stalkT_map {A B : Type} [CommRing A] [CommRing B] (y : R →+* A) (π : A →+* B) :
    (stalkT Th x y).map (mapCoeff _ π) = stalkT Th x (π.comp y) :=
  (Ideal.map_map _ _).trans (congrArg (Ideal.map · _) (RingHom.ext fun a => mapCoeff_mapCoeff _ _ a))

section
variable {A Γ Γ' : Type} [CommRing A] [CommGroup Γ] [TopologicalSpace Γ] [CommGroup Γ'] [TopologicalSpace Γ']

theorem exists_range [IsFiniteZpModule p Γ] {s : Set Γ} (h : ∃ A : Subgroup Γ, ↑A = s ∧ IsClosed (A : Set Γ)) :
    ∃ (Δ : Type) (_ : CommGroup Δ) (_ : TopologicalSpace Δ) (_ : IsFiniteZpModule p Δ) (ι : Δ →ₜ* Γ), Set.range ι = s :=
  let ⟨A, e, h⟩ := h
  ⟨A, _, _, .subgroup A h, ⟨A.subtype, continuous_subtype_val⟩, Subtype.range_coe.trans e⟩

theorem aug_le_of_mul {s Λ : Set Γ} {ν : Γ' → Γ} (h : ∀ t ∈ s, ∃ a, ∃ b ∈ Λ, t = ν a * b) :
    augIdeal A s ≤ augIdeal A Λ ⊔ augIdeal A (Set.range ν) := augIdeal_le.2 fun t ht => by
  obtain ⟨a, b, hb, rfl⟩ := h t ht
  rw [show of A (ν a * b) - 1 = of A (ν a) * (of A b - 1) + (of A (ν a) - 1) by rw [map_mul]; ring]
  exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (of_sub_one_mem_augIdeal hb)) (of_sub_one_mem_augIdeal ⟨a, rfl⟩)

theorem mem_of_push_sub (ν : Γ' →ₜ* Γ) {Λ' Λ} (h : ν '' Λ' ⊆ Λ) {a b} (hab : a - b ∈ augIdeal A Λ') {T J : Ideal (Iwasawa A Γ)} {c}
    (hc : c ∈ Ideal.span {push A ν a} ⊔ (T ⊔ J)) : c ∈ Ideal.span {push A ν b} ⊔ (T ⊔ augIdeal A Λ ⊔ J) := by
  have : augIdeal A Λ' ≤ (augIdeal A Λ).comap (push A ν) := augIdeal_le.2 fun g hg => by simpa using of_sub_one_mem_augIdeal (A := A) (h ⟨g, hg, rfl⟩)
  obtain ⟨z, i, hi, rfl⟩ := Ideal.mem_span_singleton_sup.1 hc
  rw [sup_right_comm]
  exact Ideal.mem_span_singleton_sup.2 ⟨z, _, Submodule.add_mem_sup hi (Ideal.mul_mem_left _ z (Ideal.mem_comap.1 (this hab))), by rw [map_sub]; ring⟩
end

theorem exists_gen {A : Type} [CommRing A] [IsLocalRing A] {X : Ideal A} {H : Set A} (ne : H.Nonempty) {c : A}
    (h1 : Ideal.span H ≤ Ideal.span {c} ⊔ X) (h2 : c ∈ Ideal.span H ⊔ X) : ∃ h ∈ H, c ∈ Ideal.span {h} ⊔ X := by
  by_contra! k
  have : Ideal.span H ⊔ X ≤ maximalIdeal A * Ideal.span {c} ⊔ X := sup_le (Ideal.span_le.2 fun h hh => by
    obtain ⟨a, b, hb, e⟩ := Ideal.mem_span_singleton_sup.1 (h1 (Ideal.subset_span hh))
    refine e ▸ Submodule.add_mem_sup (Ideal.mul_mem_mul (fun u => k h hh ((Ideal.unit_mul_mem_iff_mem _ u).1 ?_)) (Ideal.mem_span_singleton_self c)) hb
    exact Ideal.mem_span_singleton_sup.2 ⟨1, -b, neg_mem hb, by linear_combination -e⟩) le_sup_right
  obtain ⟨_, hm', b, hb, e⟩ := Submodule.mem_sup.1 (this h2)
  obtain ⟨m, hm, rfl⟩ := Ideal.mem_mul_span_singleton.1 hm'
  refine k _ ne.some_mem (Ideal.mem_sup_right ((Ideal.unit_mul_mem_iff_mem _ (isUnit_one_sub_self_of_mem_nonunits m hm)).1 ?_))
  rwa [show (1 - m) * c = b by linear_combination -e]

theorem exists_gen_pow {A B : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing B] [IsLocalRing B] {X I : Ideal A} {z : A}
    (hz : z ∈ maximalIdeal A) (hI : ¬ I ≤ X) {f : A →+* B} (hf : ∀ a ∉ X ⊔ Ideal.span {z}, IsUnit (f a)) {H : Set B} (ne : H.Nonempty)
    (hH : Ideal.span H = I.map f) : ∃ j : ℕ, ∃ h ∈ H, f z ^ j ∈ Ideal.span {h} ⊔ X.map f := by
  obtain ⟨j, h1, h2⟩ : ∃ j : ℕ, I ≤ Ideal.span {z ^ j} ⊔ X ∧ ¬ I ≤ Ideal.span {z ^ (j + 1)} ⊔ X := by
    by_contra! k
    have all j : I ≤ Ideal.span {z ^ j} ⊔ X := Nat.rec (by simp) k j
    refine hI fun a ha => Ideal.Quotient.eq_zero_iff_mem.1 (IsHausdorff.haus' (I := maximalIdeal A) _ fun j => SModEq.zero.2 ?_)
    obtain ⟨c, b, hb, rfl⟩ := Ideal.mem_span_singleton_sup.1 (all j ha)
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hb, add_zero, mul_comm]
    exact Submodule.smul_mem_smul (n := Ideal.Quotient.mk X c) (Ideal.pow_mem_pow hz j) trivial
  obtain ⟨a, ha, na⟩ := SetLike.not_le_iff_exists.1 h2
  obtain ⟨c, b, hb, e⟩ := Ideal.mem_span_singleton_sup.1 (h1 ha)
  have u := hf c fun hc => na (by
    obtain ⟨c', b', hb', e'⟩ := Ideal.mem_span_singleton_sup.1 (sup_comm X _ ▸ hc)
    exact Ideal.mem_span_singleton_sup.2 ⟨c', _, add_mem (X.mul_mem_left (z ^ j) hb') hb, by linear_combination e + z ^ j * e'⟩)
  refine ⟨j, exists_gen ne (by simpa [hH, Ideal.map_sup, Ideal.map_span] using Ideal.map_mono (f := f) h1) ((Ideal.unit_mul_mem_iff_mem _ u).1 ?_)⟩
  rw [hH, ← Ideal.map_sup, ← map_pow, ← map_mul, eq_sub_of_add_eq e]
  exact Ideal.mem_map_of_mem _ (Submodule.sub_mem_sup ha hb)

end ArtinAllFields.BaseChange₃.One
