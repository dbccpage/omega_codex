import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.Polydisc
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.Nagata
namespace ArtinAllFields.EF.Rat.Mn
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function LocalAtP LocalAtP.JetLifting
open RingHom (ker)
variable {p n b : ℕ} [Fact p.Prime] {O B B₀ : Type} [CommRing O] {D : Setting p} {S : D.K.Lev}
  [CommRing B] [Algebra O B] [IsCNL B] [CommRing B₀] [Algebra O B₀] [IsCNL B₀] {𝔓 : Ideal (PlainUniversalRing O D Empty n)} {𝔶 : Ideal (𝒰 O D.K n)}

open MvPowerSeries in
theorem discs (ι : Type) [Finite ι] [IsDomain B] (j : B₀ →ₐ[O] B) [IsLocalHom j] (inj : Injective j) :
    ∃ (C₀ C : Type) (_ : CommRing C₀) (_ : Algebra O C₀) (_ : IsCNL C₀) (_ : CommRing C) (_ : Algebra O C) (_ : IsCNL C) (_ : IsDomain C)
    (i₀ : B₀ →ₐ[O] C₀) (i : B →ₐ[O] C) (J : C₀ →ₐ[O] C) (r : C →ₐ[O] B) (X : ι → C₀), IsLocalHom i₀ ∧ IsLocalHom J ∧ IsLocalHom r ∧ Injective J ∧
    LeftInverse r i ∧ (∀ a, J (i₀ a) = i (j a)) ∧ (∀ a, X a ∈ maximalIdeal C₀) ∧ ∀ {R : Type} [CommRing R] [Algebra O R] [IsCNL R] (φ : B₀ →ₐ[O] R) [IsLocalHom φ] (z : ι → R),
      (∀ a, z a ∈ maximalIdeal R) → ∃ σ : C₀ →ₐ[O] R, IsLocalHom σ ∧ σ.comp i₀ = φ ∧ ∀ a, σ (X a) = z a := by
  refine ⟨MvPowerSeries ι B₀, MvPowerSeries ι B, inferInstance, inferInstance, {}, inferInstance, inferInstance, {}, NoZeroDivisors.to_isDomain _,
    IsScalarTower.toAlgHom .., IsScalarTower.toAlgHom .., mapAlgHom j, ⟨constantCoeff, fun _ => rfl⟩, .X, ⟨fun a u => u.map constantCoeff⟩,
    ⟨fun a u => isUnit_iff_constantCoeff.2 (.of_map j _ (u.map constantCoeff))⟩, ⟨fun _ => isUnit_iff_constantCoeff.2⟩,
    fun _ _ e => MvPowerSeries.ext fun d => inj (congrArg (coeff d) e), fun _ => rfl, map_C j.toRingHom, fun a u => by simpa using u.map constantCoeff, fun {R} _ _ _ φ _ z h => ?_⟩
  let := φ.toRingHom.toAlgebra
  obtain ⟨σ, e⟩ := exists_eval (R := B₀) _ z h
  have k := Iwasawa.Adic.series_ext ⊥ (F := (residue R).comp (φ.toRingHom.comp constantCoeff)) (F' := (residue R).comp σ.toRingHom) (by simp)
    (fun a => congrArg (residue R) (σ.commutes a).symm) fun a => by simp [e, (residue_eq_zero_iff _).2 (h a)]
  exact ⟨⟨σ.toRingHom, fun c => (congrArg σ (IsScalarTower.algebraMap_apply O B₀ (MvPowerSeries ι B₀) c)).trans ((σ.commutes _).trans (φ.commutes c))⟩,
    ⟨fun a u => isUnit_iff_constantCoeff.2 (.of_map φ _ (.of_map (residue R) _ ((congrArg (fun F => IsUnit (F a)) k).mpr (u.map (residue R)))))⟩, AlgHom.ext σ.commutes, e⟩

variable [IsScal p O]

include p in
theorem exists_normal [IsDomain B] (ε : B →ₐ[O] ResidueField O) : ∃ (R : Type) (_ : CommRing R) (_ : Algebra O R) (_ : IsCNL R) (_ : IsDomain R) (_ : IsIntegrallyClosed R)
    (f : B →ₐ[O] R), IsLocalHom f ∧ Injective f ∧ f.Finite := by
  have su : Surjective ε.toRingHom := residue_surjective.forall.2 fun c => ⟨_, ε.commutes c⟩
  have := su.isLocalHom
  let e := (RingEquiv.ofBijective (ResidueField.lift ε.toRingHom) ⟨RingHom.injective _, .of_comp (g := residue B) su⟩).symm
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff (p : O)).2 IsScal.p_mem)
  have := charP_of_injective_ringHom e.toRingHom.injective p
  have := IsAlgClosed.of_ringEquiv _ _ e
  obtain ⟨R, _, _, f, inj, fin, loc, -⟩ := exists_normal_splits p B 1 Polynomial.monic_one
  let := (f.comp (algebraMap O B)).toAlgebra
  exact ⟨R, _, this, {}, inferInstance, inferInstance, ⟨f, fun _ => rfl⟩, ⟨loc.1⟩, inj, fin⟩

variable (S 𝔓 𝔶) in
structure Generic where
  (C R : Type)
  [i₁ : CommRing C] [i₂ : Algebra O C] [i₃ : IsCNL C] [i₄ : CommRing R] [i₅ : Algebra O R] [i₆ : IsCNL R] [i₇ : IsDomain R] [i₈ : IsIntegrallyClosed R]
  P : PlainUniversalRing O D Empty n →ₐ[O] C
  s : 𝒰 O D.K n →ₐ[O] C
  f : C →ₐ[O] R
  [l₁ : IsLocalHom P] [l₂ : IsLocalHom f]
  inj : Injective f
  fin : f.Finite
  ker_eq : ker (f.comp P) = 𝔓
  lift : IsLift S s (P.comp (toK O D Empty n))
  le : ker (f.comp s) ≤ 𝔶
  univ : ∀ {Λ : Type} [CommRing Λ] [Algebra O Λ] (z : PlainUniversalRing O D Empty n →ₐ[O] Λ) [IsLocalHom z], 𝔓 ≤ ker z → ∃ σ : C →ₐ[O] Λ, IsLocalHom σ ∧ σ.comp P = z
open Generic in attribute [instance] i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ l₁ l₂

include p in
theorem image {σ : Type} {I : Ideal (Ser O σ)} (_ : IsCNL (_ ⧸ I)) (f : Ser O σ →ₐ[O] B) [IsLocalHom f] (l : I ≤ ker f) : ∃ (B₀ : Type) (_ : CommRing B₀) (_ : Algebra O B₀)
    (_ : IsCNL B₀) (π : Ser O σ →ₐ[O] B₀) (j : B₀ →ₐ[O] B), IsLocalHom π ∧ IsLocalHom j ∧ Injective j ∧ (∀ a, j (π a) = f a) ∧ ker π = ker f ∧
      ∀ {R : Type} [CommRing R] [Algebra O R] (g : Ser O σ →ₐ[O] R) [IsLocalHom g], ker f ≤ ker g → ∃ φ : B₀ →ₐ[O] R, IsLocalHom φ ∧ φ.comp π = g :=
  have ne := RingHom.ker_ne_top f; have := Fact.mk ne; have := Ideal.Quotient.nontrivial_iff.2 ne
  ⟨_, _, _, isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective l), Ideal.Quotient.mkₐ O _, Ideal.kerLiftAlg f, RankInduction₂.Rep.localMkₐ,
    ⟨Ideal.Quotient.mk_surjective.forall.2 fun x u => (u.of_map f x).map _⟩, Ideal.kerLiftAlg_injective f, fun _ => rfl, Ideal.mk_ker,
    fun g _ l => ⟨Ideal.Quotient.liftₐ _ g l, ⟨Ideal.Quotient.mk_surjective.forall.2 fun x u => (u.of_map g x).map _⟩, rfl⟩⟩

include p in
theorem closed_point {σ : Type} {I : Ideal (Ser O σ)} (ne : I ≠ ⊤) : ∃ ε : Ser O σ →ₐ[O] ResidueField O, IsLocalHom ε ∧ I ≤ ker ε := by
  have ε : Ser O σ →ₐ[O] ResidueField O := (Algebra.ofId ..).comp (Ser.const O)
  have su : Surjective ε.toRingHom := residue_surjective.forall.2 fun c => ⟨_, ε.commutes c⟩
  exact ⟨ε, ⟨su.isLocalHom.1⟩, (le_maximalIdeal ne).trans (ker_eq_maximalIdeal _ su).ge⟩

theorem exists_generic (h : Based S) (U : IsUnobstructed₃ 𝔶 S) (ne : 𝔶 ≠ ⊤) (q : 𝔓.IsPrime) (ge : plainSolutionIdeal O 0 D.F S ≤ 𝔓) (g : Good S (𝔓.comap (toK O D Empty n)))
    (le : 𝔓.comap (toK O D Empty n) ≤ 𝔶.comap (plainToLadder O D n)) : Nonempty (Generic S 𝔓 𝔶) := by
  obtain ⟨m, b, h⟩ := h
  obtain ⟨B, _, _, _, π, _, rfl, dom, univ⟩ := exists_quot (Std.isCNL_quotient_plainSolutionIdeal₂ ⟨isAssociativeExponents_zero, .inr rfl⟩) ge q.ne_top
  have := dom q
  rw [AlgHom.comap_ker] at g le
  obtain ⟨B₀, _, _, _, π₀, j, _, _, inj, hj, k₀, univ₀⟩ := image (std_zero_G.isCNL_quotient_plainSolutionIdeal₂ (S := S)) (π.comp (toK O D Empty n)) (g.elim fun _ h => le_sup_left.trans (h.2.2.1.trans h.1))
  obtain ⟨C₀, C, _, _, _, _, _, _, _, i₀, i, J, r, X, _, _, _, iJ, ri, sq, mX, ev⟩ := discs ((Fin m ⊕ WildPrime D.K) × Fin n) j inj
  have : IsLocalHom i := ⟨fun a u => ri a ▸ u.map r⟩
  obtain ⟨s, l, e⟩ := h.exists_lift (i₀.comp π₀) (g.mono fun _ m => (congrArg i₀ (k₀.ge m)).trans (map_zero i₀)) X mX
  obtain ⟨ε, _, hε⟩ := closed_point q.ne_top
  obtain ⟨R, _, _, _, _, _, f, _, inj, fin⟩ := exists_normal ((univ ε hε).choose.comp r)
  refine ⟨⟨C, R, i.comp π, J.comp s, f, inj, fin, Ideal.ext fun a => (map_eq_zero_iff f inj).trans (map_eq_zero_iff i ri.injective), ?_, fun a m => ?_, fun z _ l => ?_⟩⟩
  · convert l.map J using 1
    ext a; simp only [AlgHom.comp_apply, sq, hj]
  · obtain ⟨Λ, _, _, _, s', loc, rfl, -⟩ := exists_quot (I := sols O n S) inferInstance (le_sup_left.trans (flag_core.trans U.ge)) ne
    obtain ⟨φ, _, c⟩ := univ₀ (s'.comp (plainToLadder O D n)) le
    obtain ⟨σ, _, rfl, eX⟩ := ev φ (s' ∘ cen O b) (by rintro ⟨_ | _, _⟩ u <;> exact Ser.X_mem _ (loc.1 _ u))
    rw [← h.lift_ext (l.map σ) ⟨loc, flag_core.trans U.ge, c.symm⟩ fun a => (congrArg σ (e a)).trans (eX a)]
    exact (congrArg σ ((map_eq_zero_iff J iJ).1 ((map_eq_zero_iff f inj).1 m))).trans (map_zero σ)
  · obtain ⟨φ, _, rfl⟩ := univ z l
    exact ⟨φ.comp r, ⟨fun a u => .of_map r a (.of_map φ _ u)⟩, AlgHom.ext fun a => congrArg φ (ri _)⟩

variable (U : IsUnobstructed₃ 𝔶 S)
include U
theorem sheet_at : Cond.At {} 𝔶 := U.at_of_std (b := n + 1) ⟨fun _ _ _ => (if_neg fun h => by omega).symm, nofun⟩
theorem blk_at : (RankInduction₂.blk D b).At 𝔶 := U.at_of_std (b := b) ⟨fun _ _ _ => rfl, nofun⟩

theorem plain_ge : conditionSolutionIdeal O 0 D.K.G (RankInduction₂.blk D b) S ≤ ((RankInduction₂.blk D b).locus 𝔶 S).comap (plainToLadder O D n) :=
  (pall_le_comap_sup_ideal map_plainToLadder plainSolutionIdeal_plainToLadder).trans (Ideal.comap_mono (U.nice (blk_at U)).ge)

theorem plain_good : Good S (((RankInduction₂.blk D b).locus 𝔶 S).comap (plainToLadder O D n)) :=
  ⟨_, le_rfl, (U.nice (blk_at U)).prime.comap _, (sup_le_sup_left empty_cond_ideal_le _).trans (plain_ge U), fun j => by
    rw [Ideal.mem_comap, f_t map_plainToLadder, U.t_mem (blk_at U)]; exact id⟩

theorem regular [IsDomain B] (h : Based S) {s : 𝒰 O D.K n →ₐ[O] B} {P : PlainUniversalRing O D Empty n →ₐ[O] B} (l : IsLift S s (P.comp (toK O D Empty n))) (le : ker s ≤ 𝔶)
    (ge : ((RankInduction₂.blk D b).locus 𝔶 S).comap (plainToLadder O D n) ≤ (ker P).comap (toK O D Empty n)) (av : (uP O D Empty n).Avoids O 1 (ker P)) :
    Cond.locus {} 𝔶 S ≤ (RankInduction₂.blk D b).locus 𝔶 S ∧ (RankInduction₂.blk D b).locus 𝔶 S ≤ ker s ∧ RegAt (Cond.locus {} 𝔶 S) (ker s) := by
  have a := sheet_at U
  have e : (ker P).comap (toK O D Empty n) = (ker s).comap (plainToLadder O D n) := by rw [AlgHom.comap_ker, AlgHom.comap_ker, l.eq]
  have l₁ := locus_mono (le_sup_right.trans (f_ideal map_plainToLadder).le) le_rfl U U a.1 (blk_at (b := b) U)
  have N := U.nice (blk_at (b := b) U)
  have l₂ : (RankInduction₂.blk D b).locus 𝔶 S ≤ ker s := (sat_le (h.prime (N.prime.comap _) (plain_good U)).1 (all_le (plain_ge U))
    ((lifts_le.2 ⟨flag_le.trans N.ge, le_rfl⟩).trans (U.locus_le_diag (blk_at U)))).trans (lifts_le.2 ⟨l.le, e ▸ ge⟩)
  exact ⟨l₁, l₂, U.regAt a ⟨RingHom.ker_isPrime s, l₁.trans l₂, le, (f_avoids map_plainToLadder).1 (e ▸ (f_avoids map_toK_eq_plain).2 av)⟩⟩

end ArtinAllFields.EF.Rat.Mn
