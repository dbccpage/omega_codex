import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.RankLemmas
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC.CohomologyPosition
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing Filter Topology
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι Λ A : Type} [Fintype ι] [DecidableEq ι] [CommRing Λ] [IsCNL Λ]
  [CommRing A] [IsCNL A] {t : Bool} {j : Unr p →+* Λ} {f : Λ →+* A} {r : MatRep K.fixingSubgroup ι Λ} {T : Λ}

theorem BoundarySplittingRank.exists_char {R : Type} [NormedCommRing R] {e : Λ →+* R} (pt : IsPoint e) {χ : K.fixingSubgroup →* Λ} (c : IsCont Λ χ) :
    ∃ δ : Kˣ →ₜ* Rˣ, ∀ w, (δ (recip w) : R) = e (χ (weilToGalois w)) :=
  have k := BoundarySplittingRank.continuous_of pt c
  ⟨onUnits ⟨(e.toMonoidHom.comp χ).toHomUnits, Units.continuous_iff.2 ⟨k, k.comp continuous_inv⟩⟩, fun w => by rw [onUnits_recip]; rfl⟩

open scoped ArtinSoluble.L.Blk.GalAux
variable [HasQuad K] (j) (P : IsPar f r T) (hp : p ≠ 2) (h : AtEdge f r)
include P hp h

theorem IsPar.exists_near_centre_of_norm_sub_scalar_le : ∃ (χ : K.fixingSubgroup →* Λ) (U : InertiaSubgroupWithElement K), IsCont Λ χ ∧
    (∀ g i k, f (((r g - χ g • 1) ^ Fintype.card ι) i k) ∈ nonunits A) ∧ ∃ O ∈ 𝓝 1,
    (∀ g ∈ O, ∀ i k, f ((r g - χ g • 1 : Matrix ι ι Λ) i k) ∈ nonunits A) ∧ ∀ c, ∀ᶠ k in atTop, ∀ x : BanachPoint j T, x.Close f k →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (ρ : ContinuousWeilRep K x.R n),
      (∀ w, weilToGalois w ∈ O → ∀ i l, ‖(ρ w - x.e (χ (weilToGalois w)) • 1 : Matrix n n x.R) i l‖ ≤ ‖x.e T‖ ^ k) → ∃ S, U.Near c S ρ ∧ U.centre S = x.ctr K := by
  obtain ⟨χ, hT, cont, -, nil, ker, -⟩ := P
  have sc : ∀ᶠ g in 𝓝 1, ∀ i k, f ((r g - χ g • 1 : Matrix ι ι Λ) i k) ∈ nonunits A := h.finite.mono fun g ⟨a, ha⟩ i k => by
    obtain ⟨π, hπ⟩ : ∃ π : Λ →+* ResidueField A, ∀ a, f a ∈ nonunits A ↔ π a = 0 := ⟨(residue A).comp f, fun _ => (residue_eq_zero_iff _).symm⟩
    have e : (r g - χ g • 1).map π = π (a - χ g) • 1 := by
      ext i k; by_cases e : i = k <;> simpa [e, sub_eq_zero] using (hπ _).1 (ha i k)
    have : ((r g - χ g • 1) ^ Fintype.card ι).map π i i = 0 := (hπ _).1 (nil g i i)
    rw [Matrix.map_pow, e, smul_pow, one_pow, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    rw [eq_zero_of_pow_eq_zero this, zero_smul] at e
    exact (hπ _).2 (congrFun₂ e i k)
  obtain ⟨U, hU, N, hN, e⟩ := StrictBoundaryNorm.exists_tip_inertia_recip_mem_prin (K := K) (((map_continuous weilToGalois).tendsto 1).eventually sc)
  obtain ⟨q, hq, pow⟩ := StrictBoundaryNorm.scale_pow p hN
  refine ⟨χ, U, cont, nil, _, sc, fun _ => id, fun c => ?_⟩
  filter_upwards [eventually_ge_atTop q, eventually_ge_atTop (q * c)] with k k₁ k₂ x cl n _ _ ρ hρ
  have := x.coef.ultra
  have := x.coef.complete
  obtain ⟨δ, hδ⟩ := BoundarySplittingRank.exists_char x.point cont
  have hg : (δ (StrictBoundaryNorm.gen K) : x.R) - 1 = x.e T := by
    obtain ⟨w, hw⟩ := recip_surjective (StrictBoundaryNorm.gen K)
    rw [← hw, hδ, ← x.e.map_one, ← map_sub, hT w (by rw [hw]; rfl)]
  have le {a} (l : a ≤ k) : ‖x.e T‖ ^ k ≤ ‖x.e T‖ ^ a := pow_le_pow_of_le_one (norm_nonneg _) x.scale.lt.le l
  have pr : ‖(p : x.R)‖ ≤ ‖x.e T‖ ^ k := map_natCast x.e p ▸ cl p (by rw [map_natCast]; exact h.char)
  replace pow := pow (x := (δ (StrictBoundaryNorm.gen K) : x.R))
  rw [hg, ← Units.val_pow_eq_pow_val, ← map_pow, ← e, hδ] at pow
  obtain ⟨s, nm⟩ := pow x.scale (pr.trans (le k₁))
  replace le := le k₂
  rw [pow_mul, ← nm] at le
  refine ⟨_, ⟨s, pr.trans le, fun w a b i l => le_trans ?_ le, fun i l => ?_⟩, ?_⟩
  · rw [← sub_add_sub_cancel (ρ w) (x.e (χ (weilToGalois w)) • 1), Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hρ w (hU w a).1 i l) ?_)
    obtain rfl | ne := eq_or_ne i l
    · simpa using cl _ (ker w (mem_inertia.1 a).2 b)
    · simp [ne]
  · rw [add_sub_cancel]; exact (hρ _ (hU _ U.mem).1 i l).trans le
  rw [InertiaSubgroupWithElement.centre, nm, StrictBoundaryNorm.centre_pow, PadicInt.norm_def, PadicInt.coe_sub, StrictBoundaryNorm.cyc_eq (mem_inertia.1 U.mem).2, e, Units.val_pow_eq_pow_val,
    map_pow, StrictBoundaryNorm.norm_gen, ← pow_mul, PadicInt.coe_one, StrictBoundaryNorm.norm_pow_sub hp, Nat.cast_mul, mul_right_comm, norm_mul, mul_assoc, hq, mul_one, BanachPoint.ctr]

theorem IsPar.isCut : ∀ᶠ k in atTop, ∀ x : BanachPoint j T, x.Close f k → x.IsCut r := by
  obtain ⟨χ, U, -, -, O, -, sc, near⟩ := P.exists_near_centre_of_norm_sub_scalar_le j hp h
  obtain ⟨c, cut⟩ := U.exists_cut hp
  filter_upwards [near c] with k H x cl ρ e
  obtain ⟨S, a, b⟩ := H x cl ι ρ fun w m i l => by simpa [← e, Matrix.one_apply, apply_ite x.e] using cl _ (sc _ m i l)
  exact b ▸ cut _ _ _ _ a

theorem IsPar.rank (t) : ∀ᶠ k in atTop, ∀ x : BanachPoint j T, x.Close f k → IsField x.R → (∀ a, f a ∈ nonunits A → x.e a = 0) →
    ∀ ρ : ContinuousWeilRep K x.R ι, (∀ w, (r (weilToGalois w)).map x.e = ρ w) →
    2 * Module.finrank x.R (pos ρ (x.ctr K) t) = Module.finrank ℚ_[p] K * Fintype.card ι := by
  obtain ⟨χ, U, cont, nil, O, hO, sc, near⟩ := P.exists_near_centre_of_norm_sub_scalar_le j hp h
  obtain ⟨c, cut⟩ := U.exists_cut hp
  obtain ⟨F⟩ := nonempty_frame K hp
  obtain ⟨B⟩ := nonempty_bd₀ hp F
  obtain ⟨c', span⟩ := B.span_h U
  filter_upwards [near c, near c'] with k H H' x cl fld z ρ e
  obtain ⟨δ, hδ⟩ := BoundarySplittingRank.exists_char x.point cont
  have one : Module.rank x.R (pos (ofChar δ) (x.ctr K) t) = (cmType K t).card := by
    obtain ⟨S, a, b⟩ := H' x cl _ (ofChar δ) (by simp [hδ])
    obtain ⟨v, hv⟩ := B.basis (span a).1
    rw [← b, ← (span a).2, ← hv, Set.image_eq_range]
    exact (Module.Basis.span (v.linearIndependent.comp _ Subtype.val_injective)).mk_eq_rank''.symm.trans (by simp)
  have ch : (p : x.R) = 0 := map_natCast x.e p ▸ z p (by rw [map_natCast]; exact h.char)
  obtain ⟨u, hu⟩ : ∃ u : K.fixingSubgroup →* x.Rˣ, ∀ g, x.e (χ g) = u g := ⟨(x.e.toMonoidHom.comp χ).toHomUnits, fun _ => rfl⟩
  let τ := (r.map x.e).twist u⁻¹
  have sub (g) : τ g - 1 = (u g)⁻¹.val • (r g - χ g • 1).map x.e := by
    ext i l; by_cases e : i = l <;> simp [τ, mul_sub, hu, e]
  have ker : O ⊆ τ.ker := fun g m => sub_eq_zero.1 ((sub g).trans (smul_eq_zero_of_right _ (Matrix.ext fun i l => z _ (sc g m i l))))
  have := τ.ker.quotient_finite_of_isOpen (τ.ker.isOpen_of_mem_nhds (mem_of_superset hO ker))
  have pg : IsPGroup p (_ ⧸ τ.ker) := QuotientGroup.forall_mk.2 fun g => ⟨Fintype.card ι, by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, MonoidHom.mem_ker, map_pow]
    obtain _ | _ := isEmpty_or_nonempty ι
    · exact Subsingleton.elim ..
    have := (CharP.charP_iff_prime_eq_zero Fact.out).2 ch
    rw [← one_pow (p ^ Fintype.card ι), ← sub_eq_zero, ← sub_pow_char_pow_of_commute _ _ (.one_right _)]
    refine pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le ?_
    rw [sub, smul_pow, ← Matrix.map_pow]; exact smul_eq_zero_of_right _ (Matrix.ext fun i l => z _ (nil g i l))⟩
  have := BoundarySplittingRank.rank_eq (ρ := ρ) (t := t) (s := x.ctr K) (δ := δ) hp fld ch pg ((QuotientGroup.mk' _).comp weilToGalois.toMonoidHom)
    (fun n _ _ ρ e => by
      obtain ⟨S, a, b⟩ := H x cl n ρ fun w m => by simp [e w ((QuotientGroup.eq_one_iff _).2 (ker m)), hδ]
      exact b ▸ cut _ _ _ _ a)
    (QuotientGroup.lift _ τ le_rfl) fun w => show _ = _ • τ (weilToGalois w) by simp [τ, hδ, hu, e, smul_smul]
  rw [one, ← Nat.cast_mul] at this
  rw [Module.finrank_eq_of_rank_eq this, ← BoundarySplittingRank.two_card K t]; ring

end ArtinAllFields.EF.MC.CohomologyPosition
