import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.SpecialPoint
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Base
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.Sh
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
open Sheet hiding IsCoord ev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S : F.Lev} {n k N : ℕ} {j : Fin (n + 1)} {R : Type} [CommRing R] [IsLocalRing R] {σ : Spot Th S j} (P : Th.ComplexesTheorems) (e : σ.Seed)

theorem seed_res {b} : residue _ (e.ψ (σ.π b)) = 0 ↔ e.φ b ∈ maximalIdeal e.X := by
  rw [residue_eq_zero_iff, ← e.comm, FlagBlowupChart.map_mem_max e.onto]

theorem spot_L {f : σ.B →+* R} (h : S.Near (σ.δ.map f)) :
    σ.θ.L ((σ.δ.map f).pull (head S (j + 1 + 1) _)) = mapCoeff _ f (σ.θ.L (σ.δ.pull (head S (j + 1 + 1) _))) :=
  L_head σ.θ (spot_near σ) (near_head h (by omega)) le_rfl

theorem spot_le (f : σ.B →+* R) : (((σ.δ.map f).pull (head S (j + 1 + 1) _)).pull (S.trunc _)).centre ≤ (σ.δ.pull (head S (j + 1) _)).centre := by
  rw [head_trunc, Pt.map_pull]; exact Pt.centre_map_le ..

theorem seed_factor : ∃ L L' c c', σ.eis.L = σ.π L ∧ σ.eis.L' = σ.π L' ∧ IsUnit (e.φ c) ∧
    L - c * rat σ.δ j.castSucc j.succ S.zeta ∈ ⨆ i, (S.GlobalCharacterIdeal O i).map σ.δ ∧
    L' - (c' * rat σ.δ j.castSucc j.succ S.zeta + (c + F.q * c') * rat σ.δ j.castSucc j.succ S.zeta') ∈ ⨆ i, (S.GlobalCharacterIdeal O i).map σ.δ := by
  have := (spot_near σ).pComplete
  have l : j.1 + 1 + 1 ≤ n + 2 := by omega
  obtain ⟨c, h, u⟩ : ∃ c, σ.θ.L (σ.δ.pull (head S (j + 1 + 1) _)) - c * (rat σ.δ j.castSucc j.succ).taylor S.zeta ∈
      (⨆ i, (S.GlobalCharacterIdeal O i).map σ.δ).map (algebraMap σ.B _) ∧ IsUnit (e.φ.comp (aug σ.B S.LevelClassGroup).toRingHom c) := by
    obtain ⟨c, hc⟩ := σ.katz.reduce S (.refl S)
    have h := hc (((σ.δ.pull (head S (j + 1 + 1) _)).germ S.LevelClassGroup).pull (S.divTw S _))
      (by rw [divTw_fst, head_trunc]; exact BoundedMeasures.over_iwasawa ((spot_near σ).over le_rfl) _)
    simp only [divTw_mulTw, rat_head σ.δ l] at h
    rw [divTw_fst, map_pt, Fin.prod_univ_castSucc, ← mul_assoc] at h
    refine ⟨_, Ideal.map_mono ?_ h, ?_⟩
    · simp only [Ideal.map_iSup, map_globalCharacterIdeal_trunc, map_IU_pull_eq_castLE σ.δ l]
      exact iSup_comp_le (fun i => (S.GlobalCharacterIdeal O i).map σ.δ) _
    rw [RingHom.map_mul, map_prod]
    refine ((c.isUnit.map _).map _).mul (IsUnit.prod_iff.2 fun i _ => ?_)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Pt.aug_taylor]
    obtain ⟨_, -, -, uq⟩ := e.sheet.on.near.seed.seed j.succ j.succ_pos
    exact not_not.1 fun m => i.2.ne (congrArg Fin.val ((uq (i.castSucc.castSucc.castLE l) (Nat.lt_succ_of_lt i.2) m).trans
      (uq j.castSucc Fin.castSucc_lt_succ (e.chain _ _ rfl)).symm))
  refine ⟨_, _, aug σ.B _ c, S.int c F.dε, σ.L_eq, σ.L'_eq, u, ?_, ?_⟩
  · simpa only [map_mul, Pt.aug_taylor] using Ideal.Quotient.eq.1 (aug_congr h)
  · simpa only [int_dε_mul, Pt.aug_taylor, apply_zetaMul isFn_dε] using Ideal.Quotient.eq.1 (int_congr h isFn_dε)

include P

theorem eis_ideal [IsNoetherianRing R] {f : σ.B →+* R} (h : S.Near (σ.δ.map f)) (chain : S.IsChain (S.ratios (σ.δ.map f).centre)) :
    ((Ideal.span {σ.eis.L, σ.eis.L'}).comap σ.π).map f = (σ.I ⊔ σ.subsequentParameterIdeal).map f ⊔ Th.sheet (σ.δ.map f) := eq_of_forall_ge_iff fun K => by
  have := (spot_near σ).pComplete
  have := h.pComplete
  have k : (RingHom.ker σ.π).map f = lowIdeal Th j (σ.δ.map f) ⊔ links j (σ.δ.map f) := by
    rw [σ.ker, lowIdeal, Ideal.map_sup, Ideal.map_sup, ← (P.atLevel σ.large j).sheet_map _ f (spot_near σ) (near_head h (by omega))]
    simp only [Ideal.map_iSup, Ideal.map_map]; rfl
  have I : (σ.I ⊔ σ.subsequentParameterIdeal).map f ≤ K ↔ ∀ i ≥ j.succ, (S.GlobalCharacterIdeal O i).map (σ.δ.map f) ≤ K := by
    simp only [Spot.I, Spot.subsequentParameterIdeal, Ideal.map_sup, Ideal.map_iSup, sup_le_iff, iSup_le_iff, map_pt]
    exact ⟨fun H i h => (eq_or_lt_of_le h).elim (· ▸ H.1) (H.2 i), fun H => ⟨H _ le_rfl, fun i h => H i h.le⟩⟩
  have s := sheet_le_iff P σ.large h chain σ.katz ((σ.δ.pull (head S (j + 1) _)).centre_map_le f) (K := K)
  rw [spot_L h, aug_mapCoeff, ← map_int _ isFn_dε] at s
  rw [σ.L_eq, σ.L'_eq, ← Set.image_pair, ← Ideal.map_span, Ideal.comap_map_of_surjective' _ σ.onto, Ideal.map_sup, sup_le_iff, sup_le_iff, I, k,
    Ideal.map_span, Set.image_pair, pair_le, and_comm]
  exact ⟨fun H => have i := (low_le.1 H.1).2.2.1; ⟨i, (s i).2 H⟩, fun H => (s H.1).1 H.2⟩

theorem seed_flat : ∃ g : σ.Λ ⧸ Ideal.span {σ.eis.L, σ.eis.L'} →+* e.D, g.comp (Ideal.Quotient.mk _) = e.ψ ∧ g.Flat := by
  have : FFinite p σ.B := .of_completeNoetherianLocal _ _
  obtain ⟨R, _, _, f, g, c, flat, -, eq, su, ker⟩ := sheet_chart P σ.large σ.stalk.flat σ.stalk.etale e.sheet
  have := c.noetherian
  have := IsLocalHom.of_surjective g su
  obtain ⟨k, hk, fl⟩ := flat_base flat (q := (Ideal.Quotient.mk (Ideal.span {σ.eis.L, σ.eis.L'})).comp σ.π) (r := e.ρ.comp g)
    (Ideal.Quotient.mk_surjective.comp σ.onto) (e.onto.comp su) (by
      rw [← RingHom.comap_ker, Ideal.mk_ker, eis_ideal P c.near (by rw [← Pt.centre_map _ g, Pt.map_map, eq]; exact e.chain), ← RingHom.comap_ker, e.ker,
        ← eq, ← Ideal.map_map, Ideal.comap_map_of_surjective' _ su, ker])
  exact ⟨k, RingHom.ext (σ.onto.forall.2 fun b => (hk b).trans (by rw [← e.comm, ← eq]; rfl)), fl⟩

theorem seed_good : σ.eis.Good ((maximalIdeal e.D).comap e.ψ) := by
  have near := e.sheet.on.near
  have := near.pComplete
  have hp : (p : e.D) ∈ maximalIdeal _ := map_natCast e.ρ p ▸ (FlagBlowupChart.map_mem_max e.onto).2 (PComplete.mem_maximalIdeal p e.X)
  have := Sheet.IsCoord.charP_residue hp
  refine ⟨inferInstance, Ideal.span_le.2 (Set.insert_subset (Ideal.mem_comap.2 ?_) fun x m => Ideal.mem_comap.2 ?_), ?_⟩
  · rwa [σ.p_eq, map_natCast]
  · obtain ⟨g, hg, -⟩ := seed_flat P e
    rw [← hg, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span m), map_zero]; exact zero_mem _
  obtain ⟨L, L', c, c', eL, eL', u, h, h'⟩ := seed_factor e
  obtain ⟨_, -, link, uq⟩ := near.seed.seed j.succ j.succ_pos
  obtain rfl := uq j.castSucc Fin.castSucc_lt_succ (e.chain _ _ rfl)
  obtain ⟨z, hz⟩ : ∃ z, ((residue e.D).comp e.ψ).comp σ.π = z := ⟨_, rfl⟩
  have res {b} : z b = 0 ↔ e.φ b ∈ maximalIdeal e.X := hz ▸ seed_res e
  have zero {μ} : z (rat σ.δ j.castSucc j.succ μ) = 0 ↔ μ ∈ S.ratios (σ.δ.map e.φ).centre j.castSucc j.succ := res
  have q : z F.q = 0 := let ⟨k, h, eq⟩ := F.q_spec; by rw [map_natCast, eq, Nat.cast_pow, CharP.cast_eq_zero, zero_pow h.ne']
  have key (ξ) (hξ : ξ ∈ S.homs ℤ_[p]) : ∃ a, residue _ (e.ψ (σ.eis.dL a)) = z c * z (rat σ.δ j.castSucc j.succ (S.zetaMul ξ)) ∧
      residue _ (e.ψ (σ.eis.der a σ.eis.L')) =
        z c' * z (rat σ.δ j.castSucc j.succ (S.zetaMul ξ)) + z c * z (rat σ.δ j.castSucc j.succ (S.zetaMul (F.dε * ξ))) := by
    obtain ⟨f, rfl⟩ := exists_cls hξ
    obtain ⟨a, ha⟩ := exists_unit f (P.hypU σ.large)
    obtain ⟨D, t, eq⟩ : ∃ D, IsTwistingDerivation (j + 1) z D f σ.δ ∧ ∀ b, residue _ (e.ψ (σ.eis.der a (σ.π b))) = D b :=
      ⟨_, hz ▸ spot_tw σ ((residue e.D).comp e.ψ) ha, fun _ => rfl⟩
    have le : ⨆ i, (S.GlobalCharacterIdeal O i).map σ.δ ≤ firstOrderComap t.der ⊥ :=
      iSup_le fun i => t.map_IU_le_firstOrderComap (Ideal.map_le_of_le_comap fun μ m => res.2 (near.seed.eis_le (IU_le_eis_ideal i m)))
    obtain ⟨r, r'⟩ := t.rat_zeta (P.hypU σ.large) (a := j.castSucc) (c := j.succ) (Nat.lt_succ_self _) le_rfl
    use a
    simpa only [Eis.dL, eL, eL', eq, Ideal.mem_bot, t.der.sub, sub_eq_zero, t.der.add, t.der.mul, r, r', zero.2 link.zeta_mem, zero.2 link.zeta'_mem,
      z.map_add, z.map_mul, q, zero_mul, add_zero] using And.intro (le h).2 (le h').2
  obtain ⟨ξ, h₁, ξ', h₂, ne⟩ := link.exists_minor
  obtain ⟨a, a₁, a₂⟩ := key ξ h₁
  obtain ⟨b, b₁, b₂⟩ := key ξ' h₂
  refine ⟨a, b, fun m => ne (zero.1 (mul_left_cancel₀ (pow_ne_zero 2 fun k : z c = 0 => res.1 k u) ?_))⟩
  rw [Ideal.mem_comap, ← residue_eq_zero_iff] at m
  simp only [RingHom.map_sub, RingHom.map_mul, a₁, a₂, b₁, b₂] at m ⊢
  linear_combination m

theorem spot_der {f : σ.B →+* R} (h : S.Near (σ.δ.map f)) (a : S.U₀) :
    S.der (σ.θ.L ((σ.δ.map f).pull (head S (j + 1 + 1) _))) (S.kummerClass a) = f (S.der (σ.θ.L (σ.δ.pull (head S (j + 1 + 1) _))) (S.kummerClass a)) := by
  have := (spot_near σ).pComplete
  have := h.pComplete
  rw [spot_L h]; exact (map_int _ (isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU (P.hypU σ.large) a.2.1).1) f).symm

theorem seed_isUnit (a : S.U₀) : IsUnit (e.ψ (σ.eis.dL a)) ↔ S.IsChartUnit (σ.δ.map e.φ).centre j.succ a := by
  have near := e.sheet.on.near
  have l : j.1 + 1 + 1 ≤ n + 2 := by omega
  refine .trans ?_ ((P.isUnit_der_iff σ.large (near_head near l) σ.katz (spot_le _) a.2.1).trans (isT_head l))
  have m := (seed_good P e).le (Ideal.mem_of_dvd _ (p_dvd_dL_sub_der_kummerClass_of_hypU σ (P.hypU σ.large) a) (Ideal.subset_span (.inl (by rw [σ.p_eq]))))
  rw [Ideal.mem_comap, ← residue_eq_zero_iff, RingHom.map_sub, RingHom.map_sub, sub_eq_zero] at m
  rw [spot_der P near, ← residue_ne_zero_iff_isUnit, m, Ne, seed_res, notMem_maximalIdeal]

end ArtinAllFields.EisensteinContinuation₃.Sh
