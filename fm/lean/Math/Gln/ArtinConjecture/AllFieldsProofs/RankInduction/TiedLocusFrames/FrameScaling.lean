import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TiedLocusFrames.DiagonalElements
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TiedLocusFrames.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.TiedLocalLift
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient Matrix TrivSqZeroExt Fr

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {k b : ℕ}

theorem dual_one_sub_mul {B : Type} [CommRing B] (s : B) : ((1 : DualNumber B) - inr s) * (1 + inr s) = 1 := by
  have := inr_mul_inr (R := B) s s
  linear_combination -this

theorem snd_key {B : Type} [CommRing B] (a s : B) (m : ℕ) :
    ((inl a : DualNumber B) * (1 + inr s) ^ m).snd = (m : B) * s * a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hf : ((inl a : DualNumber B) * (1 + inr s) ^ m).fst = a := by simp [fst_pow]
    rw [pow_succ, ← mul_assoc, snd_mul, ih, hf]
    simp
    ring

set_option maxHeartbeats 1600000 in
theorem frame_fix {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ k)
    {d : 𝒰 O D.K (k + k + 1) →ₗ[O] 𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S)}
    (hd : d ∈ Tan (mkₐ O ((tied₀ D b k).locus 𝔶 S)) ((tied₀ D b k).locus 𝔶 S))
    {ψ : D.K.G → 𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S)}
    {s : WildPrime D.K → 𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S)}
    (e : (uS O D.K k).map (d ∘ subMap O _ _ (k + 1) k) =
      { ((uS O D.K k).map (mkₐ O ((tied₀ D b k).locus 𝔶 S) ∘ subMap O _ _ (k + 1) k)).tw ψ with
        j := fun v => scalarTwistElement (s v) (((uS O D.K k).map (mkₐ O ((tied₀ D b k).locus 𝔶 S) ∘ subMap O _ _ (k + 1) k)).j v) }) :
    ∃ d' ∈ Tan (mkₐ O ((tied₀ D b k).locus 𝔶 S)) ((tied₀ D b k).locus 𝔶 S),
      (∀ r, d' (subMap O _ _ 0 k r) = d (subMap O _ _ 0 k r)) ∧
      (uS O D.K k).map (d' ∘ subMap O _ _ (k + 1) k) =
        ((uS O D.K k).map (mkₐ O ((tied₀ D b k).locus 𝔶 S) ∘ subMap O _ _ (k + 1) k)).tw ψ := by
  have hat : (tied₀ D b k).At 𝔶 := U.at_of_std (std_tied₀ h)
  have Nn := U.nice hat
  haveI := Nn.prime
  haveI := U.isCompleteNoetherianLocal_locus hat
  haveI hloc : IsLocalHom (mkₐ O ((tied₀ D b k).locus 𝔶 S)) := Summands₂.mk_local Nn.prime.ne_top
  have hall : (tied₀ D b k).all O (k + k + 1) S ≤ ((tied₀ D b k).locus 𝔶 S) := Nn.ge
  have hsols : sols O (k + k + 1) S ≤ ((tied₀ D b k).locus 𝔶 S) := le_sup_left.trans hall
  let P : Sol D.K (k + k + 1) (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S)) := (uS O D.K (k + k + 1)).map (mkₐ O ((tied₀ D b k).locus 𝔶 S))
  have hP : IsSol S P := (sols_le_ker (mkₐ O ((tied₀ D b k).locus 𝔶 S))).1 fun r hr =>
    RingHom.mem_ker.2 (by rw [mkₐ_eq_mk, eq_zero_iff_mem]; exact hsols hr)
  have hPb : (tied₀ D b k).ideal O P.toLoc = ⊥ := by
    rw [show P.toLoc = (uS O D.K (k + k + 1)).toLoc.map (mkₐ O ((tied₀ D b k).locus 𝔶 S)) from rfl, ← Cond.map_ideal]
    exact (Ideal.map_eq_bot_iff_le_ker _).2 fun x hx =>
      RingHom.mem_ker.2 (by rw [mkₐ_eq_mk, eq_zero_iff_mem]; exact hall (Submodule.mem_sup_right hx))
  haveI : IsCNL (DualNumber (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S))) := FlaggedLoci.isCNL_dualNumber
  haveI : IsLocalRing (DualNumber (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S))) := IsCNL.isLocalRing
  let ι : (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S)) →ₐ[O] DualNumber (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S)) := inlAlgHom O _ _
  haveI hι : IsLocalHom ι := ⟨fun _ u => isUnit_iff_isUnit_fst.1 u⟩
  haveI hι' : IsLocalHom (ι : (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S)) →+* DualNumber (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S))) := ⟨fun _ u => isUnit_iff_isUnit_fst.1 u⟩
  let Q := P.map ι
  have hQ : IsSol S Q := hP.map (ι : (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S)) →+* DualNumber (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S)))
  have HQ : ∀ r, (tied₀ D b k).Eqn O Q.toLoc r → r = 0 := fun r hr => by
    have : r ∈ (tied₀ D b k).ideal O Q.toLoc := Ideal.subset_span hr
    rw [show Q.toLoc = P.toLoc.map ι from rfl, ← Cond.map_ideal, hPb, Ideal.map_bot] at this
    exact (Submodule.mem_bot _).1 this
  let dd : WildPrime D.K → Fin ((k + k + 1) + 1) → DualNumber (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S)) := fun v i => if k < i.1 then 1 + inr (s v) else 1
  let dd' : WildPrime D.K → Fin ((k + k + 1) + 1) → DualNumber (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S)) := fun v i => if k < i.1 then 1 - inr (s v) else 1
  have H1 : ∀ v, dd' v * dd v = 1 := fun v => funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, dd, dd']
    split_ifs
    · exact dual_one_sub_mul _
    · exact one_mul 1
  have hbl : ∀ v (i l : Fin ((k + k + 1) + 1)), (k < i.1 ↔ k < l.1) → dd' v i * dd v l = 1 := fun v i l hil => by
    simp only [dd, dd']
    by_cases hi : k < i.1
    · rw [if_pos hi, if_pos (hil.1 hi)]; exact dual_one_sub_mul _
    · rw [if_neg hi, if_neg (fun hl => hi (hil.2 hl)), one_mul]
  let P' := frame Q dd dd'
  have hP' : IsSol S P' := isSol_frame hQ dd dd' H1
  have hk2 : (k + k + 1) / 2 = k := by omega
  have HP' : ∀ r, (tied₀ D b k).Eqn O P'.toLoc r → r = 0 := eqn_frame dd dd' H1 (fun v _ i l => by
      have hi := i.2; have hl := l.2
      refine ⟨hbl v _ _ ?_, hbl v _ _ ?_⟩
      · rw [Summands₂.sh_val (by omega) i, Summands₂.sh_val (by omega) l]; omega
      · rw [Summands₂.sh_val (by omega) i, Summands₂.sh_val (by omega) l]; omega) HQ
  let fs : DualNumber (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S)) →ₐ[O] (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S)) := fstHom O _ _
  have hfd : ∀ v i, fs (dd v i) = 1 := fun v i => by simp only [dd]; split_ifs <;> simp [fs]
  have hfd' : ∀ v i, fs (dd' v i) = 1 := fun v i => by simp only [dd']; split_ifs <;> simp [fs]
  have hfm : ∀ (d₀ : WildPrime D.K → Fin ((k + k + 1) + 1) → DualNumber (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S))), (∀ v i, fs (d₀ v i) = 1) → ∀ v j,
      fs (minor Q.t j (diagonal (d₀ v))) = 1 := fun d₀ h₀ v j => by
    rw [minor_diag, map_prod]; exact Finset.prod_eq_one fun i _ => h₀ v i
  have hPf : P'.map fs = P := by
    refine Sol.ext rfl rfl rfl (funext₂ fun v g => El.ext ?_ (funext fun j => ?_)) rfl rfl
      (funext fun v => El.ext ?_ (funext fun j => ?_))
    · ext i l
      show fs (((frame Q dd dd').c v g).y i l) = _
      rw [frame_c_y, map_mul, map_mul, hfd, hfd', one_mul, mul_one]; rfl
    · show fs (((frame Q dd dd').c v g).e j) = _
      rw [frame_c_e, map_mul, map_mul, hfm dd hfd, hfm dd' hfd', one_mul, mul_one]; rfl
    · ext i l
      show fs (((frame Q dd dd').j v).y i l) = _
      rw [frame_j_y, map_mul, hfd, mul_one]; rfl
    · show fs (((frame Q dd dd').j v).e j) = _
      rw [frame_j_e, map_mul, hfm dd hfd, mul_one]; rfl
  have hco : ∀ a, P'.co a ∈ maximalIdeal (DualNumber (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S))) := fun a => by
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_fst]
    have h1 : (P'.co a).fst = P.co a := by
      rw [← hPf, Summands₂.co_map]; rfl
    rw [h1, show P.co a = mkₐ O ((tied₀ D b k).locus 𝔶 S) ((uS O D.K (k + k + 1)).co a) from Summands₂.co_map _ _ _]
    exact fun u => (Summands₂.universalSolution_coord_mem a) (IsUnit.of_map _ _ u)
  haveI : IsLocalHom (ι.comp (mkₐ O ((tied₀ D b k).locus 𝔶 S))) := Rep.local_comp ι (mkₐ O ((tied₀ D b k).locus 𝔶 S))
  haveI : AnalyticLocalRing O (DualNumber (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S))) := FlaggedLoci.analyticLocalRing_of_isLocalHom (ι.comp (mkₐ O ((tied₀ D b k).locus 𝔶 S)))
  haveI : AnalyticLocalRing O (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S)) := FlaggedLoci.analyticLocalRing_of_isLocalHom (mkₐ O ((tied₀ D b k).locus 𝔶 S))
  let Φ : 𝒰 O D.K (k + k + 1) →ₐ[O] (DualNumber (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S))) := P'.hom O
  have hΦ : (uS O D.K (k + k + 1)).map Φ = P' := Sol.map_hom hco
  have hΦX : ∀ a, Φ (Ser.X O a) = P'.co a := fun a => by
    rw [← Summands₂.universalSolution_coord_eq_X, ← hΦ, Summands₂.co_map]
  haveI hΦl : IsLocalHom Φ := (Ser.isLocalHom_iff Φ).2 fun a => by rw [hΦX]; exact hco a
  haveI : IsLocalHom fs := ⟨fun _ u => isUnit_iff_isUnit_fst.2 u⟩
  haveI : IsLocalHom (fs.comp Φ) := Rep.local_comp fs Φ
  have hfΦ : ∀ r, (Φ r).fst = mkₐ O ((tied₀ D b k).locus 𝔶 S) r := by
    have : fs.comp Φ = mkₐ O ((tied₀ D b k).locus 𝔶 S) := Ser.hom_ext _ _ fun a => by
      rw [AlgHom.comp_apply, hΦX, ← Summands₂.universalSolution_coord_eq_X, ← Summands₂.co_map, ← Summands₂.co_map, hPf]
    exact fun r => congrArg (fun f : 𝒰 O D.K (k + k + 1) →ₐ[O] (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S)) => f r) this
  let M : 𝒰 O D.K (k + k + 1) →ₗ[O] (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S)) :=
    { toFun := fun r => (Φ r).snd
      map_add' := fun a c => by rw [map_add, snd_add]
      map_smul' := fun c r => by rw [map_smul, snd_smul]; rfl }
  have hMa : ∀ r, M r = (Φ r).snd := fun r => rfl
  have hM1 : ∀ a c, M (a * c) = mkₐ O ((tied₀ D b k).locus 𝔶 S) a * M c + mkₐ O ((tied₀ D b k).locus 𝔶 S) c * M a := fun a c => by
    rw [hMa, hMa, hMa, map_mul, snd_mul, hfΦ, hfΦ, smul_eq_mul, op_smul_eq_mul]; ring
  have hallΦ : (tied₀ D b k).all O (k + k + 1) S ≤ RingHom.ker Φ := by
    refine sup_le ((sols_le_ker Φ).2 (hΦ ▸ hP')) ?_
    refine (Ideal.map_eq_bot_iff_le_ker _).1 ?_
    rw [Cond.map_ideal, show (uS O D.K (k + k + 1)).toLoc.map Φ = P'.toLoc from congrArg Sol.toLoc hΦ]
    exact Ideal.span_eq_bot.2 fun r hr => HP' r hr
  have hker : ((tied₀ D b k).locus 𝔶 S) ≤ RingHom.ker Φ := by
    have esat := U.sat_eq hat ⟨Nn.prime, le_rfl, Nn.le, Nn.avoids⟩
    intro r₀ hr₀
    rw [← esat] at hr₀
    refine (Ideal.span_le.2 ?_ : sat _ _ ≤ RingHom.ker Φ) hr₀
    rintro r ⟨u, hu, hur⟩
    have h0 : Φ u * Φ r = 0 := by rw [← map_mul]; exact hallΦ hur
    have hu0 : (Φ u).fst ≠ 0 := by rw [hfΦ, mkₐ_eq_mk, Ne, eq_zero_iff_mem]; exact hu
    have f0 := congrArg fst h0
    have s0 := congrArg snd h0
    rw [fst_mul, fst_zero] at f0
    rw [snd_mul, snd_zero, smul_eq_mul, op_smul_eq_mul] at s0
    have hr1 : (Φ r).fst = 0 := (mul_eq_zero.1 f0).resolve_left hu0
    rw [hr1, mul_zero, add_zero] at s0
    have hr2 : (Φ r).snd = 0 := (mul_eq_zero.1 s0).resolve_left hu0
    exact RingHom.mem_ker.2 (TrivSqZeroExt.ext hr1 hr2)
  have hM : M ∈ Tan (mkₐ O ((tied₀ D b k).locus 𝔶 S)) ((tied₀ D b k).locus 𝔶 S) := ⟨hM1, fun r hr => by
    rw [hMa, RingHom.mem_ker.1 (hker hr)]; rfl⟩
  have hsub : ∀ c, c + k ≤ (k + k + 1) → (uS O D.K k).map (Φ ∘ subMap O D.K (k + k + 1) c k) = P'.sub c k := fun c hc => by
    calc (uS O D.K k).map (Φ ∘ subMap O D.K (k + k + 1) c k) = ((uS O D.K k).map (subMap O D.K (k + k + 1) c k)).map Φ := rfl
      _ = ((uS O D.K (k + k + 1)).sub c k).map Φ := by rw [map_subMap hc]
      _ = ((uS O D.K (k + k + 1)).map Φ).sub c k := Summands₂.sub_map Φ _
      _ = P'.sub c k := by rw [hΦ]
  have hsubP : ∀ c, c + k ≤ (k + k + 1) → (uS O D.K k).map (mkₐ O ((tied₀ D b k).locus 𝔶 S) ∘ subMap O D.K (k + k + 1) c k) = P.sub c k := fun c hc => by
    calc (uS O D.K k).map (mkₐ O ((tied₀ D b k).locus 𝔶 S) ∘ subMap O D.K (k + k + 1) c k) = ((uS O D.K k).map (subMap O D.K (k + k + 1) c k)).map (mkₐ O ((tied₀ D b k).locus 𝔶 S)) := rfl
      _ = ((uS O D.K (k + k + 1)).sub c k).map (mkₐ O ((tied₀ D b k).locus 𝔶 S)) := by rw [map_subMap hc]
      _ = P.sub c k := Summands₂.sub_map (mkₐ O ((tied₀ D b k).locus 𝔶 S)) _
  have hQs : ∀ c, (P.sub c k).map ι = Q.sub c k := fun c => Summands₂.sub_map ι P
  have h1 : ∀ v (i : Fin ((k + k + 1) + 1)), i.1 ≤ k → dd v i = 1 := fun v i hi => if_neg (by omega)
  have h1' : ∀ v (i : Fin ((k + k + 1) + 1)), i.1 ≤ k → dd' v i = 1 := fun v i hi => if_neg (by omega)
  have hfirst : ∀ r, Φ (subMap O D.K (k + k + 1) 0 k r) = ι (mkₐ O ((tied₀ D b k).locus 𝔶 S) (subMap O D.K (k + k + 1) 0 k r)) := by
    haveI : IsLocalHom ((mkₐ O ((tied₀ D b k).locus 𝔶 S)).comp (subMap O D.K (k + k + 1) 0 k)) := Rep.local_comp _ _
    haveI : IsLocalHom (Φ.comp (subMap O D.K (k + k + 1) 0 k)) := Rep.local_comp _ _
    haveI : IsLocalHom (ι.comp ((mkₐ O ((tied₀ D b k).locus 𝔶 S)).comp (subMap O D.K (k + k + 1) 0 k))) := Rep.local_comp _ _
    have : Φ.comp (subMap O D.K (k + k + 1) 0 k) = ι.comp ((mkₐ O ((tied₀ D b k).locus 𝔶 S)).comp (subMap O D.K (k + k + 1) 0 k)) := by
      rw [← Sol.hom_map (Φ.comp (subMap O D.K (k + k + 1) 0 k)), ← Sol.hom_map (ι.comp ((mkₐ O ((tied₀ D b k).locus 𝔶 S)).comp (subMap O D.K (k + k + 1) 0 k)))]
      congr 1
      refine (hsub 0 (by omega)).trans ((sub_first Q dd dd' H1 h1 h1').trans ?_)
      rw [← hQs, ← hsubP 0 (by omega)]; rfl
    exact fun r => congrArg (fun f : 𝒰 O D.K k →ₐ[O] (DualNumber (𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S))) => f r) this
  have hc2 : k + 1 + k ≤ (k + k + 1) := by omega
  have hsec : P'.sub (k + 1) k = { Q.sub (k + 1) k with j := fun v => submatrixElement (k + 1) k Q.t (P'.j v) } :=
    Sol.ext rfl rfl rfl (funext₂ fun v g => submatrixElement_frame_c Q dd dd' H1 hc2
      (fun v i l hi _ hl _ => hbl v i l ⟨fun _ => by omega, fun _ => by omega⟩)
      (fun v g => by rw [Summands₂.orderMinor_eq_one_of_not_lt (by omega), Summands₂.orderMinor_eq_one_of_not_lt (by omega)]) v g) rfl rfl rfl
  have hjy : ∀ v (i l : Fin (k + 1)), (submatrixElement (k + 1) k Q.t (P'.j v)).y i l =
      inl ((P.j v).y (sh (k + 1) i) (sh (k + 1) l)) * (1 + inr (s v)) := fun v i l => by
    rw [Summands₂.submatrixElement_y]
    show (P'.j v).y (sh (k + 1) i) (sh (k + 1) l) = _
    rw [frame_j_y]
    rw [show dd v (sh (k + 1) l) = 1 + inr (s v) from if_pos (by rw [Summands₂.sh_val hc2]; omega)]; rfl
  have hje : ∀ v (j : Fin k), (submatrixElement (k + 1) k Q.t (P'.j v)).e j =
      inl ((P.j v).e (Summands₂.ed hc2 j)) * (1 + inr (s v)) ^ (k - j.1) := fun v j => by
    rw [Summands₂.submatrixElement_e, Summands₂.blockParameter_eq hc2, Summands₂.orderMinor_eq_one_of_not_lt (by omega), Ring.inverse_one, mul_one, frame_j_e, minor_diag]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => 1 + inr (s v)) (fun i _ => if_pos (by
      have := i.2; simp only [Summands₂.ed_val_eq_add] at this; omega)), Finset.prod_const, Finset.card_univ, Summands₂.HasDerivationWeight.card]
    congr 1; simp only [Summands₂.ed_val_eq_add]; omega
  refine ⟨d - M, Submodule.sub_mem _ hd hM, fun r => ?_, ?_⟩
  · rw [LinearMap.sub_apply, hMa, hfirst]; exact sub_zero _
  · have hY : (uS O D.K k).map (M ∘ subMap O D.K (k + k + 1) (k + 1) k) = (P'.sub (k + 1) k).map snd := by
      rw [← hsub (k + 1) hc2]; rfl
    rw [show (uS O D.K k).map (⇑(d - M) ∘ subMap O D.K (k + k + 1) (k + 1) k) =
      solSub ((uS O D.K k).map (d ∘ subMap O D.K (k + k + 1) (k + 1) k)) ((uS O D.K k).map (M ∘ subMap O D.K (k + k + 1) (k + 1) k)) from rfl,
      e, hY, hsec, ← hQs, hsubP (k + 1) hc2]
    refine Sol.ext ?_ (funext₃ fun v g i => ?_) (funext fun j => ?_) (funext₂ fun v g => El.ext ?_ ?_) (funext fun g => El.ext ?_ ?_)
      (funext₂ fun v i => ?_) (funext fun v => El.ext ?_ (funext fun j => ?_))
    all_goals try (ext i l)
    all_goals try (funext j)
    all_goals try (simp [solSub, Sol.tw, Par.tw, scalarTwistElement, twChart, ι]; done)
    · show (scalarTwistElement (s v) ((P.sub (k + 1) k).j v)).y i l - snd ((submatrixElement (k + 1) k Q.t (P'.j v)).y i l) = (0 : Mat k _) i l
      rw [hjy]
      simp [scalarTwistElement, Sol.sub, Summands₂.submatrixElement_y]
      ring
    · show (scalarTwistElement (s v) ((P.sub (k + 1) k).j v)).e j - snd ((submatrixElement (k + 1) k Q.t (P'.j v)).e j) = (0 : Fin k → _) j
      rw [hje, snd_key]
      simp only [scalarTwistElement, Sol.sub]
      rw [Summands₂.submatrixElement_e, Summands₂.blockParameter_eq hc2, Summands₂.orderMinor_eq_one_of_not_lt (by omega), Ring.inverse_one, mul_one, Pi.zero_apply]
      ring

end ArtinAllFieldsProofs.TiedLocalLift
