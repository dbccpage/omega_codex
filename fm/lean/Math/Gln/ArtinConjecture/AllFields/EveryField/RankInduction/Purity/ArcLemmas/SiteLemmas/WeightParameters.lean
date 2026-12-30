import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.SiteLemmas.RegularSequences
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.SheetLemmas.SheetOverWeights
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.OrderingAction
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcSiteLemmas
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Ex.SheetLemmas
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {O W B : Type} [CommRing O] [IsScal p O] [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing B] {D : Setting p} {n : ℕ} {S : D.K.Lev}

theorem exists_der {𝔶 𝔭 : Ideal (𝒰 O D.K n)} (U : IsUnobstructed₃ 𝔶 S) (N : Nice (Cond.locus {} 𝔶 S) 𝔭 𝔶) [Algebra O B] [IsDomain B] [CharZero B] [IsCNL B] (f : 𝒰 O D.K n →ₐ[O] B) [IsLocalHom f]
    (ker : RingHom.ker f = 𝔭) (ν : ∀ w : WildPrime D.K, Dec w.1 →ₜ* Multiplicative ℤ_[p]) (i) : ∃ d ∈ Tan f (Cond.locus {} 𝔶 S),
      ∀ v g j k r, r - ((uT O D.K n).δ v g j - epow O g.1 k) ∈ rel₀ O n S → (d (data O _ n r) = 0 ↔ j = i → ν v g = 1) := by
  obtain ⟨u, hu, H⟩ := U.exists_tan (at_sheet U) N
  obtain ⟨d, hd, -, x⟩ := H f (N.ge.trans ker.ge) 0 (fun w g m => if m = i then algebraMap O B (padicIntHom p O (ν w g).toAdd) else 0)
    ⟨fun _ _ => rfl, fun w g g' => by ext m; simp [ite_add_ite], fun w m => by
      have := (FlaggedLoci.analyticLocalRing_of_isLocalHom f).loc
      split_ifs; exacts [(IsCont.padic IsScal.p_mem (padicIntHom p O) (continuous_toAdd.comp (ν w).continuous)).localHom (algebraMap O B), .const 0],
      fun w g m => by ext; simp [Pres.hom_tors _ m], fun _ _ _ a => (a rfl).elim, fun _ => False.elim⟩
  refine ⟨d, hd, fun v g j k r m => ?_⟩
  have un : IsUnit ((uS O D.K n).δ v g j) := by
    simpa [Sol.co, Loc.co, Par.co] using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem (Summands₂.universalSolution_coord_mem (O := O) (.loc (.par (.δ v g j)))))
  have e := hd.2 (data O _ n _) (Ex.SheetLemmas.rel₀_le U m)
  rw [map_sub, map_sub, sub_eq_zero] at e
  rw [e, data_wt, map_sub, epow, SerAux.tan_const hd, sub_zero, x, (un.map f).mul_left_eq_zero, mul_eq_zero_iff_left fun e => hu (ker.le e), ite_eq_right_iff]
  exact imp_congr_right fun _ => padic_zero ((algebraMap O B).comp (padicIntHom p O)) _

variable (𝔣 : Frame W n S)

theorem exists_wt (v g i h) : ∃ a, 𝔣.ι a - ((uT (OO W) D.K n).δ v g i - epow (OO W) g.1 h) ∈ rel₀ _ n S := by
  obtain ⟨e, he⟩ := Fr.frame_equiv 𝔣
  refine ⟨𝔣.δR v g i - e.symm (epow (OO W) g.1 h), ?_⟩
  rw [map_sub, he (e.symm _), e.apply_symm_apply, epow, epow, AlgHom.commutes, sub_sub_sub_cancel_right]; exact 𝔣.δ v g i

theorem map_wtsR_eq_map_relWt {f : 𝕋 (OO W) D.K n →+* B} (z : rel₀ _ n S ≤ RingHom.ker f) (𝔠) : (𝔣.weightIdeal₂ 𝔠).map (f.comp 𝔣.ι) = (relWt _ n 𝔠).map f := by
  refine le_antisymm (Ideal.map_le_of_le_comap fun a m => sup_le (z.trans (Ideal.ker_le_comap f)) (relWt _ n 𝔠).le_comap_map m) (Ideal.map_le_of_le_comap (Ideal.span_le.2 fun r m => ?_))
  obtain ⟨a, k⟩ : ∃ a, 𝔣.ι a - r ∈ rel₀ _ n S := by obtain ⟨v, g, i, h, -, -, rfl⟩ := m; exact exists_wt ..
  rw [SetLike.mem_coe, Ideal.mem_comap, ← (RingHom.sub_mem_ker_iff f).1 (z k)]
  exact Ideal.mem_map_of_mem (f.comp 𝔣.ι) (Ideal.mem_comap.2 ((Submodule.sub_mem_iff_left _ (Ideal.mem_sup_right (Ideal.subset_span m))).1 (Ideal.mem_sup_left k)))

abbrev toU : OO 𝔣.Λ →+* 𝒰 (OO W) D.K n := (data (OO W) D.K n).toRingHom.comp 𝔣.ι

theorem exists_list {𝔶 : Ideal (𝒰 (OO W) D.K n)} (U : IsUnobstructed₃ 𝔶 S) (𝔠) : ∃ l, 𝔣.weightIdeal₂ 𝔠 = .ofList l ∧ ∀ 𝔭, Nice (Cond.locus {} 𝔶 S) 𝔭 𝔶 → (p : 𝒰 (OO W) D.K n) ∉ 𝔭 →
    𝔣.weightIdeal₂ 𝔠 ≤ 𝔭.comap (toU 𝔣) → Along (Param 𝔭) (Cond.locus {} 𝔶 S) (l.map (toU 𝔣)) := by
  have : IsNoetherianRing (OO 𝔣.Λ) := inferInstanceAs (IsNoetherianRing (UltraRing (UltraRing 𝔣.Λ)))
  choose r γ hγ using exists_inert (D := D)
  let X := Σ v, Fin (r v) × {i : Fin (n + 1) // (𝔠.wt v i).isSome}
  choose y hy using fun x : X => exists_wt 𝔣 x.1 (γ _ x.2.1) x.2.2 (Option.get _ x.2.2.2)
  obtain ⟨l, nd, all⟩ := Finite.exists_univ_list X
  obtain ⟨κ, ret, z, wt⟩ := 𝔣.exists_retr
  replace ret : LeftInverse κ 𝔣.ι := RingHom.congr_fun ret
  have ey (x) := (ret _).symm.trans ((RingHom.sub_mem_ker_iff κ).1 (z (hy x)))
  have mem (x) : y x ∈ 𝔣.weightIdeal₂ 𝔠 := by
    rw [ey, ← wt]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, _, _, _, (Option.some_get x.2.2.2).symm, (hγ _).mem _, rfl⟩)
  refine ⟨l.map y, le_antisymm ((wt 𝔠).ge.trans (Ideal.map_le_of_le_comap (Ideal.span_le.2 ?_))) (Ideal.span_le.2 (List.forall_mem_map.2 fun x _ => mem x)), fun 𝔭 N ch le => ?_⟩
  · rintro _ ⟨v, g, i, k, w, m, rfl⟩
    refine (hγ v).wt_mem m _ (isNoetherianRing_of_ringEquiv _ (RingEquiv.ofBijective _ ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective ret.surjective⟩).symm)
      (z.trans (Ideal.ker_le_comap _)) fun a => Ideal.mem_comap.2 (Ideal.subset_span (List.mem_map.2 ⟨⟨v, a, i, by rw [w]; rfl⟩, all _, ?_⟩))
    simp only [ey, w, Option.get_some]
  have q := N.prime
  have := U.isCompleteNoetherianLocal_locus (at_sheet U)
  obtain ⟨C, _, _, _, _, _, f, _, ker⟩ : ∃ (C : Type) (_ : CommRing C) (_ : Algebra (OO W) C) (_ : IsDomain C) (_ : CharZero C) (_ : IsCNL C) (f : 𝒰 (OO W) D.K n →ₐ[OO W] C),
      IsLocalHom f ∧ RingHom.ker f = 𝔭 := ⟨_ ⧸ 𝔭, _, _, inferInstance, Ex.SheetLemmas.charZero q ch, Smo.isCompleteNoetherianLocal_quotient_of_le N.ge le_rfl q, Ideal.Quotient.mkₐ (OO W) _, FlaggedLoci.local_mk _, Ideal.mk_ker⟩
  have ex (x : X) : ∃ d ∈ Tan f (Cond.locus {} 𝔶 S), d (toU 𝔣 (y x)) ≠ 0 ∧ ∀ k ≠ x, d (toU 𝔣 (y k)) = 0 := by
    obtain ⟨v, a, i⟩ := x
    obtain ⟨ν, hν⟩ := (hγ v).dual a
    obtain ⟨d, hd, e⟩ := exists_der U N f ker (Pi.mulSingle v ν) i
    refine ⟨d, hd, (e _ _ _ _ _ (hy ⟨v, a, i⟩)).not.2 (by simp [hν]), fun ⟨w, b, j⟩ x => (e _ _ _ _ _ (hy ⟨w, b, j⟩)).2 fun e => ?_⟩
    rcases eq_or_ne w v with rfl | ne
    · obtain rfl : j = i := Subtype.ext e
      simpa using (hν b).2 fun e => x (by rw [e])
    · simp [ne]
  choose d hd ne off using ex
  rw [List.map_map, ← (Cond.locus {} 𝔶 S).span_eq]
  exact along_of_der (g := f.toRingHom) ker _ (fun x => (d x).toAddMonoidHom) (fun x => (hd x).1) (fun x => le (mem x)) ne off nd _ fun x _ a m => ⟨N.ge m, (hd x).2 a m⟩

theorem param_w (P : Ideal (𝕋 (OO W) D.K n)) [P.IsPrime] (m : 𝔣.ι 𝔣.wInLimitRing ∈ P) : Param (P.comap 𝔣.ι) ⊥ 𝔣.wInLimitRing := by
  obtain ⟨d, hd, e⟩ := Ser.exists_tan (.id (OO W) (𝕋 (OO W) D.K n)) fun _ => 1
  have one : d (𝔣.ι 𝔣.wInLimitRing) = 1 := by rw [𝔣.iota_wR]; exact e _
  exact (along_comap (l := [𝔣.wInLimitRing]) ⟨param_of_der (Ideal.mk_ker (I := P)) ((Ideal.Quotient.mk P).toAddMonoidHom.comp d.toAddMonoidHom) (fun a b => by simp [hd.1]) (S := ∅)
    (fun _ => False.elim) m (by simp [one]), trivial⟩ (Ideal.map_bot.le.trans bot_le)).1

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcSiteLemmas
