import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.SpecialPointModules.KatzMeasureLevel
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.Fubini
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.SpecialPointModules.LowestModuleIdeal
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.Tower
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Values
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.SheetModuleAgreement.Copy
open ArtinAllFields.CyclicPatchedModules.S1
open ArtinAllFields ArtinAllFields.CyclicPatchedModules CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : EisensteinContinuation₃.Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

abbrev eisAt (a : At Pa σ 𝔤 c) (i : ℕ) : Ideal a.R :=
  (eisFrom S i O (j + 1)).map ((σ.δ.map a.f).pull (EisensteinContinuation₃.head S i _))

theorem emb_mem_eisAt (a : At Pa σ 𝔤 c) {i : ℕ} (hi : i ≤ n + 2) (q : Fin i) (hq : j.1 + 1 ≤ q.1) {x : S.H} (hx : x ∈ S.U) :
    a.f (σ.δ.chr (S.emb (q.castLE hi) x)) - 1 ∈ eisAt a i := by
  have m : of O (S.emb q x) - 1 ∈ eisFrom S i O (j + 1) :=
    Ideal.mem_sup_right (Ideal.mem_iSup_of_mem q (Ideal.mem_iSup_of_mem hq (Ideal.subset_span ⟨_, ⟨x, hx, rfl⟩, rfl⟩)))
  have := Ideal.mem_map_of_mem ((σ.δ.map a.f).pull (EisensteinContinuation₃.head S i _)) m
  rw [map_sub, map_one] at this
  convert this using 2
  simp [Pt.pull, Pt.coe_chr, MovedPoints.head_emb hi]; rfl

theorem T_first_le (H : Pa.Imports) (a : At Pa σ 𝔤 c) (e : ℕ → Bool) {i : Fin (n + 1)} (lt : j < i) :
    a.T e (j + 1) ≤ a.T e (i + 1) ⊔ eisAt a (i + 1) := by
  have lt' : j.1 < i.1 := lt
  have key : ∀ d : ℕ, j.1 + 1 + d ≤ i.1 + 1 → a.T e (j + 1) ≤ a.T e (j + 1 + d) ⊔ eisAt a (i + 1) := by
    intro d
    induction d with
    | zero => exact fun _ => le_sup_left
    | succ d ih =>
      intro hd
      refine (ih (by omega)).trans (sup_le ?_ le_sup_right)
      let r : Fin (n + 1) := ⟨j.1 + d, by omega⟩
      have hg := a.good e
      have u : MovedPoints.IsUltraMove Pa a.z ((ContinuousMonoidHom.id _).comp (EisensteinContinuation₃.head S (j + 1) _)) a.pt := ⟨H, hg.large, hg.ultra⟩
      obtain ⟨μ, hμ⟩ := u.exists_measure_of_isUltraMove e r.succ
      obtain ⟨ν, v, -, -, rung⟩ := exists_isRankStep_at_specialPoint H a e r (Nat.le_add_right _ _) hμ
      have rg := rung (e (r + 1))
      rw [Function.update_eq_self] at rg
      obtain ⟨s, -, simple, -, step⟩ := rg
      obtain ⟨b, -, hb⟩ := simple.unit
      have q := step.quot b hb
      rw [show j.1 + 1 + d = r.1 + 1 from by simp [r]; omega, show j.1 + 1 + (d + 1) = r.1 + 2 from by simp [r]; omega]
      refine (le_sup_left.trans le_sup_left).trans (q.ge.trans (sup_le le_sup_left ?_))
      rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_sup_right (emb_mem_eisAt a (by omega) ⟨r.1 + 1, by simp [r]; omega⟩ (by simp [r]) b.2)
  have := key (i.1 - j.1) (by omega)
  rwa [show j.1 + 1 + (i.1 - j.1) = i.1 + 1 by omega] at this

theorem exists_isRankStep_subsequent_rank (H : Pa.Imports) (a : At Pa σ 𝔤 c) (e : ℕ → Bool) {i : Fin (n + 1)} (lt : j < i) :
    ∃ ν : Iwasawa a.R S.LevelClassGroup, a.IsNextZetaMeasure e i ν ∧
      ∀ b, IsRankStep S (fun x => a.f (σ.δ.chr (S.emb i.succ x))) b (S.int ν) (a.T e (i + 1)) (a.T (Function.update e (i + 1) b) (i + 2)) := by
  have lt' : j.1 < i.1 := lt
  have hg := a.good e
  set δ₀ := (ContinuousMonoidHom.id _).comp (EisensteinContinuation₃.head S (j.1 + 1) (n + 2)) with hδ₀
  have u : MovedPoints.IsUltraMove Pa a.z δ₀ a.pt := ⟨H, hg.large, hg.ultra⟩
  obtain ⟨μ, hμ⟩ := u.exists_measure_of_isUltraMove e i.succ
  obtain ⟨ν, v, -, h2, rung⟩ := exists_isRankStep_at_specialPoint H a e i lt.le hμ
  refine ⟨ν, ?_, rung⟩
  set χ := S.glob (N := n + 2) i.castSucc
  set χ' := S.glob (N := n + 2) i.succ
  set t := Pa.tail (EisensteinContinuation₃.head S i.1 (n + 2)) (le_refl S) (j + 1)
  have split : Pa.tail ((ContinuousMonoidHom.id _).comp (EisensteinContinuation₃.head S i.succ (n + 2))) (le_refl S) (j + 1) = t * shift χ (Pa.katz S) := by
    change Pa.tail ((ContinuousMonoidHom.id _).comp (EisensteinContinuation₃.head S (i.1 + 1) (n + 2))) (le_refl S) (j + 1) = _
    rw [
      MovedPoints.tail_split (i := Fin.last i.1) (Nat.succ_le_of_lt lt'), show ((Fin.last i.1 : Fin (i.1 + 1)).1 + 1) = i.1 + 1 from rfl,
      PolarWords.tail_top, mul_one, MovedPoints.head_glob (by omega)]
    have : (EisensteinContinuation₃.head S (i.1 + 1) (n + 2)).comp (EisensteinContinuation₃.head S i.1 (i.1 + 1)) = EisensteinContinuation₃.head S i.1 (n + 2) := by
      ext t l
      change (if h : l.1 < i.1 + 1 then if h : l.1 < i.1 then t ⟨l, h⟩ else 1 else 1) = if h : l.1 < i.1 then t ⟨l, h⟩ else 1
      split_ifs <;> first | omega | rfl
    exact congrArg (Pa.tail · (le_refl S) (j + 1) * shift χ (Pa.katz S)) this
  choose m hm using fun f => u.exists_val e (conv t (divBy O χ' f))
  obtain ⟨M, hM'⟩ := exists_measure (MovedPoints.lowestRankIdeal Pa a.z δ₀ e a.pt) m fun f f' h h' => (MovedPoints.low_sub (hm _)).1 (by
    have := u.lin 1 ((isLetter_divBy χ' h).conv t) ((isLetter_divBy χ' h').conv t) (hm f) (hm f')
    rwa [map_one, one_mul, ← MovedPoints.conv_lin _ _ (isLetter_divBy _ h) (isLetter_divBy _ h'), ← MovedPoints.divBy_add] at this)
  have hM : ∀ f, S.IsFn f → Pa.LowVal a.z e δ₀ a.pt (conv t (divBy O χ' f)) (S.int M f) :=
    fun f hf => (MovedPoints.low_sub (hm f)).2 (hM' f hf)
  have hμ' : ∀ f, S.IsFn f → Pa.LowVal a.z e δ₀ a.pt (conv (t * shift χ (Pa.katz S)) (divBy O χ' f)) (S.int μ f) := by
    intro f hf
    rw [← split]; exact hμ f hf
  set ζ := ((base a.pt).pull (χ / χ')).taylor (Pa.katz S) with hζ
  have cong := fubini u t hM hμ'
  set L := MovedPoints.lowestRankIdeal Pa a.z δ₀ e a.pt
  set x := (σ.δ.map a.f).pull (χ / χ') with hx
  have ζ_eq : Associated ζ (x.zp.taylor S.zeta) := by
    rw [hζ, base_pt]
    refine ((H.katz_zeta hg.large.1).map (x.taylor (p := p))).trans (.of_eq ?_)
    rw [hx, ← CyclicPatchedModules.Sd.map_shift, PolarWords.shift_mapCoeff_padicIntHom_eq_taylor, ← Pt.map_apply _ (mapCoeff _ (σ.δ.map a.f)), ← Pt.taylor_map]; rfl
  have zmem : x.zp S.zeta ∈ maximalIdeal a.R := by
    have m : (σ.δ.pull (χ / χ')).zp S.zeta ∈ RingHom.ker σ.π := by
      rw [σ.ker]
      exact Ideal.mem_sup_right (Ideal.mem_iSup_of_mem i (Ideal.mem_iSup_of_mem lt (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _)))))
    have : (σ.δ.pull (χ / χ')).zp S.zeta ∈ (maximalIdeal a.R).comap a.f := by
      rw [a.centre, Ideal.mem_comap, RingHom.mem_ker.1 m]; exact zero_mem _
    exact this
  have augζ : aug a.R S.LevelClassGroup ζ ∈ maximalIdeal a.R := by
    obtain ⟨w, hw⟩ := ζ_eq.symm
    rw [← hw, map_mul, Pt.aug_taylor]
    exact Ideal.mul_mem_right _ _ zmem
  obtain ⟨pc, μ₀, h0, d⟩ := hg.simple i.succ (show j.1 + 1 ≤ i.1 + 1 by omega)
  have Lb : MovedPoints.lowestRankIdeal Pa a.z δ₀ e ((residue a.R).comp a.pt) = ⊥ := by
    refine ((Ideal.eq_bot_or_top _).resolve_right fun top => hg.on ?_)
    exact (u.map _).zero.2 (top ▸ Submodule.mem_top)
  have Lres : L ≤ RingHom.ker (residue a.R) := by
    rw [← Ideal.map_eq_bot_iff_le_ker, ← u.lowestRankIdeal_comp_ringHom]; exact Lb
  have red : mapCoeff _ (residue a.R) μ = mapCoeff _ (residue a.R) ζ * mapCoeff _ (residue a.R) M := by
    rw [← map_mul, ← RingHom.sub_mem_ker_iff]
    exact Ideal.map_le_iff_le_comap.2 (fun r hr => by
      rw [Ideal.mem_comap, RingHom.mem_ker]
      exact (mapCoeff_algebraMap _ r).trans (by rw [RingHom.mem_ker.1 (Lres hr), map_zero])) cong
  have : CharP (ResidueField a.R) p := Sheet.IsCoord.charP_residue (PComplete.mem_maximalIdeal p a.R)
  have μ_eq : μ₀ = mapCoeff _ (residue a.R) μ := MovedPoints.int_ext (p := p) (S := S) (K := ResidueField a.R) fun U q => by
    have := (MovedPoints.low_sub (h0 _ (MovedPoints.isFn_ind U q))).1 (MovedPoints.IsUltraMove.isL_mapCoeff u hμ (residue a.R) _ (MovedPoints.isFn_ind U q))
    rw [Lb, Ideal.mem_bot, sub_eq_zero] at this
    exact this
  have Mu : IsUnit M := by
    have : IsLocalHom (aug a.R S.LevelClassGroup) := isLocalHom_aug (p := p) ..
    refine IsUnit.of_map (aug a.R S.LevelClassGroup) M (not_not.1 fun mm => ?_)
    obtain ⟨η, hη, ne⟩ := d.simple
    refine ne ?_
    rw [μ_eq, red]
    have fn := isFn_of_mem hη
    have lb := fn.int_mul (mapCoeff _ (residue a.R) ζ) (mapCoeff _ (residue a.R) M) ![η, 1] ![1, η]
      (by simp [Fin.forall_fin_two, fn, isFn_one]) (by simp [((mem_homs_padic S).1 hη).1])
    simp [int_one, aug_mapCoeff, (residue_eq_zero_iff _).2 augζ, (residue_eq_zero_iff _).2 mm] at lb
    exact lb
  refine ⟨(v : a.R) • (M * ζ), ?_, fun f hf => ?_⟩
  · refine Associated.trans ?_ ζ_eq
    rw [Algebra.smul_def, ← mul_assoc]
    exact associated_unit_mul_left _ _ ((v.isUnit.map (algebraMap a.R _)).mul Mu)
  · have e1 : S.int μ f - S.int (M * ζ) f ∈ L := Ideal.Quotient.eq.1 (Sheet.int_congr (by rw [mul_comm]; exact cong) hf)
    have le : L ≤ a.T e (i + 1) ⊔ eisAt a (i + 1) := by
      refine le_of_eq_of_le ?_ (T_first_le H a e lt)
      exact (movedIdeal_eq_lowestIdeal H (hg.head H (i := j + 1) le_rfl (by omega))).symm
    rw [show S.int ((v : a.R) • (M * ζ)) f = v * S.int (M * ζ) f from moment_smul_left _ hf.continuous _,
      ← sub_add_sub_cancel (S.int ν f) (v * S.int μ f), ← mul_sub]
    exact add_mem (h2 f hf) (le (Ideal.mul_mem_left _ _ e1))

end ArtinAllFieldsProofs.SheetModuleAgreement.Copy
