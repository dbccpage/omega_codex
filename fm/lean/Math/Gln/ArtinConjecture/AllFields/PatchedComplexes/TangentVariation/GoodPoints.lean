import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Sheet
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Continuation
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.FlatExtension.FlatColonIdeals
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.FlatExtension.ExtendedAtGoodPrime
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Admissible

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.TangentVariation
open ArtinAllFieldsProofs.SheetExtension
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.CyclicPatchedModules ArtinAllFields.EisensteinContinuation₃ Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

theorem of_emb_sub_one_mem_parameterIdeal {N : ℕ} (i : Fin N) {x : S.H} (hx : x ∈ S.U) : of O (S.emb i x) - 1 ∈ S.GlobalCharacterIdeal O i :=
  augIdeal_le.1 le_rfl _ ⟨x, hx, rfl⟩

theorem map_parameterIdeal_eq_span_image {N : ℕ} {R : Type} [CommRing R] (z : Pt O (S.Tor N) R) (i : Fin N) :
    (S.GlobalCharacterIdeal O i).map z = Ideal.span ((fun x => (z.chr (S.emb i x) : R) - 1) '' S.U) := by
  rw [Fld.Lev.GlobalCharacterIdeal, Pt.map_augIdeal, Set.image_image]

theorem p_mem_maximalIdeal (σ : Spot Th S j) : (p : σ.B) ∈ maximalIdeal σ.B := by
  simpa [Ideal.mem_comap] using σ.eis_le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _) : ((p : ℕ) : S.𝔸 O (n + 2)) ∈ S.eis O (n + 2))

theorem ker_low (σ : Spot Th S j) {i : Fin (n + 2)} (lo : j.succ ≤ i) {x : S.H} (hx : x ∈ S.U) : σ.π (σ.u i x) = 0 := by
  rw [← RingHom.mem_ker, σ.ker]
  refine Ideal.mem_sup_left (Ideal.mem_sup_right ?_)
  have m : of O (S.emb i x) - 1 ∈ ⨆ i, ⨆ (_ : j.succ ≤ i), S.GlobalCharacterIdeal O i :=
    (le_iSup₂ (f := fun (i : Fin (n + 2)) (_ : j.succ ≤ i) => S.GlobalCharacterIdeal O i) i lo) (of_emb_sub_one_mem_parameterIdeal i hx)
  have := Ideal.mem_map_of_mem σ.δ (Ideal.mem_sup_right m : _ ∈ tors O (S.Tor (n + 2)) ⊔ ⨆ i, ⨆ (_ : j.succ ≤ i), S.GlobalCharacterIdeal O i)
  simpa [Spot.u, Pt.coe_chr] using this

theorem head_emb {N k : ℕ} (h : k ≤ N) (l : Fin k) (x : S.H) : head S k N (S.emb l x) = S.emb (Fin.castLE h l) x := by
  ext i
  change (if h' : i.1 < k then Pi.mulSingle (M := fun _ => S.H) l x ⟨i.1, h'⟩ else 1) = Pi.mulSingle (M := fun _ => S.H) (Fin.castLE h l) x i
  by_cases e : i = Fin.castLE h l
  · subst e
    rw [dif_pos (show (Fin.castLE h l).1 < k from l.2), Pi.mulSingle_eq_same]
    exact Pi.mulSingle_eq_same (M := fun _ : Fin k => S.H) l x
  · rw [Pi.mulSingle_eq_of_ne e]
    split_ifs with h'
    · exact Pi.mulSingle_eq_of_ne (fun q => e (Fin.ext (by simpa using congrArg Fin.val q))) _
    · rfl

theorem p_mem_J (σ : Spot Th S j) : (p : σ.Λ) ∈ σ.eis.J :=
  (congrArg (Nat.cast : ℕ → σ.Λ) σ.p_eq) ▸ Ideal.subset_span (by simp)

theorem not_mem_sq {R : Type} [CommRing R] [PComplete p R] {η : F.G → ZMod p} (hη : η ∈ S.homs (ZMod p)) (μ ν : Iwasawa R S.LevelClassGroup) {K : Ideal R}
    (hp : (p : R) ∈ K) (h : aug R _ μ ∈ K) : S.der (ν * μ) η - aug R _ ν * S.der μ η ∈ K := by
  have e := K.mem_of_dvd (der_mul μ ν hη) hp
  rw [mul_comm ν μ]
  convert K.add_mem e (K.mul_mem_right (S.der ν η) h) using 1
  ring

theorem der_not_mem {R : Type} [CommRing R] [PComplete p R] {η : F.G → ZMod p} (hη : η ∈ S.homs (ZMod p)) {K : Ideal R} [K.IsPrime]
    (hp : (p : R) ∈ K) {μ ν L : Iwasawa R S.LevelClassGroup} (hν : IsUnit ν) (hL : aug R _ L ∈ K) (hd : S.der L η ∉ K) (h : S.der (μ - ν * L) η ∈ K) :
    S.der μ η ∉ K := by
  intro hμ
  have add : S.der (μ - ν * L + ν * L) η = S.der (μ - ν * L) η + S.der (ν * L) η := moment_add_left _ _ (isFn_val hη).continuous
  rw [sub_add_cancel] at add
  have hs : S.der (ν * L) η ∈ K := by
    have := sub_mem hμ h
    rwa [add, add_sub_cancel_left] at this
  have := sub_mem hs (not_mem_sq hη L ν hp hL)
  rw [sub_sub_cancel] at this
  exact ((inferInstance : K.IsPrime).mem_or_mem this).elim
    (fun m => (inferInstance : K.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem _ m (hν.map (aug R S.LevelClassGroup)))) hd

theorem first_not_mem (P : Th.ComplexesTheorems) (hg : σ.eis.Good 𝔤) (a₀ : S.U₀) (ha : σ.eis.dL a₀ ∉ 𝔤) (μ : Iwasawa σ.B S.LevelClassGroup) (u : (Iwasawa σ.B S.LevelClassGroup)ˣ)
    (h : μ - u * specialPointMeasure σ ∈ (Th.sheet (σ.δ.pull (head S (j + 1) _)) ⊔ (tors O _).map σ.δ).map (algebraMap σ.B _) ⊔ tors σ.B S.LevelClassGroup) :
    S.der μ (S.kummerClass a₀) ∉ 𝔤.comap σ.π := by
  have := hg.prime
  have hp := p_mem_maximalIdeal σ
  have : PComplete p σ.B := .of_mem (maximalIdeal σ.B) hp
  have hU : S.HasSplitArtinAndInjectiveUnits := BaseChange₃.hypU_of_full σ.large.toFull
  have hη : S.kummerClass a₀ ∈ S.homs (ZMod p) := (BaseChange₃.isKummer_kummerClass_of_hypU hU a₀.2.1).1
  have hf := isFn_val hη
  set K := 𝔤.comap σ.π
  have pK : (p : σ.B) ∈ K := by
    rw [Ideal.mem_comap, map_natCast]; exact hg.le (p_mem_J σ)
  let η : F.G → ℤ_[p] := fun g => (S.kummerClass a₀ g).val
  have add (μ ν : Iwasawa σ.B S.LevelClassGroup) : S.der (μ + ν) (S.kummerClass a₀) = S.der μ (S.kummerClass a₀) + S.der ν (S.kummerClass a₀) :=
    moment_add_left μ ν hf.continuous
  let J : Ideal (Iwasawa σ.B S.LevelClassGroup) :=
    { carrier := {m | aug σ.B _ m ∈ K ∧ S.der m (S.kummerClass a₀) ∈ K}
      zero_mem' := ⟨by simp, by
        have : S.der (0 : Iwasawa σ.B S.LevelClassGroup) (S.kummerClass a₀) = 0 := moment_zero_left hf.continuous
        rw [this]; exact zero_mem _⟩
      add_mem' := fun x y => ⟨by rw [map_add]; exact add_mem x.1 y.1, by rw [add]; exact add_mem x.2 y.2⟩
      smul_mem' := fun ν m hm => ⟨by rw [smul_eq_mul, map_mul]; exact K.mul_mem_left _ hm.1, by
        rw [smul_eq_mul]
        exact (Submodule.sub_mem_iff_left K (K.mul_mem_left _ hm.2)).1 (not_mem_sq hη m ν pK hm.1)⟩ }
  have low : (Th.sheet (σ.δ.pull (head S (j + 1) _)) ⊔ (tors O _).map σ.δ).map (algebraMap σ.B _) ⊔ tors σ.B S.LevelClassGroup ≤ J := by
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun b hb => ?_) (augIdeal_le.2 fun g hg' => ?_)
    · have bK : b ∈ K := by
        have : b ∈ RingHom.ker σ.π := σ.ker ▸ Ideal.mem_sup_left ((show _ ≤ lowIdeal Th j σ.δ from sup_le_sup_left (Ideal.map_mono le_sup_left) _) hb)
        rw [Ideal.mem_comap, RingHom.mem_ker.1 this]; exact zero_mem _
      refine ⟨by simpa using bK, ?_⟩
      have : S.der (algebraMap σ.B (Iwasawa σ.B S.LevelClassGroup) b) (S.kummerClass a₀) = b * S.der 1 (S.kummerClass a₀) := by
        rw [Algebra.algebraMap_eq_smul_one]; exact moment_smul_left _ hf.continuous b
      rw [this]; exact K.mul_mem_right _ bK
    · refine ⟨by simp, ?_⟩
      have e (t : S.LevelClassGroup) : S.der (of σ.B t) (S.kummerClass a₀) = padicIntHom p σ.B (η (S.out t)) := measureIntegral_of hf.continuous t
      have z (t : S.LevelClassGroup) (ht : IsOfFinOrder t) : η (S.out t) = 0 := by
        change ((S.kummerClass a₀ (S.out t)).val : ℤ_[p]) = 0
        rw [a₀.2.2 (S.out t) (by rwa [toCl_out]), ZMod.val_zero, Nat.cast_zero]
      have := add (of σ.B g - 1) 1
      rw [sub_add_cancel, e, z g hg', map_zero, ← map_one (of σ.B (G := S.LevelClassGroup)), e, z 1 IsOfFinOrder.one, map_zero, add_zero] at this
      rw [← map_one (of σ.B (G := S.LevelClassGroup)), ← this]
      exact zero_mem _
  have hL : aug σ.B _ (specialPointMeasure σ) ∈ K := by
    rw [Ideal.mem_comap, ← σ.L_eq]; exact hg.le (Ideal.subset_span (by simp))
  refine der_not_mem hη pK u.isUnit hL (fun hd => ha ?_) (low h).2
  exact (Submodule.sub_mem_iff_left 𝔤 (Ideal.mem_comap.1 hd)).1 (𝔤.mem_of_dvd (σ.p_dvd_dL_sub_der_kummerClass P a₀) (hg.le (p_mem_J σ)))

theorem isUnit_int_kum_of_transversal (hg : σ.eis.Good 𝔤) (a : At Pa σ 𝔤 c)
    {i : Fin (n + 1)} (lt : j < i) {ν : Iwasawa a.R S.LevelClassGroup} (hν : a.IsNextZetaMeasure (fun _ => true) i ν)
    (hT : a.T (fun _ => true) (i + 1) ≤ maximalIdeal a.R) {x : S.H} (hx : x ∈ S.U)
    (trans : S.zeta ∈ S.ratios σ.δ.centre i.castSucc i.succ → S.zetaDifferential (S.kummerClass x) ∉ S.ratios σ.δ.centre i.castSucc i.succ) :
    IsUnit (S.int ν fun g => (S.kummerClass x g).val) := by
  have := hg.prime
  obtain ⟨μ, ⟨w, hw⟩, cong⟩ := hν
  have hU : S.HasSplitArtinAndInjectiveUnits := BaseChange₃.hypU_of_full σ.large.toFull
  have hη : S.kummerClass x ∈ S.homs (ZMod p) := (BaseChange₃.isKummer_kummerClass_of_hypU hU hx).1
  have hf := isFn_val hη
  have : PComplete p σ.B := .of_mem (maximalIdeal σ.B) (p_mem_maximalIdeal σ)
  have cen : ∀ b : σ.B, σ.π b ∈ 𝔤 ↔ a.f b ∈ maximalIdeal a.R := fun b => by
    rw [← Ideal.mem_comap (f := σ.π), ← a.centre, Ideal.mem_comap]
  have pm : (p : a.R) ∈ maximalIdeal a.R := by
    rw [← map_natCast a.f, ← cen, map_natCast]; exact hg.le (p_mem_J σ)
  have hE : (eisFrom S (i + 1) O (j + 1)).map ((σ.δ.map a.f).pull (head S (i + 1) _)) ≤ maximalIdeal a.R := by
    rw [eisFrom, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 pm) ?_
    simp only [Ideal.map_iSup]
    refine iSup₂_le fun l hl => ?_
    rw [map_parameterIdeal_eq_span_image, Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    have h' := (cen (σ.u (Fin.castLE (by omega) l) y)).1 (by
      rw [ker_low σ (i := Fin.castLE (by omega) l) (by simp [Fin.le_def]; omega) hy]; exact zero_mem _)
    simpa [Pt.coe_chr, Pt.pull_apply, Pt.map_apply, Spot.u, head_emb] using h'
  let P : Pt ℤ_[p] S.LevelClassGroup σ.B := (σ.δ.pull (S.glob i.castSucc / S.glob i.succ)).zp
  have hP : ((σ.δ.map a.f).pull (S.glob i.castSucc / S.glob i.succ)).zp = P.map a.f := rfl
  have z0 : σ.π (P S.zeta) = 0 := by
    rw [← RingHom.mem_ker, σ.ker]
    exact Ideal.mem_sup_right (Ideal.mem_iSup_of_mem i (Ideal.mem_iSup_of_mem lt (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp)))))
  have low : ∀ b : σ.B, σ.π b ∈ 𝔤 → b ∈ maximalIdeal σ.B := fun b hb hu => hg.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ hb (hu.map σ.π))
  have hz : S.zeta ∈ S.ratios σ.δ.centre i.castSucc i.succ := low _ (z0 ▸ zero_mem _)
  have hd : a.f (P (S.zetaDifferential (S.kummerClass x))) ∉ maximalIdeal a.R := fun m => trans hz (low _ ((cen _).2 m))
  rw [hP] at hw
  have e1 : S.der ((P.map a.f).taylor S.zeta) (S.kummerClass x) ∉ maximalIdeal a.R := by
    have : S.int ((P.map a.f).taylor S.zeta) (fun g => ((S.kummerClass x g).val : ℤ_[p])) = a.f (P (S.zetaDifferential (S.kummerClass x))) :=
      (apply_zetaMul hf (P.map a.f)).symm
    rw [← this] at hd; exact hd
  have aμ : aug a.R _ μ ∈ maximalIdeal a.R := by
    have : aug a.R _ μ * aug a.R _ (w : Iwasawa a.R S.LevelClassGroup) = a.f (P S.zeta) := by
      rw [← map_mul, hw, Pt.aug_taylor]; rfl
    exact (Ideal.mul_unit_mem_iff_mem _ (w.isUnit.map (aug a.R S.LevelClassGroup))).1 (this ▸ (cen _).1 (z0 ▸ zero_mem _))
  rw [← notMem_maximalIdeal]
  intro hν'
  have hμ : S.der μ (S.kummerClass x) ∈ maximalIdeal a.R :=
    (Submodule.sub_mem_iff_right _ hν').1 (sup_le hT hE (cong _ hf))
  have := not_mem_sq hη μ (w : Iwasawa a.R S.LevelClassGroup) pm aμ
  rw [mul_comm (w : Iwasawa a.R S.LevelClassGroup) μ, hw] at this
  exact e1 ((Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ _ hμ)).1 this)

theorem inAt_good (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) (s : σ.Seed) (sm : a.Smooth s) (hg : σ.eis.Good 𝔤) (le : s.𝔢 ≤ 𝔤)
    {w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))} (here : Pa.IsMoveWord a.z (fun _ => true) (.id _) a.pt w) {val : _ → a.R}
    (defines : OperatorCalculus.Defines a.pt (maximalIdeal a.R) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) (a.T (fun _ => true) (n + 2)) val)
    (a₀ : S.U₀) (ha : σ.eis.dL a₀ ∉ 𝔤) (b : σ.B) (hb : σ.π b ∈ σ.eis.J) (r : ℕ) (ι : Fin r ≃ Set.Ioi j) (d : Fin r → S.H)
    (hd : ∀ i, d i ∈ S.U ∧ ∀ l < (ι i).1.succ,
      S.zeta ∈ S.ratios σ.δ.centre l (ι i).1.succ → S.zetaDifferential (S.kummerClass (d i)) ∉ S.ratios σ.δ.centre l (ι i).1.succ) :
    InAt s.φ s.𝔪 (𝔤.comap σ.π) (Ideal.span {(p : σ.B), σ.u j.succ a₀} ⊔ ArtinAllFields.EisensteinContinuation₃.ideal fun i => σ.u (ι i).1.succ (d i)) (s.φ b) := by
  have := hg.prime
  have : PComplete p σ.B := .of_mem (maximalIdeal σ.B) (p_mem_maximalIdeal σ)
  set G := Ideal.span {(p : σ.B), σ.u j.succ a₀} ⊔ ArtinAllFields.EisensteinContinuation₃.ideal fun i => σ.u (ι i).1.succ (d i)
  let tt : ℕ → Bool := fun _ => true
  have hmax : ∀ i, j.1 + 1 ≤ i → i ≤ n + 2 → a.T tt i ≤ maximalIdeal a.R := fun i lo hi => by
    have le' : a.T tt i ≤ a.X i := fun x hx => Submodule.mem_iSup_of_mem 0
      (Submodule.mem_colon.2 fun q _ => Ideal.mul_mem_right _ _ (Ideal.mem_sup_left hx))
    refine le'.trans (le_maximalIdeal fun e => ?_)
    have := (sm.regular i lo hi).1
    have := Ideal.Quotient.subsingleton_iff.2 e
    exact not_nontrivial (a.R ⧸ a.X i) inferInstance
  have step : ∀ i : Fin (n + 1), j ≤ i → a.T tt (i + 1) ⊔ (S.GlobalCharacterIdeal O i.succ).map (σ.δ.map a.f) ≤ a.T tt (i + 2) ⊔ G.map a.f := by
    intro i hi
    rw [map_parameterIdeal_eq_span_image]
    rcases eq_or_lt_of_le hi with rfl | lt
    · obtain ⟨μ, u, hμ, -, hr⟩ := a.exists_isRankStep_first_rank (e := tt) H
      obtain ⟨σ', -, -, -, st⟩ := hr true
      have unit : IsUnit (S.int (mapCoeff _ a.f μ) fun g => (S.kummerClass a₀ g).val) := by
        rw [← map_int _ (isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU (BaseChange₃.hypU_of_full σ.large.toFull) a₀.2.1).1), ← notMem_maximalIdeal, ← Ideal.mem_comap, a.centre]
        exact first_not_mem H.partI hg a₀ ha μ u hμ
      have q := st.quot ⟨a₀.1, a₀.2.1⟩ unit
      rw [Function.update_eq_self_iff.2 (rfl : true = tt (j + 1))] at q
      refine le_trans (le_trans ?_ (le_sup_left.trans q.ge)) (sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).2 ?_) _)
      · refine sup_le_sup_left (Ideal.span_mono ?_) _
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      · have := Ideal.mem_map_of_mem a.f (Ideal.mem_sup_left (Ideal.subset_span (by simp)) : σ.u j.succ a₀ ∈ G)
        rwa [Spot.u, map_sub, map_one] at this
    · obtain ⟨ν, hν, hr⟩ := a.exists_isRankStep_subsequent (e := tt) H lt
      obtain ⟨σ', -, -, -, st⟩ := hr true
      set k := ι.symm ⟨i, lt⟩ with hk
      have ek : (ι k).1 = i := by simp [hk]
      obtain ⟨hU, trans⟩ := hd k
      rw [ek] at trans
      have unit := isUnit_int_kum_of_transversal hg a lt hν (hmax _ (by omega) (by omega)) hU (trans _ Fin.castSucc_lt_succ)
      have q := st.quot ⟨d k, hU⟩ unit
      rw [Function.update_eq_self_iff.2 (rfl : true = tt (i + 1))] at q
      refine le_trans (le_trans ?_ (le_sup_left.trans q.ge)) (sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).2 ?_) _)
      · refine sup_le_sup_left (Ideal.span_mono ?_) _
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      · have := Ideal.mem_map_of_mem a.f (Ideal.mem_sup_right (Ideal.subset_span ⟨k, rfl⟩) : σ.u (ι k).1.succ (d k) ∈ G)
        rw [ek] at this
        rwa [Spot.u.eq_1 σ i.succ, map_sub, map_one] at this
  have down : ∀ m k, k + m = n + 2 → j.1 + 1 ≤ k → a.T tt k ≤ a.T tt (n + 2) ⊔ G.map a.f := by
    intro m
    induction m with
    | zero => intro k e _; rw [show k = n + 2 by omega]; exact le_sup_left
    | succ m ih =>
      intro k e lo
      obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 1), i.1 + 1 = k := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
      exact (le_sup_left.trans (step i (show j.1 ≤ i.1 by omega))).trans (sup_le (ih _ (by omega) (by omega)) le_sup_right)
  have le𝔧 : a.𝔧 ≤ a.T tt (n + 2) ⊔ G.map a.f := by
    rw [At.𝔧, eisFrom, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_sup_right ?_)) ?_
    · rw [← map_natCast a.f]; exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    simp only [Ideal.map_iSup]
    refine iSup₂_le fun l hl => ?_
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (show l ≠ 0 from fun e => by simp [e] at hl)
    have hi : j.1 ≤ i.1 := by simp at hl; omega
    exact (le_sup_right.trans (step i hi)).trans
      (sup_le (down (n + 2 - (i + 2)) _ (by omega) (by omega)) le_sup_right)
  have hbe : σ.π b ∈ s.𝔢 := by
    have site := s.site H.partI (.inr hg) le
    refine (Ideal.span_le.2 ?_ : σ.eis.J ≤ s.𝔢) hb
    rintro _ (rfl | rfl | rfl) <;> simp only [SetLike.mem_coe, Spot.Seed.𝔢, Ideal.mem_comap]
    · rw [map_natCast, σ.p_eq]; exact Ideal.mem_span_singleton_self _
    · rw [site.mapL]; exact zero_mem _
    · rw [site.mapL']; exact zero_mem _
  have hfb : a.f b ∈ a.X (n + 2) ⊔ G.map a.f := by
    have h := sm.eis.ge (Ideal.mem_map_of_mem a.f (show b ∈ s.𝔢.comap σ.π from hbe))
    refine sup_le le_sup_left (le𝔧.trans (sup_le_sup_right ?_ _)) h
    exact fun x hx => Submodule.mem_iSup_of_mem 0 (Submodule.mem_colon.2 fun q _ => Ideal.mul_mem_right _ _ (Ideal.mem_sup_left hx))
  intro m
  have hK : ∀ M : ℕ, ∃ I : Ideal σ.B, a.T₀ tt (n + 2) ⊔ a.𝔧 ^ M = I.map a.f := fun M => by
    obtain ⟨I, hI⟩ := exists_T_map H a hg here defines M
    refine ⟨I ⊔ (tors O _).map σ.δ, ?_⟩
    rw [Ideal.map_sup, ← hI, Ideal.map_map, At.T₀, sup_right_comm]
    rfl
  have eb : a.bdry (n + 2) = ((bdryAll S O (n + 2)).map (σ.δ.pull (head S (n + 2) _))).map a.f := by
    rw [Ideal.map_map]; rfl
  obtain ⟨Q, hQ, hX⟩ := exists_sat_map a.stalk.flat (a.T₀ tt (n + 2)) a.𝔧 ((bdryAll S O (n + 2)).map (σ.δ.pull (head S (n + 2) _))) hK m
  rw [← eb] at hQ hX
  obtain ⟨J, hJ, h1⟩ := colon_map a.stalk.flat (G ⊔ Q) (k := 1) (fun _ => b) (y := 1) fun _ => by
    rw [mul_one, Ideal.map_sup]
    exact sup_le (hX.trans le_sup_right) le_sup_left hfb
  obtain ⟨d₀, hd₀, hn⟩ : ∃ d₀ ∈ J, d₀ ∉ 𝔤.comap σ.π := by
    by_contra! h
    exact (maximalIdeal.isMaximal a.R).ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.map_le_iff_le_comap.2 (fun x hx => a.centre.ge (h x hx)) h1))
  obtain ⟨g₀, hg₀, q, hq, e⟩ := Submodule.mem_sup.1 (hJ d₀ hd₀ 0)
  refine ⟨d₀, hn, g₀, hg₀, ?_⟩
  rw [← map_mul, ← map_sub, show d₀ * b - g₀ = q by rw [mul_comm, ← e]; ring]
  exact (At.mem_iff H sm m q).2 (hQ (Ideal.mem_map_of_mem a.f hq))

theorem good (H : IsReal Pa Th) (s : σ.Seed) : s.GoodMoves := fun 𝔤 hg le => by
  obtain ⟨c, hc⟩ := (H.partI.hypU σ.large).split
  obtain ⟨a⟩ := exists_at_good H hc hg
  obtain ⟨W⟩ := a.exists_word s H
  have sm := a.smooth_good H s hg le
  refine ⟨fun f hf m => ?_, inAt_good H a s sm hg le W.here W.defines⟩
  obtain ⟨r, h, -⟩ := W.adm H sm hf
  obtain ⟨d, hd, b, e, -⟩ := h m
  exact ⟨d, hd, b, e⟩

end ArtinAllFields.CyclicPatchedModules.TangentVariation
