import Gln.ArtinConjecture.AllFields.PatchedComplexes.Continuation.InitialPoint
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.MeasureSequences
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev ArtinAllFieldsProofs.ColonsAlongFlatMaps
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O : Type} [CommRing O] [IsCoef p O] {Pa : Patched E O}

set_option maxHeartbeats 800000 in
theorem exists_seed_unit (H : Pa.Imports) {k : ℕ} {z : List (S.LevelClassGroup → S.𝔸 O k)} {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [FFinite p R] {y : (ℕ → S.𝔸 O (n + 2)) →+* R} (h : Pa.IsGoodPt z (fun _ => true) (.id _) y) {w}
    (hw : Pa.IsMoveWord z (fun _ => true) (.id _) y w) (nil : S.Nil (base y)) :
    ∃ z' m c, Pa.IsSeedWord (.id _) (base y).centre z' ∧ IsUnit c ∧
      OperatorCalculus.Cuts (base y) (Pa.on (.id _) (fun _ => true) z') (topDeg F (n + 2)) ∧
      (let j := topDeg F (n + 2); let W := Pa.onSeq (.id _) (fun _ => true) w; let Z := Pa.onSeq (.id _) (fun _ => true) fun _ => z'
      OperatorCalculus.Cuts y W j ∧ OperatorCalculus.SplitAt y Z j m ∧ OperatorCalculus.Val y W j (Z ^ m) c ∧
        OperatorCalculus.ideal y W j = Pa.toEnds.T (fun _ => true) (base y) ∧ OperatorCalculus.ideal y Z j = Pa.toEnds.T (fun _ => true) (base y)) ∧
      ∀ m, ∀ l ∈ w m, integ (Pa.tail (.id (S.Tor (n + 2))) le_rfl 0) l ∉ (base y).centre := by
  classical
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos h.pos).symm⟩
  obtain ⟨𝔰, hz, ul⟩ := h.ultra
  have hS : S.Large := h.large
  have le := h.le
  set x := base y with hx
  set K := (residue R).comp x with hK
  set j := topDeg F (n + 2)
  set hd : S.Tor (k + 1) →ₜ* S.Tor (n + 2) := EisensteinContinuation₃.head S (k + 1) (n + 2) with hhd
  set z' := Pa.seedWord x.centre
  have hpx : x.centre.IsPrime := nil.seed.prime
  have hz' : Pa.IsSeedWord (.id _) x.centre z' := Classical.epsilon_spec <|
    Patched.Imports.exists_seedWord H hS.toFull h.large.l2.hypP ⟨.id _, fun _ => rfl⟩ ((congrArg S.IsSeedPt (comap_push_id₂ x.centre)).mpr nil.seed)
  have ex : x.pull (.id (S.Tor (n + 2))) = x := Pt.pull_id _
  have nil' : IsNilpotent ((S.eis O (n + 2)).map (x.pull (.id _))) := by
    obtain ⟨m, hm⟩ := nil.nil
    exact ⟨m, by rw [ex, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker]; exact hm⟩
  set Z := Pa.on (.id (S.Tor (n + 2))) (fun _ => true) z'
  have cZ : OperatorCalculus.Cuts x Z j := H.cuts hS (fun _ => true) hz' nil' (fun a ha => not_not.1 ha)
  have eT : Pa.toEnds.T (fun _ => true) x = OperatorCalculus.ideal x Z j := rfl
  obtain ⟨L, hL⟩ := OperatorCalculus.Lift.exists_const ℕ ((Pa.ch (.id (S.Tor (n + 2)))).Y (S.ends (fun _ => true) (n + 2)))
  have cL : OperatorCalculus.Cuts y (OperatorCalculus.seq fun _ : ℕ => Z) j := by have := L.cuts (x := y) cZ; rwa [hL] at this
  have iL : OperatorCalculus.ideal y (OperatorCalculus.seq fun _ : ℕ => Z) j = OperatorCalculus.ideal x Z j := by have := cZ.ideal_lift (x := y) L; rwa [hL] at this
  have nil₂ : IsNilpotent ((eisFrom S (n + 2) O (k + 1)).map ((base y).pull (.id (S.Tor (n + 2))))) := by
    obtain ⟨m, hm⟩ := nil.nil
    refine ⟨m, ?_⟩
    rw [← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker]
    refine (Ideal.pow_right_mono ?_ m).trans (hm.trans fun a ha => ?_)
    · exact sup_le_sup_left (iSup₂_le fun i _ => le_iSup (fun i => S.GlobalCharacterIdeal O i) i) _
    · rwa [show (base y).pull (.id _) = base y from ex]
  obtain ⟨cW, ne⟩ := h.cuts H hw nil₂
  obtain ⟨m, sm⟩ := cL.riesz j
  set z₀ : List (S.LevelClassGroup → S.𝔸 O (n + 2)) := z.map (push O hd ∘ ·)
  have hfield : ∀ a, a ∉ x.centre → IsUnit (x a) := fun a ha => not_not.1 ha
  have hKc : Pt.centre (K : Pt O (S.Tor (n + 2)) (ResidueField R)) = x.centre := by
    ext a
    simp [Pt.centre, hK, mem_maximalIdeal, mem_nonunits_iff]
  have hK0 : ∀ a ∈ x.centre, K a = 0 := fun a ha => (residue_eq_zero_iff _).2 ha
  have hpar : IsPar hd := isPar_head le
  have hsd : S.IsSeedPt (x.centre.comap (push O hd)) := seed_head le nil.seed
  have hc : x.centre.comap (push O hd) ≤ 𝔰 := fun a ha => by
    by_contra ha'
    obtain ⟨_, g, hg⟩ := ul
    refine ha ?_
    change IsUnit (y fun _ => push O hd a)
    have : y (fun _ => push O hd a) = g (OperatorCalculus.ultra (algebraMap _ (Localization 𝔰.primeCompl)) fun _ => a) := RingHom.congr_fun hg (fun _ => a)
    rw [this]
    exact ((IsLocalization.map_units (Localization 𝔰.primeCompl) (⟨a, ha'⟩ : 𝔰.primeCompl)).map (algebraMap _ _)).map g
  have had : Pa.IsAdapted hd ((S.eis O (k + 1)).map (push O hd)) x.centre z₀ :=
    hz.toIsAdapted.map hd (Ideal.map_le_iff_le_comap.2 fun a ha => by rw [Ideal.mem_comap, Ideal.mem_comap, Iwasawa.push_id]; exact Ideal.mem_map_of_mem _ ha) hc
  have hle : (S.eis O (k + 1)).map (push O hd) ≤ x.centre := Ideal.map_le_iff_le_comap.2 hsd.eis_le
  have hseed₀ : Pa.IsSeedWord hd x.centre z₀ := { had with full := hS.toFull, par := hpar, prime := hpx, seed := hsd }
  have had₁ : Pa.IsAdapted hd x.centre x.centre z₀ :=
    ⟨had.letter, had.unit, fun i => (had.polar i).imp fun l hl => ⟨hl.1, hl.2.1, fun a ha => hle (hl.2.2 a ha)⟩⟩
  set j₀ := topDeg F (k + 1)
  set Z₀ := Pa.on hd (fun _ => true) z₀
  have cK : OperatorCalculus.Cuts K Z₀ j₀ := by
    refine H.cuts hS (fun _ => true) hseed₀ ⟨1, ?_⟩ fun a ha => (hfield a ha).map (residue R)
    rw [pow_one, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker]
    exact fun a ha => hK0 _ (hsd.eis_le ha)
  have : CA.IsCNL (S.𝔸 O (n + 2)) := {}
  set zz := (List.replicate m z').flatten with hzz
  have hzl : ∀ l ∈ zz, IsLetter l ∧ integ (Pa.tail (.id _) le_rfl 0) l ∉ x.centre := fun l hl => by
    obtain ⟨_, h₁, h₂⟩ := List.mem_flatten.1 hl
    have := List.eq_of_mem_replicate h₁ ▸ h₂
    exact ⟨hz'.letter l this, hz'.unit l this⟩
  set d := Pa.down (.id (S.Tor (n + 2))) (k + 1) zz
  have hdl : ∀ l ∈ d, IsLetter l := List.forall_mem_map.2 fun l hl => (hzl l hl).1.conv _
  obtain ⟨c₀, hc₀⟩ := H.val_eis hS (fun _ => true) hpar (le_refl S)
  have v₀ := hc₀ K z₀ (by rw [Pt.centre_pull, hKc]; exact hsd) (by rw [hKc]; exact had₁)
    (fun i a ha => hK0 _ (hsd.eis_le (Ideal.mem_sup_right (Ideal.mem_iSup_of_mem i ha)))) d hdl
  set r₀ := (d.map fun l => K ((c₀ : O) • integ (Pa.tail hd le_rfl 0) l)).prod with hr₀
  have hr₀' : r₀ ≠ 0 := List.prod_ne_zero fun h₀ => by
    obtain ⟨_, hl₀, e⟩ := List.mem_map.1 h₀
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl₀
    rw [(hzl l hl).1.integ_conv, mul_comm, tail_split le, Algebra.smul_def, map_mul] at e
    exact (((c₀.isUnit.map (algebraMap O _)).map K).mul ((hfield _ (hzl l hl).2).map (residue R))).ne_zero e
  obtain ⟨L₀, hL₀⟩ := OperatorCalculus.Lift.exists_const ℕ ((Pa.ch hd).Y (S.ends (fun _ => true) (k + 1)))
  set y' := (residue R).comp y with hy'
  have v₁ : OperatorCalculus.Val y' (OperatorCalculus.seq fun _ => Z₀) j₀ (OperatorCalculus.seq fun _ => Pa.on hd (fun _ => true) d) r₀ := by
    have := (OperatorCalculus.Cuts.val_lift L₀ (x := y') cK).2 v₀
    rwa [hL₀, hL₀] at this
  have hy : ∀ i, y' (fun m => if i ≤ m then 1 else 0) = 1 := fun i => by
    rw [hy', RingHom.comp_apply, movedPointPullback_ultra ul, map_one]
  obtain ⟨c₁, hc₁⟩ := h.val H hw
  have v₂ := hc₁ (fun _ => zz) r₀ (fun _ l hl => (hzl l hl).1) (val_pows hy v₁)
  have ez : Pa.on (.id (S.Tor (n + 2))) (fun _ => true) zz = Z ^ m := by
    simp [Z, Patched.on, Chains.word, hzz, List.map_flatten, List.prod_flatten, List.map_replicate, List.prod_replicate]
  have e₂ : Pa.onSeq (.id (S.Tor (n + 2))) (fun _ => true) (fun _ => zz) = (OperatorCalculus.seq fun _ => Z) ^ m := by
    rw [seq_pow]; exact congrArg OperatorCalculus.seq (funext fun _ => ez)
  rw [e₂] at v₂
  have hne : residue R (y fun _ => algebraMap O _ c₁ ^ zz.length) * r₀ ≠ 0 :=
    mul_ne_zero ((residue_ne_zero_iff_isUnit _).2 (((c₁.isUnit.map (algebraMap O (S.𝔸 O (n + 2)))).pow zz.length).map (y.comp (Pi.constRingHom ℕ _)))) hr₀'
  obtain ⟨c, uc, hcv⟩ := exists_unit cW ne v₂ hne
  have hcv' : OperatorCalculus.Val y (Pa.onSeq (.id _) (fun _ => true) w) j
      (𝟙 _ ≫ ((OperatorCalculus.seq fun _ => Z) ^ m : End _) ≫ 𝟙 _) c := by simpa using hcv
  have eI := cW.ideal_eq cL sm hcv' uc ne
  refine ⟨z', m, c, hz', uc, cZ, ⟨cW, sm, hcv, eI.symm.trans iL, iL⟩, fun i l hl => ?_⟩
  obtain ⟨ls, hls, sh⟩ := hw.shape
  have ex {α : Type} {r : α → α → Prop} {a b} (h : List.Forall₂ r a b) : ∀ u ∈ a, ∃ v ∈ b, r u v := by
    clear * - h; induction h <;> grind
  obtain ⟨l', m', cg⟩ := ex (sh i) _ (List.mem_map_of_mem hl)
  have good : IsLetter l' ∧ integ (Pa.tail hd le_rfl 0) l' ∉ x.centre := by
    have this {α : Type} {a b : List α} {u} (h : u ∈ sandwich a b i) : u ∈ a ∨ u ∈ b := by clear * - h; simp [sandwich] at h; grind
    obtain a | a := this m'
    · exact ⟨had.letter _ a, had.unit _ a⟩
    refine ⟨(hls _ a).1, fun e => (hls _ a).2 ?_⟩
    have v := hc₀ K z₀ (by rw [Pt.centre_pull, hKc]; exact hsd) (by rw [hKc]; exact had₁)
      (fun i a ha => hK0 _ (hsd.eis_le (Ideal.mem_sup_right (Ideal.mem_iSup_of_mem i ha)))) [l'] (List.forall_mem_singleton.2 (hls _ a).1)
    rw [List.map_singleton, List.prod_singleton, Algebra.smul_def, map_mul, hK0 _ e, mul_zero] at v
    replace v := (OperatorCalculus.Cuts.val_lift L₀ (x := y') cK).2 v
    rw [hL₀, hL₀] at v
    exact val_pows hy v
  have lt := hw.letter i l hl
  have sub : (eisFrom S (n + 2) O (k + 1)).map (push O (.id (S.Tor (n + 2)))) ≤ x.centre := by
    rw [Ideal.map_le_iff_le_comap, comap_push_id₂]
    exact le_trans (sup_le_sup_left (iSup₂_le fun i _ => le_iSup (fun i => S.GlobalCharacterIdeal O i) i) _) nil.seed.eis_le
  have : integ (Pa.tail hd le_rfl 0) (conv (Pa.tail (.id (S.Tor (n + 2))) le_rfl (k + 1)) l) - integ (Pa.tail hd le_rfl 0) l' ∈ x.centre := by
    apply (lt.conv _).integ_congr_mod (h' := good.1) (m := fun g => sub (cg g))
  rw [lt.integ_conv, mul_comm, tail_split le] at this
  exact fun e => good.2 ((Submodule.sub_mem_iff_right _ e).1 this)

end ArtinAllFields.CyclicPatchedModules.MeasureSequences
