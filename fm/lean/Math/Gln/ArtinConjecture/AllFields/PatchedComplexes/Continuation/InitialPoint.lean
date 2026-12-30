import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Word
import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand
import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz.ValuesOfPowers
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ColonsAlongFlatMaps
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.CyclicPatchedModules ArtinAllFields.Fld.Lev

section Op
open ArtinAllFields.OperatorCalculus
variable {A R : Type} [CommRing A] [CommRing R] {Y : CyclicPatchedModules.Cx A} {j : ℤ}

theorem seq_mul (f g : ℕ → End Y) : (seq f * seq g : End _) = seq fun m => f m * g m := (map_mul _ f g).symm

theorem seq_pow (f : ℕ → End Y) (n : ℕ) : (seq f ^ n : End _) = seq fun m => f m ^ n := (map_pow _ f n).symm

theorem val_pows {y : (ℕ → A) →+* R} (hy : ∀ n, y (fun m => if n ≤ m then 1 else 0) = 1) {z : End Y} {f : ℕ → End Y} {r : R}
    (h : Val y (seq fun _ => z) j (seq f) r) : Val y (pows z) j (seq f) r := by
  rw [RankOneValues.val_iff] at h ⊢
  obtain ⟨n, hn⟩ := h
  set e : ℕ → A := fun m => if n ≤ m then 1 else 0 with he
  set Z := RankOneValues.rho (tens y) j (seq fun _ => z) with hZ
  set U := RankOneValues.rho (tens y) j (seq fun m => e m • z ^ (m - n))
  have hP : RankOneValues.rho (tens y) j (pows z) = U * Z ^ n ∧ RankOneValues.rho (tens y) j (pows z) = Z ^ n * U := by
    have a : RankOneValues.rho (tens y) j (e • pows z) = RankOneValues.rho (tens y) j (pows z) := by rw [RankOneValues.rho_smul, hy, one_smul]
    rw [← a, hZ, ← map_pow, ← map_mul, ← map_mul, seq_pow, seq_mul, seq_mul,
      show (e • pows z : End _) = seq fun m => e m • z ^ m from rfl]
    constructor <;> refine congrArg (RankOneValues.rho (tens y) j) (congrArg seq (funext fun m => ?_))
    · by_cases hm : n ≤ m
      · simp [he, hm, ← pow_add, Nat.sub_add_cancel hm]
      · simp [he, hm]
    · by_cases hm : n ≤ m
      · simp [he, hm, ← pow_add, Nat.add_sub_cancel' hm]
      · simp [he, hm]
  refine ⟨1, ?_⟩
  rw [pow_one]
  calc _ = (U * Z ^ n) * RankOneValues.rho (tens y) j (seq f) * (Z ^ n * U) := by rw [← hP.1, ← hP.2]
    _ = U * (Z ^ n * RankOneValues.rho (tens y) j (seq f) * Z ^ n) * U := by simp only [mul_assoc]
    _ = r • ((U * Z ^ n) * (Z ^ n * U)) := by rw [hn, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
    _ = _ := by rw [← hP.1, ← hP.2]

theorem vanishesMod_bot_of_null {Y' : CyclicPatchedModules.Cx A} {f : Y ⟶ Y'} (h : CyclicPatchedModules.Null ⊥ 0 (mat f)) (i) : RieszCalculus.HasRankModIdealHomotopy ⊥ 0 f i := by
  obtain ⟨a, b, e⟩ := h i i (add_zero i)
  rw [mat_same] at e
  exact (RieszCalculus.hasRankModIdealHomotopy_iff rfl rfl).2 ⟨ModuleCat.ofHom a, ModuleCat.ofHom b,
    .of_mem (Mod.Sm.map e (ModuleCat.homLinearEquiv (S := A) (M := Y.X i) (N := Y'.X i)).symm.toLinearMap)⟩

theorem exists_unit [IsLocalRing R] {x : A →+* R} {z f : End Y} (h : Cuts x z j) (ne : OperatorCalculus.ideal x z j ≠ ⊤) {c}
    (v : Val ((residue R).comp x) z j f c) (hc : c ≠ 0) : ∃ r, IsUnit r ∧ Val x z j f r := by
  obtain ⟨r, e⟩ := h.exists_val f
  refine ⟨r, (residue_ne_zero_iff_isUnit r).1 fun h₀ => hc ?_, e⟩
  have he : OperatorCalculus.ideal ((residue R).comp x) z j = ⊥ := by
    rw [h.ideal_map, Ideal.map_eq_bot_iff_le_ker, ker_residue]; exact le_maximalIdeal ne
  have := he.le (v.iff.1 (h.val_map (residue R) e))
  rw [Ideal.mem_bot, h₀, sub_zero] at this
  exact this

theorem vanishesMod_commutator_list {f : End Y} : ∀ l : List (End Y), (∀ a ∈ l, ∀ i, RieszCalculus.HasRankModIdealHomotopy ⊥ 0 (f * a - a * f : End Y) i) →
    ∀ i, RieszCalculus.HasRankModIdealHomotopy ⊥ 0 (f * l.prod - l.prod * f : End Y) i
  | [], _, i => vanishesMod_bot_of_null (fun a b _ => ⟨0, 0, by simp [CyclicPatchedModules.mat]⟩) i
  | a :: l, h, i => by
    have h₁ := (h a (.head _) i).pre (l.prod : End Y)
    have h₂ := (vanishesMod_commutator_list l (fun b hb => h b (.tail _ hb)) i).post (a : End Y)
    refine (h₁.add h₂).of_eq ?_
    rw [List.prod_cons]
    show (f * a - a * f : End Y) * l.prod + a * (f * l.prod - l.prod * f) = _
    noncomm_ring

theorem null_seq {y : (ℕ → A) →+* R} {f : ℕ → End Y} (h : ∀ m i, RieszCalculus.HasRankModIdealHomotopy ⊥ 0 (f m) i) : OperatorCalculus.Null y (seq f) := fun i =>
  ((RieszCalculus.HasRankModIdealHomotopy.pi (ι := Empty) (fun k _ => k.elim) (fun m => by rw [Set.range_eq_empty, Ideal.span_empty]; exact h m i)).le (by rw [Set.range_eq_empty, Ideal.span_empty]; exact bot_le)).rankAt

end Op

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O : Type} [CommRing O] [IsCoef p O] {Pa : Patched E O}

theorem head_emb {k N : ℕ} (le : k ≤ N) (i : Fin k) (a : S.H) : EisensteinContinuation₃.head S k N (S.emb i a) = S.emb (i.castLE le) a := by
  funext l
  simp only [EisensteinContinuation₃.head, Fld.Lev.Sd.emb_apply]
  change (if h : l.1 < k then S.emb i a ⟨l, h⟩ else 1) = _
  by_cases h : l.1 < k
  · rw [dif_pos h, Fld.Lev.Sd.emb_apply]; simp [Fin.ext_iff]
  · rw [dif_neg h, if_neg]; rintro rfl; exact h i.2

theorem head_glob {k N : ℕ} (le : k ≤ N) (i : Fin k) : (EisensteinContinuation₃.head S k N).comp (S.glob i) = S.glob (i.castLE le) := by
  ext g : 1; exact head_emb le i _

theorem isPar_head {k N : ℕ} (le : k ≤ N) : IsPar (EisensteinContinuation₃.head S k N) := by
  refine ⟨⟨.mk' (fun t i => t (i.castLE le)) fun a b => rfl, continuous_pi fun i => continuous_apply _⟩, fun t => funext fun i => ?_⟩
  change (if h : (i.castLE le).1 < k then t ⟨_, h⟩ else 1) = t i
  rw [dif_pos (show (i.castLE le).1 < k from i.2)]; rfl

theorem seed_head {k N : ℕ} (le : k ≤ N) {𝔱 : Ideal (S.𝔸 O N)} (h : S.IsSeedPt 𝔱) :
    S.IsSeedPt (𝔱.comap (push O (EisensteinContinuation₃.head S k N))) := by
  have := h.prime
  refine ⟨Ideal.comap_isPrime _ _, eis_le_iff.2 ⟨?_, fun i a ha => ?_⟩, fun j hj => ?_⟩
  · rw [Ideal.mem_comap, map_natCast]; exact h.eis_le p_mem_eis
  · rw [Ideal.mem_comap, map_sub, map_one, push_of, head_emb le]; exact (eis_le_iff.1 h.eis_le).2 _ a ha
  · have e (i j : Fin k) : S.ratios (𝔱.comap (push O (EisensteinContinuation₃.head S k N))) i j = S.ratios 𝔱 (i.castLE le) (j.castLE le) := by
      ext μ
      rw [Fld.Lev.Sd.mem_ratios, Ideal.mem_comap, Fld.Lev.Sd.mem_ratios, push_push]
      refine Iff.of_eq (congrArg (· ∈ 𝔱) (congrArg (fun d => push O d (mapCoeff _ (padicIntHom p O) μ)) ?_))
      ext g : 1
      simp [Fld.Lev.Sd.glob_div, ← head_emb le]
    obtain ⟨i, hi, l, u⟩ := h.seed (j.castLE le) hj
    refine ⟨⟨i.1, lt_trans (Fin.lt_def.1 hi) j.2⟩, Fin.lt_def.2 (Fin.lt_def.1 hi), ?_, fun m hm z => ?_⟩
    · rw [e]; exact l
    · rw [e] at z; have q := u (m.castLE le) (Fin.lt_def.2 (Fin.lt_def.1 hm)) z; exact Fin.ext (congrArg Fin.val q :)

theorem tail_split {k N : ℕ} (le : k ≤ N) :
    Pa.tail (EisensteinContinuation₃.head S k N) le_rfl 0 * Pa.tail (.id (S.Tor N)) le_rfl k = Pa.tail (.id (S.Tor N)) le_rfl 0 := by
  unfold Patched.tail
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun i : Fin N => 0 ≤ i.1) (fun i => i.1 < k)]
  congr 1
  · refine Finset.prod_bij (fun i _ => i.castLE le) (fun i _ => by simp) (fun a _ b _ e => Fin.ext (congrArg (·.1) e :))
      (fun b hb => ⟨⟨b.1, by simpa using hb⟩, by simp, rfl⟩) fun i _ => ?_
    rw [head_glob le]; rfl
  · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl

variable {n : ℕ}

omit [IsCoef p O] in
theorem movedPointPullback_ultra {k N : ℕ} {δ : S.Tor k →ₜ* S.Tor N} {𝔰 : Ideal (S.𝔸 O k)} {R : Type} [CommRing R] {y : (ℕ → S.𝔸 O N) →+* R}
    (h : IsUltra 𝔰 (movedPointPullback y δ)) (j : ℕ) : y (fun m => if j ≤ m then 1 else 0) = 1 := by
  obtain ⟨_, g, hg⟩ := h
  have e : movedPointPullback y δ (fun m => if j ≤ m then 1 else 0) = y (fun m => if j ≤ m then 1 else 0) :=
    congrArg y (funext fun m => by simp only [RingHom.compLeft_apply, Function.comp_apply]; split_ifs <;> simp)
  rw [← e, hg, RingHom.comp_apply, ← map_one g]
  refine congrArg g ?_
  rw [← map_one (OperatorCalculus.ultra (algebraMap (S.𝔸 O k) (Localization 𝔰.primeCompl))), ← sub_eq_zero, ← map_sub]
  exact UltraRing.mk_eq_zero.2 fun l => Nat.hyperfilter_le_atTop (Filter.eventually_atTop.2 ⟨j, fun m hm => by simp [if_pos hm]⟩)

omit [IsCoef p O] in
theorem comap_push_id₂ {N : ℕ} (I : Ideal (S.𝔸 O N)) : I.comap (push O (ContinuousMonoidHom.id (S.Tor N))) = I :=
  Ideal.ext fun a => by rw [Ideal.mem_comap, Iwasawa.push_id]

set_option maxHeartbeats 500000 in
theorem at_seed (H : Pa.Imports) {k : ℕ} {z : List (S.LevelClassGroup → S.𝔸 O k)} {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [FFinite p R] {y : (ℕ → S.𝔸 O (n + 2)) →+* R} (h : Pa.IsGoodPt z (fun _ => true) (.id _) y) {w}
    (hw : Pa.IsMoveWord z (fun _ => true) (.id _) y w) (nil : S.Nil (base y)) :
    OperatorCalculus.ideal y (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) = Pa.toEnds.T (fun _ => true) (base y) ∧
      ∀ v ∉ S, ∀ i, OperatorCalculus.Val y (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2))
        (OperatorCalculus.seq fun _ => (Pa.ch (.id (S.Tor (n + 2)))).hecke _ (F.prime v) i) ((Pa.toEnds.hecke (base y) (F.prime v)).coeff i) := by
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
  refine ⟨by rw [eT, ← iL, eI], fun v hv i => ?_⟩
  set f := (Pa.ch (.id (S.Tor (n + 2)))).hecke (S.ends (fun _ => true) (n + 2)) (F.prime v) i
  have vx := H.val_hecke hS hz' (by rw [ex]; exact nil) hv i
  rw [ex] at vx
  have vL : OperatorCalculus.Val y (OperatorCalculus.seq fun _ => Z) j (OperatorCalculus.seq fun _ => f) ((Pa.toEnds.hecke x (F.prime v)).coeff i) := by
    have := (OperatorCalculus.Cuts.val_lift L (x := y) cZ).2 vx
    rwa [hL, hL] at this
  obtain ⟨r, hr⟩ := cW.exists_val (OperatorCalculus.seq fun _ => f)
  have B := (H.at' hS.toFull (S.Tor (n + 2))).basic (.id _) (S.ends (fun _ => true) (n + 2)) (CyclicPatchedModules.isSupport_ends _)
  have comm : ∀ g : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2)), (∀ m, ∀ l ∈ g m, IsLetter l) →
      OperatorCalculus.Null y ((OperatorCalculus.seq fun _ => f) * Pa.onSeq (.id _) (fun _ => true) g - Pa.onSeq (.id _) (fun _ => true) g * (OperatorCalculus.seq fun _ => f)) := by
    intro g hg
    rw [Patched.onSeq, ← map_mul, ← map_mul, ← map_sub]
    refine null_seq fun m => vanishesMod_commutator_list _ (List.forall_mem_map.2 fun l hl i' => ?_)
    refine vanishesMod_bot_of_null ?_ i'
    rw [mat_sub]
    exact by simpa [CyclicPatchedModules.Inter, Chains.op, mat_comp, End.mul_def] using B.comm v hv i (.zeta S le_rfl l (hg m l hl))
  have e₁ : OperatorCalculus.Null y ((OperatorCalculus.seq fun _ => f) * (OperatorCalculus.seq fun _ => Z) - (OperatorCalculus.seq fun _ => Z) * (OperatorCalculus.seq fun _ => f)) :=
    comm (fun _ => z') fun _ l hl => hz'.letter l hl
  have := cW.compare sm hcv' (.inl (by simpa using OperatorCalculus.Htpy.null y ⟨Homotopy.refl (OperatorCalculus.seq fun _ => f)⟩)) (comm w hw.letter) e₁ hr vL
  exact hr.iff.2 ((Ideal.unit_mul_mem_iff_mem _ uc).1 this)

end ArtinAllFieldsProofs.ColonsAlongFlatMaps
