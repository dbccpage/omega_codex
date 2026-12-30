import Gln.ArtinConjecture.AllFields.Monodromy.AmpleMonotone
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Values
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Level
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}
variable {e : ℕ → Bool} {𝔰 : Ideal (S.𝔸 O (n + 1))} {z : List (S.LevelClassGroup → S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰}

theorem chr_unr {x : Pt O (T.Tor N) R} (hu : T.Unr S x) (h : S ≤ T) {i} (iu : T.GlobalCharacterIdeal O i ≤ RingHom.ker x) {a : T.H}
    (ha : lower h (T.art a) = 1) : x.chr (T.emb i a) = 1 := by
  let K : Subgroup T.H := (Fld.Lev.Sd.ch (RingHom.ker x)).ker.comap (T.emb i).toMonoidHom
  have mem {a} : a ∈ K ↔ x.chr (T.emb i a) = 1 := (Fld.Lev.Sd.character_eq_one_iff_sub_one_mem (a := T.emb i a)).trans (by
    rw [RingHom.sub_mem_ker_iff, map_one, ← Pt.coe_chr, Units.val_eq_one])
  have : (Cl.map (le_refl F.G) (S := S.set) (T := T.set) h).toMonoidHom.ker ≤ K.map T.art.toMonoidHom := by
    refine (Cl.ker_map F.K _).le.trans (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
      (((Fld.Lev.Sd.isClosed_ker _).preimage (T.emb i).continuous).isCompact.image T.art.continuous).isClosed)
    rintro _ ⟨w, hw, g, hg, rfl⟩
    exact ⟨T.loc w g, mem.2 (hu w hw.2 g hg.1 i), (T.artin_loc hw.1 ⟨g, hg.2⟩ (w.I_le_D hg.1)).trans (cl_of_mem _).symm⟩
  obtain ⟨b, hb, e⟩ := this ha
  exact mem.1 (div_mul_cancel a b ▸ K.mul_mem (mem.2 (IU_le_ker_iff.1 iu (a / b) (by rw [mem_U, map_div]; exact div_eq_one.2 e.symm))) hb)

theorem integ_of (χ ψ : T.LevelClassGroup →ₜ* Γ) (μ) : integ (shift χ μ) (fun g => of O (ψ g)) = push O (χ * ψ) μ := by
  have a := PolarWords.integ_shift (χ := χ * ψ) (μ := μ) (isLetter_padicIntHom_comp (f := (1 : T.LevelClassGroup → ℤ_[p])) continuous_const)
  rw [integral_padicIntHom_comp _ (f := (1 : T.LevelClassGroup → ℤ_[p])) continuous_const, measureIntegral_one, PolarWords.aug_shift] at a
  rw [PolarWords.integ_shift (χ := χ) (μ := μ) (letter_of ψ), a]
  exact congrArg _ (funext fun g => by simp)

theorem mulTw_eq (le : S ≤ T) (i : Fin N) :
    ((ContinuousMonoidHom.inl (S.Tor N) T.LevelClassGroup).comp (S.glob i)).comp (lower le) * .inr (S.Tor N) T.LevelClassGroup = mulTw le i :=
  ContinuousMonoidHom.ext fun g => Prod.ext (mul_one (S.glob i _)) (one_mul g)

theorem val_euler {A : Type} [CommRing A] {x : A →+* R} {Y : Cx A} {z : End Y} {j} {f : Y ⟶ Y} {a t : ℕ → (Y ⟶ Y)} {s : Finset ℕ}
    (e : Null ⊥ 0 (mat (f - ∑ i ∈ s, a i ≫ t i))) (r c : ℕ → R) (ht : ∀ i, OperatorCalculus.Val x z j (End.of (t i)) (c i))
    (cm : ∀ i, OperatorCalculus.Null x (End.of (t i) * z - z * End.of (t i) : End Y)) (ha : ∀ i, OperatorCalculus.Val x z j (a i) (r i)) : OperatorCalculus.Val x z j f (∑ i ∈ s, c i * r i) := by
  refine OperatorCalculus.Val.congr ?_ (null_self z) (null_symm (null_op e bot_le))
  clear e
  induction s using Finset.cons_induction with
  | empty => exact val_zero
  | cons i s _ ih => rw [Finset.sum_cons, Finset.sum_cons]; exact ((ht i).mul (ha i) (.inl (cm i))).add ih

theorem par_toTor (le : S ≤ T) {δ : T.Tor N →ₜ* Γ} : IsPar δ → IsPar (δ.comp (S.toTor T N le_rfl)) := fun ⟨ρ, h⟩ =>
  ⟨(T.toTor S N le_rfl).comp ρ, fun t => (congrArg (T.toTor S N le_rfl) (h _)).trans <| .trans (funext fun i =>
    levelNormHom_levelNormHom (S'' := S) (S' := T) (S := S) le_rfl le_rfl (fun _ m => le m.1) (t i)) (DFunLike.congr_fun toTor_self t)⟩

instance : Coe S.Large S.Polar := ⟨(·.polar)⟩

variable (H : Pa.Imports) (hS : S.Polar)
include H hS

theorem rank_one [IsLocalRing R] [IsArtinianRing R] {x : Pt O (S.Tor (0 + 1)) R} (s : S.IsSeedPt x.centre) :
    (∀ e, Pa.toEnds.T e x = (S.GlobalCharacterIdeal O 0).map x) ∧ (Pa.toEnds.IsPointOfLocus (fun _ => true) x → ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ →
      Pa.toEnds.hecke x (F.prime w) = 1 - Polynomial.C (x.chr (S.glob 0 (S.toCl φ)) : R) * Polynomial.X) := by
  have := isCompleteNoetherianLocal_mk R
  have h := ad_of_word (seedWord_spec H hS s)
  have i (e) := (ideal_on_topDeg_eq_T_pull H hS h e).trans (congrArg _ (Pt.pull_id x))
  have t (e) : Pa.toEnds.T e x = (S.GlobalCharacterIdeal O 0).map x := by
    obtain ⟨M, -, -, k⟩ := one H hS.toAmple e (par_id (S := S))
    obtain ⟨v, d⟩ := (inv H hS e 0).defines h
    exact (i e).symm.trans ((cuts_ideal_val_comp_of_isArtinianRing d (.id R)).2.1.trans (by rw [Ideal.map_id, ((k h).2 d).1, Pt.pull_id]))
  refine ⟨t, fun on w hw φ hφ => Polynomial.ext fun j => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
  rcases j with _ | _ | j
  · simp [hecke_zero H hS on hw]
  · obtain ⟨M, -, m, k⟩ := one H hS.toAmple (fun _ => true) (par_id (S := S))
    obtain ⟨v, d⟩ := (inv H hS (fun _ => true) 0).defines h
    have := ((k h).2 d).2 _ _ (m w hw φ hφ)
    rw [Pt.pull_id, ← t fun _ => true, on.2, Ideal.mem_bot, sub_eq_zero, map_neg, ← zero_sub] at this
    have q := val_unique (val_hecke_topDeg_eq_coeff H hS h hw 1) ((cuts_ideal_val_comp_of_isArtinianRing d (.id R)).2.2 _) ((i _).trans on.2)
    rw [Pt.pull_id] at q
    exact q.trans this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hecke_le _ _).trans_lt (by omega))]; simp

theorem raise (hT : T.Large) (le : S ≤ T) [IsLocalRing R] [IsArtinianRing R] {δ : T.Tor (n + 1) →ₜ* Γ} (par : IsPar δ) {δ₀}
    (hδ : δ₀ = δ.comp (S.toTor T _ le_rfl)) {x : Pt O Γ R} (o : Pa.toEnds.IsPointOfLocus (fun _ => true) (x.pull δ)) (unr : T.Unr S (x.pull δ))
    (reg : T.IsRegularPt (x.pull δ).centre) (o₀ : Pa.toEnds.IsPointOfLocus (fun _ => true) (x.pull δ₀))
    (roots : ∀ w ∈ T, w ∉ S → ∀ φ, w.IsFrob F.G φ →
      Pa.toEnds.hecke (x.pull δ₀) (F.prime w) = ∏ i, (1 - Polynomial.C (x.chr (δ (T.emb i (T.loc w φ))) : R) * Polynomial.X))
    {z} (hz : Pa.IsSeedWord δ₀ x.centre z) : ∃ z', Pa.IsSeedWord δ x.centre z' ∧ ∀ V ≥ T, ∃ u, IsUnit (x u) ∧ ∀ {l r}, IsLetter l →
      OperatorCalculus.Val x (Pa.on δ₀ (fun _ => true) z) (topDeg F (n + 1)) ((Pa.ch δ₀).Z _ V l) r →
      OperatorCalculus.Val x (Pa.on δ (fun _ => true) z') (topDeg F (n + 1)) ((Pa.ch δ).Z _ V l) (x u * r) := by
  rcases n with _ | n; swap
  · obtain ⟨-, z', a, b⟩ := H.raise hS hT.polar le par hδ o.1.1 unr reg o₀ roots hz
    exact ⟨z', a, fun V hV => ⟨1, isUnit_one.map x, fun {l r} hl v => by rw [map_one, one_mul]; exact b (.zeta V hV l hl) r v⟩⟩
  obtain ⟨z', h⟩ := H.exists_seedWord hT.1.ample hT.2.hypP par (𝔰 := x.centre) o.1.1
  have iu {S : F.Lev} (hS : S.Polar) {y : Pt O (S.Tor (0 + 1)) R} (o : Pa.toEnds.IsPointOfLocus (fun _ => true) y) : ∀ i, S.GlobalCharacterIdeal O i ≤ RingHom.ker y :=
    Fin.forall_fin_one.2 ((Ideal.map_eq_bot_iff_le_ker _).1 (((rank_one H hS o.1.1).1 _).symm.trans o.2))
  refine ⟨z', h, fun V hV => ?_⟩
  obtain ⟨M, G, m⟩ := (inv H hS (fun _ => true) 0).eig hz.par
  obtain ⟨M', G', m'⟩ := (inv H hT.polar (fun _ => true) 0).eig par
  obtain ⟨c, a⟩ := G V (le.trans hV)
  obtain ⟨c', a'⟩ := G' V hV
  refine ⟨_, ((c' * c⁻¹).isUnit.map (algebraMap O _)).map x, fun {l r} hl v => ?_⟩
  have q : x (integ (Pa.tail δ₀ (le.trans hV) 0) l) = x (integ (Pa.tail δ hV 0) l) := integ_eq (by
    simp only [Patched.tail, map_prod, map_shift]
    refine Finset.prod_congr rfl fun i _ => congr(Pt.taylor $(Pt.pull_congr x fun g => ?_) _)
    have := chr_unr unr le (iu hT o i) (a := S.mapH T le_rfl (S.sec (lower (le.trans hV) g)) / T.sec (lower hV g)) (by
      rw [map_div, map_div, div_eq_one, (BaseChange₃.hypU_of_full hT.1).artin_section]
      refine (map_art_mapH_eq_art (h := le) ..).trans ?_
      rw [hS.hypU.artin_section, ← V.toCl_out g]; simp only [Fld.Lev.Sd.lower_toCl])
    rw [map_div, map_div, div_eq_one, Pt.chr_pull, Pt.chr_pull, ← torMap_emb] at this
    rw [hδ]; exact this) hl
  rw [val_unique v (m (ad_of_word hz) (iu hS o₀) _ _ (a l hl)) ((ideal_on_topDeg_eq_T_pull H hS (ad_of_word hz) _).trans o₀.2), ← map_mul, ← Algebra.smul_def,
    smul_smul, ← Units.val_mul, inv_mul_cancel_right, Algebra.smul_def, map_mul, q, ← map_mul, ← Algebra.smul_def]
  exact m' (ad_of_word h) (iu hT o) _ _ (a' l hl)

variable (h : Pa.IsSeedWord (.id _) 𝔰 z) (k : Pa.IsKatzOf (fun _ => true) z θ)
include h k

theorem katz_eq (hT : S ≤ T) [IsLocalRing R] [IsArtinianRing R] {y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R} (on : Pa.toEnds.IsPointOfLocus (fun _ => true) y.fst)
    (le : y.fst.centre ≤ 𝔰) {r} (v : OperatorCalculus.Val y (Pa.on (.inl _ T.LevelClassGroup) (fun _ => true) (pw (.inl _ T.LevelClassGroup) z)) (topDeg F (n + 1))
      ((Pa.ch (.inl (S.Tor _) T.LevelClassGroup)).Z _ T fun g => of O (ContinuousMonoidHom.inr (S.Tor (n + 1)) T.LevelClassGroup g)) r) : θ.val T y = r :=
  val_unique (k T hT y (IsEisensteinNeighbourhoodPoint.of_le on.1 le).over (nil_iff.2 on.1.2)) v ((ideal_on_topDeg_eq_T_pull H hS (ad_of_word (word_push h par_inl on.1.1 le)) _).trans on.2)

theorem katz_reduce (hT : S.DeepLE T) : ∃ c : (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup))ˣ, ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
    (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R), Pa.toEnds.IsPointOfLocus (fun _ => true) y.fst → y.fst.centre ≤ 𝔰 →
      (∀ i, S.GlobalCharacterIdeal O i ≤ RingHom.ker y.fst) → θ.val T y = y c * ∏ i, (y.pull (mulTw hT.le i)).zp T.zeta := by
  obtain ⟨M, G, m⟩ := (inv H hS (fun _ => true) n).eig (par_inl (Γ := T.LevelClassGroup))
  obtain ⟨c, a⟩ := G T hT.le
  have q := integ_tail (Pa := Pa) (.inl (S.Tor (n + 1)) T.LevelClassGroup) hT.le (.inr _ _) (f := 1) continuous_const
  simp only [measureIntegral_one, map_prod, PolarWords.aug_shift, mulTw_eq, Pi.one_apply, map_one, one_smul] at q
  obtain ⟨u, hu⟩ : Associated (∏ i : Fin (n + 1), push O (mulTw hT.le i) (mapCoeff _ (padicIntHom p O) T.zeta))
      ((c : O) • ∏ i, push O (mulTw hT.le i) (Pa.katz T)) := by
    rw [Algebra.smul_def, associated_isUnit_mul_right_iff (c.isUnit.map _)]
    exact Associated.prod _ _ _ fun i _ => (H.ample_zeta (hS.toAmple.mono hT)).symm.map _
  refine ⟨u, fun y on le iu => ?_⟩
  rw [katz_eq H hS h k hT.le on le (m (ad_of_word (word_push h par_inl on.1.1 le)) iu _ _ (a _ (letter_of _))), q, ← hu, map_mul, mul_comm, map_prod]
  rfl

theorem katz_euler (hT : S ≤ T) {w} (hw : w ∉ T) {φ : F.G} (hφ : w.IsFrob F.G φ) [IsLocalRing R] [IsArtinianRing R]
    {y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R} (on : Pa.toEnds.IsPointOfLocus (fun _ => true) y.fst) (le : y.fst.centre ≤ 𝔰) (l : T ≤ T.add w) :
    θ.val (T.add w) (y.pull (.prodMap (.id _) (lower l))) = (Pa.toEnds.hecke y.fst (F.prime w)).eval (y.snd.chr (T.toCl φ) : R) * θ.val T y := by
  have o := IsEisensteinNeighbourhoodPoint.of_le on.1 le
  have ad := ad_of_word (word_push h par_inl on.1.1 le)
  have lt := letter_of (O := O) (.inr (S.Tor (n + 1)) T.LevelClassGroup)
  rw [show ContinuousMonoidHom.prodMap (.id (S.Tor (n + 1))) (lower l) = .coprod (.inl _ _) (.comp (.inr _ _) (lower l)) from
    ContinuousMonoidHom.ext fun _ => by simp]
  have v := val_of H hS h k hT (δ := .inl _ T.LevelClassGroup) o (.inr _ _)
  rw [show ContinuousMonoidHom.coprod (.inl (S.Tor (n + 1)) T.LevelClassGroup) (.inr _ _) = .id _ from ContinuousMonoidHom.ext fun _ => by simp, Pt.pull_id] at v
  rw [Pt.snd, Pt.chr_pull, Pt.coe_chr, Polynomial.eval_eq_sum_range' (Nat.lt_add_one_of_le (hecke_le y.fst (F.prime w))), Finset.sum_mul]
  generalize ContinuousMonoidHom.inr (S.Tor (n + 1)) T.LevelClassGroup = χ at v lt ⊢
  have eu := (basic H hS.toAmple (.inl (S.Tor (n + 1)) T.LevelClassGroup) fun _ => true).euler T hT w hw φ hφ _ lt
  have v₁ := val_of H hS h k (hT.trans l) (δ := .inl _ T.LevelClassGroup) o (χ.comp (lower l))
  have t := val_hecke_topDeg_eq_coeff H hS ad fun m => hw (hT m)
  refine val_unique v₁ ?_ ((ideal_on_topDeg_eq_T_pull H hS ad _).trans on.2)
  simp only [mul_assoc, ← map_pow y]
  refine val_euler eu _ _ t (fun i => hecke_comm H hS ad.ad.1 (fun m => hw (hT m)) i) fun i => ?_
  rw [show (fun g => of O (χ (g * T.toCl φ ^ i))) = of O (χ (T.toCl φ)) ^ i • fun g => of O (χ g) from
    funext fun g => by rw [mul_comm g]; simp only [map_mul, map_pow, Pi.smul_apply, smul_eq_mul], Z_smul H hS.toAmple _ hT lt]
  exact v.smul _

theorem isKatz : Pa.toEnds.IsKatz θ := by
  have same {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] {x : Pt O (S.Tor (n + 2)) R} (s : S.IsSeedPt x.centre)
      (le : (x.pull (S.trunc _)).centre ≤ 𝔰) :=
    haveI := (Near.of_complete s).pComplete
    rankStep_at_artinian_point H hS (x := x) par_id (by rwa [Pt.pull_id]) (δ' := S.trunc _) rfl (ad_of_word (word_push h par_id.trunc s.trunc le))
      (fun f hf => val_divBy H hS h k le_rfl (δ₁ := .id _) (by rw [toTor_self]; rfl) (.of_le (AdicCompletionLimits.nil_of_isArtinianRing s.trunc) le) hf) rfl
  simp only [Pt.pull_id] at same
  have u {R : Type} [CommRing R] (x : Pt O (S.Tor (n + 2)) R) (a) :
      x (S.u O _ a) = x.chr (ContinuousMonoidHom.id _ (S.emb (Fin.last _) a)) - 1 := (map_sub x _ _).trans (congrArg _ x.map_one)
  refine ⟨comap_id 𝔰 ▸ h.seed, fun T => katz_reduce H hS h k, fun T d w hw _ φ hφ _ _ _ _ y on le => katz_euler H hS h k d.le hw hφ on le _, ?_, ?_, ?_⟩
  · rintro T d hT R _ _ _ x nil iu _ rfl _ rfl o unr o₀ le reg
    have := (AdicCompletionLimits.near_of_nil nil).pComplete
    rw [← Ideal.map_eq_bot_iff_le_ker] at iu
    have o₂ : Pa.toEnds.T (fun _ => true) (x.pull (T.trunc _)) = ⊥ := o.2
    rcases reg with rfl | ⟨reg, -, roots⟩
    · rw [toTor_self, Pt.pull_id] at le
      have := (same nil.1 le).1
      rwa [iu, o₂, sup_bot_eq, sup_bot_eq, bot_sup_eq, int_one] at this
    rw [Pt.pull_pull] at le o₀ roots
    simp only [Pt.chr_pull] at roots
    obtain ⟨z', h', t⟩ := raise H hS hT d.le (δ := T.trunc _) par_id.trunc rfl o unr reg o₀ roots (word_push h (par_toTor d.le par_id.trunc) o₀.1.1 le)
    obtain ⟨c, hc, t⟩ := t T le_rfl
    have := (rankStep_at_artinian_point H hT.polar (x := x) par_id (by rw [Pt.pull_id]; exact nil.1) (δ' := T.trunc _) rfl (ad_of_word h')
      (fun f hf => t (isLetter_divBy _ hf) (val_divBy H hS h k d.le (δ₁ := .id _) rfl (.of_le o₀.1 le) hf)) rfl).1
    rwa [Pt.pull_id, iu, o₂, sup_bot_eq, sup_bot_eq, bot_sup_eq, int_one, if_pos rfl, mul_left_comm, ← mul_add, Ideal.span_singleton_mul_left_unit hc] at this
  · intro R _ _ _ x on le tor a ha
    obtain ⟨t, -, m, d, q⟩ := (same on.1.1 le).2 on.2
    obtain ⟨γ, e, -⟩ := q a ha
    rw [u, e, mul_right_comm]; exact Ideal.mul_mem_right _ _ (m tor)
  · intro R _ _ _ x on le a ha b hb
    obtain ⟨t, ht, -, d, q⟩ := (same on.1.1 le).2 on.2
    obtain ⟨γ, e, m⟩ := q a ha
    obtain ⟨γ', e', m'⟩ := q b hb
    rw [u, u, e, e', der, der]
    convert Ideal.mul_mem_mul (sub_mem (Ideal.mul_mem_left _ γ m') (Ideal.mul_mem_left _ γ' m)) ht using 1; ring

end ArtinAllFields.CyclicPatchedModules.Sd
