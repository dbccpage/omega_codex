import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.RankStep
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.Stalk
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Fibre
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.MovedPoints
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
open scoped PolarWords
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n k : ℕ} {O Γ Γ' R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] [CommRing R] [CommRing R']
  {Pa : Patched E O} {K : Type} [Field K] [CharP K p] {e : ℕ → Bool} {z : List (S.LevelClassGroup → S.𝔸 O (k + 1))} {π : Γ →ₜ* S.LevelClassGroup}

theorem IsUltraMove.sum {δ : S.Tor (k + 1) →ₜ* Γ} {y : _ →+* R} (u : IsUltraMove Pa z δ y) {ι : Type} (s : Finset ι) {t} (a : ι → Iwasawa O Γ) {l : ι → S.LevelClassGroup → Iwasawa O Γ} {r : ι → R}
    (h : ∀ c, IsLetter (l c)) (v : ∀ c, Pa.LowVal z e δ y (conv t (l c)) (r c)) :
    IsLetter (∑ c ∈ s, a c • l c) ∧ Pa.LowVal z e δ y (conv t (∑ c ∈ s, a c • l c)) (∑ c ∈ s, base y (a c) * r c) := by
  induction s using Finset.cons_induction with
  | empty =>
    have : conv t (0 : S.LevelClassGroup → Iwasawa O Γ) = 0 := funext fun _ => Ideal.mem_bot.1 ((isLetter_const 0).integ_mem t fun _ => zero_mem _)
    simp only [Finset.sum_empty, this]
    exact ⟨isLetter_const 0, u.zero.2 (zero_mem _)⟩
  | cons c s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, conv_lin _ _ (h c) ih.1]
    exact ⟨((h c).smul _).add ih.1, u.lin _ ((h c).conv t) (ih.1.conv t) (v c) ih.2⟩

local instance : IsCNL (Iwasawa K S.LevelClassGroup) := {}

variable (K S) in
omit [CharP K p] in
theorem aug_onto : Function.Surjective (aug K S.LevelClassGroup).toRingHom := fun a => ⟨algebraMap K _ a, (aug K S.LevelClassGroup).commutes a⟩

theorem exists_taylor {B G : Type} [CommRing B] [CommGroup G] {δ : G →* B} (h : IsPatch p δ) (b : B →+* K) (π : G →* S.LevelClassGroup) :
    ∃ τ : B →+* Iwasawa K S.LevelClassGroup, (∀ g, τ (δ g) = algebraMap K _ (b (δ g)) * of K (π g)) ∧ ∀ a, aug K _ (τ a) = b a :=
  (patch_lift (aug_onto S K) h (((algebraMap K _).comp b).toMonoidHom.comp δ * (of K).comp π) b (by simp)).exists.imp fun _ h => ⟨h.1, RingHom.congr_fun h.2⟩

theorem base_movedPointPullback (y : (ℕ → Iwasawa O Γ') →+* R) (φ : Γ →ₜ* Γ') (g) : base (movedPointPullback y φ) (of O g) = base y (of O (φ g)) := congrArg y (funext fun _ => by simp)

theorem movedPointPullback_id (y : (ℕ → Iwasawa O Γ) →+* R) : movedPointPullback y (.id _) = y :=
  RingHom.ext fun a => congrArg y (funext fun m => RingHom.congr_fun (Pt.univ O _).pull_id (a m))

theorem taylor_val {δ : S.Tor N →ₜ* Γ} {y : _ →+* K} {y' : _ →+* Iwasawa K S.LevelClassGroup} (u : IsUltraMove Pa z (δ.comp (EisensteinContinuation₃.head S _ N)) y)
    (on : lowestRankIdeal Pa z (δ.comp (EisensteinContinuation₃.head S _ N)) e y = ⊥) {i : Fin N} (le : k + 1 ≤ i.1) (hπ : ∀ t, π (δ t) = S.art (t i)) {μ} (hμ : Pa.IsThetaZetaMeasure z e δ y i μ)
    (ha : ∀ a, aug K _ (y' a) = y a) (hc : ∀ g, base y' (of O g) = algebraMap K _ (base y (of O g)) * of K (π g)⁻¹) {f} (hf : S.IsFn f) {r}
    (v : Pa.LowVal z e (δ.comp (EisensteinContinuation₃.head S _ N)) y' (link Pa δ (k + 1) i f) r) : r = S.int ((Pt.univ K S.LevelClassGroup).taylor μ) f := by
  classical
  obtain ⟨Y, Y1, Y2⟩ := exists_taylor (S := S) ((patch O (Γ × S.LevelClassGroup)).comp (.pi p _ ℕ)) (movedPointPullback y (.fst _ _)) (.snd _ _)
  replace Y1 (g : Γ × S.LevelClassGroup) : base Y (of O g) = algebraMap K _ (base y (of O g.1)) * of K g.2 :=
    (Y1 g).trans (congrArg (algebraMap K _ · * _) (base_movedPointPullback y _ g))
  have ex (ρ : Γ →ₜ* S.LevelClassGroup) (x : _ →+* Iwasawa K S.LevelClassGroup) (ha : ∀ a, aug K _ (x a) = y a)
      (hc : ∀ g, base x (of O g) = algebraMap K _ (base y (of O g)) * of K (ρ g)) : movedPointPullback Y (.prod (.id Γ) ρ) = x :=
    patch_ext (aug_onto S K) ((patch O Γ).comp (.pi p _ ℕ)) (fun g => ((base_movedPointPullback Y _ g).trans (Y1 _)).trans (hc g).symm) fun a =>
      ((Y2 _).trans (RingHom.congr_fun ((movedPointPullback_movedPointPullback (δ := .prod (.id Γ) ρ) y (.fst _ _)).trans (movedPointPullback_id y)) a)).trans (ha a).symm
  have e1 := ex 1 ((algebraMap K _).comp y) (fun _ => (aug K S.LevelClassGroup).commutes _) fun _ => by simp
  have e2 := ex π⁻¹ y' ha hc
  set φ := ContinuousMonoidHom.prod (.id Γ) (1 : Γ →ₜ* S.LevelClassGroup)
  set ψ := ContinuousMonoidHom.prod (.id Γ) π⁻¹
  have hh {n} (h : n ≤ i.1) : ψ.comp (δ.comp (EisensteinContinuation₃.head S n N)) = φ.comp (δ.comp (EisensteinContinuation₃.head S n N)) :=
    ContinuousMonoidHom.ext fun t => Prod.ext rfl (inv_eq_one.2 ((hπ _).trans ((congrArg S.art (dif_neg (not_lt.2 h))).trans (map_one _))))
  have u1 : IsUltraMove Pa z _ (movedPointPullback Y φ) := e1 ▸ u.map _
  have U := isUltraMove_comp_iff.2 u1
  have A := (IsUltraMove.push (isUltraMove_comp_iff.1 (hh le ▸ U)) (isLetter_link hf)).2 (e2 ▸ v)
  rw [hh le, push_link _ hf, link, show (ψ.comp δ).comp (EisensteinContinuation₃.head S i N) = _ from hh le_rfl] at A
  have B {f} (hf : S.IsFn f) := (u1.push (isLetter_link hf)).2 (e1 ▸ u.val_map (algebraMap K _) (hμ f hf))
  refine int_ext fun V c => ?_
  have := Fintype.ofFinite (S.LevelClassGroup ⧸ V.toSubgroup)
  set q := (Iwasawa.proj (A := K) V).toRingHom
  have hq (g) : base (q.comp Y) (of O (1, g)) = .single (QuotientGroup.mk g) 1 := (congrArg q (Y1 _)).trans (by simp only [map_one, one_mul]; rfl)
  obtain ⟨s1, s2⟩ := (U.map q).sum (e := e) .univ (fun c : S.LevelClassGroup ⧸ V.toSubgroup => of O (1, c.out))
    (fun c => isLetter_divBy ((φ.comp δ).comp (S.glob i)) (hf.mul (isFn_ind V c)))
    fun c => U.val_map q (push_link (Pa := Pa) (δ := δ) (k := k + 1) (i := i) φ (hf.mul (isFn_ind V c)) ▸ B (hf.mul (isFn_ind V c)))
  have l2 := isLetter_divBy (O := O) ((ψ.comp δ).comp (S.glob i)) hf
  have C := (low_sub (U.val_map q A)).1 <| lowVal_iff.2 <| (U.map q).isLimitValue_congr le_rfl (fun _ => List.forall_mem_singleton.2 (s1.conv _))
    (fun _ => List.forall_mem_singleton.2 (l2.conv _)) (fun _ => .cons ((CongruentMeasures.refl _).conv s1 l2 fun g => by
      have : ((ψ.comp δ).comp (S.glob i) g)⁻¹ = (1, g) * ((φ.comp δ).comp (S.glob i) g)⁻¹ := Prod.ext (one_mul _).symm (by
        change (π (δ (S.emb i (S.sec g))))⁻¹⁻¹ = g * 1⁻¹
        simp [hπ, Fld.Lev.Sd.emb_apply, (BaseChange₃.hypU_of_full u.2.toFull).artin_section])
      rw [RingHom.sub_mem_ker_iff, Finset.sum_apply, Fintype.sum_eq_single (QuotientGroup.mk g) fun c h => by simp [divBy, ind, h.symm]]
      simp only [Pi.smul_apply, divBy, this, Pi.mul_apply, ind, toCl_out, if_true, mul_one, smul_eq_mul]
      simp only [Algebra.smul_def, map_mul, hq, QuotientGroup.out_eq']
      ring) .nil) (lowVal_iff.1 s2)
  rw [U.lowestRankIdeal_comp_ringHom, u1.lowestRankIdeal_comp_eq_pullback, e1, u.lowestRankIdeal_comp_ringHom, on, Ideal.map_bot, Ideal.map_bot, Ideal.mem_bot, sub_eq_zero] at C
  simp only [hq] at C
  rw [int_taylor _ hf (isFn_ind V c), int_ind]
  change (q r).coeff c = _
  rw [C]
  simp [q, Finsupp.single_apply]

theorem exists_second {η} (h : η ∈ S.homs ℤ_[p]) : ∃ J : Ideal (Iwasawa K S.LevelClassGroup), tors K _ ≤ J ∧
    (∀ a b, aug K _ a = 0 → aug K _ b = 0 → a * b ∈ J) ∧ ∀ a ∈ J, S.int a η = 0 := by
  have fn := isFn_of_mem h
  have lb (a b : Iwasawa K S.LevelClassGroup) : S.int (a * b) η = S.int a η * aug K _ b + aug K _ a * S.int b η := by
    simpa [int_one] using fn.int_mul a b ![η, 1] ![1, η] (by simp [Fin.forall_fin_two, fn, isFn_one]) (by simp [((mem_homs_padic S).1 h).1])
  let D : Iwasawa K S.LevelClassGroup →+ K := .mk' (S.int · η) fun a b => moment_add_left a b fn.continuous
  change ∀ a b, D (a * b) = D a * _ + _ * D b at lb
  have t (g : S.LevelClassGroup) (hg : IsOfFinOrder g) : D (of K g) = 0 := (measureIntegral_of fn.continuous g).trans (by
    obtain ⟨f, hf⟩ := (mem_homs_iff S).1 h
    simp [hf, (f.isOfFinOrder hg).eq_one'])
  refine ⟨⟨⟨⟨{a | aug K _ a = 0 ∧ D a = 0}, by simp +contextual⟩, by simp⟩, by simp +contextual [lb]⟩, Ideal.span_le.2 ?_, by simp +contextual [lb], fun _ h => h.2⟩
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨by simp, by rw [map_sub, t g hg, ← map_one (of K (G := S.LevelClassGroup)), t 1 .one, sub_zero]⟩

theorem bar_mem {η} (h : η ∈ S.homs ℤ_[p]) : PadicInt.toZMod ∘ η ∈ S.homs (ZMod p) :=
  ((mem_homs_iff S).1 h).elim fun f hf => (mem_homs_iff S).2 ⟨PadicInt.toZMod.toAddMonoidHom.toMultiplicative.comp f, fun g => congrArg _ (hf g)⟩

theorem der_bar {η} (h : η ∈ S.homs ℤ_[p]) (μ : Iwasawa K S.LevelClassGroup) : S.der μ (PadicInt.toZMod ∘ η) = S.int μ η := by
  simpa [sub_eq_zero] using der_toZMod μ h

variable [IsCNL R] [IsCNL R'] [PComplete p R] [CharP (ResidueField R) p]

theorem fib_of_taylor (hS : S.Ample) {W : Ideal R} (reg : IsRegularLocalRing (R ⧸ W)) (τ : R →+* Iwasawa (ResidueField R) S.LevelClassGroup)
    (ha : ∀ r, aug _ _ (τ r) = residue R r) (hW : W ≤ (tors _ _).comap τ) {μ c} (d : IsFibreTaylorCondition S μ) (hc : IsUnit c) {ν : Iwasawa R S.LevelClassGroup}
    (h : ∀ f, S.IsFn f → τ (S.int ν f) = c * S.int ((Pt.univ _ S.LevelClassGroup).taylor μ) f) : Fib S W ν := by
  have m {f} (hf : S.IsFn f) : S.int ν f ∈ maximalIdeal R ↔ S.int μ f = 0 := by
    rw [← residue_eq_zero_iff, ← ha, h f hf, map_mul, (hc.map _).mul_right_eq_zero, ← int_one, int_taylor _ hf isFn_one, mul_one]
  have one : τ (S.int ν 1) = c * μ := by rw [h 1 isFn_one, int_one, Pt.aug_taylor]; rfl
  obtain ⟨η, hη, ne⟩ := d.simple
  obtain ⟨J, J1, J2, J3⟩ := exists_second (K := ResidueField R) hη
  have n : S.int ν 1 ∉ W ⊔ maximalIdeal R ^ 2 := fun k => ne <| J3 _ <| (J.unit_mul_mem_iff_mem hc).1 <| one ▸
    sup_le (hW.trans (Ideal.comap_mono J1)) (by
      rw [sq, Ideal.mul_le]
      intro a h b k
      rw [← residue_eq_zero_iff, ← ha] at h k
      rw [Ideal.mem_comap, map_mul]; exact J2 _ _ h k) k
  obtain ⟨a, aU, ka⟩ := BaseChange₃.kummerClass_surjective_of_hypU hS.hypU (bar_mem hη)
  refine ⟨(m isFn_one).2 d.1, (m isFn_dε).2 d.2, ⟨a, aU, ka ▸ not_not.1 ((m (isFn_val (bar_mem hη))).not.2 ((der_bar hη μ).trans_ne ne))⟩,
    fun _ k => ((Common.isPrime_of_regular reg).2 k).resolve_left (mt Ideal.mem_sup_left n),
    fun _ k => ((Common.isPrime_of_regular (Common.regular_cut reg ((m isFn_one).2 d.1) n)).2 k).resolve_left fun k => d.ne ?_⟩
  rw [← Ideal.unit_mul_mem_iff_mem _ hc, ← h _ isFn_dε]
  refine sup_le (hW.trans (Ideal.comap_mono le_sup_right)) ((Ideal.span_singleton_le_iff_mem _).2 ?_) k
  exact Ideal.mem_sup_left (Ideal.mem_span_singleton'.2 ⟨c, one.symm⟩)

theorem fibre [FFinite p R] [FFinite p R'] {δ : S.Tor (n + 2) →ₜ* Γ} {y : _ →+* R} {y₀ : Pt O _ R'} {ι} (o : IsOverStalk δ (base y) y₀ ι)
    (u : IsUltraMove Pa z (δ.comp (EisensteinContinuation₃.head S _ _)) y) (on : lowestRankIdeal Pa z (δ.comp (EisensteinContinuation₃.head S _ _)) e ((residue R).comp y) = ⊥) (le : k ≤ n)
    (hπ : ∀ t, π (δ t) = S.art (t (Fin.last _))) {𝔟 : Ideal (Iwasawa O Γ)}
    (h𝔟 : 𝔟 ≤ Ideal.span {(p : Iwasawa O Γ)} ⊔ augIdeal O {g | π g = 1 ∧ of O g - 1 ∈ (base y).centre}) {μ ν c} (hμ : Pa.IsThetaZetaMeasure z e δ y (Fin.last _) μ)
    (d : IsFibreTaylorCondition S (mapCoeff _ (residue R) μ)) (hc : IsUnit c) (hν : ∀ f, S.IsFn f → S.int ν f - c * S.int μ f ∈ (maximalIdeal R').map ι ⊔ 𝔟.map (base y)) :
    Fib S ((maximalIdeal R').map ι ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map ((base y).pull δ) ⊔ (tors O Γ).map (base y)) ν := by
  have reg := Sd.regular_fibre o rfl
  obtain ⟨τ, t1, t2⟩ := exists_taylor (S := S) ((patch O Γ).comp o.stalk.etale) (residue R) (π⁻¹).toMonoidHom
  change ∀ g, τ (base y (of O g)) = algebraMap _ _ (residue R (base y (of O g))) * of _ (π g)⁻¹ at t1
  have t3 {g} (h : of O g - 1 ∈ (base y).centre) : τ (base y (of O g - 1)) = of _ (π g)⁻¹ - 1 := by
    have := (residue_eq_zero_iff _).2 h
    simp only [map_sub, map_one, sub_eq_zero] at this ⊢
    rw [t1, this, map_one, one_mul]
  have t4 : (maximalIdeal R').map ι ≤ RingHom.ker τ := by
    have e : τ.comp ι = (algebraMap _ _).comp ((residue R).comp ι) := patch_ext (aug_onto S _) ((patch O _).comp o.stalk₀.etale) (fun g => by
      have : ι (y₀ (of O g)) = base y (of O (δ (S.trunc _ g))) := (RingHom.congr_fun o.comm _).trans (congrArg (base y) (by simp))
      change τ (ι (y₀ (of O g))) = algebraMap _ _ (residue R (ι (y₀ (of O g))))
      rw [this, t1, hπ, Fld.Lev.Sd.trunc_apply, Fin.snoc_last, map_one, inv_one, map_one, mul_one]) fun _ => (t2 _).trans ((aug _ S.LevelClassGroup).commutes _).symm
    have := o.loc
    exact Ideal.map_le_iff_le_comap.2 fun a h => (RingHom.congr_fun e a).trans (by simp [(residue_eq_zero_iff _).2 (map_nonunit ι a h)])
  refine fib_of_taylor o.full reg τ t2 (sup_le (sup_le (t4.trans (Ideal.comap_mono bot_le)) ?_) ?_) d (hc.map τ) fun f hf => ?_
  · refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun x hx => ?_)
    have : push O δ x ∈ (base y).centre := o.global (Ideal.subset_span hx)
    obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hx
    change τ (base y (push O δ _)) ∈ tors _ _
    rw [map_sub (push O δ), map_one, push_of] at this ⊢
    rw [t3 this]
    simp [hπ, Fld.Lev.Sd.emb_apply, (mem_U S).1 ha]
  · refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun x hx => ?_)
    have : x ∈ (base y).centre := le_maximalIdeal (Common.isPrime_of_regular reg).1 (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.subset_span hx)))
    obtain ⟨g, hg, rfl⟩ := hx
    exact Ideal.subset_span ⟨(π g)⁻¹, (π⁻¹).toMonoidHom.isOfFinOrder hg, (t3 this).symm⟩
  · rw [← taylor_val (y' := τ.comp y) (u.map (residue R)) on (i := Fin.last _) (by simpa using le) hπ (u.isL_mapCoeff hμ _) (fun _ => t2 _) t1 hf
      (u.val_map τ (hμ f hf)), ← map_mul, ← RingHom.sub_mem_ker_iff]
    refine sup_le t4 (Ideal.map_le_iff_le_comap.2 (h𝔟.trans (sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)))) (hν f hf)
    · rintro _ rfl
      exact (map_natCast (τ.comp (base y)) p).trans (by rw [← map_natCast (algebraMap (ResidueField R) _), CharP.cast_eq_zero, map_zero])
    · rintro _ ⟨g, hg, rfl⟩
      exact (t3 hg.2).trans (by simp [hg.1])

end ArtinAllFields.CyclicPatchedModules.MovedPoints
