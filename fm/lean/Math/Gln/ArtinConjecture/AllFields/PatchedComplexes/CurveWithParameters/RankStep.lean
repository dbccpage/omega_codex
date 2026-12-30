import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Sheet
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Continuation
import Gln.ArtinConjecture.AllFields.PatchedComplexes.CommonCurve.Main
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Reflection.Consequences
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.DerivativeCondition
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.LeadingCoefficient
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Reflection
namespace ArtinAllFields.CyclicPatchedModules.Cv
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
  {R : Type} [CommRing R] {v : S.primes} {s : σ.B →+* σ.B}

theorem endValue_eq_aug_add_integral (b : Bool) (μ : Iwasawa R S.LevelClassGroup) : S.endLValue b μ = aug R _ μ + (if b then (F.q : R) else 0) * S.int μ F.dε := by simp [endLValue]

theorem endValue_mem_of_sub_mem [PComplete p R] {μ u θ : Iwasawa R S.LevelClassGroup} {J : Ideal R} (h : μ - u * θ ∈ J.map (algebraMap R _) ⊔ tors R S.LevelClassGroup) {b} (m : S.endLValue b θ ∈ J) :
    S.endLValue b μ ∈ J ∧ (S.int θ F.dε ∈ J → S.int μ F.dε ∈ J) := by
  have ct := (isFn_dε (S := S)).continuous
  let d : Iwasawa R S.LevelClassGroup →ₗ[R] R := ⟨⟨(S.int · F.dε), fun _ _ => moment_add_left _ _ ct⟩, fun _ _ => moment_smul_left _ ct _⟩
  have mul (μ ν) : d (μ * ν) = d μ * aug R _ ν + (aug R _ μ + F.q * d μ) * d ν := int_dε_mul ..
  have z (g) (h : IsOfFinOrder g) : d (of R g) = 0 := (measureIntegral_of ct g).trans (by rw [Function.comp, S1.dε_torsion' (S := S) (by rwa [S.toCl_out]), map_zero])
  have one : d 1 = 0 := by simpa using z 1 .one
  let N : Ideal (Iwasawa R S.LevelClassGroup) := ⟨⟨⟨{μ | Ideal.Quotient.mk J (aug R _ μ) = 0 ∧ Ideal.Quotient.mk J (d μ) = 0}, by simp +contextual⟩, by simp⟩,
    fun _ _ ⟨a, b⟩ => ⟨by simp [a], by simp [mul, a, b]⟩⟩
  obtain ⟨x, y⟩ := sup_le (c := N) (Ideal.map_le_of_le_comap fun r m => by constructor <;> simp [Algebra.algebraMap_eq_smul_one, one, Ideal.Quotient.eq_zero_iff_mem.2 m])
    (augIdeal_le.2 fun g m => ⟨by simp, by simp [z g m, one]⟩) h
  have e (μ) : S.int μ F.dε = d μ := rfl
  rw [endValue_eq_aug_add_integral] at m ⊢
  cases b <;> simp only [← Ideal.Quotient.eq_zero_iff_mem, e, map_sub, mul, map_mul, map_add, map_zero, if_true, Bool.false_eq_true, if_false] at x y m ⊢ <;>
    clear_value d <;> clear * - x y m <;> grobner

theorem tors_under (f : σ.B →+* R) {P Q : Ideal R} (prP : P.IsPrime) (np : (p : R) ∉ P) (h : (tors O _).map σ.δ ≤ P.comap f) (pr : Q.IsPrime) (le : Q ≤ P) :
    (tors O _).map σ.δ ≤ Q.comap f := by
  simp only [Ideal.map_le_iff_le_comap, tors, augIdeal_le, Ideal.mem_comap, map_sub, map_one] at h ⊢
  intro g m
  obtain ⟨k, e⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) m
  refine (pr.mem_or_mem_of_mul_eq_zero ((geom_sum_mul _ (p ^ k)).trans (by simp only [← map_pow, e, map_one, sub_self]))).resolve_left fun l => np (prP.mem_of_pow_mem k ?_)
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem.2 (le l)]
  simp [Ideal.Quotient.eq.2 (h g m)]

theorem subsequentRankIdeal_le_comap (sp : σ.IsReflectionTransition v j.castSucc s) : σ.subsequentParameterIdeal ≤ σ.subsequentParameterIdeal.comap s := (WildCollision.subsequentParameterIdeal_le_iff σ).2 fun i lt x m => by
  rw [Ideal.mem_comap, Spot.u, map_sub, map_one, WildCollision.s_chr sp, WildCollision.perm_emb, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_succ.trans lt).ne' lt.ne', div_self', mul_one]
  exact (WildCollision.subsequentParameterIdeal_le_iff σ).1 le_rfl i lt x m

theorem coll_le (hc : ∀ g, S.art (c g) = g) (av : ∀ g, S.proj v (c g) = 1) (sp : σ.IsReflectionTransition v j.castSucc s) {J} (l : σ.I ≤ J) (l' : σ.I ≤ J.comap s) :
    σ.coll v j.castSucc ≤ J := (WildCollision.coll_le σ).2 fun x => by
  have m := WildCollision.u_mem σ (a := S.incl v.1 x / c (S.art (S.incl v.1 x))) (show S.art _ = 1 by rw [map_div, hc, div_self'])
  have := J.sub_mem (Ideal.mem_comap.1 (l' m)) (l m)
  rwa [WildCollision.s_sub sp, Ideal.unit_mul_mem_iff_mem _ (Units.isUnit _), WildCollision.part_eq, map_div, av, div_one, proj_incl] at this

theorem perm_apply {N} (i k l : Fin N) (t : S.Tor N) : S.perm v (.swap i k) t l = t l * S.incl v.1 (S.proj v (t (Equiv.swap i k l) / t l)) := by
  classical
  rw [← WildCollision.part_eq]
  refine funext fun w => show S.proj w (S.part {v}ᶜ (t l) * S.part {v} (t (Equiv.swap i k l))) = S.proj w (t l * _) from ?_
  by_cases h : w ∈ ({v} : Set _) <;> simp only [map_mul, map_div, proj_part, Set.mem_compl_iff, h] <;> simp

theorem perm_root {N} {i k : Fin N} (ne : i ≠ k) (t : S.Tor N) : ∃ h, S.perm v (.swap i k) t = t * S.coroot v i k h := by
  refine ⟨S.proj v (t k / t i), funext fun l => (perm_apply ..).trans (congrArg (t l * ·) ?_)⟩
  change _ = Pi.mulSingle (M := fun _ => S.H) i (S.incl v.1 _) l / Pi.mulSingle (M := fun _ => S.H) k (S.incl v.1 _) l
  by_cases a : l = i <;> by_cases b : l = k <;> simp_all [Equiv.swap_apply_def]

theorem perm_head {N m} (le : m ≤ N) (i k : Fin m) : (S.perm v (.swap (i.castLE le) (k.castLE le))).comp (head S m N) = (head S m N).comp (S.perm v (.swap i k)) := by
  refine ContinuousMonoidHom.ext fun t => funext fun l => show S.perm v _ (head S m N t) l = head S m N (S.perm v _ t) l from ?_
  by_cases h : l.1 < m
  · obtain ⟨l, rfl⟩ : ∃ x : Fin m, x.castLE le = l := ⟨⟨l, h⟩, rfl⟩
    have (t) (l : Fin m) : head S m N t (l.castLE le) = t l := dif_pos l.2
    simp only [perm_apply, (Fin.castLE_injective le).swap_apply, this]
  · rw [perm_apply, Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact h i.2) (by rintro rfl; exact h k.2)]
    simp [Sh.head_apply, h]

variable (H : IsReal Pa Th) (a : At Pa σ 𝔤 c)

theorem base_pt : base a.pt = a.f.comp σ.δ := congrArg a.f.comp a.base_eq

theorem stalk : IsStalk p (base a.pt) (residue a.R) := base_pt a ▸ ⟨a.cnl, a.stalk.surj, a.stalk.etale.comp σ.stalk.etale, σ.stalk.flat.comp a.stalk.flat⟩

open scoped MovedPoints in
theorem isCohenMacaulay_ring : IsCM a.R :=
  have : FFinite p a.R := .of_completeNoetherianLocal _ _
  (stalk a).etale.isCohenMacaulay_of_pEtale_of_mem_jacobson (maximalIdeal_le_jacobson _ (PComplete.mem_maximalIdeal p _))

theorem cancel {d x} (nd : d ∉ 𝔤.comap σ.π) {J : Ideal a.R} (m : d * x ∈ J.comap a.f) : x ∈ J.comap a.f := by
  rwa [Ideal.mem_comap, map_mul, Ideal.unit_mul_mem_iff_mem _ (notMem_maximalIdeal.1 fun m => nd (a.centre.le m))] at m

theorem exists_X_le_iff_X_le_and_mem {e} (sm : a.Smooth e) : ∃ x y : Fin (n + 1) → a.R, ∀ J : Ideal a.R, σ.subsequentParameterIdeal ≤ J.comap a.f →
    (a.X (n + 2) ≤ J ↔ a.X (j + 2) ≤ J ∧ ∀ i > j, x i ∈ J ∧ y i ∈ J) := by
  choose! ν _ h using sm.later
  refine ⟨fun i => S.int (ν i) 1, fun i => S.int (ν i) F.dε, fun J l => ?_⟩
  have key (P : ℕ → Prop) (Q : Fin (n + 1) → Prop) (st : ∀ i > j, P (i + 2) ↔ P (i + 1) ∧ Q i) (m) (lo : j.1 ≤ m) (hi : m ≤ n) :
      P (m + 2) ↔ P (j + 2) ∧ ∀ i > j, i.1 ≤ m → Q i := by
    induction m, lo using Nat.le_induction with
    | base => exact (and_iff_left fun i a b => by omega).symm
    | succ m lo ih =>
      rw [st ⟨m + 1, by omega⟩ (Nat.lt_succ_of_le lo), ih (by omega), and_assoc]
      exact and_congr_right' ⟨fun ⟨a, b⟩ i u w => (Nat.le_succ_iff.1 w).elim (a i u) fun e => (congrArg Q (Fin.ext e)).mpr b,
        fun a => ⟨fun i u w => a i u (by omega), a _ (Nat.lt_succ_of_le lo) le_rfl⟩⟩
  refine (key (a.X · ≤ J) _ (fun i lt => ?_) n j.is_le le_rfl).trans (and_congr_right' (forall₂_congr fun i _ => imp_iff_right i.is_le))
  have : (S.GlobalCharacterIdeal O i.succ).map (σ.δ.map a.f) ≤ J := (Ideal.map_map σ.δ a.f).ge.trans (Ideal.map_le_of_le_comap ((Sh.map_IU_le_of_succ_lt (Fin.succ_lt_succ_iff.2 lt)).trans l))
  simpa only [sup_le_iff, this, and_true, Sh.pair_le, eq_iff_iff] using congrArg (· ≤ J) (h i lt)

include H

theorem good_first (e) : Pa.IsGoodPt a.z e (head S (j + 2) (n + 2)) a.pt := (a.good e).head H.imports (i := j + 2) (by omega) (by omega)

theorem X_min {e} (sm : a.Smooth e) (en) : a.X (j + 2) ∈ (a.T en (j + 2)).minimalPrimes ∧ (p : a.R) ∉ a.X (j + 2) ∧ (tors O _).map σ.δ ≤ (a.X (j + 2)).comap a.f := by
  obtain ⟨reg, np⟩ := sm.regular (j + 2) (by omega) (by omega)
  have pr := (Ideal.Quotient.isDomain_iff_prime (a.X (j + 2))).1 (by first | infer_instance | exact ArtinAllFields.RegularLocalRings.isDomain _)
  have ag (e e') := a.agree H e e' (i := j + 2) (by omega) (by omega)
  have up {J} (m : ℕ) (h : a.bdry (j + 2) ^ m * J ≤ a.T₀ (fun _ => true) (j + 2)) : J ≤ a.X (j + 2) :=
    le_iSup_of_le m fun x hx => Submodule.mem_colon.2 fun y hy => h (Ideal.mul_mem_mul_rev hy hx)
  have tr := Ideal.le_comap_of_map_le (up 0 (by rw [pow_zero, one_mul]; exact (Ideal.map_map σ.δ a.f).trans_le le_sup_right))
  obtain ⟨m, dn⟩ : ∃ m : ℕ, a.bdry (j + 2) ^ m * a.X (j + 2) ≤ a.T₀ (fun _ => true) (j + 2) := by
    obtain ⟨m, h⟩ := (IsNoetherian.noetherian (a.X (j + 2))).stabilizes_of_iSup_eq ⟨fun m => (a.T₀ (fun _ => true) (j + 2)).colon (a.bdry (j + 2) ^ m : Ideal a.R),
      fun _ _ l => Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right l)⟩ rfl
    exact ⟨m, mul_comm (a.X _) _ ▸ Ideal.mul_le.2 fun x hx => Submodule.mem_colon.1 (h.le hx)⟩
  refine ⟨⟨⟨pr, up _ ((ag en _).choose_spec.trans le_sup_left)⟩, fun Q ⟨pQ, l⟩ le => ?_⟩, np, tr⟩
  have can {J} {k : ℕ} (h : a.bdry (j + 2) ^ k * J ≤ Q) : J ≤ Q := (pQ.mul_le.1 h).resolve_left fun h => pr.1 (top_unique (up (m + 1) (by
    rw [Ideal.mul_top, pow_succ]; exact (Ideal.mul_mono_right ((pQ.le_of_pow_le h).trans le)).trans dn)))
  exact can (dn.trans (sup_le (can ((ag _ en).choose_spec.trans l)) ((Ideal.map_map σ.δ a.f).ge.trans (Ideal.map_le_of_le_comap (tors_under a.f pr np tr pQ le)))))

theorem transfer {e} (sm : a.Smooth e) (M : e.GoodMoves) (good : σ.eis.Good 𝔤) (le : e.𝔢 ≤ 𝔤) {J} (hX : a.X (n + 2) ≤ J) (l : σ.subsequentParameterIdeal ≤ J.comap a.f) :
    (σ.subsequentParameterIdeal.map e.φ).comap e.φ ≤ J.comap a.f ∧ (σ.I ≤ J.comap a.f → RingHom.ker σ.π ≤ J.comap a.f) := by
  have P := H.partI
  have := good.prime
  have := sm.eis_regular
  obtain ⟨a₀, un⟩ := Eis.Germ.exists_derivative_L_notMem (e.good P)
  obtain ⟨a₁, ha⟩ := Eis.Germ.exists_derivative_L_notMem good
  replace un := notMem_maximalIdeal.1 un
  obtain ⟨γ, -, lead⟩ := e.exists_ratio P un
  obtain ⟨r, ⟨ι⟩⟩ := Finite.exists_equiv_fin (Set.Ioi j)
  choose b hb using fun i => ContinuationLifting.exists_isT σ (ι.symm i).2.ne'
  obtain ⟨G, Gπ, -, -, Gw, Gu, -, Gm, Gl, -⟩ := e.exists_germ P M (e.site P (.inr good) le) un lead ι.symm b hb
  have box {R : Type} [CommRing R] (w : Fin r → R) : Box.box w 0 = ideal w := by simp [Box.box]
  have key (x) (h : ∀ N : ℕ, ∃ k : ℕ, e.φ x ∈ .span {G.t ^ k} ⊔ ideal (e.φ ∘ G.w) ∧ (k = N ∨ G.u a₁ ^ k ∈ J.comap a.f)) : a.f x ∈ J := by
    have (N : ℕ) : a.f x ∈ J ⊔ a.𝔧 ^ N := by
      have up (x) (m : e.φ x ∈ G.𝔪 ^ N) : x ∈ (J ⊔ a.𝔧 ^ N).comap a.f := sup_le_sup_right hX _ ((At.mem_iff H sm N x).1 (Gm ▸ m))
      obtain ⟨k, m, o⟩ := h N
      obtain ⟨d, nd, y, hy, m⟩ := G.strict le_rfl good ha (regAt_map x) (j := k) (N := N) (μ := 0) (by rw [Box.mon_zero, mul_one, box, ← sup_assoc]; exact Ideal.mem_sup_left m) N
      rw [Box.mon_zero, mul_one, box] at hy
      rw [← map_mul, ← map_sub] at m
      rw [Gπ] at nd
      refine cancel a nd ((Submodule.sub_mem_iff_left _ (sup_le (c := Ideal.comap a.f _) ((Ideal.span_singleton_le_iff_mem _).2 ?_) (sup_le (Box.ideal_le.2 fun i => ?_) fun x m => ?_) hy)).1 (up _ m))
      · exact o.elim (fun h => up _ (by rw [h, map_pow]; exact Ideal.pow_mem_pow (G.u_mem_𝔪 _) _)) fun m => Ideal.mem_sup_left (S := J) m
      · rw [Gw]; exact Ideal.mem_sup_left (S := J) ((WildCollision.subsequentParameterIdeal_le_iff σ).1 l _ (Fin.succ_lt_succ_iff.2 (ι.symm i).2) _ (hb i).1)
      · exact up _ (Ideal.pow_right_mono (G.params_le a₁) N ((Ideal.map_pow ..).le (Ideal.mem_map_of_mem e.φ m)))
    have ne : a.𝔧 ≠ ⊤ := ne_top_of_le_ne_top (b := a.X (n + 2) ⊔ a.𝔧) (Ideal.Quotient.nontrivial_iff.1 inferInstance) le_sup_right
    refine Ideal.Quotient.eq_zero_iff_mem.1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := a.R ⧸ J) _ ne).le ((Submodule.mem_iInf _).2 fun N => ?_))
    rw [Ideal.smul_top_eq_map]
    exact Ideal.mem_quotient_iff_mem_sup.2 (sup_comm J _ ▸ this N)
  refine ⟨fun x m => key x fun N => ⟨N, Ideal.mem_sup_right (Gl.ge m), .inl rfl⟩, fun i x m => key x fun _ => ⟨1, ?_, .inr ?_⟩⟩
  · rw [pow_one, ← Box.ideal_cons, ← G.ker, RingHom.mem_ker, G.comm, Gπ, m, map_zero]
  · rw [pow_one, Gu]; exact i (WildCollision.u_mem σ a₁.2.1)

theorem T_low_le (off : σ.Off (j + 1) (𝔤.comap σ.π)) {J : Ideal a.R} (tr : (tors O _).map σ.δ ≤ J.comap a.f) :
    a.T (fun _ => true) (j + 1) ≤ J ↔ Th.sheet (σ.δ.pull (head S (j + 1) _)) ≤ J.comap a.f := by
  have near := Sh.spot_near σ
  have P := H.partI.atLevel σ.large j
  have eq : _ = Pa.toEnds.hat (fun _ => true) _ := Reflection₂.T_eq_hat (by first | exact H.partI | exact Sd.partI H.imports) (by first | exact H.partI | exact Sd.partI H.imports) H.gives σ.large near
  rw [a.T_low H, ← eq, Ideal.map_le_iff_le_comap]
  refine ⟨fun l => ?_, (le_sup_left.trans (H.partI.le_sheet σ.large near)).trans⟩
  obtain ⟨d, md, nd⟩ := SetLike.not_le_iff_exists.1 (mt Ideal.map_le_of_le_comap off)
  replace l := sup_le l ((Sh.tors_head (k := j + 1) σ.δ).trans tr)
  obtain ⟨R₀, _, _, _, y₀, ι, st, loc, -, com, -⟩ := exists_lowStalk (S := S) (WildCollision.p_mem σ) (movedPointPullback a.y (head S (j + 1) (n + 2)))
  have e : σ.δ.pull (head S (j + 1) _) = (base y₀).map ι := by rw [← a.base_eq]; exact (congrArg base com).symm
  generalize base y₀ = x at e st
  rw [e] at l nd near ⊢
  have cen : (x.map ι).centre = x.centre := congrArg (Ideal.comap x) (maximalIdeal_comap ι)
  have near₀ : S.Near x := .of_complete (cen ▸ near.seed)
  rw [P.T_map x ι near₀ near, show (tors O _).map (x.map ι) = _ from (Ideal.map_map x ι).symm, ← Ideal.map_sup] at l
  rw [P.sheet_map x ι near₀ near]
  refine Ideal.map_le_of_le_comap fun r m => ?_
  obtain ⟨k, m⟩ := (P.mem_sheet x near₀ st.flat r).1 m
  have m := l (Ideal.mem_map_of_mem ι (m _ (Ideal.pow_mem_pow md k)))
  rw [map_mul, map_pow, map_pow] at m
  have pr : (𝔤.comap σ.π).IsPrime := a.centre ▸ inferInstance
  exact cancel a (fun m => nd (pr.mem_of_pow_mem k m)) m

theorem rung (off : σ.Off (j + 1) (𝔤.comap σ.π)) (b : Bool) : ∃ (e : ℕ → Bool) (t γ γ' : a.R), e (j + 1) = b ∧ IsCM (a.R ⧸ a.T e (j + 2)) ∧
    Ann (a.T e (j + 2)) t γ' ∧ Ann (a.T e (j + 2)) γ' t ∧ t * γ ∈ a.T e (j + 2) ⊔ ((tors O _).map σ.δ).map a.f ∧ t ∈ σ.I.map a.f ∧
    σ.I ≤ (a.T e (j + 2) ⊔ .span {t}).comap a.f ∧ ∀ J : Ideal a.R, (tors O _).map σ.δ ≤ J.comap a.f →
      (a.T e (j + 2) ⊔ .span {t} ≤ J ↔ Th.sheet (σ.δ.pull (head S (j + 1) _)) ≤ J.comap a.f ∧ σ.I ≤ J.comap a.f ∧ S.endLValue b (specialPointMeasure σ) ∈ J.comap a.f) ∧
      (a.T e (j + 2) ⊔ .span {t} ≤ J → γ ∈ J → S.int (specialPointMeasure σ) F.dε ∈ J.comap a.f) := by
  have := (Sh.spot_near σ).pComplete
  obtain ⟨μ, u, cg, -, rg⟩ := a.exists_isRankStep_first_rank H fun _ => true
  obtain ⟨z, ord, si, -, st⟩ := rg b
  have eI : Ideal.span (.range fun x : S.U => a.f (σ.δ.chr (S.emb j.succ x)) - 1) = σ.I.map a.f := ((Ideal.map_map σ.δ a.f).trans (Sd.point_map_parameterIdeal_eq_span (σ.δ.map a.f) _)).symm
  have eL : (S.int (mapCoeff _ a.f μ) 1 + if b then F.q * S.int (mapCoeff _ a.f μ) F.dε else 0) = a.f (S.endLValue b μ) := by
    rw [← map_int _ isFn_one, ← map_int _ isFn_dε, int_one]; cases b <;> simp [endLValue]
  rw [eI, eL, ← map_int _ isFn_dε] at si st
  obtain ⟨x, -, un⟩ := si.unit
  have quot := st.quot x un
  obtain ⟨γ, hγ⟩ := CommonCurve.mem_sup.1 (quot.ge (Ideal.mem_sup_left (st.u_mem z)))
  rw [mul_comm] at hγ
  obtain ⟨k, pow⟩ := σ.eis.pow
  rw [σ.p_eq, σ.q_eq] at pow
  have zq : S.emb j.succ z ^ F.q = 1 := by rw [← map_pow, ← Subgroup.coe_pow, ← ord, pow_orderOf_eq_one]; exact map_one _
  obtain ⟨ann, ann'⟩ := st.ann ⟨Fact.out, fun h => σ.eis.odd (σ.p_eq.trans h), ⟨k, pow⟩, PComplete.mem_maximalIdeal p _,
    by rw [add_sub_cancel, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, zq, map_one]; exact map_one _⟩ si un hγ
  refine ⟨_, _, γ, _, Function.update_self .., st.cm, ann, ann', (Submodule.sub_mem_iff_right _ (Ideal.mem_sup_right ?_)).1 (Ideal.mem_sup_left hγ),
    eI.le (Ideal.subset_span ⟨x, rfl⟩), Ideal.le_comap_of_map_le (le_sup_right.trans (le_sup_left.trans quot.ge)), fun J tr => ?_⟩
  · rw [← map_one a.f, ← map_sub, tors, Pt.map_augIdeal]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow ▸ NeZero.pos _, zq⟩, rfl⟩)
  have fw (h : Th.sheet (σ.δ.pull (head S (j + 1) _)) ≤ J.comap a.f) := sup_le_sup_right (α := Ideal (Iwasawa σ.B S.LevelClassGroup)) (Ideal.map_mono (f := algebraMap σ.B (Iwasawa σ.B S.LevelClassGroup)) (sup_le h tr)) _ cg
  have bw (h) := Ideal.mul_mem_left _ (-u⁻¹.1) (fw h)
  rw [neg_mul, mul_sub, Units.inv_mul_cancel_left, neg_sub] at bw
  have gam := congrArg (· ≤ J) (st.gamma x γ un hγ)
  rw [quot]
  simp only [sup_le_iff, Sh.pair_le, Ideal.span_singleton_le_iff_mem, T_low_le H a off tr, Ideal.map_le_iff_le_comap, and_assoc] at gam ⊢
  exact ⟨and_congr_right fun h => and_congr_right' ⟨fun m => (endValue_mem_of_sub_mem (bw h) m).1, fun m => (endValue_mem_of_sub_mem (fw h) m).1⟩,
    fun ⟨h, i, m⟩ g => (endValue_mem_of_sub_mem (bw h) m).2 (gam.mp ⟨h, i, m, g⟩).2.2.2⟩

theorem bruhat (av : ∀ g, S.proj v (c g) = 1) (sp : σ.IsReflectionTransition v j.castSucc s) (wild : v.1.place ∈ pPlaces p) (off : σ.Off (j + 1) (𝔤.comap σ.π))
    (coll : σ.coll v j.castSucc ≤ (maximalIdeal a.R).comap a.f) {e : ℕ → Bool} (he : e (j + 1) ↔ v.1.place ∉ E.P) (cm : IsCM (a.R ⧸ a.T e (j + 2))) {t γ}
    (ann : Ann (a.T e (j + 2)) t γ) (ann' : Ann (a.T e (j + 2)) γ t) : ∃ ρ : a.R →+* a.R, ρ.comp a.f = a.f.comp s ∧ ∀ Q : Ideal a.R, Q.IsPrime → (p : a.R) ∉ Q →
      a.T e (j + 2) ⊔ .span {t} ≤ Q → σ.coll v j.castSucc ≤ Q.comap a.f → v.1.place.locDeg F.G + 1 ≤ (Q.map (Ideal.Quotient.mk (a.T e (j + 2)))).height →
      ∃ C < Q, C.IsPrime ∧ a.T e (j + 2) ⊔ (a.T e (j + 2) ⊔ .span {t}).map ρ ≤ C := by
  have le : j.1 + 2 ≤ n + 2 := by omega
  have Ile {Q : Ideal a.R} (h : σ.coll v j.castSucc ≤ Q.comap a.f) : (augIdeal O (.range (S.coroot v j.castSucc j.succ))).map (base a.pt) ≤ Q := by
    rw [Ideal.map_le_iff_le_comap, base_pt, ← Ideal.comap_comap, augIdeal_le]
    rintro _ ⟨x, rfl⟩
    rw [Ideal.mem_comap, map_sub, map_one]; exact (WildCollision.coll_le σ).1 h x
  have pm := PComplete.mem_maximalIdeal p a.R
  obtain ⟨ρ, hρ, inv, cg⟩ := exists_reflection (stalk a) pm v _ _ rfl (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (Ile coll))
  refine ⟨ρ, σ.stalk.etale.ext (maximalIdeal _) (Ideal.le_radical pm) ?_ fun x => ?_, fun Q pr np l cQ ht => ?_⟩
  · refine .trans ?_ (congrArg a.f.comp sp.map).symm
    rw [← a.base_eq]; exact congrArg base hρ
  · have := sub_mem (Ile coll (cg (a.f x))) (Ideal.mem_comap.1 (coll (WildCollision.sub_mem_coll sp x)))
    rwa [map_sub, sub_sub_sub_cancel_right] at this
  have g := good_first H a e
  obtain ⟨w, hw, -, thr⟩ := g.exists_word H.imports g a.sec
  obtain ⟨val, df⟩ := g.defines H.imports hw
  have one := g.oneModule H.imports (stalk a) hw
  obtain ⟨m, min⟩ : ∃ m : OperatorCalculus.Summand a.pt (Pa.onSeq (head S (j + 2) _) e w), OperatorCalculus.Minimal m.P := OperatorCalculus.exists_summand one.cuts.riesz
  obtain ⟨ε, top⟩ := df.top m min
  obtain ⟨𝒮, b, sup, ign, un, hb⟩ := a.sat sp off (coll.trans a.centre.le) he
  have cor (h) : head S (j + 2) _ (S.coroot v (Fin.last j).castSucc (Fin.last j).succ h) = S.coroot v j.castSucc j.succ h :=
    (map_div (head S _ _) (S.emb _ _) (S.emb _ _)).trans (congrArg₂ (· / ·) (Sh.head_emb le _ _) (Sh.head_emb le _ _))
  have fix : (S.perm v (.swap j.castSucc j.succ)).comp ((head S (j + 2) _).comp (torMap _ c)) = (head S (j + 2) _).comp (torMap _ c) := ContinuousMonoidHom.ext fun x => by
    have this (i) : S.proj v (head S (j + 2) (n + 2) (torMap _ c x) i) = 1 := by rw [Sh.head_apply]; split; exacts [av _, map_one _]
    exact funext fun i => (perm_apply _ _ i (head S (j + 2) _ (torMap _ c x))).trans (by rw [map_div, this, this, div_one, map_one]; exact mul_one _)
  obtain ⟨_, k, M, br, -⟩ := H.imports.bruhat σ.large.toFull (δ := head S (j + 2) (n + 2)) sup ign hb (τ := S.perm v (.swap j.castSucc j.succ))
    (fun x => funext fun i => by simp [perm_apply, mul_assoc])
    (fun i l h => ⟨hw.letter i l h, funext fun x => by obtain ⟨y, e : push O _ y = _⟩ := thr a.through i l h x; rw [Function.comp, ← e, push_push, fix]⟩)
    hρ inv rfl wild (i := Fin.last j) (perm_head le (Fin.last j).castSucc (Fin.last j).succ) (by simpa only [cor] using perm_root Fin.castSucc_lt_succ.ne)
    (congrArg (fun f => (augIdeal O (.range f)).map (base a.pt)) (funext cor).symm) cg m
  obtain ⟨C, lt, pr, l, -⟩ := CommonCurve.main (𝔞 := a.T e (j + 2)) br ⟨fun i => ⟨m.finite i, m.free i⟩, top.above,
      (Compression₂.isTop_iff top.above).2 ⟨ε, top.surj, fun y => (top.exact y).trans Compression₂.mem_bdy_bot_iff_mem_range.symm⟩, fun i l => (Compression₂.exactAt_iff i).1 (one.exact m i l.ne)⟩ cm
    (fun h => np (by rw [base_pt] at h; exact (Ideal.mul_unit_mem_iff_mem _ (un.mul (un.map ρ))).1 (pr.mem_of_pow_mem _ h))) ht ann ann' (sup_le l (Ile cQ))
    (Φ := 0) (φ := 0) (by simp [HasVal]) fun J _ => by rw [CategoryTheory.Functor.map_zero]; exact CommonCurve.inter_zero _ _
  exact ⟨C, lt, pr, l⟩

end ArtinAllFields.CyclicPatchedModules.Cv
