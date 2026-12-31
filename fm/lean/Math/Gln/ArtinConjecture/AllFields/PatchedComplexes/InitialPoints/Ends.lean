import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.TopDegree
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}

theorem mul_mem_ideal {A : Type} [CommRing A] {x : A →+* R} {Y Y' : Cx A} {z : End Y} {z' : End Y'} {j} (h : OperatorCalculus.Cuts x z j) (h' : OperatorCalculus.Cuts x z' j)
    {f : Y ⟶ Y'} {g : Y' ⟶ Y} {c : A} (fg : OperatorCalculus.Htpy (f ≫ g) (c • 𝟙 _)) (cm : OperatorCalculus.Null x (z ≫ f - f ≫ z')) {r} (hr : r ∈ OperatorCalculus.ideal x z' j) :
    x c * r ∈ OperatorCalculus.ideal x z j := by
  obtain ⟨n, s⟩ := h'.riesz j
  obtain ⟨M, m⟩ := exists_inters x f
  obtain ⟨u, v⟩ := h.exists_val (z ^ (n + 1))
  have un := ((cuts_pow n.succ_ne_zero).2 h).isUnit ((val_pow n.succ_ne_zero).2 v)
  rw [show OperatorCalculus.ideal x (z ^ n.succ) j = OperatorCalculus.ideal x z j by simp only [OperatorCalculus.ideal, val_pow n.succ_ne_zero]] at un
  have k (a : Y ⟶ Y) (b) (e : OperatorCalculus.Null x (a ≫ f - f ≫ b)) : OperatorCalculus.Null x (c • a - f ≫ b ≫ g) :=
    fun i => OperatorCalculus.RieszCalculus.of_eq (((null_symm (fg.null x) i).precomp a).add ((e i).postcomp g)) (by simp)
  have := h.compare (f := 0) (f₁ := 0) (s.mono n.le_succ) ((v.smul c).congr (null_self z) (k _ _ ((m _ _).1 (pair_pow ((m _ _).2 cm) (n + 1)))))
    (.inl (OperatorCalculus.Htpy.null x ⟨.ofEq (Limits.zero_comp.trans Limits.comp_zero.symm)⟩)) (by rw [zero_mul, mul_zero]; exact null_self _)
    (by rw [zero_mul, mul_zero]; exact null_self _) val_zero (OperatorCalculus.mem_ideal.1 hr)
  rwa [zero_sub, mul_neg, neg_mem_iff, mul_right_comm, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, un.mul_left_eq_zero, Ideal.Quotient.eq_zero_iff_mem] at this

theorem T_congr {e e' : ℕ → Bool} (h : ∀ j < N, e j = e' j) [IsLocalRing R] (x : Pt O (S.Tor N) R) : Pa.toEnds.T e x = Pa.toEnds.T e' x :=
  congrArg (fun 𝒮 => OperatorCalculus.ideal x ((Pa.ch (.id (S.Tor N))).word 𝒮 (Pa.seedWord x.centre)) (topDeg F N)) (ends_congr fun j _ => h j)

theorem bdry_le {e e' : ℕ → Bool} {I : S.Fam N} (h : S.IsFamily I) (k : ¬ (I ∈ S.ends e N ↔ I ∈ S.ends e' N)) : S.bdry O N ≤ S.famIdeal O I := by
  obtain ⟨J, hJ⟩ : ∃ J, ∀ v, I v = J := not_forall_not.1 fun n => k (by simp only [ends, Set.mem_setOf, n, false_imp_iff])
  obtain rfl := funext hJ
  obtain ⟨r, a, b, c⟩ := h
  obtain ⟨v⟩ : Nonempty S.primes := E.P_nonempty.elim fun _ h => ⟨⟨_, S.prime_mem_primes.2 (S.isLevel.pPlaces_subset (E.P_subset h))⟩⟩
  obtain rfl := c v
  exact Ideal.prod_le_inf.trans (Finset.inf_le (f := fun J => S.famIdeal O fun _ => J)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rintro rfl; simp at a, by rintro rfl; simp at b⟩))

variable (H : Pa.Imports) (hS : S.Polar) [IsCNL R]
include H hS

theorem agree (e e') {x : Pt O (S.Tor (n + 1)) R} (s : S.IsSeedPt x.centre) :
    ∃ k : ℕ, (S.bdry O _).map x ^ k * Pa.toEnds.hat e x ≤ Pa.toEnds.hat e' x := by
  have h := ad_of_word (seedWord_spec H hS s)
  obtain ⟨v, d⟩ := (inv H hS e n).defines h
  obtain ⟨v', d'⟩ := (inv H hS e' n).defines h
  rw [Pt.pull_id] at d d'
  refine (Ideal.exists_pow_le_of_le_radical_of_fg (I := (S.bdry O _).map x) (J := (Pa.toEnds.hat e' x).colon (Pa.toEnds.hat e x))
    (Ideal.map_le_iff_le_comap.2 fun b hb => ?_) (IsNoetherian.noetherian _)).imp fun k l => Ideal.mul_le.2 fun a ha => Submodule.mem_colon.1 (l ha)
  obtain ⟨k, f, g, fg, -, cm⟩ := H.equiv_off (δ := .id _) hS.1 (isSupport_ends e') (isSupport_ends e) fun I a c => bdry_le a c hb
  refine ⟨k, Submodule.mem_colon.2 fun r hr => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => ?_⟩
  obtain ⟨c, i, -⟩ := cuts_ideal_val_comp_of_isArtinianRing d q
  obtain ⟨c', i', -⟩ := cuts_ideal_val_comp_of_isArtinianRing d' q
  obtain ⟨M, m⟩ := exists_inters (q.comp x) f
  have := mul_mem_ideal c' c fg ((m _ _).1 (pair_prod _ fun l hl => (m _ _).2 ((cm (.zeta S le_rfl l (h.ad.1 l hl))).1.null _)))
    (i.ge (Ideal.mem_map_of_mem q hr))
  rwa [i', (Ideal.map_eq_bot_iff_le_ker _).2 le, push_id, RingHom.comp_apply, map_pow, ← map_mul] at this

theorem ends_step (e : ℕ → Bool) [FFinite p R] {x : Pt O (S.Tor (n + 2)) R} (s : S.IsSeedPt x.centre) (st : IsStalk p x (residue R)) :
    ∃ μ, ∀ e', (∀ j < n + 1, e' j = e j) → Pa.toEnds.Step e' x μ := by
  obtain ⟨z, h, pol, -⟩ := (ad_of_word (seedWord_spec H hS s)).exists_pol H hS.1
  rw [← Pt.pull_id x]
  generalize ContinuousMonoidHom.id (S.Tor (n + 1 + 1)) = δ at h pol ⊢
  have := (Near.of_complete s).pComplete
  have := isCohenMacaulay_of_isStalk st h.seed
  obtain ⟨μ, 𝔯, red, k⟩ : ∃ μ 𝔯, Reduces (x.pull δ) ((⨆ i, S.GlobalCharacterIdeal O i).map (x.pull (δ.comp (S.trunc _)))) μ ∧ ∀ 𝒮, 𝒮 = S.ends e (n + 1) →
      ∃ v, OperatorCalculus.Defines x (maximalIdeal R) ((Pa.ch (δ.comp (S.trunc _))).word 𝒮 (Pa.down δ (n + 1) z)) (topDeg F (n + 1)) 𝔯 v ∧
        ∀ f, S.IsFn f → v ((Pa.ch (δ.comp (S.trunc _))).Z _ S (divBy O (δ.comp (S.glob (Fin.last _))) f)) - S.int μ f ∈ 𝔯 := by
    obtain ⟨v, d⟩ := (inv H hS e n).defines h.down
    obtain ⟨μ, m⟩ := exists_meas H hS.1 d (δ.comp (S.glob (Fin.last _)))
    obtain ⟨c, r⟩ := (inv H hS e n).reduces h d m
    rw [Ideal.map_sup, Submodule.mem_sup] at r
    obtain ⟨a, ha, b, hb, r⟩ := r
    refine ⟨μ - a, Pa.toEnds.hat e (x.pull (δ.comp (S.trunc _))), ⟨c, by rwa [sub_right_comm, ← r, add_sub_cancel_left]⟩, ?_⟩
    rintro _ rfl
    exact ⟨v, d, fun f hf => Ideal.Quotient.eq.1 ((Ideal.Quotient.eq.2 (m f hf)).trans (Sheet.int_congr (by rwa [sub_sub_cancel]) hf))⟩
  refine ⟨μ, fun e' he => ?_⟩
  obtain ⟨v, d, m⟩ := k (S.ends e' _) (ends_congr fun j _ => he j)
  have I := inv H hS e' n
  have rg := isRankStep_congr (m' := S.int μ) hS.1 (rung H hS h pol st.flat d) fun f hf => Ideal.mem_sup_left (m f hf)
  rw [← I.hat_eq h.down d] at rg
  obtain ⟨R₀, _, _, _, y₀, ι, st₀, loc, -, cm⟩ := exists_stalk p (x.pull (δ.comp (S.trunc _)))
  have o : IsOverStalk δ x y₀ ι := ⟨hS.1, h.par, st, st₀, loc, cm.symm, (IU_le_eis_ideal _).trans h.seed.eis_le⟩
  have s₀ : S.IsSeedPt (Pt.centre y₀) := by simpa only [← o.comm, Pt.centre_map] using h.down.seed
  have := isCohenMacaulay_of_isStalk (δ := .id _) st₀ (by rwa [Pt.pull_id])
  obtain ⟨_, d'⟩ := (inv H hS e' _).defines h
  obtain ⟨c₁, c₂, c₃⟩ := o.circ (e := e' (n + 1)) (μ := μ) (I.isCyc s₀ st₀.flat) (by rwa [← I.hat_map s₀, o.comm]) (central_character_sub_one_mem H hS.1 d')
    (J := Pa.toEnds.hat₀ e' (x.pull δ)) rfl
  refine ⟨red.mono ?_, by simpa only [point_map_parameterIdeal_eq_span, Pt.chr_pull, Pt.pull_pull, int_one, endLValue] using rankStep_sup_span_eq rg, ?_, c₁, c₂⟩
  · rw [Ideal.map_iSup, ← Pt.pull_pull]
    exact iSup_le fun i => (Sheet.map_globalCharacterIdeal_trunc _ i).trans_le (Ideal.map_mono (IU_le_eis_ideal _))
  obtain ⟨t, q, γ, an, -, eq⟩ : ∃ t, Pa.toEnds.hat₀ e' (x.pull δ) ⊔ Ideal.span {t} = Pa.toEnds.hat₀ e' (x.pull δ) ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (x.pull δ) ∧
      let J := Pa.toEnds.hat₀ e' (x.pull δ); ∃ γ, Ann J t γ ∧ Ann J γ t ∧ J ⊔ Ideal.span {t, γ} = J ⊔ Ideal.span {t, S.int μ F.dε} := by
    have cut := rankStep_sup_span_eq rg
    obtain ⟨σ, -, sp, -, k⟩ := rg
    obtain ⟨a, -, un⟩ := sp.unit
    refine ⟨_, ?_, c₃ a a.2 un _ rfl⟩
    rw [Ends.hat₀, sup_right_comm, k.quot a un, ← cut, sup_right_comm]; simp only [point_map_parameterIdeal_eq_span, Pt.chr_pull]
  have (J K : Ideal R) (q : J ⊔ Ideal.span {t} = J ⊔ K) (an : Ann J t γ) : J.colon K = J ⊔ Ideal.span {γ} := Ideal.ext fun r => by
    have l : J ≤ Submodule.comap (LinearMap.mulLeft R r) J := fun _ => J.mul_mem_left r
    have := congr($q ≤ Submodule.comap (LinearMap.mulLeft R r) J).to_iff
    simp only [sup_le_iff, l, true_and, Ideal.span_singleton_le_iff_mem] at this
    rw [← an, mul_comm, Submodule.mem_colon]; exact this.symm
  rw [this _ _ q an, sup_right_comm]
  simpa only [Ideal.span_insert, ← sup_assoc, q] using eq

end ArtinAllFields.CyclicPatchedModules.Sd
