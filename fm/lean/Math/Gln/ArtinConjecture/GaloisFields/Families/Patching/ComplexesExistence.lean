import Gln.ArtinConjecture.GaloisFields.Families.Patching.Complexes
import Gln.ArtinConjecture.GaloisFields.Families.Patching.PointCharacters
set_option autoImplicit false
open NumberField Filter Matrix ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z ArtinGalois.ZZ
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor BasicWeightData Cx RamifiedHeckeFunction LevelWeightDiamondAlgebra aFree Arith)
open scoped Classical
noncomputable section
namespace ArtinGalois.FamilyLevelPatching

set_option maxHeartbeats 800000 in
theorem existsFamilyComplexes_of_occurrence_of_scalarOperator (hO : OccurrenceAtLevel) (hF : ScalarOperatorAtLevel) : ExistsFamilyComplexes := by
  intro hIn hLev hLW hAv J B D c 𝔊 φ0 𝓕 L hB hL W0 C hSp h𝔊 Λ X hX star Mx S S' T' hMx hlev hS0 hSS hmod
  subst h𝔊
  have hS : ArtinGalois.Fam.WeightRingProperties := hIn.2.2.2.1
  have hF81 : ArtinGalois.Fam.ScalarOperatorValueTheorem := hIn.2.2.2.2.2.2.1
  have hok : D.SatisfiesStandingConditions := 𝓕.ok.1
  have hle : D.K.fixingSubgroup ≤ B.E := fun h hh => by
    have := X.le_E (ofAbsGaloisRat J.p h) ((hL _).2 (by simpa using hh))
    simpa using this
  have hodd : Odd D.N := ⟨J.b, J.hp⟩
  have ho : IsO (CoefficientSubring c) := isO_coefficientRing_of_coef c
  have hPS := P_sub D
  have hoff : ∀ᶠ m in NatHyperfilter, ∀ v ∉ S' m, ∀ w, Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ m) w := by
    by_cases hne : Nonempty {q : QPlace × RamanujanSelberg.Pl D.K // Under D.K q.1 q.2}
    · have := los_eventually_forall (α := {q : QPlace × RamanujanSelberg.Pl D.K // Under D.K q.1 q.2})
        (Q := fun m q => q.1.1 ∉ S' m) (P := fun m q => ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ m) q.1.2) (fun s hs => by
          have h1 : Place.ofSeq J.p (fun m => (s m).1.1) ∉ X.S₀ := fun h => ((IsSetSeq.not_mem hSS _).2 hs) (hS0 h)
          have h2 := ((hX.level (fun m => (s m).1.1) (fun m => (s m).1.2) (fun m => ((s m).2).symm)).1).1 h1
          refine h2.mono fun m hm hin => hm ?_
          obtain ⟨v, hv, hov⟩ := hin
          refine ⟨v, ?_, hov⟩
          rcases hv with (h | h) | h
          · exact Or.inl h
          · exact Or.inl (hPS h)
          · exact Or.inr h)
      exact this.mono fun m h v hv w hw => h ⟨(v, w), hw⟩ hv
    · exact Filter.Eventually.of_forall fun m v _ w hw => (hne ⟨⟨(v, w), hw⟩⟩).elim
  have hunr : ∀ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, ∀ v ∉ S' m, (X.π x m).Unr v := by
    intro x hx
    by_cases hne : Nonempty QPlace
    · exact los_eventually_forall (Q := fun m v => v ∉ S' m) (P := fun m v => (X.π x m).Unr v) fun s hs =>
        X.unr x hx s fun h => ((IsSetSeq.not_mem hSS _).2 hs) (hS0 h)
    · exact Filter.Eventually.of_forall fun m v _ => (hne ⟨v⟩).elim
  let good : ℕ → Prop := fun m => B.IsModulus star D.K.fixingSubgroup (S' m) (T' m) ∧
    ∀ v ∉ S' m, ∀ w, Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ m) w
  have hgood : ∀ᶠ m in NatHyperfilter, good m := hmod.and hoff
  obtain ⟨m0, hm0⟩ := hgood.exists
  let k : ℕ → ℕ := fun m => if good m then m else m0
  have hk : ∀ m, good (k m) := fun m => by
    by_cases h : good m
    · simp only [k, if_pos h]; exact h
    · simp only [k, if_neg h]; exact hm0
  have hkm : ∀ m, good m → k m = m := fun m h => by simp only [k, if_pos h]
  have hLevAt : ∀ n (h : good n), ∃ (Lv : Lev (complexGeometryAtModulus Λ (C.rk n) star Mx (S' n) (T' n) hle hodd h.1 ho))
      (e : LevelWeightDiamondAlgebra D c n →+* Lv.R), LevelConclusions C Lv e :=
    fun n h => hLev J B D c W0 C Λ n n star Mx (S' n) (T' n) hle hodd h.1 ho hB hok hSp hMx h.2
  choose Lv e hLe using hLevAt
  have hpt : ∀ x ∈ X.pts, ∃ (χ : Arith D) (x0 : 𝓕.TT →+* PadicAlgCl J.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
      (f : ∀ n, ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n →+* PadicAlgCl J.p), 𝓕.Ext x0 x ∧ 𝓕.Appr χ x0 Fs ∧
      (∀ᶠ m in NatHyperfilter, IsOf (X.π x m) (Fs m)) ∧
      ∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.IsForm n χ (Fs n) ∧ ArtinGalois.Fam.EvF n χ (Fs n) (f n) := by
    intro x hx
    obtain ⟨χ, x0, Fs, h1, h2, h3⟩ := hX.forms x hx
    obtain ⟨f, hf, -⟩ := h2.2.1
    exact ⟨χ, x0, Fs, f, h1, h2, h3, hf⟩
  choose χf x0f Fsf ff hExt hAppr hIsOf hForm using hpt
  choose g0 hg0 using fun n => triv_ev (D := D) c hS n
  let yAt : (𝓕.HeckeRingScalarExtension →+* Ultra ℂ_[J.p]) → ∀ n (h : good n), (Lv n h).R →+* ℂ_[J.p] := fun x n h =>
    if hx : x ∈ X.pts then
      (if hg : aFree D c n n ≤ RingHom.ker ((algebraMap (PadicAlgCl J.p) ℂ_[J.p]).comp
          ((ff x hx n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n)))) then
        liftE (e n h) (hLe n h).1 (hLe n h).2.1 _ hg
      else liftE (e n h) (hLe n h).1 (hLe n h).2.1 _ (hg0 n))
    else liftE (e n h) (hLe n h).1 (hLe n h).2.1 _ (hg0 n)
  have hPt : ∀ x (hx : x ∈ X.pts) n (h : good n), (χf x hx).μ ^ (J.p ^ n) = 1 →
      ArtinGalois.Fam.EvF n (χf x hx) (Fsf x hx n) (ff x hx n) → PtOf (e n h) (ff x hx n) (yAt x n h) := by
    intro x hx n h hμ hev s
    have hk' := kill (χf x hx) ((ff x hx n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n))) hev.1 hμ
    simp only [yAt, dif_pos hx, dif_pos hk']
    exact liftE_apply _ _ _ _ _ s
  have hFA : ∀ x (hx : x ∈ X.pts), ∀ᶠ m in NatHyperfilter,
      FormAt m (S' m) (χf x hx) (ff x hx m) (Fsf x hx m) (X.π x m) := by
    intro x hx
    obtain ⟨a, ha⟩ := exists_pow_p c hS (χf x hx).μ (hAppr x hx).1.2.1
    have hge : ∀ᶠ m in NatHyperfilter, a ≤ m := Filter.hyperfilter_le_cofinite
      (Filter.mem_cofinite.2 (by simpa [Set.compl_ofPred, not_le] using Set.finite_lt_nat a))
    filter_upwards [hge, hIsOf x hx, hForm x hx, (hAppr x hx).2.2, hunr x hx] with m ham hof hfm hinv hun
    refine ⟨(hAppr x hx).1.2.1, ?_, hfm.1, hfm.2, hinv, hof, hun⟩
    obtain ⟨t, ht⟩ := pow_dvd_pow J.p ham
    rw [ht]
    exact (pow_mul (χf x hx).μ (J.p ^ a) t).trans (by rw [ha]; exact MonoidHom.ext fun w => by rw [MonoidHom.pow_apply, MonoidHom.one_apply, one_pow])
  have hβpos : 0 < D.β := by
    unfold ArtinGalois.Fam.Datum.β
    have h7 := J.h7
    have hN : 0 < D.N * (D.N - 1) / 2 := by
      show 0 < J.p * (J.p - 1) / 2
      apply Nat.div_pos _ (by norm_num)
      have h6 : 6 ≤ J.p - 1 := by omega
      exact le_trans (by norm_num) (Nat.mul_le_mul h7 h6)
    exact Nat.mul_pos Fintype.card_pos hN
  set m' := D.β - 1 with hm'
  have hβ : D.β = m' + 1 := (Nat.sub_add_cancel hβpos).symm
  have occGen : ∀ x (hx : x ∈ X.pts) n (h : good n) m, n = m →
      FormAt m (S' m) (χf x hx) (ff x hx m) (Fsf x hx m) (X.π x m) →
      (Lv n h).OccursInComplex (RingHom.id _) (yAt x n h) (X.π x m) := by
    intro x hx n h m hnm hfa
    subst hnm
    exact hO J B D c W0 C Λ n star Mx (S' n) (T' n) hle hodd h.1 ho (Lv n h) (e n h) hIn hLW hAv hB hok hSp hMx
      (hLe n h) h.2 (χf x hx) (ff x hx n) (Fsf x hx n) (X.π x n) (yAt x n h) hfa (hPt x hx n h hfa.2.1 hfa.2.2.2.1)
  have f4Gen : ∀ n (h : good n) (ee' : (Lv n h).GradedEndomorphismCoordinates ℂ_[J.p]), (Lv n h).Scal ee' → ∀ m, n = m →
      ∃ u : Matrix (Fin (C.rk m (m' + 1))) (Fin (C.rk m (m' + 1))) (ArtinGalois.Fam.Sbr D c m),
        (ArtinGalois.FA.IsMid (ArtinGalois.Fam.extendedDifferential C.loci m m') (ArtinGalois.Fam.extendedDifferential C.loci m (m' + 1)) u ∧
          ∀ (χ : Arith D) φ, ArtinGalois.Fam.IsForm m χ φ → χ.μ ^ (J.p ^ m) = 1 → χ.δ ^ (J.p ^ m) = 1 →
            ∃ z, ArtinGalois.Fam.ActsBy C.loci m' m u χ φ z) ∧
        ∀ x (hx : x ∈ X.pts) s, FormAt m (S' m) (χf x hx) (ff x hx m) (Fsf x hx m) (X.π x m) →
          (Lv n h).Acts (RingHom.id _) ee' (yAt x n h) (X.π x m) s →
          ArtinGalois.Fam.ActsBy C.loci m' m u (χf x hx) (Fsf x hx m) s := by
    intro n h ee' hsc m hnm
    subst hnm
    obtain ⟨u, hu1, hu2, hu3⟩ := hF J B D c W0 C Λ n star Mx (S' n) (T' n) hle hodd h.1 ho (Lv n h) (e n h) hIn hLW
      hAv hB hok hSp hMx (hLe n h) h.2 m' hβ ee' hsc
    exact ⟨u, ⟨hu1, hu2⟩, fun x hx s hfa hact =>
      hu3 _ _ _ _ _ s hfa (hPt x hx n h hfa.2.1 hfa.2.2.2.1) hact⟩
  refine ⟨{ G := fun m => complexGeometryAtModulus Λ (C.rk (k m)) star Mx (S' (k m)) (T' (k m)) hle hodd (hk m).1 ho
            D := fun m => Lv (k m) (hk m)
            y := fun x m => yAt x (k m) (hk m)
            mod := ?_, occ := ?_, f4 := ?_ }, fun m => ⟨k m, k m, S' (k m), hle, hodd, (hk m).1, ho, rfl⟩⟩
  · refine hgood.mono fun m h => ?_
    show S' (k m) = S' m ∧ T' (k m) = T' m
    rw [hkm m h]; exact ⟨rfl, rfl⟩
  · intro x hx
    filter_upwards [hgood, hFA x hx] with m hg hfa
    exact occGen x hx (k m) (hk m) m (hkm m hg) hfa
  · intro ee hsc
    have key : ∀ m, ∃ u : Matrix (Fin (C.rk m (m' + 1))) (Fin (C.rk m (m' + 1))) (ArtinGalois.Fam.Sbr D c m),
        good m → (Lv (k m) (hk m)).Scal (ee m) →
        (ArtinGalois.FA.IsMid (ArtinGalois.Fam.extendedDifferential C.loci m m') (ArtinGalois.Fam.extendedDifferential C.loci m (m' + 1)) u ∧
          ∀ (χ : Arith D) φ, ArtinGalois.Fam.IsForm m χ φ → χ.μ ^ (J.p ^ m) = 1 → χ.δ ^ (J.p ^ m) = 1 →
            ∃ z, ArtinGalois.Fam.ActsBy C.loci m' m u χ φ z) ∧
        ∀ x (hx : x ∈ X.pts) s, FormAt m (S' m) (χf x hx) (ff x hx m) (Fsf x hx m) (X.π x m) →
          (Lv (k m) (hk m)).Acts (RingHom.id _) (ee m) (yAt x (k m) (hk m)) (X.π x m) s →
          ArtinGalois.Fam.ActsBy C.loci m' m u (χf x hx) (Fsf x hx m) s := by
      intro m
      by_cases hg : good m
      · by_cases hs : (Lv (k m) (hk m)).Scal (ee m)
        · obtain ⟨u, hu⟩ := f4Gen (k m) (hk m) (ee m) hs m (hkm m hg)
          exact ⟨u, fun _ _ => hu⟩
        · exact ⟨0, fun _ h => (hs h).elim⟩
      · exact ⟨0, fun h => (hg h).elim⟩
    choose uu huu using key
    have hscal : ArtinGalois.Fam.Scalar C.loci m' uu := (hgood.and hsc).mono fun m h => (huu m h.1 h.2).1
    obtain ⟨⟨a, ha, -⟩, -⟩ := hF81 J D c C.loci φ0 𝓕 m' hβ uu hscal
    refine ⟨a, fun x hx s hs => ha (χf x hx) (x0f x hx) (Fsf x hx) x s (hAppr x hx) (hExt x hx) ?_⟩
    filter_upwards [hgood, hsc, hs, hFA x hx] with m hg hs1 hs2 hfa
    exact (huu m hg hs1).2 x hx (s m) hfa hs2

theorem patFN_of_occAt_of_scalarOperator (hO : OccurrenceAtLevel) (hF : ScalarOperatorAtLevel) : ArtinGalois.ZZ.PatFN := reduce (existsFamilyComplexes_of_occurrence_of_scalarOperator hO hF)

end ArtinGalois.FamilyLevelPatching
