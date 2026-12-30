import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.FaceFactors
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.SeriesCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.SeriesFactors
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaPoles
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.StableTowers
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.PolarCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RootNumbering
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.OrderingAction
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
open CategoryTheory IsLocalRing Gal Filter MC
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] {D : Setting p} {n b c c' a a' : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {w w' r : Bool} {f : OO ν.Λ →+* k}
variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱}

theorem SeriesContinuity.meas_of {B : Type} [CommRing B] [ArtinSoluble.CA.IsCNL B] (dp : S.IsDeep) {κ T} (l : 𝔷.X κ ⊔ S ≤ T) (c : (𝔱.fr n S).Ops 𝔱.𝔫 →+ B) (ae : ∀ Z Z', (∀ᶠ i in Pat.StageUltrafilter₃, Z i = Z' i) → c Z = c Z')
    (tail : ∀ U g (e : ℕ), ∀ᶠ k in atBot, c (𝔷.op n S (κ, ⟨T, U, g, k⟩)) ∈ maximalIdeal B ^ e) : ∃ θ : 𝔸 B T.LevelClassGroup, ∀ U g k, co θ U g k = c (𝔷.op n S (κ, ⟨T, U, g, k⟩)) := by
  have add (U V s g k h) : c (𝔷.op n S (κ, ⟨T, V, g, k⟩)) = ∑ x ∈ (s : Finset (T.LevelClassGroup ⧸ OpenSubgroup.toSubgroup U)), c (𝔷.op n S (κ, ⟨T, U, x.out, k⟩)) :=
    (ae _ _ ((AdicMatrixCoefficients.op_sum (InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp) l U V s g k h).mono fun i e => by rw [e, Finset.sum_apply])).trans (map_sum c _ _)
  have _i (U : OpenSubgroup T.LevelClassGroup) := Fintype.ofFinite (T.LevelClassGroup ⧸ U.toSubgroup)
  refine (Th.exists_meas (G := T.LevelClassGroup) (fun U x k => c (𝔷.op n S (κ, ⟨T, U, x.out, k⟩))) (fun U x => tail U _) fun U V s g k h => add U V s _ k (by simpa using h)).imp fun θ e U g k => ?_
  rw [e, add U U {↑g} g k fun _ => Finset.mem_singleton, Finset.sum_singleton]

theorem NumberedSubdatum.IsFac.hasStages [CharZero k] (dp : S.IsDeep) {ω : NumberedSubdatum ν c a w} {t Y op 𝒵} (h : ω.IsFac f b t Y op 𝒵) (un : p * f (Sh.lim _ ν.y.st.disc) ≠ 0) :
    SeriesContinuity.HasStages (R := Sh.TruncatedStageRing ν.Λ) (M := fun i => Sh.Oper (a + 1) (Sh.TruncatedStageRing ν.Λ i.1) 𝔱.𝔫.X (𝔱.𝔫.lev S i.2)) (f.comp (Sh.lim _)) Y op := by
  have ae : Sh.FactorsThroughGerm (f.comp (Sh.lim ν.Λ)) := Sh.FactorsThroughGerm.comp (x := Sh.lim ν.Λ) (Sh.factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing ν.Λ)) (Sh.Tot.isLim ν.Λ)) f
  have vl (i : Fin (a + 1)) : (sh c i : Fin (n + 1)).1 = c + i := Nat.mod_eq_of_lt (by have := ω.le; omega)
  let ι : Fin (a + 1) ↪ Fin (n + 1) := ⟨sh c, fun i j e => Fin.ext (Nat.add_left_cancel (n := c) (by rw [← vl, e, vl]))⟩
  have e (i) : ν.y.st.δ (ι i) = ω.y.st.δ i := congrArg (MonoidHom.comp _) (ω.δ i).symm
  induction h with
  | ord => exact Sh.Kunneth₂.hasStages_ord (R := Sh.TruncatedStageRing ν.Λ) 𝔱.𝔫 ae ν.y.st ω.y.st ι e ω.ok ω.nb un
  | @blk t _ _ h =>
    obtain ⟨tw, -, _, sl⟩ := ν.isTest (b := c + b) dp t
    exact Sh.Kunneth₂.hasStages_blk (R := Sh.TruncatedStageRing ν.Λ) 𝔱.𝔫 ae ν.y.st ω.y.st ι e ω.ok ω.nb un (block 𝔱 h) 𝔱.V.set_le _ tw sl

set_option maxHeartbeats 600000 in
attribute [local irreducible] Frame.op ZetaOperatorFamily.op in
theorem NumberedSubdatum.IsFac.isCoef [CharZero k] (dp : S.IsDeep) {ω : NumberedSubdatum ν c a w} {t Y op 𝒵} (h : ω.IsFac f b t Y op 𝒵) (un : p * f (Sh.lim _ ν.y.st.disc) ≠ 0)
    {B : Type} [CommRing B] [ArtinSoluble.CA.IsCNL B] {φ : B →+* k} {q : OO ν.Λ →+* B} [IsLocalHom q] (eq : φ.comp q = f) (inj : Function.Injective φ)
    (pt : SeriesContinuity.IsPt (q.comp (Sh.lim ν.Λ))) {j} (ℓ : Module.End k (Y.homology j) →ₗ[k] k) {κ T} (l : 𝔷.X κ ⊔ S ≤ T) :
    SeriesContinuity.IsCoef (R := Sh.TruncatedStageRing ν.Λ) (M := fun i => Sh.Oper (a + 1) (Sh.TruncatedStageRing ν.Λ i.1) 𝔱.𝔫.X (𝔱.𝔫.lev S i.2)) (G := T.LevelClassGroup) (q.comp (Sh.lim ν.Λ)) (fun X => ℓ (hm j (op X)))
      (fun U g m => ω.push (𝔷.op a S (κ, ⟨T, U, g, m⟩))) φ := by
  obtain ⟨fin, st⟩ := h.hasStages dp un j
  refine ⟨by rw [← RingHom.comp_assoc, eq]; exact st ℓ, ?_, fun A tail => ?_⟩
  · obtain ⟨g, _, ov⟩ : ∃ g : 𝕋 (OO W) D.K a →+* B, IsLocalHom g ∧ f.comp ω.oo = (φ.comp g).comp (𝔱.fr a S).ι := by
      obtain ⟨ρ, e, -⟩ := (𝔱.fr a S).exists_retr
      have := ω.loc
      have : ArtinSoluble.CA.IsCNL (OO (𝔱.fr a S).Λ) := inferInstance
      have := IsLocalHom.of_surjective ρ fun z => ⟨_, RingHom.congr_fun e z⟩
      exact ⟨(q.comp ω.oo).comp ρ, inferInstance, by simp only [← eq, RingHom.comp_assoc, e, RingHom.comp_id]⟩
    obtain ⟨e, he⟩ := h.equiv dp un ov
    obtain ⟨i, hi⟩ : ∃ i : (ArtinAllFields.OperatorCalculus.tens (φ.comp g)).cx.obj ((𝔱.fr a S).cx (t.tower a b S 𝔱) (.id _)) ≅ (𝔱.fr a S).cx (t.tower a b S 𝔱) (φ.comp g),
        Sh.Carries i.hom (fun X => (ArtinAllFields.OperatorCalculus.tens (φ.comp g)).cx.map ((𝔱.fr a S).op _ _ X)) ((𝔱.fr a S).op _ _) := by
      have := (𝔱.fr a S).exists_iso (t.tower a b S 𝔱) (.id _) (φ.comp g)
      rwa [RingHom.comp_id] at this
    obtain ⟨s, fn⟩ := (AdicMatrixCoefficients.steady 𝔱 a b dp t).2
    obtain ⟨r, be⟩ : ∃ r, Sh.Betti ((p ^ s : ℕ) : 𝕋 (OO W) D.K a) ((𝔱.fr a S).cx (t.tower a b S 𝔱) (.id _)) r := fn.betti (InductionComplexes.frame_datum_valid_of_isDeep _ dp)
      ((Sh.FactorsThroughGerm.comp (x := Sh.lim _) (Sh.factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing _)) (Sh.Tot.isLim (𝔱.fr a S).Λ)) (𝔱.fr a S).ι).comp _) (.inl rfl)
    have ne (s : ℕ) := pow_ne_zero s (Fact.out : p.Prime).ne_zero
    obtain ⟨J, H⟩ := SeriesContinuity.polar g inj i hi e he be (ne s) fin ℓ
    obtain ⟨s, pole⟩ := ZetaOperatorFamily.pole (n := a) (b := b) dp t l J
    obtain ⟨m, z, H⟩ := H _ (ne s)
    refine ⟨m, z, fun U e => ?_⟩
    obtain ⟨N, h⟩ := pole U e
    refine ⟨N, fun g k l => ?_⟩
    have := H (fun i => 𝔷.op a S (κ, ⟨T, U, g, k i⟩) i) e (h g k l)
    exact this
  · exact SeriesContinuity.meas_of dp l (.mk' (fun X : (𝔱.fr a S).Ops 𝔱.𝔫 => q.comp (Sh.lim ν.Λ) fun i => A i (ω.push X i)) fun X X' =>
      (congrArg _ (funext fun i => (congrArg (A i) ((Sh.Oper.pushHom (ω.st i.1) le_rfl).map_add (X i) (X' i))).trans ((A i).map_add _ _))).trans (RingHom.map_add _ _ _))
      (fun X X' h => pt.congr (h.mono fun i e => congrArg (fun X => A i (Sh.Oper.push X (ω.st i.1) _)) e)) tail

theorem StageUnits.Near.reads {υ : StageUnits 𝔷 n S} {u} (near : υ.Near u (f.comp ν.oo)) {B : Type} [CommRing B] [ArtinSoluble.CA.IsCNL B] {φ : B →+* k} {q : OO ν.Λ →+* B} [IsLocalHom q]
    [IsLocalHom (q.comp ν.oo)] (eq : φ.comp q = f) (inj : Function.Injective φ) (κ) (T : D.K.Lev) (U : OpenSubgroup T.LevelClassGroup) :
    SeriesContinuity.Reads (R := Sh.TruncatedStageRing ν.Λ) (q.comp (Sh.lim ν.Λ)) U (fun g m i => algebraMap _ (Sh.TruncatedStageRing ν.Λ i.1) (υ.val κ ⟨T, U, g, m⟩ i)) (glob (wildLev D.K) T (measureRingMap (q.comp ν.oo) (u κ).1)) := by
  subst eq
  refine ⟨fun g m => ?_, fun e => (SeriesContinuity.co_tail U (glob (wildLev D.K) T (υ.μ κ)) e).imp fun N h g m l => ?_⟩
  · rw [show ∀ z, glob (wildLev D.K) T (measureRingMap (q.comp ν.oo) z) = measureRingMap (q.comp ν.oo) (glob _ T z) from fun _ => ArtinSoluble.Iwasawa.push_mapCoeff .., Th.coeff_measureRingMap_eq_map]
    refine (inj (near κ ⟨T, U, g, m⟩)).trans (congrArg q ?_)
    rw [← Sh.lim_red, ν.ultrapowerMap_lim]
    exact congrArg (Sh.lim ν.Λ) (funext fun i => (ν.st i.1).commutes _)
  · have : IsLocalHom (algebraMap (𝔱.fr n S).Λ ν.Λ) := ((local_hom_TFAE (algebraMap (𝔱.fr n S).Λ ν.Λ)).out 1 5).2 (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _))
    have := SeriesContinuity.lim_mem q (a := fun i => algebraMap _ ν.Λ (υ.val κ ⟨T, U, g, m i⟩ i)) fun i =>
      SeriesContinuity.map_pow_le (algebraMap (𝔱.fr n S).Λ ν.Λ) e (Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (h g _ (l i))))
    rwa [← Sh.lim_red] at this

theorem times_of_val [CharZero k] (dp : S.IsDeep) {ω : NumberedSubdatum ν c a w} {ω' : NumberedSubdatum ν c' a' w'} {t Y op 𝒵 t' Y' op' 𝒵'} (h : ω.IsFac f b t Y op 𝒵) (h' : ω'.IsFac f b t' Y' op' 𝒵')
    (un : p * f (Sh.lim _ ν.y.st.disc) ≠ 0) {υ : StageUnits 𝔷 n S} {u} (near : υ.Near u (f.comp ν.oo)) {j j' : ℤ} (ℓ : Module.End k (Y.homology j) →ₗ[k] k)
    (ℓ' : Module.End k (Y'.homology j') →ₗ[k] k) {val : (𝔷.zetaAlphabet r S).L → k}
    (sum : ∀ l : (𝔷.zetaAlphabet r S).L, ∃ (z : 𝔱.𝔫.OperatorTensorSum _ _ S (Sh.TruncatedStageRing ν.Λ)) (m : ℕ) (d : Fin m → _) (s : Fin m → _), (∀ i : StageIndex₂, ∃ N ≥ i.1, z.at_ i = υ.ser ω ω' l.1 i N) ∧
      z.Expands (f.comp (Sh.lim _)) (fun X => ℓ' (hm j' (op' X))) d (fun i => ℓ' (hm j' (op' (z.pick (s i))))) ∧
      val l = ∑ i, ℓ (hm j (op (z.comb (d i)))) * ℓ' (hm j' (op' (z.pick (s i))))) :
    Times' u (f.comp ν.oo) (fun l => ℓ (hm j (op (ω.push (𝔷.op a S l.1))))) (fun l => ℓ' (hm j' (op' (ω'.push (𝔷.op a' S l.1))))) val := by
  obtain ⟨B, _, _, φ, q, _, lo, fin, inj, pt, eq⟩ := SeriesContinuity.exists_image f (ν.ok dp).2.1
  refine ⟨B, ‹_›, ‹_›, φ, q.comp ν.oo, lo, fin, inj, by rw [← RingHom.comp_assoc, eq], fun κ T => ?_⟩
  by_cases l : 𝔷.X κ ⊔ S ≤ T
  swap; · exact ⟨0, 0, 0, 0, 0, fun _ _ _ h => (l h.le).elim, fun _ _ _ h => (l h.le).elim, fun _ _ _ h => (l h.le).elim⟩
  obtain ⟨m, x, μ, μ', e, e', H⟩ := (h.isCoef dp un eq inj pt ℓ l).times pt inj (h'.isCoef dp un eq inj pt ℓ' l) (y := f.comp (Sh.lim _))
    (by rw [← RingHom.comp_assoc, eq]) (near.reads eq inj κ T)
  refine ⟨m, x, x, μ, μ', fun U g i _ => e U g i, fun U g i _ => e' U g i, fun U g i ok => ?_⟩
  obtain ⟨z, r, d, s, se, ex, e⟩ := sum ⟨_, ok⟩
  exact e.trans (H U g i z.len z.fst z.snd r d (fun a => z.pick (s a)) se ex)

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
