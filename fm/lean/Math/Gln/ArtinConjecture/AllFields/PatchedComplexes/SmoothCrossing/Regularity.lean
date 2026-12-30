import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Coordinates
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Hull
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.LocalCoordinates
import Gln.ArtinConjecture.AllFields.CharacterSpaces.TerminalLink
namespace ArtinAllFields.CyclicPatchedModules.SmoothCrossing.CrossingBoundary
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m N k : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
open EisensteinContinuation₃.Sh
open Sheet hiding IsCoord ev

theorem regular_part (P : Th.ComplexesTheorems) {s : ℕ} {b : Fin s → S.H} (hb : IsUBasis S b) {ι : Type} [Fintype ι] (f : ι → σ.B) (q : ι → Prop)
    (card : Fintype.card ι + j = (n + 2) * s + n * 2) (ker : RingHom.ker σ.π = (tors O _).map σ.δ ⊔ ideal f) {J : Ideal σ.B}
    (e : J = (tors O _).map σ.δ ⊔ ideal fun i : Subtype q => f i) : J ≤ RingHom.ker σ.π ∧ IsRegularLocalRing (σ.B ⧸ J) := by
  classical
  have fm i : f i ∈ RingHom.ker σ.π := ker.ge (Ideal.mem_sup_right (FlagBlowupChart.mem_ideal f i))
  have le : J ≤ RingHom.ker σ.π := e.le.trans (sup_le (le_sup_left.trans ker.ge) (FlagBlowupChart.ideal_le.2 fun i => fm i))
  have := CollisionDescent.isCompleteNoetherianLocal_quotient₂ (le.trans (le_maximalIdeal (RingHom.ker_ne_top _)))
  have := (spot_near σ).pComplete
  have : FFinite p σ.B := .of_completeNoetherianLocal _ _
  have l : j.1 + 1 ≤ n + 2 := by omega
  choose a _ ha using fun i : Fin j => (spot_near σ).seed.exists_isT σ.large i.succ
  obtain ⟨ν, _, u, hu⟩ := exists_coord_tor hb σ.stalk.etale
  refine ⟨le, (coord_cut (PComplete.mem_maximalIdeal p σ.B) hu (Ideal.Quotient.mk_surjective (I := J)) (J.mk_ker.trans e)
    (t := Sum.elim (fun i : {i // ¬ q i} => f i) fun i : Fin j => σ.u (i.succ.castLE l) (a i)) ?_ (eqns j b σ.δ) ?_ ?_
    fun K _ _ g _ => eqns_indep (P.hypU σ.large) hb σ.stalk.etale σ.sp1).1⟩
  · rintro (i | i)
    exacts [le_maximalIdeal (RingHom.ker_ne_top _) (fm i), map_globalCharacterIdeal_le_iff.1 (Ideal.map_le_of_le_comap ((IU_le_eis_ideal _).trans σ.eis_le)) _ (ha i).1]
  swap
  · have := Fintype.card_subtype_le q
    have : Fintype.card {x // q x} = Fintype.card (Subtype q) := rfl
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.add_sub_cancel]; omega
  rw [J.mk_ker]
  generalize eq : J ⊔ _ = K
  replace eq := eq.le
  simp only [e, sup_le_iff, FlagBlowupChart.ideal_le, Sum.forall, Subtype.forall, Sum.elim_inl, Sum.elim_inr] at eq
  obtain ⟨k₁, -, k₃, k₄⟩ := Sh.low_le.1 (σ.ker.ge.trans (ker.le.trans (sup_le eq.1.1 (FlagBlowupChart.ideal_le.2 fun i => (em (q i)).elim (eq.1.2 i) (eq.2.1 i)))))
  have I (i) := (P.upTo σ.large).map_IU_le_of_chr_sub_one_mem (a := a) (spot_near σ) ha i k₁ fun i _ => by rw [Pt.chr_pull, Sh.head_emb l]; exact eq.2.2 i
  refine Sum.rec (fun k => map_globalCharacterIdeal_le_iff.1 ?_ _ (hb.mem _)) (Prod.forall.2 fun ⟨i, ne⟩ => Fin.forall_fin_two.2 ?_)
  · exact (le_or_gt j.succ k.1).elim (k₃ _) fun h => (map_IU_pull_eq_castLE σ.δ l ⟨k.1, h⟩).ge.trans (I _)
  · obtain h | h := ne.lt_or_gt
    swap; · exact k₄ i h
    have := map_linkIdeal_le.1 (((P.upTo σ.large).sheet_le_iff (spot_near σ) I).1 k₁).2 ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Nat.lt_succ_self _)
    rw [ratios_head _ l, rat_head _ l] at this
    exact this (σ.sp1.link i.castSucc i.succ rfl ((Fin.succ_injective _).ne ne)).zeta_mem

theorem regular_low (P : Th.ComplexesTheorems) (a : At Pa σ 𝔤 c) (q : Fin (n + 2) → Prop) {J : Ideal σ.B}
    (eJ : J = Th.sheet (σ.δ.pull (head S (j + 1) _)) ⊔ (tors O _).map σ.δ ⊔ ⨆ (i) (_ : q i) (_ : j.succ ≤ i), (S.GlobalCharacterIdeal O i).map σ.δ) :
    IsRegularLocalRing (a.R ⧸ J.map a.f) := by
  obtain ⟨le, reg⟩ : J ≤ RingHom.ker σ.π ∧ IsRegularLocalRing (σ.B ⧸ J) := by
    obtain ⟨s, b, hb⟩ := exists_uBasis (P.hypU σ.large)
    obtain ⟨ι, _, f, card, e⟩ := (P.upTo σ.large).exists_gens hb (spot_near σ)
    refine regular_part P hb (ι := ι ⊕ Set.Ici j.succ × Fin s ⊕ Set.Ioi j × Fin 2) (Sum.elim f (Sum.elim (fun k => σ.δ.chr (S.emb k.1.1 (b k.2)) - 1)
      fun k => rat σ.δ k.1.1.castSucc k.1.1.succ (![S.zeta, S.zeta'] k.2))) (Sum.elim (fun _ => True) (Sum.elim (q ·.1.1) fun _ => False)) ?_
      (σ.ker.trans (eq_of_forall_ge_iff fun K => Sh.low_le.trans ?_)) (eJ.trans (eq_of_forall_ge_iff fun K => ?_))
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card, Fintype.card_Ici, Fintype.card_Ioi, Fin.card_Ici, Fin.card_Ioi, Fin.val_succ]
      have : (j + 1) * s + (n + 1 + 1 - (j + 1)) * s = (n + 2) * s := by rw [← add_mul]; congr 1; omega
      omega
    all_goals
      by_cases t : (tors O _).map σ.δ ≤ K
      swap; · simp only [sup_le_iff, t, false_and, and_false]
      have I (i) := congrArg (· ≤ K) (hb.map_globalCharacterIdeal_sup_torsion σ.δ i)
      simp only [Ideal.map_sup, sup_le_iff, t, true_and, and_true] at I
      simp only [e, I, sup_le_iff, iSup_le_iff, t, (tors_head σ.δ).trans t, true_and, FlagBlowupChart.ideal_le, Sum.forall, Prod.forall, Subtype.forall, Sum.elim_inl, Sum.elim_inr,
        Fin.forall_fin_two, and_true, true_imp_iff, false_imp_iff, implies_true]
    exacts [.rfl, and_congr_right' ⟨fun h i a k b => h i b a k, fun h i b a k => h i a k b⟩]
  have := (spot_near σ).pComplete
  have : FFinite p σ.B := .of_completeNoetherianLocal _ _
  have : FFinite p a.R := .of_completeNoetherianLocal _ _
  replace le := le.trans ((Ideal.ker_le_comap _).trans a.centre.ge)
  refine CollisionDescent.regular_of_etale a.stalk.etale rfl le (by rw [Ideal.mem_comap, map_natCast]; exact PComplete.mem_maximalIdeal p a.R) ?_
  have key (Q : Ideal σ.B) [Q.IsPrime] (le : J ≤ Q) : IsRegularLocalRing (Localization.AtPrime Q ⧸ J.map (algebraMap σ.B (Localization.AtPrime Q))) := by
    have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' ((Ideal.map_mono le).trans (Localization.AtPrime.map_eq_maximalIdeal (I := Q)).le))
    have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := J.map (algebraMap σ.B (Localization.AtPrime Q))))
    exact ConeAux.regular_of_isLocalization (Algebra.algebraMapSubmonoid (σ.B ⧸ J) Q.primeCompl)
  exact key _ le

theorem eisFrom_le {R : Type} [CommRing R] {x : Pt O (S.Tor N) R} {K} : (eisFrom S N O k).map x ≤ K ↔ (p : R) ∈ K ∧ ∀ i : Fin N, k ≤ i.1 → (S.GlobalCharacterIdeal O i).map x ≤ K := by
  simp only [eisFrom, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_iSup, sup_le_iff, iSup_le_iff, Ideal.span_singleton_le_iff_mem]

theorem span_int_le_iff_rat_zeta_mem_comap (P : Th.ComplexesTheorems) {a : At Pa σ 𝔤 c} {l ν K} (h : a.IsNextZetaMeasure (fun _ => true) l ν) (le : a.𝔧 ≤ K) (x : a.X (l + 1) ≤ K) :
    Ideal.span {S.int ν 1, S.int ν F.dε} ≤ K ↔ rat σ.δ l.castSucc l.succ S.zeta ∈ K.comap a.f ∧ rat σ.δ l.castSucc l.succ S.zeta' ∈ K.comap a.f := by
  obtain ⟨μ, ⟨u, hu⟩, h⟩ := h
  have t : a.T (fun _ => true) (l + 1) ≤ K := fun r m => x (Submodule.mem_iSup_of_mem 0 (Ideal.le_colon (Ideal.mem_sup_left m)))
  have e f (hf : S.IsFn f) : S.int ν f ∈ K ↔ S.int μ f ∈ K := by
    refine (Submodule.sub_mem_iff_left K (sup_le t (eisFrom_le.2 ((eisFrom_le.1 le).imp_right fun k i hi => ?_)) (h f hf))).symm.trans (by rw [sub_sub_cancel])
    rw [map_IU_pull_eq_castLE _ (by omega)]; exact k _ hi
  rw [pair_le, e 1 ⟨1, rfl⟩, e _ isFn_dε, int_one]
  refine Iff.trans (b := ((σ.δ.map a.f).pull (S.glob l.castSucc / S.glob l.succ)).zp S.zeta ∈ K ∧ ((σ.δ.map a.f).pull (S.glob l.castSucc / S.glob l.succ)).zp S.zeta' ∈ K)
    (Sheet.pair_mem_iff (c := u⁻¹) ?_) .rfl
  rw [← hu, mul_comm μ, Units.inv_mul_cancel_left, sub_self]; exact zero_mem _

theorem eis_top (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) (low : a.X (j + 1) ≤ a.X (j + 2) ⊔ σ.I.map a.f)
    (later : ∀ l > j, ∃ ν, a.IsNextZetaMeasure (fun _ => true) l ν ∧ a.X (l + 2) ⊔ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) =
      a.X (l + 1) ⊔ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) ⊔ Ideal.span {S.int ν 1, S.int ν F.dε}) :
    a.X (n + 2) ⊔ a.𝔧 = a.X (j + 2) ⊔ Ideal.span {(p : a.R)} ⊔ (RingHom.ker σ.π).map a.f := by
  refine eq_of_forall_ge_iff fun K => ?_
  have hj : a.𝔧 ≤ K ↔ (p : a.R) ∈ K ∧ ∀ i ≥ j.succ, (S.GlobalCharacterIdeal O i).map σ.δ ≤ K.comap a.f := eisFrom_le.trans (by simp only [Ideal.map_le_iff_le_comap]; rfl)
  have ind (le : a.𝔧 ≤ K) m (lo : j.1 ≤ m) (hi : m < n + 1) : a.X (m + 2) ≤ K ↔ a.X (j + 2) ≤ K ∧
      ∀ l > j, l.1 ≤ m → rat σ.δ l.castSucc l.succ S.zeta ∈ K.comap a.f ∧ rat σ.δ l.castSucc l.succ S.zeta' ∈ K.comap a.f := by
    induction m, lo using Nat.le_induction with
    | base => exact (and_iff_left fun l a b => (a.not_ge b).elim).symm
    | succ m lo ih =>
      obtain ⟨ν, h, e⟩ := later ⟨m + 1, hi⟩ (Nat.lt_succ_of_le lo)
      replace e := congrArg (· ≤ K) e
      specialize ih (by omega)
      simp only [sup_le_iff, (eisFrom_le.1 le).2 (Fin.succ ⟨m + 1, hi⟩) (by simp; omega), and_true] at e
      rw [e, and_congr_right (span_int_le_iff_rat_zeta_mem_comap H.partI h le)]
      refine ⟨fun x => (ih.1 x.1).imp_right fun k l a b => ?_, fun x => ⟨ih.2 ⟨x.1, fun l a b => x.2 l a (by omega)⟩, x.2 _ (Nat.lt_succ_of_le lo) le_rfl⟩⟩
      obtain b | b := Nat.of_le_succ b
      · exact k l a b
      obtain rfl : l = ⟨m + 1, hi⟩ := Fin.ext b
      exact x.2
  rw [sup_le_iff, sup_le_iff, sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.map_le_iff_le_comap, show RingHom.ker σ.π = _ ⊔ links j σ.δ from σ.ker, Sh.low_le]
  refine ⟨fun ⟨x, le⟩ => ?_, fun ⟨⟨x, p⟩, _, _, u, z⟩ => ⟨(ind (hj.2 ⟨p, u⟩) n j.is_le n.lt_succ_self).2 ⟨x, fun l h _ => z l h⟩, hj.2 ⟨p, u⟩⟩⟩
  obtain ⟨x, z⟩ := (ind le n j.is_le n.lt_succ_self).1 x
  have := low.trans (sup_le x (Ideal.map_le_of_le_comap ((hj.1 le).2 _ le_rfl)))
  rw [a.X_low H, Ideal.map_le_iff_le_comap, sup_le_iff] at this
  exact ⟨⟨x, (hj.1 le).1⟩, this.1, this.2, (hj.1 le).2, fun l h => z l h l.is_le⟩

end ArtinAllFields.CyclicPatchedModules.SmoothCrossing.CrossingBoundary
