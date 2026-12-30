import Gln.ArtinConjecture.AllFields.PatchedComplexes.Reflection.Consequences
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Katz
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Measure
import Gln.ArtinConjecture.AllFields.CharacterSpaces.TerminalLink
namespace ArtinAllFields.CyclicPatchedModules.Reflection₂
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev

section
open OperatorCalculus
variable {A R : Type} [CommRing A] [CommRing R] {Y Y' : OperatorCalculus.Cx A} {z f : End Y} {z' f' : End Y'} {j : ℤ} {r r' : R}

theorem val_move [IsLocalRing R] [IsNoetherianRing R] {y : (ℕ → A) →+* R} {x : A →+* R} (hx : y.comp (Pi.constRingHom ℕ A) = x)
    (ul : IsUltra ((maximalIdeal R).comap x) y)
    (h : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C) [IsLocalHom q], Cuts (q.comp x) z j ∧ Val (q.comp x) z j f (q r)) :
    Cuts y (pows z) j ∧ Val y (pows z) j (OperatorCalculus.seq fun _ => f) r := by
  have m : IsMove ((maximalIdeal R).comap x) y := by
    generalize (maximalIdeal R).comap x = P at ul ⊢
    obtain ⟨_, g, rfl⟩ := ul
    have := (isMove_ultra (algebraMap A (Localization.AtPrime P))).map g
    rwa [show (maximalIdeal _).comap (algebraMap A (Localization.AtPrime P)) = P from
      Ideal.ext (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P ·)] at this
  have c := m.cuts (h _ (residue R)).1
  obtain ⟨s, v⟩ := c.exists_val (OperatorCalculus.seq fun _ => f)
  refine ⟨c, v.iff.2 (AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => ?_)⟩
  have m' : IsMove ((maximalIdeal C).comap (q.comp x)) (q.comp y) := by rw [← Ideal.comap_comap, maximalIdeal_comap]; exact m.map q
  subst hx
  obtain ⟨L, hL⟩ := OperatorCalculus.Lift.exists_const ℕ Y
  have w := (Cuts.val_lift (x := q.comp y) L (h C q).1).2 (h C q).2
  rw [hL, hL] at w
  have := (c.val_map q v).iff.1 ((m'.val_iff (h C q).1 (fun a ha => ⟨1, (pow_one _).trans ha⟩) _ _).2 w)
  rwa [c.ideal_map, (Ideal.map_eq_bot_iff_le_ker _).2 le, ← map_sub] at this

theorem v_compare {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {z f : Module.End R M} {z' f' : Module.End R N}
    (a : M →ₗ[R] N) (b : N →ₗ[R] M) {c : R} (ab : b ∘ₗ a = c • 1) (hz : a ∘ₗ z = z' ∘ₗ a) (hf : a ∘ₗ f = f' ∘ₗ a)
    (v : RankOneValues.V z f r) (v' : RankOneValues.V z' f' r') : RankOneValues.V z 0 (c * (r' - r)) := by
  obtain ⟨n, v⟩ := v
  obtain ⟨m, v'⟩ := v'
  have hz (u) : (z' ^ m) (a u) = a ((z ^ m) u) := congr($(Module.End.commute_pow_left_of_commute hz.symm m) u)
  have hf (u) : f' (a u) = a (f u) := congr($hf.symm u)
  have ab (u) : b (a u) = c • u := congr($ab u)
  have w : c • (z ^ m * f * z ^ m) = r' • c • (z ^ m * z ^ m) := LinearMap.ext fun u => by
    simpa only [Module.End.mul_apply, LinearMap.smul_apply, hz, hf, map_smul, ab] using congr(b ($v' (a u)))
  have k (i l : ℕ) (g : Module.End R M) : z ^ i * (z ^ l * g * z ^ l) * z ^ i = z ^ (i + l) * g * z ^ (l + i) := by simp only [pow_add, mul_assoc]
  have k' (i l : ℕ) := k i l 1
  have v := congr(z ^ m * $v * z ^ m)
  have w := congr(z ^ n * $w * z ^ n)
  simp only [mul_one] at k'
  simp only [mul_smul_comm, smul_mul_assoc, k, k', add_comm m n] at v w
  exact ⟨n + m, by rw [mul_zero, zero_mul, mul_smul, sub_smul, smul_sub, ← v, w, smul_comm, sub_self]⟩

theorem val_compare {x : A →+* R} {a : Y ⟶ Y'} {b : Y' ⟶ Y} {c : A} (ab : Htpy (a ≫ b) (c • 𝟙 _)) (hz : OperatorCalculus.Null x (z ≫ a - a ≫ z'))
    (hf : OperatorCalculus.Null x (f ≫ a - a ≫ f')) (v : Val x z j f r) (v' : Val x z' j f' r') : x c * (r' - r) ∈ OperatorCalculus.ideal x z j := by
  have k {Z : OperatorCalculus.Cx A} {u w : Y ⟶ Z} (h : OperatorCalculus.Null x (u - w)) : RankOneValues.hmap (tens x) j u = RankOneValues.hmap (tens x) j w := by
    rw [← sub_add_cancel u w, RankOneValues.cohomologyMap_add₂, RankOneValues.cohomologyMap_eq_zero_of_rankAt _ (h j), zero_add]
  have k' {u : Y ⟶ Y} {w : Y' ⟶ Y'} (h : OperatorCalculus.Null x (u ≫ a - a ≫ w)) := (RankOneValues.cohomologyMap_comp₆ ..).symm.trans ((k h).trans (RankOneValues.cohomologyMap_comp₆ ..))
  rw [mem_ideal, RankOneValues.val_iff, map_zero]
  exact v_compare _ _ ((RankOneValues.cohomologyMap_comp₆ ..).symm.trans ((k (ab.null x)).trans ((RankOneValues.rho_smul (tens x) j c (1 : End Y)).trans (by rw [map_one]))))
    (k' hz) (k' hf) (RankOneValues.val_iff.1 v) (RankOneValues.val_iff.1 v')
end

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n k : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] {Pa : Patched E O} {Th : Theory E O}

theorem sub_mem_of_int [IsNoetherianRing R] [PComplete p R] {I : Ideal R} {μ ν : Iwasawa R S.LevelClassGroup} (h : ∀ f, S.IsFn f → S.int μ f - S.int ν f ∈ I) :
    μ - ν ∈ I.map (algebraMap R _) := by
  classical
  have i (μ : Iwasawa R S.LevelClassGroup) (U c) : S.int μ (MovedPoints.ind U c) = (Iwasawa.proj U μ).coeff c :=
    (sub_eq_zero.1 (PointAux.eq_zero (p := p) fun n =>
      pow_dvd_moment_sub_sum μ (MovedPoints.isFn_ind U c).continuous n U (fun x => if x = c then 1 else 0) fun g => by simp [MovedPoints.ind])).trans (by simp +contextual)
  rw [← I.mk_ker, ← ker_mapCoeff (p := p) _ (IsNoetherian.noetherian _), RingHom.sub_mem_ker_iff]
  refine Iwasawa.ext fun U => ?_
  ext c
  simpa [i] using Ideal.Quotient.eq.2 (h _ (MovedPoints.isFn_ind U c))

section
variable [IsCNL R] [PComplete p R] {x : Pt O (S.Tor (k + 2)) R} {ρ : Pt O (S.Tor (k + 1)) R} (hρ : x.pull (S.trunc _) = ρ) (nr : S.Near ρ)
include hρ nr

theorem L_map_of_isArtinianRing (θ : S.BoundedMeasures ρ.centre) {C : Type} [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C) [IsLocalHom q] :
    θ.L (x.map q) = mapCoeff _ q (θ.L x) := by
  have := (AdicCompletionLimits.near_map nr q).pComplete
  have o : S.Over ρ.centre (((x.map q).germ S.LevelClassGroup).pull (S.divTw S _)).fst := by
    rw [Sheet.divTw_fst, Pt.map_pull, hρ]; exact BoundedMeasures.over_iwasawa ((AdicCompletionLimits.near_map nr q).over (Pt.centre_map_le _ _)) _
  unfold BoundedMeasures.L
  rw [Pt.germ_map, Pt.map_pull] at o ⊢
  exact θ.val_map S _ _ (by rw [Sheet.divTw_fst, hρ]; exact BoundedMeasures.over_iwasawa (nr.over le_rfl) _) o

theorem L_unique (P : Th.ComplexesTheorems) (U : Th.KatzUnique) (hS : S.Large) (deep : S.IsDeep) {θ θ' : S.BoundedMeasures ρ.centre} (h : Th.IsKatz θ) (h' : Th.IsKatz θ')
    {I : Ideal R} (sh : Th.sheet ρ ≤ I) (tor : ∀ t, IsOfFinOrder t → (x.chr t : R) - 1 ∈ I) :
    ∃ u : (Iwasawa R S.LevelClassGroup)ˣ, θ'.L x - u * θ.L x ∈ I.map (algebraMap R _) ⊔ tors R S.LevelClassGroup := by
  have key {A : Type} [CommRing A] [IsLocalRing A] (J : Ideal A) (a b : A) (h : ∀ (C : Type) [CommRing C] [IsLocalRing C] (q : A →+* C),
      Function.Surjective q → J ≤ RingHom.ker q → Associated (q a) (q b)) : ∃ u : Aˣ, a - u * b ∈ J := by
    obtain rfl | ne := eq_or_ne J ⊤
    · exact ⟨1, trivial⟩
    have := Ideal.Quotient.nontrivial_iff.2 ne
    have su := Ideal.Quotient.mk_surjective (I := J)
    have := IsLocalRing.of_surjective' _ su
    obtain ⟨u, hu⟩ := (h _ _ su J.mk_ker.ge).symm
    obtain ⟨u, rfl⟩ := surjective_units_map_of_local_ringHom _ su (.of_surjective _ su) u
    exact ⟨u, Ideal.Quotient.eq.1 (by rw [← hu, mul_comm]; rfl)⟩
  refine key _ _ _ fun C _ _ q su le => ?_
  have := IsLocalHom.of_surjective q su
  have lI : I ≤ RingHom.ker (q.comp (algebraMap R _)) := fun r hr => le (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hr))
  have nq : S.Near (ρ.map (q.comp (algebraMap R _))) := (nr.iwasawa S.LevelClassGroup).map_finite (.of_surjective q su)
  have o : Th.IsPointOfSheet _ := ⟨nq, by rw [(P.atLevel hS k).sheet_map _ _ nr nq, Ideal.map_eq_bot_iff_le_ker]; exact sh.trans lI⟩
  have l := Pt.centre_map_le ρ (q.comp (algebraMap R _))
  rw [← show (((x.germ S.LevelClassGroup).pull (S.divTw S _)).map q).fst = ρ.map (q.comp (algebraMap R _)) by
    rw [Pt.fst, Pt.map_pull, ← Pt.fst, Sheet.divTw_fst, hρ]; rfl] at o l
  have ov : S.Over ρ.centre ((x.germ S.LevelClassGroup).pull (S.divTw S _)).fst := by rw [Sheet.divTw_fst, hρ]; exact BoundedMeasures.over_iwasawa (nr.over le_rfl) _
  rw [BoundedMeasures.L, BoundedMeasures.L, ← θ'.val_map _ _ _ ov (o.1.over l), ← θ.val_map _ _ _ ov (o.1.over l)]
  refine U hS hS le_rfl le_rfl deep (fun _ a b => (b a).elim) h h' _ o l (fun w hw g _ i => ?_)
    ((Pt.augIdeal_le_ker _).2 fun c hc => Units.ext ?_) _ (by rw [toTor_self]; exact (Pt.pull_id _).symm) o l
  · rw [S.loc_of_not_mem hw, map_one, map_one]
  have a := (RingHom.sub_mem_ker_iff _).1 (lI (tor (S.glob (Fin.last _) c)⁻¹ ((S.glob (Fin.last _)).toMonoidHom.isOfFinOrder hc).inv))
  have b : q (of R c) = 1 := congrArg Units.val ((Pt.augIdeal_le_ker (x := q)).1 (le_sup_right.trans le) c hc)
  rw [Pt.snd, Pt.chr_pull, Pt.coe_chr_map, Pt.chr_pull, show ContinuousMonoidHom.inr (S.Tor (k + 1)) S.LevelClassGroup c = (1, c) from rfl, Sheet.divTw_apply,
    Pt.coe_chr (x.germ _), Pt.germ_of, map_mul q]
  dsimp only
  rw [map_one, one_mul, b, mul_one]
  exact a.trans (map_one _)
end

section
variable [IsCNL R] [PComplete p R] (H : Pa.Imports) (hS : S.Large) {x : Pt O Γ R} {δ : S.Tor (k + 2) →ₜ* Γ} {δ₀ : S.Tor (k + 1) →ₜ* Γ}
  (hδ : δ.comp (S.trunc _) = δ₀) (par : IsPar δ₀) {z : List (S.LevelClassGroup → S.𝔸 O (k + 1))} (w : Pa.IsSeedWord (.id _) (x.pull δ₀).centre z)
  (nr : S.Near (x.pull δ₀)) {θ θ' : S.BoundedMeasures (x.pull δ₀).centre} {e : ℕ → Bool}
include H hS hδ par w nr

theorem value_of_artinian (h : Pa.IsKatzOf e z θ) {f} (hf : S.IsFn f) (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C) [IsLocalHom q] :
    OperatorCalculus.ideal (q.comp x) (Pa.on δ₀ e (z.map (push O δ₀ ∘ ·))) (topDeg F (k + 1)) = (Pa.toEnds.hat e (x.pull δ₀)).map q ∧
    OperatorCalculus.Cuts (q.comp x) (Pa.on δ₀ e (z.map (push O δ₀ ∘ ·))) (topDeg F (k + 1)) ∧
    OperatorCalculus.Val (q.comp x) (Pa.on δ₀ e (z.map (push O δ₀ ∘ ·))) (topDeg F (k + 1)) ((Pa.ch δ₀).Z _ S (divBy O (δ.comp (S.glob (Fin.last _))) f))
      (q (S.int (θ.L (x.pull δ)) f)) := by
  obtain ⟨v, d⟩ := H.defines hS e (x := x) par nr.seed
    (w.toIsAdapted.map δ₀ (𝔟' := x.centre) (𝔰' := x.centre) (Ideal.map_le_iff_le_comap.2 w.seed.eis_le) le_rfl)
  obtain ⟨c, i, -⟩ := Sd.cuts_ideal_val_comp_of_isArtinianRing d q
  have nq := AdicCompletionLimits.near_map nr q
  have := nq.pComplete
  refine ⟨i, c, ?_⟩
  rw [map_int _ hf, ← L_map_of_isArtinianRing (by rw [Pt.pull_pull, hδ]) nr]
  exact H.val_divBy (x := x.map q) hS w h le_rfl (by rw [toTor_self, hδ]; rfl) (nq.over (Pt.centre_map_le _ _))
    (Sd.isNilpotent_of_le_maximalIdeal (Ideal.map_le_iff_le_comap.2 nq.seed.eis_le)) hf

theorem L_ends (fl : x.Flat) (h : Pa.IsKatzOf e z θ) (h' : Pa.IsKatzOf (fun _ => true) z θ') :
    θ.L (x.pull δ) - θ'.L (x.pull δ) ∈ (Pa.toEnds.theory.sheet (x.pull δ₀)).map (algebraMap R _) := by
  refine sub_mem_of_int fun f hf => ?_
  rw [AdicCompletionLimits.sheet_eq_sat (H.partI.atLevel hS k) nr ((Sd.flat_par (O := O) par).comp fl), AdicCompletionLimits.mem_sat]
  refine Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.map_le_iff_le_comap.2 fun b hb => ?_) (IsNoetherian.noetherian _)
  obtain ⟨m, a, g, ag, -, cm⟩ := H.equiv_off (δ := δ₀) hS.1 (isSupport_ends fun _ => true) (isSupport_ends e) fun I a c => Sd.bdry_le a c hb
  refine ⟨m, Ideal.mem_sup_left (S := Pa.toEnds.hat (fun _ => true) (x.pull δ₀)) (AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => ?_)⟩
  obtain ⟨i, -, v⟩ := value_of_artinian H hS hδ par w nr h' hf C q
  obtain ⟨M, hM⟩ := Sd.exists_inters (q.comp x) a
  have := val_compare (v := v) (v' := (value_of_artinian H hS hδ par w nr h hf C q).2.2) ag
    ((hM _ _).1 (Sd.pair_prod _ fun l hl => (hM _ _).2 ((cm (.zeta S le_rfl l (MovedPoints.ls_pz_of_ls δ₀ w.letter l hl))).1.null _)))
    ((cm (.zeta S le_rfl _ (isLetter_divBy _ hf))).1.null _)
  have := i.le this
  rwa [(Ideal.map_eq_bot_iff_le_ker _).2 le, RingHom.comp_apply, map_pow, ← map_sub, ← map_mul] at this
end

open EisensteinContinuation₃
variable {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

theorem exists_measure_specialPoint (H : IsReal Pa Th) {y : (ℕ → S.𝔸 O (n + 2)) →+* σ.B} {z : List (S.LevelClassGroup → S.𝔸 O (j + 1))} (bs : base y = σ.δ) (ul : IsUltra σ.δ.centre y)
    (word : Pa.IsSeedWord (.id _) (σ.δ.pull (head S (j + 1) _)).centre z) (e : ℕ → Bool) : ∃ (μ : Iwasawa σ.B S.LevelClassGroup) (u : (Iwasawa σ.B S.LevelClassGroup)ˣ),
    μ - u * specialPointMeasure σ ∈ (Th.sheet (σ.δ.pull (head S (j + 1) _)) ⊔ (tors O _).map σ.δ).map (algebraMap σ.B _) ⊔ tors σ.B S.LevelClassGroup ∧
    Pa.IsThetaZetaMeasure z e (.id _) y j.succ μ ∧
    OperatorCalculus.Cuts y (OperatorCalculus.pows (Pa.on (head S (j + 1) (n + 2)) e (z.map (push O (head S (j + 1) (n + 2)) ∘ ·)))) (topDeg F (j + 1)) ∧
    ∀ f, S.IsFn f → Pa.LowVal z e (head S (j + 1) (n + 2)) y (divBy O ((head S (j + 1 + 1) (n + 2)).comp (S.glob (Fin.last _))) f) (S.int μ f) := by
  have le : j.1 + 1 + 1 ≤ n + 2 := by omega
  have hh : (head S (j + 1 + 1) (n + 2)).comp (head S (j + 1) _) = head S (j + 1) _ := MovedPoints.head_head (δ := .id _) (Nat.le_succ _)
  have hδ : (head S (j + 1 + 1) (n + 2)).comp (S.trunc _) = head S (j + 1) _ := by rw [MovedPoints.trunc_eq, hh]
  have hρ : (σ.δ.pull (head S (j + 1 + 1) _)).pull (S.trunc _) = σ.δ.pull (head S (j + 1) _) := by rw [Pt.pull_pull, hδ]
  have nr : S.Near (σ.δ.pull (head S (j + 1) _)) := by rw [← Pt.pull_id (σ.δ.pull _)]; exact .of_complete word.seed
  have := nr.pComplete
  have par : IsPar (head S (j + 1) (n + 2)) := ⟨head S _ _, fun t => funext fun i => by
    rw [MovedPoints.head_apply, dif_pos (by omega), MovedPoints.head_apply, dif_pos i.2]⟩
  have P := H.1.partI
  obtain ⟨θ, hθ⟩ := H.1.exists_katzOf σ.large e word
  obtain ⟨θ₁, h₁⟩ := H.1.exists_katzOf σ.large (fun _ => true) word
  obtain ⟨θ₂, h₂, A⟩ := AdicCompletionLimits.exists_katz P σ.large (H.1.isKatz σ.large word h₁)
  obtain ⟨u, hu⟩ := L_unique hρ nr H.partI H.partII.katzUnique σ.large σ.deep σ.katz (isKatz P H.partI H.gives σ.large h₂)
    (le_sup_left (b := (tors O _).map σ.δ)) fun t ht => Ideal.mem_sup_right (by
      rw [Pt.chr_pull, Pt.coe_chr, ← map_one σ.δ, ← map_sub]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, (head S _ _).toMonoidHom.isOfFinOrder ht, rfl⟩))
  have v {f} (hf : S.IsFn f) := val_move bs ul fun C _ _ _ q _ => (value_of_artinian H.1 σ.large hδ par word nr hθ hf C q).2
  refine ⟨θ.L (σ.δ.pull (head S (j + 1 + 1) _)), u, MovedPoints.cg_trans (Ideal.mem_sup_left (Ideal.map_mono le_sup_left ?_)) hu, fun f hf => ?_,
    (v isFn_dε).1, fun _ hf => (v hf).2⟩
  · rw [sheet_eq P H.partI H.gives σ.large nr]
    exact MovedPoints.cg_trans (L_ends H.1 σ.large hδ par word nr σ.stalk.flat hθ h₁) (Ideal.map_mono (AdicCompletionLimits.T_le_sheet (P.atLevel σ.large _) nr)
      (sub_mem_comm_iff.1 (A.L (P.atLevel σ.large _) nr (by rw [toTor_self, Pt.pull_id, hρ]) le_rfl)))
  · rw [show Pa.tail _ le_rfl (j + 1) = 1 from PolarWords.tail_top Pa ((ContinuousMonoidHom.id _).comp (head S j.succ (n + 2))) le_rfl,
      (isLetter_divBy _ hf).conv_one, ← show _ = (ContinuousMonoidHom.id _).comp (S.glob j.succ) from MovedPoints.head_glob le (Fin.last _)]
    exact (v hf).2

theorem exists_isRankStep_first (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) (e : ℕ → Bool) : ∃ (μ : Iwasawa σ.B S.LevelClassGroup) (u : (Iwasawa σ.B S.LevelClassGroup)ˣ),
    μ - u * specialPointMeasure σ ∈ (Th.sheet (σ.δ.pull (head S (j + 1) _)) ⊔ (tors O _).map σ.δ).map (algebraMap σ.B _) ⊔ tors σ.B S.LevelClassGroup ∧
    Pa.IsThetaZetaMeasure a.z e (.id _) a.y j.succ μ ∧
    ∀ b, IsRankStep S (fun x => a.f (σ.δ.chr (S.emb j.succ x))) b (S.int (mapCoeff _ a.f μ)) (a.T e (j + 1)) (a.T (Function.update e (j + 1) b) (j + 2)) := by
  have le : j.1 + 1 + 1 ≤ n + 2 := by omega
  have hh : (head S (j + 1 + 1) (n + 2)).comp (head S (j + 1) _) = head S (j + 1) _ := MovedPoints.head_head (δ := .id _) (Nat.le_succ _)
  have hδ : (head S (j + 1 + 1) (n + 2)).comp (S.trunc _) = head S (j + 1) _ := by rw [MovedPoints.trunc_eq, hh]
  have nr : S.Near (σ.δ.pull (head S (j + 1) _)) := by rw [← Pt.pull_id (σ.δ.pull _)]; exact .of_complete a.word.seed
  have := nr.pComplete
  obtain ⟨μ, u, hu, l, cut, v⟩ := exists_measure_specialPoint H a.base_eq a.ultra a.word e
  refine ⟨μ, u, hu, l, fun b => ?_⟩
  have g : Pa.IsGoodPt a.z e (head S (j + 1 + 1) (n + 2)) a.pt := (a.good e).head H.1 (Nat.le_succ _) le
  have bs : base a.pt = σ.δ.map a.f := congrArg a.f.comp a.base_eq
  have st : IsStalk p (base a.pt) (residue a.R) := by
    rw [bs]; exact ⟨a.stalk.1, a.stalk.2, a.stalk.etale.comp σ.stalk.etale, σ.stalk.flat.comp a.stalk.flat⟩
  obtain ⟨ν, -, hν, -, r⟩ := Patched.IsGoodPt.rung H.1 st g le_rfl (μ := mapCoeff _ a.f μ) fun f hf => by
    rw [show Pa.tail _ le_rfl (j + 1) = 1 from PolarWords.tail_top Pa ((head S _ (n + 2)).comp (head S (Fin.last (j + 1)) (j + 1 + 1))) le_rfl,
      (isLetter_divBy _ hf).conv_one, hh, ← map_int _ hf]
    exact cut.val_map a.f (v f hf)
  have r := r b
  simp only [hν rfl, hδ, bs, MovedPoints.head_emb le] at r
  exact r

end ArtinAllFields.CyclicPatchedModules.Reflection₂
