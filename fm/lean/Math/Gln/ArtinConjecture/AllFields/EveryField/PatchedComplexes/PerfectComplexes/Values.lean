import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.WeakLinks.Sheet
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.KatzExtension
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PerfectComplexOperators
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing _root_.ArtinAllFields.OperatorCalculus
open _root_.ArtinAllFields.CyclicPatchedModules (IsLetter integ)
open scoped ArtinAllFields.CyclicPatchedModules.PolarWords
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {O B C : Type} [CommRing O] [IsCoef p O] [CommRing B] [IsCNL B]
  [CommRing C] [IsLocalRing C] {Pa : CyclicPatchedModules.Patched E O} {Th Th' : Theory E O}

theorem letter_step (U : OpenSubgroup T.LevelClassGroup) (c : T.LevelClassGroup ⧸ U.toSubgroup → C) : IsLetter fun g : T.LevelClassGroup => c g :=
  fun _ => ⟨U, fun g h m => by beta_reduce; rw [QuotientGroup.mk_mul_of_mem g m, sub_self]; exact zero_mem _⟩

theorem letter_out {l : T.LevelClassGroup → C} (h : IsLetter l) (n : ℕ) : ∃ U : OpenSubgroup T.LevelClassGroup, ∀ g : T.LevelClassGroup, l g - l (g : T.LevelClassGroup ⧸ U.toSubgroup).out ∈ maximalIdeal C ^ n :=
  (h n).imp fun U k g => by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
    rw [e, sub_mem_comm_iff]; exact k g _ u.2

variable (C) in
def cell {U : OpenSubgroup T.LevelClassGroup} (q : T.LevelClassGroup ⧸ U.toSubgroup) (g : T.LevelClassGroup) : C := if (g : T.LevelClassGroup ⧸ U.toSubgroup) = q then 1 else 0

section
variable {U : OpenSubgroup T.LevelClassGroup} (q : T.LevelClassGroup ⧸ U.toSubgroup)

theorem letter_cell : IsLetter (cell C q) := letter_step U fun a => if a = q then 1 else 0

theorem comp_cell {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : f ∘ cell A q = cell B q := funext fun _ => by simp [cell, apply_ite f]

theorem integ_cell (μ : Iwasawa B T.LevelClassGroup) : integ μ (cell B q) = (proj U μ).coeff q := by
  refine sub_eq_zero.1 (IsHausdorff.haus' (I := maximalIdeal B) _ fun n => SModEq.zero.2 ?_)
  have := (letter_cell q).integ_spec μ n U (fun a => if a = q then 1 else 0) fun _ => by simp [cell]
  rw [Finsupp.sum_eq_single q (by simp +contextual) (by simp)] at this
  simpa using this
end

theorem theory_unique {D : Ends E O} (P : Th.ComplexesTheorems) (P' : Th'.ComplexesTheorems) (G : D.Gives Th) (G' : D.Gives Th') (hS : S.Large)
    {x : ArtinAllFields.Pt O (S.Tor (n + 1)) C} (h : S.Near x) :
    Th.sheet x = Th'.sheet x ∧ (Th.IsPointOfSheet x → ∀ w ∉ S, Th.hecke x (F.prime w) = Th'.hecke x (F.prime w)) := by
  obtain ⟨B, _, _, y, g, rfl, -, c, -⟩ := h.exists_along
  have := c.noetherian
  have A := P.atLevel hS n
  have A' := P'.atLevel hS n
  have t : Th.T y = Th'.T y := AdicCompletionLimits.ideal_eq_of_artinian_localHom fun R _ _ _ q _ => by
    rw [← A.T_map y q c.near (AdicCompletionLimits.near_map c.near q), ← A'.T_map y q c.near (AdicCompletionLimits.near_map c.near q), G.T_eq hS _ (AdicCompletionLimits.nil_map c.near.seed q),
      G'.T_eq hS _ (AdicCompletionLimits.nil_map c.near.seed q)]
  have s : Th.sheet y = Th'.sheet y := Ideal.ext fun _ => by rw [A.mem_sheet y c.near c.flat, A'.mem_sheet y c.near c.flat, t]
  have e : Th.sheet (y.map g) = Th'.sheet (y.map g) := by rw [A.sheet_map y g c.near h, A'.sheet_map y g c.near h, s]
  refine ⟨e, fun on w hw => Polynomial.ext fun k => ?_⟩
  rw [A.hecke_map y g c.near on w hw, A'.hecke_map y g c.near ⟨h, e ▸ on.2⟩ w hw, Polynomial.coeff_map, Polynomial.coeff_map, ← RingHom.sub_mem_ker_iff]
  refine (P.on_map_iff hS c.near h).1 on (AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun R _ _ _ q _ le => ?_)
  have nil := AdicCompletionLimits.nil_map c.near.seed q
  have o := (P.on_map_iff hS c.near (AdicCompletionLimits.near_of_nil nil)).2 le
  have d : D.IsPointOfLocus D.e₀ (y.map q) := ⟨nil, le_bot_iff.1 ((G.T_eq hS _ nil).ge.trans ((le_sup_left.trans (P.le_sheet hS o.1)).trans o.2.le))⟩
  rw [map_sub, ← Polynomial.coeff_map, ← Polynomial.coeff_map, ← A.hecke_map y q c.near o w hw,
    ← A'.hecke_map y q c.near ((P'.on_map_iff hS c.near o.1).2 (s ▸ le)) w hw, G.hecke_eq hS _ d w hw, G'.hecke_eq hS _ d w hw, sub_self]

variable (re : CyclicPatchedModules.IsReal Pa Th) (hS : S.Large)
include re hS

theorem real_unique {x : ArtinAllFields.Pt O (S.Tor (n + 1)) C} (h : S.Near x) :
    Th.sheet x = Pa.toEnds.theory.sheet x ∧ (Th.IsPointOfSheet x → ∀ w ∉ S, Th.hecke x (F.prime w) = Pa.toEnds.theory.hecke x (F.prime w)) :=
  theory_unique re.partI (CyclicPatchedModules.Sd.partI re.imports).theory re.gives (CyclicPatchedModules.Sd.partI re.imports).gives hS h

theorem real_on {x : ArtinAllFields.Pt O (S.Tor (n + 1)) C} (h : Th.IsPointOfSheet x) : Pa.toEnds.theory.IsPointOfSheet x := ⟨h.1, (real_unique re hS h.1).1 ▸ h.2⟩

theorem real_katz {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} (h : Pa.toEnds.theory.IsKatz θ) : Th.IsKatz θ where
  seed := h.seed
  reduce := h.reduce
  euler T d w hw dp φ fr _ _ _ y o := by
    rw [(real_unique re hS o.1).2 o w fun m => hw (d.le m)]; exact h.euler T d w hw dp φ fr y (real_on re hS o)
  cut T d hT _ _ _ x nr z ρ e ρ₀ e₀ o u o₀ le r := (real_unique re hT nr).1.trans <|
    h.cut T d hT x nr z ρ e ρ₀ e₀ (real_on re hT o) u (real_on re hS o₀) le <|
      r.imp_right fun r => ⟨r.1, r.2.1, fun w a b => (real_unique re hS o₀.1).2 o₀ w b ▸ r.2.2 w a b⟩
  law x o := h.law x (real_on re hS o)

variable {y : ArtinAllFields.Pt O (S.Tor (n + 1)) B} (seed : S.IsSeedPt y.centre) {z : List (S.LevelClassGroup → S.𝔸 O (n + 1))}
include seed

theorem exists_long {m : ℕ} (pos : m ≠ 0) : ∃ z, m ∣ List.length z ∧ Pa.IsSeedWord (.id _) y.centre z ∧ Pa.IsAdapted (.id _) y.centre y.centre z := by
  have cm (I : Ideal (S.𝔸 O (n + 1))) : I.comap (push O (.id _)) = I := by ext; rw [Ideal.mem_comap, push_id]
  obtain ⟨z, h⟩ := re.imports.exists_seedWord hS.1.ample hS.2.hypP (δ := .id _) ⟨.id _, fun _ => rfl⟩ (𝔰 := y.centre) (by rwa [cm])
  obtain ⟨w, d, mem⟩ : ∃ w : List _, m ∣ w.length ∧ ∀ l, l ∈ w ↔ l ∈ z := ⟨(List.replicate m z).flatten, by simp, by simp [pos]⟩
  have hz : Pa.IsSeedWord (.id _) y.centre w := { h with
    letter := by simpa only [mem] using h.letter
    unit := by simpa only [mem] using h.unit
    polar := by simpa only [CyclicPatchedModules.Patched.down, List.mem_map, mem] using h.polar }
  exact ⟨w, d, hz, hz.letter, hz.unit, fun i => (hz.polar i).imp fun l h =>
    ⟨h.1, h.2.1, fun j m => Ideal.map_le_of_le_comap (seed.eis_le.trans (cm _).ge) (h.2.2 j m)⟩⟩

theorem word_spec (hz : Pa.IsSeedWord (.id _) y.centre z) (ad : Pa.IsAdapted (.id _) y.centre y.centre z) :
    ∃ v, Defines y (maximalIdeal B) (Pa.on (.id _) (fun _ => true) z) (CyclicPatchedModules.topDeg F (n + 1)) (Th.T y) v ∧
    ∀ w ∉ S, ∀ k, v ((Pa.ch (.id (S.Tor (n + 1)))).hecke _ (F.prime w) k) - (Th.hecke y (F.prime w)).coeff k ∈ Th.sheet y := by
  have H := re.imports
  have A := re.partI.atLevel hS n
  have near : S.Near y := ⟨Top.ResolutionSupport.complete _ seed.eis_le, seed⟩
  have par := hz.par
  have sy : S.IsSeedPt (y.pull (.id _)).centre := by rwa [Pt.pull_id]
  obtain ⟨v, df⟩ := H.defines hS (fun _ => true) par sy ad
  rw [Pt.pull_id] at df
  have d (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (q : B →+* R) [IsLocalHom q] := df R q <|
    let ⟨k, h⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›; ⟨k, le_bot_iff.1 ((Ideal.pow_right_mono (map_maximalIdeal_le _) k).trans h.le)⟩
  have e : Pa.toEnds.hat (fun _ => true) y = Th.T y := AdicCompletionLimits.ideal_eq_of_artinian_localHom fun R _ _ _ q _ => by
    have nil := AdicCompletionLimits.nil_map seed q
    have k := H.ideal_eq hS (fun _ => true) (x := y.map q) (δ := .id _) (z := z) (by rwa [Pt.centre_map]) (by rwa [Pt.pull_id])
    rw [Pt.pull_id] at k
    exact (d R q).2.1.symm.trans (k.trans ((re.gives.T_eq hS _ nil).symm.trans (A.T_map _ q near (AdicCompletionLimits.near_of_nil nil))))
  refine ⟨v, e ▸ df, fun w hw k => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun R _ _ _ q _ le => ?_⟩
  have nil := AdicCompletionLimits.nil_map seed q
  have nr := AdicCompletionLimits.near_of_nil nil
  have T := (Ideal.map_eq_bot_iff_le_ker q).2 ((le_sup_left.trans (re.partI.le_sheet hS near)).trans le)
  obtain ⟨-, id, V⟩ := d R q
  rw [e, T] at id
  rw [map_sub]
  refine id.le ((V _).iff.1 ?_)
  have := H.val_hecke hS (x := y.map q) (δ := .id _) (z := z) (by rwa [Pt.centre_map]) (by rwa [Pt.pull_id]) hw k
  rwa [Pt.pull_id, ← re.gives.hecke_eq hS _ ⟨nil, (re.gives.T_eq hS _ nil).symm.trans ((A.T_map _ q near nr).trans T)⟩ w hw,
    A.hecke_map _ q near ((re.partI.on_map_iff hS near nr).2 le) w hw, Polynomial.coeff_map] at this

variable {v : End ((Pa.ch (.id _)).Y (S.ends (fun _ => true) (n + 1))) → B}
  (df : Defines y (maximalIdeal B) (Pa.on (.id _) (fun _ => true) z) (CyclicPatchedModules.topDeg F (n + 1)) (Th.T y) v)

theorem T_le : Th.T y ≤ Th.sheet y ∧ Th.sheet y ≤ RingHom.ker (residue B) :=
  have near : S.Near y := ⟨Top.ResolutionSupport.complete _ seed.eis_le, seed⟩
  ⟨le_sup_left.trans (re.partI.le_sheet hS near), (le_maximalIdeal (re.partI.sheet_ne_top hS near)).trans ker_residue.ge⟩

include df

theorem val_eq [IsArtinianRing C] (q : B →+* C) [IsLocalHom q] (le : Th.sheet y ≤ RingHom.ker q) {f r}
    (h : Val (y.map q) (Pa.on (.id _) (fun _ => true) z) (CyclicPatchedModules.topDeg F (n + 1)) f r) : q (v f) = r :=
  let ⟨_, e, V⟩ := CyclicPatchedModules.Sd.cuts_ideal_val_comp_of_isArtinianRing df q
  sub_eq_zero.1 ((e.trans ((Ideal.map_eq_bot_iff_le_ker q).2 ((T_le re hS seed).1.trans le))).le ((V f).iff.1 h))

theorem exists_mass (hz : Pa.IsSeedWord (.id _) y.centre z) : ∃ θ : S.BoundedMeasures y.centre, Th.IsKatz θ ∧ Th.Extends θ ∧ ∀ T ≥ S, ∀ (U : OpenSubgroup T.LevelClassGroup) (q : T.LevelClassGroup ⧸ U.toSubgroup),
    v ((Pa.ch (.id (S.Tor (n + 1)))).Z _ T (cell _ q)) - (proj U (θ.val T (y.germ T.LevelClassGroup))).coeff q ∈ Th.sheet y := by
  have H := re.imports
  have P := CyclicPatchedModules.Sd.partI H
  have near : S.Near y := ⟨Top.ResolutionSupport.complete _ seed.eis_le, seed⟩
  obtain ⟨θ₀, k⟩ := CyclicPatchedModules.Sd.exists_katzOf H hS hz fun _ => true
  obtain ⟨θ, K, A⟩ := AdicCompletionLimits.exists_katz P hS (CyclicPatchedModules.Sd.isKatz H hS hz k)
  refine ⟨θ, real_katz re hS K, fun T d hT V dV _ _ _ _ x o u r x₀ e o₀ r₀ le => (CyclicPatchedModules.Sd.extends_of_agree H hS hz k A T d hT V dV x (real_on re hT o) u r x₀ e
    (real_on re hS o₀) r₀ le).imp fun _ => .imp_left (real_katz re hT), fun T le U c => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun R _ _ _ q _ z => ?_⟩
  have nil := AdicCompletionLimits.nil_map seed q
  have o := CyclicPatchedModules.Sd.IsEisensteinNeighbourhoodPoint.of_le nil (y.centre_map q).le
  have on := (re.partI.on_map_iff hS near (AdicCompletionLimits.near_of_nil nil)).2 z
  have : IsCNL R := {}
  have : PComplete p R := on.near.pComplete
  have V := CyclicPatchedModules.Sd.val_eq_moments H hS hz k le (δ := .id _) (x := y.map q) (by rwa [Pt.pull_id]) 1 (f := cell _ c)
    ((continuous_of_discreteTopology (f := fun a => if a = c then (1 : ℤ_[p]) else 0)).comp QuotientGroup.continuous_mk)
  have nr : S.Near ((y.map q).map (algebraMap R (Iwasawa R T.LevelClassGroup))) := AdicCompletionLimits.near_of_nil ⟨by rwa [Pt.centre_map, Pt.centre_map], (o.map _).nil⟩
  rw [CyclicPatchedModules.Sd.pushWord_id, show ((ContinuousMonoidHom.id (S.Tor (n + 1))).coprod 1).prod (.snd _ T.LevelClassGroup) = .id _ from ContinuousMonoidHom.ext fun _ => by simp,
    Pt.pull_id, ← A.eq (Pt.germ_fst ..) ((AdicCompletionLimits.onT (P.atLevel hS n) (real_on re hS on)).map (P.atLevel hS n) nr) (by rw [Pt.centre_map, Pt.centre_map]),
    θ.map_germ (near.over le_rfl) o.over, ← CyclicPatchedModules.integral_padicIntHom_comp, comp_cell, integ_cell, proj_mapCoeff, MonoidAlgebra.coeff_mapRingHom] at V
  · rw [map_sub, ← val_eq re hS seed df q z V, sub_eq_zero]
    exact congrArg (fun l => q (v ((Pa.ch (.id _)).Z _ T l))) (funext fun g => by unfold cell; split_ifs <;> simp)
  · exact (continuous_of_discreteTopology (f := fun a => if a = c then (1 : ℤ_[p]) else 0)).comp QuotientGroup.continuous_mk

omit re seed df in
theorem exists_residual (H : Pa.Imports) (seed : S.IsWeakSeedPoint y.centre) {I} (df : Defines y (maximalIdeal B) (Pa.on (.id _) (fun _ => true) z) (CyclicPatchedModules.topDeg F (n + 1)) I v)
    (le : I ≤ RingHom.ker (residue B)) (ad : Pa.IsAdapted (.id _) y.centre y.centre z) : ∃ G : Submonoid (End ((Pa.ch (.id _)).Y (S.ends (fun _ => true) (n + 1)))),
    (∀ a ∈ G, ∀ b ∈ G, residue B (v (a * b)) = residue B (v a) * residue B (v b)) ∧ (∀ l, IsLetter l → End.of ((Pa.ch (.id _)).Z _ S l) ∈ G) ∧
      ∀ (U : OpenSubgroup S.LevelClassGroup) (q : S.LevelClassGroup ⧸ U.toSubgroup), residue B (v ((Pa.ch (.id _)).Z _ S (cell _ q))) = residue B (y ((proj U (eisMeas n H hS)).coeff q)) := by
  have h := @Exists.choose_spec _ _ (H.val_eisenstein_weakSeed hS.polar (fun _ => true) (δ := .id (S.Tor (n + 1))) CyclicPatchedModules.Sd.par_id le_rfl)
  obtain ⟨-, id, V⟩ := CyclicPatchedModules.Sd.cuts_ideal_val_comp_of_isArtinianRing df (residue B)
  have e := fun f hf => sub_eq_zero.1 ((id.trans ((Ideal.map_eq_bot_iff_le_ker _).2 le)).le ((V _).iff.1 (h (y.map (residue B)) z (by rwa [Pt.pull_id, Pt.centre_map])
    (by rwa [Pt.centre_map]) (fun i a m => by rw [Pt.pull_id]; exact (residue_eq_zero_iff _).2 (seed.eis_le (Ideal.mem_sup_right (Ideal.mem_iSup_of_mem i m)))) f hf)))
  have ap : ∀ f g : List (S.LevelClassGroup → S.𝔸 O (n + 1)), Pa.on (.id _) (fun _ => true) (f ++ g) = Pa.on (.id _) _ f * Pa.on (.id _) _ g := fun _ _ => by
    simp only [CyclicPatchedModules.Patched.on, CyclicPatchedModules.Chains.word, List.map_append, List.prod_append]
  refine ⟨⟨⟨Pa.on (.id _) (fun _ => true) (T := S) '' {f | ∀ l ∈ f, IsLetter l}, ?_⟩, [], by simp, rfl⟩, ?_, fun l hl => ⟨[l], by simpa, mul_one _⟩, fun U q => ?_⟩
  · rintro _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩; exact ⟨_, List.forall_mem_append.2 ⟨a, b⟩, ap f g⟩
  · rintro _ ⟨f, a, rfl⟩ _ ⟨g, b, rfl⟩
    rw [← ap, e f a, e g b, e _ (List.forall_mem_append.2 ⟨a, b⟩), List.map_append, List.prod_append]
  · refine (e [cell _ q] (by simpa using letter_cell q)).trans ((mul_one _).trans (congrArg (y.map (residue B)) ?_))
    beta_reduce
    rw [integ_cell, eisMeas, map_smul (proj U), MonoidAlgebra.coeff_smul, Finsupp.smul_apply, Algebra.smul_def, smul_eq_mul]

end ArtinAllFields.EF.Sh.PerfectComplexOperators
