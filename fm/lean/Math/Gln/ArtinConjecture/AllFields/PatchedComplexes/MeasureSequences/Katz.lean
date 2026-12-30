import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Katz
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Reflection.Consequences
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.LowRank
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.Stalk
namespace ArtinAllFields.CyclicPatchedModules.MeasureSequences
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n N : ℕ} {O C : Type} [CommRing O] [IsCoef p O] [CommRing C]
  {Pa : Patched E O} {Th : Theory E O}

namespace KatzDivisibility

theorem v_outer {A : Type} [Ring A] [Algebra C A] {z w f : A} {b : ℕ} {r c : C} (s : OperatorCalculus.RankOneValues.IsInvertibleOnPowerImage z b) (h : OperatorCalculus.RankOneValues.V z (w * (f * w)) (r * c))
    (hc : OperatorCalculus.RankOneValues.V z (w * w) c) : OperatorCalculus.RankOneValues.V (w * z ^ b * w) f r := by
  have k {f : A} {r : C} (h : OperatorCalculus.RankOneValues.V z f r) : z ^ b * f * z ^ b = r • (z ^ b * z ^ b) :=
    let ⟨n, h⟩ := h; let ⟨_, h1, h2⟩ := s n; OperatorCalculus.RankOneValues.sandwich h h1 h2
  have := k h
  rw [mul_smul, ← k hc] at this
  exact ⟨1, by simpa [mul_assoc] using congr(w * $this * w)⟩

theorem val_outer {A : Type} [CommRing A] {x : A →+* C} {Y : OperatorCalculus.Cx A} {z w f : End Y} {j b} {r c : C} (s : OperatorCalculus.SplitAt x z j b)
    (h : OperatorCalculus.Val x z j (w * (f * w)) (r * c)) (hc : OperatorCalculus.Val x z j (w * w) c) : OperatorCalculus.Val x (w * z ^ b * w) j f r := by
  simp only [OperatorCalculus.RankOneValues.val_iff, map_mul, map_pow] at *
  exact v_outer (OperatorCalculus.RankOneValues.rho_split_of_splitAt _ s) h hc

abbrev Cos (S : F.Lev) : Type := Σ U : OpenSubgroup S.LevelClassGroup, S.LevelClassGroup ⧸ U.toSubgroup

noncomputable def cf (i : Cos S) (μ : Iwasawa C S.LevelClassGroup) : C := (Iwasawa.proj i.1 μ).coeff i.2

theorem cosetCoeff_mapCoeff {D : Type} [CommRing D] (g : C →+* D) (i : Cos S) (μ) : cf i (mapCoeff _ g μ) = g (cf i μ) := by simp [cf]
theorem cosetCoeff_smul (r : C) (i : Cos S) (μ : Iwasawa C S.LevelClassGroup) : cf i (r • μ) = r * cf i μ := by simp [cf]
theorem cosetCoeff_zero (i : Cos S) : cf i (0 : Iwasawa C S.LevelClassGroup) = 0 := by simp [cf]
theorem eq_of_cosetCoeff_eq {μ ν : Iwasawa C S.LevelClassGroup} (h : ∀ i : Cos S, cf i μ = cf i ν) : μ = ν := Iwasawa.ext fun U => by ext c; exact h ⟨U, c⟩

theorem exists_ind (i : Cos S) : ∃ f : S.LevelClassGroup → ℤ_[p], IsLocallyConstant f ∧ ∀ {C : Type} [CommRing C] [PComplete p C] (μ : Iwasawa C S.LevelClassGroup), measureIntegral μ f = cf i μ := by
  classical
  obtain ⟨U, c⟩ := i
  have := QuotientGroup.discreteTopology (N := U.toSubgroup) U.isOpen
  have lc := (IsLocallyConstant.of_discrete fun x => if x = c then (1 : ℤ_[p]) else 0).comp_continuous (QuotientGroup.continuous_mk (N := U.toSubgroup))
  exact ⟨_, lc, fun μ => (sub_eq_zero.1 (PointAux.eq_zero (p := p) fun n =>
    pow_dvd_moment_sub_sum μ lc.continuous n U (fun x => if x = c then 1 else 0) fun g => by simp)).trans (by simp +contextual [cf])⟩

variable [IsLocalRing C] [IsArtinianRing C] {x : Pt O (S.Tor (n + 1)) C} {θ θ' : S.BoundedMeasures x.centre} {M : Iwasawa (S.𝔸 O (n + 1)) S.LevelClassGroup}

theorem vanishes_of_germ (nr : S.Near x) {u : C} (h : θ.val S (x.germ S.LevelClassGroup) = u • mapCoeff _ x M) {i : Cos S} (un : IsUnit (u * x (cf i M))) :
    Vanishes θ x M := by
  intro D _ g y hy _ z
  let f (R : Type) [CommRing R] (y : Pt O (S.Tor (n + 1) × S.LevelClassGroup) R) : R :=
    cf i (θ.val S (y.fst.germ S.LevelClassGroup)) * y ((prodEquiv O (S.Tor (n + 1)) S.LevelClassGroup).symm M) - y.fst (cf i M) * θ.val S y
  have nat : AdicCompletionLimits.IsNat (S.eis O (n + 1)) x.centre.primeCompl f := fun R R' _ _ y g a b => by
    have e : θ.val S ((y.map g).fst.germ S.LevelClassGroup) = _ := θ.map_germ (x := y.fst) (g := g) (AdicCompletionLimits.over_iff.2 a) (AdicCompletionLimits.over_iff.2 b)
    simp only [f]
    rw [e, θ.val_map S y g (AdicCompletionLimits.over_iff.2 a) (AdicCompletionLimits.over_iff.2 b), cosetCoeff_mapCoeff, map_sub, map_mul, map_mul]; rfl
  have on := Sd.IsEisensteinNeighbourhoodPoint.of_le (AdicCompletionLimits.nil_of_isArtinianRing nr.seed) le_rfl
  have k {R : Type} [CommRing R] (g : C →+* R) : cf i (θ.val S ((x.map g).germ S.LevelClassGroup)) = g (u * x (cf i M)) := by
    rw [θ.map_germ on.over (on.map g).over, cosetCoeff_mapCoeff, h, cosetCoeff_smul, cosetCoeff_mapCoeff]
  have z₀ : f _ (x.germ S.LevelClassGroup) = 0 := by
    simp only [f]
    rw [Pt.germ_fst, k, h, Pt.germ_apply, AlgEquiv.apply_symm_apply, Pt.map_apply, ← Algebra.smul_def, ← Algebra.smul_def, smul_smul, mul_comm, sub_self]
  suffices e : f D y = 0 by
    simp only [f] at e
    rwa [z, mul_zero, sub_zero, hy, k, (un.map g).mul_right_eq_zero] at e
  clear_value f
  have oy : S.Over x.centre y.fst := hy ▸ (on.map g).over
  clear h un z k on
  obtain ⟨B, _, _, _, v, g₀, _, hv, rfl⟩ := AdicCompletionLimits.exists_fac nr
  simp only [Pt.centre_map] at nat oy
  have k {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (q : B →+* R) [IsLocalHom q] :
      f _ ((v.map q).germ S.LevelClassGroup) = mapCoeff _ q (f _ (v.germ S.LevelClassGroup)) := by
    have a := BoundedMeasures.over_iwasawa (hv.near.over le_rfl) S.LevelClassGroup
    have b := BoundedMeasures.over_iwasawa ((AdicCompletionLimits.near_map hv.near q).over (Pt.centre_map_le _ _)) S.LevelClassGroup
    rw [← Pt.germ_fst] at a b
    rw [Pt.germ_map] at b ⊢
    exact nat _ _ (AdicCompletionLimits.over_iff.1 a) (AdicCompletionLimits.over_iff.1 b)
  have := nat.mem_of_germ hv.isAdicCompletion (J := RingHom.ker g₀) (fun R _ _ _ q _ le => eq_of_cosetCoeff_eq fun i => by
    rw [k, cosetCoeff_mapCoeff, cosetCoeff_zero]; exact le (by rw [RingHom.mem_ker, ← cosetCoeff_mapCoeff, ← k, z₀, cosetCoeff_zero])) (AdicCompletionLimits.over_iff.1 oy) (g := g.comp g₀) hy
  rwa [(Ideal.map_eq_bot_iff_le_ker (g.comp g₀)).2 fun a (ha : a ∈ RingHom.ker g₀) => (congrArg g ha).trans g.map_zero] at this

theorem vanishes_congr (P : Th.AtLevel S (n + 1)) (U : Th.KatzUnique) (hS : S.Large) (deep : S.IsDeep) (h : Th.IsKatz θ) (h' : Th.IsKatz θ')
    (on : Th.IsPointOfSheet x) (v : Vanishes θ' x M) : Vanishes θ x M := by
  refine fun D _ g y hy tor z => v D g y hy tor ?_
  suffices k : ∀ (R : Type) [CommRing R] [IsLocalRing R] (q : D →+* R), q (θ'.val S y) = 0 from eq_zero_of_localization _ fun _ _ => k _ _
  intro R _ _ q
  have : IsLocalHom (q.comp g) := ⟨fun a ha => not_not.1 fun m : a ∈ maximalIdeal C =>
    (eq_maximalIdeal (inferInstance : ((maximalIdeal R).comap (q.comp g)).IsMaximal)).ge m ha⟩
  have ox := Sd.IsEisensteinNeighbourhoodPoint.of_le (AdicCompletionLimits.nil_of_isArtinianRing on.1.seed) le_rfl
  have oy : Sd.IsEisensteinNeighbourhoodPoint x.centre y.fst := hy ▸ ox.map g
  have nq : S.Near (x.map (q.comp g)) := AdicCompletionLimits.near_of_nil ⟨by rw [Pt.centre_map]; exact on.1.seed, (ox.map _).1⟩
  have o : Th.IsPointOfSheet _ := ⟨nq, by rw [P.sheet_map _ _ on.1 nq, on.2, Ideal.map_bot]⟩
  have l := Pt.centre_map_le x (q.comp g)
  rw [← show (y.map q).fst = x.map (q.comp g) from congrArg q.comp hy] at o l
  have := U hS hS le_rfl le_rfl deep (fun _ a b => (b a).elim) h h' _ o l (fun w hw g _ i => by rw [S.loc_of_not_mem hw, map_one, map_one])
    (fun a m => (congrArg q (tor m)).trans q.map_zero) _ (by rw [toTor_self]; exact (Pt.pull_id _).symm) o l
  rwa [θ.val_map _ _ _ oy.over (o.1.over l), θ'.val_map _ _ _ oy.over (o.1.over l), z, map_zero, associated_zero_iff_eq_zero] at this

end KatzDivisibility

open KatzDivisibility in
theorem vanishes_sandwich (H : IsReal Pa Th) (hS : S.Large) (deep : S.IsDeep) {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} (hθ : Th.IsKatz θ)
    [IsLocalRing C] [IsArtinianRing C] {x : Pt O (S.Tor (n + 1)) C} (on : Th.IsPointOfSheet x) (cen : x.centre = 𝔰) {z w : List (S.LevelClassGroup → S.𝔸 O (n + 1))}
    (hz : Pa.IsSeedWord (.id _) 𝔰 z) (hw : ∀ l ∈ w, IsLetter l ∧ integ (Pa.tail (.id (S.Tor (n + 1))) le_rfl 0) l ∉ 𝔰) {M} {u : C} (hu : IsUnit u)
    (h : ∀ l, IsLocallyConstant l →
      OperatorCalculus.Val x (Pa.on (.id _) (fun _ => true) z) (topDeg F (n + 1)) (Pa.on (.id _) (fun _ => true) (w ++ l :: w)) (u * x (integ M l))) : Vanishes θ x M := by
  subst cen
  have P := H.1.partI
  have nil := AdicCompletionLimits.nil_of_isArtinianRing on.1.seed
  have ox := Sd.IsEisensteinNeighbourhoodPoint.of_le nil le_rfl
  have := on.1.pComplete
  have oT := AdicCompletionLimits.onT (P.atLevel hS n) (Reflection₂.on_theory P H.partI H.gives hS on)
  have bot {z} (hz : Pa.IsSeedWord (.id _) x.centre z) : OperatorCalculus.ideal x (Pa.on (.id (S.Tor (n + 1))) (fun _ => true) z) (topDeg F (n + 1)) = ⊥ := by
    rw [Sd.ideal_on_topDeg_eq_T_pull H.1 hS.polar (Sd.ad_of_word hz), Pt.pull_id]; exact (AdicCompletionLimits.T_eq (P.atLevel hS n) nil).symm.trans oT.2
  have cu := Sd.cuts_on H.1 hS.polar hz (fun _ => true) ox
  have unit {w : List (S.LevelClassGroup → S.𝔸 O (n + 1))} {r} (hw : ∀ l ∈ w, IsLetter l ∧ integ (Pa.tail (.id (S.Tor (n + 1))) le_rfl 0) l ∉ x.centre)
      (v : OperatorCalculus.Val x (Pa.on (.id _) (fun _ => true) z) (topDeg F (n + 1)) (Pa.on (.id _) (fun _ => true) w) r) : IsUnit r := by
    obtain ⟨c, k⟩ := H.1.val_eis (S := S) (by first | exact hS | exact hS.polar) (fun _ => true) hz.par le_rfl
    have k := k (x.map (residue C)) z (by rw [Pt.pull_id, Pt.centre_map]; exact nil.1) (by rw [Pt.centre_map]; exact (Sd.ad_of_word hz).ad)
      (fun i a m => by rw [Pt.pull_id]; exact (residue_eq_zero_iff _).2 (nil.1.eis_le (Ideal.mem_sup_right (Ideal.mem_iSup_of_mem i m))))
      w fun l m => (hw l m).1
    have k := (cu.val_map (residue C) v).iff.1 k
    rw [cu.ideal_map, bot hz, Ideal.map_bot, Ideal.mem_bot, sub_eq_zero] at k
    rw [← isUnit_map_iff (residue C), k]
    refine List.prod_isUnit (List.forall_mem_map.2 fun l m => ?_)
    rw [Algebra.smul_def, map_mul]
    exact ((c.isUnit.map _).map _).mul ((not_not.1 (hw l m).2 : IsUnit (x _)).map (residue C))
  obtain ⟨b, s⟩ := cu.riesz (topDeg F (n + 1))
  obtain ⟨c, vc⟩ := cu.exists_val (Pa.on (.id _) (fun _ => true) (w ++ w))
  obtain ⟨u, rfl⟩ : c ∣ u := (unit (List.forall_mem_append.2 ⟨hw, hw⟩) vc).dvd
  have mem {l} : l ∈ w ++ MovedPoints.rep z (b + 1) ++ w ↔ l ∈ w ∨ l ∈ z := by simp [MovedPoints.rep]; tauto
  have hz' : Pa.IsSeedWord (.id _) x.centre (w ++ MovedPoints.rep z (b + 1) ++ w) :=
    ⟨⟨fun l m => (mem.1 m).elim (hw l · |>.1) (hz.letter l), fun l m => (mem.1 m).elim (hw l · |>.2) (hz.unit l), fun i =>
      (hz.polar i).imp fun l k => ⟨List.map_subset _ (fun _ m => mem.2 (.inr m)) k.1, k.2⟩⟩, hz.full, hz.par, hz.prime, hz.seed⟩
  obtain ⟨θ₁, h₁⟩ := Sd.exists_katzOf H.1 hS.polar hz' fun _ => true
  obtain ⟨θ₂, h₂, A⟩ := AdicCompletionLimits.exists_katz P hS (H.1.isKatz hS hz' h₁)
  have eq : θ₂.val S (x.germ S.LevelClassGroup) = θ₁.val S (x.germ S.LevelClassGroup) := by
    have := A (x.germ S.LevelClassGroup)
    rw [Pt.germ_fst, (oT.map (P.atLevel hS n) (on.1.iwasawa S.LevelClassGroup)).2] at this
    exact sub_eq_zero.1 (this (on.1.iwasawa S.LevelClassGroup) (Pt.centre_map_le _ _))
  obtain ⟨i, hi⟩ : ∃ i : Cos S, cf i (Pa.tail (.id (S.Tor (n + 1))) le_rfl 0) ∉ x.centre := by
    by_contra! k
    obtain ⟨_, m, -⟩ := hz.polar 0
    obtain ⟨l, m, -⟩ := List.mem_map.1 m
    have := Sd.integ_eq (x := x.map (residue C)) (μ := Pa.tail (.id (S.Tor (n + 1))) le_rfl 0) (ν := 0) (eq_of_cosetCoeff_eq fun i => by
      rw [map_zero, cosetCoeff_zero, cosetCoeff_mapCoeff]; exact (residue_eq_zero_iff _).2 (k i)) (hz.letter l m)
    rw [(hz.letter l m).integ_linear.map_zero, map_zero] at this
    exact hz.unit l m ((residue_eq_zero_iff _).1 this)
  refine vanishes_congr (H.partI.atLevel hS n) H.partII.katzUnique hS deep hθ (Reflection₂.isKatz P H.partI H.gives hS h₂) on
    (vanishes_of_germ on.1 (u := u) (i := i) (eq.trans (eq_of_cosetCoeff_eq fun i => ?_)) ?_)
  · obtain ⟨f, lc, hf⟩ := exists_ind i
    have v := h _ (lc.comp (padicIntHom p _))
    rw [integral_padicIntHom_comp _ lc.continuous, hf, MovedPoints.on_append, ← List.singleton_append, MovedPoints.on_append, mul_assoc c, mul_comm c] at v
    rw [MovedPoints.on_append] at vc
    have v := val_outer (s.mono b.le_succ) v vc
    rw [← MovedPoints.on_rep, ← MovedPoints.on_append, ← MovedPoints.on_append, MovedPoints.on_one] at v
    have v' := Sd.val_eq_moments (x := x) (δ := .id _) H.1 hS.polar hz' h₁ le_rfl (by rwa [Pt.pull_id]) 1 lc.continuous
    rw [Sd.pushWord_id, show ((ContinuousMonoidHom.id (S.Tor (n + 1))).coprod (1 : S.LevelClassGroup →ₜ* _)).prod (.snd _ _) = .id _ from
      ContinuousMonoidHom.ext fun _ => by simp, Pt.pull_id, hf,
      show (fun g => padicIntHom p O (f g) • of O ((1 : S.LevelClassGroup →ₜ* S.Tor (n + 1)) g)) = padicIntHom p _ ∘ f from
        funext fun g => by simp [Algebra.smul_def, map_padicIntHom₂]] at v'
    rw [cosetCoeff_smul, cosetCoeff_mapCoeff]
    exact Sd.val_unique v' v (bot hz')
  · obtain ⟨f, lc, hf⟩ := exists_ind i
    have := unit (List.forall_mem_append.2 ⟨hw, List.forall_mem_cons.2 ⟨⟨isLetter_padicIntHom_comp lc.continuous, by rwa [integral_padicIntHom_comp _ lc.continuous, hf]⟩, hw⟩⟩)
      (h _ (lc.comp (padicIntHom p _)))
    rw [integral_padicIntHom_comp _ lc.continuous, hf, mul_assoc] at this
    exact isUnit_of_mul_isUnit_right this

end ArtinAllFields.CyclicPatchedModules.MeasureSequences
