import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.SequenceDivision
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.Weierstrass
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.InitialPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.Continuation
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.LowRank
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.CyclicPatchedModules.MeasureSequences.SequenceDivision
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃

theorem krull {R : Type} [CommRing R] [IsCNL R] (K : Ideal R) (r) (h : ∀ k : ℕ, r ∈ K ⊔ maximalIdeal R ^ k) : r ∈ K :=
  LetterLinearForms.mem_of_near fun k => by obtain ⟨a, m, b, n, rfl⟩ := Submodule.mem_sup.1 (h k); exact ⟨a, m, by simpa⟩

theorem mem_of_quot {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] {J : Ideal B} {b : B}
    (h : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : B →+* C) [IsLocalHom q], Function.Surjective q → J ≤ RingHom.ker q → q b = 0) : b ∈ J := by
  obtain rfl | ne := eq_or_ne J ⊤
  · trivial
  refine AdicCompletionLimits.mem_of_forall (maximalIdeal_le_jacobson _) fun k => sup_le_sup_left (Ideal.pow_le_pow_right k.le_succ) J ?_
  obtain ⟨C, _, _, _, q, _, su, e⟩ := AdicCompletionLimits.exists_quot (sup_le (le_maximalIdeal ne) (Ideal.pow_le_self k.succ_ne_zero))
  have := artin (le_sup_right.trans e.ge)
  have := (q.quotientKerEquivOfSurjective su).isArtinianRing
  exact e.le (h C q su (le_sup_left.trans e.ge))

section
variable {p : ℕ} [Fact p.Prime] {A G Δ R ι : Type} [CommRing A] [IsCNL A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup Δ] [TopologicalSpace Δ]
  [CommRing R] [Fintype ι] (χ : G →ₜ* Δ) (x : (ℕ → A) →+* R) (K : Ideal R) (v : (ℕ → LocallyConstant G A) → R) (M : ℕ → Iwasawa A G)

def Ind (l : LocallyConstant G A) : Prop := ∀ g, l g = 1 ∨ l g = 0

def Gives : Prop := ∃ d, IsUnit (x d) ∧ ∀ l : ℕ → LocallyConstant G A, (∀ n, Ind (l n)) → x d * v l - x (integralSequence M l) ∈ K

variable (A) in
def comb (b : ι → Δ) : (ι → A) →ₗ[A] Iwasawa A Δ := Fintype.linearCombination A fun i => of A (b i)
theorem comb_apply (b : ι → Δ) (a) : comb A b a = ∑ i, a i • of A (b i) := rfl

variable {x K v M} {N : ℕ → Iwasawa A G} {L : Ideal R} {b : ι → Δ} {f : Δ} {i : ι}

theorem Gives.mono (le : K ≤ L) : Gives x K v M → Gives x L v M := .imp fun _ h => ⟨h.1, fun l i => le (h.2 l i)⟩

include p

theorem isNullSequence_push_of_integrals (t : Tame x) {c c' : ℕ → A} (h : ∀ l : ℕ → LocallyConstant G A, (∀ n, Ind (l n)) → x c' * x (integralSequence M l) - x c * x (integralSequence N l) ∈ K) :
    IsNullSequence x K fun n => c' n • push A χ (M n) - c n • push A χ (N n) := by
  classical
  have (μ : Iwasawa A G) : ∃ I : Set A, 0 ∈ I ∧ push A χ μ ∈ up _ (.span I) ∧ ∀ a ∈ I, ∃ l : LocallyConstant G A, Ind l ∧ integ μ l = a := by
    let I := {a | ∃ l : LocallyConstant G A, Ind l ∧ integ μ l = a}
    have m : μ ∈ RingHom.ker (mapCoeff G (Ideal.Quotient.mk (.span I))) := Iwasawa.ext fun U => by
      ext g
      rw [coeff_proj_mapCoeff, map_zero]
      refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨_, ?_, (integ_stepFn μ U _).trans (rs_indicator_eq_coeff _ g)⟩)
      exact fun _ => ite_eq_or_eq _ (1 : A) 0
    rw [ker_mapCoeff _ (IsNoetherian.noetherian _), Ideal.mk_ker] at m
    exact ⟨I, ⟨stepFn ⊤ 0, fun _ => .inr rfl, by rw [integ_stepFn]; simp [LetterLinearForms.rs]⟩,
      up_ind (Q := fun μ => push A χ μ ∈ up _ (.span I)) m (fun a m g => by rw [map_smul]; exact smul_up m _) fun _ _ a b => by rw [map_add]; exact add_mem a b, fun _ => id⟩
  choose I z m e using fun n => this (c' n • M n - c n • N n)
  refine ⟨_, t.span z fun a k => ?_, by simpa only [map_sub, map_smul] using m⟩
  choose l ind e using fun n => e n _ (k n)
  simp only [← map_mul, ← map_sub] at h
  refine of_eq (h l ind) (congrArg x (funext fun n => ?_))
  have := (isLetter_lc (l n)).integ_linear
  rw [← e, this.map_sub, this.map_smul, this.map_smul]; rfl

theorem Gives.exists_units_isNullSequence_push (t : Tame x) : Gives x K v M → Gives x K v N → ∃ c c', IsUnit (x c) ∧ IsUnit (x c') ∧ IsNullSequence x K fun n => c' n • push A χ (M n) - c n • push A χ (N n) :=
  fun ⟨c, u, h⟩ ⟨c', u', k⟩ => ⟨c, c', u, u', SequenceDivision.isNullSequence_push_of_integrals χ t fun l i => of_eq (sub_mem (K.mul_mem_left (x c) (k l i)) (K.mul_mem_left (x c') (h l i))) (by ring)⟩

theorem Gives.conj {τ : A →+* A} (inv : ∀ a, τ (τ a) = a) {ρ : R →+* R} (hρ : ∀ a, ρ (x a) = x (τ ∘ a)) (le' : K ≤ L.comap ρ)
    (fix : ∀ l : ℕ → LocallyConstant G A, (∀ n g, τ (l n g) = l n g) → ρ (v l) - v l ∈ L) : Gives x K v M → Gives x L v fun n => mapCoeff G τ (M n) := by
  refine fun ⟨d, u, h⟩ => ⟨τ ∘ d, hρ d ▸ u.map ρ, fun l i => ?_⟩
  have : IsLocalHom τ := ⟨fun a u => inv a ▸ u.map τ⟩
  have e (n g) : τ (l n g) = l n g := by obtain e | e := i n g <;> simp [e]
  rw [show integralSequence (fun n => mapCoeff G τ (M n)) l = τ ∘ integralSequence M l from funext fun n =>
    (congrArg (integ _) (funext (e n)).symm).trans ((isLetter_lc (l n)).integ_map (M n) τ), ← hρ, ← hρ]
  exact of_eq (sub_mem (Ideal.mem_comap.1 (le' (h l i))) (L.mul_mem_left (ρ (x d)) (fix l e)))

theorem core [IsCNL R] (t : Tame x) {X J : Ideal R} (le : J ≤ maximalIdeal R) (pr : IsPreparedSequence (comb A b) x (X ⊔ J) fun n => push A χ (N n))
    (low : Gives x (X ⊔ J) v N) (rat : ∀ m : ℕ, ∃ M, Gives x (X ⊔ J ^ m) v M) (f i) : ∃ r,
    (∀ m : ℕ, ∃ M r', r' - r ∈ X ⊔ J ^ m ∧ Gives x (X ⊔ J ^ m) v M ∧ Rem (comb A b) x (X ⊔ J ^ m) (fun n => push A χ (M n)) (of A f) i r') ∧
    ∀ (τ : A →+* A) (ρ : R →+* R), (∀ a, τ (τ a) = a) → (∀ a, ρ (x a) = x (τ ∘ a)) → ∀ 𝔡 ≥ X ⊔ X.map ρ,
      (∀ l : ℕ → LocallyConstant G A, (∀ n g, τ (l n g) = l n g) → ρ (v l) - v l ∈ 𝔡) → (∀ r, ρ r - r ∈ maximalIdeal R) → ρ r - r ∈ 𝔡 := by
  have mono (m : ℕ) : X ⊔ J ^ (m + 1) ≤ X ⊔ J ^ m := sup_le_sup_left (Ideal.pow_le_pow_right m.le_succ) _
  have (m : ℕ) : ∃ M r, Gives x (X ⊔ J ^ m) v M ∧ Rem (comb A b) x (X ⊔ J ^ m) (fun n => push A χ (M n)) (of A f) i r ∧
      ∀ {L N r'}, X ⊔ J ^ m ≤ L → Gives x L v N → Rem (comb A b) x L (fun n => push A χ (N n)) (of A f) i r' → r' - r ∈ L := by
    obtain ⟨M, g⟩ := rat (m + 1)
    obtain ⟨c, c', u, u', e⟩ := (g.mono (sup_le_sup_left (Ideal.pow_le_self m.succ_ne_zero) _)).exists_units_isNullSequence_push χ t low
    have l : (X ⊔ J) ^ m ≤ X ⊔ J ^ m := by
      have := Ideal.le_comap_pow (K := J.map (Ideal.Quotient.mk X)) (Ideal.Quotient.mk X) m
      rwa [← Ideal.map_pow, Ideal.comap_map_quotientMk, Ideal.comap_map_quotientMk] at this
    replace pr := pr.near u u' e
    obtain ⟨r, h⟩ := (pr.pow t l).ex (of A f) i
    refine ⟨M, r, g.mono (mono m), h, fun le k s => ?_⟩
    obtain ⟨c, c', -, u, e⟩ := k.exists_units_isNullSequence_push χ t (g.mono ((mono m).trans le))
    exact (pr.pow t (l.trans le)).un (s.near u e) (h.mono le)
  choose M r g h un using this
  obtain ⟨s, lim⟩ : ∃ s, ∀ m, r m - s ∈ X ⊔ J ^ m := by
    choose y hy z hz e using fun m => Submodule.mem_sup.1 (un m le_rfl ((g _).mono (mono m)) ((h _).mono (mono m)))
    obtain ⟨s, k⟩ := (complete_of_le inferInstance (IsNoetherian.noetherian J) (le.trans Ideal.le_radical)).prec (f := fun m => ∑ j ∈ .range m, z j)
      ((AdicCompletion.isAdicCauchy_iff J R fun m => ∑ j ∈ .range m, z j).2 (by simp [SModEq.sub_mem, Finset.sum_range_succ, hz]))
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at k
    refine ⟨r 0 + s, fun m => of_eq (Submodule.add_mem_sup (X.sum_mem (t := .range m) fun j _ => hy j) (k m)) ?_⟩
    simp only [← add_sub_assoc, ← Finset.sum_add_distrib, e, Finset.sum_range_sub, sub_sub]
  refine ⟨s, fun m => ⟨_, _, lim m, g m, h m⟩, fun τ ρ inv hρ 𝔡 ge fix res => krull _ _ fun m => ?_⟩
  have l : X ⊔ J ^ m ≤ 𝔡 ⊔ maximalIdeal R ^ m := sup_le_sup (le_sup_left.trans ge) (Ideal.pow_right_mono le m)
  have l' : X ⊔ J ^ m ≤ (𝔡 ⊔ maximalIdeal R ^ m).comap ρ := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_sup, Ideal.map_pow]
    exact sup_le_sup (le_sup_right.trans ge) (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun a m => Ideal.mem_comap.2 <| (Submodule.sub_mem_iff_left _ (le m)).1 (res a)) m)
  have sm (a : A) (g : Iwasawa A Δ) : mapCoeff Δ τ (a • g) = τ a • mapCoeff Δ τ g := by simp only [Algebra.smul_def, map_mul, mapCoeff_algebraMap]
  have := un m l ((g m).conj inv hρ l' fun l h => Ideal.mem_sup_left (fix l h)) (r' := ρ (r m)) (by
    simp only [push_mapCoeff]
    exact (h m).conj inv hρ l' (mapCoeff Δ τ) sm (by simp) (by simp [comb_apply, sm]))
  exact of_eq (sub_mem (add_mem this (l (lim m))) (Ideal.mem_comap.1 (l' (lim m))))

theorem exists_ints_eq_apply_seq {Y : OperatorCalculus.Cx A} (Z : (G → A) → (Y ⟶ Y)) (lin : ∀ (c : A) (l k : G → A), IsLetter l → IsLetter k → Z (c • l + k) = c • Z l + Z k) {j : ℤ}
    (y : (OperatorCalculus.pi fun _ : ℕ => Y).X j) (φ : (OperatorCalculus.pi fun _ : ℕ => Y).X j →ₗ[ℕ → A] ℕ → A) :
    ∃ M, ∀ l : ℕ → LocallyConstant G A, integralSequence M l = φ (((OperatorCalculus.seq fun m => Z (l m)).f j).hom y) := by
  refine exists_integrals_eq _ fun c l k => ?_
  rw [← smul_eq_mul, ← φ.map_smul, ← φ.map_add]
  exact congrArg φ (funext fun m => congrArg (fun f : Y ⟶ Y => (f.f j).hom (y m)) (lin (c m) _ _ (isLetter_lc (l m)) (isLetter_lc (k m))))

theorem at_seed (t : Tame x) {c c' d : ℕ → A} {a : ℕ → ι → A} (u : IsUnit (x c')) (e : ∀ l : ℕ → LocallyConstant G A, (∀ n, Ind (l n)) → x c' * x (integralSequence M l) = x c * x (integralSequence N l))
    (s : Dvd x ⊥ (fun n => push A χ (M n)) fun n => d n • of A f - comb A b (a n)) (Λ : Iwasawa A Δ →ₗ[A] A) {y : A →+* R} (hy : ∀ a, x (fun _ => a) = y a)
    (z : ∀ n h, y (Λ (h * push A χ (N n))) = 0) (o : ∀ j ≠ i, y (Λ (of A (b j))) = 0) : x d * y (Λ (of A f)) = x (a · i) * y (Λ (of A (b i))) := by
  have : x (c' * (d * (fun _ => Λ (of A f)) - ∑ j, (a · j) * fun _ => Λ (of A (b j)))) ∈ (⊥ : Ideal R) :=
    of_eq ((s.near (isNullSequence_push_of_integrals χ t fun l i => sub_eq_zero.2 (e l i))).form Λ fun n h => (hy _).trans (z n h)) (congrArg x (by ext; simp [comb_apply]))
  simp only [Ideal.mem_bot, map_mul, map_sub, map_sum, hy, u.mul_right_eq_zero, sub_eq_zero] at this
  exact this.trans (Fintype.sum_eq_single i fun j n => by rw [o j n, mul_zero])
end

open scoped PolarWords
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O] {Pa : Patched E O} {Th : Theory E O}

theorem push_swap (v : S.primes) (i j : Fin n) (x) : (push O (S.perm v (.swap i j))).toRingHom ((push O (S.perm v (.swap i j))).toRingHom x) = x := by
  have := (Pt.univ O _).pull_pull (S.perm v (.swap i j)) (S.perm v (.swap i j))
  rw [ArtinAllFieldsProofs.ConjugatedBruhatMaps.perm_perm, Pt.pull_id] at this
  exact RingHom.congr_fun this x

theorem zs_mem_fixedOps {τ : S.Tor n →ₜ* S.Tor n} (l : ℕ → LocallyConstant S.LevelClassGroup (S.𝔸 O n)) (e : ∀ m g, (push O τ).toRingHom (l m g) = l m g) :
    zs Pa l ∈ Pa.fixedOps (.id _) (fun _ => true) τ := .inr ⟨fun m => l m, fun m => ⟨isLetter_lc _, funext (e m)⟩, rfl⟩

variable {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H} (H : IsReal Pa Th) {a : At Pa σ 𝔤 c} {s : σ.Seed} (sm : a.Smooth s)
  {w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))} (hw : Pa.IsMoveWord a.z (fun _ => true) (.id _) a.pt w)
  (hw' : Pa.IsMoveWord a.z (fun _ => true) (.id _) (s.φ.comp a.y) w) {val : _ → a.R}
  (df : OperatorCalculus.Defines a.pt (maximalIdeal a.R) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) (a.T (fun _ => true) (n + 2)) val)
include H sm hw hw' df

theorem exists_gives (m : ℕ) : ∃ M, Gives a.pt (a.X (n + 2) ⊔ a.𝔧 ^ m) (fun l => val (zs Pa l)) M := by
  obtain ⟨d, y, φ, u, h⟩ := exists_coeff H sm hw hw' df m
  obtain ⟨M, e⟩ := exists_ints_eq_apply_seq _ ((MovedPoints.basic (fun _ => true) H.imports σ.large (.id (S.Tor (n + 2)))).linear S le_rfl) y φ
  exact ⟨M, d, u, fun l _ => by rw [e]; exact h _⟩

set_option maxHeartbeats 600000 in
theorem mass {θ : S.BoundedMeasures (σ.δ.map s.φ).centre} (hθ : Th.IsKatz θ) {γ} (ax : S.IsAxis γ) {U : OpenSubgroup S.LevelClassGroup}
    (hU : CommGroup.torsion S.LevelClassGroup ≤ U.toSubgroup) (i : ℕ) (g) : ∃ r, a.Continues s (((θ.weier γ ((σ.δ.map s.φ).fin U)).coeff i).coeff g) r ∧
    ∀ (τ : S.𝔸 O (n + 2) →+* S.𝔸 O (n + 2)) (ρ : a.R →+* a.R), (∀ x, τ (τ x) = x) → (∀ x, ρ (a.pt x) = a.pt (τ ∘ x)) → ∀ 𝔡 ≥ a.X (n + 2) ⊔ (a.X (n + 2)).map ρ,
      (∀ l : ℕ → LocallyConstant S.LevelClassGroup (S.𝔸 O (n + 2)), (∀ n g, τ (l n g) = l n g) → ρ (val (zs Pa l)) - val (zs Pa l) ∈ 𝔡) →
      (∀ r, ρ r - r ∈ maximalIdeal a.R) → ρ r - r ∈ 𝔡 := by
  classical
  have := Fintype.ofFinite (S.LevelClassGroup ⧸ U.toSubgroup)
  have := isSheet_noetherian H.partI σ.large s.sheet
  obtain ⟨k, bij, W⟩ := exists_div H σ.large σ.deep ax hU hθ
  have art {C : Type} [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : s.X →+* C) [IsLocalHom q] : Th.IsPointOfSheet ((σ.δ.map s.φ).map q) ∧
      q (((θ.weier γ ((σ.δ.map s.φ).fin U)).coeff i).coeff g) = ((θ.weier γ (((σ.δ.map s.φ).map q).fin U)).coeff i).coeff g := by
    have on := s.sheet.on
    have seed := on.near.seed
    rw [← Pt.centre_map _ q] at seed
    have near : S.Near ((σ.δ.map s.φ).map q) := ⟨complete_of_nilpotent (Sd.isNilpotent_of_le_maximalIdeal (Ideal.map_le_iff_le_comap.2 seed.eis_le)), seed⟩
    have e : ((σ.δ.map s.φ).map q).fin U = ((σ.δ.map s.φ).fin U).map (MonoidAlgebra.mapRingHom _ q) := by
      rw [Pt.fin, Pt.germ_map]; exact RingHom.ext fun μ => proj_mapCoeff ..
    rw [e, EisensteinLadder.weier_map hθ.reduces (.refl S) ax (Sh.over_fin (on.near.over le_rfl) U) _ (e ▸ Sh.over_fin (near.over (Pt.centre_map_le _ q)) U)]
    exact ⟨H.partI.on_map σ.large on near, by simp⟩
  generalize ((θ.weier γ ((σ.δ.map s.φ).fin U)).coeff i).coeff g = x at art
  obtain le | lt := le_or_gt k i
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, x = t := by
      refine ⟨if i = k ∧ 1 = g then 1 else 0, sub_eq_zero.1 (AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ (J := ⊥) fun C _ _ _ q _ _ => ?_)⟩
      obtain ⟨mon, deg, -⟩ := W C _ (Pt.centre_map _ q)
      rw [map_sub, (art q).2, map_natCast]
      obtain e | l := le.eq_or_lt
      · rw [← e, ← deg, mon.coeff_natDegree]; simp [MonoidAlgebra.one_def, Finsupp.single_apply]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (deg.trans_lt l)]; simp [l.ne']
    exact ⟨t, fun m => ⟨1, by rw [← a.centre]; simp, t, by simp⟩, by simp⟩
  have mv : OperatorCalculus.IsMove (base a.y).centre a.y := by
    obtain ⟨_, g, e⟩ := a.ultra
    rw [a.base_eq, e]
    convert (OperatorCalculus.isMove_ultra (algebraMap (S.𝔸 O (n + 2)) (Localization.AtPrime σ.δ.centre))).map g using 1
    exact Ideal.ext fun x => (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime σ.δ.centre) σ.δ.centre x).symm
  have t := tame rfl mv krull
  obtain ⟨Θ, d, d', u, u', low⟩ := exists_low H sm hw hw' df
  obtain ⟨r, rat, sym⟩ := core (b := fun i : _ × Fin k => mono i.1 i.2) (N := Θ) (J := a.𝔧) (toAx U γ)
    (t.map a.f) (Ideal.map_le_iff_le_comap.2 (by have := (a.good fun _ => true).global; rw [Pt.pull_id] at this; rw [← a.base_eq]; exact this))
    (IsPreparedSequence.move mv t a.f _ (IsPreparedSequence.near (c' := 1) u (by simp) (.const (.of_bij bij))
      (isNullSequence_push_of_integrals (N := fun _ => Pa.tail (.id (S.Tor (n + 2))) le_rfl 0) _ t fun l _ => by simpa only [map_one, one_mul, map_sub, map_mul] using (low l).1)))
    ⟨d', u', fun l _ => (low l).2⟩ (exists_gives H sm hw hw' df) (mono 1 k) (g, ⟨i, lt⟩)
  refine ⟨-r, fun m => ?_, fun τ ρ a b 𝔡 c d e => of_eq (neg_mem (sym τ ρ a b 𝔡 c d e)) (by rw [map_neg]; ring)⟩
  obtain ⟨M, r', near, ⟨c, -, gv⟩, d, b, u, e, I, hI, dv⟩ := rat m
  refine ⟨a.y d, fun h => a.centre.ge h u, -a.y (b · (g, ⟨i, lt⟩)), mem_of_quot fun C _ _ _ q _ su le => ?_,
    of_eq (Ideal.mul_mem_left _ (a.f (a.y d)) near) (by simp only [RingHom.comp_apply] at e; rw [map_neg]; linear_combination e)⟩
  have : FFinite p C := by
    have := FFinite.of_completeNoetherianLocal p σ.B
    obtain ⟨R, _, _, _, g, -, -, _, -, s, -⟩ := isSheet_chart H.partI σ.large σ.stalk.flat σ.stalk.etale s.sheet
    exact .of_surjective (q.comp g) (su.comp s)
  have be : base (q.comp (s.φ.comp a.y)) = (σ.δ.map s.φ).map q := congrArg (fun x => (Pt.map x s.φ).map q) a.base_eq
  have good := a.isGoodPt_seed H s fun _ => true
  have ul := MovedPoints.isUltraMove_of_isGoodPt H.imports good
  obtain ⟨N, c', u, van, hN⟩ := exists_vanishes H σ.deep hθ ((MovedPoints.good_map ul q).2 good) (MovedPoints.isMoveWord_iff.2 ((MovedPoints.word_map ul q).2 (MovedPoints.isMoveWord_iff.1 hw')))
    (be ▸ (art q).1) (be ▸ Pt.centre_map _ q)
  obtain ⟨v, Λ, one, zero, top, kill⟩ := (W C _ (Pt.centre_map _ q)).2.2 (g, ⟨i, lt⟩)
  have := at_seed (M := M) (N := N) (c := c) (toAx U γ) ((t.map s.φ).map q) u (fun l ind => by
    obtain ⟨r, v, e⟩ := cross H sm hw hw' df m q le _ (d := a.y c) (b := a.y (integralSequence M l)) (gv l ind)
    rw [← hN l r v, mul_left_comm]; exact congrArg _ e.symm) ⟨I, fun x k => le ((At.mem_iff H sm m (a.y x)).2 (hI x k)), dv⟩ Λ (RingHom.congr_fun be)
    (fun n => kill _ (be ▸ van n)) zero
  simp only [RingHom.comp_apply] at this one top
  rw [map_sub, map_mul, map_neg, map_neg, (art q).2]
  linear_combination q (s.φ (a.y d)) * top - v.1 * this - q (s.φ (a.y (b · (g, ⟨i, lt⟩)))) * one

end ArtinAllFields.CyclicPatchedModules.MeasureSequences.SequenceDivision
