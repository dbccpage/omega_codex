import Gln.ArtinConjecture.GaloisFields.LFunctions.WickPairings.Integrands
import Gln.ArtinConjecture.GaloisFields.LFunctions.WickExpansion.MeanDerivative
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Legs
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.IdlePieceBound

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}
variable {M Y K₁ K₂ Kk : ℝ} {nB : ℕ} {a₀ : B.P → ℂ} {U : Set (B.P → ℂ)}
variable {S : Type} [TopologicalSpace S]

lemma IsContinuousGroupFamily.pg (h : W.Ax c) (hi : 0 < W.ι i) {re : ℝ} {p : S → Grp B} (hp : IsContinuousGroupFamily W c i re p) (h0 : 0 ≤ re) (h4 : re ≤ 4 * W.ι i) (y : S) :
    IsContourGroup W c i (p y) ∧ (p y).1.re = re := by
  obtain ⟨α, m, π, t, -, hre, hπ, hr, -, e⟩ := hp
  rw [e]
  refine ⟨⟨?_, ?_, by simp [hre, h0], by simp [hre, h4]⟩, hre y⟩
  · simp only [configOnLine, List.length_ofFn]
    calc m = ∑ _a : Fin m, 1 := by simp
      _ ≤ ∑ a, B.rank (π a) := Finset.sum_le_sum fun a _ => (h.a4.rank (π a)).1
      _ ≤ c.R := hr
  · intro ξ hξ
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hξ
    exact ⟨hπ a, by simp⟩

def IsContinuousGroupFamilyInStrip (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (p : S → Grp B) : Prop := ∃ re : ℝ, 0 ≤ re ∧ re ≤ 4 * W.ι i ∧ IsContinuousGroupFamily W c i re p

lemma IsContinuousGroupFamilyInStrip.pg (h : W.Ax c) (hi : 0 < W.ι i) {p : S → Grp B} (hp : IsContinuousGroupFamilyInStrip W c i p) (y : S) : IsContourGroup W c i (p y) := by
  obtain ⟨re, h0, h4, hg⟩ := hp
  exact (hg.pg h hi h0 h4 y).1

lemma continuous_pairFactor_prod (h : W.Ax c) (he : Env W c i) {p q : S → Grp B} (hp : IsContinuousGroupFamilyInStrip W c i p) (hq : IsContinuousGroupFamily W c i (4 * W.ι i) q) :
    Continuous fun y => ((p y).2.map fun ξ => ((q y).2.map fun ξ₁ => W.pf ((p y).1 + (q y).1) ξ ξ₁).prod).prod := by
  obtain ⟨re, h0, -, α, m, π, t, hα, hre, hπ, -, ht, e⟩ := hp
  obtain ⟨α', m', π', t', hα', hre', hπ', -, ht', e'⟩ := hq
  simp only [e, e', configOnLine, List.map_ofFn, List.prod_ofFn, Function.comp_def]
  refine continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => ?_
  exact pairFactor_cts h he (hπ a) (hπ' b) (hα.add hα')
    (continuous_const.add ((Complex.continuous_ofReal.comp ((continuous_apply a).comp (continuous_subtype_val.comp ht))).mul continuous_const))
    (continuous_const.add ((Complex.continuous_ofReal.comp ((continuous_apply b).comp (continuous_subtype_val.comp ht'))).mul continuous_const))
    (fun y => by simp [hre y, hre' y, h0]) (fun y => by simp) fun y => by simp

lemma continuous_cross₂ (h : W.Ax c) (he : Env W c i) : ∀ ps : List (S → Grp B), (∀ p ∈ ps, IsContinuousGroupFamilyInStrip W c i p) →
    (∀ p ∈ ps.tail, IsContinuousGroupFamily W c i (4 * W.ι i) p) → Continuous fun y => cross W (ps.map fun p => p y) := by
  intro ps
  induction ps with
  | nil => intros; simp [cross, continuous_const]
  | cons p ps ih =>
    intro hp ht
    simp only [List.map_cons, cross, List.map_map, Function.comp_def]
    refine (continuous_list_prod _ fun q hq => continuous_pairFactor_prod h he (hp p (by simp)) (ht q hq)).mul
      (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) fun q hq => ht q (List.mem_of_mem_tail hq))

lemma sum_app (L : List (B.P → ℂ)) (x : B.P) : L.sum x = (L.map fun f => f x).sum := by
  induction L with
  | nil => rfl
  | cons f L ih => simp [ih]

lemma continuous_sh_J (h : W.Ax c) {p : S → Grp B} (hp : IsContinuousGroupFamilyInStrip W c i p) {β : S → ℂ} (hβ : Continuous β) (x : B.P) :
    Continuous fun y => sh (W.J (p y).2) (β y) x := by
  obtain ⟨re, -, -, α, m, π, t, hα, hre, hπ, -, ht, e⟩ := hp
  have e' : (fun y => sh (W.J (p y).2) (β y) x) = fun y => ∑ a, sh (W.chg (π a, (W.ι i : ℂ) + (t y).1 a * I)) (β y) x := by
    funext y
    simp [e, TowerWithFamilies.J, configOnLine, List.map_ofFn, List.sum_ofFn, sh, Finset.sum_apply, Finset.sum_mul, Function.comp_def]
  rw [e']
  refine continuous_finsetSum _ fun a _ => ?_
  have hs : Continuous fun y => (W.ι i : ℂ) + (t y).1 a * I :=
    continuous_const.add ((Complex.continuous_ofReal.comp ((continuous_apply a).comp (continuous_subtype_val.comp ht))).mul continuous_const)
  simp only [chg_sh h.pl, Pi.add_apply, Pi.neg_apply]
  exact (continuous_sh₂ h.pl _ (hs.neg.add hβ) x).add (continuous_sh₂ h.pl _ (hs.add hβ) x).neg

lemma continuous_totalGroupData (h : W.Ax c) (ps : List (S → Grp B)) (hp : ∀ p ∈ ps, IsContinuousGroupFamilyInStrip W c i p) (x : B.P) :
    Continuous fun y => TotalGroupData W (ps.map fun p => p y) x := by
  simp only [TotalGroupData, sum_app, List.map_map, Function.comp_def]
  refine continuous_list_sum _ fun p hq => ?_
  have hα : Continuous fun y => (p y).1 := by
    obtain ⟨re, -, -, α, m, π, t, hα, -, -, -, -, e⟩ := hp p hq
    simpa [e] using hα
  exact continuous_sh_J h (hp p hq) hα x

lemma mean_zero (hv : UnshiftedWickData W c i M Y K₁ K₂ Kk nB a₀ U) (Θ : B.P → ℂ) {Mb : ℝ} (hΘ : ∀ p, ‖Θ p‖ ≤ Mb * (nm p : ℝ) ^ (-c.ϑ / 2)) :
    W.placewiseMean i 0 Θ = 0 := by
  have := ((hv.api.2.2.2.2.1 B c W hv.ax.pl hv.ax.a3).2 i 1 le_rfl 0 (Submodule.zero_mem _)).2.2.1 0 (Submodule.zero_mem _) 1 Mb Θ hΘ
  simpa using this

lemma mean_sum (hv : UnshiftedWickData W c i M Y K₁ K₂ Kk nB a₀ U) {Mb : ℝ} {Θ : B.P → ℂ} (hΘ : ∀ p, ‖Θ p‖ ≤ Mb * (nm p : ℝ) ^ (-c.ϑ / 2))
    {l : ℝ} (hl : 1 ≤ l) {ι' : Type} (s : Finset ι') (a : ι' → ℂ) (f : ι' → W.K → ℂ) (hf : ∀ q ∈ s, f q ∈ W.LenK i l) :
    W.placewiseMean i (∑ q ∈ s, a q • f q) Θ = ∑ q ∈ s, a q * W.placewiseMean i (f q) Θ := by
  induction s using Finset.induction_on with
  | empty => simpa using mean_zero hv Θ hΘ
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih fun q hq => hf q (Finset.mem_insert_of_mem hq)]
    exact ((hv.api.2.2.2.2.1 B c W hv.ax.pl hv.ax.a3).2 i l hl (f x) (hf x (Finset.mem_insert_self _ _))).2.2.1 _
      (Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _ (hf q (Finset.mem_insert_of_mem hq))) (a x) Mb Θ hΘ

lemma continuous_meanK_mul_prod (hv : UnshiftedWickData W c i M Y K₁ K₂ Kk nB a₀ U) {Θ : S → B.P → ℂ} {u : S → ℂ} (hu : Continuous u) {Mb : ℝ}
    (hΘ : ∀ y p, ‖Θ y p‖ ≤ Mb * (nm p : ℝ) ^ (-c.ϑ / 2)) (hc : ∀ p, Continuous fun y => Θ y p) :
    ∀ lo : List (B.P → ℂ), (∀ a ∈ lo, a ∈ U) → ∀ (l : ℝ) (F : W.K → ℂ), 1 ≤ l → F ∈ W.LenK i l →
      Continuous fun y => W.placewiseMean i (fun g => F g * ((lo.map (sh · (u y))).map fun a => ∑' p, a p * W.x i p g).prod) (Θ y) := by
  intro lo
  induction lo with
  | nil =>
    intro _ l F hl hF
    have := ((hv.api.2.2.2.2.1 B c W hv.ax.pl hv.ax.a3).2 i l hl F hF).2.2.2.1 S Set.univ Θ Mb
      (fun p => (hc p).continuousOn) fun y _ p => hΘ y p
    simpa using continuousOn_univ.1 this
  | cons a lo ih =>
    intro hU l F hl hF
    have hU' : ∀ b ∈ lo, b ∈ U := fun b hb => hU b (List.mem_cons_of_mem _ hb)
    obtain ⟨hs, -⟩ := hv.leg a (hU a (by simp))
    obtain ⟨hfin, hoff⟩ := And.intro hs.fin hs.off
    have hPo := ((hv.api.2.2.1 B c W hv.ax.pl hv.ax.a3).2 i)
    have hmul : ∀ {l l' : ℝ} {f f' : W.K → ℂ}, f ∈ W.LenK i l → f' ∈ W.LenK i l' → f * f' ∈ W.LenK i (l * l') :=
      fun {l l' f f'} hf hf' => (hPo.2.2.2.1 l f hf).2.2.2.2 l' f' hf'
    have n1 : ∀ p : B.P, (1 : ℝ) ≤ nm p := one_le_placeNorm_cast hv.ax.pl
    have hterm : ∀ p ∈ hfin.toFinset, Continuous fun y => W.placewiseMean i
        (fun g => (F g * W.x i p g) * ((lo.map (sh · (u y))).map fun b => ∑' p, b p * W.x i p g).prod) (Θ y) := fun p hp =>
      ih hU' (l * nm p) (fun g => F g * W.x i p g) (by nlinarith [n1 p])
        (hmul hF (ArtinGaloisProofs.A6Wick.x_mem W i p (hoff p (by simpa using hp))))
    have e : ∀ y, W.placewiseMean i (fun g => F g * (((a :: lo).map (sh · (u y))).map fun b => ∑' p, b p * W.x i p g).prod) (Θ y) =
        ∑ p ∈ hfin.toFinset, sh a (u y) p * W.placewiseMean i
          (fun g => (F g * W.x i p g) * ((lo.map (sh · (u y))).map fun b => ∑' p, b p * W.x i p g).prod) (Θ y) := by
      intro y
      obtain ⟨n, hn, hp⟩ := ArtinGaloisProofs.A6Wick.prod_mem W i hv.api.1 hv.ax.pl (lo.map (sh · (u y))) fun b hb => by
        obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
        have := (hv.leg b' (hU' b' hb')).1
        exact ⟨this.fin_sh _, fun p hp => this.off p (left_ne_zero_of_mul hp)⟩
      have hN : ∀ p ∈ hfin.toFinset, (nm p : ℝ) ≤ 1 + ∑ q ∈ hfin.toFinset, (nm q : ℝ) := fun p hp =>
        (Finset.single_le_sum (f := fun q : B.P => (nm q : ℝ)) (fun q _ => by positivity) hp).trans (by linarith)
      have hS : (1 : ℝ) ≤ 1 + ∑ q ∈ hfin.toFinset, (nm q : ℝ) := le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => by positivity)
      refine (congrArg (fun f => W.placewiseMean i f (Θ y)) ?_).trans
        (mean_sum hv (hΘ y) (l := l * (1 + ∑ q ∈ hfin.toFinset, (nm q : ℝ)) * n)
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hl hS) hn) hfin.toFinset (fun p => sh a (u y) p)
          (fun p g => (F g * W.x i p g) * ((lo.map (sh · (u y))).map fun b => ∑' p, b p * W.x i p g).prod)
          fun p hp' => hPo.1
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hN p hp') (by linarith)) (by linarith))
            (hmul (hmul hF (ArtinGaloisProofs.A6Wick.x_mem W i p (hoff p (by simpa using hp')))) hp))
      funext g
      simp only [List.map_cons, List.prod_cons, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [tsum_eq_sum (s := hfin.toFinset) fun p hp' => by simp [sh, show a p = 0 by simpa using hp'], Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [e]
    exact continuous_finsetSum _ fun p hp => (continuous_sh₂ hv.ax.pl a hu p).mul (hterm p hp)

lemma continuous_Wk₂ {V : Type} {P : S → V → V → ℂ} :
    ∀ (n : ℕ) (l : List V), (∀ a ∈ l, ∀ b ∈ l, Continuous fun y => P y a b) → ∀ (G : S → List V → ℂ),
      (∀ r, r ⊆ l → Continuous fun y => G y r) → Continuous fun y => WickPairingSum (P y) n l (G y) := by
  intro n
  induction n with
  | zero =>
    intro l hP G hG
    rcases l with _ | ⟨a, l⟩
    · simpa [WickPairingSum] using hG [] (by simp)
    · simp [WickPairingSum, continuous_const]
  | succ n ih =>
    intro l hP G hG
    rcases l with _ | ⟨a, l⟩
    · simpa [WickPairingSum] using hG [] (by simp)
    · simp only [WickPairingSum]
      refine (ih l (fun x hx z hz => hP x (List.mem_cons_of_mem _ hx) z (List.mem_cons_of_mem _ hz)) (fun y r => G y (a :: r)) fun r hr => hG _ (List.cons_subset_cons _ hr)).add
        (continuous_list_sum _ fun q hq => (hP a (by simp) q.1 (List.mem_cons_of_mem _ (picks_mem l q hq).1)).mul ?_)
      exact ih q.2 (fun x hx z hz => hP x (List.mem_cons_of_mem _ ((picks_mem l q hq).2.1 hx)) z
        (List.mem_cons_of_mem _ ((picks_mem l q hq).2.1 hz))) G fun r hr =>
        hG r (List.Subset.trans (List.Subset.trans hr (picks_mem l q hq).2.1) (List.subset_cons_self _ _))

lemma continuous_bounded_wickPairingRemainder (hv : UnshiftedWickData W c i M Y K₁ K₂ Kk nB a₀ U) {X : Type} [TopologicalSpace X] {u : X → ℂ} (hu : Continuous u)
    (hur : ∀ x, (u x).re = 3 * W.ι i) {la lo : List (B.P → ℂ)} (hla : ∀ a ∈ la, a ∈ U) (hll : la.length ≤ 2 * c.A)
    (hlo : ∀ a ∈ lo, a ∈ U) (hlol : lo.length ≤ nB) {k : ℕ} (hk : k ≤ 2 * c.A) :
    BoundedOnMainAndAuxiliaryGroups W c i k (fun x gs => ShiftedIntegrand W i a₀ la lo (u x) gs) (b0 W c i * K₁ * L0 W c i ^ nB) ∧
    BoundedOnMainAndAuxiliaryGroups W c i k (fun x gs => WickPairingRemainder W i nB a₀ la lo (u x) gs) (b0 W c i * (Kk * L0 W c i ^ nB * Y ^ (-c.ϑ / 2))) := by
  have hi := hv.he.hi
  have main : ∀ (S : Type) [TopologicalSpace S] (x : S → X), Continuous x → ∀ (p₀ : S → Grp B) (ps : List (S → Grp B)),
      IsContinuousGroupFamily W c i 0 p₀ → ps.length = k → (∀ p ∈ ps, IsContinuousGroupFamily W c i (4 * W.ι i) p) →
      (Continuous (fun y => ShiftedIntegrand W i a₀ la lo (u (x y)) (p₀ y :: ps.map fun p => p y)) ∧
        Continuous (fun y => WickPairingRemainder W i nB a₀ la lo (u (x y)) (p₀ y :: ps.map fun p => p y))) ∧ ∀ y,
      ‖ShiftedIntegrand W i a₀ la lo (u (x y)) (p₀ y :: ps.map fun p => p y)‖ ≤ b0 W c i * K₁ * L0 W c i ^ nB ∧
      ‖WickPairingRemainder W i nB a₀ la lo (u (x y)) (p₀ y :: ps.map fun p => p y)‖ ≤ b0 W c i * (Kk * L0 W c i ^ nB * Y ^ (-c.ϑ / 2)) := by
    intro S _ x hx p₀ ps h0 hl hps
    have hca : ∀ p ∈ p₀ :: ps, IsContinuousGroupFamilyInStrip W c i p := fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨0, le_rfl, by linarith, h0⟩
      · exact ⟨_, by linarith, le_rfl, hps p hp⟩
    have hpg : ∀ y, ∀ g ∈ p₀ y :: ps.map fun p => p y, IsContourGroup W c i g := fun y g hg => by
      rw [← List.map_cons (f := fun p : S → Grp B => p y), List.mem_map] at hg
      obtain ⟨p, hp, rfl⟩ := hg
      exact (hca p hp).pg hv.ax hi y
    have hn : ∀ y, ((ps.map fun p => p y).length ≤ 2 * c.A) := fun y => by simp [hl, hk]
    refine ⟨?_, fun y => bounds hv (hur _) hla hll hlo hlol (hpg y) (fun g hg => ?_) (hn y)⟩
    · have cu : Continuous fun y => u (x y) := hu.comp hx
      have cJ : ∀ q, Continuous fun y => TotalGroupData W (p₀ y :: ps.map fun p => p y) q := fun q => continuous_totalGroupData hv.ax (p₀ :: ps) hca q
      have cpr : ∀ (a : B.P → ℂ), (Function.support a).Finite → ∀ {b : S → B.P → ℂ}, (∀ q, Continuous fun y => b y q) →
          Continuous fun y => pr (sh a (u (x y))) (b y) := fun a ha b hb => continuous_pr₂ ha
        (fun y p hp => by simp [sh, show a p = 0 by simpa using hp]) (fun p => continuous_sh₂ hv.ax.pl a cu p) hb
      have cθ : ∀ q, Continuous fun y => th W a₀ (u (x y)) (p₀ y :: ps.map fun p => p y) q := fun q =>
        (continuous_sh₂ hv.ax.pl a₀ cu q).add (cJ q)
      have hθ : ∀ y q, ‖th W a₀ (u (x y)) (p₀ y :: ps.map fun p => p y) q‖ ≤
          (|M| + (ps.length + 1 : ℕ) * (c.R * (2 * |K₂|))) * (nm q : ℝ) ^ (-c.ϑ / 2) := fun y q => by
        refine (theta_ball hv.ax hv.he hv.hK hv.src.1 (by rw [hur]; linarith) (hpg y) q).trans_eq ?_
        simp
      have cC : Continuous fun y => CrossDirichletFactor W a₀ la (u (x y)) (p₀ y :: ps.map fun p => p y) := by
        have c1 := continuous_cross₂ hv.ax hv.he (p₀ :: ps) hca fun p hp => hps p hp
        simp only [List.map_cons] at c1
        refine (c1.mul (Complex.continuous_exp.comp (cpr a₀ hv.src.1.fin cJ))).mul ?_
        simp only [List.tail_cons, List.zip_map_right, List.map_map, Function.comp_def]
        refine continuous_list_prod _ fun z hz => ?_
        obtain ⟨h1, h2⟩ := List.of_mem_zip (a := z.1) (b := z.2) hz
        refine cpr _ (hv.leg _ (hla _ h1)).1.fin fun q => ?_
        have := continuous_sh_J hv.ax (hca z.2 (List.mem_cons_of_mem _ h2)) (β := fun _ => 0) continuous_const q
        simpa [sh0 hv.ax.pl] using this
      have cI : ∀ r : List (B.P → ℂ), (∀ a ∈ r, a ∈ U) →
          Continuous fun y => ShiftedIntegrand W i a₀ la r (u (x y)) (p₀ y :: ps.map fun p => p y) := fun r hr => by
        have m1 := continuous_meanK_mul_prod hv cu hθ cθ [] (by simp) 1 1 le_rfl (ArtinGaloisProofs.A6Wick.one_mem W i)
        refine (cC.mul ?_).mul (continuous_list_prod _ fun a ha => cpr a (hv.leg a (hr a ha)).1.fin cJ)
        simpa [Pi.one_def] using m1
      refine ⟨cI lo hlo, ?_⟩
      have m2 := continuous_meanK_mul_prod hv cu hθ cθ lo hlo 1 1 le_rfl (ArtinGaloisProofs.A6Wick.one_mem W i)
      simp only [Pi.one_apply, one_mul] at m2
      refine (cC.mul m2).sub (continuous_Wk₂ (P := fun y => ShiftedPairing₂ (u (x y))) nB lo ?_ _ fun r hr => cI r fun a ha => hlo a (hr ha))
      · exact fun a ha b _ => cpr a (hv.leg a (hlo a ha)).1.fin fun q => continuous_sh₂ hv.ax.pl b cu q
    · rw [List.mem_map] at hg
      obtain ⟨p, hp, rfl⟩ := hg
      exact ((hps p hp).pg hv.ax hi (by linarith) le_rfl y).2
  refine ⟨fun S _ x hx p₀ ps h0 _ hl hps => ?_, fun S _ x hx p₀ ps h0 _ hl hps => ?_⟩
  · exact ⟨(main S x hx p₀ ps h0 hl hps).1.1, fun y => ((main S x hx p₀ ps h0 hl hps).2 y).1⟩
  · exact ⟨(main S x hx p₀ ps h0 hl hps).1.2, fun y => ((main S x hx p₀ ps h0 hl hps).2 y).2⟩

end ArtinGaloisProofs.A6Legs
