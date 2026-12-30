import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.InducedSystems
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Criterion

open NumberField Filter Complex RamanujanSelberg MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.Descent (IR auxiliary_assembly_step_holds degs allFieldsUnramifiedCharacterRules_holds was waP unr fl)
open GeneralLinearForms.LanglandsGroupStatements.Pair LanglandsGroupTheory

theorem often {p r : ℕ → Prop} (h : {ℓ | p ℓ}.Infinite) (i : ∀ ℓ, p ℓ → r ℓ) : ∃ᶠ ℓ in atTop, r ℓ := (Nat.frequently_atTop_iff_infinite.2 h).mono i

theorem s_up (cr : Crit) (te : TestFormsTheorem) : WeakBaseChange ℚ GaussianRationalField := by
  intro f ef
  obtain ⟨S₀, c, hf, -⟩ := (was ℚ).eig (fl ℚ) f ef
  have hc : IsCuspidalSystemOfRank S₀ f.n c := ⟨f, rfl, hf⟩
  have off := (degs GaussianRationalField).up _ (ev_notMem S₀)
  obtain ⟨P₀, hP⟩ := ind_card GaussianRationalField
  obtain ⟨Y, hY⟩ := (was GaussianRationalField).toI _ (cr GaussianRationalField ℚ f.n 1 (res GaussianRationalField c) one c ∅ S₀ le_rfl (off.mono fun w hw => by simpa using res_at (hc.card _ hw)) hc
    ((rk_chr (allFieldsUnramifiedCharacterRules_holds GaussianRationalField).one).big one_pos) fun m hm => often (te m (by linarith [f.pos])) fun ℓ ⟨p, e, _, H⟩ =>
      ⟨p, q_gauss p e, m * Module.finrank ℚ GaussianRationalField, P₀ ∪ S₀, fun P s S S' o o' α τ hα hτ ae => by
    obtain rfl := over_rat o'
    obtain ⟨s1, s2⟩ := Finset.union_subset_iff.1 s
    obtain ⟨Y, hY, l⟩ := H α hα
    replace hY := Has.congr hY (Uniq.ind_congr (degs GaussianRationalField) ae.symm)
    refine ⟨inductionToRat τ, big_of hY (fun p hp => ⟨?_, hP p (fun c => hp (s1 c)) m τ fun w hw => hτ.card w fun c => hp (hw ▸ (o w).1 c)⟩) fun i => by linarith [l i],
      fun p hp => ⟨by rw [ind_rat, one_tensorSystem], ?_⟩⟩
    · rw [(local_factors_product_induction GaussianRationalField S m τ hτ).2 (LocalInverseRoots.wa (unr ℚ) hY)]; exact ind_at o hτ.lr p hp
    · rw [ind_rat, tensorSystem_comm _ τ, prj (hc.card p fun c => hp (s2 c)).2, tensorSystem_comm]⟩)
  exact ⟨Y, (off.and hY).mono fun w ⟨hw, s⟩ a ha => by rwa [← FunctorialLifts₂.sat_eq ha, FunctorialLifts₂.sat_eq (hf _ hw)]⟩

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} (hE : Equipped L)
theorem represents_tensorSystem {α β : Sys ℚ} (a : LanglandsGroupTheory.Represents Θ α) (b : LanglandsGroupTheory.Represents Θ β) : LanglandsGroupTheory.Represents Θ (tn α β) :=
  (a.tensor b).congr (.of_forall fun _ => multiset_tensor_eq_ten _ _)
include hE
theorem rep_of {α τ : Sys ℚ} (h : SteinbergForms.Statement.IsIrreducibleCover α) (e : τ =ᶠ[cofinite] α) : LanglandsGroupTheory.Represents Θ τ := by
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨⟨Λ⟩, H⟩ := h L Θ Z N hE hA
  obtain ⟨d, ρ, h, -⟩ := H Λ
  exact LanglandsGroupTheory.Represents.congr ⟨Z, N, Λ, d, ρ, h.mono fun _ h => h.2⟩ e.symm
variable (aut : ∀ γ : Sys ℚ, LanglandsGroupTheory.Represents Θ γ → IsWeaklyAutomorphic γ)
include aut

theorem s_down (cr : Crit) (te : TestFormsTheorem) : WeakInduction ℚ GaussianRationalField := by
  intro f S₀ b hf
  have R := Descent.s_pre L Θ hE
  have : IsGalois ℚ GaussianRationalField := @IsCyclotomicExtension.isGalois {4} ℚ GaussianRationalField _ _ _ FormsAsCovers.Close.cyclotomic
  have hb : IsCuspidalSystemOfRank S₀ f.n b := ⟨f, rfl, hf⟩
  obtain ⟨P₀, hP⟩ := ind_card GaussianRationalField
  rw [deg_gauss] at hP
  have r : ∀ e, Chr e → LanglandsGroupTheory.Represents Θ (inductionToRat (ch e : Sys GaussianRationalField)) := fun e he => R.induce GaussianRationalField _ (R.congr GaussianRationalField _ _ (R.twist GaussianRationalField _ e (R.restrict GaussianRationalField _ R.one) he)
    (.of_forall fun v => by simp [tw, res, one, ch]))
  obtain ⟨S₁, h₁⟩ := big_zero (aut _ (r _ (allFieldsUnramifiedCharacterRules_holds GaussianRationalField).one)) ((ev_notMem P₀).mono fun p hp => (hP p hp 1 _ fun w _ => by simp [ch]).1)
  refine (was ℚ).toI _ (cr ℚ GaussianRationalField f.n 2 (inductionToRat b) _ b S₁ S₀ one_le_two (((ev_notMem P₀).and ((degs GaussianRationalField).down _ (ev_notMem S₀))).mono fun p h =>
    hP p h.1 _ b fun w hw => hb.card w (h.2 w hw)) hb h₁ fun m hm => often (te m (by linarith [f.pos])) fun ℓ ⟨p, _, H, _⟩ =>
      ⟨p, q_rat p, m, ∅, fun P _ S S' o o' α τ hα hτ ae => ?_⟩)
  obtain rfl := over_rat o
  obtain ⟨ir, ip⟩ := H α hα
  have w := isWeaklyAutomorphic_baseChange (degs GaussianRationalField) (was GaussianRationalField) (fl GaussianRationalField) (s_up cr te) hτ.cuspCondition₂.wa
  have ae' : res GaussianRationalField τ =ᶠ[cofinite] res GaussianRationalField (sysOf α) := ((degs GaussianRationalField).up _ ae).mono fun w hw => by rw [res, res, hw]
  obtain ⟨T, hT⟩ := exists_cuspidal_of_norm_one (w.congr ae') ip
  obtain ⟨⟨g, hg⟩, h1⟩ := hT
  obtain ⟨T, hg, hT⟩ := exists_par_cus_of_eventually_sat (f := g) (c := res GaussianRationalField τ) (((ev_notMem T).and ae').mono fun v h => h.2 ▸ ⟨hg v h.1, h1 v h.1⟩)
  have off := fun w (hw : w ∉ S') => res_at (K := GaussianRationalField) (hτ.card _ fun c => hw ((o' w).2 c))
  obtain ⟨v, -, v1, v2⟩ := ((degs GaussianRationalField).inf.and_eventually ((ev_notMem T).and (ev_notMem S'))).exists
  have gm : g.n = m := (hg v v1).1.symm.trans (off v v2).1
  refine ⟨res GaussianRationalField τ, big_of (Has.congr (has_one ((ev_notMem T).mono fun v h => ⟨_, hg v h⟩)) ((ev_notMem T).mono fun v h => FunctorialLifts₂.sat_eq (hg v h)))
    (fun w hw => ⟨lr_res hτ hT (fun e he => ⟨aut _ (r e he), aut _ (represents_tensorSystem (r e he) (rep_of hE ir ae))⟩) fun c => hw ((o' w).2 c), off w hw⟩)
    fun _ => by simp only [gm]; linarith, fun p hp => ?_⟩
  rw [ind_rat, ind_rat, ← prj (hτ.card p hp).2, ← prj (hτ.card p hp).2]
  exact ⟨congrArg (inductionToRat · p) (one_tensorSystem _).symm, rfl⟩

theorem s_prod (cr : Crit) (te : TestFormsTheorem) (rk : St_rank) : WPr ℚ := by
  have R := Descent.s_pre L Θ hE
  have claim : ∀ S₀ S₁ (π π' : Sys ℚ), IsUnimodularCuspidalOff S₀ π → IsUnimodularCuspidalOff S₁ π' → (∀ γ, LanglandsGroupTheory.Represents Θ γ → IsWeaklyAutomorphic (tn π' γ)) → IsWeaklyAutomorphic (tn π π') := fun S₀ S₁ π π' h h' mul => by
    obtain ⟨n, h⟩ := rk_of h
    obtain ⟨e, h'⟩ := rk_of h'
    have two {S T n e} {a b : Sys ℚ} (h : IsCuspidalSystemOfRank S n a) (h' : IsCuspidalSystemOfRank T e b) (v) (x : v ∉ S) (y : v ∉ T) : (tn a b v).card = n * e ∧ ∀ z ∈ tn a b v, ‖z‖ = 1 :=
      ⟨by rw [tn, card_tensorMultiset, (h.card v x).1, (h'.card v y).1], norm_eq_one_of_mem_ten (h.card v x).2 (h'.card v y).2⟩
    refine cr ℚ ℚ n e _ π' π S₁ S₀ h'.pos (((ev_notMem S₀).and (ev_notMem S₁)).mono fun v x => two h h' v x.1 x.2) h (h'.big h'.pos) fun m hm =>
      often (te m (by nlinarith [h.pos, h'.pos])) fun ℓ ⟨p, _, H, _⟩ => ⟨p, q_rat p, e * m, S₁, fun P s S S' o o' α τ hα hτ ae => ?_⟩
    obtain rfl := over_rat o
    obtain rfl := over_rat o'
    have rτ : LanglandsGroupTheory.Represents Θ τ := rep_of hE (H α hα).1 ae
    obtain ⟨W, hW⟩ := LocalInverseRoots.has (mul τ rτ)
    refine ⟨tn π' τ, big_of hW (fun v hv => ⟨?_, two h' hτ v (fun c => hv (s c)) hv⟩) fun i => ?_, fun p _ => ⟨rfl, ?_⟩⟩
    · rw [(local_factors_product_induction ℚ _ m τ hτ).1 _ h'.cuspCondition₂.wa (mul τ rτ) v hv, h'.lr v fun c => hv (s c)]; rfl
    · have ei := LocalInverseRoots.eigen hW i
      have ip : ∀ γ c, HasMeanInnerProduct (fun v => tr (FunctorialLifts₂.sat (W.f i)) v * conj (tr π' v)) (tr γ) c ↔ HasMeanInnerProduct (tr (FunctorialLifts₂.sat (W.f i))) (tr (tn π' γ)) c := fun γ c => by
        simp only [HasMeanInnerProduct, trace_tensorSystem, map_mul, mul_assoc]
      have := rk ℚ _ (R.level ℚ).some τ _ m ((W.f i).n * e) (fun α β a b => (waP ℚ _ _ (aut α a) (aut β b)).1) rτ ((was ℚ).cuspCondition₂ _ τ hτ.cuspCondition₂).2
        (((ev_notMem _).and ((ev_notMem S₁).and ei)).mono fun v ⟨a, b, c⟩ => ⟨(hτ.card v a).1, by
          have s := FunctorialLifts₂.HasSatakeParameterAt.sat c
          rw [norm_mul, RCLike.norm_conj, ← s.1, ← (h'.card v b).1]
          exact mul_le_mul (norm_sum_le_card_of_norm_eq_one₂ _ (unr ℚ _ v _ s)) (norm_sum_le_card_of_norm_eq_one₂ _ (h'.card v b).2) (norm_nonneg _) (Nat.cast_nonneg _)⟩)
        (fun γ a => (waP ℚ _ _ (LocalInverseRoots.wa (unr ℚ) (has_one ei)) (mul γ a)).1.imp fun _ => (ip γ _).2) fun z => by
          obtain ⟨b, c⟩ := FunctorialLifts₂.count (auxiliary_assembly_step_holds ℚ) (unr ℚ) ei (Finset.univ.val.map W.f) (by simpa using LocalInverseRoots.eigen hW)
          have := unique ((ip τ 0).1 z) (congr (auxiliary_assembly_step_holds ℚ) (FunctorialLifts₂.pair (auxiliary_assembly_step_holds ℚ) (unr ℚ) ei ei).1 b .rfl
            (hW.2.mono fun v hv => congrArg Multiset.sum (FunctorialLifts₂.members hW.1 hv).2) c)
          exact ((Multiset.countP_pos (p := FunctorialLifts₂.Sim (W.f i))).2 ⟨_, Multiset.mem_map_of_mem _ (Finset.mem_univ i), .rfl⟩).ne (by exact_mod_cast this)
      have : m ≤ (W.f i).n * e := by exact_mod_cast this
      exact lt_of_mul_lt_mul_right (a := e) (by omega) e.zero_le
    · rw [ind_rat, ind_rat]; exact (tensor_assoc₃ ..).symm
  intro f g ef eg
  obtain ⟨S, c, hf, hc⟩ := (was ℚ).eig (fl ℚ) f ef
  obtain ⟨T, d, hg, hd⟩ := (was ℚ).eig (fl ℚ) g eg
  obtain ⟨W, hW⟩ := (was ℚ).toI _ (claim S T c d hc hd fun γ a => tensorSystem_comm γ d ▸ wa_tn_of_members (aut γ a) fun U x hx ⟨δ, w, e⟩ => tensorSystem_comm d x ▸
    claim T U d x hd hx fun β b => aut _ (represents_tensorSystem (((Descent.s_part _ R).1 ℚ aut U x hx).2 γ δ a w e) b))
  exact ⟨W, ((ev_notMem S).and ((ev_notMem T).and hW)).mono fun v ⟨a, b, s⟩ => ⟨_, _, hf v a, hg v b, s⟩⟩

omit hE aut in
theorem s_moves (gr : St_growth) (aut : AutomorphyOverRat) (te : TestFormsTheorem) (rk : St_rank) : St_moves := by
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  exact ⟨s_up (crit gr) te, s_down hE (aut L Θ hE) (crit gr) te, s_prod hE (aut L Θ hE) (crit gr) te rk⟩

end GeneralLinearForms.NoTransfers
