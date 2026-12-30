import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.CentredWords
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.AtOnePlace
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.LiftsOfPoints
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShearsOfJets
import Gln.AbelianVarieties.PadicPeriodBound.HadamardCones.ReadingsOfFlatSets

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc pr variableMap₂ FunOf finsetBoxSum)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.N (mx Tri)
open PeriodBoundJetGap (Fld)
open PeriodBoundJetGap.Gap (WOn)
open HadamardCones (IsometryFamily co)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V : Type} [Fintype V]
variable {c : Rc A 𝕂 k ℛ 𝒞} {σ σ' : Type} [Fintype σ] [Fintype σ'] {Γ : ℕ → Type}
open Rc HullContext TE
namespace TP
theorem finiteBoxSum_mem_of_cone {X : Type} [MetricSpace X] [Hadamard X] [HCone X] {K : Set X} (h : IsClosedUnderAddSmul K) (s : Finset σ') {y : σ' → X} (m : ∀ α, y α ∈ K) : finsetBoxSum s y ∈ K := by
  unfold finsetBoxSum
  induction s.toList with
  | nil => exact h.zero
  | cons α l ih => exact h.box (m α) ih
theorem mem_centredWords_of_dependsOn (T : c.Ats) {δ : TaylorIndex₂ k V σ → ℕ} {G : Nam V σ} {a : BoxSides c.b V} {x J} (l : ∀ y, δ y ≤ 2 * k) (g : c.Gd G) (d : Dep c J G) (i : IsG δ G a x)
    (s : ∀ᶠ j in c.UU, ∀ u, a.e j u * c.τ j ^ 4 ≤ c.Q j) : x ∈ CentredWordValues J := fun I o => by
  obtain ⟨Y⟩ := ex_sum T l g.1 g.2
  have q : SideCondition a := (s.and c.τ_pos).mono fun _ s u => (Nat.le_mul_of_pos_right _ (pow_pos s.2 _)).trans (s.1 u)
  have e : c.K.S.op (evG _ a) x = Y.P (associatedPoint _ a) := eq_of_red moD ((evG_mem q ((s.and c.τ_pos).mono fun _ s u => (Nat.le_div_iff_mul_le (pow_pos s.2 _)).2
    (le_of_eq_of_le (by ring) (s.1 u))) x).2 i.rq.1) (boundedElements_mono 1 c.sc_D' _ (Y.mem _)) (by
    filter_upwards [i.2.2, Y.red _ q.associatedPoint, most_in] with v i r p using (p.red_ev q x).trans (i.trans r.symm))
  let X j (s : a.ix.ι j) := taylorCoeffAt₂ (k := k) (G j) fun u => (s u : ℕ)
  have : ∀ᶠ j in c.UU, ∃ p : a.ix.ι j → TaylorIndex₂ k V σ → Ren × Finset Name, ∀ s α, variableMap₂ (p s α).1 (X j s α) = X j s α ∧ Disjoint (p s α).2 (I j) ∧
      ∀ t, WOn (p s α).2 (((p s α).1 • (Y.y α).y j (X j s α)).step t) := (d.and o).mono fun j o => by
    choose g' L u using fun s α => ((Y.y α).word j (X j s α)).2 _ (I j) (fun _ _ z => by simp only [X, taylorCoeffAt₂, o.1 z]) o.2
    exact ⟨fun s α => (g' s α, L s α), u⟩
  obtain ⟨p, hp⟩ := Filter.skolem.1 this
  have t := (tight_and_limit_finsetBoxSum c.K.S Finset.univ fun α => (Y.y α).tight a.ix fun j r => X j r α).1
  have n : ∀ ε > 0, ∀ᶠ j in c.UU, ∀ r, dist (finsetBoxSum Finset.univ fun α => (Y.y α).y j (X j r α)) (finsetBoxSum Finset.univ fun α => (p j r α).1 • (Y.y α).y j (X j r α)) ≤ ε := fun ε e => by
    filter_upwards [Y.adm, q.associatedPoint (ι := one c.b), hp, eventually_all.2 fun α => (Y.y α).ren (ε / (card (TaylorIndex₂ k V σ) + 1)) (by positivity)] with j a b u w r
    have a := fun α => a α _ (b ((), r))
    refine (JetTheory.lipschitz_dist_finsetBoxSum_le _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun α _ => (dist_comm _ _).trans_le (w α _ _ _ (a α) (a α).1
      ((JetTheory.Vars.prob_eq_zero_of_forall_not₄ fun ω => not_not.2 (congrFun (u r α).1 ω)).trans_le (pow_nonneg (inv_nonneg.2 (Real.log_natCast_nonneg _)) _)) (a α))).trans ?_)
    rw [nsmul_eq_mul, Finset.card_univ, mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  refine ⟨_, fun j => Finset.univ.biUnion fun y : a.ix.ι j × TaylorIndex₂ k V σ => (p j y.1 y.2).2, tight_nr t n, hp.mono fun j u =>
    ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun _ _ => (u _ _).2.1.symm, fun r => finiteBoxSum_mem_of_cone (centredWords_set_condition _) _ fun α =>
      ⟨(((Y.y α).word j _).1.image ((A.act.hom _).app Unit)).subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩), (A.mean_mv _ _).trans ((Y.y α).mean _ _),
        fun t => Kx.mono ((u _ α).2.2 t) (Finset.subset_biUnion_of_mem (fun y : a.ix.ι j × TaylorIndex₂ k V σ => (p j y.1 y.2).2) (Finset.mem_univ (r, α)))⟩⟩, ?_⟩
  exact (congrArg (c.K.S.op · x) ev_one).trans (e.trans ((Y.eq _).trans (par_nr _ (tg (κ := c.O a) t fun _ r => r.2) fun ε e => (n ε e).mono fun _ a r => a r.2)))
variable {h : HullContext c V} (T : c.Ats) (M : c.Nms V) (H : h.Hul) {d : σ → ℕ} {G : Nam V σ} {J} (o : Bool)
include T H
theorem hp_on (l : DepthCondition k d) (g : c.Gd G) (e : Dep c J G) : h.hp o d G ∈ CentredWordValues J ∧ h.hp o d G ∈ PointsOnNames J :=
  ⟨mem_centredWords_of_dependsOn T (dp_le l) g e (H.ex o d G l g).1 ((h.e_eq.and (c.sc_Q 4 (r := 0) (i := 2) (by omega) (by have := c.E_pos; omega)).lt).mono fun _ a u => by
    simpa [a.1] using a.2.le), fun r p => H.ren o d G G r l g g (AlmostEverywhereEqual.of_eq ((e.and (rename_eq_of_keeps p e)).mono fun _ a => ⟨⟨_, a.1⟩, a.2.symm⟩)).symm⟩
include M
omit T in
open U in
theorem arr (N : c.PartialDegreeName V σ) (N' : c.PartialDegreeName V σ') (g : NameMap₂ V σ σ') {d'} (l : DepthCondition k d) (l' : DepthCondition k d') (D : c.DisjointNames N.I N'.I) (L : c.Lo N.K (g.ap N'.G))
    (e : ∀ᶠ j in c.UU, ∀ p p', d' p' < d p → g j p p' = 0) :
    c.K.S.ren (N.add (g.ap N'.G)) (h.hp false d N.G ⊞₂ h.hp false d' N'.G) = h.hp false d N.G ⊞₂ h.hp false d' N'.G := by
  have f := fr_of (dep M N') (namesDisjoint_symm D)
  have a := M.gd N _ ⟨fr_ap f g, L⟩
  have b := gd0 M N
  have b' := gd0 M N'
  rw [(c.K.S.rename_iso _).box, H.ren _ _ _ _ _ l b a.1 a.2, H.ren _ _ _ _ _ l' b' b' (AlmostEverywhereEqual.of_eq (((fr_loc f).and
    (rename_eq_of_on_of_free (M.add N _ _ (fr_ap f g) (fr_ap f g)).1 f)).mono fun _ u => ⟨u.1, u.2.symm⟩)).symm]
  refine ((H.rq _ l a.1).box (H.rq _ l' b') h.sq).eq ((H.rq _ l b).box (H.rq _ l' b') h.sq) h.sq (.of_forall fun v I => To.integerPoint_box_shear I (b.hq I _) (b'.hq I _) (a.1.hq I _)
    (Sum.forall.2 ⟨dp_le l, dp_le l'⟩) (ae_all (D.mono fun j D s => JetTheory.indep_of_disjoint (fun _ _ z => by simp only [Vsn, taylorCoeffAt₂, (M.lo N').2 j z])
      (fun _ _ z => by simp only [Vsn, taylorCoeffAt₂, (M.lo N).2 j z]) D.symm))
    (fun j s α γ => ((if γ.2 ≤ α.2 then MvPolynomial.eval (associatedPoint _ h.e j s) (hd (mon α.2 - mon γ.2) (g j α.1 γ.1)) else 0 : ℤ) : ZMod _)) (ae_all (e.mono fun j e s α => ⟨fun γ n => ?_, fun _ ω => ?_⟩)))
  · have u : γ.2 ≤ α.2 := by_contra fun z => n (by simp [z])
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => Fin.le_def.1 (u x)
    have : ¬d' γ.1 < d α.1 := fun z => n (by simp [e _ _ z, hd])
    simp only [dp, Bool.false_eq_true, false_and, if_false]; omega
  · rw [Vsn, Pi.add_apply, taylorCoeff_add, Int.cast_add, Fintype.sum_prod_type]
    simp only [← Int.cast_mul, ← Int.cast_sum, Vsn, taylorCoeffAt₂, ← To.taylorCoeff_mul₃]
    simp [NameMap₂.ap, mulVec, dotProduct, hd, MvPolynomial.coeff_sum]
theorem fre (X : h.HullReadingLaws) : h.AllB fun B => B.Fre := fun Y _ _ _ act β B σ _ N ξ n d I l D f f' L z m => by
  obtain ⟨𝒯, s, r⟩ := M.tw N
  have r : ∀ s, c.RenamingOnNames N.I (tw 𝒯 s) := fun s => .of_forall fun j => (JetTheory.FreshCopies.renaming_iff.1 (r j _)).1
  let K : Set h.X := {x | x ∈ h.Eqv 𝒯 ∧ ∃ J, Sub c N.I J ∧ c.DisjointNames J I ∧ x ∈ CentredWordValues J ∧ x ∈ PointsOnNames J}
  have e := (X.cn 𝒯).1
  have S : Sub c N.I N.I := .of_forall fun _ => le_rfl
  have a : IsClosedUnderAddSmul K := ⟨⟨e.zero, _, S, D, isCone_centredWords.zero, isCone_pointsOnNames.zero⟩, fun r _ a => ⟨e.smul r a.1, a.2.imp fun _ a => ⟨a.1, a.2.1, isCone_centredWords.smul r a.2.2.1, isCone_pointsOnNames.smul r a.2.2.2⟩⟩, by
    rintro _ ⟨a, _, a₁, a₂, a₃, a₄⟩ _ ⟨b, _, -, b₂, b₃, b₄⟩
    exact ⟨e.box a b, _, a₁.trans sub_l, namesDisjoint_sup_left.2 ⟨a₂, b₂⟩, isCone_centredWords.box (centredWordValues_mono sub_l a₃) (centredWordValues_mono sub_r b₃), isCone_pointsOnNames.box (pointsOnNames_mono sub_l a₄) (pointsOnNames_mono sub_r b₄)⟩⟩
  have g := gd0 M N
  have b : ∀ o, h.hp o d N.G ∈ K := fun o => ⟨H.eqv o d _ 𝒯 l g s, _, S, D, hp_on T H o l g (dep M N)⟩
  refine fun w p => closure_minimal (t := {z | ip z w ≤ 0}) ?_ (isClosed_le (continuous_coneInner.comp (.prodMk_left w)) continuous_const)
    (HadamardCones.co_cl (HadamardCones.cone_image_of_isoOn (B.eqv 𝒯) e a fun _ => And.left) ?_ m)
  · rintro _ ⟨x, ⟨a, _, a₁, a₂, a₃, a₄⟩, rfl⟩
    exact free X B a (fun s => on_mono (r s) a₁) a₃ a₄ a₂ w p
  rintro _ ((rfl | rfl) | ⟨i, rfl⟩)
  exacts [⟨_, b _, rfl⟩, ⟨_, b _, rfl⟩, have F := fit_of_off_of_low M N ξ f' L i; have g := (M.gd N _ F).1
    ⟨_, ⟨H.eqv _ d _ 𝒯 l g fun t u => by
      rw [show shiftName t (N.G + ξ.x V n i) = shiftName t N.G + ξ.x V n i from funext₃ fun _ _ _ => (map_add _ _ _).trans (congrArg _ (MvPolynomial.aeval_C _ _))]
      exact (s t u).two (AlmostEverywhereEqual.of_eq (((fr_loc F.1).and (rename_eq_of_on_of_free (r t) F.1)).mono fun _ a => ⟨a.1, a.2.symm⟩)).symm fun _ => (· + ·), _, sub_l, namesDisjoint_sup_left.2 ⟨D, f i⟩, hp_on T H _ l g ((((dep M N).mono sub_l).and ((dep_x (V := V) ξ n i).mono sub_r)).mono
        fun _ a _ _ z => congrArg₂ (· + ·) (a.1 z) (a.2 z))⟩, rfl⟩]
end TP
open TP in
theorem hull_product : HullProductStatement := fun k A dg 𝒮 𝒮₁ => (auxiliary_statement_holds₇ k A dg 𝒮 𝒮₁).mono fun _ T _ _ _ _ _ _ _ c a a' b b' _ _ h M _ H X =>
  have T := T _ _ _ c a a' b b' h.E3
  { arr := fun N N' g _ _ _ l l' D L e z => z ▸ arr M H N N' g l l' D L e
    shift := fun N _ _ _ _ Y C => shift M H N Y C
    car := fun N _ _ _ C => car M H N C
    con := fun N _ _ => con M H N
    mean := fun N ξ _ => mean M H N ξ
    perp := fun N _ _ _ _ _ _ _ l D i s => perp (swap_copy_mem_centredWords (mem_centredWords_of_dependsOn T (dp_le l) (gd0 M N) (dep M N) i ((s.and c.τ_pos).mono fun _ s u =>
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right s.2 (by omega))).trans (s.1 u)))) D
    two := fun N N' _ _ l l' D => perp (hp_on T H _ l' (gd0 M N') (dep M N')).1 (namesDisjoint_symm D) (H.ex _ _ _ l (gd0 M N)).1.2.1 (hp_on T H _ l (gd0 M N) (dep M N)).2
    fre := fre T M H X }

end TranscendenceDegreeOne.E
