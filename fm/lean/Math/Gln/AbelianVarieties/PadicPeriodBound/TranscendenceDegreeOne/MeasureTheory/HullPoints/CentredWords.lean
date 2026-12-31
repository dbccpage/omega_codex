import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.SmallPolynomials
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.ActionOnModularPoints
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.GridValues
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Main
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.AlmostDirectSums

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
def CentredWordsOn (J : Finset Name) : Set A.M.F := {y | (Set.range y.step).Finite ∧ y.mean = 0 ∧ ∀ t, WOn J (y.step t)}
theorem zero_mem_centredWordsOn (J) : (0 : A.M.F) ∈ CentredWordsOn J := ⟨(Set.toFinite {⊤, ⊥}).subset (by rintro _ ⟨b, rfl⟩; erw [Fil.zero_step]; split_ifs <;> simp),
  (congrArg _ (HCone.zero_smul 0).symm).trans ((Fil.mean_smul 0 0).trans (zero_mul _)), fun b => by
    erw [Fil.zero_step]; split_ifs; exacts [PP.Word.top _, PP.Word.bot _]⟩
theorem centredWords_set_condition (J) : IsClosedUnderAddSmul (CentredWordsOn (A := A) J) := ⟨zero_mem_centredWordsOn J, fun r y h => by
  by_cases n : r = 0
  · rw [n, HCone.zero_smul]; exact zero_mem_centredWordsOn J
  · exact ⟨h.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨_, (Fil.smul_step n _ _).symm⟩), (Fil.mean_smul _ _).trans (by rw [h.2.1, mul_zero]),
      fun t => (Fil.smul_step n y t).symm ▸ h.2.2 _⟩, fun y h y' h' => by
  refine ⟨Fil.finite_box h.1 h'.1, (Fil.mean_box _ _).trans (by rw [h.2.1, h'.2.1, add_zero]),
    Fil.box_step_mem_of_finite (𝒟 := {S | WOn J S}) (fun s f => ?_) (fun s f => ?_) h.1 h'.1 h.2.2 h'.2.2⟩
  · induction s, f using Set.Finite.induction_on with
    | empty => rw [sSup_empty]; exact fun _ => PP.Word.bot _
    | insert _ _ ih => rw [sSup_insert, Set.insert_subset_iff]; exact fun k => PP.Word.sup k.1 (ih k.2)
  · induction s, f using Set.Finite.induction_on with
    | empty => rw [sInf_empty]; exact fun _ => PP.Word.top _
    | insert _ _ ih => rw [sInf_insert, Set.insert_subset_iff]; exact fun k => PP.Word.inf k.1 (ih k.2)⟩
theorem centredWordsOn_mono {J J'} (l : J ⊆ J') : CentredWordsOn (A := A) J ⊆ CentredWordsOn J' := fun _ h => ⟨h.1, h.2.1, fun t => Kx.mono (h.2.2 t) l⟩
theorem H_top (c : Rc A 𝕂 k ℛ 𝒞) : Tendsto c.b.H₀ c.UU atTop :=
  tendsto_atTop_mono' _ c.H₀_ge ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp c.τ_top))
def vL (c : Rc A 𝕂 k ℛ 𝒞) (V : Type) [Fintype V] : c.g.m.ms.ValLaws V := (valAll _ _ _ c.g.m.ms (H_top c) V).some
variable {ι κ : ExponentialSizeIndexSets c.b} {a : BoxSides c.b V} {I I' J J' : ℕ → Finset Name} {g g' : ℕ → Ren}
abbrev ev (κ : ExponentialSizeIndexSets c.b) (a : BoxSides c.b V) : Mat c.F.L (κ.mul a.ix) (κ.mul a.ix) := kn κ (ν := a.ix) (μ := a.ix) fun j => boxVandermonde _ (a.e j)
theorem admissible_evaluation : IsQuasiIsomorphism₂ (ev κ a) := IsQuasiIsomorphism₂.one.kron (.unit (.of_forall fun _ => isUnit_gridVandermonde fun _ _ _ => Nat.cast_eq_zero.1))
theorem ev_one : ev (one c.b) a = evG _ a := funext fun _ => Matrix.ext fun _ _ => one_mul _
theorem ev_split {y : c.K.S.X (κ.mul a.ix)} (h : c.g.m.ms.Mod a y) (d : ∀ j, a.ix.ι j → ℕ) :
    c.K.S.gr (ι := κ.mul a.ix) (fun j r => d j r.2) 1 (c.K.S.op (ev κ a) y) = c.K.S.op (ev κ a) y := by
  let ψ : PolynomialModuleFamily c.F.L V a.ix := fun j => (Matrix.diagonalAlgHom _).comp (MvPolynomial.aeval fun u r => ((r u : ℕ) : c.F.L j))
  have e : c.K.S.op (ev κ a) y = c.g.m.ms.vl a ψ y := (congrArg _ (c.K.S.rename_one₂ 1 (.of_forall fun _ => rfl) y).symm).trans
    ((mapsIntoStatement_holds _ _ _ c.g.m.ms).eq _ _ _ 1 _ ((vL c V).into a ψ y h) (.of_forall fun j => ⟨rfl, .of fun _ _ => 1, by
      ext y x; refine (if_congr .rfl (diagonal_mul _ _ _ _) rfl).trans ?_
      simp [boxVandermonde, mon, one_apply, MvPolynomial.aeval_monomial, Finsupp.prod_fintype]⟩) admissible_evaluation (by rw [Fil.mean, ((vL c V).isVal a ψ y h).2.1]; rfl))
  rw [e]
  exact graded_value_split (vL c V) h ψ d (.of_forall fun j p y x n => by rw [by_contra fun e : y ≠ x => n (diagonal_apply_ne _ e)])
def CentredWordValues (J : ℕ → Finset Name) : Set (c.K.S.X (κ.mul a.ix)) := {x | ∀ I, c.DisjointNames J I → ∃ (z : ∀ j, a.ix.ι j → A.M.F) (J' : ℕ → Finset Name),
  Tight (fun _ => A.toLeveledPartitionPartyModel) z ∧ (∀ᶠ j in c.UU, Disjoint (I j) (J' j) ∧ ∀ s, z j s ∈ CentredWordsOn (J' j)) ∧ c.K.S.op (ev κ a) x = c.K.S.par (ι := κ.mul a.ix) fun j r => z j r.2}
theorem tg {z : ∀ j, ι.ι j → A.M.F} (t : Tight (fun _ => A.toLeveledPartitionPartyModel) z) (e : ∀ j, κ.ι j → ι.ι j) : Tight (fun _ => A.toLeveledPartitionPartyModel) fun j r => z j (e j r) :=
  fun ε p => (t ε p).imp fun _ h => h.mono fun _ h _ => h _
theorem isCone_centredWords : IsClosedUnderAddSmul (CentredWordValues (κ := κ) (a := a) J) := have o := c.K.S.op_iso _ (admissible_evaluation (κ := κ) (a := a))
  ⟨fun _ _ => ⟨_, fun _ => ∅, U.tight_zero, .of_forall fun _ => ⟨by simp, fun _ => zero_mem_centredWordsOn _⟩, o.zero.trans (U.par_zero _).symm⟩,
  fun r _ h I d => by
    obtain ⟨_, J', t, w, e⟩ := h I d
    exact ⟨_, J', t.smul r, w.mono fun _ w => ⟨w.1, fun s => (centredWords_set_condition _).smul r (w.2 s)⟩, by rw [o.smul, e]; exact (c.K.S.par_smul r _ (tg t _)).symm⟩,
  fun _ h _ h' I d => by
    obtain ⟨_, J₁, t, w, e⟩ := h I d
    obtain ⟨_, J₂, t', w', e'⟩ := h' I d
    exact ⟨_, J₁ ⊔ J₂, t.box t', (w.and w').mono fun _ w => ⟨Finset.disjoint_union_right.2 ⟨w.1.1, w.2.1⟩, fun s =>
      (centredWords_set_condition _).box (centredWordsOn_mono Finset.subset_union_left (w.1.2 s)) (centredWordsOn_mono Finset.subset_union_right (w.2.2 s))⟩,
      by rw [o.box, e, e']; exact (c.K.S.par_box _ _ (tg t _) (tg t' _)).symm⟩⟩
theorem centredWordValues_mono (l : Sub c J J') : CentredWordValues (κ := κ) (a := a) J ⊆ CentredWordValues J' := fun _ h I d => h I (namesDisjoint_symm (namesDisjoint_mono (namesDisjoint_symm d) l))
theorem exists_exchange_disjoint₂ (J I : ℕ → Finset Name) : ∃ g J', (∀ j, Disjoint (J' j) (J j) ∧ Disjoint (J' j) (I j) ∧ JetTheory.ExchangesNames (g j) (J j) (J' j)) ∧ c.RenamingOnNames (J ⊔ J') g := by
  choose g J' d e using fun j => JetTheory.exists_exchange_disjoint (J j) (I j)
  exact ⟨g, J', fun j => ⟨(Finset.disjoint_union_right.1 (d j)).1, (Finset.disjoint_union_right.1 (d j)).2, e j⟩,
    .of_forall fun j => (JetTheory.FreshCopies.renaming_iff.1 (e j).renaming.1).1⟩
def PointsOnNames (I : ℕ → Finset Name) : Set (c.K.S.X ι) := {y | ∀ g, c.KeepsNames I g → c.K.S.ren g y = y}
open HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem in
theorem perp {x y : c.K.S.X (κ.mul a.ix)} (h : x ∈ CentredWordValues J) (d : c.DisjointNames J I) (M : c.g.m.ms.Mod a y) (r : y ∈ PointsOnNames I) : ip y x = 0 := by
  obtain ⟨I₀, o⟩ := exists_mem_limitsOfWordsOn (W := c.g.K) y
  obtain ⟨g, N, e, n⟩ := exists_exchange_disjoint₂ (c := c) (I₀ \ I) (I ⊔ J)
  simp only [Pi.sup_apply, Finset.sup_eq_union, Finset.disjoint_union_right] at e
  have q : ∀ j, Disjoint (I j) ((I₀ \ I) j ∪ N j) := fun j => Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, (e j).2.1.1.symm⟩
  have o' : c.K.S.ren g y ∈ LimitsOfWordsOn c.g.K (I ⊔ N) _ := Kx.on_map c.g.K (ultraproductMap_class _ _ _) (.of_forall fun j y w => by
    rw [c.g.K.L.e_rn]; exact PeriodBoundJetGap.Gap.Bn.jetGap_lemma3 (e j).2.2 (q j) (Kx.mono w le_sup_sdiff)) o
  rw [r g (keeps_of_on_of_disjoint n (.of_forall fun j => (q j).symm))] at o'
  obtain ⟨z, J', t, w, s⟩ := h (I ⊔ N) (namesDisjoint_sup_right.2 ⟨d, .of_forall fun j => (e j).2.1.2.symm⟩)
  rw [← (c.K.S.op_iso _ admissible_evaluation).cone_inner_map_map, s, ← ev_split M fun j r => equivFin _ r]
  exact c.g.kx.prod _ J' _ _ _ (tg t _) (w.mono fun j w => ⟨w.1, fun r r' z => by rw [(equivFin _).injective (Fin.ext z)], fun r => (w.2 _).2⟩) _
    ((c.g.kx.op _ _ _ _ _ admissible_evaluation).2 o')
theorem swap_copy_mem_centredWords {x : c.K.S.X (κ.mul a.ix)} (h : x ∈ CentredWordValues J) : c.K.S.op (swM _ _ a.ix ι) (c.K.S.cp 1 x) ∈ CentredWordValues J := fun I d => by
  obtain ⟨z, J', t, w, s⟩ := h I d
  have q : IsQuasiIsomorphism₂ (swM c.F.L κ a.ix ι) := IsQuasiIsomorphism₂.equiv (ι := (κ.mul a.ix).mul ι) (κ := (κ.mul ι).mul a.ix) fun _ => sw _ _ _
  refine ⟨z, J', t, w, (op_comm _ admissible_evaluation q q (admissible_evaluation.kron (IsQuasiIsomorphism₂.one (ι := ι))) (.of_eq (.of_forall fun j => (mul_functionMatrix _ _).trans (Eq.trans ?_
    (permMatrix_mul_eq_submatrix (sw _ _ _) _).symm))) _).trans ?_⟩
  · ext y z; simp [sw, one_apply, Prod.ext_iff (x := y.1), ite_and]; split_ifs <;> rfl
  rw [← copy_operator_comm _ admissible_evaluation, s, c.K.S.partition_copy _ _ (tg t _)]
  exact c.K.S.par_op _ _ _ q (U.tight_renaming_smul (κ := (κ.mul a.ix).mul ι) t 1 fun _ r => r.1.2) (tg t _) (.of_forall fun j y z n => by
    rw [by_contra fun e : y ≠ _ => n (if_neg e)]; first | exact one_smul Ren _ | exact (one_smul Ren _).symm)
theorem on_mul (h : c.RenamingOnNames J g) (h' : c.RenamingOnNames J g') : c.RenamingOnNames J (g * g') := (h.and h').mono fun _ h ω a z => (h.1 _ a z).trans (h.2 ω a z)
theorem on_inv (h : c.RenamingOnNames J g) : c.RenamingOnNames J g⁻¹ := h.mono fun j h ω a z => (h _ a z).symm.trans (congrFun ((g j).1.apply_symm_apply ω) a)
theorem on_mono (h : c.RenamingOnNames J g) (l : Sub c J J') : c.RenamingOnNames J' g := (h.and l).mono fun _ h ω a z => h.1 ω a fun m => z (h.2 m)
theorem pointsOnNames_mono (l : Sub c J J') : PointsOnNames (ι := ι) J ⊆ PointsOnNames J' := fun _ h g p => h g (keepsNames_mono p l)
theorem isCone_pointsOnNames : IsClosedUnderAddSmul (PointsOnNames (ι := ι) J) := ⟨fun g _ => (c.K.S.rename_iso g).zero, fun r _ h g p => by rw [(c.K.S.rename_iso g).smul, h g p],
  fun _ h _ h' g p => by rw [(c.K.S.rename_iso g).box, h g p, h' g p]⟩
theorem rename_mem_pointsOnNames_of_exchange (e : ∀ j, JetTheory.ExchangesNames (g j) (J j) (J' j)) {x : c.K.S.X ι} (h : x ∈ PointsOnNames J) : c.K.S.ren g x ∈ PointsOnNames J' := fun r p => by
  rw [← c.K.S.ren_mul, show r * g = g * (g⁻¹ * r * g) by group, c.K.S.ren_mul, h _ (p.mono fun j p ω n m => ?_)]
  have := (e j).dependsOn (Finset.disjoint_empty_left _) (Z := fun ω => ω n) fun _ _ z => z n (by simpa using m)
  exact (@this ((r j).1 ((g j).1 ω)) ((g j).1 ω) fun b l => p _ b (by simpa using l)).trans (congrFun ((g j).1.symm_apply_apply ω) n)
variable {h : HullContext c V} {𝒯 𝒯' : HullAuxiliaryType V} {x : h.X}
theorem rename_operator_comm (θ : Mat c.F.L κ ι) (y) : c.K.S.ren g (c.K.S.op θ y) = c.K.S.op θ (c.K.S.ren g y) := by
  by_cases q : IsQuasiIsomorphism₂ θ
  · exact c.K.S.rename_operator_comm g θ q y
  · exact ((congrArg _ (dif_neg q)).trans (c.K.S.rename_iso g).zero).trans (dif_neg q).symm
theorem rename_preserves_module {y : c.K.S.X (κ.mul a.ix)} (M : c.g.m.ms.Mod a y) : c.g.m.ms.Mod a (c.K.S.ren g y) :=
  ((vL c V).ren (ν := one c.b) a (fun _ => (Matrix.diagonalAlgHom _).comp (MvPolynomial.aeval 0)) g y M).1
abbrev tw (𝒯 : HullAuxiliaryType V) (s : ℕ → V → ℕ) (j : ℕ) := 𝒯 j (s j)
theorem rename_mem_equivariant_conj (e : x ∈ h.Eqv 𝒯) : c.K.S.ren g x ∈ h.Eqv fun j s => g j * 𝒯 j s * (g j)⁻¹ := ⟨c.g.toGlobalLocalConeSystem.rename_mem₂ _ _ _ _ e.1, rename_preserves_module e.2.1, fun s l => by
  rw [← rename_operator_comm, e.2.2 s l, ← c.K.S.ren_mul, ← c.K.S.ren_mul]; congr 1; funext j; simp⟩
theorem eqv_mul (e : x ∈ h.Eqv 𝒯) (f : ∀ s, c.K.S.ren (tw 𝒯' s) x = x) : x ∈ h.Eqv (𝒯 * 𝒯') ∧ x ∈ h.Eqv (𝒯' * 𝒯) :=
  ⟨⟨e.1, e.2.1, fun s l => (e.2.2 s l).trans ((congrArg _ (f s).symm).trans (c.K.S.ren_mul _ _ _).symm)⟩, e.1, e.2.1, fun s l =>
    ((c.K.S.ren_mul (tw 𝒯' s) (tw 𝒯 s) x).trans (by rw [← e.2.2 s l, rename_operator_comm, f s])).symm⟩
variable {Y : Type} [MetricSpace Y] [Hadamard Y] [HCone Y] {act : (ℕ → Ren) → Y → Y} {β : h.X → Y}
theorem free (X : h.HullReadingLaws) (B : h.Br act β) (e : x ∈ h.Eqv 𝒯) (o : ∀ s, c.RenamingOnNames J (tw 𝒯 s)) (w : x ∈ CentredWordValues J) (r : x ∈ PointsOnNames J) (d : c.DisjointNames J I) : (B.kp I).Free (β x) := fun m f => by
  have f : ∀ g, c.KeepsNames I g → act g m = m := fun g p => f _ ⟨⟨g, p⟩, rfl⟩
  have key : ∀ n : ℕ, ∃ S 𝒮 L, S ∈ h.Eqv 𝒮 ∧ (∀ s, c.RenamingOnNames (J ⊔ L) (tw 𝒮 s)) ∧ S ∈ PointsOnNames L ∧ c.DisjointNames J L ∧ nrm S ^ 2 = n * nrm x ^ 2 ∧ n * ip (β x) m ≤ ip (β S) m := fun n => by
    induction n with
    | zero => exact ⟨0, 𝒯, ⊥, (X.cn 𝒯).1.zero, by simpa using o, isCone_pointsOnNames.zero, .of_forall (by simp), by simp, by simp [(B.eqv 𝒯).zero (X.cn 𝒯).1]⟩
    | succ n ih =>
      obtain ⟨S, 𝒮, L, e', o', r', d', n₁, n₂⟩ := ih
      obtain ⟨g, N, z, p⟩ := exists_exchange_disjoint₂ (c := c) J (I ⊔ L)
      simp only [Pi.sup_apply, Finset.sup_eq_union, Finset.disjoint_union_right] at z
      have q : c.DisjointNames (J ⊔ N) L := namesDisjoint_sup_left.2 ⟨d', .of_forall fun j => (z j).2.1.2⟩
      have t := fun s => on_mul (on_mul p (on_mono (o s) sub_l)) (on_inv p)
      have r₁ := rename_mem_pointsOnNames_of_exchange (fun j => (z j).2.2) r
      have a := (eqv_mul (𝒯' := fun j s => g j * 𝒯 j s * (g j)⁻¹) e' fun s => r' _ (keeps_of_on_of_disjoint (t s) q)).1
      have b := (eqv_mul (rename_mem_equivariant_conj (g := g) e) fun s => r₁ _ (keeps_of_on_of_disjoint (o' s) (namesDisjoint_sup_left.2 ⟨.of_forall fun j => (z j).1.symm, .of_forall fun j => (z j).2.1.2.symm⟩))).2
      refine ⟨_, _, L ⊔ N, (X.cn _).1.box a b, fun s => on_mul (on_mono (o' s) (.of_forall fun j => sup_le_sup_left le_sup_left _))
        (on_mono (t s) (.of_forall fun j => sup_le_sup_left le_sup_right _)), isCone_pointsOnNames.box (pointsOnNames_mono sub_l r') (pointsOnNames_mono sub_r r₁),
        namesDisjoint_sup_right.2 ⟨d', .of_forall fun j => (z j).1.symm⟩, ?_, ?_⟩
      · rw [nrm_box_sq, n₁, (c.K.S.rename_iso g).nrm_eq, ← congrArg (ip · _) (r' g (keeps_of_on_of_disjoint p q)), (c.K.S.rename_iso g).cone_inner_map_map, perp w d' e'.2.1 r']; push_cast; ring
      · have := (B.iso g).cone_inner_map_map (β x) m
        rw [f g (keeps_of_on_of_disjoint p (namesDisjoint_sup_left.2 ⟨d, .of_forall fun j => (z j).2.1.1⟩)), ← B.ren _ _ e.2.1] at this
        rw [((B.eqv _).2 _ a _ b).2, coneInner_comm _ m, coneInner_comm _ m]
        refine le_trans ?_ (coneInner_box_superadditive _ _ _)
        rw [coneInner_comm m, coneInner_comm m, coneInner_comm m, this]; push_cast; linarith
  refine not_lt.1 fun p => ?_
  obtain ⟨n, l⟩ := exists_nat_gt (nrm x ^ 2 * nrm m ^ 2 / ip (β x) m ^ 2)
  obtain ⟨S, 𝒮, L, e', -, -, -, n₁, n₂⟩ := key n
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) l
  have := pow_le_pow_left₀ (by positivity) (n₂.trans ((le_abs_self _).trans (abs_coneInner_le _ _))) 2
  rw [mul_pow, mul_pow, (B.sh _ _ e'.2.1 e'.2.1).2, n₁] at this
  rw [div_lt_iff₀ (by positivity)] at l
  nlinarith [mul_lt_mul_of_pos_left l n0]
end TP

end TranscendenceDegreeOne.E
