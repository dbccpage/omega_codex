import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.PointsOnBlocks

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.NodeJetData
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical JetModuleSystems.S Rc MumfordTateTateForms.AW Vl
open MvPolynomial hiding funext funext_iff map
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx)
open JetTheory (NameSampleSpace Ren coord iv nm variableMap₂ Loc Indep CoordinateRestriction₂)
open MumfordTateTateForms.AS (hd)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V σ : Type} [Fintype V] [Fintype σ]
  {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {j : ℕ}
open U (Hat IntegerVariableFamily IsUniformHatOf ae_all ae_lev tight_renaming_smul)
open TE
variable {ρ : ∀ j, TaylorIndex₂ k V σ → c.LevelRowIndex j} {N : c.PartialDegreeName V σ} {a a₀ q : BoxSides c.b V} {x : (c.pl v).S.X (c.O a₀)} {G G' R : Nam V σ}
theorem nodeCoordinate_mem_filtration_one (u : V) : WittPointCoordinate v j u ∈ fw j 1 := fun i _ => by
  cases i with
  | zero => exact mem_totalDegreeSubgroup_iff.2 (by simp [WittPointCoordinate])
  | succ i => rw [WittPointCoordinate, WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos]; exact zero_mem _
theorem dl (y : TaylorIndex₂ k V σ) : dw k false y ≤ 2 * k := dp_le (fun _ => le_rfl) y
theorem rowDepth_false_eq (y : TaylorIndex₂ k V σ) : dw k false y = 2 * k - ∑ u, (y.2 u : ℕ) := if_neg (by simp)
abbrev fG (G : Nam V σ) (s : ∀ j, ExponentBox₅ (a₀.e j)) (j : ℕ) (y : TaylorIndex₂ k V σ) : NameSampleSpace → ℤ := -taylorCoeffAt₂ (G j) (blockInteger s j) y
abbrev NodeJetTransform (ρ : ∀ j, TaylorIndex₂ k V σ → c.LevelRowIndex j) (q : BoxSides c.b V) (s : ∀ j, ExponentBox₅ (a₀.e j)) : JetRowMapType v q := fun j => tT ρ j (ηJ v q j (s j ·))
theorem binomialMatrix_mem_jetIdeal (s) (α β : V → Fin (2 * k)) (i) (l : i ≤ ∑ u, (β u : ℕ) - ∑ u, (α u : ℕ)) : bn _ (ηJ v q j s) α β ∈ JetFiltrationIdeal v q j i :=
  jetIdeal_one_pow_le i (Ideal.pow_le_pow_right l (binomialCoeff_mem_pow (ηJ_mem s) (α ·) (β ·)))
theorem translate_move_affine_identity {S T : Type} [CommRing S] [CommRing T] (φ : T →+* S) (Y : V → T) {𝔪 : Ideal S} {η : V → S} (m : ∀ u, η u ∈ 𝔪) (s : V → ℤ) (e : ∀ u, η u = s u - φ (Y u))
    (ξ : c.Co j) (g : σ → PolynomialsIn V) : ∃ δ : TaylorIndex₂ k V σ → S, (∀ y, δ y ∈ 𝔪 ^ dw k false y) ∧ ((ρ j).Injective → tT ρ j η * Aff.map φ (tG ρ j Y ξ g) =
      tr ρ j ξ δ * Aff.map (Int.castRingHom S) (tr ρ j ξ fun y => aeval s (hd (mon y.2) (g y.1))) * tT ρ j η) := by
  refine ⟨_, fun y => Ideal.pow_le_pow_right (rowDepth_false_eq y).le (tay_box (w := 2 * k) m (fun u => φ (Y u)) (g y.1) (mon y.2)), fun i => ?_⟩
  rw [tr_map, show tG ρ j Y ξ g = tr ρ j ξ fun y => aeval Y (hd (mon y.2) (g y.1)) from rfl, tr_map]
  refine taylorShift_mul_translation i _ _ _ _ _ fun y => ?_
  have a : ∀ P : PolynomialsIn V, φ (aeval Y P) = aeval (fun u => φ (Y u)) P := comp_aeval_apply _ φ.toIntAlgHom
  have b : ∀ P : PolynomialsIn V, Int.castRingHom S (aeval s P) = aeval (η + fun u => φ (Y u)) P := fun P =>
    (comp_aeval_apply _ (Int.castRingHom S).toIntAlgHom P).trans (congrArg (aeval · P) (funext fun u => by simp [e]))
  simp only [a, b, add_sub_cancel]; rfl
theorem taylorInt_smul (x : NameSampleSpace → ℤ) (g : σ → PolynomialsIn V) (s) (y : TaylorIndex₂ k V σ) (ω) : taylorCoeffAt₂ (fun ω p => x ω • g p) s y ω = aeval s (hd (mon y.2) (g y.1)) * x ω :=
  (map_zsmul (AddMonoidHom.mk' (fun P : PolynomialsIn V => MvPolynomial.eval s (hd (mon y.2) P)) fun _ _ => by simp [hd]) _ _).trans (mul_comm _ _)
abbrev RowCondition (ρ : ∀ j, TaylorIndex₂ k V σ → c.LevelRowIndex j) {S : Type} [CommRing S] (h : c.LevelAffineMap j S) : Prop := ∀ x, h.a (ρ j x) = Pi.single (ρ j x) 1 ∧ h.b (ρ j x) = 0
theorem RowCondition.row {S : Type} [CommRing S] {h : c.LevelAffineMap j S} (r : RowCondition ρ h) (h' : c.LevelAffineMap j S) (y) : (h * h').a (ρ j y) = h'.a (ρ j y) ∧ (h * h').b (ρ j y) = h'.b (ρ j y) :=
  ⟨funext fun z => by simp [mul_apply, (r y).1, Pi.single_apply], funext fun z => by simp [mul_apply, r y, Pi.single_apply]⟩
theorem rowCondition_one {S : Type} [CommRing S] : RowCondition ρ (1 : c.LevelAffineMap j S) := fun _ => ⟨funext fun _ => one_eq_pi_single, rfl⟩
theorem RowCondition.map {S S' : Type} [CommRing S] [CommRing S'] {h : c.LevelAffineMap j S} (r : RowCondition ρ h) (f : S →+* S') : RowCondition ρ (Aff.map f h) := fun y =>
  ⟨funext fun w => (congrArg f (congrFun (r y).1 w)).trans (by simp [Pi.single_apply, apply_ite f]), funext fun w => (congrArg f (congrFun (r y).2 w)).trans (map_zero _)⟩
abbrev tk (a : BoxSides c.b V) (h : c.LevelAffineMap j (Wt v j (v j).k)) : Matrix (((WindowMonomialIndex v).mul a.ix).ι j) (((WindowMonomialIndex v).mul a.ix).ι j) (v j).k := tauM v j h ⊗ₖ (1 : Matrix (a.ix.ι j) (a.ix.ι j) (v j).k)
theorem wittAction_mul (h h' : c.LevelAffineMap j (Wt v j (v j).k)) : tk a h * tk a h' = tk a (h' * h) := (mul_kronecker_mul _ _ _ _).symm.trans (by rw [← tauM_mul, Matrix.one_mul])
theorem wittAction_one : tk a (1 : c.LevelAffineMap j (Wt v j (v j).k)) = 1 := by rw [tk, tauM_one]; exact one_kronecker_one
theorem mul_eq_one_of_affine_inverse {h h' : c.LevelAffineMap j (Wt v j (v j).k)} (e : h' * h = 1) : tk a h * tk a h' = 1 := by rw [wittAction_mul, e, wittAction_one]
variable (v ρ a) in
def Γk (j : ℕ) : Subgroup (GG Name × (Matrix (((WindowMonomialIndex v).mul a.ix).ι j) (((WindowMonomialIndex v).mul a.ix).ι j) (v j).k)ˣ) where
  carrier := {γ | γ.1 = 1 ∧ ∃ h : (c.LevelAffineMap j (Wt v j (v j).k))ˣ, RowCondition ρ h.1 ∧ γ.2.1 = tk a h.1}
  one_mem' := ⟨rfl, 1, rowCondition_one, wittAction_one.symm⟩
  mul_mem' := fun ⟨e, h, r, t⟩ ⟨e', h', r', t'⟩ => ⟨(congrArg₂ (· * ·) e e').trans (mul_one _), h' * h, fun y => ⟨(r'.row _ y).1.trans (r y).1, (r'.row _ y).2.trans (r y).2⟩,
    (congrArg₂ (· * ·) t t').trans (wittAction_mul _ _)⟩
  inv_mem' := fun ⟨e, h, r, t⟩ => ⟨inv_eq_one.2 e, h⁻¹, fun y => by rw [← (r.row _ y).1, ← (r.row _ y).2, h.mul_inv]; exact rowCondition_one y,
    Units.inv_eq_of_mul_eq_one_right ((congrArg (· * tk a h⁻¹.1) t).trans (mul_eq_one_of_affine_inverse h.inv_mul))⟩
structure Pt (v : Win c.F) (ρ : ∀ j, TaylorIndex₂ k V σ → c.LevelRowIndex j) (N : c.PartialDegreeName V σ) (a a₀ q : BoxSides c.b V) (x : (c.pl v).S.X (c.O a₀)) : Prop extends Bk v a a₀ q where
  M : c.Nms V
  i : ∀ᶠ j in c.UU, (ρ j).Injective
  o : ∀ᶠ j in c.UU, ∀ s, nm (c.μ s.1 j) (c.nc j s) ∉ N.I j
  R : ∀ f, c.Adm f → RegQ v _ ρ f
  md : (NodeModuleSystem v).Mod a₀ x
  ev : (c.pl v).S.op (evG _ a₀) x = zp v (dw k false) (Vsn N.G (associatedPoint _ a₀))
theorem nz_eq {τ : Type} [Fintype τ] (d : τ → ℕ) (e f) : nz v d e f = nodeValuePoint v d fun j u α => Rc.form j u (e j α) + f j α := rfl
theorem adm0 {τ : Type} : c.Adm (0 : ℕ → τ → NameSampleSpace → ℤ) := ⟨0, .of_forall fun _ => ⟨∅, fun _ _ _ _ => rfl, by simp⟩⟩
namespace Pt
variable (P : Pt v ρ N a a₀ q x)
include P
theorem gd : c.Gd N.G := by simpa using (P.M.gd N 0 (fit_zero N)).1
theorem dep : Dep c N.I N.G := .of_forall (P.M.lo N).2
theorem fr : c.Fr N.I (cols c) := P.o.mono fun j o => ⟨_, cols_on, Finset.disjoint_left.2 fun _ m => let ⟨s, _, e⟩ := Finset.mem_image.1 m; e ▸ o s⟩
theorem adm {f : ℕ → TaylorIndex₂ k V σ → NameSampleSpace → ℤ} {ξ : ∀ j, c.Co j} {n : ℕ} (b : ∀ᶠ j in c.UU, ((ξ j).2 : ℕ) < n)
    (h : ∀ᶠ j in c.UU, ∀ α ω ω', N.G j ω = N.G j ω' → c.ξ j (ξ j) ω = c.ξ j (ξ j) ω' → f j α ω = f j α ω') : c.Adm f := ⟨n, by
  filter_upwards [b, h, P.o] with j b h o
  refine ⟨N.I j ∪ {nm (c.μ (ξ j).1 j) (c.nc j (ξ j))}, fun α ω ω' e => h α ω ω' ((P.M.lo N).2 j fun i m => e i (Finset.mem_union_left _ m))
    (by simp only [Rc.ξ, iv, coord, e _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))]), fun s l m => (Finset.mem_union.1 m).elim (o s) fun m => ?_⟩
  obtain rfl := (c.nc j).injective (congrArg Prod.snd (Finset.mem_singleton.1 m))
  exact b.not_ge l⟩
theorem regular_at_nodes (s) : RegQ v _ ρ (fG (a₀ := a₀) N.G s) := P.R _ ⟨0, P.o.mono fun j o => ⟨N.I j, fun _ _ _ e => congrArg Neg.neg (taylorInt_congr ((P.M.lo N).2 j e) _ _), fun s _ => o s⟩⟩
theorem hq {ι : ExponentialSizeIndexSets c.b} (r : c.Fr N.I R) (u : Uu ι) (e s) : IntegerFamilyCondition v (NameJetVector u e (N.G + R) s) := hqX P.I P.gd P.dep P.fr r u e s
theorem hq₀ {ι : ExponentialSizeIndexSets c.b} (u : Uu ι) (e s) : IntegerFamilyCondition v (NameJetVector u e N.G s) := add_zero N.G ▸ P.hq (fit_zero N).1 u e s
theorem hb : NodeJetData.fr v a q (NodeJetData.cu v 1 x) = E.nb v a (dw k false) fun j _ => taylorCoeffAt₂ (N.G j) :=
  P.eq (P.cu (fun j _ s => taylorCoeffAt₂ (N.G j) fun u => (s u : ℕ)) ((congrArg _ P.ev).trans (par_cp1 _ (tight_jetPoint_family P.I))))
    (P.nb _).2 fun s => congrArg _ (P.const fun j => taylorCoeffAt₂ (N.G j) (blockInteger s j)).symm
theorem hT : IsSmallDegreeUnit fun j => tT ρ j (-WittPointCoordinate v j) := by
  filter_upwards [P.i, (c.τ_κ 1).le (card V * (2 * k))] with j i l
  exact ⟨tT_unit i _, _, (by simpa using l : _ ≤ c.κ j).trans (Nat.le_self_pow c.E_pos.ne' _), taylorShift_mem_filtration ρ (isFiltration_wittDegreeSubgroup _) fun u => neg_mem (nodeCoordinate_mem_filtration_one u)⟩
theorem lq : ∃ η : Mat (c.pl v).K ((WindowMonomialIndex v).mul a.ix) ((WindowMonomialIndex v).mul a.ix), IsQuasiIsomorphism₂ η ∧ ∃ u e s, ∀ G : Nam V σ, NodesInWittJets v ρ a G = (c.pl v).S.op η (zp v (dw k false) (NameJetVector u e G s)) := by
  obtain ⟨η, p, e⟩ := (P.tp P.hT).1
  obtain ⟨η', p', e'⟩ := inv_op (c.pl v).S (P.nb (τ := Unit) (d := 0) 0).1
  exact ⟨_, p.mul p', _, _, _, fun G => (congrFun e _).trans ((congrArg _ (congrFun e' _)).trans ((c.pl v).S.op_mul _ _ p p' _).symm)⟩
theorem rename_nodes_eq_add (r : c.Fr N.I R) {g} (h : c.AlmostEverywhereEqual (vm g N.G) (N.G + R)) (b : ∀ᶠ j in c.UU, vm g (cols c) j = cols c j) : (c.pl v).S.ren g (NodesInWittJets v ρ a N.G) = NodesInWittJets v ρ a (N.G + R) := by
  obtain ⟨η, p, u, e, s, l⟩ := P.lq
  rw [l, l, Sys.rename_operator_comm _ _ _ p, rename_jetSum_eq P.I (P.hq₀ _ _ _) (P.hq r _ _ _) h b]
theorem rename_nodes_eq_self {g} (h : c.AlmostEverywhereEqual (vm g N.G) N.G) (b : ∀ᶠ j in c.UU, vm g (cols c) j = cols c j) : (c.pl v).S.ren g (NodesInWittJets v ρ a N.G) = NodesInWittJets v ρ a N.G := by
  simpa only [add_zero] using P.rename_nodes_eq_add (fit_zero N).1 (by simpa only [add_zero] using h) b
theorem add (f : N.Fit R) : (c.pl v).S.ren (N.add R) (NodesInWittJets v ρ a N.G) = NodesInWittJets v ρ a (N.G + R) := P.rename_nodes_eq_add f.1 (P.M.gd N R f).2 (rename_eq_of_on_of_free (P.M.add N R R f.1 f.1).1 P.fr)
theorem mdL : (NodeModuleSystem v).Mod a (E.nb v a (dw k false) (NodeIntegerValue ρ N.G)) := by
  let g : RenamingFamily (WindowMonomialIndex v) := fun j u => N.add (fun j' => nA ρ j' (Rc.node v j' (Function.update (fun _ => Classical.arbitrary _) j u j'))) j
  have z : ∀ᶠ j in c.UU, ∀ u s α ω, taylorCoeffAt₂ (N.G j + nA ρ j u) s α ω = -NodeIntegerValue ρ N.G j u s α ω := P.i.mono fun j i u s α ω => by rw [taylorCoeff_add, taylorInt_node_eq_neg_form i]; simp [NodeIntegerValue, sub_eq_add_neg]
  have h : ∀ {ι : ExponentialSizeIndexSets c.b} (u : Uu ι) (s : IntegerPointFamily V ι), IntegerFamilyCondition v fun j r => taylorCoeffAt₂ (k := k) (N.G j + nA ρ j (u j r)) (s j r) := fun u s => by
    filter_upwards [P.hq₀ u (fun j r x => (tT ρ j (s j r)).a (ρ j x)) s, ae_lev z] with y ⟨E, e⟩ z
    have := (hat_sub (Y := 0) (I' := ∅) e e.1.1.choose_spec (fun _ _ _ _ => rfl) (by simp)).1
    exact ⟨_, Eq.subst (motive := Hat _ _) (funext₂ fun α ω => (zero_sub _).trans (z _ _ _ _).symm) this⟩
  have n : ∀ ε > (0 : ℝ), ∀ᶠ j in c.UU, ∀ u : (WindowMonomialIndex v).ι j, Loc (variableMap₂ (g j u) (N.G j)) ∧ Loc (N.G j + nA ρ j (Rc.node v j u)) ∧
      JetTheory.pr (fun ω => variableMap₂ (g j u) (N.G j) ω ≠ (N.G j + nA ρ j (Rc.node v j u)) ω) ≤ ε := fun ε e => by_contra fun n => by
    have := (WindowMonomialIndex v).ne
    obtain ⟨r, n⟩ := Filter.skolem.1 ((Ultrafilter.eventually_not.2 n).mono fun _ => not_forall.1)
    obtain ⟨j, a, b⟩ := (n.and ((P.M.gd N _ (fit_node (ρ := ρ) P.I P.fr r)).2 ε e)).exists
    have : g j (r j) = N.add (fun j => nA ρ j (Rc.node v j (r j))) j := by simp only [g, PartialDegreeName.add, Function.update_self]
    exact a (this ▸ b)
  have n' := To.nq P.I (ι := (c.O a₀).mul (WindowMonomialIndex v)) (G := fun j r => variableMap₂ (g j r.2) (N.G j)) (G' := fun j r => N.G j + nA ρ j (Rc.node v j r.2))
    (fun ε e => (n ε e).mono fun _ h r => h r.2) fun j r => associatedPoint _ a₀ j r.1
  have w := To.integerPoint_copy_of_nearlyEq P.I (D := dw k false) (P.gd.hq P.I (associatedPoint _ a₀)) (h (ι := (c.O a₀).mul (WindowMonomialIndex v)) (fun j r => Rc.node v j r.2) fun j r => associatedPoint _ a₀ j r.1) g n'
  have b := P.cu (x := x) (r := g) (fun j u s => taylorCoeffAt₂ (N.G j + nA ρ j (Rc.node v j u)) fun i => (s i : ℕ)) ((congrArg ((c.pl v).S.cp g) P.ev).trans w)
  obtain ⟨y, e⟩ := (op_bij (c.pl v).S (θ := k1 a (jq v)) (P.jq.kron .one)).2 (NodeJetData.fr v a q (NodeJetData.cu v g x))
  have m : (NodeModuleSystem v).Mod a (NodeJetData.fr v a q (NodeJetData.cu v g x)) := (vL v V).fr _ _ _ _ (P.bs.frobenius_quasiInvertible_and_op (c.pl v).S).2.1 (mod_apply_of_mod P.md g)
  rw [← e] at b m
  rw [← P.eq (P.inv b) (P.nb (NodeIntegerValue ρ N.G)).2 fun s => congrArg (fun y => cz q (jetBlockAux v y)) (jetSum_neg P.I dl (P.hq₀ (Rc.node v) (fun j _ x => (tT ρ j (blockInteger s j)).a (ρ j x)) fun j _ => blockInteger s j)
    (h (Rc.node v) fun j _ => blockInteger s j) (z.mono fun _ z _ _ _ => z _ _ _ _))]
  exact (mod_op_iff_of_quasiInvertible P.jq y).1 m
theorem qT (s) : IsQuasiIsomorphism₂ (mJ (NodeJetTransform (v := v) (a₀ := a₀) ρ q s)) := act_unit (P.i.mono fun _ i => tT_unit i _)
theorem iT (s) : Iso fun y => act (NodeJetTransform (v := v) (a₀ := a₀) ρ q s) (cz q y) := (Sys.op_iso _ _ (P.qT s)).comp (Sys.cp_iso _ _)
theorem mT (s) : ∀ᶠ j in c.UU, iJ v q (fun j => tT ρ j (blockInteger s j)) j * hJ (a₀ := a₀) q (fun j => tT ρ j (-WittPointCoordinate v j)) s j = NodeJetTransform ρ q s j := P.i.mono fun j i =>
  (congrArg₂ (· * ·) (taylorShift_map ρ _ _) (taylorShift_map ρ _ _)).trans ((tT_mul i _ _).trans (congrArg (tT ρ j) (funext fun u => by simp [ηJ, sub_eq_add_neg])))
theorem iL {s} (r : RegQ v _ ρ (fG (a₀ := a₀) G s)) : IsQuasiIsomorphism₂ (mJ (iJ v q fun j => tT ρ j (blockInteger s j))) ∧ act (iJ v q fun j => tT ρ j (blockInteger s j))
    (cz q (nz v (dw k false) (c.sg ρ) (fG G s))) = cz q (nodeValuePoint v (dw k false) fun j u => NodeIntegerValue ρ G j u (blockInteger s j)) := by
  have z : ∀ j y, (tT ρ j y : c.LevelAffineMap j ℤ).b = 0 := fun _ _ => rfl
  have b := act_int (q := q) r dl (fun j => tT ρ j (blockInteger s j)) (P.i.mono fun _ i => tT_unit i _) (by simp only [z, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]; exact adm0)
  simp only [z, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at b
  rw [show (fun j u => NodeIntegerValue ρ G j u (blockInteger s j)) = fun j u α => Rc.form j u ((tT ρ j (blockInteger s j)).a (ρ j α)) + fG G s j α from funext₃ fun _ _ _ => sub_eq_add_neg _ _]
  exact b
theorem pL (r : ∀ s, RegQ v _ ρ (fG (a₀ := a₀) G s)) : IsPointPieces (a₀ := a₀) v (NodesInWittJets v ρ a G) fun s => act (NodeJetTransform ρ q s) (cz q (nz v (dw k false) (c.sg ρ) (fG G s))) := by
  have l := (P.tp P.hT).2.2.2 (P.nb (d := dw k false) (NodeIntegerValue ρ G)).2
  refine IsBlockPieces.congr (y := NodesInWittJets v ρ a G) l (.of_forall fun s => ?_)
  beta_reduce
  rw [← (P.iL (r s)).2, (act_mul (P.iL (r s)).1 ((P.tp P.hT).2.2.1 s) (P.mT s)).2]
theorem act_nodeJetTransform (s) : act (NodeJetTransform (a₀ := a₀) ρ q s) (cz q (nz v (dw k false) (c.sg ρ) 0)) = cz q (nz v (dw k false) (c.sg ρ) 0) := by
  refine (act_sum (P.R _ adm0) dl P.w (B := TaylorIndex₂ k V σ × TaylorIndex₂ k V σ) (fun y => ∑ u, (y.1.2 u : ℕ)) (fun j y => single (ρ j y.1) (ρ j y.2)
    (if y.1.1 = y.2.1 ∧ y.1 ≠ y.2 then bn _ (ηJ v q j (s j ·)) y.1.2 y.2.2 else 0)) 0 (fun j => Aff.ext (congrArg (1 + ·) ?_) (Finset.sum_const_zero).symm) ?_).2
  · refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      dsimp only; split_ifs; exacts [rfl, (single_zero _ _).symm]
  filter_upwards [P.i] with j i ⟨y, z⟩
  refine ⟨fun w t => ⟨?_, Matrix.mul_zero _⟩, .inr ⟨y, _, (c.ne.some, 0), _, 0, Aff.ext rfl (single_zero _ _).symm, zero_mem _, .inr ⟨z, rfl, rfl, ?_⟩⟩⟩
  · by_cases e : ρ j z = ρ j w.1
    · obtain rfl := i e
      refine mul_eq_zero_of_left ((congrArg _ (ite_eq_right_iff.2 fun r => by_contra fun n => r.2 (Prod.ext r.1 (funext fun u => Fin.ext ?_)))).trans (single_zero _ _)) _
      have l : ∀ u ∈ Finset.univ, (y.2 u : ℕ) ≤ w.1.2 u := fun u m => not_lt.1 fun l => n (Finset.prod_eq_zero m (by simp [Nat.choose_eq_zero_of_lt l]))
      exact (Finset.sum_eq_sum_iff_of_le l).1 ((Finset.sum_le_sum l).antisymm t) u (Finset.mem_univ u)
    · exact single_mul_single_of_ne _ _ _ _ e _
  · dsimp only; split_ifs; exacts [binomialMatrix_mem_jetIdeal _ _ _ _ (by rw [rowDepth_false_eq, rowDepth_false_eq]; omega), zero_mem _]
theorem box {h} (e : h = E.nb v a (dw k false) fun j _ => taylorCoeffAt₂ (N.G j)) :
    NodesInWittJets v ρ a N.G ⊞₂ XX v ρ a false = h ⊞₂ XX v ρ a false ∧ NodesInWittJets v ρ a N.G ⊞₂ h = XX v ρ a false ⊞₂ h := by
  have l := P.pL P.regular_at_nodes
  obtain ⟨η, p, t⟩ := inv_op (c.pl v).S P.jq
  have b := (P.nb (d := dw k false) fun j _ => taylorCoeffAt₂ (N.G j)).2
  have X := P.cp (d := dw k false) fun j u α => Rc.form j u (c.sg ρ j α) + (0 : ℕ → TaylorIndex₂ k V σ → NameSampleSpace → ℤ) j α
  rw [← nz_eq] at X
  have H : ∀ s, act (NodeJetTransform (a₀ := a₀) ρ q s) (cz q (nodeValuePoint v (dw k false) fun j _ => taylorCoeffAt₂ (N.G j) (blockInteger s j))) = cz q (nodeValuePoint v (dw k false) fun j _ => taylorCoeffAt₂ (N.G j) (blockInteger s j)) := fun s => by
    have t := tight_jetPoint_family P.I (ι := (WindowMonomialIndex v).mul q.ix) (D := dw k false) (V := fun j _ => taylorCoeffAt₂ (N.G j) (blockInteger s j))
    rw [P.const, cz, par_cp1 _ (tight_jetPoint_family P.I)]
    exact Sys.par_op _ _ _ _ (P.qT s) t t (.of_forall fun _ _ _ _ => rfl)
  have z := fun s : ∀ j, ExponentBox₅ (a₀.e j) => jetSum_box_identities P.I (ι := WindowMonomialIndex v) (u := Rc.node v) (e := fun j _ => c.sg ρ j) (s := fun j _ => blockInteger s j) dl P.gd P.dep P.fr
    (by have := (P.R _ adm0).hat; simp only [Pi.zero_apply, add_zero] at this; exact this)
  have i : Iso (jetBlockAux v) := by rw [jetBlockAux, t]; exact Sys.op_iso _ _ p
  have u : ∀ s, nz v (dw k false) (c.sg ρ) (fG (a₀ := a₀) N.G s) = jetBlockAux v (zp v (dw k false) (NameJetVector (Rc.node v) (fun j _ => c.sg ρ j) N.G fun j _ => blockInteger s j)) := fun s => by
    exact congrArg (fun X => jetBlockAux v (zp v _ X)) (funext₃ fun _ _ _ => (sub_eq_add_neg _ _).symm)
  have w : nz v (dw k false) (c.sg ρ) 0 = jetBlockAux v (zp v (dw k false) (ColumnJetVector (Rc.node v) fun j _ => c.sg ρ j)) := congrArg (fun X => jetBlockAux v (zp v _ X)) (funext₃ fun _ _ _ => add_zero _)
  subst e
  refine ⟨P.eq (P.toBk.box l X) (P.toBk.box b X) fun s => ?_, P.eq (P.toBk.box l b) (P.toBk.box X b) fun s => ?_⟩ <;> beta_reduce <;>
    rw [← H s, ← P.act_nodeJetTransform s, ← (P.iT s).box, ← (P.iT s).box, u, w, ← i.box, ← i.box]
  exacts [congrArg (fun y => act (NodeJetTransform ρ q s) (cz q (jetBlockAux v y))) (z s).1, congrArg (fun y => act (NodeJetTransform ρ q s) (cz q (jetBlockAux v y))) (z s).2]
theorem fix {h : BlockPolynomialFamily v V} (u : IsSmallDegreeUnit h) (D : ∀ j, RowCondition ρ (h j)) : E.tp v a h (NodesInWittJets v ρ a N.G) = NodesInWittJets v ρ a N.G := by
  refine P.eq ((P.tp u).2.2.2 (P.pL P.regular_at_nodes)) (P.pL P.regular_at_nodes) fun s => ?_
  have p := (P.tp u).2.2.1 s
  have p' := (act_mul (act_mul (P.qT s) p (.of_forall fun _ => rfl)).1 (act_unit (h := fun j => tT ρ j (-ηJ v q j (s j ·))) (P.i.mono fun _ i => tT_unit i _))
    (.of_forall fun _ => rfl)).1
  refine (act_swap (P.qT s) p p' (P.qT s) (P.i.mono fun j i => by rw [mul_assoc, (taylorShift_neg_mul i _).1, mul_one]) _).trans (congrArg _ (act_eq_self_of_allowed (P.regular_at_nodes s) dl P.w p'
    (P.i.mono fun j i => .inl fun α => ?_)))
  have r : RowCondition ρ (hJ q h s j) := (D j).map _
  have t : ∀ {C : Type} (m m' : Matrix (c.LevelRowIndex j) C (WittJetRing v q j)), (∀ y, m (ρ j y) = m' (ρ j y)) → (NodeJetTransform ρ q s j).a (ρ j α) ᵥ* m = (NodeJetTransform ρ q s j).a (ρ j α) ᵥ* m' := fun m m' e => by
    simp only [taylorShift_row i, sum_vecMul, smul_vecMul, single_one_vecMul, row, e]
  have o := (taylorShift_neg_mul i (ηJ v q j (s j ·))).2
  rw [mul_assoc]
  exact ⟨(t _ _ fun y => (r.row _ y).1).trans ((congrArg (·.a (ρ j α)) o).trans (rowCondition_one α).1),
    (congrArg (· + (NodeJetTransform ρ q s j).b (ρ j α)) (t _ _ fun y => (r.row _ y).2)).trans (congrArg (·.b (ρ j α)) o)⟩
theorem fixC (h : ∀ j, (c.LevelAffineMap j (Wt v j (v j).k))ˣ) (r : ∀ j, RowCondition ρ (h j).1) :
    (c.pl v).S.op (k1 a (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => tauM v j (h j).1) (NodesInWittJets v ρ a N.G) = NodesInWittJets v ρ a N.G := by
  have e : k1 a (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) (fun j => tauM v j (h j).1) = fun j => truncatedMulMatrix _ _ (tauM v j (Aff.map (WittVector.map MvPolynomial.C) (h j).1)) :=
    (sm_const₂ (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => tauM v j (h j).1).2.symm.trans (funext fun j => congrArg (truncatedMulMatrix _ _) (tauM_map v j MvPolynomial.C _))
  have z : ∀ j (y : Wt v j (v j).k), WittVector.map MvPolynomial.C y ∈ fw (V := V) j 0 := fun j y i _ => mem_totalDegreeSubgroup_iff.2 ((totalDegree_C _).trans_le (Nat.zero_le _))
  rw [e]
  exact P.fix (h := fun j => Aff.map (WittVector.map MvPolynomial.C) (h j).1) (.of_forall fun j => ⟨(h j).isUnit.map _, 0, by simp, fun y => ⟨fun _ => z _ _, fun _ => z _ _⟩⟩)
    fun j => (r j).map _
theorem pas : (NodeModuleSystem v).Into (RenamingMatrixPairSets.of (ι := (WindowMonomialIndex v).mul a.ix) (κ := (WindowMonomialIndex v).mul a.ix) fun j => {t | ∃ h : c.LevelAffineMap j (Wt v j (v j).k), IsUnit h ∧ RowCondition ρ h ∧
    t = tauM v j h ⊗ₖ (1 : Matrix (a.ix.ι j) (a.ix.ι j) (v j).k)}) (NodesInWittJets v ρ a N.G) (NodesInWittJets v ρ a N.G) := by
  have s := (mapsIntoStatement_holds _ _ _ (NodeModuleSystem v)).stab (ι := (WindowMonomialIndex v).mul a.ix) (Γk v ρ a) (NodesInWittJets v ρ a N.G) fun γ => by
    choose h r t using fun j => (γ j).2.2
    rw [funext t, show (NodeModuleSystem v).ren _ _ = _ from (c.pl v).S.rename_one₂ _ (.of_forall fun j => (γ j).2.1) _]
    exact P.fixC h r
  refine (mapsIntoStatement_holds _ _ _ (NodeModuleSystem v)).mono _ _ _ _ s (.of_forall ?_)
  rintro j p ⟨e, _, ⟨h, rfl⟩, r, t⟩
  exact Submodule.subset_span ⟨(1, ⟨_, _, mul_eq_one_of_affine_inverse h.inv_mul, mul_eq_one_of_affine_inverse h.mul_inv⟩), ⟨rfl, h, r, rfl⟩, Prod.ext e t⟩
section
variable {f f' : ℕ → TaylorIndex₂ k V σ → NameSampleSpace → ℤ} (r : RegQ v _ ρ f) (ξ : ∀ j, c.Co j)
include r
theorem trW (δ : ∀ j, TaylorIndex₂ k V σ → WittJetRing v q j) (m : ∀ j y, δ j y ∈ JetFiltrationIdeal v q j (dw k false y)) : IsQuasiIsomorphism₂ (mJ fun j => tr ρ j (ξ j) (δ j)) ∧
    act (fun j => tr ρ j (ξ j) (δ j)) (cz q (nz v (dw k false) (c.sg ρ) f)) = cz q (nz v (dw k false) (c.sg ρ) f) :=
  act_sum r dl P.w (B := TaylorIndex₂ k V σ) 0 (fun _ _ => 0) (fun j y => single (ρ j y) (ξ j) (δ j y)) (fun j => Aff.ext (by simp [tr]) rfl) (.of_forall fun j y =>
    ⟨fun _ _ => ⟨zero_mul _, Matrix.zero_mul _⟩, .inr ⟨y, ρ j y, ξ j, 0, δ j y, Aff.ext (congrArg (1 + ·) (single_zero _ _).symm) rfl, m j y, .inl (zero_mem _)⟩⟩)
theorem trZ {n : ℕ} (b : ∀ᶠ j in c.UU, ((ξ j).2 : ℕ) < n) (u : ℕ → TaylorIndex₂ k V σ → ℤ) (e : ∀ j y ω, f j y ω + u j y * c.ξ j (ξ j) ω = f' j y ω) : IsQuasiIsomorphism₂ (mJ (iJ v q fun j => tr ρ j (ξ j) (u j))) ∧
    act (iJ v q fun j => tr ρ j (ξ j) (u j)) (cz q (nz v (dw k false) (c.sg ρ) f)) = cz q (nz v (dw k false) (c.sg ρ) f') := by
  have t : ∀ᶠ j in c.UU, ∀ y ω, ∑ z, (tr ρ j (ξ j) (u j)).b (ρ j y) z * c.ξ j z ω = u j y * c.ξ j (ξ j) ω := P.i.mono fun j i y ω => by simp [tr_row i]
  have w := act_int (q := q) r dl (fun j => tr ρ j (ξ j) (u j)) (.of_forall fun _ => tr_unit _ _ _) (P.adm b (t.mono fun _ r _ _ _ _ e => by rw [r, r, e]))
  have z : (fun j α => (tr ρ j (ξ j) (u j)).a (ρ j α)) = c.sg ρ := funext₃ fun _ _ _ => one_eq_pi_single
  rw [z] at w
  have := (c.pl v).S.par_congr (tight_jetPoint_family P.I (ι := WindowMonomialIndex v) (D := dw k false) (V := fun j s α => Rc.form j (Rc.node v j s) (c.sg ρ j α) + f' j α))
    (z' := fun j s => zq v j (dw k false) fun α => Rc.form j (Rc.node v j s) (c.sg ρ j α) + fun ω => f j α ω + ∑ z, (tr ρ j (ξ j) (u j)).b (ρ j α) z * c.ξ j z ω)
    (t.mono fun j t => by simp only [t, e])
  exact ⟨w.1, w.2.trans (congrArg (fun y => cz q (jetBlockAux v y)) this.symm)⟩
end
theorem move_nodes_eq (ξ : ∀ j, c.Co j) (g : ℕ → σ → PolynomialsIn V) {n : ℕ} (b : ∀ᶠ j in c.UU, ((ξ j).2 : ℕ) < n) (D : ∀ᶠ j in c.UU, ∀ p, (g j p).totalDegree * c.τ j ≤ c.κ j ^ c.E) :
    E.tp v a (fun j => tG ρ j (WittPointCoordinate v j) (ξ j) (g j)) (NodesInWittJets v ρ a (N.G + fun j ω p => c.ξ j (ξ j) ω • g j p)) = NodesInWittJets v ρ a N.G := by
  have t : IsSmallDegreeUnit fun j => tG ρ j (WittPointCoordinate v j) (ξ j) (g j) := (D.and c.τ_pos).mono fun j D => ⟨tr_unit ρ _ _, _, Nat.div_mul_le_self _ _, tr_fil ρ ((isFiltration_wittDegreeSubgroup _).1 (Nat.zero_le _) (isFiltration_wittDegreeSubgroup _).2.1)
    fun y => (isFiltration_wittDegreeSubgroup _).1 ((Nat.le_div_iff_mul_le D.2).2 (D.1 _)) (aeval_hasseDeriv_mem_filtration (isFiltration_wittDegreeSubgroup _) _ nodeCoordinate_mem_filtration_one _)⟩
  have R := fun s => P.R (fG (a₀ := a₀) (N.G + fun j ω p => c.ξ j (ξ j) ω • g j p) s) (P.adm b (.of_forall fun j _ _ _ e e' => congrArg Neg.neg
    (taylorInt_congr (by simp only [Pi.add_apply, e, e']) _ _)))
  refine P.eq ((P.tp t).2.2.2 (P.pL R)) (P.pL P.regular_at_nodes) fun s => ?_
  choose δ m e using fun j => translate_move_affine_identity (ρ := ρ) (φJ v q j (s j ·)) (WittPointCoordinate v j) (ηJ_mem (s j ·)) (blockInteger s j) (fun u => congrArg (· - _) (Int.cast_natCast _).symm) (ξ j) (g j)
  have w := P.trW (R s) ξ δ fun j y => jetIdeal_one_pow_le _ (m j y)
  have w' := P.trZ (R s) ξ (f' := fG N.G s) b (fun j y => aeval (blockInteger s j) (hd (mon y.2) (g j y.1))) fun j y ω =>
    (congrArg (-· + _) ((taylorCoeff_add _ _ _ _ _).trans (congrArg _ (taylorInt_smul _ _ _ _ _)))).trans (by rw [neg_add, neg_add_cancel_right]; rfl)
  have u := act_mul w.1 w'.1 (.of_forall fun _ => rfl)
  beta_reduce
  rw [act_swap (P.qT s) ((P.tp t).2.2.1 s) u.1 (P.qT s) (P.i.mono e), ← u.2, w.2, w'.2]
end Pt
theorem _root_.TranscendenceDegreeOne.E.nodes_of_register_and_names (r : RegisterStatement) (m : VariableNamesStatement) : NodesStatement := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [r k A dg 𝒮 𝒮₁, m k A dg 𝒮 𝒮₁] with C r m 𝕂 ℛ 𝒞 _ _ _ _ c e₁ e₂ e₃ e₄ V _ h σ _ N a₀ y o g
  have M := m 𝕂 ℛ 𝒞 c e₁ e₂ e₃ e₄ V h
  filter_upwards [(r 𝕂 ℛ 𝒞 c e₁ e₂ e₃ e₄).2, most_in, g.2.2] with v R I t _ ρ a q i H
  have P : Pt v ρ N a a₀ q (c.red v y) := ⟨⟨I, H, (R _ ρ 0 i adm0).qi⟩, M, i, o, fun f => R _ ρ f i, mod_red (c.g.r.D v) g.2.1, t⟩
  obtain ⟨η, p, u, e, s, l⟩ := P.lq
  obtain ⟨η', p', l'⟩ := inv_op (c.pl v).S P.jq
  have n : ∀ {ι} {X : JetModuleSystems.U.IntegerVariableFamily ι (TaylorIndex₂ k V σ)}, IntegerFamilyCondition v X → nrm (zp v (dw k false) X) = nrm y := fun x => by
    rw [← (c.red_sh v _).2.1, ← (I.ev_iso ((H.and c.τ_pos).mono fun _ h u => (Nat.le_mul_of_pos_right _ h.2).trans (h.1 u).2.2.2)).nrm_eq, P.ev,
      ← sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _), ← coneInner_self, ← coneInner_self, gram_limit_eq_sum_min I x h.s2_eq fun y => ⟨dl y, dl y⟩,
      gram_limit_eq_sum_min I (P.gd.hq I _) h.s2_eq fun y => ⟨dl y, dl y⟩]
  refine ⟨P.hb, ⟨(P.tp P.hT).2.1 _ P.mdL, l _ ▸ (((c.pl v).S.op_iso _ p).nrm_eq _).trans (n (P.hq₀ _ _ _)), (((c.pl v).S.cp_iso _).nrm_eq _).trans
    ((congrArg _ (congrFun l' _)).trans ((((c.pl v).S.op_iso _ p').nrm_eq _).trans (n (P.R _ adm0).hat)))⟩, fun J d => ⟨?_, ((newG I P.gd P.dep).and d).mono fun _ h _ _ =>
    (h.1 _ _ h.2).1⟩, P.box P.hb, fun g a b => P.rename_nodes_eq_self (ae_eq ((rename_eq_of_keeps a P.dep).mono fun j z => ⟨z ▸ ⟨_, (M.lo N).2 j⟩, z⟩)) (.of_forall fun j => funext₂ fun ω s =>
    (congrFun (b j s) _).symm.trans (congrArg _ ((g j).1.apply_symm_apply ω))), fun R f z => P.rename_nodes_eq_self (ae_of z ((M.wr N R f).mono fun j w =>
    have l : Loc _ := ⟨_, (M.lo N).2 j⟩; ⟨l.variableMap₅ _, l, w⟩)) (rename_eq_of_on_of_free (M.add N R R f f).1 P.fr), fun N' N'' d f f' z => ?_,
    fun ξ g ⟨_, b⟩ f D => (congrArg _ (P.add f)).trans (P.move_nodes_eq ξ g b D), P.pas⟩
  · have := ((newX I P.gd P.dep P.fr (fit_zero N).1).and d).mono fun j h u s => h.1 u (fun x => (tT ρ j s).a (ρ j x)) s _ h.2
    rw [add_zero] at this; exact this
  · obtain ⟨J, b, b'⟩ := fr_dep f.1
    have w : TE.Sub c (N'.I ⊓ J) N'.I := .of_forall fun _ => Finset.inter_subset_left
    refine (congrArg₂ _ ((P.add f).trans (l _)) ((P.add f').trans (l _))).trans ((((c.pl v).S.op_iso _ p).cone_inner_map_map _ _).trans (offX I (J := N'.I ⊓ J)
      ((newX I P.gd P.dep P.fr f'.1).mono fun _ h _ => (h _ _ _ ∅ (by simp)).imp fun _ => And.left) (by simpa using (M.gd N' 0 (fit_zero N')).1)
      (Eventually.mono b fun j b => dep_inter ((M.lo N').2 j) b) (fr_mono (z N' (by simp)) w) (fr_of P.dep (namesDisjoint_mono (namesDisjoint_symm b') (.of_forall fun _ => Finset.inter_subset_right)))
      (fr_of (.of_forall (M.lo N'').2) (namesDisjoint_mono (namesDisjoint_symm d) w))))

end TranscendenceDegreeOne.E.NodeJetData
