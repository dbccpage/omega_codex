import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.TopCycleFamily
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.ShearQuasiIsomorphism
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.Group
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.TermwisePairing
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.RationalClass
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
variable {la : (Af K)ˣ → R} {a : GA K n × GA K 1} {H : Hyp n R X S} {Γ : Subgroup (AmalgamFibre.grp X S a)} (κ : X.KroneckerData R)
attribute [-simp] Subgroup.coe_subtype
namespace Main

theorem ez_cons_singleton_eq_map {I J : Type} (c : List (I × J) → W) (i t j) : ez c (i :: t) [j] = c ((i :: t).map (·, j)) := by
  induction t generalizing c i <;> rw [ez] <;> simp [*]

theorem isMap_rat : (schwartzZetaFibre n R X S).IsMap (boundedZetaFibre n R X S) id id (ratPts n X S).indicator := by
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => Set.indicator_add' .., fun r x _ => Set.indicator_const_smul _ r x⟩, fun γ _ _ x _ => funext fun z => ?_, fun s _ x => ?_, fun s _ x _ => ?_⟩
  · have k (γ z) : z ∈ ratPts n X S → latticeMatrixPermAction n X S γ z ∈ ratPts n X S := fun ⟨δ, e⟩ => ⟨δ * γ⁻¹, by simp [latticeMatrixPermAction_apply, e]⟩
    exact if_congr ⟨k γ⁻¹ z, fun m => by simpa using k γ _ m⟩ rfl rfl
  · rw [List.map_id]; dsimp only [schwartzZetaFibre, boundedZetaFibre, Fib.sys]; split_ifs
    exacts [fun m => bdd_mono (schwartzOn_le_bddOn m) (by simp +contextual), by simp +contextual]
  · rw [List.map_id]; dsimp only [schwartzZetaFibre, boundedZetaFibre, Fib.sys]; split_ifs <;> simp +contextual

variable [NeZero n]

theorem ratPts_rowCapMap_eq_cap_ratCap (lev : IsLev p S) (x) : Sys.map _ (boundedZetaFibre n R X S) id (ratPts n X S).indicator (Sys.map _ (schwartzZetaFibre n R X S) (·.1.1) id (rowCapMap n S κ x)) =
    Sys.cap _ (boundedZetaFibre n R X S) (·.1.1) (deg K * n) (ratCap S κ) (incl n R X S x) := by
  refine Sys.Ch.ind' (by simp only [map_zero]) (fun r ne x m => ?_) (fun x y a b => by simp only [map_add, a, b]) x
  have C := Dat.isCocycle_cov (isCocycle_rowCap (n := n) (S := S) κ) fun _ m => m
  rw [rowCapMap, C.cap_of isValidActionData_small.valid_cov flat_system_ok.valid_cov m, incl, isMap_incl.map_of m,
    (isCocycle_ratCap κ).cap_of big_system_ok.valid_cov (valid_soft (soft_bdd lev default)) (isMap_incl.sub r ne x m), List.length_map, ← List.map_take, ← List.map_drop]
  obtain z | ⟨ne, l⟩ := CapAux.faces (deg K * n) r
  · simp only [z, List.map_nil, Sys.of_nil, map_zero]
  have k := C.mem_take flat_system_ok.valid_cov m ne (List.Subset.refl _) l
  rw [isMap_prj.map_of k, isMap_rat.map_of (isMap_prj.sub _ (mt List.map_eq_nil_iff.1 ne) _ k)]
  simp only [List.map_map]
  refine congrArg _ (funext fun z => ?_)
  generalize r.drop _ = t
  by_cases e : z ∈ ratPts n X S <;> simp [ratCap, rowCap, e, Function.comp_def, up, rowVertex]
  rfl

theorem zfam_eq_cls_indicator_ratPts (lev : IsLev p S) (hl : IsClassFn S la) (v : (H.base a Γ).Valid) (j) :
    Sys.map _ (boundedZetaFibre n R X S) id (ratPts n X S).indicator (Sys.map _ (schwartzZetaFibre n R X S) (·.1.1) id (zetaCycleFamily X S la a [j])) =
      (fib K n n).cls (X.fund n n) (zl X S j.1) (Sys.of _) ((ratPts n X S).indicator (zetaCorrespondence₃ X S a.1 la)) := by
  rw [← LinearMap.comp_apply, map_zfam_eq_pull lev hl v _ fun r x => (boundedZetaFibre n R X S).of (r.map (·.1.1)) ((ratPts n X S).indicator x)]
  swap
  · intro r x m
    rw [LinearMap.comp_apply, isMap_prj.map_of m, isMap_rat.map_of (by rwa [← sub_flat]), List.map_id, id]
  simp only [Fib.pull, List.length_singleton, Finset.sum_range_one, zero_add, Nat.sub_self, mul_zero, pow_zero, one_smul, List.drop_zero, Fib.cls]
  refine congrArg (fib K n n).sum ?_
  ext (_ | ⟨i, t⟩)
  · simp
  simp only [ez_cons_singleton_eq_map, List.map_map, Function.comp_def, toFlat, List.map_id']
  exact congrArg _ (funext fun z => by by_cases e : z ∈ ratPts n X S <;> simp [e])

theorem top_class (lev : IsLev p S) (hl : IsClassFn S la) (v : (H.base a Γ).Valid) (u : ℤ) (j : SubspaceFlagVertex K n × SubspaceFlagVertex K 1) {x y}
    (m : x ∈ DifferentialGrading.X (dimX K n + (deg K * n : ℕ))) (cl : d x = 0) (e : Sys.cap _ (boundedZetaFibre n R X S) (·.1.1) (deg K * n) (ratCap S κ) (incl n R X S x) =
      u • (fib K n n).cls (X.fund n n) (zl X S j.1) (Sys.of _) ((ratPts n X S).indicator (zetaCorrespondence₃ X S a.1 la)) + d y)
    (k : zetaCycleFamily X S la a [j] ∈ DifferentialGrading.X (dimX K n)) : ∃ z, d z = rowCapMap n S κ x - u • zetaCycleFamily X S la a [j] := by
  have C : IsHom _ (rowCapMap n S κ) := (Dat.isCocycle_cov (isCocycle_rowCap (n := n) (S := S) κ) fun _ m => m).isHom isValidActionData_small.valid_cov flat_system_ok.valid_cov
  have E := isEquiv_prj (n := n) (R := R) (X := X) lev
  have c : d (rowCapMap n S κ x - u • zetaCycleFamily X S la a [j]) = 0 := by
    rw [map_sub, C.comm, cl, map_zsmul, d_zfam_eq_cob lev hl v]; simp [ArtinSoluble.Z.K.cob_cons, zetaCycleFamily]
  have l := C.deg m
  rw [add_neg_cancel_right] at l
  have l' := E.deg (sub_mem l (zsmul_mem k u))
  rw [add_zero] at l'
  refine (bounds_of_rat lev l' (by rw [E.comm, c, map_zero]) ⟨y, ?_⟩).elim fun z => E.qis.inj _ z c
  rw [map_sub, map_sub, ratPts_rowCapMap_eq_cap_ratCap κ lev, e, map_zsmul, map_zsmul, zfam_eq_cls_indicator_ratPts lev hl v, add_sub_cancel_left]

theorem pair_prod (h : H.Ok 1) {g : ℕ} (hg : g + 1 = dimX K n + deg K * n) : ∃ (u : ℤˣ) (b : _), ((small n R X).site X).IsCochain b ∧
    ∀ f ∈ coef S (cong p K n) H.π, ∀ k : ℕ, ∀ x ∈ DifferentialGrading.X (k + g : ℤ), (big n R X).pair H (g + 1) (bigKer κ) f (incl n R X S x) =
      (u : ℤ) • (flat n R X).pair H (dimX K n) (fun r => kernel κ n n (r.map (pairUp ·.1))) f (rowCapMap n S κ x) +
        (-1 : ℤ) ^ k • (d ((small n R X).pair H g b f x) - (small n R X).pair H g b f (d x)) := by
  obtain ⟨u, b, hb, e⟩ := bigKer_prod n H.W κ
  refine ⟨u, b, hb, fun f hf k x m => ?_⟩
  induction m using AddSubgroup.closure_induction with
  | zero => simp only [map_zero, sub_self, smul_zero, add_zero]
  | add x y _ _ a b => simp only [map_add, a, b]; module
  | neg x _ a => simp only [map_neg, a]; module
  | mem _ m =>
  obtain ⟨r, x, m, l, rfl⟩ := m
  by_cases z : x ∈ ((small n R X).cov X S).null r
  · simp only [Sys.of_null z, map_zero, sub_self, smul_zero, add_zero]
  obtain ⟨⟨-, al⟩, s⟩ := ((Dat.mem_sub (X := X)).1 m).resolve_left fun k => z (k ▸ zero_mem _)
  replace al := al.resolve_left fun b => z fun _ k => (k.1 b).elim
  have C := Dat.isCocycle_cov (isCocycle_rowCap (n := n) (S := S) κ) fun _ m => m
  have hz := (isCocycle_flat (isKernel κ n n)).1
  have pos : 0 < dimX K n := Nat.mul_pos (Nat.mul_pos Fintype.card_pos (NeZero.pos n)) (NeZero.pos n)
  have m' := C.mem_take (n := r.length - deg K * n) (k := r.length - (deg K * n + 1)) flat_system_ok.valid_cov m
    (List.ne_nil_of_length_pos (by rw [List.length_take]; omega)) (List.Subset.refl _) (by rw [List.length_drop]; omega)
  rw [incl, isMap_incl.map_of m, big_system_ok.pair_of (x := id x) h _ (isCocycle_bigKer κ).1 hf ((sub_up (R := R) (X := X) (S := S) r).ge m), rowCapMap, C.cap_of isValidActionData_small.valid_cov flat_system_ok.valid_cov m,
    flat_system_ok.pair_of h _ hz hf m', Dat.pair, (isValidActionData_small.isCap' h g hb hf).cap_d isValidActionData_small.valid_cov X.valid_sys m, sub_sub_cancel]
  have l₁ : r.length - (g + 1) = k := by omega
  have l₂ : r.length - deg K * n = k + dimX K n := by omega
  have l₃ : (r.take (k + dimX K n)).length = k + dimX K n := List.length_take_of_le (by omega)
  simp only [List.length_map, l₁, l₂, l₃, ← List.map_take, ← List.map_drop, Nat.add_sub_cancel, List.take_take, Nat.min_add_right_self, List.map_map, Function.comp_def,
    up_fst, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  obtain _ | k := k
  · simp only [List.take_zero, List.map_nil, Sys.of_nil, smul_zero, add_zero]
  rw [← Int.cast_smul_eq_zsmul R, ← (H.low.isCo_of.lin _).comb _ (flat_system_ok.push_mem h hz hf (Dat.isSch (X := X) m') _) (ArtinSoluble.Z.K.cob_mem fun t _ _ => isValidActionData_small.push_mem h hb hf s t)]
  rw [show r.length - (g + 1 + 1) = k by omega, show k + 1 + dimX K n - (dimX K n + 1) = k by omega, show r.length - (deg K * n + 1) = k + dimX K n by omega,
    List.drop_take, show k + 1 + dimX K n - k = dimX K n + 1 by omega, ← List.drop_drop]
  replace al := isValidActionData_small.anti (List.map_subset _ (r.drop_subset k)) al
  generalize r.drop k = t at al ⊢
  refine congrArg _ (funext fun a₁ => ?_)
  rw [Pi.add_apply, isValidActionData_small.cob_push al, Pi.smul_apply, Int.cast_smul_eq_zsmul]
  refine (if_pos (by rw [small_allowed] at al; rw [List.map_map] at al ⊢; exact al)).trans ((e t al _ (isValidActionData_small.isSchwartz_smul_zone h hf s a₁)).trans ?_)
  replace al := isValidActionData_small.anti (List.map_subset _ (t.drop_subset (dimX K n))) al
  rw [Dat.push, if_pos (show (flat n R X).allowed _ from trivial), List.map_map]
  refine congrArg (fun F => (u : ℤ) • integ _ F + _) (funext fun y => ?_)
  rw [rowCap, if_pos al]
  refine integ_map ((κ.cocycle _).dist _ ?_) ((s.precomp (Function.LeftInverse.isClosedEmbedding (f := fun z : AdelicLatticeSpace p n S × MatrixRowPair n K => z.2.2) (g := fun w => (a₁, y, w))
    (fun _ => rfl) (by fun_prop) (by fun_prop))).mono (Set.subset_univ _)) (LinearMap.toSpanSingleton R _ (zone H f (a₁, y)))
  simp only [small_allowed, Allowed, AtEnd, List.forall_mem_map] at al
  refine List.forall_mem_map.2 fun i a => List.forall_mem_map.2 fun j b => (al i a j b).imp ?_ ?_ <;> rintro (⟨-, e⟩ | e)
  exacts [by simp [rowVertex, e], by simp [rowVertex, e j b], by simp [rowVertex, e], by simp [rowVertex, e j b]]

theorem isCo_pair {G E T : Type} [Group G] [TopologicalSpace T] [T2Space T] {D : Dat n K R G E T} {o : D.Ok X} (h : H.Ok 1) (g) {c} (hc : (D.site X).IsCochain c)
    {φ e k F} (hF : (o.loc (act := (H.base a Γ).act) S φ e).IsFam k F) (hφ : ∀ γ, (D.q (φ γ)).2 = γ.1.1.m.1) :
    (H.base a Γ).IsCo fun s f => D.pair H g c f (F s) := by
  refine ⟨fun _ => by rw [hF.nil, map_zero], fun s => .of_comb fun r f m f' m' => by rw [o.pair_comb h g hc m.1 r m'.1]; rfl,
    fun s f m z => o.pair_null h g hc m.1 z (hF.mem s), fun γ s f m _ => ?_⟩
  rw [hF.eqv]
  refine Sys.Ch.ind (fun r x k => ?_) (fun x y a b => by simp only [map_add, a, b]) (F s)
  rw [← o.pair_move h g hc m.1 (φ γ) k, hφ]
  exact congrArg _ (o.deck_of (φ γ) r x)

variable (Γ) in
def toSmall : Γ →* AmalgamFibre.Aff n K × GeneralLinearOver K n := ⟨⟨fun g => (⟨0, 1, g.1.1.m.2⟩, g.1.1.m.1), rfl⟩, fun _ _ => Prod.ext (by ext1 <;> simp) rfl⟩

theorem families (h : H.Ok 1) : ∃ u : ℤˣ, ∀ a Γ ζ, AmalgamFibre.IsCycles (R := R) X S 1 a Γ (deg K * n : ℕ) ζ → ∀ la : (Af K)ˣ → R, IsClassFn S la →
    (∀ j a₁, AmalgamFibre.SubLat S a₁ a.1 → Sys.desc _ (AmalgamFibre.val S (a₁, a.2) κ) (ζ [j]) = la (X.cls (part Sᶜ (a₁ / a.1)))) →
    ∃ F H₁ H₂, (isValidActionData_small.loc (act := (H.base a Γ).act) S (toSmall Γ) fun _ _ => rfl).IsFam (dimX K n + (deg K * n : ℕ)) F ∧
      (big_system_ok.loc (act := (H.base a Γ).act) S (Grp.ofSmall.comp (toSmall Γ)) fun _ _ => rfl).IsFam (dimX K n + (deg K * n : ℕ) + 1) H₁ ∧
      (flat_system_ok.loc (act := (H.base a Γ).act) S ((small n R X).q.comp (toSmall Γ)) fun _ _ => rfl).IsFam (dimX K n + 1) H₂ ∧ ∀ s, d (F s) = cob F s ∧
      amalgamPullback R X S a true (ζ s) = incl n R X S (F s) + d (H₁ s) + cob H₁ s ∧ (u : ℤ) • zetaCycleFamily X S la a s = rowCapMap n S κ (F s) + d (H₂ s) + cob H₂ s := by
  obtain ⟨u, hu⟩ := ratCap_pull n κ h.lev h.nil
  refine ⟨u, fun a Γ ζ hζ la hl val => ?_⟩
  have v := (H.isHom_sweep 1 a h.lev hζ).1
  have P := isHom_amalgamPullback (X := X) a true h.lev h.nil
  have Z := isFam_zfam_of_hom_eq h.lev hl v ((small n R X).q.comp (toSmall Γ)) (fun _ => rfl) fun _ _ => rfl
  have E := isEquiv_prj (n := n) (R := R) (X := X) h.lev
  have so := isSoft_schwartzOn_zl (n := n) (R := R) (X := X) h.lev default
  refine zigzag (valid_points v) (isMor_incl (toSmall Γ) _) (isMor_rowCapMap (toSmall Γ) _ κ) (quasiIso_incl h.lev h.nil)
    (fun k l => (E.qis.exactAt_iff E.1 flat_system_ok.valid_cov.isDifferentialGraded₂ (valid_soft so).isDifferentialGraded₂ k).2 ((X.isFund n n).exactAt so (by omega)))
    (F₁ := fun s => amalgamPullback R X S a true (ζ s)) (F₂ := fun s => (u : ℤ) • zetaCycleFamily X S la a s)
    ⟨by rw [hζ.nil, map_zero], fun s => by rw [← add_assoc, add_right_comm]; exact P.deg (hζ.deg s), fun s => amalgamPullback_mem_above a true h.lev h.nil (hζ.mem s), fun g s => ?_⟩
    ⟨by rw [Z.nil, smul_zero], fun s => zsmul_mem (Z.deg s) _, fun s => zsmul_mem (Z.mem s) _, fun g s => by rw [Z.eqv, map_zsmul]⟩
    (fun s => by rw [P.comm, hζ.closed, ArtinSoluble.Z.K.map_cob]) (fun s => by rw [map_zsmul, d_zfam_eq_cob h.lev hl v, ArtinSoluble.Z.K.cob_smul]) fun j x y m cl e => ?_
  · refine (congrArg _ (hζ.eqv g g.2 s)).trans ?_
    rw [amalgamPullback_deck a true h.lev h.nil, show Grp.ofMirror (1, g.1.1) = Grp.ofSmall (toSmall Γ g) from Grp.ext rfl rfl (hζ.levi g g.2) rfl]
    rfl
  have c : d (ζ [j]) = 0 := by simp [hζ.closed, ArtinSoluble.Z.K.cob_cons, hζ.nil]
  obtain ⟨z, ez⟩ := hu a j.1 (ζ [j]) la (by simpa using hζ.deg [j]) c hl (val j)
  obtain ⟨w, ew⟩ := (amalgamPullback_homotopic a h.lev h.nil).cycle c
  have C := (isCocycle_ratCap (n := n) κ).isHom big_system_ok.valid_cov (valid_soft (soft_bdd h.lev default))
  refine top_class κ h.lev hl v u j (y := z + Sys.cap _ (boundedZetaFibre n R X S) (·.1.1) (deg K * n) (ratCap S κ) (w + y)) m cl ?_ (by simpa using Z.deg [j])
  simp only [e, ew, map_add, ez, C.comm, add_assoc]

theorem sweep (h : H.Ok 1) : ∃ u : ℤˣ, ∀ a Γ ζ, AmalgamFibre.IsCycles (R := R) X S 1 a Γ (deg K * n : ℕ) ζ → ∀ la : (Af K)ˣ → R, IsClassFn S la →
    (∀ j a₁, AmalgamFibre.SubLat S a₁ a.1 → Sys.desc _ (AmalgamFibre.val S (a₁, a.2) κ) (ζ [j]) = la (X.cls (part Sᶜ (a₁ / a.1)))) →
    Htpy R 0 (H.theta (kernel κ _ _) ∘ₗ H.mirrorChainMap 1 a .univ _ ∘ₗ H.sweep 1 a .univ Γ ζ)
      (((u : ℤ) • X.zeta S (kernel κ n n) la H.low) ∘ₗ (H.base a Γ).map H.low Prod.fst id) := by
  obtain ⟨g, hg⟩ : ∃ g, g + 1 = dimX K n + deg K * n := Nat.exists_add_one_eq.2 (Nat.add_pos_right _ (Nat.mul_pos Fintype.card_pos (NeZero.pos n)))
  have eg : deg K * n * (n + 1) = g + 1 := hg.symm
  obtain ⟨u, hu⟩ := families κ h
  obtain ⟨w, b, hb, pr⟩ := pair_prod κ h hg
  refine ⟨w * u, fun a Γ ζ hζ la hl val => ?_⟩
  obtain ⟨F, H₁, H₂, h₀, h₁, h₂, e⟩ := hu a Γ ζ hζ la hl val
  clear hu val
  have v := (H.isHom_sweep 1 a h.lev hζ).1
  have c₁ := isCocycle_bigKer (n := n) κ
  have c₂ := isCocycle_flat (isKernel κ n n)
  rw [eg] at c₁
  have co := ((isCo_pair h (g + 1) c₁.1 h₁ fun _ => rfl).add (.byLength fun k => (isCo_pair h g hb h₀ fun _ => rfl).zsmul ((-1) ^ k))).sub
    ((isCo_pair h (dimX K n) c₂.1 h₂ fun _ => rfl).zsmul w)
  have cast {N : Type} [AddCommGroup N] [DifferentialGrading N] {x : N} {a b} (m : x ∈ DifferentialGrading.X a) (e : a = b) : x ∈ DifferentialGrading.X b := e ▸ m
  have M : (H.base a Γ).IsMap H.low (·.1.1.m.1) Prod.fst id := ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m.1, fun _ _ _ _ m => m⟩
  refine Sys.htpy_of_gen _ (fun s f m => (congrArg (· ∈ _) (co.desc_of m)).mpr ?_) fun s _ f m => ?_
  · exact sub_mem (add_mem (cast ((big_system_ok.isHom_pair h _ m.1 c₁).deg (h₁.deg s)) (by omega))
      (zsmul_mem (cast ((isValidActionData_small.isCap' h g hb m.1).deg isValidActionData_small.valid_cov X.valid_sys (h₀.deg s)) (by omega)) _))
      (zsmul_mem (cast ((flat_system_ok.isHom_pair h _ m.1 c₂).deg (h₂.deg s)) (by omega)) _)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  rw [co.desc_of m, co.desc_d v m, M.map_of m, id, zeta_strict h.lev hl v h (isKernel κ n n) m, Hyp.sweep, (ParabolicAmalgam.isCo_sweep hζ.nil hζ.mem hζ.eqv).desc_of m, theta_strict κ h m, eg,
    Units.val_mul, mul_smul, ← map_zsmul _ (u : ℤ), (e s).2.1, (e s).2.2]
  simp only [map_add, map_sub, map_zsmul, pr f m.1 s.length _ (cast (h₀.deg s) (by omega)), (e s).1, ArtinSoluble.Z.K.map_cob, (big_system_ok.isHom_pair h _ m.1 c₁).comm,
    (flat_system_ok.isHom_pair h _ m.1 c₂).comm, ArtinSoluble.Z.K.cob_add, ArtinSoluble.Z.K.cob_sub, ArtinSoluble.Z.K.cob_smul, Shuffle.cob_sign]
  module

end ArtinAllFields.Zeta.DualThetaLift.Main
