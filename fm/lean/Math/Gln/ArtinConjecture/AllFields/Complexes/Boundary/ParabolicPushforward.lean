import Gln.ArtinConjecture.AllFields.Complexes.Boundary.CoefficientSystems
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.AdelicParabolic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FlagsOfPairs
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
noncomputable section
open scoped Classical
namespace ArtinAllFields.Bd
open Matrix Module Ch ArtinAllFields.Cx Lc Md Topology
open Kron (IsTest IsDist)
open Zeta (lat inc Hyp)
variable {p n g : ℕ} [Fact p.Prime] [NeZero n] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {b : Bool} {S S' : Set (Pl K)} {A : Set (Pos K)} {Ψ : ParabolicCoefficientSystem n K R b W} {c c' : Ker (n + 1) (n + 1) K R} {la : (Af K)ˣ → R}
  {s : List (SubspaceFlagVertex K (n + 1))} {r t : List (FibreVertex₂ K (n + 1) × SubspaceFlagVertex K (n + 1))}
  {x : Pt (n + 1) (n + 1) K → W} {V : Submodule R (GA K (n + 1) → W)}

variable (X S' A Ψ) in
structure IsPar : Prop where
  lev : IsLev p S'
  nil : IsNilpotent (p : R)
  supp : X.IsSupp S' A
  valid : Ψ.Valid
  act : Ψ.act = (·.1 • ·)
  ρ : Ψ.ρ = fun γ f a => f ((X.emb γ.1)⁻¹ * a)
  sub : ∀ s, Ψ.sub s = if Shares s (endSub n K b) then Ψ.sub [] else ⊥
  null : ∀ s, s ≠ [] → Shares s (endSub n K b) → ∀ f ∈ Ψ.sub [], f ∈ Ψ.null s ↔ ∀ a ∈ X.alive A s, f a = 0
  left : ∀ f ∈ Ψ.sub [], ∀ t ∈ adelicParabolic₂ n X b, (fun a => f (t * a)) ∈ Ψ.sub []
  cut : ∀ f ∈ Ψ.sub [], ∀ x, onLat p S' x f ∈ Ψ.sub []
  exists_ext : ∃ D ≥ adelicParabolic₂ n X b, ∀ f ∈ Ψ.sub [], ∃ f' ∈ coef S' (cong p K _) (⊤ : Submodule R _), f = fun a => if part S' a ∈ D then f' a else 0

namespace Md

theorem onTri_apply (z) : onTri R X b x z = if z.2 ∈ tri n X b then x z else 0 := rfl

theorem shares_sub {G L I : Type} [Preorder L] {f : I → Vx G L} {F} {r t : List I} (h : Shares (r.map f) F) (le : t ⊆ r) : Shares (t.map f) F :=
  fun v m => h v (List.map_subset f le m)

theorem supp_mono (le : t ⊆ r) : (X.site _ _ R).supp (t.map pairUp) ⊆ (X.site _ _ R).supp (r.map pairUp) := fun _ h F k => h F (shares_sub k le)

theorem shares_forget {F} (h : Shares (r.map pairUp) F) : Shares (r.map forget) F.1 :=
  List.forall_mem_map.2 fun v m => ⟨_, (h _ (List.mem_map_of_mem m)).1, rfl⟩

theorem mvMat_tri (γ δ : par (endSub n K b)) {y} : X.mvMat (γ.1, δ.1) y ∈ tri n X b ↔ y ∈ tri n X b := by
  have k (γ δ : par (endSub n K b)) {y} (h : y ∈ tri n X b) : X.mvMat (γ.1, δ.1) y ∈ tri n X b := by
    have := Tr.stable_move X (γ.1, δ.1) _ y h
    rwa [show CoordSubspace.move γ.1 (endSub n K b) = _ from γ.2, show CoordSubspace.move δ.1 (endSub n K b) = _ from δ.2] at this
  exact ⟨fun h => (Tr.mvHomeo X (γ.1, δ.1)).symm_apply_apply y ▸ k γ⁻¹ δ⁻¹ h, k γ δ⟩

theorem mem_parabolicCorrespondence_sub : x ∈ (parabolicCorrespondence X b Ψ).sub r ↔
    x = 0 ∨ Shares (r.map pairUp) (endSub n K b, endSub n K b) ∧ ∃ x' ∈ schwartzTensor _ (Ψ.sub []), onTri R X b x' = x := by
  simp only [parabolicCorrespondence, ← Submodule.mem_map]
  split_ifs with h
  · exact ⟨fun m => .inr ⟨h, m⟩, (·.elim (· ▸ zero_mem _) And.right)⟩
  · simp [h]

theorem onTri_mem (sh : Shares (r.map pairUp) (endSub n K b, endSub n K b)) {F : Mat K _ _ → GA K _ → W} (s : IsSch .univ F)
    (e : ∀ y ∈ tri n X b, F y = fun a => x (a, y)) (m : x ∈ slices (tri n X b) (Ψ.sub [])) : onTri R X b x ∈ (parabolicCorrespondence X b Ψ).sub r := by
  refine mem_parabolicCorrespondence_sub.2 (.inr ⟨sh, fun z => (if F z.2 ∈ Ψ.sub [] then F z.2 else 0) z.1,
    mem_schwartzTensor.2 ⟨s.comp (fun f => if f ∈ Ψ.sub [] then f else 0) (ite_self _), fun y => ?_⟩, funext fun z => ?_⟩)
  · dsimp only; split_ifs with h; exacts [h, Submodule.zero_mem _]
  · exact if_ctx_congr .rfl (fun h => by rw [e _ h, if_pos (m _ h)]) fun _ => rfl

theorem pairUp_act (γ) : (r.map ((parabolicCorrespondence X b Ψ).act γ)).map pairUp = (r.map pairUp).map (Tr.movePairVertex (γ.1.1, γ.2.1)) := by
  simp only [List.map_map]; exact List.map_congr_left fun v _ => Tr.pairUp_act (γ.1.1, γ.2.1) _ _

theorem shares_mv (γ δ : par (endSub n K b)) {u} (h : Shares u (endSub n K b, endSub n K b)) :
    Shares (u.map (Tr.movePairVertex (γ.1, δ.1))) (endSub n K b, endSub n K b) := List.forall_mem_map.2 fun v m => ⟨_, h v m, Prod.ext γ.2 δ.2⟩

theorem ρ_onTri (γ) : (parabolicCorrespondence X b Ψ).ρ γ (onTri R X b x) = onTri R X b ((parabolicCorrespondence X b Ψ).ρ γ x) :=
  funext fun z => (smul_ite_zero ..).trans (if_congr (mvMat_tri γ.1⁻¹ γ.2⁻¹) rfl rfl)

theorem integ_zero' (odd : p ≠ 2) (nil : IsNilpotent (p : R)) {Y : Type} (μ : Set Y → R) : (integ μ fun _ => (0 : W)) = 0 := by
  obtain ⟨k, e⟩ := (Fact.out : p.Prime).odd_of_ne_two odd
  have two : IsUnit (2 : R) := isUnit_of_dvd_unit ⟨k, by simp [e]⟩ nil.isUnit_sub_one
  rw [← two.smul_eq_zero, two_smul, add_eq_zero_iff_eq_neg, integ, ← finsum_neg_distrib, ← finsum_comp_equiv (Equiv.neg W)]
  simp [Set.preimage, eq_comm]

theorem parPush_zero (nil : IsNilpotent (p : R)) : parPush X b c r (0 : Pt (n + 1) (n + 1) K → W) = 0 := funext fun _ => integ_zero' X.odd nil _

theorem par_cochain (h : (X.site _ _ R).IsCochain c) : (parSite n R X b).IsCochain c :=
  ⟨h.nil, fun s _ => h.dist s trivial, fun s U _ => h.supp s U trivial, fun g m s U _ => h.sym g (Set.image_subset_range _ _ m) s U trivial⟩

theorem par_cocycle (h : X.IsKernel c) : (parSite n R X b).IsCocycle (dimX K (n + 1)) c := ⟨par_cochain h.1, h.deg, fun s U _ => h.closed s U trivial⟩

theorem integ_mem_of_supp {Y : Type} [TopologicalSpace Y] {μ : Set Y → R} {Z} (su : ∀ U, IsTest .univ U → Disjoint U Z → μ U = 0) {F : Y → W}
    (s : IsSch .univ F) {M : Submodule R W} (m : ∀ y ∈ Z, F y ∈ M) : integ μ F ∈ M := by
  refine finsum_induction (· ∈ M) M.zero_mem (fun _ _ => M.add_mem) fun w => ?_
  by_cases h : w ∈ M
  · exact M.smul_mem _ h
  · rw [su _ (s.fibre (w := w) fun e => h (e ▸ M.zero_mem)) (Set.disjoint_left.2 fun y (e : F y = w) z => h (e ▸ m y z))]; simp

variable (hc : (parSite n R X b).IsCochain c) (sh : Shares (r.map pairUp) (endSub n K b, endSub n K b)) (m : x ∈ schwartzTensor _ V)
include hc sh m

theorem parPush_onTri : parPush X b c r (onTri R X b x) = push c r x := funext fun a =>
  integ_onClosed (hc.dist _ sh) (fun U t d => hc.supp _ U sh t (d.mono_right fun _ h => h _ sh)) (isSch_section_of_mem_tests m a) fun _ h => (if_pos h).symm

theorem parPush_eq : parPush X b c r (onTri R X b x) = integ (c (r.map pairUp)) fun y a => x (a, y) :=
  (parPush_onTri hc sh m).trans (funext fun a => integ_map (hc.dist _ sh) (mem_schwartzTensor.1 m).1 (.proj a))

theorem cob_parPush : cob (parPush X b c · (onTri R X b x)) r = integ (fun U => cob (c · U) (r.map pairUp)) fun y a => x (a, y) := by
  rw [integ_cob (fun t le => hc.dist t fun v k => sh v (le k)) (mem_schwartzTensor.1 m).1, ArtinSoluble.Z.K.cob_map]
  exact ArtinSoluble.Z.K.cob_congr fun t le _ => parPush_eq hc (shares_sub sh le) m

end Md

namespace IsPar
variable (h : IsPar X S' A Ψ)
include h

theorem mem_sub {f} : f ∈ Ψ.sub s ↔ f = 0 ∨ Shares s (endSub n K b) ∧ f ∈ Ψ.sub [] := by rw [h.sub s]; split_ifs with k <;> simp +contextual [k]
theorem mem_nil {f} (m : f ∈ Ψ.sub s) : f ∈ Ψ.sub [] := (h.mem_sub.1 m).elim (· ▸ zero_mem _) And.right

theorem forget_act (γ v) : forget ((parabolicCorrespondence X b Ψ).act γ v) = Ψ.act γ.1 (forget v) := by rw [h.act]; exact Tr.forget_act γ.1.1 v.1 v.2 (γ.2.1 • v.2)

theorem slice_act (γ y) : (fun a => (parabolicCorrespondence X b Ψ).ρ γ x (a, y)) =
    X.orientationGenerator R (X.emb γ.1.1) (X.emb γ.2.1) • Ψ.ρ γ.1 fun a => x (a, X.mvMat (γ.1.1, γ.2.1)⁻¹ y) := by simp only [h.ρ, ← map_inv]; rfl

theorem parabolicCorrespondence_act_mem_tests (γ) (m : x ∈ schwartzTensor _ (Ψ.sub [])) : (parabolicCorrespondence X b Ψ).ρ γ x ∈ schwartzTensor _ (Ψ.sub []) := by
  rw [mem_schwartzTensor] at m ⊢
  refine ⟨(m.1.precomp (Tr.mvHomeo X (γ.1.1, γ.2.1)⁻¹).isClosedEmbedding).comp
    (fun f a => X.orientationGenerator R (X.emb γ.1.1) (X.emb γ.2.1) • f (X.emb γ.1.1⁻¹ * a)) (by ext; simp), fun y => ?_⟩
  rw [h.slice_act]; exact Submodule.smul_mem _ _ (h.valid.sub_act γ.1 [] _ (m.2 _))

theorem parabolicCorrespondence_valid₂ : (parabolicCorrespondence X b Ψ).Valid where
  act_one v := Prod.ext (one_smul (GeneralLinearOver K _) v.1) (one_smul (GeneralLinearOver K _) v.2)
  act_mul γ δ v := Prod.ext (mul_smul γ.1.1 δ.1.1 v.1) (mul_smul γ.2.1 δ.2.1 v.2)
  free γ v e := Prod.ext (Subtype.ext (mul_eq_right.1 congr($(e).1.g))) (Subtype.ext (mul_eq_right.1 congr($(e).2.g)))
  lin γ := ⟨fun _ _ => funext fun _ => smul_add _ _ _, fun r x => funext fun _ => smul_comm _ r (x _)⟩
  ρ_one x := by simp [parabolicCorrespondence, -Prod.inv_mk, Prod.mk_one_one, Side.orientationGenerator, Tr.mv_one]
  ρ_mul γ δ x := by
    have := (Tr.isShape X (R := R)).mul (γ.1.1, γ.2.1) (δ.1.1, δ.2.1)
    simp only [Side.shape, Prod.mk_mul_mk] at this
    simp only [parabolicCorrespondence, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, ← Prod.mk_mul_mk, this, _root_.mul_inv_rev, Tr.mv_mul, mul_smul]
  sub_anti t s _ le x m := mem_parabolicCorrespondence_sub.2 ((mem_parabolicCorrespondence_sub.1 m).imp_right (And.imp_left (shares_sub · le)))
  null_anti t s ne le x m y hy := h.valid.null_anti (by simpa) (List.map_subset _ le) (m y (supp_mono le hy))
  sub_act γ r x m := by
    obtain rfl | ⟨sh, x, m, rfl⟩ := mem_parabolicCorrespondence_sub.1 m
    · exact mem_parabolicCorrespondence_sub.2 (.inl (funext fun _ => smul_zero _))
    · rw [mem_parabolicCorrespondence_sub, pairUp_act, ρ_onTri]; exact .inr ⟨shares_mv _ _ sh, _, h.parabolicCorrespondence_act_mem_tests γ ‹_›, rfl⟩
  null_act γ r x m y hy := by
    rw [pairUp_act] at hy
    have := h.valid.null_act γ.1 _ _ (m (X.mvMat (γ.1.1, γ.2.1)⁻¹ y) fun F sh => by
      simpa only [Prod.fst_inv, Prod.snd_inv, Tr.move_inv] using Tr.stable_move X (γ.1.1, γ.2.1)⁻¹ _ _
        (hy (CoordSubspace.move γ.1.1 F.1, CoordSubspace.move γ.2.1 F.2) (List.forall_mem_map.2 fun v m => ⟨F, sh v m, rfl⟩)))
    rw [h.slice_act]
    simp only [List.map_map, Function.comp_def, h.forget_act] at this ⊢
    exact Submodule.smul_mem _ _ this

theorem isCap (hc : (parSite n R X b).IsCochain c) : (parabolicCorrespondence X b Ψ).IsCap Ψ Prod.fst forget g (parPush X b c) := by
  refine ⟨h.forget_act, fun t _ => ⟨fun x M x' M' => ?_, fun r x M => ?_⟩, fun γ t _ x M => ?_, fun s t le _ x M => ?_, fun s t le _ x M => ?_⟩ <;>
    (obtain rfl | ⟨sh, x, m, rfl⟩ := mem_parabolicCorrespondence_sub.1 M; simp [parPush_zero h.nil, (h.valid.lin _).map_zero, (h.parabolicCorrespondence_valid₂.lin _).map_zero])
  · obtain rfl | ⟨-, x', m', rfl⟩ := mem_parabolicCorrespondence_sub.1 M'
    · simp [parPush_zero h.nil]
    rw [← map_add, parPush_eq hc sh m, parPush_eq hc sh m', parPush_eq hc sh (add_mem m m')]
    exact integ_add (hc.dist _ sh) (mem_schwartzTensor.1 m).1 (mem_schwartzTensor.1 m').1
  · rw [← map_smul, parPush_eq hc sh m, parPush_eq hc sh (Submodule.smul_mem _ r m)]
    exact integ_smul (hc.dist _ sh) (mem_schwartzTensor.1 m).1 r
  · have sh' := shares_mv γ.1 γ.2 sh
    rw [ρ_onTri, parPush_onTri hc sh m, parPush_onTri hc (by rwa [pairUp_act]) (h.parabolicCorrespondence_act_mem_tests γ m)]
    ext a
    let e := Tr.mvHomeo X (γ.1.1, γ.2.1)
    have pt := isSch_section_of_mem_tests m
    simp only [push, pairUp_act, h.ρ, ← map_inv]
    change (integ _ fun y => X.orientationGenerator R (X.emb γ.1.1) (X.emb γ.2.1) • x (X.emb γ.1.1⁻¹ * a, e.symm y)) = _
    have d := (hc.dist _ sh').image (O := .univ) e (Set.mapsTo_univ _ _)
    rw [← integ_image e.surjective]
    simp only [e.symm_apply_apply]
    rw [integ_smul d (pt _), ← integ_mul_left (μ := fun U => c _ (e '' U)) d.empty (pt _)]
    exact integ_congr (pt _) fun U hU _ => hc.sym _ ⟨(γ.1.1, γ.2.1), ⟨γ.1.2, γ.2.2⟩, rfl⟩ _ U sh hU
  · rw [parPush_eq hc (shares_sub sh le) m]
    exact h.mem_sub.2 (.inr ⟨shares_forget sh, integ_mem (hc.dist _ (shares_sub sh le)).empty (mem_schwartzTensor.1 m).1 (mem_schwartzTensor.1 m).2⟩)
  · rw [parPush_eq hc (shares_sub sh le) m]
    refine fun z => integ_mem_of_supp (fun U => hc.supp _ U (shares_sub sh le)) (mem_schwartzTensor.1 m).1 fun y hy => ?_
    simpa only [onTri_apply, if_pos (show y ∈ tri n X b from hy _ (shares_sub sh le))] using z y (supp_mono le hy)

theorem isCocycle (hc : (parSite n R X b).IsCocycle g c) : (parabolicCorrespondence X b Ψ).IsCocycle Ψ Prod.fst forget g (parPush X b c) := by
  refine ⟨h.isCap hc.1, fun s t le _ x M => ?_⟩
  obtain rfl | ⟨sh, x, m, rfl⟩ := mem_parabolicCorrespondence_sub.1 M
  · simp [parPush_zero h.nil, ArtinSoluble.Z.K.cob_zero]
  rw [cob_parPush hc.1 (shares_sub sh le) m, integ_eq_zero (mem_schwartzTensor.1 m).1 fun U hU _ => hc.closed _ U (shares_sub sh le) hU]
  exact Submodule.zero_mem _

theorem htpy_push (hc : (parSite n R X b).IsCochain c) (hc' : (parSite n R X b).IsCochain c') (ex : (parSite n R X b).IsExact (c - c')) (g0 : g ≠ 0) :
    Htpy R (-g) ((parabolicCorrespondence X b Ψ).cap Ψ forget g (parPush X b c)) ((parabolicCorrespondence X b Ψ).cap Ψ forget g (parPush X b c')) := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero g0
  obtain ⟨k, hk, e⟩ := ex
  refine (h.isCap hk).htpy (h.isCap hc) (h.isCap hc') h.parabolicCorrespondence_valid₂ h.valid fun s t le _ x M => ?_
  obtain rfl | ⟨sh, x, m, rfl⟩ := mem_parabolicCorrespondence_sub.1 M
  · simp [parPush_zero h.nil, ArtinSoluble.Z.K.cob_zero]
  have sh := shares_sub sh le
  rw [cob_parPush hk sh m, parPush_eq hc sh m, parPush_eq hc' sh m, ← integ_sub_left (hc.dist _ sh).empty (hc'.dist _ sh).empty (mem_schwartzTensor.1 m).1]
  exact (sub_eq_zero.2 (integ_congr (mem_schwartzTensor.1 m).1 fun U hU _ => e _ U sh hU)) |> (bot_le (a := Ψ.null _) ·)

end ArtinAllFields.Bd.IsPar
