import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.Frame
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.Constant
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Interpolation₂
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open scoped RankInduction₂.Fr
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W R O O' : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W]
  [CommRing R] [IsCNL R] [CommRing O] [IsCNL O] [CommRing O'] [IsCNL O'] {S T : F.Lev} {Q : ℕ → F.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num F} {θ : 𝔣.Ops 𝔫 → R}
  {𝔷 : OperatorMeasure 𝔫}
open Sh (TruncatedStageRing StageRingProduct)

variable (𝔣) in
abbrev Acts {k : Type} [Field k] (g : 𝕋 (OO W) F n →+* k) (T : 𝔣.Ops 𝔫) (t : k) : Prop :=
  ActsOn 𝔫 {v | v.place.IsFixed} (g.comp 𝔣.x) 𝔣.y (eig 𝔣 g).hecke T t

section
variable {k : Type} [Field k] {g : 𝕋 (OO W) F n →+* k} {val : 𝔣.Ops 𝔫 → k} {T : 𝔣.Ops 𝔫} {t : k}

theorem scx_sop_of_cx_op (C : ∀ Y : ArtinAllFields.OperatorCalculus.Cx k, (𝔣.Ops 𝔫 → (Y ⟶ Y)) → Prop) (h : C (𝔣.cx (𝔣.ord 𝔫) g) (𝔣.op (𝔣.ord 𝔫) g)) :
    C (𝔫.borelChartComplex ⊥ (g.comp 𝔣.x) 𝔣.y.st) (𝔫.sop ⊥ (g.comp 𝔣.x) 𝔣.y.st) := by
  delta Frame.op Frame.cx Frame.ord at h
  delta Sh.Num.sop Sh.Num.borelChartComplex
  exact h

theorem acts_of (h : ∀ d, Sh.ActsBy (𝔫.heckePart {v | v.place.IsFixed} (𝔣.op (𝔣.ord 𝔫) g) (eig 𝔣 g).hecke d) (𝔣.op (𝔣.ord 𝔫) g T) t) : Acts 𝔣 g T t :=
  scx_sop_of_cx_op (𝔣 := 𝔣) (𝔫 := 𝔫) (g := g) (fun _ op => ∀ d, Sh.ActsBy (𝔫.heckePart {v | v.place.IsFixed} op (eig 𝔣 g).hecke d) (op T) t) h

variable (h : 𝔣.Has (𝔣.ord 𝔫) g val)
include h

omit h in
theorem has_one {τ : 𝔣.Tower 𝔫} (h : 𝔣.Has τ g val) : val 1 = 1 := by
  have o : 𝔣.op τ g 1 = CategoryTheory.CategoryStruct.id _ := CategoryTheory.NatTrans.congr_app (Sh.patchOp_one (𝒜 := ⊥) (h := fun _ _ h => h.elim) ..) _
  obtain ⟨c, k⟩ := h.2
  rw [← k, o]; exact c.one

theorem has_co : CycleWithEigenfunctional (𝔫.borelChartComplex ⊥ (g.comp 𝔣.x) 𝔣.y.st) (Sh.top (n + 1) 𝔫.K) (𝔫.sop ⊥ (g.comp 𝔣.x) 𝔣.y.st) val := by
  have c {Y : ArtinAllFields.OperatorCalculus.Cx k} {d} (op : 𝔣.Ops 𝔫 → (Y ⟶ Y)) : (∃ z : Vec Y d, ∀ T, z.val (op T) = val T) → CycleWithEigenfunctional Y d op val :=
    fun ⟨z, hz⟩ => IsCo.hCo ⟨z.v, z.ℓ, z.cyc, z.cocyc, hz⟩
  exact scx_sop_of_cx_op (𝔣 := 𝔣) (𝔫 := 𝔫) (g := g) (fun Y op => CycleWithEigenfunctional Y (Sh.top (n + 1) 𝔫.K) op val) (c (𝔣.op (𝔣.ord 𝔫) g) h.2)

theorem has_eq (dp : S.IsDeep) (cen : Central 𝔫 T) (ac : Acts 𝔣 g T t) : t = val T := by
  have ae : Sh.FactorsThroughGerm (g.comp 𝔣.x) := ae_comp (g.comp 𝔣.ι)
  refine scalar_eq 𝔫 (V := {v | v.place.IsFixed}) (x := g.comp 𝔣.x) (t := (eig 𝔣 g).hecke) (T := T) (d := Sh.top (n + 1) 𝔫.K) (constant_frame_datum_valid (𝔣 := 𝔣) dp)
    (fun _ => Th.pl_eq_pl_zero_of_isFixed 𝔫) cen (ac (Sh.top (n + 1) 𝔫.K)) ae (has_co h) fun w hw b => ?_
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    cases b
    · exact has_one h
    · rfl
  | cons a w ih =>
    have m := (hw a (.head _)).2
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [(h.1 ⟨_, not_wild m⟩ m _ _).2, ih fun a m => hw a (.tail _ m), coeff_eig]
end

theorem exists_acts [IsDomain R] {g : 𝕋 (OO W) F n →+* R} (a : Simple 𝔣 𝔫 (RingHom.ker g)) (v : IsVal 𝔣 𝔫 g ⊥ (.id R) θ) :
    ∃ c ≠ (0 : R), ∀ (k : Type) [Field k] (y : R →+* k), y c ≠ 0 → ∀ T, Central 𝔫 T → Acts 𝔣 (y.comp g) T (y (θ T)) := by
  obtain ⟨c, ne, op⟩ := a.exists_open
  refine ⟨g c, ne, fun k _ y hy T cen => ?_⟩
  obtain ⟨b, op⟩ := op T cen
  replace op {k : Type} [Field k] (y : R →+* k) : y (g c) ≠ 0 → Acts 𝔣 (y.comp g) T (y (g b) / y (g c)) := fun ne =>
    acts_of (op k (y.comp g) (fun _ h => (congrArg y h).trans y.map_zero) ne)
  suffices g b = θ T * g c by have h := op y hy; rwa [this, y.map_mul, mul_div_cancel_right₀ _ hy] at h
  obtain ⟨-, K, _, e, val, ker, has, h⟩ := v
  have inj := (RingHom.injective_iff_ker_eq_bot e).2 ker
  have n0 : e (g c) ≠ 0 := (map_ne_zero_iff e inj).2 ne
  obtain ⟨s, t, t0, h, rfl : t * θ T = s⟩ := h T cen
  apply inj
  rw [e.map_mul, ← div_eq_iff n0, ← mul_left_cancel₀ ((map_ne_zero_iff e inj).2 t0) (h.trans (e.map_mul ..))]
  exact has_eq has a.deep cen (op e n0)

variable [Algebra ℤ_[p] O] [Algebra (Witt p) O]
variable (f : W →+* O) [IsLocalHom f] (u : OO O →+* O') [IsLocalHom u] {g : 𝕋 (OO W) F n →+* O'} {d : Dat F n O}
  (gC : ∀ c, g (algebraMap _ _ (ultraLimitHom W c)) = u (ultraLimitHom O (f ∘ c))) (gX : ∀ a, g (Ser.X _ a) = u (Fr.const O (d.co a)))
include gC gX

theorem IsClassical.limit [PComplete p O] {x δ x' δ' θ'} (h : IsClassical S Q 𝔷 d x δ x' δ' θ') (dp : S.IsDeep) (pu : Pushes n 𝔷) (inj : Function.Injective u)
    (fW : ∀ w, f (algebraMap (Witt p) W w) = algebraMap _ _ w) (rel : rel₀ (OO W) n S ≤ RingHom.ker g) {c : ℕ → ThetaCoefficientIndex F} (md : ∀ᶠ m in NatHyperfilter, MC.Mod (𝔷.X ⊔ Q m) (c m).S)
    (cen : Central 𝔫 (𝔷.seq 𝔣 c)) {k : Type} [Field k] {e : O' →+* k} (ie : Function.Injective e) {t} (acts : Acts 𝔣 (e.comp g) (𝔷.seq 𝔣 c) t) :
    t = e (u (ultraLimitHom O fun i => (c i.2).of (θ' i.2))) := by
  obtain ⟨ψ, _, hC, hψ⟩ := exists_psi 𝔣 f u gC gX h.mem
  let j := u.comp (Fr.const O)
  have ij : Function.Injective j := inj.comp ((FaithfulSMul.algebraMap_injective _ (UltraRing (UltraRing O))).comp (FaithfulSMul.algebraMap_injective O (UltraRing O)))
  have hj (a) : j (ψ a) = g (𝔣.ι (ultraLimitHom _ fun _ => a)) := (hψ fun _ => a).symm
  have rev (v i) : g ((uT _ F n).rev v i) = j ((x (frob v.1)).charpolyRev.coeff i) := by
    rw [← rev_eq (h.a v)]
    exact (Fr.map_rev g (P' := d.map j) (fun i => gX (.a v i)) i).trans (Fr.map_rev j (P := d) (P' := d.map j) (fun _ => rfl) i).symm
  have hη (v i) : ψ (𝔣.y.η v i) = d.η ⟨v.1.1, v.2⟩ i := ij (by rw [hj, 𝔣.η]; exact gX (.η _ i))
  have hs (v i) : ψ (𝔣.y.s v i) = Sh.esym (fun i => (δ i v.φ).1) i := ij (by
    rw [hj, 𝔣.s, ← esym_eq (h.roots v)]; simp only [RingHom.map_mul, RingHom.map_pow, RingHom.map_neg, RingHom.map_one, rev])
  have hδ (i a) : ψ (𝔣.y.δ i (𝔫.toH S a)) = δ i (𝔫.toH S a) := congrArg Units.val <| wild_ext (δ := (𝔣.y.map ψ).δ i) (fun v b => Units.ext <| ij <| by
    refine (hj _).trans (((RingHom.sub_mem_ker_iff g).1 (rel (𝔣.δ v b i))).trans ((g.map_add 1 (Ser.X _ (.par (.δ v b i)))).trans ?_))
    rw [gX, h.wild]; simp [j, Dat.co, Par.co]) a
  obtain ⟨q, -, st⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Icc _ _)).1 ((h.eig.and md).mono fun m k => stage_of_eig k.1 k.2)
  have lv := Th.lev_stages 𝔫 h.st
  rw [Acts, Frame.x, ← RingHom.comp_assoc] at acts
  refine acts.limit (fun _ => Th.pl_eq_pl_zero_of_isFixed 𝔫) cen dp (PComplete.mem_maximalIdeal p O) 𝔣.small ψ (e.comp u) (fun a => congrArg e (hψ a)) δ h.small hδ
    ⟨fun v => funext (hs v), fun v i => by simp [Sh.Datum.map, Sh.Datum.poly, poly, hη, h.τ]⟩ (fun v => ie.comp (ij.comp (h.inj v))) (fun i => 𝔷.op _ n _ (c i.2))
    (fun l φ a b hφ => ?_) (fun m v k => (x' m (frob v)).charpolyRev.coeff k) (fun v fx m k => ?_) (fun m => (c m).of (θ' m)) q fun l => ?_
  · filter_upwards [md, lv] with m md lv
    exact pu _ _ φ a b (RingHom.ext fun w => (hφ (algebraMap (Witt p) 𝔣.Λ w)).trans (congrArg (algebraMap O (TruncatedStageRing O l)) (show _ = algebraMap (Witt p) O w by rw [MvPowerSeries.algebraMap_apply, hC, fW]))) _ (c m)
      ⟨le_sup_left.trans md.1, md.2⟩ (𝔫.isLev S m) (lv.superset.trans (𝔫.lev_mono _ (le_sup_right.trans md.1) 0))
  · rw [coeff_eig _ (not_wild m), e.comp_apply g, rev]
    exact congrArg (fun a => e (u (algebraMap _ (UltraRing (UltraRing O)) a))) (h.hecke v fx k)
  · filter_upwards [st, lv, h.chr l] with m st lv ch using st l _ _ lv (funext ch)

end ArtinAllFields.EF.MC.Interpolation₂
