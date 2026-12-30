import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.Carriers
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.Pairing
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamBasic
import Gln.ArtinConjecture.AllFields.Chains.FundamentalFamily
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FlagsOfPairs
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
variable {la : (Af K)ˣ → R} {a : GA K n × GA K 1} {H : Hyp n R X S} {Γ : Subgroup (AmalgamFibre.grp X S a)}
attribute [-simp] Subgroup.coe_subtype

theorem sub_flat (r) : ((flat n R X).sys X S).sub r = (schwartzZetaFibre n R X S).sub (r.map (·.1.1)) := by simp [Dat.sys]

theorem null_flat (r) : ((flat n R X).sys X S).null r = (schwartzZetaFibre n R X S).null (r.map (·.1.1)) := by
  ext; by_cases h : (fib K n n).bd (r.map (·.1.1)) <;> simp [Dat.sys, h, funext_iff]

theorem valid_soft {𝒮 ℓ} (h : IsSoft X.latAct X.good (zetaRepresentation n R X S) (latticeMatrixPermAction n X S) 𝒮 (ℓ : _ → Set (GA K n))) : ((fib K n n).sys (fun γ => zetaRepresentation n R X S γ) 𝒮).Valid :=
  Fn.valid_sys Cut.valid_fib h.stable

theorem isMap_prj : ((flat n R X).cov X S).IsMap (schwartzZetaFibre n R X S) (·.1.1) (·.1.1) id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, by rintro ⟨⟨γ, m⟩, rfl : m = 1⟩ _ _ x _; exact (zrep_eq_flat_rho γ x).symm,
    fun r _ _ m => by rwa [← sub_flat], fun r _ _ _ m => by rwa [← null_flat]⟩

theorem isEquiv_prj (lev : IsLev p S) : Ch.IsEquiv R 0 (((flat n R X).cov X S).map (schwartzZetaFibre n R X S) (·.1.1) id) := by
  have v : (schwartzZetaFibre n R X S).Valid := valid_soft (isSoft_schwartzOn_zl lev default)
  have k (s) (ne : s ≠ []) (x) (m : x ∈ (schwartzZetaFibre n R X S).sub s) : x = x ∧ x ∈ (schwartzZetaFibre n R X S).sub (s ++ s) ∧ (x ∈ (schwartzZetaFibre n R X S).null s → x ∈ (schwartzZetaFibre n R X S).null (s ++ s)) :=
    ⟨rfl, v.sub_anti (by simpa) (by simp) m, (v.null_anti (by simpa) (by simp) ·)⟩
  refine isMap_prj.isEquiv_of_inverse (q' := fun γ => ⟨(γ, 1), rfl⟩) (f' := id) (σ := fun F => ((F, default), ()))
    ⟨fun _ _ => by simp [Dat.sys, Dat.move, fib], fun _ _ => ⟨by simp, by simp⟩, fun γ _ _ x _ => zrep_eq_flat_rho γ x, ?_, ?_⟩ flat_system_ok.valid_cov v
    (fun γ => Subtype.ext (Prod.ext rfl γ.2.symm)) (fun _ => rfl) ?_ ?_ <;>
    simp only [Sys.res_sub, Sys.res_null, sub_flat, null_flat, List.map_append, List.map_map, Function.comp_def, List.map_id']
  exacts [fun _ _ _ m => m, fun _ _ _ _ m => m, fun s ne => k _ (by simpa), k]

def toFlat (x : FibreVertex₂ K n × SubspaceFlagVertex K n × SubspaceFlagVertex K 1) : FlagBorelPoint n K Unit := ((x.1, x.2.1), ())

variable (X S a la) in
def zetaCycleFamily (s : List (SubspaceFlagVertex K n × SubspaceFlagVertex K 1)) : ((flat n R X).cov X S).Ch :=
  (fib K n n).pull (dimX K n) (X.fund n n) (fun j => zl X S j.1) (fun r => Sys.of _ (r.map toFlat)) s (zetaCorrespondence₃ X S a.1 la)

variable (H Γ) in
def zetaCorrespondence : Sys R (GeneralLinearOver K n × Γ) (FibreVertex₂ K n × SubspaceFlagVertex K n × SubspaceFlagVertex K 1) (AdelicLatticeSpace p n S × Mat K n n → R) :=
  ⟨fun g => Prod.map (g.1 • ·) ((H.base a Γ).act g.2), fun g => ((flat n R X).sys X S).ρ (g.1, g.2.1.1.m.1),
    fun r => ((flat n R X).sys X S).sub (r.map toFlat), fun r => ((flat n R X).sys X S).null (r.map toFlat)⟩

theorem map_toFlat (g r) : (List.map ((zetaCorrespondence H Γ).act g) r).map toFlat = (r.map toFlat).map (((flat n R X).sys X S).act (g.1, g.2.1.1.m.1)) := by
  simp only [List.map_map]; rfl

theorem isCocycle_flat {c : Ker n n K R} (h : X.IsKernel c) : ((flat n R X).site X).IsCocycle (dimX K n) fun r => c (r.map (pairUp ·.1)) := by
  refine ⟨⟨h.nil, fun r _ => h.dist _ trivial, fun r U _ u k => h.supp _ U trivial u (k.mono_right (Set.univ_inter _).ge), ?_⟩,
    fun r l => h.deg _ (by rwa [List.length_map]), fun r U _ u => (ArtinSoluble.Z.K.cob_map _ (c · U) r).symm.trans (h.closed _ U trivial u)⟩
  rintro _ ⟨g, rfl⟩ r U - u
  refine .trans ?_ (h.sym _ ⟨g, rfl⟩ _ U trivial u)
  simp only [List.map_map, Function.comp_def, Dat.move, Tr.pairUp_act]
  exact congrArg₂ _ (mul_one _) rfl

variable (lev : IsLev p S) (hl : IsClassFn S la) (v : (H.base a Γ).Valid)
include lev hl v

theorem isPull_z : (fib K n n).IsPull X.latAct X.good (points R (H.base a Γ).act) (zetaCorrespondence H Γ) (fun g => (flat n R X).mvPt X S (g.1, g.2.1.1.m.1))
    (· • zetaCorrespondence₃ X S a.1 la) fun j => zl X S j.1 := by
  have o : (flat n R X).Ok X := flat_system_ok
  have w := o.valid (S := S)
  refine ⟨valid_points v, ⟨fun i => Prod.ext (one_smul _ _) (v.act_one _), fun _ _ i => Prod.ext (mul_smul ..) (v.act_mul ..),
      fun g i e => Prod.ext ((Cut.valid_fib (m := n)).free _ _ (congrArg (·.1) e)) (v.free _ _ (congrArg (·.2) e)), fun _ => w.lin _, w.ρ_one,
      fun g h => w.ρ_mul (g.1, g.2.1.1.m.1) (h.1, h.2.1.1.m.1), fun t s ne l => w.sub_anti (by simpa) (List.map_subset _ l),
      fun t s ne l => w.null_anti (by simpa) (List.map_subset _ l), fun g r x m => (congrArg (Sys.sub _) (map_toFlat g r)).ge (w.sub_act _ _ x m),
      fun g r x m => (congrArg (Sys.null _) (map_toFlat g r)).ge (w.null_act _ _ x m)⟩,
    fun _ => rfl, o.mvPt_one, fun g h => o.mvPt_mul (g.1, g.2.1.1.m.1) (h.1, h.2.1.1.m.1), fun g z => ⟨.refl _ _, fun x => ?_⟩,
    fun _ _ => ⟨fun _ _ _ _ => add_smul .., fun _ _ _ => mul_smul ..⟩, fun g _ r _ => funext fun z => ?_,
    fun j r _ z ne => ⟨(isCoset_zl lev (mem_invOn_of_zsec_ne_zero (right_ne_zero_of_mul ne)).1 _).good, fun g => zl_smul_eq_latAct (g.1, g.2.1.1.m.1) j.1⟩,
    fun s _ r _ => (exists_finset_latAct_zl_mem (X := X) lev (s.map Prod.fst)).imp fun T t z ne => ?_, fun s b _ A r ne ok l => (Dat.mem_sub (X := X)).2 (.inr ⟨⟨?_, .inr trivial⟩, ?_⟩), ?_⟩
  · simp only [zetaCorrespondence, Dat.sys, ← o.mvPt_mul, inv_mul_cancel, o.mvPt_one]; exact one_mul _
  · exact (one_mul _).trans (congrArg (r * ·) (zsec_smul_eq_of_fixes lev hl (g.1, g.2.1.1.m.1)⁻¹ ((AmalgamFibre.mem_grp a lev _).1 g.2.1⁻¹.2).2.1))
  · simpa only [List.map_map, Function.comp_def] using t z (mem_invOn_of_zsec_ne_zero (right_ne_zero_of_mul ne)).1
  · rwa [List.map_map]
  · have := (isSch_indicator_zsec (X := X) lev hl a.1 (s := s.map Prod.fst) (by rw [Ne, List.map_eq_nil_iff]; rintro rfl; simp [ne] at l) A).const_smul b
    simp only [List.map_map, ← Set.indicator_const_smul_apply] at this
    exact this
  · rintro s b - A r - - - (k | (rfl : b = 0)) z m
    exacts [(m.1 (by rwa [List.map_map])).elim, by simp]

variable [NeZero n]

theorem map_zfam_eq_pull {M : Type} [AddCommGroup M] [Module R M] (F : _ →ₗ[R] M) (η : List (FlagBorelPoint n K Unit) → _ → M)
    (e : ∀ r, ∀ x ∈ ((flat n R X).cov X S).sub r, F (Sys.of _ r x) = η r x) (s) :
    F (zetaCycleFamily X S la a s) = (fib K n n).pull (dimX K n) (X.fund n n) (fun j => zl X S j.1) (fun r => η (r.map toFlat)) s (zetaCorrespondence₃ X S a.1 la) := by
  have P := isPull_z lev hl v
  rw [zetaCycleFamily, ← one_smul R (zetaCorrespondence₃ X S a.1 la)]
  exact (P.map_pull (X.isFund n n).1 (s := s) (b := 1) trivial F fun _ => Sys.of_zero).trans (P.pull_congr (X.isFund n n).1 (b := 1) trivial fun r _ _ => e _)

theorem d_zfam_eq_cob (s) : d (zetaCycleFamily X S la a s) = cob (zetaCycleFamily X S la a) s := by
  have m : ((zetaCorrespondence H Γ).res (MonoidHom.inl _ _)).IsMap ((flat n R X).cov X S) (fun γ => ⟨(γ, 1), rfl⟩) toFlat id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m, fun _ _ _ _ m => m⟩
  have := (isPull_z lev hl v).pull_cob (X.isFund n n).1 (s := s) (b := 1) trivial (m.isCo (Sys.isCo_of _))
  rw [one_smul] at this
  refine (map_zfam_eq_pull lev hl v (Sys.D _) _ (fun r x => flat_system_ok.valid_cov.d_of) s).trans (.trans ?_ this)
  simp only [ArtinSoluble.Z.K.cob_map, id]

theorem isFam_zfam_of_hom_eq (φ : Γ →* GeneralLinearOver K n × GeneralLinearOver K n) (hφ : ∀ g, φ g = (1, g.1.1.m.1)) (e) :
    (flat_system_ok.loc (act := (H.base a Γ).act) S φ e).IsFam (dimX K n) (zetaCycleFamily X S la a) := by
  have P := isPull_z lev hl v
  have F := (X.isFund n n).1
  refine ⟨Fib.pull_nil .., fun s => ?_, fun s => ?_, fun g s => ?_⟩
  · rw [zetaCycleFamily, ← one_smul R (zetaCorrespondence₃ X S a.1 la)]
    exact P.pull_mem F (b := 1) trivial (fun _ => Sys.of_zero) fun r l _ _ _ _ => Sys.of_mem (by rw [List.length_map]; omega)
  · rw [zetaCycleFamily, ← one_smul R (zetaCorrespondence₃ X S a.1 la)]
    exact P.pull_mem F (b := 1) trivial (fun _ => Sys.of_zero) fun r _ _ l _ _ => Submodule.subset_span
      ⟨_, _, List.forall_mem_map.2 fun i m => List.mem_map.2 ⟨i.2, l (List.mem_map_of_mem m), rfl⟩, rfl⟩
  have := P.pull_act F (s := s) (b := 1) (η := fun r => ((flat n R X).cov X S).of (r.map toFlat)) trivial g
  simp only [points, one_smul, map_toFlat, ← hφ] at this
  have k := map_zfam_eq_pull lev hl v _ _ (fun r x _ => (flat_system_ok (n := n) (R := R) (X := X)).deck_of (S := S) (φ g) r x) s
  simp only [Dat.Ok.loc, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [k, zetaCycleFamily, this]
  simp only [zetaCorrespondence, hφ]

theorem zeta_strict (h : H.Ok 1) {c} (hc : X.IsKernel c) {f} (hf : f ∈ H.atLat a) (s) :
    X.zeta S c la H.low (H.low.of (s.map Prod.fst) f) = (flat n R X).pair H (dimX K n) (fun r => c (r.map (pairUp ·.1))) f (zetaCycleFamily X S la a s) := by
  rw [map_zfam_eq_pull lev hl v _ _ fun r x => flat_system_ok.pair_of h _ (isCocycle_flat hc).1 hf.1]
  refine (((Side.isStdZ lev h.nil hc hl).isCo (.sys H.π _ (X.isSupp_allow lev)) H.low.isCo_of).1.desc_of hf.1).trans
    (Fib.pull_eq_of_coef Prod.fst fun u _ t r _ => ?_)
  simp only [cup, List.length_map, ← List.map_take, ← List.map_drop, List.map_map]
  refine congrArg _ (funext fun a₁ => ?_)
  simp only [Dat.push, Cx.push, flat_allowed, if_true, List.map_map, Pl.coef, zl_mk_eq_zlat, zker_eq_zsec_smul_zone lev hl hf, smul_assoc]
  rfl

end ArtinAllFields.Zeta.DualThetaLift
