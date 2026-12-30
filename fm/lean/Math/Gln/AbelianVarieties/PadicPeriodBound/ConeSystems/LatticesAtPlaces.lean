import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ReductionOfFamilies
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.FamiliesInUltraproducts

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems.Ga
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (n2 Rel Up Lo mx)
open PeriodBoundConeSystems.Sight PP ValLat
open Scale (Adm)
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {S : Sight b F} {C : ℝ} {ι κ μ : ExponentialSizeIndexSets b} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b Rat}

structure PlaceLatticeLaws (V : LV W W₀ S) : Prop where
  iso : ∀ ι, IsoOn (W.K S.et ι) V.red
  inf : ∀ {ι κ} (t : S.Mat κ ι) h, (V.ac t h).Inf
  cls : ∀ {ι κ} {t t' : S.Mat κ ι} h, Off t t' → ∀ {X}, Adm (k := amb V.fit ι) X →
    (V.ac t h).f ((V.Λ ι).cls X) = (V.Λ κ).cls fun j => (X j).map (realMatrixOfComplexFamily (t' j))
  rinf : ∀ ι g, (V.rv ι g).Inf
theorem admissible_of_eventually_word {fit : S.Fit} {x : ∀ j, S.P j → A.M.Sub (ι.ι j)} (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ p, A.Word (x j p)) :
    Adm (k := amb fit ι) fun j => Obj.plain (fam (x j)) :=
  Adm.plain (k := amb fit ι) (morLaws formLaws A) (h.mono fun _ a => Arith.word_pi fun p => a p.1)

variable (FL : ∀ (L : Type) [Field L] [NumberField L], FieldLaws dg C L) (LL : ∀ s, LimLaws dg s)
include FL LL
theorem exists_lattices_at_places (T : TauLaws dg) (H : HtLaws dg C) (hΛ : ∀ (s : Scale) (k : s.Amb), Nonempty (Lim dg k)) (W : BoundedHeightWordSystem dg b F) (W₀ : BoundedHeightWordSystem dg b Rat)
    (S : Sight b F) : ∃ V : LV W W₀ S, PlaceLatticeLaws V := by
  have fit : S.Fit := fit_of W.small
  have Λ := fun ι => (hΛ _ (amb fit ι)).some
  choose rd r₁ r₂ using exists_reduction_map_over_field H FL LL Λ W
  choose NF rk UF using fun ι => RkLat.exists_ultra b.U (MeanLengthFamily S.P (W₀.L.T ι)) 1 fun j => (((diag S.P _ j).hv ⊤).trans (mass_T W₀ ι j)).le
  replace UF := fun ι => (UF ι).some
  choose fr f₁ f₂ using fun ι => exists_fr T H FL LL Λ W₀ ι (UF ι)
  choose φ p₁ p₂ using fun ι => exists_phi (W₀.L.U ι) (UF ι) b.le (W₀.g S.et ι)
  choose ac a₁ a₂ using fun ι κ (t : S.Mat κ ι) => exists_ac LL Λ (a := t)
  choose e _ e₁ e₂ using fun ι => (LL _).ren (Λ ι)
  exact ⟨{ fit := fit, Λ := Λ, rd := rd, reduction_class₂ := fun ι x h => ⟨adm_redL h, r₁ ι x h⟩, NF := NF, UF := UF, fr := fr
           fr_cls := fun ι x h => ⟨admissible_of_eventually_word (h.mono fun _ a p => Arith.word_map _ (a p)), f₁ ι x h⟩
           φ := fun ι => (φ ι).push (Grad.cn _ _).1 (fun y h => by rw [p₂]; rw [p₁] at h; exact h.2.2) (f₂ ι)
           in_iff := fun ι y => iff_of_eq (congrFun (p₁ ι) y), fam_eq := fun ι y => congrArg (fr ι).fil (congrFun (p₂ ι) y)
           ac := ac _ _, ac_ex := fun t h => let ⟨a, _, x, _, y, _⟩ := exists_bd h; ⟨a, x, y⟩
           ac_cls := fun t t' h _ o X x => ⟨adm_map (tame_iff.1 h).1 x _, a₂ _ _ t h t' o X x⟩
           rv := fun ι g => .ofIso (e ι g) (e₁ ι g), renameMap_class := e₂ },
    r₂, a₁ _ _, fun h o _ x => a₂ _ _ _ h _ o _ x, fun ι g => (e ι g).map_inf⟩

variable {V : LV W W₀ S} (E : PlaceLatticeLaws V) {t t' : S.Mat κ ι}
omit FL LL in
theorem act_eq (h : Tame t) : V.act t = (V.ac t h).fil := funext fun _ => dif_pos h
omit FL LL in
theorem op_eq {F' : Fld} (W : BoundedHeightWordSystem dg b F') {θ : PeriodBoundConeSystems.Mat F'.L κ ι} (h : IsQuasiIsomorphism₂ θ) : W.S.op θ = (W.L.opV θ h).fil := funext fun _ => dif_pos h
include E
omit FL in
theorem act_mul {u : S.Mat μ κ} (h' : Tame u) (h : Tame t) (y) : V.act (mul u t) y = V.act u (V.act t y) := by
  rw [act_eq h, act_eq h', act_eq (tame_mul h' h)]
  refine fil_ext _ ((V.ac u h').comp (V.ac t h)) (fun x => le_of_eq ?_) y
  obtain ⟨a, x₁, x₂⟩ := V.ac_ex t h
  obtain ⟨a', y₁, y₂⟩ := V.ac_ex u h'
  have l := (tame_iff.1 h).1
  have r := (V.Λ ι).rep_adm x
  rw [← (V.Λ ι).cls_rep x, E.cls _ (off_mul h y₁ y₂ x₂) r, ← cls_mul LL V.Λ l (l.trans (tame_iff.1 h').1) y₁ x₁ r,
    ← E.cls h' y₂ (adm_map l r _), ← E.cls h x₂ r]
  rfl
omit FL LL in
theorem act_off (h : Tame t) (o : Off t t') : V.act t' = V.act t := by
  rw [act_eq h, act_eq (tame_off h o)]
  refine funext (fil_ext _ _ fun x => le_of_eq ?_)
  rw [← (V.Λ ι).cls_rep x, E.cls _ o ((V.Λ ι).rep_adm x), E.cls _ off_refl ((V.Λ ι).rep_adm x)]
theorem act_red (θ : PeriodBoundConeSystems.Mat F.L κ ι) (h : Tame (S := S) fun j p => (θ j).map (S.σ j p)) (x) :
    V.act (fun j p => (θ j).map (S.σ j p)) (V.red x) = V.red (W.S.op θ x) := by
  have q : IsQuasiIsomorphism₂ θ := quasiIso_of_tame_of_rank_le h fun _ _ => rank_map_le _ _
  rw [act_eq h, op_eq W q]
  refine fil_ext ((V.ac _ h).comp (V.rd ι)) ((V.rd κ).comp (W.L.opV θ q)) (fun z => ?_) x
  obtain ⟨x, rfl, w⟩ := rep_d (W.L.U ι) b.le (W.dense ι) z
  obtain ⟨a, e⟩ := V.reduction_class₂ ι x (.of_forall w)
  obtain ⟨a', e'⟩ := V.reduction_class₂ κ (fun j => W.L.mp (θ j) (x j)) (.of_forall fun j => by rw [W.L.e_mp]; exact Arith.word_map _ (w j))
  change (V.ac _ h).f ((V.rd ι).f _) ≤ (V.rd κ).f ((W.L.opV θ q).f _)
  have l := (tame_iff.1 h).1
  rw [W.L.op_cls, e, e', E.cls h off_refl a]
  exact le_off LL V.Λ (off_refl (a := fun j p => (θ j).map (S.σ j p))) l (adm_map l a _) a' (.of_forall fun j m β c c0 k =>
    ⟨_, (FL _).off (S.σ j) (θ j) _ _ _ β _ _ (S.places j) (r_pos j).le c0 (stable W _) (by rw [W.L.e_mp, FieldMatrixRepresentation.nf_m]) k⟩)
theorem ac_le (h : Tame t) {x : ∀ j, MeanLengthFamily S.P (W₀.L.T ι) j} {y : ∀ j, MeanLengthFamily S.P (W₀.L.T κ) j}
    (wx : ∀ᶠ j in (b.U : Filter ℕ), ∀ p, A.Word (W₀.L.e (x j p))) (wy : ∀ᶠ j in (b.U : Filter ℕ), ∀ p, A.Word (W₀.L.e (y j p)))
    (N : ℕ → Type) [∀ j, Fintype (N j)] (u : ∀ j, S.P j → N j → Matrix (κ.ι j) (ι.ι j) ℚ) (c : ∀ j, S.P j → N j → ℂ)
    (k : ∀ j p, t j p = ∑ n, c j p n • (u j p n).map fun q => (q : ℂ))
    (s : ∀ j p n, (un0 (W₀.L.e (x j p))).map (u j p n) ≤ un0 (W₀.L.e (y j p))) :
    (V.ac t h).f ((V.fr ι).f ((V.UF ι).cls x)) ≤ (V.fr κ).f ((V.UF κ).cls y) := by
  obtain ⟨a, e⟩ := V.fr_cls ι x wx
  obtain ⟨a', e'⟩ := V.fr_cls κ y wy
  have l := (tame_iff.1 h).1
  rw [e, e', E.cls h off_refl a]
  exact le_off LL V.Λ (off_refl (a := t)) l (adm_map l a _) a' (.of_forall fun j m β d c0 k' =>
    ⟨_, (FL ℚ).off_fam (u j) (c j) _ _ _ β _ _ (r_pos j).le c0 (s j) (by simpa only [← k] using k')⟩)
omit FL LL E
theorem rename_reduction_comm (g) (x : W.S.X ι) : V.renameLocal g (V.red x) = V.red (W.S.ren g x) := by
  refine fil_ext ((V.rv ι g).comp (V.rd ι)) ((V.rd ι).comp (um _ _ _)) (fun z => le_of_eq ?_) x
  obtain ⟨x, rfl, w⟩ := rep_d (W.L.U ι) b.le (W.dense ι) z
  obtain ⟨a, e⟩ := V.reduction_class₂ ι x (.of_forall w)
  change (V.rv ι g).f ((V.rd ι).f _) = (V.rd ι).f ((um _ _ _).f _)
  rw [ultraproductMap_class, e, V.renameMap_class ι g _ a, (V.reduction_class₂ ι _ (.of_forall fun j => by rw [W.L.e_rn]; exact Arith.word_act _ (w j))).2]
  simp only [W.L.e_rn]
  rfl
theorem exists_map_family_rename (h : W₀.Laws) (g : ∀ j, S.P j → GG Name) : ∃ G : LengthPreservingMonotoneMap (V.NF ι) (V.NF ι),
    (∀ x, G.f ((V.UF ι).cls x) = (V.UF ι).cls fun j p => (W₀.L.rnV ι j (g j p)).f (x j p)) ∧ ∀ y, (V.φ ι).In y →
      (V.φ ι).In (fun p => W₀.S.ren (fun j => g j (p j)) (y p)) ∧
      (V.φ ι).fam (fun p => W₀.S.ren (fun j => g j (p j)) (y p)) = (V.fr ι).fil (G.fil (famL (W₀.L.U ι) (V.UF ι) y)) := by
  obtain ⟨G, e, k⟩ := exists_family_map_ultraproduct (W₀.L.U ι) (W₀.L.U ι) (V.UF ι) (V.UF ι) (W₀.g S.et ι) (W₀.g S.et ι) (fun j p => W₀.L.rnV ι j (g j p))
    fun c => (h.low_rename S.et ι c).imp fun _ a => a.mono fun _ a _ => a _
  exact ⟨G, e, fun y i => have k := k y ((V.in_iff ι y).1 i); ⟨(V.in_iff ι _).2 k.1, (V.fam_eq ι _).trans (congrArg _ k.2)⟩⟩
theorem rename_family (h : W₀.Laws) (g y) (i : (V.φ ι).In y) : V.renameLocal g ((V.φ ι).fam y) = (V.φ ι).fam fun p => W₀.S.ren g (y p) := by
  obtain ⟨G, e, k⟩ := exists_map_family_rename (V := V) (ι := ι) h fun j _ => g j
  rw [(k y i).2, V.fam_eq]
  refine fil_ext ((V.rv ι g).comp (V.fr ι)) ((V.fr ι).comp G) (fun z => le_of_eq ?_) _
  obtain ⟨x, rfl, w⟩ := rep_d (V.UF ι) b.le (fun j => FamT.dense (W₀.dense ι j)) z
  obtain ⟨a, e'⟩ := V.fr_cls ι x (.of_forall w)
  change (V.rv ι g).f ((V.fr ι).f _) = (V.fr ι).f (G.f _)
  rw [e, e', V.renameMap_class ι g _ a]
  refine Eq.trans ?_ (V.fr_cls ι (fun j p => (W₀.L.rnV ι j (g j)).f (x j p))
    (.of_forall fun j p => by rw [W₀.L.e_rn]; exact Arith.word_act _ (w j p))).2.symm
  refine congrArg _ (funext fun j => congrArg Obj.plain (((A.act.hom (g j)).app_pi _).trans (congrArg Sub.pi (funext fun p => ?_))))
  beta_reduce; rw [W₀.L.e_rn]
  exact (A.act.hom (g j)).app_map _ _

end PeriodBoundConeSystems.Ga
