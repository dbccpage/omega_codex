import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.LatticesAtPlaces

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

theorem tight {z : ∀ j, ι.ι j → A.M.F} : Par b z → Tight (fun _ => A.toLeveledPartitionPartyModel) z
  | ⟨R, h⟩ => fun _ e => (dist_truncation_le_of_partition A R e).imp fun _ k => h.mono fun _ a s => k _ (a s).1 (a s).2
theorem toFil_le {Q L : Type} [Fintype Q] [Nonempty Q] [RkLat L] {y : Q → Fil L} {a : ℝ≥0} {ε} (e : 0 < ε)
    (h : ∀ p, dist (y p) ((y p).clip a) ≤ ε) : dist (FamT.toFil (weightAux Q) y) ((FamT.toFil (weightAux Q) y).clip a) ≤ ε := by
  rw [← toFiltration_clip]
  exact (abs_le_of_sq_le_sq' ((FamT.dist_toFil _ _).trans_le (mean_le fun p => pow_le_pow_left₀ dist_nonneg (h p) 2)) e.le).2
abbrev pa (W₀ : BoundedHeightWordSystem dg b Rat) (z : ∀ j, S.P j × ι.ι j → A.M.F) (j) (p : S.P j) : Fil (W₀.L.T ι j) :=
  (W₀.L.dsV ι j).fil (FamT.toFil _ fun a => z j (p, a))
variable {z : ∀ j, S.P j × ι.ι j → A.M.F}
theorem partition_select (h : Par b z) (p : ∀ j, S.P j) : Par b fun j a => z j (p j, a) := h.imp fun _ k => k.mono fun _ a _ => a _
theorem par_rep (h : Par b z) : Rep (W₀.L.U ι) (pa W₀ z) fun p => W₀.S.par fun j a => z j (p j, a) := by
  refine ⟨fun ε e => ?_, fun p => ⟨W₀.h.partition_uniformIntegrable _ (tight (partition_select h p)), rfl⟩⟩
  obtain ⟨R, h⟩ := h
  refine (dist_truncation_le_of_partition A R e).imp fun c k => h.mono fun j a => toFil_le e fun p => ?_
  rw [pa, LengthPreservingMonotoneMap.fil, ← Fil.mapVal_clip_comm]
  exact ((W₀.L.dsV ι j).lip.dist_le_mul _ _).trans ((one_mul _).trans_le (toFil_le e fun s => k _ (a _).1 (a _).2))
theorem word_directSum {F' : Fld} (W : BoundedHeightWordSystem dg b F') {j} {x : ι.ι j → A.M.Sub Unit} (h : ∀ a, A.Word (x a)) : A.Word (W.L.e ((W.L.dsV ι j).f x)) :=
  (congrArg A.Word ((W.L.e_directSum _).trans (Wc.directSum_eq_comap_pi _))).mpr (Arith.word_comap _ (Arith.word_pi fun p => h p.1))
theorem rationalDescent_lattice_directSum {j} (x : ι.ι j → A.M.Sub Unit) : un0 (W₀.L.e ((W₀.L.dsV ι j).f x)) = HarderNarasimhan.directSumSub x := (congrArg un0 (W₀.L.e_directSum _)).trans (rationalDescent_directSum x)
theorem val_cst {Q L : Type} [Fintype Q] [Nonempty Q] [RkLat L] {x : FamT (weightAux Q) Q L} {c} (h : ∀ p, val (x p) = c) : val x = c := by
  rw [FamT.val_def]
  simp [h, weightAux]
theorem val_cls_le {T T' : ℕ → Type} [∀ j, RkLat (T j)] [∀ j, RkLat (T' j)] {N N' : Type} [RkLat N] [RkLat N'] (U : RkLat.IsUltra b.U T N)
    (U' : RkLat.IsUltra b.U T' N') {x y} (h : ∀ j, val (x j) = val (y j)) : val (U.cls x) ≤ val (U'.cls y) := by
  rw [U.val_cls, U'.val_cls, funext h]
theorem val_step_family_eq {j c v} (h : ∀ p, val ((FamT.toFil (weightAux (ι.ι j)) fun a => z j (p, a)).step c) = v) : val ((tf (pa W₀ z) j).step c) = v :=
  val_cst fun p => ((W₀.L.dsV ι j).hv _).trans (h p)
variable {V : LV W W₀ S}
theorem fam_par (h : Par b z) : (V.φ ι).fam (fun p => W₀.S.par fun j a => z j (p j, a)) = (V.fr ι).fil ((V.UF ι).lim (tf (pa W₀ z))) :=
  (V.fam_eq ι _).trans (congrArg _ ((par_rep h).fam _))
theorem in_par (l : W₀.Laws) (h : Par b z) : (V.φ ι).In fun p => W₀.S.par fun j a => z j (p j, a) := by
  obtain ⟨c, k⟩ := l.low_directSum₂ S.et ι
  refine (V.in_iff ι _).2 ⟨⟨_, par_rep h⟩, fun p => l.par_mem _ _ _ S.bud (partition_select h p), ?_⟩
  rw [(par_rep h).fam]
  exact lim_mem _ _ (par_rep h).1 (C := c) ((k.and h.choose_spec).mono fun j a s p => a.1 _ fun i => par_step (a.2 _).1 s)

variable (FL : ∀ (L : Type) [Field L] [NumberField L], FieldLaws dg C L) (LL : ∀ s, LimLaws dg s) (E : PlaceLatticeLaws V)
include FL
theorem red_par {z : ∀ j, ι.ι j → A.M.F} (h : Par b z) : V.red (W.S.par z) = (V.φ ι).fam fun _ => W₀.S.par z := by
  have h' : Par b fun j (q : S.P j × ι.ι j) => z j q.2 := h.imp fun _ k => k.mono fun _ a _ => a _
  refine Eq.trans ?_ (fam_par h').symm
  refine lim_eq _ _ _ _ (W.h.partition_uniformIntegrable _ (tight h)) (par_rep h').1 (fun c c' l => le_trans ?_ ((V.fr ι).f.monotone (anti _ _ l.le))) fun c => ?_
  · have w := h.choose_spec.mono (q := fun j => ∀ a, A.Word ((z j a).step c)) fun j a s => Arith.word_step (par_step (a s).1 c)
    obtain ⟨a, e⟩ := V.reduction_class₂ ι (fun j => (W.L.dsV ι j).f fun a => (z j a).step c) (w.mono fun _ => word_directSum W)
    obtain ⟨a', e'⟩ := V.fr_cls ι (fun j _ => (W₀.L.dsV ι j).f fun a => (z j a).step c) (w.mono fun _ k _ => word_directSum W₀ k)
    refine e.trans_le (((V.Λ ι).le_of_mor _ _ a a' (Scale.Mor.const (morLaws formLaws A) a zero_le_one (.of_forall fun j => ?_))).trans_eq e'.symm)
    have : W.L.e ((W.L.dsV ι j).f fun a => (z j a).step c) = ext (F.L j) (HarderNarasimhan.directSumSub fun a => (z j a).step c) :=
      (W.L.e_directSum _).trans <| Sub.ext fun x => Wc.crossedProduct_mem_directSum_iff.trans ⟨fun k => Sub.mem_pi.2 fun d => Wc.crossedProduct_mem_directSum_iff.2 fun a => k (a, d),
        fun k q => Wc.crossedProduct_mem_directSum_iff.1 (Sub.mem_pi.1 k q.2) q.1⟩
    have m := (FL _).ext_fam _ _ (HarderNarasimhan.directSumSub fun a => (z j a).step c) (S.r j) (S.places j)
    rw [← this] at m; clear this
    rwa [← rationalDescent_lattice_directSum (W₀ := W₀) fun a => (z j a).step c] at m
  · exact val_cls_le _ _ fun j => val_step_family_eq fun p => ((W.L.dsV ι j).hv _).symm
include LL E
theorem moves_steps_by_little_o_of_tame (t : S.Mat κ ι) (z : ℕ → A.M.F) (Wd) (ρ : ∀ j, S.P j → ι.ι j → GG Name) (ρ' : ∀ j, S.P j → κ.ι j → GG Name)
    (h : Tame t) (hz : Par b (P := fun _ => Unit) fun j _ => z j) (hb : WordsMoveStepsByLittleO b z Wd)
    (k : ∀ᶠ j in (b.U : Filter ℕ), ∀ p a' a, t j p a' a ≠ 0 → (ρ' j p a')⁻¹ * ρ j p a ∈ Wd j) :
    V.act t ((V.φ ι).fam fun p => W₀.S.par fun j a => A.mv (ρ j (p j) a) (z j)) =
      (V.φ κ).fam fun p => W₀.S.par fun j a => A.mv (ρ' j (p j) a) (z j) := by
  classical
  have pm : ∀ {Q : ℕ → Type} (r : ∀ j, Q j → GG Name), Par b fun j q => A.mv (r j q) (z j) := fun r => hz.imp fun _ k =>
    k.mono fun j a q => ⟨par_mv (a ()).1 _, le_of_eq_of_le (by rw [nrm, ← A.mv_zero (r j q), (A.isometry_mv _).dist_eq]; rfl) (a ()).2⟩
  have h₁ := pm fun j (q : S.P j × ι.ι j) => ρ j q.1 q.2
  have h₂ := pm fun j (q : S.P j × κ.ι j) => ρ' j q.1 q.2
  rw [act_eq h]
  refine (congrArg _ (fam_par h₁)).trans (Eq.trans ?_ (fam_par h₂).symm)
  refine lim_eq _ _ ((V.ac t h).comp (V.fr ι)) _ (par_rep h₁).1 (par_rep h₂).1 (fun c c' l => ?_) fun c => ?_
  · let s := fun j => Finset.univ.filter fun q : S.P j × κ.ι j × ι.ι j => t j q.1 q.2.1 q.2.2 ≠ 0
    let f := fun j (q : S.P j × κ.ι j × ι.ι j) => mvS ((ρ' j q.1 q.2.1)⁻¹ * ρ j q.1 q.2.2) ((z j).step c)
    have w := hz.choose_spec.mono (q := fun j => A.Word ((z j).step c)) fun j a => Arith.word_step (par_step (a ()).1 c)
    refine (ac_le FL LL E h (x := fun j p => (W₀.L.dsV ι j).f fun a => mvS (ρ j p a) ((z j).step c))
      (y := fun j p => (W₀.L.dsV κ j).f fun a => mvS (ρ' j p a) ((s j).sup (f j)))
      (w.mono fun _ a _ => word_directSum W₀ fun _ => Arith.word_act _ a)
      (w.mono fun _ a _ => word_directSum W₀ fun _ => Arith.word_act _ (Word.finsetSup _ fun _ _ => Arith.word_act _ a))
      (fun j => κ.ι j × ι.ι j) (fun j p n => single n.1 n.2 (if t j p n.1 n.2 = 0 then 0 else 1)) (fun j p n => t j p n.1 n.2)
      (fun j p => ?_) fun j p n => ?_).trans ((V.fr κ).f.monotone (cls_near _ fun ε e => ?_))
    · ext a' a
      rw [Matrix.sum_apply, Finset.sum_eq_single (a', a) (fun n _ e => by
        simp [single_apply_of_ne (h := fun x : n.1 = a' ∧ n.2 = a => e (Prod.ext x.1 x.2))]) (by simp)]
      by_cases e : t j p a' a = 0 <;> simp [e]
    · rw [rationalDescent_lattice_directSum, rationalDescent_lattice_directSum]
      refine directSum_map_le (W := A.toLeveledPartitionPartyModel) fun a' a e => ?_
      obtain ⟨rfl, rfl⟩ : n.1 = a' ∧ n.2 = a := by_contra fun x => e (single_apply_of_ne _ _ _ _ _ x)
      have := (A.act.hom (ρ' j p n.1)).mono (Finset.le_sup (f := f j) (s := s j) (b := (p, n)) (by simpa [s] using e))
      rwa [show f j (p, n) = _ from A.act.mul _ _ _ _, A.act.app_inv] at this
    · filter_upwards [hb c _ (lt_min e (sub_pos.2 l)), k] with j x y
      refine rel_fam fun p => (rel_map_le (W₀.L.dsV κ j).f.monotone (W₀.L.dsV κ j).hv _ _).trans (rel_fam fun a => ?_)
      refine (rel_map_le (f := mvS (ρ' j p a)) (fun _ _ => (A.act.hom _).mono) (Wc.val_mvS _) _ _).trans ?_
      refine (rel_anti_right _ ((z j).anti (by linarith [min_le_right ε (c - c')]))).trans
        ((rel_mono_left (Finset.sup_le fun q m => ?_) _).trans (x.trans (min_le_left _ _)))
      exact le_iSup₂_of_le _ (y _ _ _ (Finset.mem_filter.1 m).2) le_rfl
  · exact val_cls_le _ _ fun j => by
      refine (val_step_family_eq (v := val ((z j).step c)) fun p => ?_).trans (val_step_family_eq fun p => ?_).symm <;>
        exact val_cst fun a => Wc.val_mvS _ ((z j).step c)


end PeriodBoundConeSystems.Ga
