import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.TrivialZeros
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.LocalReciprocity
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.LocalValuation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Dictionary
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ArtinMapLemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.EulerFactors
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.Core
open _root_.ArtinAllFields.Cx Sh Filter
open ArtinSoluble hiding eps
variable {p : ℕ} [Fact p.Prime] {B : L.Base p}

theorem part_idele {K : IntermediateField ℚ Qb} [NumberField K] (w : Pl K) (x) : part {w} (L.Op.idele w x : (Af K)ˣ) = L.Op.idele w x := Units.ext <| Z.K.Ad.ev_ext fun v => by
  rw [Lc.ev_part]; split_ifs with h
  exacts [rfl, (L.Op.AdelicRules.ev_idele_ne h _).symm]

theorem val_part {K : Type} [Field K] [NumberField K] (w : Pl K) (S : Set (Pl K)) (a : (Af K)ˣ) : Z.K.Ad.val w (part S a).val = if w ∈ S then Z.K.Ad.val w a.val else 1 := by
  change Valued.v (ev w _) = _
  rw [Lc.ev_part]; split_ifs
  exacts [rfl, map_one _]

theorem frame_spec {𝔈 : L.Loc.Curve p} {k : Type} [Field k] [NumberField k] {Q : L.Op.Quad p k 𝔈} {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K]
    {ι : Type} [Fintype ι] [DecidableEq ι] {𝒦 : ι → L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] (X : L.Op.Frame Q K 𝒦) {v g} {π : Af K →+* 𝒦 v} {w} (c : BlockExistence.IsCompletionAt π w)
    (h : ∀ x : K, (X.π v (algebraMap K _ x) : PadicAlgCl p) = B.j ((g : GQ) x.1)) (h' : ∀ x : K, (π (algebraMap K _ x) : PadicAlgCl p) = B.j (g x.1)) :
    X.π v = π ∧ X.pl v = w ∧ ∀ z, π (X.inc v z).val = z ∧ part {w} (X.inc v z : (Af K)ˣ) = X.inc v z ∧ ∃ P, IsWeil (K := K) P (B.toZ.loc g (L.art (𝒦 v) z)) (X.inc v z) := by
  obtain rfl : X.π v = π := RingHom.ext fun x => Z.K.Ad.denseRange_algebraMap.induction_on x (isClosed_eq (X.cont v) c.cont) fun a => Subtype.ext ((h a).trans (h' a).symm)
  obtain rfl : X.pl v = w := by_contra fun n => by
    have : X.iso v (ev (X.pl v) (idem {X.pl v})) = 0 := (X.π_eq v _).symm.trans ((c.ker (idem {X.pl v})).2 (by simp [Z.K.Ad.ev_idem, Ne.symm n]))
    simp [Z.K.Ad.ev_idem] at this
  refine ⟨rfl, rfl, fun z => ?_⟩
  obtain ⟨P, a, e, k⟩ := L.Op.CentralCharacterReciprocity.exists_symbol B (g := g) (X.homeo v) (fun x => by rw [← h, X.π_eq]; rfl) z
  rw [X.inc_eq, X.π_eq]
  refine ⟨(X.iso v).eq_symm_apply.1 (L.Op.AdelicRules.ev_idele _), part_idele _ _, P, ?_⟩
  rw [e]
  exact ⟨part_idele (K := K) _ _, a, k, L.Op.AdelicRules.ev_idele (K := K) _⟩

section
variable {K : Type} [Field K] [NumberField K] {L : L.PField p} [FiniteDimensional ℚ_[p] L] {π : Af K →+* L} {v : Pl K} (c : BlockExistence.IsCompletionAt π v) (X : Side p K) {x : (Af K)ˣ}
  (h : part {v} x = x)
include c X h

theorem cyc_eps (k : ℤ) : EF.Op.cyc (π x.val ^ k) = (eps p .univ ℤ_[p] x ^ k).val := by
  rw [EF.Op.cyc, c.eps_eq' X h]; exact Function.leftInverse_invFun (f := fun z : ℤ_[p] => (z : ℚ_[p])) Subtype.val_injective _

theorem d_eps [Fact (7 ≤ p)] [ArtinSoluble.L.HasQuad L] (𝒯 : An.Torus L) {z : Lˣ} (e : π x.val = z) : 𝒯.d (𝒯.S.π z) = MC.unitLog₂ (eps p .univ ℤ_[p] x) := by
  obtain ⟨w, rfl⟩ := ArtinSoluble.L.Blk.recip_surjective z
  have := cyc_eps c X h 1
  rw [zpow_one, zpow_one, e, Find.cyc_eq (ArtinSoluble.L.Blk.algNorm_recip w)] at this
  exact (𝒯.d_loc w).trans (congrArg _ (Units.ext this))
end

variable {E : ImagQuad p} {F : Fld E} (𝔫 : Num F) {T : F.Lev}

theorem weil_cl {P g} {a : (Af 𝔫.K)ˣ} (h : IsWeil P g a) (w : FieldType₂.under 𝔫.fld P ∈ wild p 𝔫.K) : T.art (𝔫.toH T a) = cl F.G T.set (ofAbsGaloisRat p g) := by
  have mem : ofSeq p (fun _ => g) ∈ (Place.ofSeq p fun _ => P).D ∧ ofSeq p (fun _ => g) ∈ F.G := StageFunctoriality.mem_loc ((FixedFieldPlaces.ae 𝔫).mono fun m e => (FixedFieldPlaces.sym_up e h).mem)
  obtain ⟨m, b⟩ := (𝔫.mem_lev T (F.prime (.ofQ p P))).exists
  have : Place.ofQ p P ∈ T := by simpa using b.1 (by rw [Num.pl, 𝔫.gen_const]; exact (𝔫.isLev T m).wild w)
  rw [FixedFieldPlaces.wildPartLimit_apply, ← h.1, part_part, Set.inter_singleton_of_mem w, h.1, 𝔫.lim_weil T _ _ _ fun _ => h]
  exact (T.artin_loc this ⟨_, mem.2⟩ mem.1).trans (cl_coe (K := F.G) (S := T.set) ⟨_, mem.2⟩).symm

variable {v : B.PrimesAboveP F.K} {𝒯 : An.Torus v.K} {π : T.LevelClassGroup →ₜ* 𝒯.G} (at_ : 𝒯.IsGlobalTwistAt T π)
include at_

theorem art_toH_eq_of_isWeil {z P} {a : (Af 𝔫.K)ˣ} {ϱ : Af 𝔫.K →+* v.K} {w} (c : BlockExistence.IsCompletionAt ϱ w) (e : ϱ a.val = Units.val z) (pt : part {w} a = a)
    (h : IsWeil P (B.toZ.loc (toAbsoluteGalois p v.emb) (L.art v.K z)) a) : π (T.art (𝔫.toH T a)) = 𝒯.S.π z := by
  obtain n | rfl := ne_or_eq (FieldType₂.under 𝔫.fld P) w
  · obtain rfl : a = 1 := by rw [← h.1, ← pt, part_part, Set.singleton_inter_of_notMem (s := {w}) n]; exact Units.ext (Z.K.Ad.ev_ext fun _ => by rw [Lc.ev_part]; simp)
    obtain rfl : z = 1 := Units.ext (e.symm.trans ϱ.map_one)
    simp only [map_one]
  have conj (s) : cl F.G T.set (ofAbsGaloisRat p (B.toZ.loc (toAbsoluteGalois p v.emb) s)) = cl F.G T.set (B.dec v.emb s) := by
    obtain ⟨g, e, -⟩ := B.dec₀_spec s
    rw [← ArtinSoluble.System.cl_conj (g := (ofAbsGaloisRat p (toAbsoluteGalois p v.emb))⁻¹ * v.emb) ((BlockExistence.mem_G 𝔫).2 (by simp)) (B.dec v.emb s), L.Op.CentralCharacterReciprocity.loc_eq, B.dec_apply, e]
    simp [mul_assoc]
  obtain ⟨w, e⟩ := L.Blk.recip_surjective z
  rw [weil_cl 𝔫 h (c.wild p), conj]
  refine .trans (congrArg π ?_) ((at_.here w).trans (congrArg _ e))
  let f := (toCl F.G T.set).comp (B.loc F.K v.emb)
  have := Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker f.toMonoidHom) (isClosed_singleton.preimage f.continuous)
    (QuotientGroup.eq.1 ((L.mk_art_eq_artin v.K z).trans ((L.Blk.recip_eq_iff w z).1 e)))
  exact (cl_coe (K := F.G) (B.loc F.K v.emb _)).trans ((f.toMonoidHom.eq_iff.2 this).symm.trans (cl_coe (K := F.G) (B.loc F.K v.emb _)).symm)

theorem art_toH_part_wild_sdiff_eq_one {a : (Af 𝔫.K)ˣ} (un : ∀ w, Z.K.Ad.val w a.val = 1) : π (T.art (𝔫.toH T (part (wild p 𝔫.K \ {𝔫.pl (F.prime (B.place v.emb)) 0}) a))) = 1 := by
  rw [← FixedFieldPlaces.prod_part a ((𝔫.isLev T 0).finite.subset (Set.diff_subset.trans (𝔫.isLev T 0).wild)), map_prod, map_prod, map_prod]
  refine Finset.prod_eq_one fun w m => ?_
  rw [Set.Finite.mem_toFinset] at m
  obtain ⟨P, rfl⟩ := FieldType₂.under_surjective 𝔫.fld w
  have u : Z.K.Ad.val (FieldType₂.under 𝔫.fld P) (part {FieldType₂.under 𝔫.fld P} a).val = 1 := by rw [val_part, un, ite_self]
  obtain ⟨g, w, i, f⟩ : ∃ g, IsWeil P g (part {FieldType₂.under 𝔫.fld P} a) ∧ g ∈ P.I ∧ g ∈ 𝔫.fld.fixingSubgroup :=
    ⟨_, ⟨by rw [part_part, Set.inter_self], GlobalReciprocity.ArtinSymbolMap.sym (k := 𝔫.fld) P (part {FieldType₂.under 𝔫.fld P} a :), rfl, congrArg Units.val (GlobalReciprocity.ArtinSymbolMap.localReciprocity_symbol (k := 𝔫.fld) P _).symm⟩,
      GlobalReciprocity.ArtinSymbolMap.sym_mem_I (k := 𝔫.fld) u, (GlobalReciprocity.ArtinSymbolMap.sym_mem _ _).2⟩
  obtain ⟨v', c, mc, e⟩ := (B.isReps F.K).surj (.ofQ p P) ((Place.char_ofSeq _).trans (by rw [(FieldType₂.under_wild _ P).1 m.1]; rfl))
  rw [weil_cl 𝔫 w m.1, ← ArtinSoluble.System.cl_conj (K := F.G) (inv_mem mc), inv_inv]
  refine at_.away v' ?_ _ ⟨Place.mem_I_smul.1 (e ▸ Place.ofAbsGaloisRat_mem_I_ofQ.2 i), F.G.mul_mem (F.G.mul_mem (inv_mem mc) ((BlockExistence.mem_G 𝔫).2 (by rwa [toAbsGaloisRat_ofAbsGaloisRat]))) mc⟩
  rintro rfl
  exact m.2 (F.prime_eq_iff.2 ⟨c, mc, e⟩ ▸ (𝔫.gen_const P 0).symm)

omit at_ in
variable (π) in
theorem exists_class : ∃ ϖ : StageIndex₂ → (Af 𝔫.K)ˣ → 𝒯.G, (∀ i, IsClassFn (𝔫.lev T i.2) (ϖ i)) ∧
    (∀ᶠ i in StageUltrafilter₃, ∀ x a, part (wild p 𝔫.K) a = a → π (T.art (𝔫.toH T a)) = 1 → ϖ i (x * a) = ϖ i x) ∧ ∀ U : OpenSubgroup 𝒯.G, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃,
      (∀ x a, part (wild p 𝔫.K) a = a → ϖ i (x * a) / (ϖ i x * π (T.art (𝔫.toH T a))) ∈ U) ∧
      ∀ x, ∃ c : T.LevelClassGroup, MC.Th.cls 𝔫 (U.comap π.toMonoidHom π.continuous) i.2 x = c ∧ ϖ i x / π c ∈ U := by
  let V (j : ℕ) := (powMonoidHom (p ^ j) : 𝒯.G →* 𝒯.G).range
  let f (j) := (QuotientGroup.mk' (V j)).comp π.toMonoidHom
  choose χ cl lim using fun j => 𝔫.exists_chrCl T (f := f j) ((GlobalReciprocity.smooth_mk (IsFiniteZpModule.isOpen_range_pow 𝒯.G j)).comp_continuous π.continuous)
  have wd (j) : ∀ᶠ m in NatHyperfilter, ∀ a, χ j m (part (wild p 𝔫.K) a) = π (T.art (𝔫.toH T a)) := Fld.eventually_forall fun a => by
    filter_upwards [lim j fun m => part (wild p 𝔫.K) (a m), FixedFieldPlaces.chr_spec 𝔫 T (Λ := MonoidAlgebra ℤ (𝒯.G ⧸ V j)) j fun m => part (wild p 𝔫.K) (a m)] with m e k
    obtain ⟨c, k⟩ := k ((MonoidAlgebra.of ℤ _).toHomUnits.comp ((f j).comp (T.art : T.H →* T.LevelClassGroup))) fun h => by
      rw [MonoidHom.comp_apply, ← map_pow]
      exact (congrArg _ ((QuotientGroup.eq_one_iff (N := V j) (π (T.art h) ^ p ^ j)).2 ⟨_, rfl⟩)).trans (map_one _)
    rw [c.wild] at k
    rw [e, (𝔫.isLimCl T).unram _ (.of_forall fun m w n => by rw [val_part, if_neg fun h => n ((𝔫.isLev T m).wild h)])]
    exact MonoidAlgebra.of_injective (congrArg Units.val k).symm
  have uu {P : StageIndex₂ → Prop} (h : ∀ᶠ j in NatHyperfilter, ∀ᶠ m in NatHyperfilter, P (j, m)) : ∀ᶠ i in StageUltrafilter₃, P i := h
  refine ⟨fun i x => (χ i.1 i.2 x).out, fun i => ⟨(cl _ _).1.comp _, fun x z => congrArg _ ((cl _ _).2 x z), fun x z m => congrArg _ ((cl _ _).3 x z m)⟩,
    uu (.of_forall fun j => (wd j).mono fun m h x a w e => congrArg Quotient.out ?_), fun U => uu ?_⟩
  · rw [map_mul, ← w, h, e]; exact mul_one (χ j m x)
  obtain ⟨n, pw⟩ := IsFiniteZpModule.exists_pow_mem U
  filter_upwards [(eventually_ge_atTop n).filter_mono (show ↑NatHyperfilter ≤ atTop from Nat.hyperfilter_le_atTop)] with j l
  have le {a b : 𝒯.G} (e : (a : _ ⧸ V j) = b) : a / b ∈ U := by
    obtain ⟨c, e⟩ := QuotientGroup.eq_iff_div_mem.1 e
    rw [← e, powMonoidHom_apply, ← Nat.sub_add_cancel l, pow_add, pow_mul]; exact pw _
  refine ((wd j).mono fun m h x a w => le ?_).and (Fld.eventually_forall fun x => ((MC.Th.cls_lim 𝔫 _ x).and (lim j x)).mono fun m h => ⟨_, h.1, le ((Quotient.out_eq _).trans h.2)⟩)
  rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq', ← h, w, map_mul]

end ArtinAllFields.EF.An.Core
