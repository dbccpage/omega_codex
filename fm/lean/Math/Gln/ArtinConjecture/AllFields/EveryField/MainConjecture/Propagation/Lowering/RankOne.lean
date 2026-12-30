import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Lowering.Representation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Defs
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.Lw
open CategoryTheory IsLocalRing Sh _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.OperatorCalculus (tens)
open _root_.ArtinAllFields.Pat.RankOne₂ (NullMapsInDegree comp_mem_null_of_right comp_mem_null_of_left)
open _root_.ArtinAllFields.EF.Sh.OperatorProjectors (HAt hm hr)
variable {p n n' N : ℕ} [hp : Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {A L : Type} [CommRing A] [ArtinSoluble.CA.IsCNL A] [Field L]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {x : StageRingProduct R →+* A} (g : A →+* L) {j : ℤ}
variable {W C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing C] [ArtinSoluble.CA.IsCNL C] [Algebra A C] [∀ j, Algebra W (R j)] {z : Datum 1 (StageRingProduct R) S}

theorem residue_one (l : Pat.IsLim StageUltrafilter₃ x) {a : StageRingProduct R} (h : ∀ i, IsNilpotent (a i - 1)) : residue A (x a) = 1 := by
  refine Ideal.Quotient.eq.2 fun u => ?_
  obtain ⟨b, e⟩ := l.surj.exists.1 u.exists_right_inv
  have : IsUnit (1 - (a - 1) * b) := Pi.isUnit_iff.2 fun i => ((Commute.all _ (b i)).isNilpotent_mul_right (h i)).isUnit_one_sub
  simpa [e] using this.map x

theorem residue_chr (l : Pat.IsLim StageUltrafilter₃ x) {y : Datum N (StageRingProduct R) S} (ok : y.Ok) {δ : ArtinAllFields.Pt (OO W) (S.Tor N) A} (un : y.Under x δ) (k c) :
    residue A (δ.chr (S.glob k c)) = 1 := by
  obtain ⟨φ, a, b⟩ := un
  change residue A (δ (ArtinSoluble.Iwasawa.of _ (S.emb k (S.sec c)))) = 1
  rw [← Pat.lim_of (W := W) (g := fun _ => S.emb k (S.sec c)) tendsto_const_nhds, b]
  exact residue_one l fun i => by rw [a]; exact (FixedFieldPlaces.nil_iff (ok.ring _) _).2 ((ok.small i).δ k _)

theorem exists_fixed (dp : S.IsDeep) (w : Pl D.K) : ∃ v ∈ fixedPrimes F, (∀ m, D.pl v m = w) ∧ (w ∉ wild p _ → v ∉ S.primes) := by
  obtain ⟨P, rfl⟩ := FieldType₂.under_surjective D.fld w
  have e (m) : D.pl _ m = _ := D.gen_const P m
  refine ⟨_, ⟨P, rfl⟩, e, fun n k => ?_⟩
  rw [← e 0, (FixedFieldPlaces.stagePlace_mem_wild_iff D _ 0).1] at n
  obtain ⟨m, l⟩ := (FixedFieldPlaces.le_depth D ((dp _ (S.mem_primes.1 k)).resolve_left n) (depth p (FieldType₂.under D.fld P) + 1)).exists
  rw [e] at l
  exact Nat.not_succ_le_self _ l

theorem exists_zero (l : Pat.IsLim StageUltrafilter₃ x) (full : S.Full) (ok : z.Ok) : ∃ (m : ℕ) (V : List (Pl D.K)) (v : Pl D.K → F.Prime) (r : Pl D.K → StageRingProduct R), ¬ p ∣ m ∧
    (∀ w ∈ V, v w ∈ fixedPrimes F ∧ v w ∉ S.primes) ∧ (∀ w, residue A (x (r w)) = 1) ∧ ∀ᶠ i in StageUltrafilter₃, ∀ (T : D.Ops 1 S R) (c : StageRingProduct R), OnZero D z i (T i) (c i) →
      (stOp D z i ((T - c • 1) * (V.map fun w => geo m (-D.hecke 1 S R (v w) 1) (r w • 1)).prod)).asHom ∈ NullMapsInDegree (stageComplex₃ D z i) (stageComplex₃ D z i) ⊥ 0 := by
  obtain ⟨m, V, nd, tame, h⟩ := exists_primes D.X
  obtain ⟨B⟩ := Pat.exists_uBasis full.ample
  choose v fix pl off using exists_fixed D ok.deep
  choose e ord using fun i => FixedFieldPlaces.exists_chrs_pow_prime_pow_eq_one D ok i 0
  have nil (i a) : IsNilpotent ((D.stageCharacter₂ z i 0 a).val - 1) := FixedFieldPlaces.nil_of_pow (ok.ring _) (congrArg Units.val (ord i a))
  have ex (i : StageIndex₂) : ∃ ρ : Representation (R i.1) (GA D.K 1) ((stageComplex₃ D z i).homology 0),
      (∀ w ∉ D.lev S i.2, Sh.OperatorProjectors.hAlg 0 (stageComplex₃ D z i) ((Oper.hecke D.X _ w 1).on _ ∅) = -ρ (lat w)) ∧
      ∀ g ∈ Zeta.latOne p (D.lev S i.2) ⊔ D.X.emb.range, ∃ a, ρ g = algebraMap (R i.1) _ (D.stageCharacter₂ z i 0 a) := by
    obtain ⟨ρ, a, b⟩ := exists_rep D.X (Ψ := D.X.sys _ ∅) (admissible_rank_one_stage D ok i) (Pat.RankOne₂.ord_one D.X _ (D.stageCharacter₂ z i) ∅) D.X.valid_sys.isDifferentialGraded₂
    exact ⟨ρ, fun w n => (congrArg _ (on_hecke D z i n 1)).trans (a w n), b⟩
  choose ρ hk sc using ex
  have pic : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ g : GA D.K 1, g ^ m ∈ Zeta.latOne p (D.lev S i.2) ⊔ D.X.emb.range := Pat.StageUltrafilter₃.of_forall fun _ => by
    filter_upwards [B.stage, FixedFieldPlaces.ae_same D, FixedFieldPlaces.placeToStage_lev D S] with k b s lv
    refine (h (D.isLev S k)).2 (b.pic.imp fun _ => .imp_right fun b a => ?_)
    obtain ⟨u, b⟩ := b (FixedFieldPlaces.up F D.fld k a)
    exact (s.map_princ' u).imp fun _ e => by rwa [← s.isSUnit_image_iff, lv, ← e, map_mul, map_pow, s.right]
  obtain ⟨a, ha⟩ := Filter.skolem.1 (pic.mono fun i => exists_roots (ρ i) nd (ord i) (nil i) (sc i))
  have out : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ w ∈ V, w ∉ D.lev S i.2 := V.finite_toSet.eventually_all.2 fun w k =>
    Pat.StageUltrafilter₃.of_forall fun _ => (D.mem_lev S (v w)).mono fun m e => pl w m ▸ e.not.2 (off w (tame w k))
  refine ⟨m, V, v, fun w i => D.stageCharacter₂ z i 0 (a i w), nd, fun w k => ⟨fix w, off w (tame w k)⟩, fun w => residue_one l fun i => nil i _, ?_⟩
  filter_upwards [ha, out] with i ha out T c on
  obtain ⟨H, hH, sm, fin⟩ : ∃ H : D.Ops 1 S R →+* Module.End (R i.1) ((stageComplex₃ D z i).homology 0), (∀ T, H T = Sh.OperatorProjectors.hAlg 0 (stageComplex₃ D z i) ((T i).on _ ∅)) ∧
      (∀ c : StageRingProduct R, H (c • 1) = algebraMap _ _ (c i)) ∧ ∀ T, (∀ u, H T u = 0) → (stOp D z i T).asHom ∈ NullMapsInDegree (stageComplex₃ D z i) (stageComplex₃ D z i) ⊥ 0 :=
    ⟨(Sh.OperatorProjectors.hAlg 0 _).toRingHom.comp (stOp D z i), fun _ => rfl, fun c => by
      rw [RingHom.comp_apply, stOp_smul, RingHom.map_one]; exact (Sh.OperatorProjectors.hAlg 0 _).commutes (c i),
      fun T => mem_nullHomotopic_of_homologyMap_eq_zero D.X (Ψ := D.X.sys _ ∅) (admissible_rank_one_stage D ok i) (Pat.RankOne₂.ord_one D.X _ (D.stageCharacter₂ z i) ∅) D.X.valid_sys.isDifferentialGraded₂⟩
  refine fin _ fun u => ?_
  rw [H.map_mul, map_list_prod, List.map_map, List.map_congr_left (g := fun w => geo m (ρ i (lat w)) (algebraMap (R i.1) _ (D.stageCharacter₂ z i 0 (a i w)))), H.map_sub, sm,
    Module.End.mul_apply, LinearMap.sub_apply, sub_eq_zero, hH]
  · refine on _ fun w n => ?_
    have := ha V w ((h (D.isLev S _)).1 w n) u
    rwa [← hk i w n] at this
  · intro w k
    rw [Function.comp_apply, map_geo, sm, H.map_neg, hH, Num.hecke, pl, hk i w (out w k), neg_neg]

theorem hm_comp_patF_eq_zero_of_mem_nl {B : Type} [CommRing B] (a : A →+* B) (b : B →+* L) {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (f : Y ⟶ Y)
    (h : (tens a).cx.map ((patchingFunctor x).map f) ∈ NullMapsInDegree _ _ ⊥ j) : hm (b.comp a) j ((patchingFunctor x).map f) = 0 := by
  have e := Functor.isoWhiskerRight (nonempty_patF_comp_tens_iso x a).some (tens b).cx ≪≫ (nonempty_patF_comp_tens_iso (a.comp x) b).some ≪≫ (nonempty_patF_comp_tens_iso x (b.comp a)).some.symm
  exact hm_eq_zero_of_mem_nl _ ((congrArg (· ∈ NullMapsInDegree _ _ ⊥ j) (NatIso.naturality_1 e f)).mp (comp_mem_null_of_right (comp_mem_null_of_left (coeff_map_mem_nl (tens b) h) _) _))

def Resolved {B : Type} [CommRing B] (Y : ArtinAllFields.OperatorCalculus.Cx B) : Prop := ∃ (P : ArtinAllFields.OperatorCalculus.Cx B) (n : ℤ → ℕ) (_ : ∀ k, Module.Basis (Fin (n k)) B (P.X k)) (𝔠 : Ideal B)
  (ε : P.X 0 →ₗ[B] B ⧸ 𝔠), Pat.RankOne₂.IsRes P ε ∧ Pat.RankOne₂.Dom P Y

def IsSmallComplex (G : Type) [Fintype G] {B : Type} [CommRing B] (Y : ArtinAllFields.OperatorCalculus.Cx B) : Prop := ∃ g : G → Y.X 0, ∀ y, ∃ r : G → B, y - ∑ j, r j • g j ∈ CyclicPatchedModules.boundary₂ Y ⊥ 0

theorem few_pic_ordinaryComplex {K K' B : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [CommRing B] [Algebra ℤ_[p] B] {X : Side p K} {X' : Side p K'}
    [Fintype (Zeta.RankOneChains.Pic X (wild p K))] {κ : X.KroneckerData W} {κ' f g} (s : StageRingComparison.SameKroneckerClass κ X' κ' f g) {T} {δ : Fin 1 → (Af K')ˣ →* Bˣ} (c : IsChar p T δ) (𝒜) :
    IsSmallComplex (Zeta.RankOneChains.Pic X (wild p K)) (Pat.ordinaryComplex X' T δ 𝒜) := by
  obtain ⟨e⟩ : Nonempty (Zeta.RankOneChains.Pic X (wild p _) ≃ Zeta.RankOneChains.Pic X' (wild p _)) := by cases s; exact ⟨.refl _⟩
  exact (exists_gens X' e ⟨c.lev, c.nil, fun _ => c.smooth 0⟩ (Pat.RankOne₂.ord_one X' T δ 𝒜) (Pat.isDG_ordinaryChains X' T δ 𝒜) :)

theorem Resolved.rigid {Λ B : Type} [CommRing Λ] [CommRing B] {Y : ArtinAllFields.OperatorCalculus.Cx Λ} (r : Resolved Y) {δ : Λ →+* A} {Z} (M : ArtinAllFields.OperatorCalculus.Lift δ Y Z) {a : A →+* B}
    (fl : (a.comp δ).Flat) {f : Z ⟶ Z} (h : f ∈ NullMapsInDegree _ _ ⊥ 0) : (tens a).cx.map f ∈ NullMapsInDegree _ _ ⊥ j := by
  obtain ⟨P, n, b, _, ε, res, dom⟩ := r
  exact rigid_flat (M.C.comp (tens a)) fl b res dom ((tens a).cx.mapIso M.e) (coeff_map_mem_nl _ h) j

variable (κ : Pat.KroneckerClassFamily E W)
include κ

include D in
theorem resolved (full : S.Full) : Resolved (Pat.pat (Pat.lim W (S.Tor 1)) (Pat.stY W (.id (S.Tor 1)) ∅)) := by
  obtain ⟨U⟩ := Pat.exists_uBasis full.ample
  obtain ⟨P, n, b, ε, res, n0, dom⟩ := Pat.RankOne₂.exists_model W full.ample.hypU U (.id (S.Tor 1)) ⟨.id _, fun _ => rfl⟩ ∅
  obtain ⟨κ', kr⟩ := D.exists_isEventuallySameKernel κ
  have := Zeta.RankOneChains.finite_pic D.X (wild p _)
  have := Fintype.ofFinite (Zeta.RankOneChains.Pic D.X (wild p _))
  have few : ∀ᶠ i in StageUltrafilter₃, IsSmallComplex (Zeta.RankOneChains.Pic D.X (wild p _)) (Pat.stY W (.id (S.Tor 1)) ∅ i) :=
    Pat.StageUltrafilter₃.of_forall fun k => kr.same.mono fun m s => few_pic_ordinaryComplex s (Pat.isChar W (.id (S.Tor 1)) (k, m)) _
  obtain ⟨c, -⟩ := Pat.RankOne₂.exists_basis_toMatrix_pL (Pat.lim W (S.Tor 1)) b
  exact ⟨_, n, c, _, ε, res, (dom_pat_of_eventually_span (Pat.isLim W (S.Tor 1)) b res n0 dom (fun _ => Pat.RankOne₂.cx_pos _ (by omega)) few :)⟩

theorem exists_resolved [∀ j, Module.Finite W (R j)] (l : Pat.IsLim StageUltrafilter₃ x) (full : S.Full) (ok : z.Ok) {δ : ArtinAllFields.Pt (OO W) (S.Tor 1) A} (un : z.Under x δ) :
    ∃ (Y : _) (_ : ArtinAllFields.OperatorCalculus.Lift δ Y (D.patchedFlagComplex x ⊥ z)), Resolved Y := by
  obtain ⟨κ', kr⟩ := D.exists_isEventuallySameKernel κ
  have lift : ∀ N ≠ 0, ∀ {z : Datum N (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor N) A}, z.Ok → z.Under x δ →
      Nonempty (ArtinAllFields.OperatorCalculus.Lift δ (Pat.pat (Pat.lim W (S.Tor N)) (Pat.stY W (.id (S.Tor N)) ∅)) (D.patchedFlagComplex x ⊥ z)) := by
    rintro (_ | N) ne z δ ok un
    · exact (ne rfl).elim
    obtain ⟨M, -⟩ := kr.lift (S := S) (N := N) (𝒮 := ∅) (𝒜 := ⊥) (.inl (by ext; simp [Num.supp])) ok l un
    exact ⟨M⟩
  exact ⟨_, (lift 1 one_ne_zero ok un).some, resolved D κ full⟩

variable {y : Datum (n + 1) (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor (n + 1)) A} (h : AtSeed C x y δ) (ok : z.Ok) {k} (hz : z.δ 0 = y.δ k) (f : C →+* L) (h0 : (p : L) ≠ 0)
include h ok hz h0

theorem rep_zero {T} (e : ∀ᶠ i in StageUltrafilter₃, (stOp D z i T).asHom ∈ NullMapsInDegree (stageComplex₃ D z i) (stageComplex₃ D z i) ⊥ 0) : rep D x (f.comp (algebraMap A C)) j z T = 0 := by
  have := h.finite
  obtain ⟨ι, hι⟩ : ∃ ι : S.Tor 1 →ₜ* S.Tor (n + 1), ∀ a, ι a = S.emb k (a 0) := ⟨(S.emb k).comp ⟨Pi.evalMonoidHom _ 0, continuous_apply 0⟩, fun _ => rfl⟩
  have un : z.Under x (δ.pull ι) := by
    obtain ⟨φ, a, b⟩ := h.under
    refine ⟨fun i => (φ i).comp (Pat.StageRing.push W i.1 ι), fun i => Fin.forall_fin_one.2 fun c => ?_, fun c => (congrArg δ (Pat.lim_push (W := W) ι c).symm).trans (b _)⟩
    rw [hz, ← a, AlgHom.comp_apply, Pat.StageRing.push_of, ← show ι (S.emb 0 c) = S.emb k c from hι _]; rfl
  obtain ⟨B, _, a, b, eq, fl⟩ : ∃ (B : Type) (_ : CommRing B) (a : A →+* B) (b : B →+* L), b.comp a = f.comp (algebraMap A C) ∧
      (a.comp (Ideal.Quotient.lift _ δ h.tf)).Flat :=
    ⟨_, _, _, IsLocalization.lift (M := ((maximalIdeal C).under A).primeCompl) (g := f.comp (algebraMap A C))
      fun u => (notMem_maximalIdeal.1 u.2).map f, IsLocalization.lift_comp _, h.flat⟩
  let c := algebraMap B (Localization.Away (p : B))
  have fc : c.Flat := RingHom.flat_algebraMap_iff.2 inferInstance
  have fl : ((c.comp a).comp (δ.pull ι)).Flat := (CyclicPatchedModules.LocalRingTheory.flat_push (p := p) (A := OO W) ι (MonoidHom.pi fun _ => Pi.evalMonoidHom _ k) fun t =>
    funext (Fin.forall_fin_one.2 (by rw [hι]; exact Pi.mulSingle_eq_same (M := fun _ => S.H) k _))).comp
    (flat_tors (p := p) ((c.comp a).comp (x.comp (algebraMap ℤ_[p] _))) (fl.comp fc) (map_natCast c p ▸ IsLocalization.Away.algebraMap_isUnit (p : B)))
  obtain ⟨b', hb⟩ : ∃ b' : _ →+* L, b'.comp c = b := ⟨_, IsLocalization.Away.lift_comp (p : B) (g := b) (by simpa using h0)⟩
  obtain ⟨Y, M, r⟩ := exists_resolved D κ h.lim h.large.toFull ok un
  rw [← eq, ← hb, RingHom.comp_assoc, ← hm_oop_eq_rep]
  exact ocx_oop_of_patF_stCx D z (fun Y f => (tens (c.comp a)).cx.map f ∈ NullMapsInDegree _ _ ⊥ j → hm (b'.comp (c.comp a)) j f = 0) (hm_comp_patF_eq_zero_of_mem_nl (c.comp a) b' _)
    (r.rigid M fl (oop_mem_nl_of_eventually_stOp D z h.lim e))

open Polynomial in
theorem exists_cut : ∃ (V : List (Pl D.K)) (v : Pl D.K → F.Prime) (Q : Pl D.K → A[X]), (∀ w ∈ V, v w ∈ fixedPrimes F ∧ v w ∉ S.primes) ∧ (∀ w, (Q w).Monic) ∧
    (∀ w i c, IsUnit ((Q w).eval (δ.chr (S.glob i c)).1)) ∧ ∀ (T : D.Ops 1 S R) (c : StageRingProduct R), (∀ᶠ i in StageUltrafilter₃, OnZero D z i (T i) (c i)) → ∀ j u,
      letI g := f.comp (algebraMap A C)
      letI ε := (V.map fun w => aeval (-rep D x g j z (D.hecke 1 S R (v w) 1)) ((Q w).map g)).prod
      rep D x g j z T (ε u) = g (x c) • ε u := by
  obtain ⟨m, V, v, r, nd, fix, one, e⟩ := exists_zero D h.lim h.large.toFull ok
  refine ⟨V, v, fun w => geo m X (.C (x (r w))), fix, fun w => (monic_X_sub_C (x (r w))).of_mul_monic_right ?_, fun w i c => ?_, fun T c on j u => ?_⟩
  · simp only [geo]
    rw [geom_sum₂_mul, ← map_pow]
    exact monic_X_pow_sub_C _ fun z => nd (z ▸ dvd_zero p)
  · rw [← residue_ne_zero_iff_isUnit, ← coe_evalRingHom, map_geo, map_geo, coe_evalRingHom, eval_X, eval_C, one, residue_chr h.lim h.ok h.under]
    have : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 nd))
    simpa [geo] using this.map ((residue A).comp (x.comp (algebraMap ℤ_[p] _)))
  have := rep_zero (j := j) D κ h ok hz f h0 ((e.and on).mono fun i a => a.1 T c a.2)
  revert u this
  generalize f.comp (algebraMap A C) = g
  intro u e
  rw [map_mul, map_list_prod, List.map_map, map_sub, rep_smul, map_one] at e
  have k (w) : aeval (-rep D x g j z (D.hecke 1 S R (v w) 1)) ((geo m X (.C (x (r w)))).map g) = rep D x g j z (geo m (-D.hecke 1 S R (v w) 1) (r w • 1)) := by
    rw [← coe_mapRingHom, map_geo, map_geo, map_geo, rep_smul, map_one, map_neg, coe_mapRingHom, map_X, map_C, aeval_X, aeval_C]; rfl
  simp only [k]
  exact sub_eq_zero.1 (LinearMap.congr_fun e u)

end ArtinAllFields.EF.MC.MainConjecturePropagation.Lw
