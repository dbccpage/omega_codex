import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Assembly
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Descent.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.PointAlgebra
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.BaseField
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleFiniteness
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt IsLocPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {K : Fld E} {A R C O : Type} [CommRing R] [IsCNL R] [CommRing C] [IsCNL C] [CommRing O] [IsCNL O]
  {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} {𝔬 : FieldChoices 𝔨 𝔫} {S₀ : F.Lev}

theorem coeff_measureRingMap_classGroup (f : R →+* C) [IsLocalHom f] (θ : 𝔸 R S₀.LevelClassGroup) (U g k) : co (measureRingMap f θ) U g k = f (co θ U g k) := by
  rw [co, measureRingMap, Iwasawa.coeff_proj_mapCoeff, 𝕆.coeff_map, co]

theorem artinian {W : Type} [CommRing W] [IsScal p W] {f : W →+* C} (fin : f.Finite) {e : ℕ} (nil : (p : C) ^ e = 0) : IsArtinianRing C :=
  isArtinianRing_iff_krullDimLE_zero.2 <| .mk₀ fun I h => Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' f fin.to_isIntegral I <|
    (h.comap f).isMaximal fun z => NeZero.ne (p : W) (z.le (by rw [Ideal.mem_comap, map_natCast]; exact h.mem_of_pow_mem e (nil ▸ zero_mem _)))

theorem IsCusp.map [PComplete p R] [Algebra ℤ_[p] R] [Algebra (Witt p) R] [Algebra ℤ_[p] O] [Algebra (Witt p) O] {P : Rep p n R} {Θ} (h : IsCusp 𝔬 P Θ)
    (f : R →+* O) [IsLocalHom f] (w : f.comp (algebraMap (Witt p) R) = algebraMap _ _) {N} (rep : IsRep E F.G N P) : IsCusp 𝔬 (P.map f) fun S => measureRingMap f (Θ S) := by
  obtain ⟨δ, nb, sm, h⟩ := h
  rw [IsCusp, rep_map rep]
  refine ⟨_, ⟨fun w a g b i => ?_, fun w a g b => ?_⟩, fun i a => ?_, 𝔬.isEig_map (fun _ h => ⟨p, h⟩) sm h f w⟩
  · exact congrArg f (nb.wild w a g b i)
  · simp only [Rep.map, ← Gal.map_toMat, Matrix.charpoly_map, nb.roots w a g b]; simp [Polynomial.map_prod]
  · simpa using map_nonunit f _ (sm i a)

theorem Tuples.glue [Algebra (Witt p) R] [PComplete p R] (𝔱 : Tuples p R) (Θ : ∀ a, Sys F (𝔱.O a)) (f : R →+* C) [IsLocalHom f] (Φ : Sys F C)
    (pole : ∀ a, ∃ N, ∀ S, Mod S₀ S → HasPole N (Θ a S)) (h : ∀ c : ThetaCoefficientIndex F, Mod S₀ c.S → ∃ r, (∀ a, 𝔱.m a r = c.of (Θ a)) ∧ f r = c.of Φ) :
    ∃ (θ : Sys F R) (N : _), ∀ S, Mod S₀ S → HasPole N (θ S) ∧ measureRingMap f (θ S) = Φ S ∧ ∀ a, measureRingMap (𝔱.m a) (θ S) = Θ a S := by
  have inj {x y} (h : ∀ a, 𝔱.m a x = 𝔱.m a y) : x = y := sub_eq_zero.1 (𝔱.inj _ fun a => by rw [map_sub, h, sub_self])
  have top (e : ℕ) : ∃ l : ℕ, ∀ r, (∀ a, 𝔱.m a r ∈ maximalIdeal _ ^ l) → r ∈ maximalIdeal R ^ e :=
    (𝔱.isOpen e).imp fun l h r m => (h _ m).elim fun _ k => inj k.2 ▸ k.1
  have k (S) : ∃ θ, Mod S₀ S → ∀ a, measureRingMap (𝔱.m a) θ = Θ a S := by
    by_cases m : Mod S₀ S
    exacts [(exists_glue 𝔱.m 𝔱.inj top (Θ · S) fun U g k => (h ⟨S, U, g, k⟩ m).imp fun _ => And.left).imp fun _ h _ => h, ⟨0, (absurd · m)⟩]
  choose θ k using k
  choose N pole using pole
  choose l top using top
  refine ⟨θ, fun e => ∑ a, N a (l e + e), fun S m => ⟨fun e U hU g i lt => top _ _ fun a => ?_,
    Iwasawa.ext_coeff fun U => QuotientGroup.mk_surjective.forall.2 fun g => 𝕆.ext fun i => ?_, k S m⟩⟩
  · rw [← coeff_measureRingMap_classGroup, k S m]
    refine Ideal.pow_le_pow_right le_self_add (pole a S m (l e + e) U (fun g => ?_) g i ?_)
    · rw [ringChar.eq_iff.2 (((ResidueField.map (𝔱.m a)).charP_iff_charP _).1 (ringChar.charP _)), pow_add, pow_mul]; exact hU _
    · have := Finset.single_le_sum (f := (N · (l e + e))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      beta_reduce at lt; omega
  · obtain ⟨r, a, b⟩ := h ⟨S, U, g, i⟩ m
    exact (coeff_measureRingMap_classGroup f (θ S) U g i).trans ((congrArg f (inj fun x => by rw [a, ← coeff_measureRingMap_classGroup, k S m]; rfl)).trans b)

theorem exists_tuple [B.Over F.G] [CommRing A] [IsCNL A] [Algebra ℤ_[p] A] [Algebra (Witt p) R] [PComplete p R] [Module.Finite (Witt p) R] [IsLocalHom (algebraMap (Witt p) R)]
    (𝔱 : Tuples p R) [∀ a, Algebra ℤ_[p] (𝔱.O a)] {j : L.Blk.Unr p →+* R} (hj : ∀ u (w : Witt p), (w : ℂ_[p]) = u.1 → j u = algebraMap _ _ w) (inp : Inputs) (hn : 0 < n)
    {P : Rep p n A} {𝔞} {e i : ℕ} (tu : IsTuple (wildLev F) P) (op : maximalIdeal A ^ e ≤ 𝔞) (ne : 𝔞 ≠ ⊤) (r : Reached P 𝔞 F) (cy : Cyclic P 𝔞 i F) (big : (n + 1) * e + e ≤ i)
    (fx : ∀ w ∈ 𝔬.X, w.IsFixed) (tame : (tames 𝔬.X).Nonempty) (φ : A →+* R) [IsLocalHom φ] : ∃ (S₀ : _) (θ : Sys F R) (N : _), Mod 𝔬.X S₀ ∧ (∀ S, Mod S₀ S → HasPole N (θ S)) ∧
      SelmerMod B 𝔨.s j 𝔬.X S₀ ((P.map φ).rep F) θ (𝔞.map φ) ∧ ∀ a, ∃ Θ, IsCusp 𝔬 (P.map ((𝔱.m a).comp φ)) Θ ∧ ∀ S, Mod S₀ S → measureRingMap (𝔱.m a) (θ S) = Θ S := by
  obtain ⟨_, fit, _⟩ := exists_wittExtensionIntegers_witt p
  have : IsCoef p (Witt p) := by apply ArtinAllFields.Zeta.ZetaKatzMeasure.witt_coef
  have _ := (padicIntHom p (Witt p)).toAlgebra
  obtain rfl : j = (algebraMap (Witt p) R).comp Ints.unr := RingHom.ext fun u => hj u _ ((fit.e_witt _).symm.trans (Ints.e_unr u))
  obtain ⟨X, cl, S, Q, d⟩ := r
  have : Nontrivial (R ⧸ 𝔞.map φ) := Ideal.Quotient.nontrivial_iff.2 ((Ideal.map_mono (le_maximalIdeal ne)).trans_lt (map_maximalIdeal_lt_top φ)).ne
  have sur := Ideal.Quotient.mk_surjective (I := 𝔞.map φ)
  have := isCNL_of_surjective_of_nontrivial _ sur
  have := IsLocalHom.of_surjective _ sur
  obtain ⟨C, _, _, f, s, _, fin, nil, s1, lin, χ, dg, con⟩ := exists_diag (OO (Witt p)) cl.isRep cl.base d op ne cy big ((Ideal.Quotient.mk (𝔞.map φ)).comp φ)
    fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem φ h)
  let _ : Algebra R C := (f.comp (Ideal.Quotient.mk _)).toAlgebra
  let _ : Algebra (Witt p) C := ((algebraMap R C).comp (algebraMap _ _)).toAlgebra
  have : IsLocalHom (algebraMap R C) := RingHom.isLocalHom_comp f _
  have : IsLocalHom (algebraMap (Witt p) C) := RingHom.isLocalHom_comp (algebraMap R C) _
  replace fin : (algebraMap (Witt p) C).Finite := (fin.comp (.of_surjective _ sur)).comp (RingHom.finite_algebraMap.2 ‹_›)
  have := artinian fin nil
  have : PComplete p C := .of_mem (maximalIdeal _) (IsNilpotent.not_isUnit ⟨e, nil⟩)
  have : Nonempty 𝔱.J := not_isEmpty_iff.1 fun h => one_ne_zero (𝔱.inj 1 h.elim)
  obtain ⟨k, hk⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal C).1 ‹_›
  obtain ⟨l, hl⟩ := 𝔱.isOpen k
  obtain ⟨Θ, κ, cusp, uκ, S₀, m₀, H⟩ := exists_coeffs (W := Witt p) 𝔬 inp hn tu ne cl.base d fx φ (algebraMap R C) rfl fin dg con 𝔱.m 𝔱.witt l
  obtain ⟨θ, N, hθ⟩ := 𝔱.glue (S₀ := S₀) Θ (algebraMap R C) _
    (fun a => (cusp a).elim fun δ h => (𝔬.hasPole (fun _ h => ⟨p, h⟩) h.2.1 h.2.2).imp fun N h S m => h S ⟨sup_le (m₀.le.trans m.le) (wild_le S), m.fixed⟩)
    fun c m => (H c m).elim fun r h => (hl _ h.1).elim fun x k => ⟨r - x, fun a => by rw [map_sub, k.2, sub_sub_cancel],
      ((map_sub ..).trans (sub_eq_self.2 (hk.le (map_pow_mem (algebraMap R C) k.1)))).trans h.2⟩
  refine ⟨S₀, θ, N, m₀, fun S m => (hθ S m).1, ⟨C, _, ‹_›, ‹_›, ‹_›, ‹_›, ⟨s, fun a x => by exact (lin _ x).trans (Algebra.smul_def a (s x)).symm⟩, s1, ?_⟩,
    fun a => ⟨_, cusp a, fun S m => (hθ S m).2.2 a⟩⟩
  have one := CoreGluing.MemberSystems.selmer_map (f := algebraMap (Witt p) C) (hx := small_char tame 1 (.const 1) (fun _ _ => rfl) (by simp)) (l := le_rfl) (h := 𝔬.isSelmer_one (W := Witt p))
  rw [show (1 : MatRep F.G Unit (Witt p)).map (algebraMap _ C) = 1 from MonoidHom.ext fun _ => Matrix.map_one (algebraMap (Witt p) C) (map_zero _) (map_one _)] at one
  rw [MatRep.base, ← rep_map (cl.isRep.map φ)]
  exact (dg.isSelmer (((cl.isRep.mono le_rfl 𝔬.X.isLevel.pPlaces_subset).map _).small tame) one uκ).imp fun b h =>
    ⟨h.1, fun S m => (h.2 S ⟨m₀.le.trans m.le, m.fixed⟩).imp fun u h => ⟨h.1, (hθ S m).2.1.trans h.2⟩⟩

attribute [local instance 50] algebraOOOfLocalHom isLocalHom_algebraMap_OO in
theorem exists_isDeep_rich_eigOf {R : Type} [CommRing R] [IsScal p R] [Algebra (Witt p) R] [IsLocalHom (algebraMap (Witt p) R)] [Algebra ℤ_[p] O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] [PComplete p O] (inp : Inputs) (hn : 0 < n) {P : Rep p n O} {𝔞} (tu : IsTuple (wildLev F) P) (ne : 𝔞 ≠ ⊤) (r : Reached P 𝔞 F) {δ} (nb : Numbers δ P)
    (f : O →+* R) [IsLocalHom f] : ∃ T : F.Lev, T.IsDeep ∧ 𝔫.MultiplicityLowerBound (eigOf T P δ) ⊥ := by
  obtain ⟨-, -, _⟩ := exists_wittExtensionIntegers_witt p
  have : IsCoef p (Witt p) := by apply ArtinAllFields.Zeta.ZetaKatzMeasure.witt_coef
  have _ := (padicIntHom p (Witt p)).toAlgebra
  obtain ⟨X, cl, S, Q, d⟩ := r
  obtain ⟨T, le, Λ, _, _, _, _, _, _, _, U, 𝔰, u, on, -⟩ := exists_sheet (OO (Witt p)) inp hn cl.base d.deep
  obtain ⟨𝔣⟩ : Nonempty (Frame (Witt p) n T) := MC.nonempty_frame
  have _ := (padicIntHom p (OO R)).toAlgebra
  have := u.loc
  obtain ⟨ψ, _⟩ : ∃ ψ : O →+* OO R, IsLocalHom ψ := ⟨(Fr.const R).comp f, inferInstance⟩
  obtain ⟨ker, rich, -⟩ := mult_le_mult_eig_disc_end 𝔣 𝔫 inp ne d u le on ψ
  have m (c) : ((P.dat F).map ψ).co c ∈ maximalIdeal _ := by rw [co_map]; exact map_nonunit ψ _ (dat_mem d ne c)
  have := isLocal_hom (O := OO (Witt p)) m
  exact ⟨T, on.deep, fun 𝒜 a k => (rich 𝒜 a k).trans_eq (mult_end 𝔣 𝔫 tu on.deep nb ψ (Interpolation₂.PointDensity.injective_of_dvr_of_natCast_ne_zero (PComplete.mem_maximalIdeal p O) (NeZero.ne _) ψ) _ (map_hom m)
    ((rel_le u.pt on.isRep).trans ker) a _ _)⟩

theorem finalFields [ov : B.Over K.G] {𝔤 : Ground B K} (gr : 𝔨.IsGround n 𝔤) (inp : Inputs) (hn : 0 < n) : 𝔤.FinalFields n := by
  intro A _ _ _ 𝔞 e op ne
  filter_upwards [eventually_ge_atTop ((n + 1) * e + e)]
  intro i big P F h ⟨_, rep⟩ tu r cy R O I _ _ _ _ _ _ _ j φ _ mem _ hm
  have : B.Over F.G := ⟨fun _ m => ov.1 (h.le m), fun _ m => ov.2 (h.le m)⟩
  obtain ⟨L, _, eL⟩ := EveryFieldAutomorphy.FixedFieldDescent.exists_of (U := F.K) h.fixed
  obtain ⟨𝔫, -⟩ := Sh.exists_num L eL
  obtain ⟨𝔬⟩ : Nonempty (FieldChoices 𝔨 𝔫) := inferInstance
  obtain ⟨_, _, 𝔱, _, _, _, hj, H⟩ := exists_tuples hm
  have _ := (padicIntHom p O).toAlgebra
  have _i (a) := (padicIntHom p (𝔱.O a)).toAlgebra
  have eX : 𝔤.X.above h.le = 𝔬.X := SetLike.ext fun w => (gr.mem_X w).trans (𝔬.mem_X w).symm
  have ex : ((P.map φ).rep K).pull (Fld.res h.le).toMonoidHom = (P.map φ).rep F :=
    MonoidHom.ext fun g => ((rep.map φ).rep_apply _).trans ((tu.toIsRep.map φ).rep_apply g).symm
  obtain ⟨S₀, θ, N, m₀, pole, sel, cusp⟩ := exists_tuple (𝔬 := 𝔬) 𝔱 hj inp hn tu op ne r cy big (eX ▸ 𝔤.fixed) (eX ▸ 𝔤.tame) φ
  rw [Ground.IsFinal, eX, ex, gr.t]
  refine ⟨S₀, θ, N, m₀, pole, sel, fun a S m => ?_⟩
  obtain ⟨b, f, _, w, e⟩ := H a
  obtain ⟨Θ, c, eq⟩ := cusp b
  obtain ⟨δ, nb, -, eig⟩ := c.map f w (tu.toIsRep.map _)
  have k : measureRingMap (mem a) (θ S) = measureRingMap f (Θ S) := by simp only [← eq S m, CoreGluing.MemberSystems.measureRingMap_measureRingMap, e]
  beta_reduce
  rw [k, ← rep_map (tu.toIsRep.map φ), e]
  exact gr.values F h.le 𝔫 𝔬 A O (f.comp ((𝔱.m b).comp φ)) _ P δ _ tu nb eig S ⟨sup_le (m₀.le.trans m.le) (wild_le S), m.fixed⟩

end ArtinAllFields.EF.MC.TupleFiniteness
