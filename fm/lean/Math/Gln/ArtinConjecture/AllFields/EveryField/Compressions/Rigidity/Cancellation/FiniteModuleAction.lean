import Gln.ArtinConjecture.AllFields.EveryField.Operators.PoleBlock
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.PatchedElements
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OperatorPushforward
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexLimit
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.Defs
import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity.RigidityCancellation
open CategoryTheory IsLocalRing Filter Sh EF.Op.BlockPoles
open ArtinAllFields.OperatorCalculus (Htpy RankAt)
variable {A R Z : Type} [CommRing A] [CommRing R] [AddCommGroup Z] [Module A Z]

section
variable {Y : ArtinAllFields.OperatorCalculus.Cx A} {j : ℤ}

def IsForm (Φ : (Y.X j ⟶ Y.X j) →ₗ[A] Z) : Prop := ∀ a b, Φ (a ≫ Y.d (j - 1) j + Y.d j (j + 1) ≫ b) = 0

theorem IsForm.mem {Φ : (Y.X j ⟶ Y.X j) →ₗ[A] Z} (h : IsForm Φ) {J : Ideal A} {T : Y ⟶ Y} (r : RankAt (Ideal.Quotient.mk J) T j 0) :
    Φ (T.f j) ∈ J • (⊤ : Submodule A Z) := by
  obtain ⟨w, un, a, b, s, t, m⟩ := r
  replace m := Submodule.smul_top_le_comap_smul_top _ Φ m
  rw [show s = 0 by ext _ i; exact i.elim0, Limits.zero_comp, sub_zero, sub_sub, Submodule.mem_comap, map_sub, h, sub_zero, Ideal.mk_ker, map_smul] at m
  obtain ⟨v, e⟩ := Ideal.Quotient.mk_surjective.exists.1 un.exists_left_inv
  have := sub_mem (Submodule.smul_mem _ v m) (Submodule.smul_mem_smul ((Ideal.Quotient.eq (x := v * w) (y := 1)).1 e) (Submodule.mem_top (x := Φ (T.f j))))
  rwa [sub_smul, mul_smul, sub_sub_cancel, one_smul] at this

theorem exists_form {u : A} {r} (h : RankAt (.id A) (u • 𝟙 Y) j r) : ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module A Z) (_ : Module.Finite A Z)
    (Φ : (Y.X j ⟶ Y.X j) →ₗ[A] Z) (t : Fin r → Y.X j), IsForm Φ ∧ (∀ E E' : Y.X j ⟶ Y.X j, (∀ l, E.hom (t l) = E'.hom (t l)) → Φ E = Φ E') ∧
      ∀ T : Y ⟶ Y, Φ (T.f j) = 0 → RankAt (.id A) ((u * u) • T) j 0 := by
  obtain ⟨G, hG, s, t, fac⟩ := Kunneth₂.rank_iff.1 h
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Y.X j ⟶ Y.X j) →ₗ[A] Fin r → Fin r → A, ∀ E a b, s a (E.hom (t b)) = ψ E a b :=
    ⟨⟨⟨fun E a b => s a (E.hom (t b)), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩, fun _ _ _ => rfl⟩
  let H := LinearMap.range (ψ ∘ₗ (Linear.rightComp A (Y.X j) (Y.d (j - 1) j)).coprod (Linear.leftComp A (Y.X j) (Y.d j (j + 1))))
  refine ⟨_ ⧸ H, inferInstance, inferInstance, inferInstance, H.mkQ ∘ₗ ψ, t, fun a b => (Submodule.Quotient.mk_eq_zero H).2 ⟨(a, b), rfl⟩,
    fun E E' e => congrArg H.mkQ (funext₂ fun a b => by rw [← hψ, ← hψ, e]), fun T z => ?_⟩
  obtain ⟨⟨a, b⟩, e⟩ := (Submodule.Quotient.mk_eq_zero H).1 z
  have k (E E') (e : ψ E = ψ E') : G.f j ≫ E ≫ G.f j = G.f j ≫ E' ≫ G.f j := by
    ext v
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, fac v, map_sum, map_smul]
    simp only [fac, hψ, e]
  obtain ⟨g, hg, z⟩ := Kunneth₂.rank_iff.1 <| (Kunneth₂.rankAt_id_iff_exists_fac (f := G ≫ T ≫ G) (j := j)).2 ⟨G.f _ ≫ a ≫ G.f _, G.f _ ≫ b ≫ G.f _, Kunneth₂.fac_zero.2 <| by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← k (a ≫ Y.d (j - 1) j + Y.d j (j + 1) ≫ b) (T.f j) e]; simp⟩
  exact Kunneth₂.rank_iff.2 ⟨g, by simp [Kunneth₂.ho_eq, ← Kunneth₂.ho_eq.1 hg, ← Kunneth₂.ho_eq.1 hG, mul_smul], z⟩

open HomologicalComplex in
theorem homologyMap_smul₇ (a : A) (f : Y ⟶ Y) : homologyMap (a • f) j = a • homologyMap f j := ShortComplex.homologyMap_smul ((shortComplexFunctor _ _ j).map f) a

open HomologicalComplex in
theorem homologyMap_eq_zero_of_rankAt_zero₂ {φ : A →+* R} (C : ArtinAllFields.OperatorCalculus.Coeff φ) {Y' : ArtinAllFields.OperatorCalculus.Cx R} (e : C.cx.obj Y ≅ Y') {T : Y ⟶ Y} {T' : Y' ⟶ Y'} (c : C.cx.map T ≫ e.hom = e.hom ≫ T') {u : A}
    (h : RankAt (.id A) (u • T) j 0) (un : IsUnit (φ u)) : homologyMap T' j = 0 := by
  obtain ⟨g, ⟨H⟩, z⟩ := Kunneth₂.rank_iff.1 h
  have k (V : ArtinAllFields.OperatorCalculus.Cx R) (f : V ⟶ V) (z : f.f j = 0) : homologyMap f j = 0 := by
    have : cyclesMap f j = 0 := by simp [← cancel_mono (V.iCycles j), z]
    simp [← cancel_epi (V.homologyπ j), this]
  have a : homologyMap (C.cx.map (u • T)) j = 0 :=
    ((C.F.mapHomotopy H).homologyMap_eq j).trans (k _ _ ((congrArg C.F.map (Kunneth₂.fac_zero.1 z)).trans (C.F.map_zero _ _)))
  rw [C.coeffComplex_map_smul, homologyMap_smul₇, un.smul_eq_zero] at a
  rw [← e.inv_hom_id_assoc T', ← c, homologyMap_comp, homologyMap_comp, a, Limits.zero_comp, Limits.comp_zero]
end

section
variable {𝒞 : Type*} [Category 𝒞] (Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R)

def kills (P : ∀ V i, (Φ.obj V).X i → Prop) : Submodule R (Φ ⟶ Φ) where
  carrier := {T | ∃ T', NaturallyHomotopic T T' ∧ ∀ V i x, P V i x → ((T'.app V).f i).hom x = 0}
  zero_mem' := ⟨0, ⟨fun _ => .refl _, by simp⟩, fun _ _ _ _ => rfl⟩
  add_mem' := fun ⟨a, ⟨h, n⟩, z⟩ ⟨b, ⟨k, m⟩, w⟩ => ⟨a + b, ⟨fun V => (h V).add (k V), fun V V' f i j => by
    change _ ≫ ((h V').hom i j + (k V').hom i j) = ((h V).hom i j + (k V).hom i j) ≫ _
    rw [Preadditive.comp_add, Preadditive.add_comp, n, m]⟩, fun V i x s => (congrArg₂ (· + ·) (z V i x s) (w V i x s)).trans (add_zero 0)⟩
  smul_mem' := fun r _ ⟨a, ⟨h, n⟩, z⟩ => ⟨r • a, ⟨fun V => (h V).smul r, fun V V' f i j => by
    change _ ≫ (r • (h V').hom i j) = (r • (h V).hom i j) ≫ _
    rw [Linear.comp_smul, Linear.smul_comp, n]⟩, fun V i x s => (congrArg (r • ·) (z V i x s)).trans (smul_zero r)⟩

theorem conv_tot [Preadditive 𝒞] [Φ.Additive] {P : ℕ → (Φ ⟶ Φ)} {G : Φ ⟶ Φ} (h : ∀ V b y, ∀ᶠ M in atTop, (((P M).app V).f b).hom y = ((G.app V).f b).hom y) (V j v) :
    ∀ᶠ M in atTop, (((totMap (P M)).app V).f j).hom v = (((totMap G).app V).f j).hom v := by
  induction v using tot_induction with
  | add u v a b => filter_upwards [a, b] with M a b; rw [map_add, map_add, a, b]
  | of a b _ y =>
    have k (T : Φ ⟶ Φ) := congr($(totOf_totMap (V := V) (a := a) (b := b) (n := j) T).hom y)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at k
    exact (h _ b y).mono fun M e => by rw [k, k, e]
end

variable {p N : ℕ} [Fact p.Prime]
section
open Ch _root_.ArtinAllFields.Cx
variable {K : Type} [Field K] [NumberField K] {X : Side p K} {S : Set (Pl K)}

variable (N R X S) in
theorem exists_far (n) : ∃ Q : Submodule R (Oper N R X S), ∀ T, T ∈ Q ↔ IsFar n T := by
  refine ⟨⨅ (A) (_ : A = ∅ ∨ A = Set.univ), (kills (chains X S (idRel N R S) A) fun V i (x : (functionChainComplex X S (indSub (idRel N R S) V) A).X i) =>
    ∃ s, ∃ f ∈ coef S (cong p K N) (indSub (idRel N R S) V), EF.Op.BlockPoles.Small X n s f ∧ IsDifferentialGraded.val _ i x = (sysOf X S (idRel N R S) V A).of s f).comap
      (⟨⟨fun T => T.nat (idRel N R S) A, Tot.nat_add _ _⟩, fun r T => Tot.nat_smul _ _ T r⟩ : Oper N R X S →ₗ[R] _), fun T => ?_⟩
  simp only [Submodule.mem_iInf]
  exact forall₂_congr fun A _ => ⟨fun ⟨T', h, z⟩ => ⟨T', h, fun V i x s f a b c => z V i x ⟨s, f, a, b, c⟩⟩,
    fun ⟨T', h, z⟩ => ⟨T', h, fun V i x ⟨s, f, a, b, c⟩ => z V i x s f a b c⟩⟩

variable (N X S) in
theorem exists_push (φ : A →+* R) (n) : ∃ Q : Submodule A (Oper N A X S), (∀ T, T ∈ Q ↔ IsFar n (T.push φ S)) ∧ ∀ a T, φ a = 0 → a • T ∈ Q := by
  obtain ⟨Q, h⟩ := exists_far R N X S n
  obtain ⟨L, e⟩ : ∃ L : Oper N A X S →ₛₗ[φ] Oper N R X S, ∀ T, L T = T.push φ S :=
    ⟨⟨⟨Oper.pushHom φ le_rfl, map_add _⟩, fun a T => by
      change Oper.pushHom φ le_rfl (a • T) = φ a • Oper.pushHom φ le_rfl T
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]; exact congrArg (· * _) (Oper.push_algebraMap φ le_rfl a)⟩, fun _ => rfl⟩
  exact ⟨Q.comap L, fun T => by rw [Submodule.mem_comap, e, h], fun a T z => by rw [Submodule.mem_comap, L.map_smulₛₗ, z, zero_smul]; exact Q.zero_mem⟩

theorem conv_on {P : ℕ → Oper N R X S} {G} (h : Conv atTop P G) {W : Type} [AddCommGroup W] [Module R W] (π : Submodule R (GA K N → W)) (𝒜 b y) :
    ∀ᶠ M in atTop, (((P M).on π 𝒜).f b).hom y = ((G.on π 𝒜).f b).hom y := by
  by_cases s : X.IsSupp S 𝒜
  · simp only [Oper.on, dif_pos s]
    exact (h ⟨W, π, 𝒜, s⟩ _).mono fun M e => IsDifferentialGraded.val_injective _ ((((P M).chainMap_val ⟨W, π, 𝒜, s⟩ b y).symm.trans e).trans (G.chainMap_val ⟨W, π, 𝒜, s⟩ b y))
  · simp only [Oper.on, dif_neg s, eventually_true]
end

variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Num F} {S : F.Lev}

section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] (x : StageRingProduct R →+* A) (𝒜 : ℕ → Set (ArtinAllFields.Cx.Pos D.K)) (V : Tower N D.K R)

variable (S) in
theorem exists_semilinear_op : ∃ L : D.Ops N S R →ₛₗ[x] (D.cx S x 𝒜).obj V ⟶ (D.cx S x 𝒜).obj V, ∀ T, L T = (D.op x 𝒜 T).app V := by
  let f (T : ∀ i : StageIndex₂, chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2) ⟶ chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2)) := Tot.op x _ T
  refine ⟨⟨⟨fun T => (D.op x 𝒜 T).app V, fun T T' => ?_⟩, fun a T => ?_⟩, fun _ => rfl⟩
  · exact NatTrans.congr_app ((congrArg f (funext fun i => Tot.nat_add _ _ (T i) (T' i))).trans (Tot.op_add x _ _ _)) V
  · exact NatTrans.congr_app ((congrArg f (funext fun i => Tot.nat_smul _ _ (T i) (a i))).trans (Tot.op_smul x _ a _)) V

theorem exists_stages_pt_eq_on_finite (su : Function.Surjective x) {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {P : ∀ i, ℕ → (Y i ⟶ Y i)} {G : ∀ i, Y i ⟶ Y i} {j r}
    (h : ∀ᶠ i in StageUltrafilter₃, ∀ v, ∀ᶠ M in atTop, ((P i M).f j).hom v = ((G i).f j).hom v) (ae : FactorsThroughGerm x) (t : Fin r → ((patchingFunctor x).obj Y).X j) (M : ℕ) :
    ∃ m : StageIndex₂ → ℕ, (∀ᶠ i in StageUltrafilter₃, M ≤ m i) ∧ ∀ l, ((Kunneth₂.pt x fun i => P i (m i)).f j).hom (t l) = ((Kunneth₂.pt x G).f j).hom (t l) := by
  choose v hv using fun l => Kunneth₂.of_surj su (t l)
  obtain ⟨m, h⟩ := (h.mono fun i h => ((eventually_ge_atTop M).and (eventually_all.2 fun l => h (v l i))).exists).choice
  refine ⟨m, h.mono fun _ => And.left, fun l => ?_⟩
  obtain ⟨u, one, z⟩ := ae.exists_ind h
  refine (one ▸ isUnit_one : IsUnit (x u)).smul_left_cancel.1 ?_
  rw [← hv, Kunneth₂.pt_of, Kunneth₂.pt_of, ← Kunneth₂.of_smul, ← Kunneth₂.of_smul]
  exact congrArg _ (funext fun i => (z i).elim (fun e => by rw [e, zero_smul, zero_smul]) fun e => by rw [e.2])

theorem conv_op (su : Function.Surjective x) (ae : FactorsThroughGerm x) {P : ℕ → D.Ops N S R} {G : D.Ops N S R} (h : ∀ᶠ i in StageUltrafilter₃, Conv atTop (P · i) (G i)) {j r}
    (t : Fin r → ((D.cx S x 𝒜).obj V).X j) (M : ℕ) :
    ∃ m : StageIndex₂ → ℕ, (∀ᶠ i in StageUltrafilter₃, M ≤ m i) ∧ ∀ l, (((D.op x 𝒜 fun i => P (m i) i).app V).f j).hom (t l) = (((D.op x 𝒜 G).app V).f j).hom (t l) := by
  have := exists_stages_pt_eq_on_finite x su (r := r) (h.mono fun i h => conv_tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))
    (P := fun M => (P M i).nat _ _) (G := (G i).nat _ _) (fun V b y => conv_on h _ _ b y) (V i) j) ae
  exact this t M
end

variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ]

variable (A) in
def IsCont (Ψ : D.Ops N S (TruncatedStageRing Λ) → Z) : Prop := ∀ e : ℕ, ∃ n, ∀ T, FarMod n e T → Ψ T ∈ Ring.jacobson A ^ (e + 1) • (⊤ : Submodule A Z)

def Reads (Ψ : D.Ops N S (TruncatedStageRing Λ) → Z) : Prop := ∀ (P : ℕ → D.Ops N S (TruncatedStageRing Λ)) (G : D.Ops N S (TruncatedStageRing Λ)), (∀ᶠ i in StageUltrafilter₃, Conv atTop (P · i) (G i)) →
  ∀ M : ℕ, ∃ m : StageIndex₂ → ℕ, (∀ᶠ i in StageUltrafilter₃, M ≤ m i) ∧ Ψ (fun i => P (m i) i) = Ψ G

variable [IsLocalRing A] {x : StageRingProduct (TruncatedStageRing Λ) →+* A}

theorem IsCont.mem {Ψ : D.Ops N S (TruncatedStageRing Λ) → Z} (h : IsCont A Ψ) (e : ℕ) : ∃ n, ∀ T, FarMod n e T → Ψ T ∈ maximalIdeal A ^ e • (⊤ : Submodule A Z) :=
  (h e).imp fun _ h T f => Submodule.smul_mono_left (by rw [ringJacobson_eq_maximalIdeal]; exact Ideal.pow_le_pow_right e.le_succ) (h T f)

theorem eq_of_mem [IsNoetherianRing A] [Module.Finite A Z] {a b : Z} (h : ∀ e : ℕ, a - b ∈ maximalIdeal A ^ e • (⊤ : Submodule A Z)) : a = b :=
  sub_eq_zero.1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := Z) _ (maximalIdeal.isMaximal A).ne_top).le ((Submodule.mem_iInf _).2 h))

theorem IsCont.congr [IsNoetherianRing A] [Module.Finite A Z] {Ψ : D.Ops N S (TruncatedStageRing Λ) →ₛₗ[x] Z} (h : IsCont A Ψ) {T T' : D.Ops N S (TruncatedStageRing Λ)} (eq : ∀ᶠ i in StageUltrafilter₃, T i = T' i) : Ψ T = Ψ T' := by
  refine eq_of_mem (A := A) fun e => ?_
  obtain ⟨n, h⟩ := h.mem e
  rw [← map_sub]
  refine h _ (eq.mono fun i eq φ => ?_)
  obtain ⟨Q, m, -⟩ := exists_push N D.X (D.lev S i.2) φ.toRingHom n
  exact (m _).1 (by rw [Pi.sub_apply, eq, sub_self]; exact Q.zero_mem)

theorem IsCont.series {Ψ : D.Ops N S (TruncatedStageRing Λ) →ₛₗ[x] Z} (h : IsCont A Ψ) (rd : Reads Ψ) {ι : Type} [Fintype ι] (s : ι → ℤ → StageRingProduct (TruncatedStageRing Λ)) (T : ι → ℤ → D.Ops N S (TruncatedStageRing Λ))
    {G : D.Ops N S (TruncatedStageRing Λ)} (c : ∀ᶠ i in StageUltrafilter₃, Conv atTop (fun M : ℕ => ∑ l, ∑ a ∈ Finset.Icc (-M : ℤ) M, s l a i • T l a i) (G i)) (e : ℕ)
    (far : ∀ n, ∃ b : ℕ, ∀ l (k : StageIndex₂ → ℤ), (∀ i, k i + b < 0) → FarMod n e fun i => T l (k i) i)
    (sm : ∃ b : ℕ, ∀ l (k : StageIndex₂ → ℤ), (∀ i, b < k i) → ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ φ : TruncatedStageRing Λ i.1 →ₐ[Λ] TruncatedStageRing Λ e, φ (s l (k i) i) = 0) :
    ∀ᶠ M : ℕ in atTop, Ψ G - ∑ l, ∑ a ∈ Finset.Icc (-M : ℤ) M, x (s l a) • Ψ (T l a) ∈ maximalIdeal A ^ e • (⊤ : Submodule A Z) := by
  obtain ⟨n, h⟩ := h.mem e
  obtain ⟨b, far⟩ := far n
  obtain ⟨b', sm⟩ := sm
  filter_upwards [eventually_gt_atTop (b + b')] with M lt
  obtain ⟨m, le, eq⟩ := rd (fun M i => ∑ l, ∑ a ∈ Finset.Icc (-M : ℤ) M, s l a i • T l a i) G c M
  simp only [← Ψ.map_smulₛₗ, ← map_sum]
  rw [← eq, ← map_sub]
  refine h _ ?_
  have h₁ (l) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ (k : ℕ) (φ : TruncatedStageRing Λ i.1 →ₐ[Λ] TruncatedStageRing Λ e), IsFar n ((T l (-M - k) i).push φ.toRingHom (D.lev S i.2)) :=
    Pat.los fun k => far l (fun i => -M - k i) fun i => by omega
  have h₂ (l) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ (k : ℕ) (φ : TruncatedStageRing Λ i.1 →ₐ[Λ] TruncatedStageRing Λ e), φ (s l (M + k) i) = 0 := Pat.los fun k => sm l (fun i => M + k i) fun i => by omega
  filter_upwards [le, eventually_all.2 h₁, eventually_all.2 h₂] with i le h₁ h₂ φ
  obtain ⟨Q, mem, ker⟩ := exists_push N D.X (D.lev S i.2) φ.toRingHom n
  refine (mem _).1 ?_
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply']
  rw [← Finset.sum_sub_distrib]
  refine Q.sum_mem fun l _ => ?_
  rw [← Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc (by omega) (by omega))]
  refine Q.sum_mem fun a o => ?_
  simp only [Finset.mem_sdiff, Finset.mem_Icc] at o
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, a = -M - k ∨ a = M + k := ⟨a.natAbs - M, by omega⟩
  exacts [Q.smul_mem _ ((mem _).2 (h₁ l k φ)), ker _ _ (h₂ l k φ)]

variable [IsNoetherianRing Λ] [Algebra ℤ_[p] Λ] {y : Datum N (StageRingProduct (TruncatedStageRing Λ)) S} {V : Tower N D.K (TruncatedStageRing Λ)} {u : ℕ} (fin : D.IsFin y u V) (ok : y.Ok) (st : Steady V) (ae : FactorsThroughGerm x)
  (lo : maximalIdeal Λ ≤ (maximalIdeal A).comap (x.comp (algebraMap Λ _)))
include fin ok st ae lo

theorem IsForm.cont {j} {Φ : _ →ₗ[A] Z} (h : IsForm (Y := (D.cx S x ⊥).obj ((D.sharp y).obj V)) (j := j) Φ) : ∃ (c : ℕ) (Ψ : D.Ops N S (TruncatedStageRing Λ) →ₛₗ[x] Z), IsCont A Ψ ∧
    ∀ T, Ψ T = (u : A) ^ c • Φ (((D.op x ⊥ T).app ((D.sharp y).obj V)).f j) := by
  obtain ⟨c, far⟩ := far_null fin ok st (.inl rfl) j
  obtain ⟨L, hL⟩ := exists_semilinear_op S x ⊥ ((D.sharp y).obj V)
  have f (e) := (far e).imp fun n h T f => h T f A _ x (Ideal.Quotient.mk (maximalIdeal A ^ (e + 1))) ae fun a m =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_comap_pow _ _ (Ideal.pow_right_mono lo _ m))
  simp only [← hL] at f ⊢
  clear hL far
  generalize (D.cx S x ⊥).obj ((D.sharp y).obj V) = Y at *
  refine ⟨c, (Φ ∘ₗ (⟨⟨fun f => f.f j, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : (Y ⟶ Y) →ₗ[A] _)).comp ((u : A) ^ c • L), fun e => (f e).imp fun n k T f => ?_, fun T => Φ.map_smul _ _⟩
  rw [ringJacobson_eq_maximalIdeal]; exact h.mem (k T f)

theorem exists_read (su : Function.Surjective x) (j : ℤ) : ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module A Z) (_ : Module.Finite A Z) (Ψ : D.Ops N S (TruncatedStageRing Λ) →ₛₗ[x] Z) (c : ℕ),
    IsCont A Ψ ∧ Reads Ψ ∧ ∀ T, Ψ T = 0 → RankAt (.id A) ((u : A) ^ c • (D.op x ⊥ T).app ((D.sharp y).obj V)) j 0 := by
  obtain ⟨r, B⟩ := fin.betti ok ae (.inl rfl)
  obtain ⟨k, B⟩ := B j
  obtain ⟨Z, _, _, _, Φ, t, form, rd, z⟩ := exists_form B
  obtain ⟨c, Ψ, co, e⟩ := form.cont fin ok st ae lo
  refine ⟨Z, inferInstance, inferInstance, inferInstance, Ψ, k + k + c, co, fun P G h M => (conv_op x ⊥ _ su ae h t M).imp fun m h => ⟨h.1, ?_⟩, fun T h => ?_⟩
  · rw [e, e]; exact congrArg _ (rd _ _ h.2)
  · rw [pow_add, mul_smul, pow_add]
    refine z _ ?_
    rwa [HomologicalComplex.smul_f_apply, map_smul, ← e]

end ArtinAllFields.EF.Rat.CompressionRigidity.RigidityCancellation
