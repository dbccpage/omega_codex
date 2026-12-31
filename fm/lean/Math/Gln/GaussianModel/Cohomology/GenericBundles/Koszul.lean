import Gln.GaussianModel.Cohomology.GenericBundles.LineBundleSum
import Gln.GaussianModel.Cohomology.GenericBundles.KoszulPieces

noncomputable section

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Real Preadditive
open FormsAsCovers.Hall.Angles (dim_rankFn rank_of_above rank_of_below')
open FormsAsCovers.Hall.Angles.Free (Deg)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {n p q s ι : Type} [Fintype n] [Fintype p] [Fintype q] [Fintype s] [Fintype ι]

section

variable {C D : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] [Category* D] [Preadditive D] [HasFiniteBiproducts D] (X : C)

def imat : Matrix p q ℤ →+ ((⨁ fun _ : p => X) ⟶ ⨁ fun _ : q => X) := .mk' (fun m => biproduct.matrix fun a b => m a b • 𝟙 X) fun _ _ => by ext; simp [add_smul]

@[reassoc (attr := simp)] theorem intMatrixHom_comp (a : Matrix p q ℤ) (b : Matrix q s ℤ) : imat X a ≫ imat X b = imat X (a * b) := by
  ext; simp [imat, biproduct.lift_desc, Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]

@[simp] theorem intMatrixHom_one [DecidableEq p] : imat X (1 : Matrix p p ℤ) = 𝟙 _ := by ext; simp [imat, Matrix.one_apply, biproduct.ι_π]

def powerIso (Φ : C ⥤ D) [Φ.Additive] (p : Type) [Fintype p] : Φ.obj (⨁ fun _ : p => X) ≅ ⨁ fun _ : p => Φ.obj X := Φ.mapBiproduct _

theorem map_intMatrixHom_eq_powerIso_conj (Φ : C ⥤ D) [Φ.Additive] (m : Matrix p q ℤ) : Φ.map (imat X m) = (powerIso X Φ p).hom ≫ imat (Φ.obj X) m ≫ (powerIso X Φ q).inv := by
  refine (map_matrix Φ _).trans ?_
  simp only [Functor.map_zsmul, CategoryTheory.Functor.map_id]; rfl

end

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] {ω : V → G} [GradedRing (Deg ω)] {r : ℕ} {𝔸 : Axes (Deg ω) r}
  {R : Type} [Ring R] [BigLength R] [DecidableEq n] {A B : Fin (r + 1) → Matrix n n ℤ}

local instance instHasFiniteBiproductsGradedComplexMvPolynomialIntSubmoduleDeg_cohom : HasFiniteBiproducts (GradedComplex (Deg ω) R) := .of_hasFiniteProducts

theorem IsClifford.exists_cycles (h : IsClifford A B) {C : Type*} [Category C] [Abelian C] (T : C ⥤ C) [T.Additive] [PreservesFiniteLimits T]
    (ξ : Fin (r + 1) → ∀ X, X ⟶ T.obj X) (nat : ∀ i {X Y} (f : X ⟶ Y), ξ i X ≫ T.map f = f ≫ ξ i Y) (comm : ∀ i X, T.map (ξ i X) = ξ i _) (K : C) :
    ∃ (Z : C) (k : Z ⟶ ⨁ fun _ : n => K) (l : _ ⟶ T.obj Z) (w : k ≫ l = 0), Mono k ∧ (ShortComplex.mk k l w).Exact ∧
      l ≫ T.map k = ∑ i, imat K (A i) ≫ ξ i _ ∧ ∀ i, k ≫ imat K (B i) ≫ l = ξ i Z := by
  obtain ⟨d, e⟩ : ∃ d, d = ∑ i, imat K (A i) ≫ ξ i _ := ⟨_, rfl⟩
  have sq : d ≫ T.map d = 0 := by
    simp only [e, T.map_sum, sum_comp, comp_sum, T.map_comp, Category.assoc, reassoc_of% nat, intMatrixHom_comp_assoc, ← Fintype.sum_prod_type']
    refine Finset.sum_ninvolution Prod.swap (fun a => ?_) (fun a n e => n (by simp [← show a.2 = a.1 from congr($(e).1), h.sq])) (by simp) (by simp)
    rw [Prod.fst_swap, Prod.snd_swap, nat a.2, comm, ← add_comp, ← map_add, h.anti]
    simp
  obtain ⟨l, hl⟩ : ∃ l, l ≫ T.map (kernel.ι d) = d := ⟨_, (KernelFork.IsLimit.lift' (isLimitOfHasKernelOfPreservesLimit T d) d sq).2⟩
  have w : kernel.ι d ≫ l = 0 := zero_of_comp_mono (T.map (kernel.ι d)) (by simp [hl])
  refine ⟨_, _, l, w, inferInstance, ShortComplex.exact_of_f_is_kernel _ (isKernelOfComp _ d (kernelIsKernel d) w hl), hl.trans e, fun j => ?_⟩
  have k : d ≫ T.map (imat K (B j)) + imat K (B j) ≫ d = ξ j _ := by
    simp only [e, sum_comp, comp_sum, Category.assoc, nat, intMatrixHom_comp_assoc, ← Finset.sum_add_distrib, ← add_comp, ← map_add, h.homotopy]
    simp [apply_ite (imat K), ite_comp]
  rw [← cancel_mono (T.map (kernel.ι d)), nat, ← k]
  simp [hl]

theorem negligible_of_times {M : GrMod (Deg ω) (ModuleCat.{0} R)} (h : ∀ i, (toTwistF _ _ (cen (𝔸.x i)) 𝔸.h).app M = 0) : 𝔸.negligible R M :=
  negligible_of_torsion fun i a m => ⟨1, fun b => by
    obtain rfl | n := eq_or_ne (a + 𝔸.h) b
    · rw [pow_one]; exact congr($(h i).app a m)
    · rw [pow_one, M.act_of_ne (𝔸.mem i) (by rwa [add_comm])]; rfl⟩

theorem IsClifford.exists_strict (h : IsClifford A B) (K : GradedComplex (Deg ω) R) : ∃ (Z : 𝔸.Large R) (k : Z ⟶ (𝔸.Q R).obj (⨁ fun _ : n => K)) (l : _), IsTri k l ∧
    l ≫ (𝔸.twist R 𝔸.h).map k = ∑ i, (𝔸.Q R).map (imat K (A i)) ≫ times _ (cen (𝔸.x i)) 𝔸.h ∧ ∀ i, ∃ v, k ≫ v = Z.times (cen (𝔸.x i)) 𝔸.h := by
  let ξ (i) (X : GradedComplex (Deg ω) R) : X ⟶ (twistComplex _ R 𝔸.h).obj X := ((toTwistF _ _ (cen (𝔸.x i)) 𝔸.h).mapHomologicalComplex _).app X
  obtain ⟨Z, k, l, w, _, e, d, b⟩ := h.exists_cycles (twistComplex _ R 𝔸.h) ξ
    (fun i _ _ f => (((toTwistF _ _ (cen (𝔸.x i)) 𝔸.h).mapHomologicalComplex _).naturality f).symm) (fun _ _ => rfl) K
  have t : IsTri ((𝔸.Q R).map k) ((𝔸.Q R).map l) := 𝔸.isTri_Q_of_short (S := .mk k l w) fun j =>
    ⟨ObjectProperty.prop_of_isZero _ (isZero_kernel_of_mono (k.f j)), ObjectProperty.prop_of_isZero _ ((ShortComplex.exact_iff_isZero_homology _).1 (e.map _)),
      negligible_of_times fun i => zero_of_epi_comp (cokernel.π (l.f j)) (((toTwistF ..).naturality (cokernel.π (l.f j))).trans (by
        show (GrMod.twistF _ _ 𝔸.h).map ((ξ i Z).f j ≫ cokernel.π (l.f j)) = 0
        rw [← b]; simp; rfl))⟩
  have x (i X) : times ((𝔸.Q R).obj X) (cen (𝔸.x i)) 𝔸.h = (𝔸.Q R).map (ξ i X) ≫ (𝔸.twistQ R 𝔸.h).inv.app X :=
    (Iso.eq_comp_inv ((𝔸.twistQ R 𝔸.h).app X)).2 (𝔸.toTwist_Q R _ X)
  refine ⟨_, _, _, t.comp_iso ((𝔸.twistQ R 𝔸.h).inv.app Z), ?_, fun i => ⟨_, ((x i Z).trans (b i ▸ (𝔸.Q R).map_comp_assoc k (imat K (B i) ≫ l) _)).symm⟩⟩
  rw [Category.assoc, ← show _ = _ ≫ (𝔸.twist R 𝔸.h).map ((𝔸.Q R).map k) from (𝔸.twistQ R 𝔸.h).inv.naturality k, Functor.comp_map (twistComplex ..),
    ← Functor.map_comp_assoc, d, Functor.map_sum, sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [x, Functor.map_comp_assoc]

theorem isFin_of_factor {Z Y : 𝔸.Large R} (fin : isFin _ Y) (k : Z ⟶ Y) (h : ∀ i, ∃ v, k ≫ v = Z.times (cen (𝔸.x i)) 𝔸.h) : isFin _ Z := by
  obtain ⟨C, c⟩ := 𝔸.exists_esize_le_of_factor 1 (ι := fun _ => Unit) fun _ _ => 0
  refine (c R Z Y fun i => ?_).trans_lt (ENNReal.mul_lt_top (by simp) fin)
  obtain ⟨v, e⟩ := h i
  rw [one_smul, pow_one]
  exact ⟨fun _ => k ≫ (𝔸.twistZero R).inv.app Y, fun _ => (𝔸.twistZero R).hom.app Y ≫ v, .trans (by simp) e⟩

variable (n) in
theorem exists_power (I : 𝔸.Mod R) :
    ∃ (K : _) (e : (𝔸.Q R).obj (⨁ fun _ : n => K) ≅ (⨁ fun _ : n => I).obj), ∀ m, (𝔸.Q R).map (imat K m) ≫ e.hom = e.hom ≫ (isFin _).ι.map (imat I m) := by
  obtain ⟨I, fin⟩ := I
  obtain ⟨K, rfl⟩ := I.exists_Q
  refine ⟨K, powerIso K (𝔸.Q R) n ≪≫ (powerIso (C := 𝔸.Mod R) ⟨_, fin⟩ (isFin _).ι n).symm, fun m => ?_⟩
  rw [map_intMatrixHom_eq_powerIso_conj K (𝔸.Q R), map_intMatrixHom_eq_powerIso_conj _ (isFin _).ι]; simp

theorem IsClifford.exists_large (h : IsClifford A B) (I : 𝔸.Mod R) : ∃ (Z : 𝔸.Mod R) (k : Z.obj ⟶ (⨁ fun _ : n => I).obj) (l : _), IsTri k l ∧
    l ≫ (𝔸.twist R 𝔸.h).map k = ∑ i, (imat I (A i)).hom ≫ times _ (cen (𝔸.x i)) 𝔸.h := by
  obtain ⟨K, e, w⟩ := exists_power n I
  obtain ⟨Z, k, l, t, d, b⟩ := h.exists_strict (𝔸 := 𝔸) K
  refine ⟨⟨Z, isFin_of_factor ((⨁ fun _ : n => I).2.of_iso e.symm) k b⟩, k ≫ e.hom, e.inv ≫ l,
    t.of_iso (.refl _) e (.refl _) (Category.id_comp _).symm ((Category.comp_id _).trans (e.hom_inv_id_assoc _).symm), ?_⟩
  rw [Functor.map_comp, Category.assoc, ← Category.assoc l, d, sum_comp, comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc, ← comp_times, ← Category.assoc _ e.hom, w, Category.assoc, e.inv_hom_id_assoc]; rfl

theorem twist_triangle {Z Y : 𝔸.Mod R} {k : Z.obj ⟶ Y.obj} {l} (t : IsTri k l) {A : _ → (Y ⟶ Y)}
    (d : l ≫ (𝔸.twist R 𝔸.h).map k = ∑ i, (A i).hom ≫ times _ (cen (𝔸.x i)) 𝔸.h) : ∃ k : Z ⟶ Y, IsExt Z Y (((twists 𝔸 R).obj 𝔸.h).obj Z) ∧
    ∀ a b, 𝔸.h + a = b → ∃ l, IsTri (((twists 𝔸 R).obj a).map k) l ∧
      l ≫ ((twists 𝔸 R).obj b).map k = ∑ i, ((twists 𝔸 R).obj a).map (A i) ≫ (twists 𝔸 R).times a b _ (𝔸.x i) := by
  refine ⟨ObjectProperty.homMk k, ⟨ObjectProperty.homMk k, ObjectProperty.homMk l, FinPart.isTri_iff.2 t⟩, fun a b s => ?_⟩
  have u := (t.map (𝔸.twist R a)).comp_iso ((𝔸.twistAdd R _ a b s).hom.app Z.obj)
  have v : ((𝔸.twist R a).map l ≫ (𝔸.twistAdd R _ a b s).hom.app Z.obj) ≫ (𝔸.twist R b).map k =
      ∑ i, (𝔸.twist R a).map (A i).hom ≫ (𝔸.mul R (cen (𝔸.x i)) a b).app Y.obj := by
    rw [Category.assoc, ← NatTrans.naturality, Functor.comp_map, ← Functor.map_comp_assoc, d, Functor.map_sum, sum_comp]
    exact Finset.sum_congr rfl fun i _ => (Functor.map_comp_assoc ..).trans (_ ≫= 𝔸.twist_map_toTwist R _ _ s)
  refine ⟨ObjectProperty.homMk _, FinPart.isTri_iff.2 u, (isFin (𝔸.Large R)).ι.map_injective ?_⟩
  rw [Functor.map_sum]
  exact v

variable {σ : Stability (𝔸.Mod R)} {I Z : 𝔸.Mod R}

theorem between_cycles (h : σ.Turns σ ((twists 𝔸 R).obj 𝔸.h).obj (π / 6)) (t : IsExt Z I (((twists 𝔸 R).obj 𝔸.h).obj Z)) (m : σ.Between (-(π / 6)) (π / 6) I) :
    σ.Between (-(π / 3)) (π / 3) Z := by
  obtain ⟨c, -, k⟩ := σ.exists_between Z
  obtain ⟨n, l⟩ := exists_nat_ge c
  replace k : σ.Between (-(π / 3) - n) (π / 3 + n) Z := k.mono
  clear l
  induction n with
  | zero => exact k.mono
  | succ n ih =>
    have := two_le_pi; have := n.cast_nonneg (α := ℝ)
    refine ih ⟨t.above₁ m.above.mono (h.above k.above), σ.below_iff.2 fun Y a => ?_⟩
    exact FinPart.perp_iff.2 ((Perp.map_iff (𝔸.twist R 𝔸.h)).1 (FinPart.perp_iff.1 ((t.below₃ (θ := π / 6 + n) k.below m.below.mono).perp (h.above a))))

def linearOn (φ : Fin (r + 1) → Matrix p q ℤ) (a b : G) (I : 𝔸.Mod R) : (⨁ fun _ : p => ((twists 𝔸 R).obj a).obj I) ⟶ ⨁ fun _ : q => ((twists 𝔸 R).obj b).obj I :=
  biproduct.matrix fun s t => ∑ i, φ i s t • (twists 𝔸 R).times a b I (𝔸.x i)

theorem sum_intMatrixHom_comp_times {C D : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C] [Category D] [Preadditive D] [HasFiniteBiproducts D] (E : Twists ω C D)
    (φ : ι → Matrix p q ℤ) (x : ι → _) (a b) (X : C) : ∑ i, (E.obj a).map (imat X (φ i)) ≫ E.times a b _ (x i) =
      (powerIso X _ p).hom ≫ biproduct.matrix (fun s t => ∑ i, φ i s t • E.times a b X (x i)) ≫ (powerIso X _ q).inv := by
  rw [← Iso.inv_comp_eq, Iso.eq_comp_inv]
  refine biproduct.hom_ext' _ _ fun s => biproduct.hom_ext _ _ fun t => ?_
  have u : biproduct.ι _ s ≫ (powerIso X (E.obj a) p).inv = (E.obj a).map (biproduct.ι (fun _ => X) s) := biproduct.ι_desc ..
  have v : (powerIso X (E.obj b) q).hom ≫ biproduct.π _ t = (E.obj b).map (biproduct.π _ t) := biproduct.lift_π ..
  simp only [Category.assoc, reassoc_of% u, v]
  simp [sum_comp, comp_sum, ← E.natural, ← Functor.map_comp_assoc, imat]

theorem piece_of_exact {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [DecidableEq q] {E : Twists ω D D} {F : FormsAsCovers.Hall.Angles.RankFn D} {I : D} {a b c} {z : Fin (r + 1) → _}
    (h : F.IsExact (∑ i, (E.obj a).map (imat I (A i)) ≫ E.times a b _ (z i)) (∑ i, (E.obj b).map (imat I (A i)) ≫ E.times b c _ (z i)))
    {φ : _ → Matrix p q ℤ} {ψ : _ → Matrix q s ℤ} {u : Matrix q n ℤ} {v : Matrix n q ℤ} {x : Matrix n p ℤ} {y : Matrix s n ℤ} (uv : u * v = 1)
    (hx : ∀ i, A i * v = x * φ i) (hy : ∀ i, u * A i = ψ i * y) : Fintype.card q * F.dim ((E.obj b).obj I) ≤
      F.r (biproduct.matrix fun s t => ∑ i, φ i s t • E.times a b I (z i)) + F.r (biproduct.matrix fun s t => ∑ i, ψ i s t • E.times b c I (z i)) := by
  have g := h.ghost ((E.obj b).map (imat I u)) ((E.obj b).map (imat I v))
  rw [← Functor.map_comp, intMatrixHom_comp, uv, intMatrixHom_one, CategoryTheory.Functor.map_id, F.r_id, F.dim_iso (powerIso ..), F.dim_biproduct] at g
  refine le_trans (by simp) ((g.trans_eq (add_comm ..)).trans (add_le_add ?_ ?_))
  · refine (F.le_of_eq_comp _ _ (sum_intMatrixHom_comp_times E φ z a b I).symm).trans' (F.le_of_eq_comp ((E.obj a).map (imat I x)) (𝟙 _) ?_)
    simp [sum_comp, comp_sum, ← E.natural, ← Functor.map_comp_assoc, hx]
  · refine (F.le_of_eq_comp _ _ (sum_intMatrixHom_comp_times E ψ z b c I).symm).trans' (F.le_of_eq_comp (𝟙 _) ((E.obj c).map (imat I y)) ?_)
    simp [sum_comp, comp_sum, ← E.natural, ← Functor.map_comp_assoc, hy]

theorem IsPiece.exact [DecidableEq q] {φ : Fin (r + 1) → Matrix p q ℤ} {ψ : Fin (r + 1) → Matrix q s ℤ} (h : IsPiece φ ψ) (m : σ.Between (-(π / 6)) (π / 6) I)
    {a b c d} (ab : 𝔸.h + a = b) (bc : 𝔸.h + b = c) (cd : 𝔸.h + c = d) (turn : ∀ g ∈ [𝔸.h, a, b, c, d], σ.Turns σ ((twists 𝔸 R).obj g).obj (π / 6)) :
    Fintype.card q * σ.rk 0 (((twists 𝔸 R).obj b).obj I) ≤ (σ.rankFn 0).r (linearOn φ a b I) + (σ.rankFn 0).r (linearOn ψ b c I) := by
  obtain ⟨n, _, _, A, B, u, v, x, y, h, uv, hx, hy⟩ := h
  obtain ⟨Z, _, _, t, e⟩ := h.exists_large I
  obtain ⟨k, t, tri⟩ := twist_triangle t e
  have z := between_cycles (turn _ (by simp)) t (.biproduct fun _ => m)
  replace z (g) (m) := Slicing.Between.mk ((turn g m).above z.above) ((turn g m).below z.below)
  obtain ⟨l₁, t₁, e₁⟩ := tri a b ab
  obtain ⟨l₂, t₂, e₂⟩ := tri b c bc
  obtain ⟨l₃, t₃, -⟩ := tri c d cd
  have ex : (σ.rankFn 0).IsExact (l₁ ≫ ((twists 𝔸 R).obj b).map k) (l₂ ≫ ((twists 𝔸 R).obj c).map k) := ⟨by simp [t₂.zero_assoc], by
    rw [(σ.rankFn 0).onto_comp (rank_of_below' t₁ (z a (by simp)).below), (σ.rankFn 0).comp_inj _ (rank_of_above t₃ (z d (by simp)).above), (σ.rankFn 0).exact t₂]⟩
  rw [e₁, e₂] at ex
  rw [← dim_rankFn]
  exact piece_of_exact ex uv hx hy

end GaussianCohomology.Angles
