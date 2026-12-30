import Gln.GaussianModel.ArthurParameters.Tower.SheafBundleProduct
import Gln.GaussianModel.ArthurParameters.Tower.Defs
import Gln.GaussianModel.ArthurParameters.SquareIntegrable.VectorClasses

namespace ArthurParameters.Tower

open CategoryTheory Limits RamanujanBound Variety Spectator Function Axes Pairing Descent
open scoped RamanujanBound.Pairing.Corner RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

variable {k : Type} [Field k] {q : ℕ} {X P : Variety k} {𝔏 𝔅 : (base k q).Alg} {R : Type} [Ring R] [BigLength R] (c : Segre q X)

theorem Segre.isExt_map {𝒜 : X.Alg} {E F Q : (c.big 𝒜 𝔅).Large R} (t : IsExt E F Q) (W) :
    IsExt ((c.push 𝒜 R W).obj E) ((c.push 𝒜 R W).obj F) ((c.push 𝒜 R W).obj Q) := t.map (c.push 𝒜 R W)

variable [P.Projective] [X.Projective] {Γ Ω : Type} [Group Γ] {π : P.Covering Γ} [π.Smooth] [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ]
  (𝒪 : π.Operators 𝒞) {f : Map X P} (flat : f.FlatOn .univ) (inj : Injective f.deg) {s n : ℕ}

def vector (θ : Fin n → Bundle 𝔅 →₀ ℝ) (L : Bundle 𝔅 → P.Point → P.Mod → 𝒞 → ℝ) (x : P.Point) (V : P.Mod) (A : 𝒞) : EuclideanSpace ℝ (Fin n) :=
  .toLp 2 fun i => Finsupp.linearCombination ℝ (L · x V A) (θ i)

variable (π) in
def IsNear (g : Fin s → P.G) (b : P.Point → P.Mod → ℝ) (δ W : ℝ) (S : P.Point → P.Mod → 𝒞 → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (ℓ : (P.Point → P.Mod → 𝒞 → EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ) (a a' : ℝ), (∀ S, IsVectorClass π b S →
    |ℓ S| ≤ a ∧ |∑ I : Finset (Fin s), (-1 : ℤ) ^ I.card • ℓ fun x V => S x (V.twist (∑ v ∈ I, g v))| ≤ a') → |ℓ S| ≤ δ * a + W * a'

variable {E F Q : (c.big (𝒪.toAlg.comap f) 𝔅).Large R}

def cls (E : (c.big (𝒪.toAlg.comap f) 𝔅).Large R) (W : Bundle 𝔅) := (𝒪.colouredBaseOfFlat flat inj c.toCoords).cls ((c.push _ R W).obj E)

theorem near (h : isFin _ E) (W) : (𝒪.colouredBaseOfFlat flat inj c.toCoords).Near ((c.push _ R W).obj E) := ColouredBase₂.near _ ⟨_, KeepsFin.fin (F := c.push _ R W) h⟩

theorem cls_ext (t : IsExt E F Q) (a : isFin _ E) (b : isFin _ Q) : cls c 𝒪 flat inj F = cls c 𝒪 flat inj E + cls c 𝒪 flat inj Q :=
  funext fun W => (ColouredBase₂.cls_ext _ (c.isExt_map t W) (near c 𝒪 flat inj a W) (near c 𝒪 flat inj b W)).2

theorem cls_iso {E F : (c.axes (𝒪.toAlg.comap f)).Large R} (h : (𝒪.colouredBaseOfFlat flat inj c.toCoords).Near E) (i : E ≅ F) :
    (𝒪.colouredBaseOfFlat flat inj c.toCoords).cls F = (𝒪.colouredBaseOfFlat flat inj c.toCoords).cls E :=
  (ColouredBase₂.cls_ext _ ((IsExt.id_zero _ ((isFin _).ι.map_isZero (isZero_zero _))).iso₂ i) h (ColouredBase₂.near _ _)).2.trans
    (add_eq_left.2 ((𝒪.colouredBaseOfFlat flat inj c.toCoords).cls_additive.zero (isZero_zero _)))

def Far (E : (c.big (𝒪.toAlg.comap f) 𝔅).Large R) : Prop := ∀ w : X.Point, f.pt w ∈ π.Z → ∃ σ : X.Form,
  σ.val ∉ w.ideal ∧ Off (central _ ((X.fst _).ring σ.val)) E ∨
    σ.val ∈ w.ideal ∧ IsIso (((c.big _ 𝔅).toTwist R (central _ ((X.fst _).ring σ.val)) ((X.fst _).deg σ.deg)).app E)

theorem Far.cls (h : Far c 𝒪 Q) (t : IsExt E F Q) (a : isFin _ E) (g) :
    cls c 𝒪 flat inj (((c.big _ 𝔅).twist R g).obj F) = cls c 𝒪 flat inj (((c.big _ 𝔅).twist R g).obj E) := funext fun W => by
  obtain ⟨n, z⟩ := 𝒪.cls_of_off flat inj c.toCoords (Q := (c.push _ R W).obj (((c.big _ 𝔅).twist R g).obj Q)) fun w m => (h w m).imp fun σ h =>
    ⟨central _ σ.val, rfl, h.imp (.imp_right fun h => c.off_push W σ (off_twist h g)) (.imp_right fun h => (c.push_twist W σ _).2 (isIso_twist h g))⟩
  exact (ColouredBase₂.cls_ext _ (c.isExt_map (t.map ((c.big _ 𝔅).twist R g)) W) (near c 𝒪 flat inj (KeepsFin.fin a) W) n).2.trans (add_eq_left.2 z)

variable (𝔅) in
theorem exists_vector (d : ℕ) : ∃ b, ∀ {n} {θ : Fin n → Bundle 𝔅 →₀ ℝ}, IsRound d θ → ∀ (R : Type) [Ring R] [BigLength R] (E : (c.big (𝒪.toAlg.comap f) 𝔅).Mod R),
    ∃ S, vector θ (cls c 𝒪 flat inj E.obj) = ‖E‖ • S ∧ IsVectorClass π b S := by
  let t := 𝒪.colouredBaseOfFlat flat inj c.toCoords
  choose! b le using fun x (V : P.Mod) (z : x ∈ π.Z) (o : V.Over x) => c.exists_sum_abs_cls_push_le_mul_norm 𝔅 (t.colourSectionsAt z) (t.admits z o) d
  refine ⟨fun x V => b x V, fun {n θ} round R _ _ E => ?_⟩
  have inner (v : EuclideanSpace ℝ (Fin n)) x V A : ⟪v, vector θ (cls c 𝒪 flat inj E.obj) x V A⟫ =
      ∑ i, v i * Finsupp.linearCombination ℝ (cls c 𝒪 flat inj E.obj · x V A) (θ i) := by simp [vector, PiLp.inner_apply, mul_comm]
  have bound {x V} {ι : Type} [Fintype ι] (A : ι → 𝒞) (z : x ∈ π.Z) (o : V.Over x) (dis : Pairwise (Disjoint on A)) :
      ∑ j, ‖vector θ (cls c 𝒪 flat inj E.obj) x V (A j)‖ ≤ b x V * ‖E‖ := by
    choose w cheap e using fun v : EuclideanSpace ℝ (Fin n) => round (‖v‖⁻¹ • v) (by simp [norm_smul, inv_mul_le_one])
    refine le_trans (Finset.sum_le_sum fun j _ => le_abs_self _ |>.trans' (le_of_eq ?_)) (le x V z o R E dis fun j => cheap (vector θ (cls c 𝒪 flat inj E.obj) x V (A j)))
    simp only [← t.cls_eq _ z o]
    refine .trans ?_ ((inner ..).trans (e _ _ fun U _ W h => congr($((t.cls_ext (c.isExt_push h E.obj) (near c 𝒪 flat inj E.2 U) (near c 𝒪 flat inj E.2 W)).2) x V (A j))).symm)
    rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm, ← mul_assoc, inv_mul_mul_self]
  refine ⟨‖E‖⁻¹ • vector θ (cls c 𝒪 flat inj E.obj), ?_, fun v => ?_, fun A z o dis => ?_⟩
  · obtain h | h := ne_or_eq ‖E‖ 0
    · rw [smul_inv_smul₀ h]
    rw [h, zero_smul]
    funext x V A
    by_cases m : x ∈ π.Z ∧ V.Over x
    · simpa [h] using bound (fun _ : Unit => A) m.1 m.2 Subsingleton.pairwise
    · ext; simp [vector, cls, ColouredBase₂.cls_eq_zero_of_not_over _ _ m, Finsupp.linearCombination_apply]
  · have sum {ι : Type 1} (s : Finset ι) {l : ι → P.Point → P.Mod → 𝒞 → ℝ} (h : ∀ i, π.IsClass (l i)) : π.IsClass (∑ i ∈ s, l i) :=
      Finset.sum_induction _ _ (fun _ _ => .add) (by simpa using! (t.isClass (t.near (R := R) (HasZeroObject.zero' _).zero)).smul 0) fun i _ => h i
    convert (sum .univ fun i : ULift (Fin n) => (sum (θ i.1).support fun W => (t.isClass (near c 𝒪 flat inj E.2 W)).smul (θ i.1 W)).smul (v i.1)).smul ‖E‖⁻¹ using 1
    funext x V A
    simp [real_inner_smul_right, inner, Finsupp.linearCombination_apply, Finsupp.sum]
    exact .inl (Fintype.sum_equiv Equiv.ulift.symm _ _ fun _ => rfl)
  · simp only [Pi.smul_apply, norm_smul, ← Finset.mul_sum, norm_inv, Real.norm_of_nonneg (FinPart.norm_nonneg E)]
    exact inv_mul_le_of_le_mul₀ (FinPart.norm_nonneg E) (Nat.cast_nonneg _) ((bound A z o dis).trans_eq (mul_comm ..))

theorem isNear_of_descends {θ : Fin n → Bundle 𝔅 →₀ ℝ} {b}
    (scaled : ∀ E : (c.big (𝒪.toAlg.comap f) 𝔅).Mod R, ∃ S, vector θ (cls c 𝒪 flat inj E.obj) = ‖E‖ • S ∧ IsVectorClass π b S)
    (L : Fin s → (c.big (𝒪.toAlg.comap f) 𝔅).Line) {g : Fin s → P.G} {J : Fin s → Finset (Fin s)} (hJ : ∀ v, v ∈ J v)
    (hg : ∀ v, (X.fst (base k q)).deg (f.deg (g v)) = ∑ i ∈ J v, (L i).deg) {δ W} {A : (c.big (𝒪.toAlg.comap f) 𝔅).Mod R}
    (descends : Descends (fun i => (L i).deg) δ W A) : IsNear π g b δ W (vector θ (cls c 𝒪 flat inj A.obj)) := by
  intro ℓ a a' test
  have add : TriAdditive fun E : (c.big (𝒪.toAlg.comap f) 𝔅).Mod R => ℓ (vector θ (cls c 𝒪 flat inj E.obj)) := by
    intro E F Q t
    dsimp only
    rw [← map_add, cls_ext c 𝒪 flat inj (FinPart.isExt_iff.1 t) E.2 Q.2]
    congr 1; ext; simp [vector, Finsupp.linearCombination_apply, mul_add]
  choose S eq hS using scaled
  replace test E := test _ (hS E)
  refine descends add ((abs_nonneg _).trans (test A).1) ((abs_nonneg _).trans (test A).2) (fun E => ?_) fun E => (abs_fibre_le L hJ add E).trans ?_
  · rw [eq, map_smul, norm_smul_of_nonneg (FinPart.norm_nonneg E), mul_comm]; exact mul_le_mul_of_nonneg_right (test E).1 (FinPart.norm_nonneg E)
  have tw d : vector θ (cls c 𝒪 flat inj ((FinPart.map ((c.big _ 𝔅).twist R ((X.fst _).deg (f.deg d)))).obj E).obj) = ‖E‖ • fun x (V : P.Mod) => S E x (V.twist d) := by
    refine .trans (congrArg (vector θ) (funext₃ fun W x V => ?_ : _ = fun W x (V : P.Mod) => cls c 𝒪 flat inj E.obj W x (V.twist d))) (funext₂ fun x V => congrFun₂ (eq E) x (V.twist d))
    exact congr($(cls_iso c 𝒪 flat inj (near c 𝒪 flat inj (KeepsFin.fin E.2) W) (c.push_twist W ⟨f.deg d, 0, zero_mem _⟩ E.obj).1.some) x V).symm.trans
      (ColouredBase₂.cls_twist _ ((FinPart.map (c.push _ R W)).obj E) d x V)
  simp only [← hg, ← map_sum (X.fst (base k q)).deg, ← map_sum f.deg, tw, map_smul, smul_comm _ ‖E‖, ← Finset.smul_sum]
  rw [smul_eq_mul, abs_mul, abs_of_nonneg (FinPart.norm_nonneg E), mul_comm]; exact mul_le_mul_of_nonneg_right (test E).2 (FinPart.norm_nonneg E)

namespace Corner

variable {𝒪} {K : Type} [Field K] {D : LenCat K} {Z : Set X.Point} {h : X.G} {bound : X.PoleBound Z h} {ε : ℝ} {σ : Z → X.Form}
  {l : Spectator.Sheaf 𝔏 → P.Point → P.Mod → 𝒞 → ℝ} (Φ : Corner 𝔏 𝒪 f bound ε σ l D) (e : Enlargement D)

abbrev values : Values 𝔏 (𝒪.toAlg.comap f) D := ⟨Φ.Φ, Φ.scalar⟩

theorem splits (w : Z) : Splits (Φ.values.el e.F) (σ w) := ⟨inferInstance, fun {A B _ u v} s => by
  obtain ⟨t, ht, b⟩ : ∃ t ∈ ((Φ.values.el e.F).obj _).homDeg ((Φ.values.el e.F).obj B) (σ w).deg, ∀ m, (Φ.values.el e.F).map v (t m) = (σ w).val • m := Φ.split w e s
  have i : Injective ((Φ.values.el e.F).map u).hom := (GrMod.injective_modMap ..).2 fun g =>
    have := (Φ.exact s.1 g).1; (ModuleCat.mono_iff_injective _).1 (e.F.map_mono ((Φ.Φ.map u).app g))
  have x : Function.Exact ((Φ.values.el e.F).map u).hom ((Φ.values.el e.F).map v).hom := (GrMod.exact_modMap ..).2 fun g =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 ((Φ.exact s.1 g).2.map e.F).2
  generalize Φ.values.el e.F = F at t ht b i x
  obtain ⟨r, a⟩ : ∃ r : F.obj B →ₗ[X.A] F.obj A, ∀ m, F.map u (r m) = (σ w).val • m - t (F.map v m) :=
    exists_lift i (LinearMap.lsmul _ _ (σ w).val - t ∘ₗ (F.map v).hom) fun m => (x _).1 (by simp [b])
  exact ⟨i, r, fun g m d => Mod.mem_of_injective i (a m ▸ sub_mem (Mod.smul_mem' _ (σ w).mem d (add_comm ..)) (ht _ _ ((F.map v).map_mem d))), t, ht, by simp [a], b⟩⟩

theorem cls_total (hσ : ∀ w, (σ w).val ∉ w.1.ideal) {N N' : Spectator.Sheaf 𝔏} {α : N.Second 𝔅} {W} (S : IsSections α W n N') :
    Tower.cls c 𝒪 flat inj (((c.big _ 𝔅).twist e.R ((c.acts (𝒪.toAlg.comap f) 𝔅).τ n)).obj ((Axes.of _ e.R).obj ((Φ.values.total α).map e.F))) W = l (N'.twist 0) := by
  obtain ⟨Q, p, t⟩ := IsTri.cone (((c.fibred _).ofImage e.R).app ((Φ.values.total N'.self).map e.F))
  have ext := t.isExt.iso₁ ((Axes.of _ e.R).mapIso (Φ.values.resIso e.F c))
  obtain ⟨n, z⟩ := 𝒪.cls_of_off flat inj c.toCoords (Q := Q) fun w m => by
    by_cases h : w ∈ Z
    · obtain ⟨τ, irr, ne⟩ := exists_form w.relevant
      exact ⟨σ ⟨w, h⟩ * τ, central _ _, rfl, .inl ⟨w.isPrime.mul_notMem (hσ ⟨w, h⟩) ne, Values.off_ofImage c ((Φ.splits e _).mul τ) (Ideal.mul_mem_left _ _ irr) t⟩⟩
    obtain ⟨s, mem, inv⟩ := Φ.inverts w m h
    have key {Y : Variety k} {𝒜 : Y.Alg} (c : Coords Y) {M : GrMod 𝒜.deg D} {x : Subring.center _} {g} (h : Inverts g x.1 M) :
        IsIso (((c.axes 𝒜).toTwist e.R x g).app ((Axes.of _ e.R).obj (M.map e.F))) :=
      have : IsIso ((toTwistF 𝒜.deg _ x g).app (M.map e.F)) := (GrMod.isIso_iff _).2 fun a => have := h a _ (add_comm g a); e.F.map_isIso (M.act a (a + g) x)
      IsIso.of_isIso_fac_right ((c.axes 𝒜).toTwist_of e.R x (g := g) (M.map e.F))
    refine ⟨s, central _ s.val, rfl, .inr ⟨mem, isIso_times_ext ext (key c.toCoords (inv _))
      (((c.fibred _).image_twist (x := central _ s.val) (Alg.algebraMap_mem _ s.mem) _).2 (key c.coords ?_))⟩⟩
    rintro ⟨a, j⟩ ⟨b, j'⟩ w
    obtain rfl : j = j' := (zero_add j).symm.trans (congrArg Prod.snd w)
    exact (congrArg IsIso ((Φ.values.balanced N'.self).act_inl a b j _)).mpr (inv _ a b (congrArg Prod.fst w))
  obtain ⟨i⟩ := (Φ.values.map e.F).times_total c S
  replace i := Functor.mapIso _ (Functor.mapIso _ (Functor.mapIso _ (Φ.values.totalMap α e.F))) ≪≫ i ≪≫ Functor.mapIso _ (Φ.values.totalMap N'.self e.F).symm
  exact (ColouredBase₂.cls_ext _ (ext.iso₂ (((c.fibred _).image e.R).mapIso i).symm) (Φ.cls _ flat inj _ e).1 n).2.trans ((add_eq_left.2 z).trans (Φ.cls _ flat inj _ e).2)

end Corner

end

end ArthurParameters.Tower
