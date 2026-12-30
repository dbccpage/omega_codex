import Gln.ArtinConjecture.AllFields.SphereSpectrum.ZetaOperator.LatticeSummands
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.InducedModule
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.CapProductPullback
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.ZetaOperator₂
open CategoryTheory Ch ArtinAllFields.Cx Function
open scoped TensorProduct Classical
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K R G I : Type} [Field K] [NumberField K] [CommRing R] [Group G] [MulSemiringAction G K] [SmallCategory I]
  {X : Side p K} {S : Set (Pl K)} {W : I → Type} [∀ j, AddCommGroup (W j)] [∀ j, Module R (W j)] [∀ j, Mean p (W j)] [∀ j, Module (ZMod p) (W j)]
  (V : Vals N K R G W) [∀ j, MeanClosed p (coef S (cong p K N) (V.π j) : Set (GA K N → W j))]

variable (X) in
structure IsCoef (γ : ∀ {i j : I}, (i ⟶ j) → GeneralLinearOver K N) (U : MeanDiagram p fun j => coef S (cong p K N) (V.π j)) : Prop where
  one : ∀ j, γ (𝟙 j) = 1
  comp : ∀ {i j k} (φ : i ⟶ j) (ψ : j ⟶ k), γ (φ ≫ ψ) = γ ψ * generalLinearEmbeddingMap (gal K (V.σ ψ)) (γ φ)
  map : ∀ {i j} (φ : i ⟶ j) f, (U.map φ f).1 = fun a => V.fn φ f.1 ((X.emb (γ φ))⁻¹ * a)

def latticeCutoffEnd (j) (m : SmithTheory.Lat p N S) : Module.End (ZMod p) (coef S (cong p K N) (V.π j)) := AddMonoidHom.toZModLinearMap p <|
  .mk' (fun f => ⟨_, cut_mem m f.2⟩) fun _ _ => Subtype.ext (funext fun _ => ite_add_zero)

variable {V} {γ₁ γ₂ : ∀ {i j : I}, (i ⟶ j) → GeneralLinearOver K N} {U₁ U₂ : MeanDiagram p fun j => coef S (cong p K N) (V.π j)}

theorem IsCoef.apply (c : IsCoef X V γ₁ U₁) {i j} (φ : i ⟶ j) (f a) : (U₁.map φ f).1 (X.emb (γ₁ φ) * adelicGeneralLinearMap (gal K (V.σ φ)) a) = V.map φ (f.1 a) := by
  simp [c.map, galFn, EquivariantOperator.adelicGeneralLinearMap_galois_mul]

theorem IsCoef.exists_sum (c : IsCoef X V γ₁ U₁) (h : IsGalLev G X S) : ∃ T, U₁.IsSum T (latticeCutoffEnd V) := by
  have e {i j} (φ : i ⟶ j) (a b : GA K N) : (QuotientGroup.mk (X.emb (γ₁ φ) * adelicGeneralLinearMap (gal K (V.σ φ)) a) : SmithTheory.Lat p N S) =
      QuotientGroup.mk (X.emb (γ₁ φ) * adelicGeneralLinearMap (gal K (V.σ φ)) b) ↔ (QuotientGroup.mk a : SmithTheory.Lat p N S) = QuotientGroup.mk b := by
    rw [QuotientGroup.eq, QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul, Subgroup.mem_comap,
      (EquivariantOperator.part_adelicGeneralLinearMap_galois _ h _).2, adelicGeneralLinearMap_mem_cong]; rfl
  obtain ⟨t, ht⟩ : ∃ t : ∀ {i j : I}, (i ⟶ j) → SmithTheory.Lat p N S → SmithTheory.Lat p N S, ∀ {i j} (φ : i ⟶ j) a,
      t φ (QuotientGroup.mk a) = QuotientGroup.mk (X.emb (γ₁ φ) * adelicGeneralLinearMap (gal K (V.σ φ)) a) :=
    ⟨fun φ m => QuotientGroup.mk (X.emb (γ₁ φ) * adelicGeneralLinearMap (gal K (V.σ φ)) m.out), fun φ a => (e φ _ _).2 (Quotient.out_eq _)⟩
  refine ⟨⟨t, fun j => QuotientGroup.mk_surjective.forall.2 (by simp [ht, c.one]), fun φ ψ => QuotientGroup.mk_surjective.forall.2 ?_⟩,
    fun j m v => Subtype.ext (isMean_cut m _), fun φ m f => Subtype.ext (funext fun a => ?_), fun j m f => Subtype.ext (funext fun a => ?_),
    fun j m n f ne => Subtype.ext (funext fun a => ?_), fun j f => ?_⟩
  · simp only [ht, c.comp, V.σ_comp, map_mul, EquivariantOperator.adelicGeneralLinearMap_galois_mul, adelicGeneralLinearMap_emb (h.side _), mul_assoc, implies_true]
  · obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective m
    obtain ⟨a, rfl⟩ := ((mul_left_surjective (X.emb (γ₁ φ))).comp (EquivariantOperator.adelicGeneralLinearMap_bijective (K := K) (V.σ φ)).2) a
    simp only [Function.comp_apply, c.apply, ht]
    exact (if_congr (e φ a m) (c.apply φ f a) (V.map φ).map_zero.symm).trans (apply_ite (V.map φ) _ _ _).symm
  · exact ite_congr rfl (fun e => if_pos e) fun _ => rfl
  · exact ite_eq_right_iff.2 fun e => if_neg (e ▸ ne)
  obtain ⟨s, e⟩ := ZetaOperator₂.exists_sum f.2
  rw [← show ∑ m ∈ s, latticeCutoffEnd V j m f = f from Subtype.ext ((Submodule.coe_sum ..).trans e)]
  exact sum_mem fun m _ => AddSubmonoid.subset_closure ⟨m, Subtype.ext (funext fun a => ite_congr rfl (fun e => if_pos e) fun _ => rfl)⟩

theorem val_smul {j} (r : ZMod p) (f : coef S (cong p K N) (V.π j)) : (r • f).1 = r • f.1 := rfl

variable [Algebra ℤ_[p] R] [StableData p] [Stable p] (h : IsGalLev G X S) (c₁ : IsCoef X V γ₁ U₁) (c₂ : IsCoef X V γ₂ U₂) (ch : (p : R) = 0) {la : (Af K)ˣ → R}
  (cl : IsClassFn S la) (inv : ∀ (σ : G) x, la (ideleMap (gal K σ) x) = la x) (ml : ∀ j x, IsMean p fun w : W j => la x • w)
  {𝒯 : Submodule (ZMod p) (Mat K N N → ZMod p)} [MeanClosed p (𝒯 : Set (Mat K N N → ZMod p))] (h𝒯 : ∀ t, t ∈ 𝒯 ↔ Lc.IsSch (Ab.invs N S) t)
  {T : MeanDiagram p fun _ : I => 𝒯} (hT : ∀ {i j} (φ : i ⟶ j) t (y : Mat K N N), (T.map φ t).1 (X.mvMat (γ₁ φ, γ₂ φ) (y.map (finiteAdeleEmbeddingMap (gal K (V.σ φ))))) = t.1 y)
  {A : Type} [AddCommGroup A] [Module (ZMod p) A] [Mean p A] {Y : MeanDiagram p fun _ : I => A} {ε : A →+ Pt N N K → ZMod p} (mε : IsMean p ε)
  (hY : ∀ {i j} (φ : i ⟶ j) ψ (z : Pt N N K), z.2 ∈ Ab.invs N S → ε (Y.map φ ψ) (X.mv (γ₁ φ, γ₂ φ) (EquivariantOperator.galPt (V.σ φ) z)) = ε ψ z)
  (mem : ∀ j ψ, ∀ f ∈ coef S (cong p K N) (V.π j), (fun z => ε ψ z • X.zetaKernel S (cong p K N) stdTest la f z) ∈ schwartzTensor _ (coef S (cong p K N) (V.π j)))
include h c₁ c₂ ch cl inv ml h𝒯 hT mε hY mem

theorem exists_mid : ∃ g : ∀ j, A ⊗[ZMod p] coef S (cong p K N) (V.π j) → coef S (cong p K N) (V.π j) ⊗[ZMod p] 𝒯,
    Sph (𝟭 I) (Y.tensor U₂).lift (U₁.tensor T).lift 0 g ∧
    ∀ j ψ f y a, (evT 𝒯 (g j (ψ ⊗ₜ f)) y).1 a = ε ψ (a, y) • X.zetaKernel S (cong p K N) stdTest la f.1 (a, y) := by
  have P (j) := EquivariantOperator.isPull (G := G) (X := X) (π := V.π j) h.1 ch cl
  have ext {j} {s t : coef S (cong p K N) (V.π j) ⊗[ZMod p] 𝒯} (e : ∀ y a, (evT 𝒯 s y).1 a = (evT 𝒯 t y).1 a) : s = t :=
    evalTensor_injective 𝒯 (funext fun y => Subtype.ext (funext (e y)))
  have (j ψ) (f : coef S (cong p K N) (V.π j)) : ∃ t : coef S (cong p K N) (V.π j) ⊗[ZMod p] 𝒯,
      ∀ y a, (evT 𝒯 t y).1 a = ε ψ (a, y) • X.zetaKernel S (cong p K N) stdTest la f.1 (a, y) := by
    obtain ⟨s, m⟩ := Lc.mem_schwartzTensor.1 (mem j ψ f f.2)
    have s' : Lc.IsSch (Ab.invs N S) fun y => (⟨_, m y⟩ : coef S (cong p K N) (V.π j)) :=
      ⟨.desc _ Subtype.val s.1 Subtype.val_injective, s.2.mono fun y n e => n (Subtype.ext e),
        support_subset_iff'.2 fun y n => Subtype.ext (funext fun a => smul_eq_zero_of_right _ (Ab.zker_eq_zero_of_not_mem_invs n))⟩
    obtain ⟨t, e⟩ := mem_range_evalTensor 𝒯 s'.finite fun a n => (h𝒯 _).2 (s'.comp (Set.indicator {a} 1) (if_neg n.symm))
    exact ⟨t, fun _ _ => by rw [e]⟩
  choose t ht using this
  obtain ⟨g, hg⟩ : ∃ g : ∀ j, A ⊗[ZMod p] coef S (cong p K N) (V.π j) →ₗ[ZMod p] coef S (cong p K N) (V.π j) ⊗[ZMod p] 𝒯, ∀ j ψ f, g j (ψ ⊗ₜ f) = t j ψ f := by
    have r (j ψ f f') : t j ψ (f + f') = t j ψ f + t j ψ f' := ext (by simp [ht, ((P j).lin [(default, 1)] nofun).add _ f.2 _ f'.2])
    have l (j ψ ψ' f) : t j (ψ + ψ') f = t j ψ f + t j ψ' f := ext (by simp [ht, add_smul])
    exact ⟨fun j => TensorProduct.lift ((AddMonoidHom.mk' (fun ψ => (AddMonoidHom.mk' (t j ψ) (r j ψ)).toZModLinearMap p)
      fun x y => LinearMap.ext (l j x y)).toZModLinearMap p), fun _ _ _ => rfl⟩
  obtain ⟨_, sum⟩ := c₂.exists_sum h
  refine ⟨_, (sum.tensor Y).sph (U₁.tensor T) (fun j => (g j).toAddMonoidHom) (fun {i j} φ x => ?_) fun j m => ?_, by simp [hg, ht]⟩
  · refine CompatibilityTheory.TensorProduct.induction_on x (by simp) (fun ψ f => ext fun y a => ?_) (by simp +contextual only [map_add, implies_true])
    obtain ⟨a, rfl⟩ := ((mul_left_surjective (X.emb (γ₁ φ))).comp (EquivariantOperator.adelicGeneralLinearMap_bijective (K := K) (V.σ φ)).2) a
    obtain ⟨y, rfl⟩ : ∃ z, X.mvMat (γ₁ φ, γ₂ φ) z = y := ⟨X.mvMat (γ₁ φ, γ₂ φ)⁻¹ y, by rw [← Ab.mvMat_mul, mul_inv_cancel, Ab.mvMat_one]⟩
    obtain ⟨y, rfl⟩ := (EquivariantOperator.mat_bij (K := K) (V.σ φ)).2 y
    have k (s) : (evT 𝒯 ((U₁.tensor T).map φ s) (X.mvMat (γ₁ φ, γ₂ φ) (y.map (finiteAdeleEmbeddingMap (gal K (V.σ φ)))))).1 (X.emb (γ₁ φ) * adelicGeneralLinearMap (gal K (V.σ φ)) a) =
        V.map φ ((evT 𝒯 s y).1 a) := CompatibilityTheory.TensorProduct.induction_on s (by simp)
      (fun f u => by simp only [MeanDiagram.tensor_map, evalTensor_tmul, val_smul, Pi.smul_apply, hT, c₁.apply, ZMod.map_smul]) (by simp +contextual)
    have z := congrFun ((P j).eqv (γ₁ φ, γ₂ φ) (default, 1) _ (h.galFn_coef (V.mem φ) _ f.2)) (X.mv (γ₁ φ, γ₂ φ) (EquivariantOperator.galPt (V.σ φ) (a, y)))
    change X.orientationGenerator R _ _ • X.zetaKernel _ _ _ _ _ (X.mv _ _) = _ at z
    rw [EquivariantOperator.orientation_eq_one₂ ch, one_smul, ← (P j).mv_mul, inv_mul_cancel, (P j).mv_one, EquivariantOperator.zker_galFn_galPt _ ch h cl (inv _) _ f.2] at z
    simp only [Function.comp_apply, k, MeanDiagram.tensor_map, LinearMap.toAddMonoidHom_coe, hg, ht, c₂.map, ZMod.map_smul]
    refine (congrArg (_ • ·) z.symm).trans ?_
    by_cases n : y ∈ Ab.invs N S
    · exact congrArg (· • _) (hY φ ψ (a, y) n)
    · simp only [Ab.zker_eq_zero_of_not_mem_invs (z := (a, y)) n, map_zero, smul_zero]
  refine IsMean.of_tmul (g j ∘ₗ (latticeCutoffEnd V j m).lTensor A) fun v w => ext fun y a => ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, hg, isMean_evalTensor 𝒯 _, mean_apply, coe_mean, ht, mε v]
  exact (congrArg (_ • ·) (congrFun (isMean_zker_cut ch (ml j) m fun k => (w k).1) (a, y))).trans (IsMean₂.smul _ _)

theorem exists_push {k Z : Type} [Field k] [CharP k p] [PerfectRing k p] [Module (ZMod p) k] (ι : k →+* R) (mι : ∀ j, IsMean₂ p fun (a : k) (w : W j) => ι a • w)
    {B : Act I Z} {M : OrientedSphereDiagram p I} {n} {μ : List Z → Set (Mat K N N) → k} (dist : ∀ s, Kron.IsDist (Ab.invs N S) (μ s))
    (sph : (Fam.bar B T).Spherical (.const p I k) M n fun _ s t => integ (μ s) fun y => t.1 y • (1 : k)) :
    ∃ c, (Fam.bar B (Y.tensor U₂)).Spherical U₁ M n c ∧ ∀ j s, s.length = n + 1 → ∀ ψ f,
      (c j s (ψ ⊗ₜ f)).1 = fun a => integ (fun U => ι (μ s U)) fun y => ε ψ (a, y) • X.zetaKernel S (cong p K N) stdTest la f.1 (a, y) := by
  obtain ⟨g, sg, hg⟩ := exists_mid h c₁ c₂ ch cl inv ml h𝒯 hT mε hY mem
  obtain ⟨ν, hν⟩ : ∃ ν : ∀ j, coef S (cong p K N) (V.π j) →ₗ[ZMod p] k →ₗ[ZMod p] coef S (cong p K N) (V.π j), ∀ j f r, ν j f r = ι r • f :=
    ⟨fun j => (AddMonoidHom.mk' (fun f => (AddMonoidHom.mk' (fun r => ι r • f) (by simp [add_smul])).toZModLinearMap p)
      fun x y => LinearMap.ext fun r => smul_add (ι r) x y).toZModLinearMap p, fun _ _ _ => rfl⟩
  obtain ⟨c, sc, hc⟩ := sph.exists_tensor U₁ ν (fun φ f r => by ext; simp [hν, c₁.map, galFn])
    fun j v w => by simp only [hν]; exact Subtype.ext (funext fun a => mι j w _)
  refine ⟨_, sc.pre sg, fun j s l ψ f => funext fun a => ?_⟩
  simp only [← hg]
  suffices ∀ x, (Lc.IsSch (Ab.invs N S) fun y => (evT 𝒯 x y : coef S (cong p K N) (V.π j)).1 a) ∧
    (c j s x).1 a = integ (fun U => ι (μ s U)) fun y => (evT 𝒯 x y).1 a from (this _).2
  have one (f : coef S (cong p K N) (V.π j)) (t : 𝒯) : (Lc.IsSch (Ab.invs N S) fun y => (evT 𝒯 (f ⊗ₜ t) y).1 a) ∧
      (c j s (f ⊗ₜ t)).1 a = integ (fun U => ι (μ s U)) fun y => (evT 𝒯 (f ⊗ₜ t) y).1 a := by
    have u := (h𝒯 _).1 t.2
    have := Lc.integ_mapₛₗ (φ := ι) (dist s) (u.comp (· • (1 : k)) (zero_smul ..)) ⟨⟨fun r => ι r • f.1 a, by simp [add_smul]⟩, by simp [mul_smul]⟩
    simp only [ZMod.map_smul] at this
    simp only [evalTensor_tmul, val_smul, Pi.smul_apply, hc j s l, hν]
    exact ⟨u.comp (· • f.1 a) (zero_smul ..), by simpa using this.symm⟩
  refine fun x => CompatibilityTheory.TensorProduct.induction_on x (by simpa only [TensorProduct.tmul_zero] using one 0 0) one fun x y u v => ?_
  simp only [map_add, Pi.add_apply, Submodule.coe_add, sc.add j s l x trivial y trivial, u.2, v.2]
  exact ⟨u.1.add v.1, (Lc.integ_add (fun _ _ a b d => by simp only [dist s _ _ a b d, map_add]) u.1 v.1).symm⟩

end ArtinAllFields.SphereSpectrum.ZetaOperator₂
