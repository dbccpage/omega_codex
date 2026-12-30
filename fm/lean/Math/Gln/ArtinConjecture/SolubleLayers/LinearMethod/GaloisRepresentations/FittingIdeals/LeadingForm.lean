import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Vector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.LeadingFormAlgebra
noncomputable section
namespace ArtinSoluble.L.Rep
open Matrix Lines IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A R k ν ι κ : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [Field k] [Algebra A k] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {S T Z : Set (Place p)} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν R} {ℓ : ι → ν → R}

theorem Divides.map {r Θ} (h : Divides A W T r Θ) {A' R' : Type} [CommRing A'] [CA.IsCNL A'] [CommRing R'] [Algebra A' R']
    (j : A →+* A') [IsLocalHom j] (f : R →+* R') (hf : ∀ a, f (algebraMap A R a) = algebraMap A' R' (j a)) :
    Divides A' (W.map f) T r (f Θ) := by
  obtain ⟨σ, _, _, N, l, m, ⟨h, hh, H⟩, h1, h2⟩ := h
  let N' := Submodule.span R' ((f ∘ ·) '' (N : Set (σ → R)))
  refine ⟨σ, _, _, N', fun i => f ∘ l i, fun i => f ∘ m i, ?_, by simpa using FittingLeadingForm.fittLe_map h1 f, fun t M hM => ?_⟩
  swap
  · rw [← Set.image_singleton, ← Ideal.map_span]
    refine FittingLeadingForm.fittLe_map h2 f t M fun i => SetLike.le_def.1 (sup_le_sup_right (sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_)) _) (hM i)
    · exact Set.image_mono fun _ => Submodule.mem_sup_left
    · exact Set.range_subset_iff.2 fun i => ⟨_, Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩), rfl⟩
  let _ := f.toAlgebra
  let _ := j.toAlgebra
  let _ := (f.comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R R' := .of_algebraMap_eq' rfl
  have : IsScalarTower A A' R' := .of_algebraMap_eq hf
  let q : (σ → R) ⧸ N →ₗ[R] (σ → R') ⧸ N' := N.liftQ (N'.mkQ.restrictScalars R ∘ₗ (Algebra.linearMap R R').compLeft σ) fun v hv =>
    (Submodule.Quotient.mk_eq_zero N').2 (Submodule.subset_span ⟨v, hv, rfl⟩)
  have c := (isContCocycle_base (R' := R') (ρ := W)).2
    (IsContCocycle.map hh ((q.restrictScalars A).compLeft ν) fun g x => funext (map_matVec q (W g) x))
  refine ⟨_, ⟨c.mul, c.cont.extend (IsCont.jacobson_le j), c.unr⟩, fun E _ _ φ => ?_⟩
  let _ := Module.compHom E f
  have : IsScalarTower R R' E := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨H1, H2⟩ := H E (φ.restrictScalars R ∘ₗ q)
  refine ⟨fun b => Submodule.linearMap_qext _ ((Pi.basisFun R' σ).ext fun i => ?_), fun b => H2 fun v hv => ?_⟩
  · rw [show Pi.basisFun R' σ i = f ∘ Pi.single i 1 by ext; simp [Pi.single_apply]]
    exact LinearMap.congr_fun (H1 b) (N.mkQ (Pi.single i 1))
  · refine (sup_le ?_ ?_ : _ ≤ LinearMap.ker ((φ.restrictScalars R ∘ₗ q) ∘ₗ N.mkQ)) hv <;>
      refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => b _ ?_)
    exacts [Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩), Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)]

namespace FittingLeadingForm
theorem cycle_eq_zero {c} (hc : c ∈ cycles W) {h} (hh : h ∈ trivialOn W.lin (pPlaces p)) : (c.sum fun g a => a ⬝ᵥ h g) = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (Finsupp.lsum R fun g => (dotProductBilin R R).flip (h g)))).2 ?_ hc
  rintro c ⟨v, hv, k⟩
  obtain ⟨x, hx⟩ := hh v hv
  change ∑ g ∈ c.support, c g ⬝ᵥ h g = 0
  refine Eq.trans ?_ ((congrArg (· ⬝ᵥ x) k.zero).trans (zero_dotProduct x))
  simp only [Finsupp.sum, sum_dotProduct, ← dotProduct_mulVec, sub_mulVec, one_mulVec]
  exact Finset.sum_congr rfl fun g hg => congrArg _ (hx g (k.mem g hg))

variable [Algebra R k] [IsScalarTower A R k] [IsLocalHom (algebraMap R k)] (sur : Function.Surjective (algebraMap R k))
include sur

theorem tame_trivial (hW : W.IsRep A T) {w} (hw : w ∉ pPlaces p)
    (inv : localInv (W.base k).lin w = ⊥ ∧ localInv ((W.base k).tate A).lin w = ⊥) {E : Type} [AddCommGroup E] [Module R E]
    [Module A E] [IsScalarTower A R E] {h} (hh : h ∈ W.Z1 A T E) : ∃ x, ∀ g : K.toSubgroup, g • w = w → h g = W.tensor E g x - x := by
  obtain ⟨m, n, D, u, u', P, P', e⟩ := hW.exists_presents_local w
  rw [show Dual.pDeg K w = 0 from if_neg hw] at e
  have loc (E : Type) [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower A R E] {h} (hh : h ∈ W.Z1 A T E) :
      ∃ x, mvec D x = 0 ∧ (fun t => mvec (u t) x) = Tate.loc w h :=
    (P E).surjOn ⟨fun a b => hh.mul (Tate.toK a) (Tate.toK b), hh.cont.comp (continuous_subtype_val.subtype_mk _), fun _ => False.elim⟩
  choose c c0 hc using fun i => loc R (hW.cobd (Pi.single i (1 : R)))
  have hC (g) : u g * (of c)ᵀ = W (Tate.toK g) - 1 := by
    ext i j
    exact (congrFun₂ (hc j) g i).trans (by simp [Tate.loc, one_apply, Pi.single_apply])
  have key (E : Type) [AddCommGroup E] [Module R E] (a : ν → E) (g : K.toSubgroup) (hg : g • w = w) :
      mvec (u ⟨g, hg, g.2⟩) (mvec (of c)ᵀ a) = W.tensor E g a - a := by
    rw [← matVec_mul, hC]; ext; simp [mvec, sub_smul, one_apply]; rfl
  obtain ⟨x, x0, hx⟩ := loc E hh
  obtain ⟨a, rfl⟩ := exact_of_residue sur (D := D) (C := (of c)ᵀ) (by ext i j; exact congrFun (c0 j) i)
    (Fintype.equivOfCardEq (by simpa using e)) (fun a ha => inv.1.le fun g hg => by
      rw [← matVec_eq_mulVec, matVec_map_algebraMap] at ha
      rw [MatRep.lin, MatRep.base_tensor, ← sub_eq_zero, ← key k a g hg, ha]; exact (matVecLin k (u _)).map_zero)
    (fun y hy => by
      rw [← mulVec_transpose, ← transpose_map, ← matVec_eq_mulVec, matVec_map_algebraMap] at hy
      refine (P' k).injOn hy (matVecLin k Dᵀ).map_zero (Eq.trans (inv.2.le fun g hg => ?_) (matVecLin k u').map_zero.symm)
      rw [MatRep.tate_base, MatRep.lin, MatRep.base_tensor]; exact (P' k).mapsTo hy g hg) x0
  exact ⟨a, fun g hg => (congrFun hx ⟨g, hg, g.2⟩).symm.trans (key E a g hg)⟩

theorem of_local [IsLocalRing R] {Θ : R} (h : Divides A W (S ∪ primes K Q) (half K ν) Θ) (hW : W.IsRep A (S ∪ primes K Q))
    (hQ : IsNew K S Q) {X Y : ι → R} (hℓ : ∀ i, IsLineMat (W (inK K (Q i).τ)) (W (inK K (Q i).φ)) (ℓ i) (X i) (Y i))
    (hf : ∀ i, algebraMap R k (X i) = 0 ∧ algebraMap R k (Y i) = 0) (free : Free (algebraMap R k) X Y) {W₀ ℓ₀}
    (eW : W₀ = W.base k) (eℓ : ℓ₀ = fun i => algebraMap R k ∘ ℓ i) (reg : Regular A W₀ S) (sep : Separates A W₀ S Q ℓ₀)
    {d} (hd : Expansion.HasExpansion (algebraMap R k) Θ X Y d) : d ≠ 0 ∧ d ∈ forms A W₀ S Q ℓ₀ := by
  subst eW
  obtain ⟨σ, _, _, N, l, m, ⟨h, hh, H⟩, h1, h2⟩ := h
  have hZ := reg.level.toIsPrimeSet.diff (isLevel_pPlaces K.toSubgroup).stable
  obtain ⟨z, hz, y, b, hb, eb⟩ : ∃ z ∈ S \ pPlaces p, ∃ y, ∃ b ∈ W.H1 A (S ∪ primes K Q) (S \ pPlaces p) ((σ → R) ⧸ N),
      ∀ g : K.toSubgroup, b (z, g • z) = h g - (mvec (W g) y - y) := by
    obtain ⟨n, v, hv⟩ := hZ.exists_reps
    obtain ⟨o, -⟩ := hv.surj _ reg.tame.some_mem
    choose y hy using fun i => tame_trivial sur hW (hv.mem i).2 (reg.inv _ (hv.mem i).1) hh
    obtain ⟨b, hb, e⟩ := IsContCocycle.exists_symbol hh hW.cobd (Selmer.mem_iff_of_reps hv hZ.stable) (fun i j g => hv.inj i j g g.2) y hy
    exact ⟨_, hv.mem o, y o, b, hb, e o o⟩
  obtain ⟨n, B, s, t, u, G, P, hG, -⟩ := exists_koszul reg.toTame hQ hW hℓ hz
  obtain ⟨x, x0, rfl⟩ := (P _).surjOn hb
  let π := (dot (R := R)).flip x
  have coc (E : Type) [AddCommGroup E] [Module R E] (φ : (σ → R) ⧸ N →ₗ[R] E) (g : K.toSubgroup) (i) :
      φ (π (u (z, g • z) i)) = φ (h g i) - cobd (W.tensor E) (fun j => φ (y j)) g i :=
    (congrArg φ (congrFun (eb g) i)).trans (by simp [map_matVec])
  have hπ : Function.Surjective π := fun v => (Submodule.Quotient.mk_eq_zero (LinearMap.range π)).1 <|
    LinearMap.congr_fun ((H _ (LinearMap.range π).mkQ).1 ⟨_, funext₂ fun g i => (sub_eq_zero.1 ((coc _ _ g i).symm.trans (by simp))).symm⟩) v
  let ρ : Chain K k ν →ₗ[k] _ := Finsupp.lsum k fun g => ((u (z, g • z)).map (algebraMap R k)).vecMulLinear
  obtain ⟨M, hM⟩ : ∃ M : LModel A (W.base k) S Q, ∀ c, M.num Q ℓ₀ c =
      nums (B.map (algebraMap R k)) (s.map (algebraMap R k)) (t.map (algebraMap R k)) fun i => ρ (c i) := by
    have ker (N : Type) [AddCommGroup N] [Module k N] (x : _ → N) :
        mvec ((fromRows B (diagonal X * t + diagonal Y * s)).map (algebraMap R k)) x = 0 ↔ mvec (B.map (algebraMap R k)) x = 0 := by
      rw [fromRows_map, rows_eq_zero]; simp [mvec, hf, -algebraMap_smul]
    have P' : Presents ((W.base k).H1 A (S ∪ primes K Q) (S \ pPlaces p)) (B.map (algebraMap R k)) fun t => (u t).map (algebraMap R k) := by
      intro N _ _ _ _
      simp only [← ker]; exact P.base_symbol k N
    refine (PluckerModels.exists_model P' hz (.refl _)).imp fun M h₁ c => funext fun J => ?_
    rw [nums_apply]
    refine h₁ _ _ ⟨fun _ => rfl, fun N _ _ x hx => ?_⟩
    rintro (j | i)
    · rfl
    let _ := Module.compHom N (algebraMap R k)
    have e := congrArg (DetForm.act · x) hG
    rw [DetForm.act_add, DetForm.act_mul, show DetForm.act (fromRows B (diagonal X * t + diagonal Y * s)) x = 0 from (ker N x).2 hx,
      map_zero, add_zero] at e
    change dot (if i ∈ J then algebraMap R k ∘ t i else algebraMap R k ∘ s i) x = _
    rw [Sum.elim_inr, PluckerModels.row_single, eℓ, ← funext ((algebraMap R k).map_vecMul _ _)]
    split_ifs
    exacts [congrFun e (.inr i), congrFun e (.inl i)]
  obtain ⟨e, he⟩ := exists_indep reg.toTame reg.rep reg.hasNoResidualInvariants_of_regular
  have cyc (a) : Fintype.linearCombination k e a ∈ cycles (W.base k) := by
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (a i) (show e i ∈ cycles (W.base k) from Submodule.subset_span ⟨_, he.choose_spec.1 i⟩)
  obtain ⟨a, β, ne, ha⟩ := exists_nums B s t (m := m) sur free h1 h2 hd hπ (congrFun x0) (ρ ∘ₗ Fintype.linearCombination k e) rfl
    (by simpa [hM] using sep M e he) fun φ ψ hφ φ0 a => by
      have tr := (H k φ).2 fun v hv => by
        refine (sup_le ?_ ?_ : _ ≤ LinearMap.ker (φ ∘ₗ N.mkQ)) hv <;> refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
        exacts [φ0 (.inl i), φ0 (.inr i)]
      refine Eq.trans ?_ (cycle_eq_zero (cyc a) (h := fun g i => φ (π (u (z, g • z) i))) fun v hv => ?_)
      · simp only [LinearMap.comp_apply, ρ, Finsupp.lsum_apply, map_finsuppSum, vecMulLinear_apply, vecMul_eq_sum, map_sum, map_smul, hφ]
        rfl
      · simp only [coc, MatRep.lin, MatRep.base_tensor]
        exact Submodule.sub_mem _ tr (y := cobd (W.tensor k) fun j => φ (y j)) (fun _ _ => ⟨_, fun _ _ => rfl⟩) v hv
  obtain ⟨β0, d0⟩ := smul_ne_zero_iff.1 (ha ▸ ne)
  obtain ⟨M', h'⟩ := PluckerModels.exists_mul hZ.stable M (inv_ne_zero β0).isUnit
  refine ⟨d0, M', _, fun i => cyc (a i), ?_⟩
  rw [(eq_inv_smul_iff₀ β0).2 ((hM fun i => Fintype.linearCombination k e (a i)).trans ha).symm]
  exact funext fun J => (h' _).symm
end FittingLeadingForm

theorem Divides.mem_forms [Nonempty ν] {Θ : R} (h : Divides A W (S ∪ primes K Q) (half K ν) Θ) (hW : W.IsRep A (S ∪ primes K Q))
    (hQ : IsNew K S Q) {X Y : ι → R} (hℓ : ∀ i, IsLineMat (W (inK K (Q i).τ)) (W (inK K (Q i).φ)) (ℓ i) (X i) (Y i))
    (f : R →ₐ[A] k) (hf : ∀ i, f (X i) = 0 ∧ f (Y i) = 0) (free : ∀ c, Expansion.form c X Y = 0 → ∀ J, f (c J) = 0)
    (reg : Regular A (W.map f.toRingHom) S) (sep : Separates A (W.map f.toRingHom) S Q fun i => f ∘ ℓ i)
    {d} (hd : Expansion.HasExpansion f.toRingHom Θ X Y d) :
    d ≠ 0 ∧ d ∈ forms A (W.map f.toRingHom) S Q fun i => f ∘ ℓ i := by
  let F : MvPolynomial k R →+* k := MvPolynomial.eval₂Hom f.toRingHom id
  have := RingHom.ker_isPrime F
  let R' := Localization.AtPrime (RingHom.ker F)
  obtain ⟨g, hg⟩ : ∃ g : R' →+* k, ∀ a, g (algebraMap _ _ a) = F a :=
    ⟨_, IsLocalization.lift_eq (M := (RingHom.ker F).primeCompl) fun y => Ne.isUnit y.2⟩
  let _ := g.toAlgebra
  have e (a) : algebraMap R' k (algebraMap R R' a) = f a := (hg (.C a)).trans (by simp [F])
  have sur : Function.Surjective (algebraMap R' k) := fun a => ⟨_, (hg (.X a)).trans (by simp [F])⟩
  have : IsScalarTower A R' k := .of_algebraMap_eq fun a => by rw [IsScalarTower.algebraMap_apply A R R', e, f.commutes]
  have := IsLocalHom.of_surjective _ sur
  exact FittingLeadingForm.of_local sur (h.map (.id A) (algebraMap R R') fun a => (IsScalarTower.algebraMap_apply A R R' a).symm) (hW.base R') hQ
    (fun i => (hℓ i).map (algebraMap R R')) (by simpa only [e] using hf)
    ((FittingLeadingForm.Free.poly (f := f.toRingHom) free).loc (RingHom.ker F).primeCompl g hg) (by ext; exact (e _).symm) (by ext; exact (e _).symm) reg sep
    (hd.push _ _ e)

end ArtinSoluble.L.Rep
