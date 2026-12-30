import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CoefficientsNaturality
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Kernel
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Zeta
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Op.Bd.BoundaryCoefficients
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Sh.Face (low ends)
variable {p n n' N : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] [NeZero N] {K R A B W V : Type} [Field K] [NumberField K] [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] [AddCommGroup W] [Module R W] [AddCommGroup V] [Module A V] (X : Side p K) (S : Set (Pl K))

abbrev coeffs (c : Ker N N K B) (la : (Af K)ˣ → B) (Ψ : OrdinaryCoefficientSystem N K R W) (ℓ : B →ₗ[R] R) : Ψ.Ch →ₗ[R] Ψ.Ch := coeff X S c la ℓ.toAddMonoidHom Ψ

section
variable {X S} {χ : Kˣ →* B} {c : Ker N N K B} {la : (Af K)ˣ → B} {Ψ : OrdinaryCoefficientSystem N K R W} {Ψ' : OrdinaryCoefficientSystem N K A V} (h : IsZeta X S χ c la) (k : X.IsOrd S Ψ)
include h k

theorem isFin_coeffs : IsFin (coeffs X S c la Ψ) := fun x => let ⟨_, a, y, e⟩ := h.finite k x; ⟨_, _, a, y, fun _ => e _⟩

theorem expand (k' : X.IsOrd S Ψ') {w : W →ₛₗ[algebraMap R A] V} (ch : IsChange w Ψ Ψ') (x) : ∃ (ι : Type) (_ : Fintype ι) (a : ι → B) (y : _),
    IsSum (coeffs X S c la Ψ) x a y ∧ ∀ t : B →+ A, coeff X S c la t Ψ' (change w Ψ Ψ' x) = ∑ i, t (a i) • change w Ψ Ψ' (y i) := by
  replace h := h.toZ'
  induction x using Sys.Ch.ind with
  | add _ _ i j =>
    obtain ⟨⟨I, _, a, y, k, l⟩, I', _, a', y', k', l'⟩ := i, j
    exact ⟨I ⊕ I', inferInstance, Sum.elim a a', Sum.elim y y', fun ℓ => by rw [map_add, k, k']; simp, fun _ => by rw [map_add, map_add, l, l']; simp⟩
  | of s f m =>
  obtain rfl | ne := eq_or_ne s []
  · exact ⟨Empty, inferInstance, 0, 0, by simp [IsSum]⟩
  have tm := ZetaCoefficients.tens_mem B (T := S) k.toPair' m
  obtain ⟨ι, _, z, t, v, sum⟩ : ∃ (ι : Type) (_ : Fintype ι) (z : ι → ℤ) (t : ι → List (SubspaceFlagVertex K N)) (v : ∀ i, Ψ.sub (t i) →₀ B),
      ∀ (M : Type) [AddCommGroup M] (η : _ → _ → M), (∀ t, η t 0 = 0) → (X.zetaCo S (cong p K N) (cong p K N) stdTest c la η s fun a => (1 : B) ⊗ₜ[ℤ] f a) =
        ∑ i, z i • η (t i) ((v i).sum fun g r => r • fun a => (1 : B) ⊗ₜ[ℤ] g.1 a) := by
    obtain ⟨z, a, b⟩ := (h.isPull (.sys ⊤ .univ fun _ _ _ _ => trivial)).exists_sum (s := s) (X.isFund N N).1 tm
    have key (x : z.support) := Finsupp.mem_span_range_iff_exists_finsupp.1 <|
      Tr.push_mem (h := fun y => x.1.2 (s.map (X.zetaLattice S (cong p K N) · y)) • X.zetaKernel S (cong p K N) stdTest la (fun a => (1 : B) ⊗ₜ[ℤ] f a) y) h.ker.1
        (Tr.mem_testsOn_iff_isSch.1 (a _ x.2).2.2.2.1).1 (List.drop_subset (x.1.1.length - (dimX K N + 1)) x.1.1) fun y hy =>
        ZetaCoefficients.slice_mem h k.toPair' m ne (a _ x.2).2.1 (a _ x.2).2.2.1 (List.map_subset _ (List.take_subset (x.1.1.length - dimX K N) _)) hy x.1.2
    choose v hv using key
    refine ⟨z.support, inferInstance, (z ·), _, v, fun M _ η o => ?_⟩
    have z0 r : push c r (0 : ArtinAllFields.Cx.Pt N N K → B ⊗[ℤ] W) = 0 := funext fun _ => integ_zero (h.ker.dist _ trivial).empty
    rw [Side.zetaCo, ZetaCoefficients.transfer_eq, b _ _ (by simp [cup, z0, o]), Finsupp.sum, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun x _ => congrArg (z x • η _ ·) (hv x).symm
  have all {A V : Type} [CommRing A] [AddCommGroup V] [Module A V] (Ψ' : OrdinaryCoefficientSystem N K A V) (k' : X.IsOrd S Ψ') (w : W →+ V)
      (sub : ∀ s, ∀ f ∈ Ψ.sub s, w ∘ f ∈ Ψ'.sub s) (ℓ : B →+ A) : coeff X S c la ℓ Ψ' (Ψ'.of s (w ∘ f)) =
        ∑ x : Σ i, (v i).support, ℓ (v x.1 x.2) • z x.1 • Ψ'.of (t x.1) (w ∘ x.2.1.1) := by
    rw [ZetaCoefficients.coeff_eq, ZetaCoefficients.coeffGen_of h k'.toPair' (sub s f m)]
    refine (ZetaCoefficients.zetaCo_congr h id h tm (ZetaCoefficients.tens_mem B (T := S) k'.toPair' (sub s f m)) (fun _ => (contract ℓ).comp (w.toIntLinearMap.lTensor B).toAddMonoidHom)
      (contract ℓ) Ψ'.of s (by simp [TensorProduct.smul_tmul'])).symm.trans ?_
    rw [sum _ _ (by simp [← Pi.zero_def]), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    trans z i • (Ψ'.isCo_of.lin (t i)).lm (∑ g ∈ (v i).support, ℓ (v i g) • ⟨_, sub _ _ g.2⟩)
    · exact congrArg (z i • Ψ'.of (t i) ·) (funext fun a => by simp [Finsupp.sum, TensorProduct.smul_tmul'])
    rw [map_sum, Finset.smul_sum, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun g _ => by rw [map_smul, smul_comm]; rfl
  refine ⟨Σ i, (v i).support, inferInstance, fun x => v x.1 x.2, fun x => z x.1 • Ψ.of (t x.1) x.2.1.1, fun ℓ => all Ψ k (.id W) (fun _ _ => id) _, fun _ => ?_⟩
  rw [ch.of m]
  exact (all Ψ' k' w.toAddMonoidHom ch.sub _).trans (Finset.sum_congr rfl fun x _ => by rw [map_zsmul, ch.of x.2.1.2]; rfl)

theorem lifts_zeta (k' : X.IsOrd S Ψ') (φ : B →ₐ[R] A) {w : W →ₛₗ[algebraMap R A] V} (ch : IsChange w Ψ Ψ') :
    Lifts φ (change w Ψ Ψ') (change w Ψ Ψ') (coeffs X S c la Ψ) (X.zeta S (φ.toRingHom ∘ c ·) (φ.toRingHom ∘ la) Ψ') := fun x =>
  let ⟨ι, f, a, y, s, e⟩ := expand h k k' ch x; ⟨ι, f, a, y, s, h.coeff_ringHom k' φ.toRingHom ▸ e _⟩
end

def IsCentral' (𝒮 : Submodule R (LA n n' K → W)) (κ : Set ((Af K)ˣ × (Af K)ˣ) → B) (ω : (Af K)ˣ × (Af K)ˣ → R) : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T2Space Z) (ι : Z → (Af K)ˣ × (Af K)ˣ) (m : Set Z → B), Continuous ι ∧
    (∀ z, part (wild p K)ᶜ (ι z).1 = 1 ∧ part (wild p K)ᶜ (ι z).2 = 1) ∧ Kron.IsDist .univ m ∧ (κ = fun U => m (ι ⁻¹' U)) ∧
    IsLocallyConstant (ω ∘ ι) ∧ ∀ z, ∀ f ∈ 𝒮, ∀ a, f (a * cen X (ι z)) = ω (ι z) • f a

omit [Algebra R A] in
theorem map_padic [Algebra ℤ_[p] R] (nil : IsNilpotent (p : R)) (φ : R →+* A) (a : ℤ_[p]) : φ (algebraMap _ R a) = algebraMap _ A a := by
  obtain ⟨n, h⟩ := nil
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (a.appr_spec n)
  rw [sub_eq_iff_eq_add.1 e]
  simp [h, show (p : A) ^ n = 0 by simpa using congrArg φ h]

variable {X S} [Algebra ℤ_[p] R] {P : Pack n n' R X S}

theorem Pack.Natural.boundary {𝒯} (nat : P.Natural 𝒯) (b : Bool) {S'} (lev : IsLev p S') (le : S ⊆ S') {χ : Kˣ →* B} {c : ∀ N, [NeZero N] → Ker N N K B} {κ}
    (hc : ∀ N [NeZero N], (zetaSite N X S' χ).IsCocycle (dimX K N) (c N)) (face : HasFace X S' b χ n n' κ c) {ω : (Af K)ˣ × (Af K)ˣ → R}
    (cent : IsCentral' X (lcoef p S P.σ) κ ω) {ι : Type} [Fintype ι] {la : (Af K)ˣ → B} {la₁ la₂ : ι → (Af K)ˣ → B} (tw : IsTwFn S' χ la)
    (tws : ∀ i, IsTwFn S' χ (la₁ i) ∧ IsTwFn S' χ (la₂ i)) (eq : ∀ x y, (integ κ fun z =>
      algebraMap R B (ω z) * ((eps p .univ B (x / z.1 ^ n)⁻¹ : B) ^ n' * la (x / z.1 ^ n * (y / z.2 ^ n')))) = ∑ i, la₁ i x * la₂ i y) (ℓ : B →ₗ[R] R) :
    P.EndHtpy b 𝒯 (-(deg K * (n * n') : ℕ)) (P.face b ∘ₗ coeffs X S' (c _) la _ ℓ) ((algebraMap _ R (Bd.boundary n n' X b).choose.val •
      ∑ i, boxOp (coeffs X S' (c n) (la₁ i) (low X S P.π₁)) (coeffs X S' (c n') (la₂ i) (low X S P.π₂)) ℓ) ∘ₗ P.face b) := by
  obtain ⟨A, _, _, _, φ, P', u, ce, H⟩ := nat B ℓ
  have nil : IsNilpotent (p : B) := by simpa using P.step.nil.map (algebraMap R B)
  have Z (N) [NeZero N] {la} (t : IsTwFn S' χ la) : IsZeta X S' χ (c N) la := ⟨lev, nil, hc N, t⟩
  have oe {R W : Type} [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] (π : Submodule R (GA K (n + n') → W)) : X.IsOrd S' (ends X S π {b}) :=
    (Side.IsPair.rel π _ _ (X.isSupp_allow P.step.lev) (X.isSupp_allow P.step.lev)).mono le lev.finite (Z _ tw).toZ'.lv₂
  have ol {N} [NeZero N] {R W : Type} [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] (π : Submodule R (GA K N → W)) : X.IsOrd S' (low X S π) :=
    (Side.IsPair.sys π ∅ fun _ h => h.elim).mono le lev.finite (Z _ tw).toZ'.lv₂
  refine H b ((lifts_zeta (Z _ tw) (oe _) (oe _) φ (isChange_rel X S u.h _ _)).post (P.face b) (P'.face b) (u.face b))
    (((Lifts.sum fun i => (lifts_zeta (Z _ (tws i).1) (ol _) (ol _) φ (isChange_sys X S u.h₁ ∅)).box
      (lifts_zeta (Z _ (tws i).2) (ol _) (ol _) φ (isChange_sys X S u.h₂ ∅))).smul (algebraMap _ R (Bd.boundary n n' X b).choose.val)).pre
        (P.face b) (P'.face b) (u.face b)) ?_
  rw [map_padic P.step.nil]
  obtain ⟨Y, _, _, _, j, m, cont, wild, dist, rfl, sm, act⟩ := cent
  refine (Bd.boundary n n' X b).choose_spec A _ _ _ _ _ _ _ _ S S' P'.step P'.prod lev le _ _ _ (algebraMap R A ∘ ω) (fun N _ => ((Z N tw).map φ.toRingHom).ker)
    (face.map lev nil hc φ.toRingHom) ⟨Y, _, ‹_›, ‹_›, j, φ ∘ m, cont, wild, dist.map φ.toAddMonoidHom, rfl, sm.comp (algebraMap R A), fun z => ce _ _ (act z)⟩
    ι _ _ _ ((Z n tw).map φ.toRingHom).cls (fun i => ⟨((Z n (tws i).1).map φ.toRingHom).cls, ((Z n (tws i).2).map φ.toRingHom).cls⟩) fun x y => ?_
  have lc : IsLocallyConstant fun z => algebraMap R B (ω (j z)) * ((eps p .univ B (x / (j z).1 ^ n)⁻¹ : B) ^ n' * la (x / (j z).1 ^ n * (y / (j z).2 ^ n'))) :=
    (sm.comp _).mul ((((eps_smooth (T := .univ) nil X.totallyComplex).comp_continuous (f := fun z => (x / (j z).1 ^ n)⁻¹) (by fun_prop)).comp
      fun e : Bˣ => e.val ^ n').mul (tw.smooth.comp_continuous (by fun_prop)))
  have := (integ_mapₛₗ dist ⟨lc, .of_compactSpace _, Set.subset_univ _⟩ φ.toRingHom.toSemilinearMap).trans (congrArg φ (eq x y))
  have e (x : (Af K)ˣ) : φ (eps p .univ B x) = eps p .univ A x := map_padic nil φ.toRingHom _
  change (integ _ fun z => φ _) = _ at this
  simp only [map_sum, map_mul φ, map_pow φ, e, φ.commutes] at this
  exact this

end ArtinAllFields.EF.Op.Bd.BoundaryCoefficients
