import Gln.ArtinConjecture.AllFields.SphereSpectrum.EquivariantOperator.Comparison
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EquivariantOperator.KroneckerKernel
import Gln.ArtinConjecture.AllFields.SphereSpectrum.ZetaOperatorDefs
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.RestrictionOfScalars
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open Matrix Ch ArtinAllFields.Cx Function
variable {p N n : ℕ} [Fact p.Prime] [NeZero N] {E K k A B R W G : Type} [Field K] [NumberField K] [CommRing R] [CommRing A] [CommRing B] [Field k]
  [AddCommGroup W] [Module R W] [Group G] [MulSemiringAction G K] {X : Side p K} {S : Set (Pl K)} {f : List (Set (GA K N) × G) → List (SubspaceFlagVertex K N) → ℤ}

theorem IsEqFund.neg (hf : IsEqFund X f) : IsEqFund X fun a t => -f a t := by
  have h := hf.fund
  have per {Δ n c} (h : (tits K N).IsPer Δ n c) : (tits K N).IsPer Δ n fun t => -c t := by simpa [two_mul] using Cut.per_lin h h 2
  have bd (c : List (SubspaceFlagVertex K N) → ℤ) t : bdry (fun t => -c t) t = -bdry c t := by simp [bdry, finsum_neg_distrib]
  refine ⟨⟨⟨h.valid, h.good_act, h.comm, by simp [h.nil, Pi.zero_def], fun a g => per (h.per a g), fun γ a t => congrArg Neg.neg (h.eqv γ a t),
    fun a g t x y => by rw [bd, h.closed a g t x y, ArtinSoluble.Z.K.cob_neg]⟩, fun a g => ?_⟩, fun σ a t => congrArg Neg.neg (hf.gal σ a t)⟩
  have k := h.dual a g
  exact Cut.isDual_of_dvd h.valid k (per k.1) (fun t x y => by rw [bd, k.closed t x y, neg_zero]) (-1) (w := 0) (by constructor <;> simp) (by simp [bdry])

namespace EquivariantOperator

theorem map_eqSite {e} (h : (eqSite N A G X S).IsCocycle n e) (ι : A →+* R) : (eqSite N R G X S).IsCocycle n fun s U => ι (e s U) := by
  suffices m : Kron.RestrictionOfScalars.Mor ι (eqSite N R G X S) (eqSite N A G X S) id (.refl _) by simpa using m.cocycle h
  refine ⟨fun _ => id, fun _ => id, fun _ _ => id, ?_⟩
  rintro _ (⟨γ, rfl⟩ | ⟨γ, rfl⟩)
  exacts [⟨_, .inl ⟨γ, rfl⟩, fun _ => rfl, fun _ => rfl, by simp⟩, ⟨_, .inr ⟨γ, rfl⟩, fun _ => rfl, fun _ => rfl, by simp⟩]

theorem map_kernel [Algebra ℤ_[p] A] [Algebra ℤ_[p] R] (ch : (p : R) = 0) {c : Ker N N K A} (h : X.IsKernel c) (ι : A →+* R) : X.IsKernel fun s U => ι (c s U) := by
  have o (a b : GA K N) : ι (X.orientationGenerator A a b) = 1 := letI := (ι.comp (algebraMap ℤ_[p] A)).toAlgebra; orientation_eq_one₂ (X := X) ch a b
  suffices m : Kron.RestrictionOfScalars.Mor ι (X.site N N R) (X.site N N A) id (.refl _) by simpa using! m.cocycle h
  refine ⟨fun _ => id, fun _ => id, fun _ _ => by rw [List.map_id]; exact id, ?_⟩
  rintro _ ⟨γ, rfl⟩
  exact ⟨_, ⟨γ, rfl⟩, fun _ => rfl, fun _ => rfl, by simp only [o, orientation_eq_one₂ ch]⟩

theorem eqZeta_neg [Algebra ℤ_[p] R] (h : IsGalLev G X S) (ch : (p : R) = 0) (hf : IsEqFund X f) {e} (he : (eqSite N R G X S).IsCocycle (dimX K N - 1) e)
    {la : (Af K)ˣ → R} (cl : IsClassFn S la) {π : Submodule R (GA K N → W)} (x) :
    eqZeta X S (fun a t => -f a t) e la (coef S (cong p K N) π) x = -eqZeta X S f e la (coef S (cong p K N) π) x := by
  refine LinearMap.congr_fun (g := -eqZeta X S f e la _) (Sys.hom_ext fun s ne φ m => ?_) x
  have co := h.isCo_eqZeta (π := π) ch hf he cl
  rw [LinearMap.neg_apply, eqZeta, eqZeta, co.desc_of m, (h.isCo_eqZeta ch hf.neg he cl).desc_of m]
  refine .trans ?_ (((co.lin s).smul (-1) _ m).trans (neg_one_smul R _))
  rw [eqZetaCo, eqZetaCo, ((isPull h.1 ch cl).lin s ne).smul _ _ m]
  simp only [Fib.pull, neg_smul, one_smul, Pi.neg_apply, smul_neg]

end EquivariantOperator

variable [Field E] [NumberField E] [Algebra E K] [SMulCommClass G E K] [CharP k p] [Algebra ℤ_[p] B] (h : IsGalLev G X S) {b : Module.Basis (Fin n) E K}
include h

theorem IsGalLev.isCocycle_stdKer {Y : ArtinSoluble.Z.K.CMTypeData E p} {χ μ} (q : Kron.IsQuad Y χ) {κ₀ : Kron p 1 Y.conn χ}
    (sy : ∀ (J : Type) [Fintype J] [DecidableEq J], Kron.HasSymbol Y.conn μ fun s => κ₀.c J (s.map (·, 0))) (side : X.P = Kron.above K Y.conn)
    (φ : ArtinSoluble.Z.K.Witt p →+* k) : (eqSite N k G X S).IsCocycle (dimX K N - 1) (stdKer b κ₀ φ) :=
  (isKerOf_stdKer b κ₀ φ (sy _)).isCocycle h (by cases q; assumption) side fun a => by
    simpa [sub_eq_zero] using map_dvd φ (q.eps_one X.mu.choose_spec a)

theorem IsGalLev.exists_isZetaOf {P P'} {χ : Eˣ →* A} {χ' : Kˣ →* A} {κ₀ : Kron p 1 P χ} {κ' : Kron p n P' χ'} (res : Kron.IsRes b κ₀ κ') {κ : X.KroneckerData B} (ε : A →+* B)
    (eq : ∀ (J : Type) [Fintype J] [DecidableEq J] s U, κ.c J s U = ε (κ'.c J s U)) (φ : B →+* k)
    (he : (eqSite N k G X S).IsCocycle (dimX K N - 1) (stdKer b κ₀ (φ.comp ε))) :
    ∃ f, IsEqFund (G := G) X f ∧ IsZetaOf X S f (stdKer b κ₀ (φ.comp ε)) fun s U => φ (Zeta.kernel κ N N s U) := by
  obtain ⟨f, hf⟩ := h.exists_eqFund (N := N)
  refine ⟨fun a t => hf.sign * f a t, ?_, fun {R W} _ _ _ _ ι π la cl => ?_⟩
  · obtain e | e := Int.units_eq_one_or hf.sign <;> simp [e, hf, hf.neg]
  have ch : (p : R) = 0 := by rw [← map_natCast ι, CharP.cast_eq_zero, map_zero]
  have hc : X.IsKernel fun s U => ι (φ (Zeta.kernel κ N N s U)) := EquivariantOperator.map_kernel ch (Zeta.RankOneMeasure.kernel_cocycle X κ) (ι.comp φ)
  have one := stdKer_one (G := G) b κ₀ (φ.comp ε) (c := fun s U => φ (Zeta.kernel κ N N s U)) fun s U => by rw [Zeta.kernel, eq, res]; rfl
  have H := (h.eqZeta_htpy ch hf (EquivariantOperator.map_eqSite he ι) cl hc (fun s => by rw [one]; exact funext fun U => ArtinSoluble.Z.K.map_prism ι ..) π).zsmul hf.sign
  refine ⟨(Side.isStdZ h.1 (ch ▸ .zero) hc cl).isHom (.sys π .univ fun _ _ _ _ => trivial), ?_⟩
  simp only [smul_smul, Int.units_coe_mul_self, one_smul] at H
  refine .trans (.of_eq fun x => ?_) H
  obtain e | e := Int.units_eq_one_or hf.sign <;> simp [e, EquivariantOperator.eqZeta_neg h ch hf (EquivariantOperator.map_eqSite he ι) cl]

end ArtinAllFields.SphereSpectrum
